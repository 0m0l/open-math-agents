import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
-- Credit: @KOTATOYADA
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.lean
-- Reusing divisor sum, interval and complement lemmas from the cited proof
-- and bdolan02 (PRs 235310 and 235023). The residue lift below permits repeated primes.
namespace Gap317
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


private def Good (n : ℕ) : Prop :=
  315 ∣ n ∧ 33000000 ≤ n ∧
  ∀ t : ℕ, 315 ≤ t → 2*t ≤ n → ∃ S ⊆ n.properDivisors, ∑ x ∈ S, x = t

private def Res (m p : ℕ) :=
  ∀ r < p, ∃ k < 6, ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
    ∑ d ∈ S, d = r+p*k

private theorem liftOne {n p m : ℕ} (h : Good n) (hp : 2 ≤ p) (hu : 642*p ≤ n)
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
  have large : 321 ≤ t / p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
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


private theorem liftMany {n p m : ℕ} (h : Good n) (hp : 2 ≤ p) (hu : 642*p ≤ n)
    (hm : m ∣ n) (hmn : m ≤ n) (res : Res m p) (e : ℕ) : Good (n*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    have nn : n ≤ n*p^e := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [pow_succ,← mul_assoc]
    exact liftOne ih hp (hu.trans nn) (dvd_mul_of_dvd_left hm _) (hmn.trans nn) res

/-- For the unrestricted last prime, use the prefix itself for the small remainders. -/
private theorem lastLift {m v : ℕ} (g : Good m) (room : 642*v ≤ m)
    (hv : 315 ≤ v) (nd : ¬ v ∣ m) (j : ℕ) : Good (m*v^j) := by
  apply liftMany g (by omega) room (dvd_refl m) le_rfl _ j
  intro r hr
  obtain ⟨S,hS,e⟩ := g.2.2 (r+v) (by omega) (by omega)
  refine ⟨1,by decide,S,?_,by simpa using e⟩
  intro d hd
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hS hd)
  exact ⟨dv,lt,fun h => nd (h.trans dv)⟩

private def seed331 : List ℕ := [11017335, 6610401, 4721715, 3672445, 2203467, 1573905, 944343, 734489, 524635, 314781, 104927, 104265, 99855, 34755, 33285, 20853, 19971, 14895, 14265, 11585, 11095, 6951, 6657, 4965, 4755, 2979, 2853, 2317, 2219, 1655, 1585, 993, 951, 331, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem start331 : Good (315*317*331) := by
  have cert : nodupBool seed331 = true ∧
      (∀ d ∈ seed331, d ∣ 33052005 ∧ d < 33052005) ∧
      (subsetSumIvs seed331).any (fun iv => decide (iv.1 ≤ 315 ∧ 16526002 ≤ iv.2)) = true := by
    decide +kernel
  obtain ⟨iv,hi,b⟩ := List.any_eq_true.mp cert.2.2
  simp only [decide_eq_true_eq] at b
  refine ⟨by decide,by decide,?_⟩
  intro t ht hu
  obtain ⟨S,hS,e⟩ := validIvs_subsetSumIvs seed331 (nodup_of_nodupBool cert.1) iv hi t
    (by omega) (by omega)
  exact ⟨S, fun d hd => Nat.mem_properDivisors.mpr (cert.2.1 d (List.mem_toFinset.mp (hS hd))), e⟩

set_option maxHeartbeats 3000000 in
private theorem res331_317 : Res (315*317*331) 317 := by
  let xs : List ℕ := [331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]
  have test : (nodupBool xs && xs.all (fun d => decide (33052005 % d = 0 ∧ d < 33052005 ∧ d%317 ≠ 0)) &&
    (List.range 317).all fun r => (List.range 6).any fun k =>
      (subsetSumIvs xs).any fun iv => decide (iv.1 ≤ r + 317*k ∧ r + 317*k ≤ iv.2)) = true := by
    unfold xs
    decide +kernel
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨nd,ok⟩,all⟩ := test
  intro r hr
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r (List.mem_range.mpr hr))
  obtain ⟨iv,hiv,he⟩ := List.any_eq_true.mp hk'
  simp only [decide_eq_true_eq] at he
  obtain ⟨S,hs,e⟩ := validIvs_subsetSumIvs _ (nodup_of_nodupBool nd) iv hiv _ he.1 he.2
  refine ⟨k,List.mem_range.mp hk,S,?_,e⟩
  intro d hd
  have h' := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_toFinset.mp (hs hd)))
  exact ⟨Nat.dvd_of_mod_eq_zero h'.1,h'.2.1, fun x => h'.2.2 (Nat.mod_eq_zero_of_dvd x)⟩

set_option maxHeartbeats 3000000 in
private theorem res331_331 : Res (315*317*331) 331 := by
  let xs : List ℕ := [317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]
  have test : (nodupBool xs && xs.all (fun d => decide (33052005 % d = 0 ∧ d < 33052005 ∧ d%331 ≠ 0)) &&
    (List.range 331).all fun r => (List.range 6).any fun k =>
      (subsetSumIvs xs).any fun iv => decide (iv.1 ≤ r + 331*k ∧ r + 331*k ≤ iv.2)) = true := by
    unfold xs
    decide +kernel
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨nd,ok⟩,all⟩ := test
  intro r hr
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r (List.mem_range.mpr hr))
  obtain ⟨iv,hiv,he⟩ := List.any_eq_true.mp hk'
  simp only [decide_eq_true_eq] at he
  obtain ⟨S,hs,e⟩ := validIvs_subsetSumIvs _ (nodup_of_nodupBool nd) iv hiv _ he.1 he.2
  refine ⟨k,List.mem_range.mp hk,S,?_,e⟩
  intro d hd
  have h' := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_toFinset.mp (hs hd)))
  exact ⟨Nat.dvd_of_mod_eq_zero h'.1,h'.2.1, fun x => h'.2.2 (Nat.mod_eq_zero_of_dvd x)⟩


private def seed337 : List ℕ := [11217045, 6730227, 4807305, 3739015, 2243409, 1602435, 961461, 747803, 534145, 320487, 106829, 106155, 99855, 35385, 33285, 21231, 19971, 15165, 14265, 11795, 11095, 7077, 6657, 5055, 4755, 3033, 2853, 2359, 2219, 1685, 1585, 1011, 951, 337, 317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem start337 : Good (315*317*337) := by
  have cert : nodupBool seed337 = true ∧
      (∀ d ∈ seed337, d ∣ 33651135 ∧ d < 33651135) ∧
      (subsetSumIvs seed337).any (fun iv => decide (iv.1 ≤ 315 ∧ 16825567 ≤ iv.2)) = true := by
    decide +kernel
  obtain ⟨iv,hi,b⟩ := List.any_eq_true.mp cert.2.2
  simp only [decide_eq_true_eq] at b
  refine ⟨by decide,by decide,?_⟩
  intro t ht hu
  obtain ⟨S,hS,e⟩ := validIvs_subsetSumIvs seed337 (nodup_of_nodupBool cert.1) iv hi t
    (by omega) (by omega)
  exact ⟨S, fun d hd => Nat.mem_properDivisors.mpr (cert.2.1 d (List.mem_toFinset.mp (hS hd))), e⟩

set_option maxHeartbeats 3000000 in
private theorem res337_317 : Res (315*317*337) 317 := by
  let xs : List ℕ := [337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]
  have test : (nodupBool xs && xs.all (fun d => decide (33651135 % d = 0 ∧ d < 33651135 ∧ d%317 ≠ 0)) &&
    (List.range 317).all fun r => (List.range 6).any fun k =>
      (subsetSumIvs xs).any fun iv => decide (iv.1 ≤ r + 317*k ∧ r + 317*k ≤ iv.2)) = true := by
    unfold xs
    decide +kernel
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨nd,ok⟩,all⟩ := test
  intro r hr
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r (List.mem_range.mpr hr))
  obtain ⟨iv,hiv,he⟩ := List.any_eq_true.mp hk'
  simp only [decide_eq_true_eq] at he
  obtain ⟨S,hs,e⟩ := validIvs_subsetSumIvs _ (nodup_of_nodupBool nd) iv hiv _ he.1 he.2
  refine ⟨k,List.mem_range.mp hk,S,?_,e⟩
  intro d hd
  have h' := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_toFinset.mp (hs hd)))
  exact ⟨Nat.dvd_of_mod_eq_zero h'.1,h'.2.1, fun x => h'.2.2 (Nat.mod_eq_zero_of_dvd x)⟩

set_option maxHeartbeats 3000000 in
private theorem res337_337 : Res (315*317*337) 337 := by
  let xs : List ℕ := [317, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]
  have test : (nodupBool xs && xs.all (fun d => decide (33651135 % d = 0 ∧ d < 33651135 ∧ d%337 ≠ 0)) &&
    (List.range 337).all fun r => (List.range 6).any fun k =>
      (subsetSumIvs xs).any fun iv => decide (iv.1 ≤ r + 337*k ∧ r + 337*k ≤ iv.2)) = true := by
    unfold xs
    decide +kernel
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨nd,ok⟩,all⟩ := test
  intro r hr
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r (List.mem_range.mpr hr))
  obtain ⟨iv,hiv,he⟩ := List.any_eq_true.mp hk'
  simp only [decide_eq_true_eq] at he
  obtain ⟨S,hs,e⟩ := validIvs_subsetSumIvs _ (nodup_of_nodupBool nd) iv hiv _ he.1 he.2
  refine ⟨k,List.mem_range.mp hk,S,?_,e⟩
  intro d hd
  have h' := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_toFinset.mp (hs hd)))
  exact ⟨Nat.dvd_of_mod_eq_zero h'.1,h'.2.1, fun x => h'.2.2 (Nat.mod_eq_zero_of_dvd x)⟩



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
  if 2*n ≤ s then decide (315 ≤ s) else
  let d := 2*n-s
  let q := s/d
  decide (315 + d*q ≤ s) &&
    scan (q+1) n (fun e => decide (s*sigmaPE (q+1) e ≤ 2*(n*(q+1)^e) ∨
      2*(n*(q+1)^e)+315 ≤ s*sigmaPE (q+1) e)) 70 1

private theorem surplus {v j n s : ℕ} (hv : 2 ≤ v) (hj : 1 ≤ j)
    (slack : 315 + (2*n-s)*v ≤ s) :
    2*(n*v^j)+315 ≤ s*sigmaPE v j := by
  cases j with
  | zero => omega
  | succ e =>
    have h1 := Nat.mul_le_mul_right (v^e) slack
    have h2 := Nat.mul_le_mul_left s (sigmaPE_ge_pow v e)
    have h3 := Nat.mul_le_mul_right (v^(e+1)) (show 2*n ≤ s + (2*n-s) by omega)
    have h4 : 315 ≤ 315 * v^e := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [sigmaPE,pow_succ']
    rw [pow_succ'] at h3
    nlinarith only [h1,h2,h3,h4]

private theorem endTest_ok {n s v j : ℕ} (hn : 0 < n) (hv : 2 ≤ v) (hj : 1 ≤ j)
    (hu : n*v^j < LIMIT) (ha : 2*(n*v^j) < s*sigmaPE v j)
    (ok : endTest n s = true) :
    2*(n*v^j)+315 ≤ s*sigmaPE v j := by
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
    have small : 315+d*q ≤ s := of_decide_eq_true hsmall
    by_cases le : v ≤ q
    · apply surplus hv hj
      change 315 + d*v ≤ s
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
    if s * ((p::ps).prod*b) ≤ 2*n * (den (p::ps)*(b-1)) then true else
    scan p (n*(ps.prod*b)) (fun e => checkExps b ps (n*p^e) (s*sigmaPE p e)) 70 1

private theorem checkExps_ok {b v j : ℕ} (hb : 2 ≤ b) (hv : b ≤ v) (hj : 1 ≤ j)
    (xs : List (ℕ × ℕ)) (h : legal xs) (n s : ℕ) (hn : 0 < n)
    (hu : n*(num xs*v^j) < LIMIT) (ha : 2*(n*(num xs*v^j)) < s*(sig xs*sigmaPE v j))
    (ok : checkExps b (bases xs) n s = true) :
    2*(n*(num xs*v^j))+315 ≤ s*(sig xs*sigmaPE v j) := by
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
    rw [checkExps, if_neg skip] at ok
    change n*((x.1^x.2*num xs)*v^j) < LIMIT at hu
    change 2*(n*((x.1^x.2*num xs)*v^j)) < s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j) at ha
    change 2*(n*((x.1^x.2*num xs)*v^j))+315 ≤ s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j)
    rw [mul_assoc (x.1^x.2), ← mul_assoc n] at hu ha ⊢
    rw [mul_assoc (sigmaPE x.1 x.2), ← mul_assoc s] at ha ⊢
    have cost : n*((bases xs).prod*b)*x.1^x.2 < LIMIT := by
      rw [mul_right_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (bounds xs ht).1
        (hv.trans (Nat.le_self_pow (by omega) _)))) hu
    have pos := Nat.mul_pos hn (Nat.mul_pos (bounds xs ht).2.2.1 (by omega : 0 < b))
    have recOK := scan_ok hp cost _ 70 1 he (expBound pos hp cost) ok
    exact ih ht _ _ (Nat.mul_pos hn (pow_pos (by omega) _)) hu ha recOK

private def options (lo hi : ℕ) := (List.range hi).filter fun p => decide (lo ≤ p ∧ p.Prime)
private def sweep (q : ℕ) := (options (q+2) 592).all (fun u => checkExps (u+2) [317,q,u] 315 624)
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem sweeps : sweep 331 = true ∧ sweep 337 = true := by decide +kernel

private theorem grow (q a b u i v j : ℕ) (hq : q = 331 ∨ q = 337)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (qu : q+2 ≤ u) (uv : u+2 ≤ v)
    (hu : u.Prime) (hv : v.Prime) (lim : v < 2656) :
    Good (315*(num [(317,a),(q,b),(u,i)]*v^j)) := by
  have facts : Good (315*317*q) ∧ Res (315*317*q) 317 ∧ Res (315*317*q) q := by
    rcases hq with rfl|rfl
    · exact ⟨start331,res331_317,res331_331⟩
    · exact ⟨start337,res337_317,res337_337⟩
  have lo : 331 ≤ q := by omega
  have hi : q ≤ 337 := by omega
  have f := liftMany facts.1 (by decide : 2 ≤ 317) (by omega) (dvd_refl _) le_rfl facts.2.1 (a-1)
  have g := liftMany f (by omega : 2 ≤ q) (by have := f.2.1; omega)
    (dvd_mul_of_dvd_left (dvd_refl _) _) (Nat.le_mul_of_pos_right _ (by positivity)) facts.2.2 (b-1)
  have eq : 315*317*q*317^(a-1)*q^(b-1) = 315*317^a*q^b := by
    rw [show 317^a = 317^1*317^(a-1) by rw [← pow_add,Nat.add_sub_of_le ha],
        show q^b = q^1*q^(b-1) by rw [← pow_add,Nat.add_sub_of_le hb]]
    ring
  rw [eq] at g
  have clean : ∀ p : ℕ, p.Prime → q < p → ¬ p ∣ 315*317^a*q^b := by
    intro p hp h
    simp only [hp.dvd_mul]
    rintro ((d|d)|d)
    · exact (not_le.mpr (by omega : 315 < p)) (Nat.le_of_dvd (by decide) d)
    · exact (not_le.mpr (by omega : 317 < p)) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow d))
    · exact (not_le.mpr h) (Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow d))
  have gu := lastLift g (by have := g.2.1; omega) (by omega : 315 ≤ u) (clean u hu (by omega)) i
  have nv : ¬ v ∣ 315*317^a*q^b*u^i := by
    rw [hv.dvd_mul]
    rintro (d|d)
    · exact clean v hv (by omega) d
    exact (not_le.mpr (by omega : u < v)) (Nat.le_of_dvd (by omega) (hv.dvd_of_dvd_pow d))
  have gv := lastLift gu (by have := gu.2.1; omega) (by omega : 315 ≤ v) nv j
  simpa only [num,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using gv

set_option maxHeartbeats 2400000 in
private theorem finish (q a b u i v j : ℕ) (hq : q = 331 ∨ q = 337)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (qu : q+2 ≤ u) (uv : u+2 ≤ v) (hu : u.Prime) (hv : v.Prime)
    (hn : 315*(num [(317,a),(q,b),(u,i)]*v^j) < LIMIT)
    (ab : 2*(315*(num [(317,a),(q,b),(u,i)]*v^j)) < 624*(sig [(317,a),(q,b),(u,i)]*sigmaPE v j)) :
    let n := 315*(num [(317,a),(q,b),(u,i)]*v^j)
    ∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = 624*(sig [(317,a),(q,b),(u,i)]*sigmaPE v j) - 2*n := by
  have lo : 331 ≤ q := by omega
  have rat : ∀ x y : ℕ, 2 ≤ x → x ≤ u → 2 ≤ y → y ≤ v →
      Ratio (624*(sig [(317,a),(q,b),(u,i)]*sigmaPE v j)) (315*(num [(317,a),(q,b),(u,i)]*v^j))
        (624*((317*(331*(x*1)))*y)) (315*((316*(330*((x-1)*1)))*(y-1))) := by
    intro x y hx xu hy yv
    exact joinRatio (show Ratio 624 315 624 315 by unfold Ratio; decide)
      (joinRatio (joinRatio (singleRatio (by decide : 2 ≤ 317) le_rfl a)
        (joinRatio (singleRatio (by decide : 2 ≤ 331) lo b)
          (joinRatio (singleRatio hx xu i) (show Ratio 1 1 1 1 from le_rfl)))) (singleRatio hy yv j))
  have lim : v < 2656 := by
    by_contra! h
    have t := rat 333 2656 (by decide) (by omega) (by decide) h
    unfold Ratio at t
    clear * - t ab
    omega
  have cap : u < 592 := by
    by_contra! h
    have t := rat 592 592 (by decide) h (by decide) (by omega)
    unfold Ratio at t
    clear * - t ab
    omega
  have top : 2*(624*(sig [(317,a),(q,b),(u,i)]*sigmaPE v j) - 2*(315*(num [(317,a),(q,b),(u,i)]*v^j))) ≤
      315*(num [(317,a),(q,b),(u,i)]*v^j) := by
    have t := rat 333 335 (by decide) (by omega) (by decide) (by omega)
    unfold Ratio at t
    clear * - t ab
    omega
  have cert : sweep q = true := by
    rcases hq with rfl|rfl
    · exact sweeps.1
    · exact sweeps.2
  have ok := List.all_eq_true.mp cert u (List.mem_filter.mpr
    ⟨List.mem_range.mpr cap,decide_eq_true ⟨qu,hu⟩⟩)
  have leg : legal [(317,a),(q,b),(u,i)] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp <;> omega
  have excess := checkExps_ok (by omega : 2 ≤ u+2) uv hj _ leg 315 624 (by decide) hn ab ok
  exact (grow q a b u i v j hq ha hb qu uv hu hv lim).2.2 _ (by omega) top


end Gap317

open Gap317 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro xs ys upper ⟨hx0,hy,len⟩ ⟨prime,pair⟩ n hn weird _
  rcases List.forall₂_cons_left_iff.mp hx0 with ⟨⟨xa,e⟩,xs1,itema,hx1,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx1 with ⟨⟨xb,f⟩,xs2,itemb,hx2,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx2 with ⟨⟨xc,g⟩,xs3,itemc,hx3,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx3 with ⟨⟨xd,a⟩,xs4,itemd,hx4,rfl⟩
  rcases List.forall₂_nil_left_iff.mp hx4 with rfl
  rcases itema with ⟨_,rfl,_,he⟩
  rcases itemb with ⟨_,rfl,_,hf⟩
  rcases itemc with ⟨_,rfl,_,hg⟩
  rcases itemd with ⟨_,rfl,ha,_⟩
  have ee : 2 = e := he rfl
  have ff : 1 = f := hf rfl
  have gg : 1 = g := hg rfl
  subst e f g
  rcases ys with _ | ⟨⟨q,b⟩, _ | ⟨⟨u,i⟩, _ | ⟨⟨v,j⟩, _ | _⟩⟩⟩ <;> simp at len
  simp only [List.foldr] at hy
  obtain ⟨first,_,hp,_,hb,qu,_,hu,_,hi,uv,_,hv,_,hj,_⟩ := hy
  have small : q < 339 := (upper.resolve_left (by decide)) (q,b) (by simp)
  have poss : options 319 339 = [331,337] := by decide +kernel
  have mem : q ∈ options 319 339 := List.mem_filter.mpr
    ⟨List.mem_range.mpr small,decide_eq_true ⟨first,hp⟩⟩
  simp only [poss,List.mem_cons,List.not_mem_nil,or_false] at mem
  have hpos : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    have hA : n < ∑ d ∈ n.properDivisors, d := weird.1
    simp [h0] at hA
  have hsig : ∑ d ∈ n.divisors, d = sig [(3,2),(5,1),(7,1),(317,a),(q,b),(u,i),(v,j)] := sum_divisors_eq_prod_sigmaPE _ prime pair
  have hs : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hpos.ne',Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have abund : 2*n < ∑ d ∈ n.divisors, d := by
    have ha' : n < ∑ d ∈ n.properDivisors, d := weird.1
    omega
  have en : n = 315*(num [(317,a),(q,b),(u,i)]*v^j) := by
    change num [(3,2),(5,1),(7,1),(317,a),(q,b),(u,i),(v,j)] = _
    simp only [num,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  have es : ∑ d ∈ n.divisors, d = 624*(sig [(317,a),(q,b),(u,i)]*sigmaPE v j) := by
    rw [hsig]
    simp only [sig,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  have ab := abund
  rw [es,en] at ab
  rw [en] at hn
  obtain ⟨T,ht,eq⟩ := finish q a b u i v j mem ha hb hi hj qu uv hu hv hn ab
  rw [← en] at ht eq
  apply weird.2 (pseudoperfect_of_complement hpos abund ht ?_)
  rw [es]
  exact eq

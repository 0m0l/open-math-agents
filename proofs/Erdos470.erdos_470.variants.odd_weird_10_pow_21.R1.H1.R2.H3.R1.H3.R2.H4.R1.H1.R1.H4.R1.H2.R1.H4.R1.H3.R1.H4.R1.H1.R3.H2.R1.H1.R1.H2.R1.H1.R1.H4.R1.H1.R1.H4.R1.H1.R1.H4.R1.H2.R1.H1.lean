import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1.
Connective closing [(3,2,true),(5,3,false),(11,2,false)] 295 5 (10^21) given premises at p1 in {313, 331, 337} (rem=4) and p1 >= 399 (rem=5).
Dispatches p1 >= 399 and p1 in {313, 331, 337} directly to supplied hypotheses, restricting remaining p1 to 13 primes in [307, 397].
Under 10^21 only 12 base pairs (e5, e11) occur; all 12 cover [23, S0 - 23] and all small Delta < 23 except {2, 7, 22}.
Reuses Erdos470Boxes merged-interval subset-sum and symmetric prime-power lifting engine from proved sibling H3 to close all Delta not in {2, 22},
refutes Delta = 7 by parity of sigma(n), and eliminates Delta in {2, 22} via mod 3/5/11 constraints, primitive abundance (hPrim on m4),
and sentinel-bounded kernel verification over good165 (< 4622) and good15 (< 1034).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H3.lean (via repo)
-/



namespace Erdos470Boxes295H1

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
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
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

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


namespace Box295

private def ascB : List ℕ → Bool
  | x :: y :: ys => decide (x < y) && ascB (y :: ys)
  | _ => true

private lemma ascB_lt : ∀ {x : ℕ} {l : List ℕ}, ascB (x :: l) = true → ∀ z ∈ l, x < z
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (ascB_lt h.2 z hz)

private lemma ascB_tail : ∀ {x : ℕ} {l : List ℕ}, ascB (x :: l) = true → ascB l = true
  | _, [], _ => rfl
  | _, _ :: _, h => (Bool.and_eq_true _ _ ▸ h).2

private lemma ascB_drop : ∀ (n : ℕ) {l : List ℕ}, ascB l = true → ascB (l.drop n) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | n + 1, _ :: _xs, h => ascB_drop n (ascB_tail h)

private lemma nodup_of_ascB : ∀ {l : List ℕ}, ascB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (ascB_lt h x hx), ?_⟩
    exact nodup_of_ascB (ascB_tail h)

private def gapRun : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 23 ≤ U + 1) && gapRun (U + x) V xs

private lemma validIvs_gapRun : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ),
    ValidIvs S0 [(23, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun U V l = true →
    ValidIvs (S0 ∪ l.toFinset) [(23, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(23, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    have hv := validIvs_gapRun xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2
    intro iv hiv t h1 h2
    obtain ⟨Q, hQ, hs⟩ := hv iv hiv t h1 h2
    refine ⟨Q, hQ.trans ?_, hs⟩
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def mergeAsc : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeAsc xs (y :: ys)
    else y :: mergeAsc (x :: xs) ys
termination_by xs ys => xs.length + ys.length

private def mulPowAsc (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | k + 1 => mergeAsc (mulPowAsc p L k) (L.map (fun d => d * p ^ (k + 1)))

private def properDivsBase (e5 e11 : ℕ) : List ℕ :=
  let d0 := 9 * 5 ^ e5 * 11 ^ e11
  (mulPowAsc 11 (mulPowAsc 5 [1, 3, 9] e5) e11).filter (fun d => decide (d < d0))

private def checkBase (e5 e11 : ℕ) : Bool :=
  let ds := properDivsBase e5 e11
  let S := ds.sum
  let d0 := 9 * 5 ^ e5 * 11 ^ e11
  let lo := ds.filter (fun d => decide (d ≤ 200))
  let hi := ds.filter (fun d => !decide (d ≤ 200))
  let ivs := subsetSumIvs lo.reverse
  let U := lo.sum - 23
  ascB ds &&
  ds.all (fun d => decide (d0 % d = 0) && decide (d < d0)) &&
  decide (S + d0 = 13 * sigmaPE 5 e5 * sigmaPE 11 e11) &&
  decide (23 ≤ d0) &&
  decide (133599 ≤ S) &&
  decide (23 ≤ U) &&
  ivs.any (fun iv => decide (iv.1 ≤ 23) && decide (U ≤ iv.2)) &&
  gapRun U (S - 23) hi &&
  (List.range 23).all (fun t =>
    decide (t = 2) || decide (t = 7) || decide (t = 22) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def basePairs : List (ℕ × ℕ) :=
  [(3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 3), (7, 2)]

private lemma all_base_ok : basePairs.all (fun p => checkBase p.1 p.2) = true := by
  decide +kernel

private def hasDivIn (ps : List ℕ) (k : ℕ) : Bool :=
  ps.any (fun d => decide (d < k) && k % d == 0)

private lemma hasDivIn_false {ps : List ℕ} (hps : ∀ d ∈ ps, 2 ≤ d) {k : ℕ} (hk : k.Prime) :
    hasDivIn ps k = false := by
  unfold hasDivIn
  rw [List.any_eq_false]
  intro d hd hc
  have hd2 := hps d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hk.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hc.2) with h1 | h1 <;> omega

private def ps19 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private def ps31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
private def ps67 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private lemma ps19_ge2 : ∀ d ∈ ps19, 2 ≤ d := by decide
private lemma ps31_ge2 : ∀ d ∈ ps31, 2 ≤ d := by decide
private lemma ps67_ge2 : ∀ d ∈ ps67, 2 ≤ d := by decide

private def omitted13 : List ℕ := [307, 311, 317, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]
private def good165 : List ℕ := [313, 331, 337, 367, 397, 421, 433, 457, 463, 487, 523, 541, 547, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 991, 997, 1021, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1237, 1291, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1657, 1663, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2251, 2281, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2557, 2593, 2647, 2671, 2677, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3547, 3571, 3583, 3613, 3631, 3637, 3643, 3691, 3697, 3727, 3733, 3793, 3823, 3847, 3853, 3877, 3907, 3931, 3943, 3967, 4021, 4027, 4051, 4057, 4093, 4111, 4153, 4177, 4231, 4243, 4261, 4273, 4297, 4327, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513, 4561, 4567, 4591, 4603, 4621, 4651, 4657, 4723, 4783, 4801, 4813, 4831]
private def good15 : List ℕ := [307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033]

private lemma prime_295_398 {p : ℕ} (hp : p.Prime) (h1 : 295 ≤ p) (h2 : p < 399)
    (hn1 : p ≠ 313) (hn2 : p ≠ 331) (hn3 : p ≠ 337) : p ∈ omitted13 := by
  have hall : (List.range' 295 104).all
      (fun k => hasDivIn ps19 k || decide (k = 313) || decide (k = 331) || decide (k = 337) || omitted13.contains k) = true := by
    decide +kernel
  have hmem : p ∈ List.range' 295 104 := List.mem_range'_1.mpr ⟨h1, by omega⟩
  have h := List.all_eq_true.mp hall p hmem
  rw [hasDivIn_false ps19_ge2 hp] at h
  simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | rfl) | hc
  · exact absurd rfl hn1
  · exact absurd rfl hn2
  · exact absurd rfl hn3
  · exact List.contains_iff_mem.mp hc

private lemma mem_good165 {p : ℕ} (hp : p.Prime) (h1 : 307 ≤ p) (h2 : p < 4900)
    (hm3 : p % 3 ≠ 2) (hm5 : p % 5 ≠ 4) (hm11 : p % 11 ≠ 10) : p ∈ good165 := by
  have hall : (List.range' 307 4593).all
      (fun k => decide (k % 3 = 2) || decide (k % 5 = 4) || decide (k % 11 = 10) ||
        hasDivIn ps67 k || good165.contains k) = true := by
    decide +kernel
  have hmem : p ∈ List.range' 307 4593 := List.mem_range'_1.mpr ⟨h1, by omega⟩
  have h := List.all_eq_true.mp hall p hmem
  rw [hasDivIn_false ps67_ge2 hp] at h
  simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h3 | h5) | h11) | hc
  · exact absurd h3 hm3
  · exact absurd h5 hm5
  · exact absurd h11 hm11
  · exact List.contains_iff_mem.mp hc

private lemma mem_good15 {p : ℕ} (hp : p.Prime) (h1 : 307 ≤ p) (h2 : p < 1050)
    (hm3 : p % 3 ≠ 2) (hm5 : p % 5 ≠ 4) : p ∈ good15 := by
  have hall : (List.range' 307 743).all
      (fun k => decide (k % 3 = 2) || decide (k % 5 = 4) ||
        hasDivIn ps31 k || good15.contains k) = true := by
    decide +kernel
  have hmem : p ∈ List.range' 307 743 := List.mem_range'_1.mpr ⟨h1, by omega⟩
  have h := List.all_eq_true.mp hall p hmem
  rw [hasDivIn_false ps31_ge2 hp] at h
  simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h3 | h5) | hc
  · exact absurd h3 hm3
  · exact absurd h5 hm5
  · exact List.contains_iff_mem.mp hc

private lemma good165_asc : ascB good165 = true := by decide +kernel
private lemma good15_asc : ascB good15 = true := by decide +kernel
private lemma good165_lt : ∀ x ∈ good165, x < 4900 := by decide +kernel
private lemma good15_lt : ∀ x ∈ good15, x < 1050 := by decide +kernel
private lemma good165_pos : ∀ x ∈ good165, 1 ≤ x := by decide +kernel
private lemma good15_pos : ∀ x ∈ good15, 1 ≤ x := by decide +kernel

private lemma mem_drop_of_gt : ∀ (n : ℕ) {l : List ℕ} {p : ℕ},
    p ∈ l → (∀ x ∈ l.take n, x < p) → p ∈ l.drop n
  | 0, _, _, hp, _ => hp
  | _ + 1, [], _, hp, _ => hp
  | n + 1, x :: xs, p, hp, hlt => by
    rcases List.mem_cons.mp hp with rfl | hpxs
    · exact False.elim (lt_irrefl p (hlt p List.mem_cons_self))
    · exact mem_drop_of_gt n hpxs (fun y hy => hlt y (List.mem_cons_of_mem x hy))

private lemma mem_of_drop {n : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l.drop n) : x ∈ l := by
  have h := List.take_append_drop n l
  rw [← h]
  exact List.mem_append_right _ hx

private lemma good165_ge_331 {p : ℕ} (hp : p.Prime) (hgt : 317 < p)
    (hm3 : p % 3 ≠ 2) (hm5 : p % 5 ≠ 4) (hm11 : p % 11 ≠ 10) : 331 ≤ p := by
  by_contra hlt
  have hmem := mem_good165 hp (by omega) (by omega) hm3 hm5 hm11
  have hall : good165.all (fun x => decide (x ≤ 317) || decide (331 ≤ x)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private lemma good165_ge_337 {p : ℕ} (hp : p.Prime) (hgt : 331 < p)
    (hm3 : p % 3 ≠ 2) (hm5 : p % 5 ≠ 4) (hm11 : p % 11 ≠ 10) : 337 ≤ p := by
  by_contra hlt
  have hmem := mem_good165 hp (by omega) (by omega) hm3 hm5 hm11
  have hall : good165.all (fun x => decide (x ≤ 331) || decide (337 ≤ x)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private lemma good165_ge_367 {p : ℕ} (hp : p.Prime) (hgt : 337 < p)
    (hm3 : p % 3 ≠ 2) (hm5 : p % 5 ≠ 4) (hm11 : p % 11 ≠ 10) : 367 ≤ p := by
  by_contra hlt
  have hmem := mem_good165 hp (by omega) (by omega) hm3 hm5 hm11
  have hall : good165.all (fun x => decide (x ≤ 337) || decide (367 ≤ x)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private lemma good165_ge_397 {p : ℕ} (hp : p.Prime) (hgt : 367 < p)
    (hm3 : p % 3 ≠ 2) (hm5 : p % 5 ≠ 4) (hm11 : p % 11 ≠ 10) : 397 ≤ p := by
  by_contra hlt
  have hmem := mem_good165 hp (by omega) (by omega) hm3 hm5 hm11
  have hall : good165.all (fun x => decide (x ≤ 367) || decide (397 ≤ x)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private def checkOneDelta (m4 s4 p4 delta : ℕ) (check11 : Bool) : Bool :=
  let D := 2 * m4 - s4
  if (s4 - delta) % D != 0 then true
  else
    let q := (s4 - delta) / D
    decide (q < p4 + 2) || decide (LIMIT ≤ m4 * q) ||
    decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 5 = 4) ||
    (check11 && decide (q % 11 = 10))

private def checkLeaf (m4 s4 p4 : ℕ) (check2 check11 : Bool) : Bool :=
  if decide (2 * m4 ≤ s4) then true
  else checkOneDelta m4 s4 p4 22 check11 && (!check2 || checkOneDelta m4 s4 p4 2 check11)

private def checkP4 (m3 s3 : ℕ) (check2 check11 : Bool) (B : ℕ) : List ℕ → Bool
  | [] => decide (LIMIT ≤ m3 * B * (B + 2)) || decide (s3 * (B + 1) * (B + 3) ≤ 2 * m3 * B * (B + 2))
  | p4 :: rest =>
    if decide (LIMIT ≤ m3 * p4 * (p4 + 2)) || decide (s3 * (p4 + 1) * (p4 + 3) ≤ 2 * m3 * p4 * (p4 + 2)) then true
    else checkLeaf (m3 * p4) (s3 * (p4 + 1)) p4 check2 check11 && checkP4 m3 s3 check2 check11 B rest

private def checkP3 (m2 s2 : ℕ) (check2 check11 : Bool) (B : ℕ) : List ℕ → Bool
  | [] => decide (LIMIT ≤ m2 * B * (B + 2) * (B + 4)) ||
      decide (s2 * (B + 1) * (B + 3) * (B + 5) ≤ 2 * m2 * B * (B + 2) * (B + 4))
  | p3 :: rest =>
    if decide (LIMIT ≤ m2 * p3 * (p3 + 2) * (p3 + 4)) ||
       decide (s2 * (p3 + 1) * (p3 + 3) * (p3 + 5) ≤ 2 * m2 * p3 * (p3 + 2) * (p3 + 4)) then true
    else checkP4 (m2 * p3) (s2 * (p3 + 1)) check2 check11 B rest && checkP3 m2 s2 check2 check11 B rest

private def checkP2 (m1 s1 : ℕ) (check2 check11 : Bool) (B : ℕ) : List ℕ → Bool
  | [] => decide (LIMIT ≤ m1 * B * (B + 2) * (B + 4) * (B + 6)) ||
      decide (s1 * (B + 1) * (B + 3) * (B + 5) * (B + 7) ≤ 2 * m1 * B * (B + 2) * (B + 4) * (B + 6))
  | p2 :: rest =>
    if decide (LIMIT ≤ m1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
       decide (s1 * (p2 + 1) * (p2 + 3) * (p2 + 5) * (p2 + 7) ≤ 2 * m1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) then true
    else checkP3 (m1 * p2) (s1 * (p2 + 1)) check2 check11 B rest && checkP2 m1 s1 check2 check11 B rest

private lemma checkP2_cons {m1 s1 p2 : ℕ} {check2 check11 : Bool} {B : ℕ} {rest : List ℕ}
    (h1 : checkP3 (m1 * p2) (s1 * (p2 + 1)) check2 check11 B rest = true)
    (h2 : checkP2 m1 s1 check2 check11 B rest = true) :
    checkP2 m1 s1 check2 check11 B (p2 :: rest) = true := by
  unfold checkP2
  split_ifs
  · rfl
  · simp [h1, h2]

private lemma mul_succ_le {b x : ℕ} (h : b ≤ x) : (x + 1) * b ≤ (b + 1) * x := by
  nlinarith

private lemma ab_mono_2 {m3 s3 b p4 p5 : ℕ} (hb : 1 ≤ b) (hp4 : b ≤ p4) (hp5 : p4 + 2 ≤ p5)
    (h : s3 * (b + 1) * (b + 3) ≤ 2 * m3 * b * (b + 2)) :
    s3 * (p4 + 1) * (p5 + 1) ≤ 2 * m3 * p4 * p5 := by
  have h1 : (p4 + 1) * b ≤ (b + 1) * p4 := mul_succ_le hp4
  have h2 : (p5 + 1) * (b + 2) ≤ (b + 3) * p5 := mul_succ_le (by omega)
  have hm := Nat.mul_le_mul h1 h2
  have hpos : 0 < b * (b + 2) := by positivity
  have hmul : (s3 * (p4 + 1) * (p5 + 1)) * (b * (b + 2)) ≤ (2 * m3 * p4 * p5) * (b * (b + 2)) := by
    calc (s3 * (p4 + 1) * (p5 + 1)) * (b * (b + 2))
        = s3 * (((p4 + 1) * b) * ((p5 + 1) * (b + 2))) := by ring
      _ ≤ s3 * (((b + 1) * p4) * ((b + 3) * p5)) := Nat.mul_le_mul_left s3 hm
      _ = (s3 * (b + 1) * (b + 3)) * (p4 * p5) := by ring
      _ ≤ (2 * m3 * b * (b + 2)) * (p4 * p5) := Nat.mul_le_mul_right _ h
      _ = (2 * m3 * p4 * p5) * (b * (b + 2)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma ab_mono_3 {m2 s2 b p3 p4 p5 : ℕ} (hb : 1 ≤ b) (hp3 : b ≤ p3)
    (hp4 : p3 + 2 ≤ p4) (hp5 : p4 + 2 ≤ p5)
    (h : s2 * (b + 1) * (b + 3) * (b + 5) ≤ 2 * m2 * b * (b + 2) * (b + 4)) :
    s2 * (p3 + 1) * (p4 + 1) * (p5 + 1) ≤ 2 * m2 * p3 * p4 * p5 := by
  have h1 : (p3 + 1) * b ≤ (b + 1) * p3 := mul_succ_le hp3
  have h2 : (p4 + 1) * (b + 2) ≤ (b + 3) * p4 := mul_succ_le (by omega)
  have h3 : (p5 + 1) * (b + 4) ≤ (b + 5) * p5 := mul_succ_le (by omega)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hpos : 0 < b * (b + 2) * (b + 4) := by positivity
  have hmul : (s2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) * (b * (b + 2) * (b + 4)) ≤
      (2 * m2 * p3 * p4 * p5) * (b * (b + 2) * (b + 4)) := by
    calc (s2 * (p3 + 1) * (p4 + 1) * (p5 + 1)) * (b * (b + 2) * (b + 4))
        = s2 * ((((p3 + 1) * b) * ((p4 + 1) * (b + 2))) * ((p5 + 1) * (b + 4))) := by ring
      _ ≤ s2 * ((((b + 1) * p3) * ((b + 3) * p4)) * ((b + 5) * p5)) := Nat.mul_le_mul_left s2 hm
      _ = (s2 * (b + 1) * (b + 3) * (b + 5)) * (p3 * p4 * p5) := by ring
      _ ≤ (2 * m2 * b * (b + 2) * (b + 4)) * (p3 * p4 * p5) := Nat.mul_le_mul_right _ h
      _ = (2 * m2 * p3 * p4 * p5) * (b * (b + 2) * (b + 4)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma ab_mono_4 {m1 s1 b p2 p3 p4 p5 : ℕ} (hb : 1 ≤ b) (hp2 : b ≤ p2)
    (hp3 : p2 + 2 ≤ p3) (hp4 : p3 + 2 ≤ p4) (hp5 : p4 + 2 ≤ p5)
    (h : s1 * (b + 1) * (b + 3) * (b + 5) * (b + 7) ≤ 2 * m1 * b * (b + 2) * (b + 4) * (b + 6)) :
    s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) ≤ 2 * m1 * p2 * p3 * p4 * p5 := by
  have h1 : (p2 + 1) * b ≤ (b + 1) * p2 := mul_succ_le hp2
  have h2 : (p3 + 1) * (b + 2) ≤ (b + 3) * p3 := mul_succ_le (by omega)
  have h3 : (p4 + 1) * (b + 4) ≤ (b + 5) * p4 := mul_succ_le (by omega)
  have h4 : (p5 + 1) * (b + 6) ≤ (b + 7) * p5 := mul_succ_le (by omega)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hpos : 0 < b * (b + 2) * (b + 4) * (b + 6) := by positivity
  have hmul : (s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) * (b * (b + 2) * (b + 4) * (b + 6)) ≤
      (2 * m1 * p2 * p3 * p4 * p5) * (b * (b + 2) * (b + 4) * (b + 6)) := by
    calc (s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) * (b * (b + 2) * (b + 4) * (b + 6))
        = s1 * (((((p2 + 1) * b) * ((p3 + 1) * (b + 2))) * ((p4 + 1) * (b + 4))) * ((p5 + 1) * (b + 6))) := by ring
      _ ≤ s1 * (((((b + 1) * p2) * ((b + 3) * p3)) * ((b + 5) * p4)) * ((b + 7) * p5)) := Nat.mul_le_mul_left s1 hm
      _ = (s1 * (b + 1) * (b + 3) * (b + 5) * (b + 7)) * (p2 * p3 * p4 * p5) := by ring
      _ ≤ (2 * m1 * b * (b + 2) * (b + 4) * (b + 6)) * (p2 * p3 * p4 * p5) := Nat.mul_le_mul_right _ h
      _ = (2 * m1 * p2 * p3 * p4 * p5) * (b * (b + 2) * (b + 4) * (b + 6)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma checkOneDelta_sound {m4 s4 p4 p5 delta : ℕ} {check11 : Bool}
    (hchk : checkOneDelta m4 s4 p4 delta check11 = true)
    (hdef : s4 < 2 * m4)
    (heq : s4 * (p5 + 1) = 2 * m4 * p5 + delta)
    (hp45 : p4 + 2 ≤ p5) (hn : m4 * p5 < LIMIT)
    (hodd : p5 % 2 = 1) (hm3 : p5 % 3 ≠ 2) (hm5 : p5 % 5 ≠ 4)
    (hm11 : check11 = true → p5 % 11 ≠ 10) : False := by
  unfold checkOneDelta at hchk
  set D := 2 * m4 - s4
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp5 : D * p5 = s4 - delta := by
    have h1 : D * p5 + s4 * p5 = 2 * m4 * p5 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : s4 * p5 + s4 = 2 * m4 * p5 + delta := by linarith
    omega
  have hmod0 : (s4 - delta) % D = 0 := by
    rw [← hDp5, Nat.mul_mod_right]
  have hdiv : (s4 - delta) / D = p5 := by
    rw [← hDp5, Nat.mul_div_right _ hD_pos]
  have hchk' : (if ((s4 - delta) % D != 0) = true then true
      else
        let q := (s4 - delta) / D
        decide (q < p4 + 2) || decide (LIMIT ≤ m4 * q) ||
        decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 5 = 4) ||
        (check11 && decide (q % 11 = 10))) = true := hchk
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hchk'
  rcases hchk' with (((((h1 | h2) | h3) | h4) | h5) | ⟨hc11, h6⟩)
  · omega
  · omega
  · omega
  · exact hm3 h4
  · exact hm5 h5
  · exact hm11 hc11 h6

private lemma checkLeaf_sound {m4 s4 p4 p5 Δ : ℕ} {check2 check11 : Bool}
    (hchk : checkLeaf m4 s4 p4 check2 check11 = true)
    (hdef : s4 < 2 * m4)
    (hΔ : Δ = 22 ∨ (check2 = true ∧ Δ = 2))
    (heq : s4 * (p5 + 1) = 2 * m4 * p5 + Δ)
    (hp45 : p4 + 2 ≤ p5) (hn : m4 * p5 < LIMIT)
    (hodd : p5 % 2 = 1) (hm3 : p5 % 3 ≠ 2) (hm5 : p5 % 5 ≠ 4)
    (hm11 : check11 = true → p5 % 11 ≠ 10) : False := by
  unfold checkLeaf at hchk
  rw [show decide (2 * m4 ≤ s4) = false by simp; omega] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hΔ with rfl | ⟨hc2, rfl⟩
  · exact checkOneDelta_sound hchk.1 hdef heq hp45 hn hodd hm3 hm5 hm11
  · have h2 := hchk.2
    rw [hc2] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact checkOneDelta_sound h2 hdef heq hp45 hn hodd hm3 hm5 hm11

private lemma checkP4_sound {m3 s3 B : ℕ} {check2 check11 : Bool} (hB1 : 1 ≤ B) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, x < B) → (∀ x ∈ L, 1 ≤ x) →
    checkP4 m3 s3 check2 check11 B L = true →
    ∀ {p4 p5 Δ : ℕ},
    (p4 ∈ L ∨ B ≤ p4) →
    p4 + 2 ≤ p5 → m3 * p4 * p5 < LIMIT →
    2 * (m3 * p4 * p5) < s3 * (p4 + 1) * (p5 + 1) →
    s3 * (p4 + 1) < 2 * (m3 * p4) →
    (Δ = 22 ∨ (check2 = true ∧ Δ = 2)) →
    s3 * (p4 + 1) * (p5 + 1) = 2 * (m3 * p4) * p5 + Δ →
    p5 % 2 = 1 → p5 % 3 ≠ 2 → p5 % 5 ≠ 4 → (check11 = true → p5 % 11 ≠ 10) → False
  | [], _, _, _, hchk, p4, p5, _, hp4, hp45, hn, hab, _, _, _, _, _, _, _ => by
    have hBp4 : B ≤ p4 := by
      rcases hp4 with h | h
      · simp at h
      · exact h
    unfold checkP4 at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsize | hr
    · have : m3 * B * (B + 2) ≤ m3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m3 hBp4) (by omega)
      omega
    · have := ab_mono_2 hB1 hBp4 hp45 hr
      have : 2 * (m3 * p4 * p5) = 2 * m3 * p4 * p5 := by ring
      omega
  | c :: rest, hasc, hltB, hpos, hchk, p4, p5, Δ, hp4, hp45, hn, hab, hdef, hΔ, heq, hodd, hm3, hm5, hm11 => by
    have hc_le : c ≤ p4 := by
      rcases hp4 with hmem | hB
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (ascB_lt hasc p4 hrest)
      · exact le_trans (le_of_lt (hltB c List.mem_cons_self)) hB
    unfold checkP4 at hchk
    by_cases hstop : (decide (LIMIT ≤ m3 * c * (c + 2)) ||
        decide (s3 * (c + 1) * (c + 3) ≤ 2 * m3 * c * (c + 2))) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hsize | hr
      · have : m3 * c * (c + 2) ≤ m3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m3 hc_le) (by omega)
        omega
      · have := ab_mono_2 (hpos c List.mem_cons_self) hc_le hp45 hr
        have : 2 * (m3 * p4 * p5) = 2 * m3 * p4 * p5 := by ring
        omega
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hpc : p4 = c
      · subst hpc
        exact checkLeaf_sound hchk.1 hdef hΔ heq hp45 hn hodd hm3 hm5 hm11
      · have hp4' : p4 ∈ rest ∨ B ≤ p4 := by
          rcases hp4 with hmem | hB
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hpc
            · exact Or.inl hrest
          · exact Or.inr hB
        exact checkP4_sound hB1 rest (ascB_tail hasc)
          (fun x hx => hltB x (List.mem_cons_of_mem c hx))
          (fun x hx => hpos x (List.mem_cons_of_mem c hx))
          hchk.2 hp4' hp45 hn hab hdef hΔ heq hodd hm3 hm5 hm11

private lemma checkP3_sound {m2 s2 B : ℕ} {check2 check11 : Bool} (hB1 : 1 ≤ B) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, x < B) → (∀ x ∈ L, 1 ≤ x) →
    checkP3 m2 s2 check2 check11 B L = true →
    ∀ {p3 p4 p5 Δ : ℕ},
    (p3 ∈ L ∨ B ≤ p3) → (p4 ∈ L ∨ B ≤ p4) →
    p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → m2 * p3 * p4 * p5 < LIMIT →
    2 * (m2 * p3 * p4 * p5) < s2 * (p3 + 1) * (p4 + 1) * (p5 + 1) →
    s2 * (p3 + 1) * (p4 + 1) < 2 * (m2 * p3 * p4) →
    (Δ = 22 ∨ (check2 = true ∧ Δ = 2)) →
    s2 * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (m2 * p3 * p4) * p5 + Δ →
    p5 % 2 = 1 → p5 % 3 ≠ 2 → p5 % 5 ≠ 4 → (check11 = true → p5 % 11 ≠ 10) → False
  | [], _, _, _, hchk, p3, p4, p5, _, hp3, _, hp34, hp45, hn, hab, _, _, _, _, _, _, _ => by
    have hBp3 : B ≤ p3 := by
      rcases hp3 with h | h
      · simp at h
      · exact h
    unfold checkP3 at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsize | hr
    · have : m2 * B * (B + 2) * (B + 4) ≤ m2 * p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m2 hBp3) (by omega)) (by omega)
      omega
    · have := ab_mono_3 hB1 hBp3 hp34 hp45 hr
      have : 2 * (m2 * p3 * p4 * p5) = 2 * m2 * p3 * p4 * p5 := by ring
      omega
  | c :: rest, hasc, hltB, hpos, hchk, p3, p4, p5, Δ, hp3, hp4, hp34, hp45, hn, hab, hdef, hΔ, heq, hodd, hm3, hm5, hm11 => by
    have hc_le : c ≤ p3 := by
      rcases hp3 with hmem | hB
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (ascB_lt hasc p3 hrest)
      · exact le_trans (le_of_lt (hltB c List.mem_cons_self)) hB
    unfold checkP3 at hchk
    by_cases hstop : (decide (LIMIT ≤ m2 * c * (c + 2) * (c + 4)) ||
        decide (s2 * (c + 1) * (c + 3) * (c + 5) ≤ 2 * m2 * c * (c + 2) * (c + 4))) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hsize | hr
      · have : m2 * c * (c + 2) * (c + 4) ≤ m2 * p3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m2 hc_le) (by omega)) (by omega)
        omega
      · have := ab_mono_3 (hpos c List.mem_cons_self) hc_le hp34 hp45 hr
        have : 2 * (m2 * p3 * p4 * p5) = 2 * m2 * p3 * p4 * p5 := by ring
        omega
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      have hp4' : p4 ∈ rest ∨ B ≤ p4 := by
        rcases hp4 with hmem | hB
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hB
      by_cases hpc : p3 = c
      · subst hpc
        exact checkP4_sound hB1 rest (ascB_tail hasc)
          (fun x hx => hltB x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          hchk.1 hp4' hp45 hn hab hdef hΔ heq hodd hm3 hm5 hm11
      · have hp3' : p3 ∈ rest ∨ B ≤ p3 := by
          rcases hp3 with hmem | hB
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hpc
            · exact Or.inl hrest
          · exact Or.inr hB
        exact checkP3_sound hB1 rest (ascB_tail hasc)
          (fun x hx => hltB x (List.mem_cons_of_mem c hx))
          (fun x hx => hpos x (List.mem_cons_of_mem c hx))
          hchk.2 hp3' hp4' hp34 hp45 hn hab hdef hΔ heq hodd hm3 hm5 hm11

private lemma checkP2_sound {m1 s1 B : ℕ} {check2 check11 : Bool} (hB1 : 1 ≤ B) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, x < B) → (∀ x ∈ L, 1 ≤ x) →
    checkP2 m1 s1 check2 check11 B L = true →
    ∀ {p2 p3 p4 p5 Δ : ℕ},
    (p2 ∈ L ∨ B ≤ p2) → (p3 ∈ L ∨ B ≤ p3) → (p4 ∈ L ∨ B ≤ p4) →
    p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → m1 * p2 * p3 * p4 * p5 < LIMIT →
    2 * (m1 * p2 * p3 * p4 * p5) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
    s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (m1 * p2 * p3 * p4) →
    (Δ = 22 ∨ (check2 = true ∧ Δ = 2)) →
    s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (m1 * p2 * p3 * p4) * p5 + Δ →
    p5 % 2 = 1 → p5 % 3 ≠ 2 → p5 % 5 ≠ 4 → (check11 = true → p5 % 11 ≠ 10) → False
  | [], _, _, _, hchk, p2, p3, p4, p5, _, hp2, _, _, hp23, hp34, hp45, hn, hab, _, _, _, _, _, _, _ => by
    have hBp2 : B ≤ p2 := by
      rcases hp2 with h | h
      · simp at h
      · exact h
    unfold checkP2 at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsize | hr
    · have : m1 * B * (B + 2) * (B + 4) * (B + 6) ≤ m1 * p2 * p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hBp2) (by omega)) (by omega)) (by omega)
      omega
    · have := ab_mono_4 hB1 hBp2 hp23 hp34 hp45 hr
      have : 2 * (m1 * p2 * p3 * p4 * p5) = 2 * m1 * p2 * p3 * p4 * p5 := by ring
      omega
  | c :: rest, hasc, hltB, hpos, hchk, p2, p3, p4, p5, Δ, hp2, hp3, hp4, hp23, hp34, hp45, hn, hab, hdef, hΔ, heq, hodd, hm3, hm5, hm11 => by
    have hc_le : c ≤ p2 := by
      rcases hp2 with hmem | hB
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (ascB_lt hasc p2 hrest)
      · exact le_trans (le_of_lt (hltB c List.mem_cons_self)) hB
    unfold checkP2 at hchk
    by_cases hstop : (decide (LIMIT ≤ m1 * c * (c + 2) * (c + 4) * (c + 6)) ||
        decide (s1 * (c + 1) * (c + 3) * (c + 5) * (c + 7) ≤ 2 * m1 * c * (c + 2) * (c + 4) * (c + 6))) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hsize | hr
      · have : m1 * c * (c + 2) * (c + 4) * (c + 6) ≤ m1 * p2 * p3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hc_le) (by omega)) (by omega)) (by omega)
        omega
      · have := ab_mono_4 (hpos c List.mem_cons_self) hc_le hp23 hp34 hp45 hr
        have : 2 * (m1 * p2 * p3 * p4 * p5) = 2 * m1 * p2 * p3 * p4 * p5 := by ring
        omega
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      have hp3' : p3 ∈ rest ∨ B ≤ p3 := by
        rcases hp3 with hmem | hB
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hB
      have hp4' : p4 ∈ rest ∨ B ≤ p4 := by
        rcases hp4 with hmem | hB
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hB
      by_cases hpc : p2 = c
      · subst hpc
        exact checkP3_sound hB1 rest (ascB_tail hasc)
          (fun x hx => hltB x (List.mem_cons_of_mem _ hx))
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          hchk.1 hp3' hp4' hp34 hp45 hn hab hdef hΔ heq hodd hm3 hm5 hm11
      · have hp2' : p2 ∈ rest ∨ B ≤ p2 := by
          rcases hp2 with hmem | hB
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hpc
            · exact Or.inl hrest
          · exact Or.inr hB
        exact checkP2_sound hB1 rest (ascB_tail hasc)
          (fun x hx => hltB x (List.mem_cons_of_mem c hx))
          (fun x hx => hpos x (List.mem_cons_of_mem c hx))
          hchk.2 hp2' hp3' hp4' hp23 hp34 hp45 hn hab hdef hΔ heq hodd hm3 hm5 hm11

private def cert_e4_311_list : List ℕ := good165.drop 0
private def cert_e4_311_p_0 : PLift (checkP3 (65830730625 * 313) (131028414517 * (313 + 1)) false true 4900 (good165.drop 1) = true) := ⟨by decide +kernel⟩
private def cert_e4_311_p_1 : PLift (checkP3 (65830730625 * 331) (131028414517 * (331 + 1)) false true 4900 (good165.drop 2) = true) := ⟨by decide +kernel⟩
private def cert_e4_311_p_2 : PLift (checkP3 (65830730625 * 337) (131028414517 * (337 + 1)) false true 4900 (good165.drop 3) = true) := ⟨by decide +kernel⟩
private def cert_e4_311_tail : PLift (checkP2 65830730625 131028414517 false true 4900 (good165.drop 3) = true) := ⟨by decide +kernel⟩
private lemma cert_e4_311_ok : checkP2 65830730625 131028414517 false true 4900 (good165.drop 0) = true :=
  checkP2_cons cert_e4_311_p_0.down (checkP2_cons cert_e4_311_p_1.down (checkP2_cons cert_e4_311_p_2.down (cert_e4_311_tail.down)))
private def cert_e4_367_list : List ℕ := good165.drop 4
private def cert_e4_367_p_0 : PLift (checkP3 (249789375 * 397) (496928432 * (397 + 1)) false true 4900 (good165.drop 5) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_1 : PLift (checkP3 (249789375 * 421) (496928432 * (421 + 1)) false true 4900 (good165.drop 6) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_2 : PLift (checkP3 (249789375 * 433) (496928432 * (433 + 1)) false true 4900 (good165.drop 7) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_3 : PLift (checkP3 (249789375 * 457) (496928432 * (457 + 1)) false true 4900 (good165.drop 8) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_4 : PLift (checkP3 (249789375 * 463) (496928432 * (463 + 1)) false true 4900 (good165.drop 9) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_5 : PLift (checkP3 (249789375 * 487) (496928432 * (487 + 1)) false true 4900 (good165.drop 10) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_6 : PLift (checkP3 (249789375 * 523) (496928432 * (523 + 1)) false true 4900 (good165.drop 11) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_7 : PLift (checkP3 (249789375 * 541) (496928432 * (541 + 1)) false true 4900 (good165.drop 12) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_8 : PLift (checkP3 (249789375 * 547) (496928432 * (547 + 1)) false true 4900 (good165.drop 13) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_9 : PLift (checkP3 (249789375 * 577) (496928432 * (577 + 1)) false true 4900 (good165.drop 14) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_10 : PLift (checkP3 (249789375 * 601) (496928432 * (601 + 1)) false true 4900 (good165.drop 15) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_11 : PLift (checkP3 (249789375 * 607) (496928432 * (607 + 1)) false true 4900 (good165.drop 16) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_12 : PLift (checkP3 (249789375 * 613) (496928432 * (613 + 1)) false true 4900 (good165.drop 17) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_13 : PLift (checkP3 (249789375 * 631) (496928432 * (631 + 1)) false true 4900 (good165.drop 18) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_14 : PLift (checkP3 (249789375 * 643) (496928432 * (643 + 1)) false true 4900 (good165.drop 19) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_15 : PLift (checkP3 (249789375 * 661) (496928432 * (661 + 1)) false true 4900 (good165.drop 20) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_16 : PLift (checkP3 (249789375 * 673) (496928432 * (673 + 1)) false true 4900 (good165.drop 21) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_17 : PLift (checkP3 (249789375 * 691) (496928432 * (691 + 1)) false true 4900 (good165.drop 22) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_18 : PLift (checkP3 (249789375 * 727) (496928432 * (727 + 1)) false true 4900 (good165.drop 23) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_p_19 : PLift (checkP3 (249789375 * 733) (496928432 * (733 + 1)) false true 4900 (good165.drop 24) = true) := ⟨by decide +kernel⟩
private def cert_e4_367_tail : PLift (checkP2 249789375 496928432 false true 4900 (good165.drop 24) = true) := ⟨by decide +kernel⟩
private lemma cert_e4_367_ok : checkP2 249789375 496928432 false true 4900 (good165.drop 4) = true :=
  checkP2_cons cert_e4_367_p_0.down (checkP2_cons cert_e4_367_p_1.down (checkP2_cons cert_e4_367_p_2.down (checkP2_cons cert_e4_367_p_3.down (checkP2_cons cert_e4_367_p_4.down (checkP2_cons cert_e4_367_p_5.down (checkP2_cons cert_e4_367_p_6.down (checkP2_cons cert_e4_367_p_7.down (checkP2_cons cert_e4_367_p_8.down (checkP2_cons cert_e4_367_p_9.down (checkP2_cons cert_e4_367_p_10.down (checkP2_cons cert_e4_367_p_11.down (checkP2_cons cert_e4_367_p_12.down (checkP2_cons cert_e4_367_p_13.down (checkP2_cons cert_e4_367_p_14.down (checkP2_cons cert_e4_367_p_15.down (checkP2_cons cert_e4_367_p_16.down (checkP2_cons cert_e4_367_p_17.down (checkP2_cons cert_e4_367_p_18.down (checkP2_cons cert_e4_367_p_19.down (cert_e4_367_tail.down))))))))))))))))))))
private def cert_e4_397_list : List ℕ := good165.drop 5
private def cert_e4_397_p_0 : PLift (checkP3 (270208125 * 421) (537438902 * (421 + 1)) false true 4900 (good165.drop 6) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_1 : PLift (checkP3 (270208125 * 433) (537438902 * (433 + 1)) false true 4900 (good165.drop 7) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_2 : PLift (checkP3 (270208125 * 457) (537438902 * (457 + 1)) false true 4900 (good165.drop 8) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_3 : PLift (checkP3 (270208125 * 463) (537438902 * (463 + 1)) false true 4900 (good165.drop 9) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_4 : PLift (checkP3 (270208125 * 487) (537438902 * (487 + 1)) false true 4900 (good165.drop 10) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_5 : PLift (checkP3 (270208125 * 523) (537438902 * (523 + 1)) false true 4900 (good165.drop 11) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_6 : PLift (checkP3 (270208125 * 541) (537438902 * (541 + 1)) false true 4900 (good165.drop 12) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_7 : PLift (checkP3 (270208125 * 547) (537438902 * (547 + 1)) false true 4900 (good165.drop 13) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_8 : PLift (checkP3 (270208125 * 577) (537438902 * (577 + 1)) false true 4900 (good165.drop 14) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_9 : PLift (checkP3 (270208125 * 601) (537438902 * (601 + 1)) false true 4900 (good165.drop 15) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_10 : PLift (checkP3 (270208125 * 607) (537438902 * (607 + 1)) false true 4900 (good165.drop 16) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_11 : PLift (checkP3 (270208125 * 613) (537438902 * (613 + 1)) false true 4900 (good165.drop 17) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_12 : PLift (checkP3 (270208125 * 631) (537438902 * (631 + 1)) false true 4900 (good165.drop 18) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_13 : PLift (checkP3 (270208125 * 643) (537438902 * (643 + 1)) false true 4900 (good165.drop 19) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_14 : PLift (checkP3 (270208125 * 661) (537438902 * (661 + 1)) false true 4900 (good165.drop 20) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_15 : PLift (checkP3 (270208125 * 673) (537438902 * (673 + 1)) false true 4900 (good165.drop 21) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_p_16 : PLift (checkP3 (270208125 * 691) (537438902 * (691 + 1)) false true 4900 (good165.drop 22) = true) := ⟨by decide +kernel⟩
private def cert_e4_397_tail : PLift (checkP2 270208125 537438902 false true 4900 (good165.drop 22) = true) := ⟨by decide +kernel⟩
private lemma cert_e4_397_ok : checkP2 270208125 537438902 false true 4900 (good165.drop 5) = true :=
  checkP2_cons cert_e4_397_p_0.down (checkP2_cons cert_e4_397_p_1.down (checkP2_cons cert_e4_397_p_2.down (checkP2_cons cert_e4_397_p_3.down (checkP2_cons cert_e4_397_p_4.down (checkP2_cons cert_e4_397_p_5.down (checkP2_cons cert_e4_397_p_6.down (checkP2_cons cert_e4_397_p_7.down (checkP2_cons cert_e4_397_p_8.down (checkP2_cons cert_e4_397_p_9.down (checkP2_cons cert_e4_397_p_10.down (checkP2_cons cert_e4_397_p_11.down (checkP2_cons cert_e4_397_p_12.down (checkP2_cons cert_e4_397_p_13.down (checkP2_cons cert_e4_397_p_14.down (checkP2_cons cert_e4_397_p_15.down (checkP2_cons cert_e4_397_p_16.down (cert_e4_397_tail.down)))))))))))))))))
private def cert_e6_307_list : List ℕ := good165.drop 0
private def cert_e6_307_p_0 : PLift (checkP3 (5223796875 * 313) (10400882492 * (313 + 1)) false true 4900 (good165.drop 1) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_1 : PLift (checkP3 (5223796875 * 331) (10400882492 * (331 + 1)) false true 4900 (good165.drop 2) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_2 : PLift (checkP3 (5223796875 * 337) (10400882492 * (337 + 1)) false true 4900 (good165.drop 3) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_3 : PLift (checkP3 (5223796875 * 367) (10400882492 * (367 + 1)) false true 4900 (good165.drop 4) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_4 : PLift (checkP3 (5223796875 * 397) (10400882492 * (397 + 1)) false true 4900 (good165.drop 5) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_5 : PLift (checkP3 (5223796875 * 421) (10400882492 * (421 + 1)) false true 4900 (good165.drop 6) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_6 : PLift (checkP3 (5223796875 * 433) (10400882492 * (433 + 1)) false true 4900 (good165.drop 7) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_7 : PLift (checkP3 (5223796875 * 457) (10400882492 * (457 + 1)) false true 4900 (good165.drop 8) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_8 : PLift (checkP3 (5223796875 * 463) (10400882492 * (463 + 1)) false true 4900 (good165.drop 9) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_9 : PLift (checkP3 (5223796875 * 487) (10400882492 * (487 + 1)) false true 4900 (good165.drop 10) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_10 : PLift (checkP3 (5223796875 * 523) (10400882492 * (523 + 1)) false true 4900 (good165.drop 11) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_11 : PLift (checkP3 (5223796875 * 541) (10400882492 * (541 + 1)) false true 4900 (good165.drop 12) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_12 : PLift (checkP3 (5223796875 * 547) (10400882492 * (547 + 1)) false true 4900 (good165.drop 13) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_13 : PLift (checkP3 (5223796875 * 577) (10400882492 * (577 + 1)) false true 4900 (good165.drop 14) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_14 : PLift (checkP3 (5223796875 * 601) (10400882492 * (601 + 1)) false true 4900 (good165.drop 15) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_15 : PLift (checkP3 (5223796875 * 607) (10400882492 * (607 + 1)) false true 4900 (good165.drop 16) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_16 : PLift (checkP3 (5223796875 * 613) (10400882492 * (613 + 1)) false true 4900 (good165.drop 17) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_17 : PLift (checkP3 (5223796875 * 631) (10400882492 * (631 + 1)) false true 4900 (good165.drop 18) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_p_18 : PLift (checkP3 (5223796875 * 643) (10400882492 * (643 + 1)) false true 4900 (good165.drop 19) = true) := ⟨by decide +kernel⟩
private def cert_e6_307_tail : PLift (checkP2 5223796875 10400882492 false true 4900 (good165.drop 19) = true) := ⟨by decide +kernel⟩
private lemma cert_e6_307_ok : checkP2 5223796875 10400882492 false true 4900 (good165.drop 0) = true :=
  checkP2_cons cert_e6_307_p_0.down (checkP2_cons cert_e6_307_p_1.down (checkP2_cons cert_e6_307_p_2.down (checkP2_cons cert_e6_307_p_3.down (checkP2_cons cert_e6_307_p_4.down (checkP2_cons cert_e6_307_p_5.down (checkP2_cons cert_e6_307_p_6.down (checkP2_cons cert_e6_307_p_7.down (checkP2_cons cert_e6_307_p_8.down (checkP2_cons cert_e6_307_p_9.down (checkP2_cons cert_e6_307_p_10.down (checkP2_cons cert_e6_307_p_11.down (checkP2_cons cert_e6_307_p_12.down (checkP2_cons cert_e6_307_p_13.down (checkP2_cons cert_e6_307_p_14.down (checkP2_cons cert_e6_307_p_15.down (checkP2_cons cert_e6_307_p_16.down (checkP2_cons cert_e6_307_p_17.down (checkP2_cons cert_e6_307_p_18.down (cert_e6_307_tail.down)))))))))))))))))))
private def cert_e6_373_list : List ℕ := good165.drop 4
private def cert_e6_373_p_0 : PLift (checkP3 (6346828125 * 397) (12629643026 * (397 + 1)) false true 4900 (good165.drop 5) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_1 : PLift (checkP3 (6346828125 * 421) (12629643026 * (421 + 1)) false true 4900 (good165.drop 6) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_2 : PLift (checkP3 (6346828125 * 433) (12629643026 * (433 + 1)) false true 4900 (good165.drop 7) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_3 : PLift (checkP3 (6346828125 * 457) (12629643026 * (457 + 1)) false true 4900 (good165.drop 8) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_4 : PLift (checkP3 (6346828125 * 463) (12629643026 * (463 + 1)) false true 4900 (good165.drop 9) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_5 : PLift (checkP3 (6346828125 * 487) (12629643026 * (487 + 1)) false true 4900 (good165.drop 10) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_6 : PLift (checkP3 (6346828125 * 523) (12629643026 * (523 + 1)) false true 4900 (good165.drop 11) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_7 : PLift (checkP3 (6346828125 * 541) (12629643026 * (541 + 1)) false true 4900 (good165.drop 12) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_8 : PLift (checkP3 (6346828125 * 547) (12629643026 * (547 + 1)) false true 4900 (good165.drop 13) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_9 : PLift (checkP3 (6346828125 * 577) (12629643026 * (577 + 1)) false true 4900 (good165.drop 14) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_10 : PLift (checkP3 (6346828125 * 601) (12629643026 * (601 + 1)) false true 4900 (good165.drop 15) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_11 : PLift (checkP3 (6346828125 * 607) (12629643026 * (607 + 1)) false true 4900 (good165.drop 16) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_p_12 : PLift (checkP3 (6346828125 * 613) (12629643026 * (613 + 1)) false true 4900 (good165.drop 17) = true) := ⟨by decide +kernel⟩
private def cert_e6_373_tail : PLift (checkP2 6346828125 12629643026 false true 4900 (good165.drop 17) = true) := ⟨by decide +kernel⟩
private lemma cert_e6_373_ok : checkP2 6346828125 12629643026 false true 4900 (good165.drop 4) = true :=
  checkP2_cons cert_e6_373_p_0.down (checkP2_cons cert_e6_373_p_1.down (checkP2_cons cert_e6_373_p_2.down (checkP2_cons cert_e6_373_p_3.down (checkP2_cons cert_e6_373_p_4.down (checkP2_cons cert_e6_373_p_5.down (checkP2_cons cert_e6_373_p_6.down (checkP2_cons cert_e6_373_p_7.down (checkP2_cons cert_e6_373_p_8.down (checkP2_cons cert_e6_373_p_9.down (checkP2_cons cert_e6_373_p_10.down (checkP2_cons cert_e6_373_p_11.down (checkP2_cons cert_e6_373_p_12.down (cert_e6_373_tail.down)))))))))))))
private def cert_e6_367_list : List ℕ := good15.drop 5
private def cert_e6_367_p_0 : PLift (checkP3 (6244734375 * 373) (12427028432 * (373 + 1)) true false 1050 (good15.drop 6) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_1 : PLift (checkP3 (6244734375 * 397) (12427028432 * (397 + 1)) true false 1050 (good15.drop 7) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_2 : PLift (checkP3 (6244734375 * 421) (12427028432 * (421 + 1)) true false 1050 (good15.drop 8) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_3 : PLift (checkP3 (6244734375 * 433) (12427028432 * (433 + 1)) true false 1050 (good15.drop 9) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_4 : PLift (checkP3 (6244734375 * 457) (12427028432 * (457 + 1)) true false 1050 (good15.drop 10) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_5 : PLift (checkP3 (6244734375 * 463) (12427028432 * (463 + 1)) true false 1050 (good15.drop 11) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_6 : PLift (checkP3 (6244734375 * 487) (12427028432 * (487 + 1)) true false 1050 (good15.drop 12) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_7 : PLift (checkP3 (6244734375 * 523) (12427028432 * (523 + 1)) true false 1050 (good15.drop 13) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_8 : PLift (checkP3 (6244734375 * 541) (12427028432 * (541 + 1)) true false 1050 (good15.drop 14) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_9 : PLift (checkP3 (6244734375 * 547) (12427028432 * (547 + 1)) true false 1050 (good15.drop 15) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_10 : PLift (checkP3 (6244734375 * 571) (12427028432 * (571 + 1)) true false 1050 (good15.drop 16) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_11 : PLift (checkP3 (6244734375 * 577) (12427028432 * (577 + 1)) true false 1050 (good15.drop 17) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_12 : PLift (checkP3 (6244734375 * 601) (12427028432 * (601 + 1)) true false 1050 (good15.drop 18) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_13 : PLift (checkP3 (6244734375 * 607) (12427028432 * (607 + 1)) true false 1050 (good15.drop 19) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_p_14 : PLift (checkP3 (6244734375 * 613) (12427028432 * (613 + 1)) true false 1050 (good15.drop 20) = true) := ⟨by decide +kernel⟩
private def cert_e6_367_tail : PLift (checkP2 6244734375 12427028432 true false 1050 (good15.drop 20) = true) := ⟨by decide +kernel⟩
private lemma cert_e6_367_ok : checkP2 6244734375 12427028432 true false 1050 (good15.drop 5) = true :=
  checkP2_cons cert_e6_367_p_0.down (checkP2_cons cert_e6_367_p_1.down (checkP2_cons cert_e6_367_p_2.down (checkP2_cons cert_e6_367_p_3.down (checkP2_cons cert_e6_367_p_4.down (checkP2_cons cert_e6_367_p_5.down (checkP2_cons cert_e6_367_p_6.down (checkP2_cons cert_e6_367_p_7.down (checkP2_cons cert_e6_367_p_8.down (checkP2_cons cert_e6_367_p_9.down (checkP2_cons cert_e6_367_p_10.down (checkP2_cons cert_e6_367_p_11.down (checkP2_cons cert_e6_367_p_12.down (checkP2_cons cert_e6_367_p_13.down (checkP2_cons cert_e6_367_p_14.down (cert_e6_367_tail.down)))))))))))))))
private def cert_e6_397_list : List ℕ := good15.drop 7
private def cert_e6_397_p_0 : PLift (checkP3 (6755203125 * 421) (13440101402 * (421 + 1)) true false 1050 (good15.drop 8) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_1 : PLift (checkP3 (6755203125 * 433) (13440101402 * (433 + 1)) true false 1050 (good15.drop 9) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_2 : PLift (checkP3 (6755203125 * 457) (13440101402 * (457 + 1)) true false 1050 (good15.drop 10) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_3 : PLift (checkP3 (6755203125 * 463) (13440101402 * (463 + 1)) true false 1050 (good15.drop 11) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_4 : PLift (checkP3 (6755203125 * 487) (13440101402 * (487 + 1)) true false 1050 (good15.drop 12) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_5 : PLift (checkP3 (6755203125 * 523) (13440101402 * (523 + 1)) true false 1050 (good15.drop 13) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_6 : PLift (checkP3 (6755203125 * 541) (13440101402 * (541 + 1)) true false 1050 (good15.drop 14) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_7 : PLift (checkP3 (6755203125 * 547) (13440101402 * (547 + 1)) true false 1050 (good15.drop 15) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_8 : PLift (checkP3 (6755203125 * 571) (13440101402 * (571 + 1)) true false 1050 (good15.drop 16) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_9 : PLift (checkP3 (6755203125 * 577) (13440101402 * (577 + 1)) true false 1050 (good15.drop 17) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_10 : PLift (checkP3 (6755203125 * 601) (13440101402 * (601 + 1)) true false 1050 (good15.drop 18) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_11 : PLift (checkP3 (6755203125 * 607) (13440101402 * (607 + 1)) true false 1050 (good15.drop 19) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_p_12 : PLift (checkP3 (6755203125 * 613) (13440101402 * (613 + 1)) true false 1050 (good15.drop 20) = true) := ⟨by decide +kernel⟩
private def cert_e6_397_tail : PLift (checkP2 6755203125 13440101402 true false 1050 (good15.drop 20) = true) := ⟨by decide +kernel⟩
private lemma cert_e6_397_ok : checkP2 6755203125 13440101402 true false 1050 (good15.drop 7) = true :=
  checkP2_cons cert_e6_397_p_0.down (checkP2_cons cert_e6_397_p_1.down (checkP2_cons cert_e6_397_p_2.down (checkP2_cons cert_e6_397_p_3.down (checkP2_cons cert_e6_397_p_4.down (checkP2_cons cert_e6_397_p_5.down (checkP2_cons cert_e6_397_p_6.down (checkP2_cons cert_e6_397_p_7.down (checkP2_cons cert_e6_397_p_8.down (checkP2_cons cert_e6_397_p_9.down (checkP2_cons cert_e6_397_p_10.down (checkP2_cons cert_e6_397_p_11.down (checkP2_cons cert_e6_397_p_12.down (cert_e6_397_tail.down)))))))))))))

private lemma sigmaPE_tail5_lt_two {p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 307 ≤ p1) (hp2 : 307 ≤ p2) (hp3 : 307 ≤ p3) (hp4 : 307 ≤ p4) (hp5 : 307 ≤ p5) :
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 <
    2 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (b := 307) (by decide) hp1 a1
  have h2 := sigmaPE_mul_sub_lt_of_le (b := 307) (by decide) hp2 a2
  have h3 := sigmaPE_mul_sub_lt_of_le (b := 307) (by decide) hp3 a3
  have h4 := sigmaPE_mul_sub_lt_of_le (b := 307) (by decide) hp4 a4
  have h5 := sigmaPE_mul_sub_lt_of_le (b := 307) (by decide) hp5 a5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h5
  have hlt : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) * (306 ^ 5) <
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (307 ^ 5) := by
    calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) * (306 ^ 5)
        = ((((sigmaPE p1 a1 * 306) * (sigmaPE p2 a2 * 306)) * (sigmaPE p3 a3 * 306)) *
            (sigmaPE p4 a4 * 306)) * (sigmaPE p5 a5 * 306) := by ring
      _ < ((((p1 ^ a1 * 307) * (p2 ^ a2 * 307)) * (p3 ^ a3 * 307)) *
            (p4 ^ a4 * 307)) * (p5 ^ a5 * 307) := hm
      _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (307 ^ 5) := by ring
  have hle : (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (307 ^ 5) ≤
      (2 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) * (306 ^ 5) := by
    calc (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (307 ^ 5)
        ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * 306 ^ 5) :=
          Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) * (306 ^ 5) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hle)

private lemma sigmaPE_mod_two {p : ℕ} (hp : Odd p) (e : ℕ) :
    sigmaPE p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have hp_odd : Odd (p ^ (k + 1)) := Odd.pow hp
    rcases hp_odd with ⟨u, hu⟩
    rw [sigmaPE, Nat.add_mod, ih, hu]
    omega

private lemma dvd_sigma_mod_ne {k sig n Δ : ℕ} (hk_n : k ∣ n) (hΔ_mod : Δ % k ≠ 0)
    (heq : sig = 2 * n + Δ) : ¬ (k ∣ sig) := by
  intro hk_sig
  rcases hk_n with ⟨a, ha⟩
  rcases hk_sig with ⟨b, hb⟩
  have h1 : Δ = k * b - k * (2 * a) := by
    have : k * b = k * (2 * a) + Δ := by linarith
    omega
  have hkΔ : k ∣ Δ := by
    rw [h1, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right k _
  exact hΔ_mod (Nat.mod_eq_zero_of_dvd hkΔ)

private lemma m4_deficient {e5 a1 p1 p2 p3 p4 p5 n : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge : 307 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 9 * 5 ^ e5 * 11 ^ 2 * p1 ^ a1 * p2 * p3 * p4 * p5)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) :
    13 * sigmaPE 5 e5 * 133 * sigmaPE p1 a1 * (p2 + 1) * (p3 + 1) * (p4 + 1) <
    2 * (9 * 5 ^ e5 * 11 ^ 2 * p1 ^ a1 * p2 * p3 * p4) := by
  let mlist : List (ℕ × ℕ) := [(3, 2), (5, e5), (11, 2), (p1, a1), (p2, 1), (p3, 1), (p4, 1)]
  let m4 := (mlist.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
  have hm4_eq : m4 = 9 * 5 ^ e5 * 11 ^ 2 * p1 ^ a1 * p2 * p3 * p4 := by
    dsimp only [m4, mlist]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hm4_pos : 0 < m4 := by
    rw [hm4_eq]
    have h1 := pow_pos (by decide : 0 < 5) e5
    have h2 := pow_pos hp1_p.pos a1
    have h3 := hp2_p.pos
    have h4 := hp3_p.pos
    have h5 := hp4_p.pos
    positivity
  have hm4_mem : m4 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hn_eq, ← hm4_eq]
    exact ⟨dvd_mul_right m4 p5, lt_mul_of_one_lt_right hm4_pos hp5_p.one_lt⟩
  have hm4_def : ∑ d ∈ m4.properDivisors, d < m4 := hPrim m4 hm4_mem
  have hm4_div_lt : ∑ d ∈ m4.divisors, d < 2 * m4 := by
    have hsplit : ∑ d ∈ m4.divisors, d = (∑ d ∈ m4.properDivisors, d) + m4 := by
      rw [← Nat.insert_self_properDivisors hm4_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hm4_primes : ∀ x ∈ mlist, x.1.Prime := by
    intro x hx
    simp only [mlist, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp; decide
    · simp; decide
    · simp; decide
    · exact hp1_p
    · exact hp2_p
    · exact hp3_p
    · exact hp4_p
  have hm4_pw : mlist.Pairwise (fun x y => x.1 < y.1) := by
    simp only [mlist, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega⟩,
            ⟨by omega, by omega⟩,
            by omega,
            ⟨fun _ h => False.elim h, List.Pairwise.nil⟩⟩
  have hm4_sig : ∑ d ∈ m4.divisors, d =
      13 * sigmaPE 5 e5 * 133 * sigmaPE p1 a1 * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    have h := sum_divisors_eq_prod_sigmaPE mlist hm4_primes hm4_pw
    dsimp only [m4]
    rw [h]
    dsimp only [mlist]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3 : sigmaPE 3 2 = 13 := by decide
    have h11 : sigmaPE 11 2 = 133 := by decide
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    rw [h3, h11, hs2, hs3, hs4]
    ring
  rw [hm4_sig, hm4_eq] at hm4_div_lt
  exact hm4_div_lt

private lemma refute_delta_2_22
    {e5 e11 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 n Δ : ℕ}
    (he_pair : (e5, e11) ∈ basePairs)
    (hp1_mem : p1 ∈ omitted13)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp5_odd : Odd p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hn_lt : n < LIMIT)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hΔ_def : Δ = (∑ d ∈ n.divisors, d) - 2 * n)
    (hΔ : Δ = 2 ∨ Δ = 22)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hp1_ge : 307 ≤ p1 := by
    have hall : omitted13.all (fun x => decide (307 ≤ x)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall p1 hp1_mem)
  have hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  have h3_n : 3 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _) _) _
  have h5_n : 5 ∣ n := by
    have h5e : 1 ≤ e5 := by
      have hall : basePairs.all (fun x => decide (1 ≤ x.1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall (e5, e11) he_pair)
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _) _) _
  have h11_n : 11 ∣ n := by
    have h11e : 2 ≤ e11 := by
      have hall : basePairs.all (fun x => decide (2 ≤ x.2)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall (e5, e11) he_pair)
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) _) _) _) _) _) _
  have h121_n : 121 ∣ n := by
    have h11e : 2 ≤ e11 := by
      have hall : basePairs.all (fun x => decide (2 ≤ x.2)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall (e5, e11) he_pair)
    have h121 : 121 ∣ 11 ^ e11 := by simpa using Nat.pow_dvd_pow 11 h11e
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h121 _) _) _) _) _) _
  have hn3_sig : ¬ (3 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h3_n (by omega) hsig_add
  have hn5_sig : ¬ (5 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h5_n (by omega) hsig_add
  have hn121_sig : ¬ (121 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h121_n (by omega) hsig_add
  -- Restrict (e5, e11) to (4, 2) or (6, 2)
  have he5_11 : (e5 = 4 ∧ e11 = 2) ∨ (e5 = 6 ∧ e11 = 2) := by
    have h5_dvd : sigmaPE 5 e5 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _
    have h11_dvd : sigmaPE 11 e11 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    simp only [basePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he_pair
    rcases he_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 3) h5_dvd) hn3_sig
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 3) h5_dvd) hn3_sig
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 3) h5_dvd) hn3_sig
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 3) h5_dvd) hn3_sig
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 11 3) h11_dvd) hn3_sig
    · exact absurd (dvd_trans (by decide : 5 ∣ sigmaPE 11 4) h11_dvd) hn5_sig
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 5) h5_dvd) hn3_sig
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 5) h5_dvd) hn3_sig
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 11 3) h11_dvd) hn3_sig
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 5 7) h5_dvd) hn3_sig
  have hp1_pow : 307 ≤ p1 ^ a1 := le_trans hp1_ge (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have hp2_pow : 309 ≤ p2 ^ a2 := le_trans (by omega : 309 ≤ p2) (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have hp3_pow : 311 ≤ p3 ^ a3 := le_trans (by omega : 311 ≤ p3) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have hp4_pow : 313 ≤ p4 ^ a4 := le_trans (by omega : 313 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4)
  have hp5_pow : 315 ≤ p5 ^ a5 := le_trans (by omega : 315 ≤ p5) (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5)
  -- Helper: any factor p^1 gives p%3 != 2 and p%5 != 4
  have hmod_a1 : ∀ {p : ℕ}, sigmaPE p 1 ∣ ∑ d ∈ n.divisors, d → p % 3 ≠ 2 ∧ p % 5 ≠ 4 := by
    intro p hdvd
    have hsp : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
    rw [hsp] at hdvd
    refine ⟨fun h3 => hn3_sig (dvd_trans ⟨(p + 1) / 3, by omega⟩ hdvd),
            fun h5 => hn5_sig (dvd_trans ⟨(p + 1) / 5, by omega⟩ hdvd)⟩
  have hmod_11 : ∀ {x y : ℕ}, 11 ∣ x → x * y ∣ ∑ d ∈ n.divisors, d → ¬ (11 ∣ y) := by
    intro x y hx hxy hy
    exact hn121_sig (dvd_trans (show 121 ∣ x * y from Nat.mul_dvd_mul hx hy) hxy)
  have h5_odd : p5 % 2 = 1 := Nat.odd_iff.mp hp5_odd
  -- Divisibility of sigma(n) by each sigmaPE p_i a_i
  have hd_p1 : sigmaPE p1 a1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_p2 : sigmaPE p2 a2 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_p3 : sigmaPE p3 a3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_p4 : sigmaPE p4 a4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩
  have hd_p5 : sigmaPE p5 a5 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  rcases he5_11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case e5 = 4, e11 = 2
    have h11_s5 : 11 ∣ sigmaPE 5 4 := by decide
    have h11_sig : 11 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_trans h11_s5 ⟨13 * sigmaPE 11 2 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have hΔ22 : Δ = 22 := by
      rcases hΔ with rfl | rfl
      · exact absurd h11_sig (dvd_sigma_mod_ne h11_n (by decide) hsig_add)
      · rfl
    have hno11 : ∀ {p : ℕ}, sigmaPE 5 4 * sigmaPE p 1 ∣ ∑ d ∈ n.divisors, d → p % 11 ≠ 10 := by
      intro p hmul h10
      have hsp : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
      rw [hsp] at hmul
      exact hmod_11 h11_s5 hmul ⟨(p + 1) / 11, by omega⟩
    have h_a_le2 : a1 ≤ 2 ∧ a2 ≤ 2 ∧ a3 ≤ 2 ∧ a4 ≤ 2 ∧ a5 ≤ 2 := by
      have hcap : LIMIT ≤ 680625 * 307 ^ 3 * 309 * 311 * 313 * 315 := by norm_num [LIMIT]
      have hmin : 680625 = 9 * 5 ^ 4 * 11 ^ 2 := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · by_contra h; have h3 := le_trans (Nat.pow_le_pow_left hp1_ge 3) (Nat.pow_le_pow_right hp1_p.pos (by omega : 3 ≤ a1))
        have hle : 680625 * 307 ^ 3 * 309 * 311 * 313 * 315 ≤ n := by
          rw [hn_eq, ← hmin]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) hp2_pow) hp3_pow) hp4_pow) hp5_pow
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
      · by_contra h; have h3 := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p2) 3) (Nat.pow_le_pow_right hp2_p.pos (by omega : 3 ≤ a2))
        have hle : 680625 * 307 * 307 ^ 3 * 311 * 313 * 315 ≤ n := by
          rw [hn_eq, ← hmin]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) h3) hp3_pow) hp4_pow) hp5_pow
        have hcap2 : LIMIT ≤ 680625 * 307 * 307 ^ 3 * 311 * 313 * 315 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans hcap2 hle) hn_lt) (lt_irrefl _)
      · by_contra h; have h3 := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p3) 3) (Nat.pow_le_pow_right hp3_p.pos (by omega : 3 ≤ a3))
        have hle : 680625 * 307 * 309 * 307 ^ 3 * 313 * 315 ≤ n := by
          rw [hn_eq, ← hmin]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) hp2_pow) h3) hp4_pow) hp5_pow
        have hcap2 : LIMIT ≤ 680625 * 307 * 309 * 307 ^ 3 * 313 * 315 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans hcap2 hle) hn_lt) (lt_irrefl _)
      · by_contra h; have h3 := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p4) 3) (Nat.pow_le_pow_right hp4_p.pos (by omega : 3 ≤ a4))
        have hle : 680625 * 307 * 309 * 311 * 307 ^ 3 * 315 ≤ n := by
          rw [hn_eq, ← hmin]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) hp2_pow) hp3_pow) h3) hp5_pow
        have hcap2 : LIMIT ≤ 680625 * 307 * 309 * 311 * 307 ^ 3 * 315 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans hcap2 hle) hn_lt) (lt_irrefl _)
      · by_contra h; have h3 := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p5) 3) (Nat.pow_le_pow_right hp5_p.pos (by omega : 3 ≤ a5))
        have hle : 680625 * 307 * 309 * 311 * 313 * 307 ^ 3 ≤ n := by
          rw [hn_eq, ← hmin]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) hp2_pow) hp3_pow) hp4_pow) h3
        have hcap2 : LIMIT ≤ 680625 * 307 * 309 * 311 * 313 * 307 ^ 3 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans hcap2 hle) hn_lt) (lt_irrefl _)
    -- Show a2 = a3 = a4 = a5 = 1
    have htail_one : a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1 := by
      by_contra hnot
      have hsome2 : 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 := by omega
      -- First: a1 = 1 (else two squares >= 307^2 * 309^2)
      have ha1_1 : a1 = 1 := by
        by_contra h1ne
        have hsq1 : 307 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_ge 2) (Nat.pow_le_pow_right hp1_p.pos (by omega))
        have hmin : 680625 = 9 * 5 ^ 4 * 11 ^ 2 := by decide
        have hcap : LIMIT ≤ 680625 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307 := by norm_num [LIMIT]
        have hprod : 680625 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq, ← hmin]
          rcases hsome2 with h2 | h3 | h4 | h5
          · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p2) 2) (Nat.pow_le_pow_right hp2_p.pos h2)
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq1) hsq) (by omega)) (by omega)) (by omega)
          · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p3) 2) (Nat.pow_le_pow_right hp3_p.pos h3)
            calc 680625 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307
                = 680625 * 307 ^ 2 * 307 * 307 ^ 2 * 307 * 307 := by ring
              _ ≤ 680625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq1) (by omega)) hsq) (by omega)) (by omega)
          · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p4) 2) (Nat.pow_le_pow_right hp4_p.pos h4)
            calc 680625 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307
                = 680625 * 307 ^ 2 * 307 * 307 * 307 ^ 2 * 307 := by ring
              _ ≤ 680625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq1) (by omega)) (by omega)) hsq) (by omega)
          · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p5) 2) (Nat.pow_le_pow_right hp5_p.pos h5)
            calc 680625 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307
                = 680625 * 307 ^ 2 * 307 * 307 * 307 * 307 ^ 2 := by ring
              _ ≤ 680625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq1) (by omega)) (by omega)) (by omega)) hsq
        exact absurd (lt_of_le_of_lt (le_trans hcap hprod) hn_lt) (lt_irrefl _)
      have hp1_m := hmod_a1 (ha1_1 ▸ hd_p1)
      have hp1_11 : p1 % 11 ≠ 10 := hno11 (by
        rw [hsig_eq, ha1_1]
        exact ⟨13 * sigmaPE 11 2 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩)
      have hp1_367 : 367 ≤ p1 := by
        have hall : omitted13.all (fun x => decide (x % 3 = 2) || decide (x % 5 = 4) || decide (x % 11 = 10) || decide (367 ≤ x)) = true := by decide
        have h := List.all_eq_true.mp hall p1 hp1_mem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        omega
      have hp1_p' : 367 ≤ p1 ^ a1 := le_trans hp1_367 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
      have hp2_p' : 369 ≤ p2 ^ a2 := le_trans (by omega : 369 ≤ p2) (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
      have hp3_p' : 371 ≤ p3 ^ a3 := le_trans (by omega : 371 ≤ p3) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
      have hp4_p' : 373 ≤ p4 ^ a4 := le_trans (by omega : 373 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4)
      have hp5_p' : 375 ≤ p5 ^ a5 := le_trans (by omega : 375 ≤ p5) (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5)
      have hmin : 680625 = 9 * 5 ^ 4 * 11 ^ 2 := by decide
      have hcap : LIMIT ≤ 680625 * 367 * 369 ^ 2 * 369 * 369 * 369 := by norm_num [LIMIT]
      have hprod : 680625 * 367 * 369 ^ 2 * 369 * 369 * 369 ≤ n := by
        rw [hn_eq, ← hmin]
        rcases hsome2 with h2 | h3 | h4 | h5
        · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 369 ≤ p2) 2) (Nat.pow_le_pow_right hp2_p.pos h2)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_p') hsq) (by omega)) (by omega)) (by omega)
        · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 369 ≤ p3) 2) (Nat.pow_le_pow_right hp3_p.pos h3)
          calc 680625 * 367 * 369 ^ 2 * 369 * 369 * 369
              = 680625 * 367 * 369 * 369 ^ 2 * 369 * 369 := by ring
            _ ≤ 680625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_p') (by omega)) hsq) (by omega)) (by omega)
        · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 369 ≤ p4) 2) (Nat.pow_le_pow_right hp4_p.pos h4)
          calc 680625 * 367 * 369 ^ 2 * 369 * 369 * 369
              = 680625 * 367 * 369 * 369 * 369 ^ 2 * 369 := by ring
            _ ≤ 680625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_p') (by omega)) (by omega)) hsq) (by omega)
        · have hsq := le_trans (Nat.pow_le_pow_left (by omega : 369 ≤ p5) 2) (Nat.pow_le_pow_right hp5_p.pos h5)
          calc 680625 * 367 * 369 ^ 2 * 369 * 369 * 369
              = 680625 * 367 * 369 * 369 * 369 * 369 ^ 2 := by ring
            _ ≤ 680625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_p') (by omega)) (by omega)) (by omega)) hsq
      exact absurd (lt_of_le_of_lt (le_trans hcap hprod) hn_lt) (lt_irrefl _)
    rcases htail_one with ⟨rfl, rfl, rfl, rfl⟩
    simp only [pow_one] at hn_eq
    have hp2_m := hmod_a1 hd_p2
    have hp3_m := hmod_a1 hd_p3
    have hp4_m := hmod_a1 hd_p4
    have hp5_m := hmod_a1 hd_p5
    have hp2_11 : p2 % 11 ≠ 10 := hno11 (by rw [hsig_eq]; exact ⟨13 * sigmaPE 11 2 * sigmaPE p1 a1 * sigmaPE p3 1 * sigmaPE p4 1 * sigmaPE p5 1, by ring⟩)
    have hp3_11 : p3 % 11 ≠ 10 := hno11 (by rw [hsig_eq]; exact ⟨13 * sigmaPE 11 2 * sigmaPE p1 a1 * sigmaPE p2 1 * sigmaPE p4 1 * sigmaPE p5 1, by ring⟩)
    have hp4_11 : p4 % 11 ≠ 10 := hno11 (by rw [hsig_eq]; exact ⟨13 * sigmaPE 11 2 * sigmaPE p1 a1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p5 1, by ring⟩)
    have hp5_11 : p5 % 11 ≠ 10 := hno11 (by rw [hsig_eq]; exact ⟨13 * sigmaPE 11 2 * sigmaPE p1 a1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1, by ring⟩)
    have hm4_def := m4_deficient hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge hp12 hp23 hp34 hn_eq hPrim
    have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hsp4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hsp5 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
    have hs54 : sigmaPE 5 4 = 781 := by decide
    have hs112 : sigmaPE 11 2 = 133 := by decide
    rw [hs54, hs112, hsp2, hsp3, hsp4, hsp5] at hsig_eq
    rw [hs54] at hm4_def
    have h_a1_12 : a1 = 1 ∨ a1 = 2 := by omega
    rcases h_a1_12 with rfl | rfl
    · -- a1 = 1 -> p1 in (367, 397)
      have hp1_m := hmod_a1 hd_p1
      have hp1_11 : p1 % 11 ≠ 10 := hno11 (by rw [hsig_eq, hs54]; exact ⟨13 * 133 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
      have hp1_cases : p1 = 367 ∨ p1 = 397 := by
        have hall : omitted13.all (fun x => decide (x % 3 = 2) || decide (x % 5 = 4) || decide (x % 11 = 10) ||
            decide (x = 367) || decide (x = 397)) = true := by decide
        have h := List.all_eq_true.mp hall p1 hp1_mem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        omega
      rcases hp1_cases with rfl | rfl
      · have hsp1 : sigmaPE 367 1 = 368 := by decide
        rw [hsp1] at hsig_eq hm4_def
        have htake : ∀ x ∈ good165.take 4, x ≤ 367 := by decide
        have hmem_drop : ∀ {p : ℕ}, p.Prime → 367 < p → p % 3 ≠ 2 → p % 5 ≠ 4 → p % 11 ≠ 10 →
            p ∈ good165.drop 4 ∨ 4900 ≤ p := fun {p} hp hgt h3 h5 h11 =>
          if hlt : p < 4900 then Or.inl (mem_drop_of_gt 4 (mem_good165 hp (by omega) hlt h3 h5 h11)
            (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
        have hgt2 : 367 < p2 := by clear * - hp12; omega
        have hgt3 : 367 < p3 := by clear * - hp12 hp23; omega
        have hgt4 : 367 < p4 := by clear * - hp12 hp23 hp34; omega
        exact checkP2_sound (by decide) (good165.drop 4) (ascB_drop _ good165_asc)
          (fun x hx => good165_lt x (mem_of_drop hx)) (fun x hx => good165_pos x (mem_of_drop hx))
          cert_e4_367_ok
          (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2 hp2_11)
          (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2 hp3_11)
          (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2 hp4_11)
          hp23 hp34 hp45
          (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
          (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1; ring)
          (by convert hm4_def using 1; ring)
          (Or.inl hΔ22)
          (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1; ring)
          h5_odd hp5_m.1 hp5_m.2 (fun _ => hp5_11)
      · have hsp1 : sigmaPE 397 1 = 398 := by decide
        rw [hsp1] at hsig_eq hm4_def
        have htake : ∀ x ∈ good165.take 5, x ≤ 397 := by decide
        have hmem_drop : ∀ {p : ℕ}, p.Prime → 397 < p → p % 3 ≠ 2 → p % 5 ≠ 4 → p % 11 ≠ 10 →
            p ∈ good165.drop 5 ∨ 4900 ≤ p := fun {p} hp hgt h3 h5 h11 =>
          if hlt : p < 4900 then Or.inl (mem_drop_of_gt 5 (mem_good165 hp (by omega) hlt h3 h5 h11)
            (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
        have hgt2 : 397 < p2 := by clear * - hp12; omega
        have hgt3 : 397 < p3 := by clear * - hp12 hp23; omega
        have hgt4 : 397 < p4 := by clear * - hp12 hp23 hp34; omega
        exact checkP2_sound (by decide) (good165.drop 5) (ascB_drop _ good165_asc)
          (fun x hx => good165_lt x (mem_of_drop hx)) (fun x hx => good165_pos x (mem_of_drop hx))
          cert_e4_397_ok
          (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2 hp2_11)
          (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2 hp3_11)
          (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2 hp4_11)
          hp23 hp34 hp45
          (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
          (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1; ring)
          (by convert hm4_def using 1; ring)
          (Or.inl hΔ22)
          (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1; ring)
          h5_odd hp5_m.1 hp5_m.2 (fun _ => hp5_11)
    · -- a1 = 2 -> p1 % 3 = 2 -> p1 = 311 or 317 <= p1
      have hp1_m3 : p1 % 3 = 2 := by
        have hsp2' : sigmaPE p1 2 = 1 + p1 + p1 ^ 2 := by simp [sigmaPE]
        have hne0 : p1 % 3 ≠ 0 := by
          intro h0
          have h3p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp1_p).mp h3p
          omega
        by_contra hne2
        have hm1 : p1 % 3 = 1 := by omega
        have h3div : 3 ∣ sigmaPE p1 2 := by
          rw [hsp2']
          have hsq : p1 ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hm1]
          exact Nat.dvd_of_mod_eq_zero (by omega)
        exact hn3_sig (dvd_trans h3div hd_p1)
      by_cases hp1_311 : p1 = 311
      · subst hp1_311
        have hsp1 : sigmaPE 311 2 = 1 + 311 + 311 ^ 2 := by decide
        rw [hsp1] at hsig_eq hm4_def
        have htake : ∀ x ∈ good165.take 0, x ≤ 311 := by decide
        have hmem_drop : ∀ {p : ℕ}, p.Prime → 311 < p → p % 3 ≠ 2 → p % 5 ≠ 4 → p % 11 ≠ 10 →
            p ∈ good165.drop 0 ∨ 4900 ≤ p := fun {p} hp hgt h3 h5 h11 =>
          if hlt : p < 4900 then Or.inl (mem_drop_of_gt 0 (mem_good165 hp (by omega) hlt h3 h5 h11)
            (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
        have hgt2 : 311 < p2 := by clear * - hp12; omega
        have hgt3 : 311 < p3 := by clear * - hp12 hp23; omega
        have hgt4 : 311 < p4 := by clear * - hp12 hp23 hp34; omega
        exact checkP2_sound (by decide) (good165.drop 0) (ascB_drop _ good165_asc)
          (fun x hx => good165_lt x (mem_of_drop hx)) (fun x hx => good165_pos x (mem_of_drop hx))
          cert_e4_311_ok
          (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2 hp2_11)
          (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2 hp3_11)
          (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2 hp4_11)
          hp23 hp34 hp45
          (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
          (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1 <;> ring)
          (by convert hm4_def using 1 <;> ring)
          (Or.inl hΔ22)
          (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1 <;> ring)
          h5_odd hp5_m.1 hp5_m.2 (fun _ => hp5_11)
      · have hp1_317 : 317 ≤ p1 := by
          have hall : omitted13.all (fun x => decide (x % 3 ≠ 2) || decide (x = 311) || decide (317 ≤ x)) = true := by decide
          have h := List.all_eq_true.mp hall p1 hp1_mem
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          omega
        have hp2_331 := good165_ge_331 hp2_p (by omega) hp2_m.1 hp2_m.2 hp2_11
        have hp3_337 := good165_ge_337 hp3_p (by omega) hp3_m.1 hp3_m.2 hp3_11
        have hp4_367 := good165_ge_367 hp4_p (by omega) hp4_m.1 hp4_m.2 hp4_11
        have hp5_397 := good165_ge_397 hp5_p (by omega) hp5_m.1 hp5_m.2 hp5_11
        have h1 : 9 * 5 ^ 4 * 11 ^ 2 * 317 ^ 2 * 331 * 337 * 367 * 397 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_317 2)) hp2_331) hp3_337) hp4_367) hp5_397
        have h2 : LIMIT ≤ 9 * 5 ^ 4 * 11 ^ 2 * 317 ^ 2 * 331 * 337 * 367 * 397 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans h2 h1) hn_lt) (lt_irrefl _)
  · -- Case e5 = 6, e11 = 2 -> ALL a_i = 1!
    have hall_one : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1 := by
      have hmin : 17015625 = 9 * 5 ^ 6 * 11 ^ 2 := by decide
      have hcap : LIMIT ≤ 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 := by norm_num [LIMIT]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · by_contra h; have hsq := le_trans (Nat.pow_le_pow_left hp1_ge 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ a1))
        have hle : 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq, ← hmin]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) (by omega)) (by omega)) (by omega)) (by omega)
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
      · by_contra h; have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p2) 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ a2))
        have hle : 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq, ← hmin]
          calc 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 = 17015625 * 307 * 307 ^ 2 * 307 * 307 * 307 := by ring
            _ ≤ 17015625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) hsq) (by omega)) (by omega)) (by omega)
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
      · by_contra h; have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p3) 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ a3))
        have hle : 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq, ← hmin]
          calc 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 = 17015625 * 307 * 307 * 307 ^ 2 * 307 * 307 := by ring
            _ ≤ 17015625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) (by omega)) hsq) (by omega)) (by omega)
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
      · by_contra h; have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p4) 2) (Nat.pow_le_pow_right hp4_p.pos (by omega : 2 ≤ a4))
        have hle : 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq, ← hmin]
          calc 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 = 17015625 * 307 * 307 * 307 * 307 ^ 2 * 307 := by ring
            _ ≤ 17015625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) (by omega)) (by omega)) hsq) (by omega)
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
      · by_contra h; have hsq := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p5) 2) (Nat.pow_le_pow_right hp5_p.pos (by omega : 2 ≤ a5))
        have hle : 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq, ← hmin]
          calc 17015625 * 307 ^ 2 * 307 * 307 * 307 * 307 = 17015625 * 307 * 307 * 307 * 307 * 307 ^ 2 := by ring
            _ ≤ 17015625 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_pow) (by omega)) (by omega)) (by omega)) hsq
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    rcases hall_one with ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [pow_one] at hn_eq
    have hp1_m := hmod_a1 hd_p1
    have hp2_m := hmod_a1 hd_p2
    have hp3_m := hmod_a1 hd_p3
    have hp4_m := hmod_a1 hd_p4
    have hp5_m := hmod_a1 hd_p5
    have hm4_def := m4_deficient (e5 := 6) (a1 := 1) hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge hp12 hp23 hp34
      (by rw [hn_eq]; ring) hPrim
    have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hsp4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hsp5 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
    have hs56 : sigmaPE 5 6 = 19531 := by decide
    have hs112 : sigmaPE 11 2 = 133 := by decide
    rw [hs56, hs112, hsp2, hsp3, hsp4, hsp5] at hsig_eq
    rw [hs56] at hm4_def
    have hp1_cases : p1 = 307 ∨ p1 = 367 ∨ p1 = 373 ∨ p1 = 397 := by
      have hall : omitted13.all (fun x => decide (x % 3 = 2) || decide (x % 5 = 4) ||
          decide (x = 307) || decide (x = 367) || decide (x = 373) || decide (x = 397)) = true := by decide
      have h := List.all_eq_true.mp hall p1 hp1_mem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    rcases hp1_cases with rfl | rfl | rfl | rfl
    · -- p1 = 307 (11 | 308 -> Delta = 22, p2..p5 % 11 != 10)
      have hsp1 : sigmaPE 307 1 = 308 := by decide
      rw [hsp1] at hsig_eq hm4_def
      have h11_sig : 11 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]; exact dvd_trans (by decide : 11 ∣ 308) ⟨13 * 19531 * 133 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
      have hΔ22 : Δ = 22 := by
        rcases hΔ with rfl | rfl
        · exact absurd h11_sig (dvd_sigma_mod_ne h11_n (by decide) hsig_add)
        · rfl
      have hno11' : ∀ {p : ℕ}, 308 * (p + 1) ∣ ∑ d ∈ n.divisors, d → p % 11 ≠ 10 := fun {p} hmul h10 =>
        hmod_11 (by decide : 11 ∣ 308) hmul ⟨(p + 1) / 11, by clear * - h10; omega⟩
      have hp2_11 : p2 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
      have hp3_11 : p3 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
      have hp4_11 : p4 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩)
      have hp5_11 : p5 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩)
      have htake : ∀ x ∈ good165.take 0, x ≤ 307 := by decide
      have hmem_drop : ∀ {p : ℕ}, p.Prime → 307 < p → p % 3 ≠ 2 → p % 5 ≠ 4 → p % 11 ≠ 10 →
          p ∈ good165.drop 0 ∨ 4900 ≤ p := fun {p} hp hgt h3 h5 h11 =>
        if hlt : p < 4900 then Or.inl (mem_drop_of_gt 0 (mem_good165 hp (by omega) hlt h3 h5 h11)
          (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
      have hgt2 : 307 < p2 := by clear * - hp12; omega
      have hgt3 : 307 < p3 := by clear * - hp12 hp23; omega
      have hgt4 : 307 < p4 := by clear * - hp12 hp23 hp34; omega
      exact checkP2_sound (by decide) (good165.drop 0) (ascB_drop _ good165_asc)
        (fun x hx => good165_lt x (mem_of_drop hx)) (fun x hx => good165_pos x (mem_of_drop hx))
        cert_e6_307_ok
        (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2 hp2_11)
        (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2 hp3_11)
        (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2 hp4_11)
        hp23 hp34 hp45
        (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
        (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1; ring)
        (by convert hm4_def using 1; ring)
        (Or.inl hΔ22)
        (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1; ring)
        h5_odd hp5_m.1 hp5_m.2 (fun _ => hp5_11)
    · -- p1 = 367 (good15, Delta in (2, 22))
      have hsp1 : sigmaPE 367 1 = 368 := by decide
      rw [hsp1] at hsig_eq hm4_def
      have htake : ∀ x ∈ good15.take 5, x ≤ 367 := by decide
      have hmem_drop : ∀ {p : ℕ}, p.Prime → 367 < p → p % 3 ≠ 2 → p % 5 ≠ 4 →
          p ∈ good15.drop 5 ∨ 1050 ≤ p := fun {p} hp hgt h3 h5 =>
        if hlt : p < 1050 then Or.inl (mem_drop_of_gt 5 (mem_good15 hp (by omega) hlt h3 h5)
          (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
      have hgt2 : 367 < p2 := by clear * - hp12; omega
      have hgt3 : 367 < p3 := by clear * - hp12 hp23; omega
      have hgt4 : 367 < p4 := by clear * - hp12 hp23 hp34; omega
      exact checkP2_sound (by decide) (good15.drop 5) (ascB_drop _ good15_asc)
        (fun x hx => good15_lt x (mem_of_drop hx)) (fun x hx => good15_pos x (mem_of_drop hx))
        cert_e6_367_ok
        (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2)
        (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2)
        (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2)
        hp23 hp34 hp45
        (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
        (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1; ring)
        (by convert hm4_def using 1; ring)
        (hΔ.elim (fun h => Or.inr ⟨rfl, h⟩) Or.inl)
        (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1; ring)
        h5_odd hp5_m.1 hp5_m.2 (fun h => Bool.noConfusion h)
    · -- p1 = 373 (11 | 374 -> Delta = 22, p2..p5 % 11 != 10)
      have hsp1 : sigmaPE 373 1 = 374 := by decide
      rw [hsp1] at hsig_eq hm4_def
      have h11_sig : 11 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]; exact dvd_trans (by decide : 11 ∣ 374) ⟨13 * 19531 * 133 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
      have hΔ22 : Δ = 22 := by
        rcases hΔ with rfl | rfl
        · exact absurd h11_sig (dvd_sigma_mod_ne h11_n (by decide) hsig_add)
        · rfl
      have hno11' : ∀ {p : ℕ}, 374 * (p + 1) ∣ ∑ d ∈ n.divisors, d → p % 11 ≠ 10 := fun {p} hmul h10 =>
        hmod_11 (by decide : 11 ∣ 374) hmul ⟨(p + 1) / 11, by clear * - h10; omega⟩
      have hp2_11 : p2 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
      have hp3_11 : p3 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
      have hp4_11 : p4 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩)
      have hp5_11 : p5 % 11 ≠ 10 := hno11' (by rw [hsig_eq]; exact ⟨13 * 19531 * 133 * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩)
      have htake : ∀ x ∈ good165.take 4, x ≤ 373 := by decide
      have hmem_drop : ∀ {p : ℕ}, p.Prime → 373 < p → p % 3 ≠ 2 → p % 5 ≠ 4 → p % 11 ≠ 10 →
          p ∈ good165.drop 4 ∨ 4900 ≤ p := fun {p} hp hgt h3 h5 h11 =>
        if hlt : p < 4900 then Or.inl (mem_drop_of_gt 4 (mem_good165 hp (by omega) hlt h3 h5 h11)
          (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
      have hgt2 : 373 < p2 := by clear * - hp12; omega
      have hgt3 : 373 < p3 := by clear * - hp12 hp23; omega
      have hgt4 : 373 < p4 := by clear * - hp12 hp23 hp34; omega
      exact checkP2_sound (by decide) (good165.drop 4) (ascB_drop _ good165_asc)
        (fun x hx => good165_lt x (mem_of_drop hx)) (fun x hx => good165_pos x (mem_of_drop hx))
        cert_e6_373_ok
        (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2 hp2_11)
        (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2 hp3_11)
        (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2 hp4_11)
        hp23 hp34 hp45
        (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
        (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1; ring)
        (by convert hm4_def using 1; ring)
        (Or.inl hΔ22)
        (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1; ring)
        h5_odd hp5_m.1 hp5_m.2 (fun _ => hp5_11)
    · -- p1 = 397 (good15, Delta in (2, 22))
      have hsp1 : sigmaPE 397 1 = 398 := by decide
      rw [hsp1] at hsig_eq hm4_def
      have htake : ∀ x ∈ good15.take 7, x ≤ 397 := by decide
      have hmem_drop : ∀ {p : ℕ}, p.Prime → 397 < p → p % 3 ≠ 2 → p % 5 ≠ 4 →
          p ∈ good15.drop 7 ∨ 1050 ≤ p := fun {p} hp hgt h3 h5 =>
        if hlt : p < 1050 then Or.inl (mem_drop_of_gt 7 (mem_good15 hp (by omega) hlt h3 h5)
          (fun x hx => lt_of_le_of_lt (htake x hx) hgt)) else Or.inr (by omega)
      have hgt2 : 397 < p2 := by clear * - hp12; omega
      have hgt3 : 397 < p3 := by clear * - hp12 hp23; omega
      have hgt4 : 397 < p4 := by clear * - hp12 hp23 hp34; omega
      exact checkP2_sound (by decide) (good15.drop 7) (ascB_drop _ good15_asc)
        (fun x hx => good15_lt x (mem_of_drop hx)) (fun x hx => good15_pos x (mem_of_drop hx))
        cert_e6_397_ok
        (hmem_drop hp2_p hgt2 hp2_m.1 hp2_m.2)
        (hmem_drop hp3_p hgt3 hp3_m.1 hp3_m.2)
        (hmem_drop hp4_p hgt4 hp4_m.1 hp4_m.2)
        hp23 hp34 hp45
        (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring)
        (by rw [hsig_eq, hn_eq] at hAb_div; convert hAb_div using 1; ring)
        (by convert hm4_def using 1; ring)
        (hΔ.elim (fun h => Or.inr ⟨rfl, h⟩) Or.inl)
        (by rw [hsig_eq, hn_eq] at hsig_add; convert hsig_add using 1; ring)
        h5_odd hp5_m.1 hp5_m.2 (fun h => Bool.noConfusion h)

lemma box :
    (Closes [(3, 2, true), (5, 3, false), (11, 2, false), (313, 1, false)] 315 4 (10 ^ 21) ∧
     Closes [(3, 2, true), (5, 3, false), (11, 2, false), (331, 1, false)] 333 4 (10 ^ 21) ∧
     Closes [(3, 2, true), (5, 3, false), (11, 2, false), (337, 1, false)] 339 4 (10 ^ 21) ∧
     Closes [(3, 2, true), (5, 3, false), (11, 2, false)] 399 5 (10 ^ 21)) →
    Closes [(3, 2, true), (5, 3, false), (11, 2, false)] 295 5 (10 ^ 21) := by
  rintro ⟨h313, h331, h337, h399⟩ xs ys ⟨hxs, hys, hlen⟩ hpp n hn_lt hweird hPrim
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | ⟨⟨p5, a5⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  by_cases hp1_hi : 399 ≤ p1
  · exact h399 xs [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
      ⟨hxs, by simp only [List.foldr] at hys ⊢; exact ⟨hp1_hi, hys.2⟩, rfl⟩
      hpp hn_lt hweird hPrim
  · rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', e11⟩, xs3, h11, hxs3, rfl⟩
    rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
    rcases h3 with ⟨hp3_p', rfl, _, he3_eq⟩
    rcases h5 with ⟨hp5_p', rfl, he5_lo, _⟩
    rcases h11 with ⟨hp11_p', rfl, he11_lo, _⟩
    change 3 ≤ e5 at he5_lo
    change 2 ≤ e11 at he11_lo
    have he3 : e3 = 2 := (he3_eq rfl).symm
    subst he3
    simp only [List.foldr] at hys
    rcases hys with ⟨hp1_lo, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
      hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, hp45, _, hp5_p, hp5_odd, ha5_pos, _⟩
    have dispatch_p1 : ∀ q : ℕ, p1 = q →
        Closes [(3, 2, true), (5, 3, false), (11, 2, false), (q, 1, false)] (q + 2) 4 (10 ^ 21) → False := by
      intro q hq hclos
      subst hq
      have happ : [(3, 2), (5, e5), (11, e11), (p1, a1)] ++ [(p2, a2), (p3, a3), (p4, a4), (p5, a5)] =
          [(3, 2), (5, e5), (11, e11)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)] := rfl
      refine hclos [(3, 2), (5, e5), (11, e11), (p1, a1)] [(p2, a2), (p3, a3), (p4, a4), (p5, a5)]
        ⟨List.Forall₂.cons ⟨by simp; decide, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by simp; decide, rfl, he5_lo, fun h => Bool.noConfusion h⟩
            (List.Forall₂.cons ⟨by simp; decide, rfl, he11_lo, fun h => Bool.noConfusion h⟩
              (List.Forall₂.cons ⟨hp1_p, rfl, ha1_pos, fun h => Bool.noConfusion h⟩ List.Forall₂.nil))),
         by simp only [List.foldr]; exact ⟨hp12, by omega, hp2_p, hp2_odd, ha2_pos,
            hp23, by omega, hp3_p, hp3_odd, ha3_pos,
            hp34, by omega, hp4_p, hp4_odd, ha4_pos,
            hp45, by omega, hp5_p, hp5_odd, ha5_pos, trivial⟩,
         rfl⟩
        (by simpa only [happ] using hpp)
        (by simpa only [happ] using hn_lt)
        (by simpa only [happ] using hweird)
        (by simpa only [happ] using hPrim)
    by_cases hq1 : p1 = 313
    · exact dispatch_p1 313 hq1 h313
    by_cases hq2 : p1 = 331
    · exact dispatch_p1 331 hq2 h331
    by_cases hq3 : p1 = 337
    · exact dispatch_p1 337 hq3 h337
    have hp1_mem : p1 ∈ omitted13 := prime_295_398 hp1_p hp1_lo (by omega) hq1 hq2 hq3
    have hp1_ge : 307 ≤ p1 := by
      have hall : omitted13.all (fun x => decide (307 ≤ x)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall p1 hp1_mem)
    rcases hpp with ⟨hprimes, hpw⟩
    have hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      ring
    have hsig_eq : ∑ d ∈ n.divisors, d =
        13 * sigmaPE 5 e5 * sigmaPE 11 e11 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
      have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
      dsimp only [n]
      rw [h]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 2 = 13 := by decide
      rw [h3]
      ring
    have hn_pos : 0 < n := by
      rw [hn_eq]
      have h1 := pow_pos (by decide : 0 < 5) e5
      have h2 := pow_pos (by decide : 0 < 11) e11
      have h3 := pow_pos hp1_p.pos a1
      have h4 := pow_pos hp2_p.pos a2
      have h5 := pow_pos hp3_p.pos a3
      have h6 := pow_pos hp4_p.pos a4
      have h7 := pow_pos hp5_p.pos a5
      positivity
    have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
      have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
        rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
      omega
    -- Bound (e5, e11) into basePairs (12 pairs)
    have hp1_pow : 307 ≤ p1 ^ a1 := le_trans hp1_ge (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
    have hp2_pow : 309 ≤ p2 ^ a2 := le_trans (by omega : 309 ≤ p2) (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have hp3_pow : 311 ≤ p3 ^ a3 := le_trans (by omega : 311 ≤ p3) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4_pow : 313 ≤ p4 ^ a4 := le_trans (by omega : 313 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hp5_pow : 315 ≤ p5 ^ a5 := le_trans (by omega : 315 ≤ p5) (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5_pos)
    have he_bound : 5 ^ (e5 - 3) * 11 ^ (e11 - 2) < 2610 := by
      by_contra hge
      have hmul : 136125 * (5 ^ (e5 - 3) * 11 ^ (e11 - 2)) = 9 * 5 ^ e5 * 11 ^ e11 := by
        have h5' : 5 ^ 3 * 5 ^ (e5 - 3) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_lo]
        have h11' : 11 ^ 2 * 11 ^ (e11 - 2) = 11 ^ e11 := by rw [← pow_add, Nat.add_sub_of_le he11_lo]
        calc 136125 * (5 ^ (e5 - 3) * 11 ^ (e11 - 2))
            = 9 * (5 ^ 3 * 5 ^ (e5 - 3)) * (11 ^ 2 * 11 ^ (e11 - 2)) := by ring
          _ = 9 * 5 ^ e5 * 11 ^ e11 := by rw [h5', h11']
      have h1 : 136125 * 2610 * 307 * 309 * 311 * 313 * 315 ≤ n := by
        rw [hn_eq, ← hmul]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 136125 (by omega)) hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      have h2 : LIMIT ≤ 136125 * 2610 * 307 * 309 * 311 * 313 * 315 := by norm_num [LIMIT]
      have : n < LIMIT := hn_lt
      omega
    have he5_le7 : e5 ≤ 7 := by
      by_contra hgt
      have : 5 ^ 5 ≤ 5 ^ (e5 - 3) * 11 ^ (e11 - 2) :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
      norm_num at this; omega
    have he11_le5 : e11 ≤ 5 := by
      by_contra hgt
      have : 11 ^ 4 ≤ 5 ^ (e5 - 3) * 11 ^ (e11 - 2) :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
      norm_num at this; omega
    have he_pair : (e5, e11) ∈ basePairs := by
      have : (e5 = 3 ∨ e5 = 4 ∨ e5 = 5 ∨ e5 = 6 ∨ e5 = 7) ∧ (e11 = 2 ∨ e11 = 3 ∨ e11 = 4 ∨ e11 = 5) := by omega
      rcases this with ⟨h5c, h11c⟩
      rcases h5c with rfl | rfl | rfl | rfl | rfl <;>
        rcases h11c with rfl | rfl | rfl | rfl <;>
        first | exact absurd he_bound (by decide) | decide
    have hck : checkBase e5 e11 = true := List.all_eq_true.mp all_base_ok (e5, e11) he_pair
    -- Upper bound on p2, p3, p4, p5 from n < 10^21
    have hbase_ge : 136125 ≤ 9 * 5 ^ e5 * 11 ^ e11 := by
      have h5 : 5 ^ 3 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo
      have h11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11_lo
      calc 136125 = 9 * 5 ^ 3 * 11 ^ 2 := by decide
        _ ≤ 9 * 5 ^ e5 * 11 ^ e11 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5) h11
    have hpi_lt : p2 < 900000 ∧ p3 < 900000 ∧ p4 < 900000 ∧ p5 < 900000 := by
      have hcap : LIMIT ≤ 136125 * 307 * 307 * 307 * 307 * 900000 := by norm_num [LIMIT]
      have h2p : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
      have h3p : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
      have h4p : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
      have h5p : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right hp5_p.pos ha5_pos
      have hn_lt' : n < LIMIT := hn_lt
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra h
        have hle : 136125 * 307 * 900000 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge hp1_pow) (by omega)) (by omega)) (by omega)) (by omega)
        have heq : 136125 * 307 * 900000 * 307 * 307 * 307 = 136125 * 307 * 307 * 307 * 307 * 900000 := by ring
        rw [heq] at hle
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt') (lt_irrefl _)
      · by_contra h
        have hle : 136125 * 307 * 307 * 900000 * 307 * 307 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge hp1_pow) (by omega)) (by omega)) (by omega)) (by omega)
        have heq : 136125 * 307 * 307 * 900000 * 307 * 307 = 136125 * 307 * 307 * 307 * 307 * 900000 := by ring
        rw [heq] at hle
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt') (lt_irrefl _)
      · by_contra h
        have hle : 136125 * 307 * 307 * 307 * 900000 * 307 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge hp1_pow) (by omega)) (by omega)) (by omega)) (by omega)
        have heq : 136125 * 307 * 307 * 307 * 900000 * 307 = 136125 * 307 * 307 * 307 * 307 * 900000 := by ring
        rw [heq] at hle
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt') (lt_irrefl _)
      · by_contra h
        have hle : 136125 * 307 * 307 * 307 * 307 * 900000 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge hp1_pow) (by omega)) (by omega)) (by omega)) (by omega)
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt') (lt_irrefl _)
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n with hΔ_def
    -- Show Delta is even (rules out Delta = 7)
    have hΔ_even : Δ % 2 = 0 := by
      have hsig_even : (∑ d ∈ n.divisors, d) % 2 = 0 := by
        by_contra hodd_s
        have hs_mod : (∑ d ∈ n.divisors, d) % 2 = 1 := by omega
        -- Every prime power factor must have odd sigmaPE, so every exponent is even!
        have hev : ∀ p e, Odd p → sigmaPE p e ∣ ∑ d ∈ n.divisors, d → 2 ∣ e := by
          intro p e hp hdvd
          have hne : sigmaPE p e % 2 ≠ 0 := by
            intro h0
            have h2s : 2 ∣ ∑ d ∈ n.divisors, d := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd
            omega
          have := sigmaPE_mod_two hp e
          omega
        have ha1_2 : 2 ≤ a1 := by
          have := hev p1 a1 hp1_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩)
          omega
        have ha2_2 : 2 ≤ a2 := by
          have := hev p2 a2 hp2_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩)
          omega
        have h1 : 136125 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307 ≤ n := by
          rw [hn_eq]
          have hsq1 := le_trans (Nat.pow_le_pow_left hp1_ge 2) (Nat.pow_le_pow_right hp1_p.pos ha1_2)
          have hsq2 := le_trans (Nat.pow_le_pow_left (by omega : 307 ≤ p2) 2) (Nat.pow_le_pow_right hp2_p.pos ha2_2)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge hsq1) hsq2) (by omega)) (by omega)) (by omega)
        have h2 : LIMIT ≤ 136125 * 307 ^ 2 * 307 ^ 2 * 307 * 307 * 307 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      omega
    -- Unpack checkBase
    dsimp only [checkBase] at hck
    set L0 := properDivsBase e5 e11
    set S0 := L0.sum
    set d0 := 9 * 5 ^ e5 * 11 ^ e11 with hd0_def
    set lo := L0.filter (fun d => decide (d ≤ 200))
    set hi := L0.filter (fun d => !decide (d ≤ 200))
    set ivs0 := subsetSumIvs lo.reverse
    set U0 := lo.sum - 23
    simp only [Bool.and_eq_true] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨hasc, hall_div⟩, hsig_b⟩, hd0_b⟩, hS0_b⟩, hU_b⟩, hlo_iv⟩, hgap⟩, hsmall_all⟩
    have hnd : L0.Nodup := nodup_of_ascB hasc
    set A0 := L0.toFinset
    have hA0_sum : ∑ d ∈ A0, d = S0 := by
      dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
    have hnd_lo : lo.reverse.Nodup := List.nodup_reverse.mpr (hnd.filter _)
    have hnd_hi : hi.Nodup := hnd.filter _
    have hvalid_lo_rev : ValidIvs lo.reverse.toFinset ivs0 := validIvs_subsetSumIvs lo.reverse hnd_lo
    have hlo_toFinset : lo.reverse.toFinset = lo.toFinset := by ext x; simp
    have hvalid_lo : ValidIvs lo.toFinset ivs0 := hlo_toFinset ▸ hvalid_lo_rev
    have hA0_div : ∀ d ∈ A0, d ∣ d0 ∧ d < d0 := by
      intro d hd
      have hpair' := List.all_eq_true.mp hall_div d (List.mem_toFinset.mp hd)
      rw [Bool.and_eq_true] at hpair'
      exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
    have hsig_d0 : S0 + d0 = 13 * sigmaPE 5 e5 * sigmaPE 11 e11 := of_decide_eq_true hsig_b
    have hd0_ge : 23 ≤ d0 := of_decide_eq_true hd0_b
    have hS0_ge : 133599 ≤ S0 := of_decide_eq_true hS0_b
    have hlo_sub_A0 : lo.toFinset ⊆ A0 := fun d hd =>
      List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
    have hhi_sub_A0 : hi.toFinset ⊆ A0 := fun d hd =>
      List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
    have hdisj_hi : ∀ x ∈ hi, x ∉ lo.toFinset := by
      intro x hx hm
      have a1 := (List.mem_filter.mp hx).2
      have a2 := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
      exact a1 a2
    have hv_lo_iv : ValidIvs lo.toFinset [(23, U0)] := by
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hlo_iv
      rw [Bool.and_eq_true] at hcond
      intro j hj t ht1 ht2
      rw [List.mem_singleton] at hj; subst hj
      exact hvalid_lo iv hiv t (le_trans (of_decide_eq_true hcond.1) ht1) (le_trans ht2 (of_decide_eq_true hcond.2))
    have hv_full := validIvs_gapRun hi lo.toFinset U0 (S0 - 23) hv_lo_iv hnd_hi hdisj_hi hgap
    have hA0_cov_main : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A0, d) - 23 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
      intro t ht1 ht2
      rw [hA0_sum] at ht2
      obtain ⟨T, hT, hs⟩ := hv_full (23, S0 - 23) (List.mem_singleton_self _) t ht1 ht2
      exact ⟨T, hT.trans (Finset.union_subset hlo_sub_A0 hhi_sub_A0), hs⟩
    have hn_d0 : n = d0 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by rw [hn_eq]; ring
    have hsig_d0' : ∑ d ∈ n.divisors, d =
        (S0 + d0) * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by
      rw [hsig_eq, ← hsig_d0]; ring
    have hP_pos : 0 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have h1 := pow_pos hp1_p.pos a1; have h2 := pow_pos hp2_p.pos a2
      have h3 := pow_pos hp3_p.pos a3; have h4 := pow_pos hp4_p.pos a4
      have h5 := pow_pos hp5_p.pos a5; positivity
    have hd0_le_n : d0 ≤ n := by rw [hn_d0]; exact Nat.le_mul_of_pos_right d0 hP_pos
    have hd0_dvd_n : d0 ∣ n := by rw [hn_d0]; exact dvd_mul_right d0 _
    have hA0_sub_n : A0 ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
      rw [Nat.mem_properDivisors]
      exact ⟨dvd_trans hd_dvd hd0_dvd_n, lt_of_lt_of_le hd_lt hd0_le_n⟩
    have hndvd_d0 : ∀ p, p.Prime → 307 ≤ p → ¬ p ∣ d0 := by
      intro p hp hpg hd
      rw [hd0_def] at hd
      rcases hp.dvd_mul.mp hd with h1 | h11
      · rcases hp.dvd_mul.mp h1 with h9 | h5
        · have := Nat.le_of_dvd (by decide) h9; omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h11); omega
    have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
      by_cases hDel_big : 23 ≤ Δ
      · -- Lift A0 through p1^a1, p2^a2, p3^a3, p4^a4, p5^a5
        have hnd1 : ∀ d ∈ A0, ¬ p1 ∣ d := fun d hd h => hndvd_d0 p1 hp1_p hp1_ge (dvd_trans h (hA0_div d hd).1)
        have hst1 : 2 * 23 + p1 * 23 ≤ (∑ d ∈ A0, d) + 1 := by
          rw [hA0_sum]
          calc 2 * 23 + p1 * 23 ≤ 2 * 23 + 399 * 23 := Nat.add_le_add_left (Nat.mul_le_mul_right 23 (by omega)) _
            _ ≤ 133599 + 1 := by norm_num
            _ ≤ S0 + 1 := Nat.add_le_add_right hS0_ge 1
        obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
          cover_mul_prime_pow_sym (by decide) (by omega) hnd1 hst1 hA0_cov_main a1
        have hS1_ge : 40000000 ≤ ∑ d ∈ A1, d := by
          rw [hA1_sum, hA0_sum]
          have hsp1_ge : 308 ≤ sigmaPE p1 a1 := by
            have hge1 : ∀ k, 1 + p1 ≤ sigmaPE p1 (k + 1) := by
              intro k
              induction k with
              | zero => simp [sigmaPE]
              | succ m ih => rw [sigmaPE]; omega
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a1 ≠ 0)
            rw [hk, Nat.succ_eq_add_one]
            have := hge1 k
            omega
          calc 40000000 ≤ 133599 * 308 := by norm_num
            _ ≤ S0 * sigmaPE p1 a1 := Nat.mul_le_mul hS0_ge hsp1_ge
        have hnd2 : ∀ d ∈ A1, ¬ p2 ∣ d := by
          intro d hd hdiv
          obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
          rcases hp2_p.dvd_mul.mp hdiv with hxd | hp1d
          · exact hndvd_d0 p2 hp2_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow hp1d); omega
        have hst2 : 2 * 23 + p2 * 23 ≤ (∑ d ∈ A1, d) + 1 := by
          calc 2 * 23 + p2 * 23 ≤ 2 * 23 + 900000 * 23 := Nat.add_le_add_left (Nat.mul_le_mul_right 23 (by omega)) _
            _ ≤ 40000000 + 1 := by norm_num
            _ ≤ (∑ d ∈ A1, d) + 1 := Nat.add_le_add_right hS1_ge 1
        obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
          cover_mul_prime_pow_sym (by decide) (by omega) hnd2 hst2
            (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a2
        have hS2_ge : 40000000 ≤ ∑ d ∈ A2, d := by
          rw [hA2_sum]; exact le_trans hS1_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
        have hnd3 : ∀ d ∈ A2, ¬ p3 ∣ d := by
          intro d hd hdiv
          obtain ⟨y, hy, k, _, rfl⟩ := hA2_el d hd
          rcases hp3_p.dvd_mul.mp hdiv with hyd | hp2d
          · obtain ⟨x, hx, j, _, rfl⟩ := hA1_el y hy
            rcases hp3_p.dvd_mul.mp hyd with hxd | hp1d
            · exact hndvd_d0 p3 hp3_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
            · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
        have hst3 : 2 * 23 + p3 * 23 ≤ (∑ d ∈ A2, d) + 1 := by
          calc 2 * 23 + p3 * 23 ≤ 2 * 23 + 900000 * 23 := Nat.add_le_add_left (Nat.mul_le_mul_right 23 (by omega)) _
            _ ≤ 40000000 + 1 := by norm_num
            _ ≤ (∑ d ∈ A2, d) + 1 := Nat.add_le_add_right hS2_ge 1
        obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
          cover_mul_prime_pow_sym (by decide) (by omega) hnd3 hst3
            (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a3
        have hS3_ge : 40000000 ≤ ∑ d ∈ A3, d := by
          rw [hA3_sum]; exact le_trans hS2_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
        have hnd4 : ∀ d ∈ A3, ¬ p4 ∣ d := by
          intro d hd hdiv
          obtain ⟨z, hz, l, _, rfl⟩ := hA3_el d hd
          rcases hp4_p.dvd_mul.mp hdiv with hzd | hp3d
          · obtain ⟨y, hy, k, _, rfl⟩ := hA2_el z hz
            rcases hp4_p.dvd_mul.mp hzd with hyd | hp2d
            · obtain ⟨x, hx, j, _, rfl⟩ := hA1_el y hy
              rcases hp4_p.dvd_mul.mp hyd with hxd | hp1d
              · exact hndvd_d0 p4 hp4_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
              · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow hp1d); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
        have hst4 : 2 * 23 + p4 * 23 ≤ (∑ d ∈ A3, d) + 1 := by
          calc 2 * 23 + p4 * 23 ≤ 2 * 23 + 900000 * 23 := Nat.add_le_add_left (Nat.mul_le_mul_right 23 (by omega)) _
            _ ≤ 40000000 + 1 := by norm_num
            _ ≤ (∑ d ∈ A3, d) + 1 := Nat.add_le_add_right hS3_ge 1
        obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
          cover_mul_prime_pow_sym (by decide) (by omega) hnd4 hst4
            (fun t ht1 ht2 => hA3_cov t ht1 (by rw [← hA3_sum]; exact ht2)) a4
        have hS4_ge : 40000000 ≤ ∑ d ∈ A4, d := by
          rw [hA4_sum]; exact le_trans hS3_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p4 a4))
        have hnd5 : ∀ d ∈ A4, ¬ p5 ∣ d := by
          intro d hd hdiv
          obtain ⟨w, hw, m, _, rfl⟩ := hA4_el d hd
          rcases hp5_p.dvd_mul.mp hdiv with hwd | hp4d
          · obtain ⟨z, hz, l, _, rfl⟩ := hA3_el w hw
            rcases hp5_p.dvd_mul.mp hwd with hzd | hp3d
            · obtain ⟨y, hy, k, _, rfl⟩ := hA2_el z hz
              rcases hp5_p.dvd_mul.mp hzd with hyd | hp2d
              · obtain ⟨x, hx, j, _, rfl⟩ := hA1_el y hy
                rcases hp5_p.dvd_mul.mp hyd with hxd | hp1d
                · exact hndvd_d0 p5 hp5_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
                · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp1_p).mp (hp5_p.dvd_of_dvd_pow hp1d); omega
              · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp2_p).mp (hp5_p.dvd_of_dvd_pow hp2d); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp3_p).mp (hp5_p.dvd_of_dvd_pow hp3d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp4_p).mp (hp5_p.dvd_of_dvd_pow hp4d); omega
        have hst5 : 2 * 23 + p5 * 23 ≤ (∑ d ∈ A4, d) + 1 := by
          calc 2 * 23 + p5 * 23 ≤ 2 * 23 + 900000 * 23 := Nat.add_le_add_left (Nat.mul_le_mul_right 23 (by omega)) _
            _ ≤ 40000000 + 1 := by norm_num
            _ ≤ (∑ d ∈ A4, d) + 1 := Nat.add_le_add_right hS4_ge 1
        obtain ⟨A5, hA5_el, hA5_sum, hA5_cov⟩ :=
          cover_mul_prime_pow_sym (by decide) (by omega) hnd5 hst5
            (fun t ht1 ht2 => hA4_cov t ht1 (by rw [← hA4_sum]; exact ht2)) a5
        have hA5_sub_n : A5 ⊆ n.properDivisors := by
          intro d hd
          obtain ⟨d4, hd4, k5, hk5, rfl⟩ := hA5_el d hd
          obtain ⟨d3, hd3, k4, hk4, rfl⟩ := hA4_el d4 hd4
          obtain ⟨d2, hd2, k3, hk3, rfl⟩ := hA3_el d3 hd3
          obtain ⟨d1, hd1, k2, hk2, rfl⟩ := hA2_el d2 hd2
          obtain ⟨x, hx, k1, hk1, rfl⟩ := hA1_el d1 hd1
          obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
          rw [Nat.mem_properDivisors]
          have hn_d0' : n = d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by rw [hn_d0]; ring
          refine ⟨?_, ?_⟩
          · rw [hn_d0']
            exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p1 hk1))
              (Nat.pow_dvd_pow p2 hk2)) (Nat.pow_dvd_pow p3 hk3))
              (Nat.pow_dvd_pow p4 hk4)) (Nat.pow_dvd_pow p5 hk5)
          · rw [hn_d0']
            have h1 : x * p1 ^ k1 < d0 * p1 ^ a1 := lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp1_p.pos k1))
              (Nat.mul_le_mul_left d0 (Nat.pow_le_pow_right hp1_p.pos hk1))
            have h2 : x * p1 ^ k1 * p2 ^ k2 < d0 * p1 ^ a1 * p2 ^ a2 := lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp2_p.pos k2))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hk2))
            have h3 : x * p1 ^ k1 * p2 ^ k2 * p3 ^ k3 < d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp3_p.pos k3))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk3))
            have h4 : x * p1 ^ k1 * p2 ^ k2 * p3 ^ k3 * p4 ^ k4 < d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp4_p.pos k4))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hk4))
            exact lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right h4 (pow_pos hp5_p.pos k5))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5_p.pos hk5))
        have hS5_eq : (∑ d ∈ A4, d) * sigmaPE p5 a5 =
            S0 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by
          rw [hA4_sum, hA3_sum, hA2_sum, hA1_sum, hA0_sum]; ring
        have hsq := sigmaPE_tail5_lt_two (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
          (p4 := p4) (a4 := a4) (p5 := p5) (a5 := a5)
          hp1_ge (by omega) (by omega) (by omega) (by omega)
        have hkey : d0 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) + d0 ≤
            2 * (d0 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by
          have h := Nat.mul_le_mul_left d0
            (show sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 + 1 ≤
              2 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) from hsq)
          calc d0 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) + d0
              = d0 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 + 1) := by ring
            _ ≤ d0 * (2 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := h
            _ = 2 * (d0 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by ring
        have hsplitS : (S0 + d0) * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) =
            S0 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) +
            d0 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by ring
        have hDel_hi : Δ ≤ (∑ d ∈ A4, d) * sigmaPE p5 a5 - 23 := by
          rw [hS5_eq]
          dsimp only [Δ]
          rw [hsig_d0', hsplitS, hn_d0]
          clear * - hkey hd0_ge
          omega
        obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_hi
        exact ⟨T, Finset.Subset.trans hT hA5_sub_n, hs⟩
      · have hΔ_mem : Δ ∈ List.range 23 := List.mem_range.mpr (by omega)
        have hck_t := List.all_eq_true.mp hsmall_all Δ hΔ_mem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hck_t
        rcases hck_t with ((h2 | h7) | h22) | hcov
        · exact False.elim (refute_delta_2_22 he_pair hp1_mem hp1_p hp2_p hp3_p hp4_p hp5_p hp5_odd
            hp12 hp23 hp34 hp45 ha1_pos ha2_pos ha3_pos ha4_pos ha5_pos hn_eq hsig_eq hn_lt hAb_div hΔ_def
            (Or.inl h2) hPrim)
        · omega
        · exact False.elim (refute_delta_2_22 he_pair hp1_mem hp1_p hp2_p hp3_p hp4_p hp5_p hp5_odd
            hp12 hp23 hp34 hp45 ha1_pos ha2_pos ha3_pos ha4_pos ha5_pos hn_eq hsig_eq hn_lt hAb_div hΔ_def
            (Or.inr h22) hPrim)
        · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
          rw [Bool.and_eq_true] at hcond
          obtain ⟨T, hT, hs⟩ := hvalid_lo iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
          exact ⟨T, Finset.Subset.trans hT (hlo_sub_A0.trans hA0_sub_n), hs⟩
    obtain ⟨T, hT, hTsum⟩ := hDel_cov
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Box295

end Erdos470Boxes295H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 :=
  Erdos470Boxes295H1.Box295.box

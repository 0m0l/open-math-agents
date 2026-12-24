import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H2_R1_H1_R1

-- Credit: @chelindos-eng
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- The sigmaPE, merged-interval, lifting, and complement lemmas are adapted from the sibling proof above.
/- Split on the exponent of 5. For v₅ = 1, lift a complete interval of multiples of 3 from 1215 = 3^5 * 5.
   For v₅ ≥ 2, the supplied hypotheses cover p₁ = 37 and p₁ ≥ 63; p₁ ∈ {29, 31} have nondeficient proper
   divisors; the remaining p₁ ∈ {41, 43, 47, 53, 59, 61} lift ordinary intervals from 3^5 * 5^a (with
   a direct m₄ / p₄ / 3p₄ shift when p₄ > S₄/23), leaving only gaps d ∈ {2, 22}.
   A bounded modular-inverse certificate over (a, b, p₁, e, p₂, i) leaves 11 explicit (x, y) pairs,
   eliminated by parity/squareness, small prime factors, a 3-prime product, and two Pocklington proofs. -/

namespace OddWeird23Gap25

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

private lemma sigmaPE_ratio_mono {p a b : ℕ} (hp : 1 ≤ p) (hab : a ≤ b) :
    sigmaPE p a * p ^ b ≤ sigmaPE p b * p ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    have h1 : sigmaPE p c * p ^ (c + 1) ≤ sigmaPE p (c + 1) * p ^ c := by
      rw [sigmaPE_succ_eq, pow_succ]
      calc sigmaPE p c * (p ^ c * p)
          = (p * sigmaPE p c) * p ^ c := by ring
        _ ≤ (1 + p * sigmaPE p c) * p ^ c := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have h2 : sigmaPE p a * p ^ (c + 1) * p ^ c ≤ sigmaPE p (c + 1) * p ^ a * p ^ c := by
      calc sigmaPE p a * p ^ (c + 1) * p ^ c
          = (sigmaPE p a * p ^ c) * p ^ (c + 1) := by ring
        _ ≤ (sigmaPE p c * p ^ a) * p ^ (c + 1) := Nat.mul_le_mul_right _ ih
        _ = (sigmaPE p c * p ^ (c + 1)) * p ^ a := by ring
        _ ≤ (sigmaPE p (c + 1) * p ^ c) * p ^ a := Nat.mul_le_mul_right _ h1
        _ = sigmaPE p (c + 1) * p ^ a * p ^ c := by ring
    have hpos : 0 < p ^ c := pow_pos (by omega) c
    exact Nat.le_of_mul_le_mul_right h2 hpos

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

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬ p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬ p ∣ m * q ^ e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

/- ### Subset-sum interval machinery -/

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {c S L p : ℕ}
    (hsum : ∑ d ∈ A, d = c * S)
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ S + 1)
    (hcov : ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = c * (S * sigmaPE p a) ∧
      ∀ t, L ≤ t → t ≤ S * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = c * t := by
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, hsum]
    · simpa [sigmaPE] using hcov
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
    have himg_sum : ∑ d ∈ img, d = c * (p * Sk) := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum, hsum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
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
          have hT2'_sum : ∑ d ∈ T2', d = c * (p * q) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * q ≤ t)]
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * Sk ≤ t)]

private def Cover (c w L m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, ∃ S, (∑ d ∈ A, d) = c * S ∧ m ≤ w * S ∧
    ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t

private def CoverR (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, ∃ S, (∑ d ∈ A, d) = S ∧ m ≤ 2 * S ∧
    4616 * (∑ d ∈ m.divisors, d) ≤ 10000 * S ∧
    ∀ t, 23 ≤ t → t ≤ S - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private lemma lift_cover {m p c w L : ℕ} (a : ℕ) (hc : Cover c w L m) (hp : p.Prime)
    (hcop : ¬ p ∣ m) (hsize : w * (2 * L + p * L) ≤ m) (hw : 0 < w := by decide)
    (hL : 0 < L := by decide) : Cover c w L (m * p ^ a) := by
  obtain ⟨A, hsub, S, hsum, hs, hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬ p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  have hstep := Nat.le_of_mul_le_mul_left (hsize.trans hs) hw
  obtain ⟨B, hB, hS, hV⟩ := cover_mul_prime_pow_sym hsum hL hp.two_le hd (by omega) hiv a
  refine ⟨B, ?_, _, hS, ?_, hV⟩
  · intro d h
    obtain ⟨x, hx, j, hj, rfl⟩ := hB d h
    obtain ⟨hx1, hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)

private lemma lift_coverR {m p : ℕ} (a : ℕ) (hc : CoverR m) (hp : p.Prime)
    (hcop : ¬ p ∣ m) (hsize : 2 * (46 + 23 * p) ≤ m) : CoverR (m * p ^ a) := by
  obtain ⟨A, hsub, S, hsum, hs, hrat, hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬ p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  have hstep : 2 * 23 + p * 23 ≤ S + 1 := by
    have := Nat.le_of_mul_le_mul_left (hsize.trans hs) (by decide : 0 < 2)
    omega
  obtain ⟨B, hB, hS, hV⟩ :=
    cover_mul_prime_pow_sym (c := 1) (by simpa using hsum) (by decide) hp.two_le hd hstep
      (by simpa using hiv) a
  refine ⟨B, ?_, S * sigmaPE p a, by simpa using hS, ?_, ?_, by simpa using hV⟩
  · intro d h
    obtain ⟨x, hx, j, hj, rfl⟩ := hB d h
    obtain ⟨hx1, hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · have hcp : Nat.Coprime m (p ^ a) := (hp.coprime_iff_not_dvd.mpr hcop).symm.pow_right a
    rw [sum_divisors_mul_coprime hcp, sum_divisors_prime_pow_eq_sigmaPE hp a]
    calc 4616 * ((∑ d ∈ m.divisors, d) * sigmaPE p a)
        = (4616 * (∑ d ∈ m.divisors, d)) * sigmaPE p a := by ring
      _ ≤ (10000 * S) * sigmaPE p a := Nat.mul_le_mul_right _ hrat
      _ = 10000 * (S * sigmaPE p a) := by ring

private def gaps : List ℕ := [2, 7, 11, 22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 6).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 243 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * L.sum ∧ 4616 * (364 * sigmaPE 5 a) ≤ 10000 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 4000000 in
private lemma base_ok : ((List.range 14).map (· + 2)).all checkBase = true := by
  decide +kernel

private lemma scaled_base : Cover 3 4 1 1215 := by
  have hn : (base 1).Nodup := nodup_of_nodupBool (by decide +kernel)
  have hsum : (∑ d ∈ (base 1).toFinset, d) = 3 * 323 := by
    rw [List.sum_toFinset _ hn]; decide +kernel
  have hd : (base 1).all (fun d => decide (1215 % d = 0 ∧ d < 1215)) = true := by decide +kernel
  refine ⟨_, ?_, 323, hsum, by decide, ?_⟩
  · intro d hd'
    obtain ⟨hdv, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv, hlt⟩
  · have hv : (List.range 323).all (fun t => (subsetSumIvs (base 1)).any
        fun j => decide (j.1 ≤ 3 * t ∧ 3 * t ≤ j.2)) = true := by decide +kernel
    intro t _ ht
    obtain ⟨j, hj, hcond⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hv t (List.mem_range.mpr (by omega)))
    obtain ⟨h1, h2⟩ := of_decide_eq_true hcond
    exact validIvs_subsetSumIvs (base 1) hn j hj _ h1 h2

private lemma sig_243_5 (a : ℕ) : ∑ d ∈ (243 * 5 ^ a).divisors, d = 364 * sigmaPE 5 a := by
  have hcop : Nat.Coprime (3 ^ 5) (5 ^ a) :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by decide)).pow_left 5 |>.pow_right a
  rw [show (243 : ℕ) = 3 ^ 5 by decide, sum_divisors_mul_coprime hcop,
    sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 5,
    sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 5) a]
  rfl

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 16) :
    CoverR (243 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (243 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a - 2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn, hd⟩, hs, hrat⟩, hi⟩, hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (243 * 5 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv, hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, (base a).sum, hsum, hs, by rwa [sig_243_5], ?_⟩
    obtain ⟨j, hj, hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1, h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j, hj, hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1, h2⟩ := of_decide_eq_true hcond
    obtain ⟨T, hT, hv⟩ := hv j hj t h1 h2
    exact ⟨T, hT.trans hsub, hv⟩

/- ### Part 1: v₅ = 1 -/

private lemma six_ratio (p q r s b i j k l : ℕ) {v C D : ℕ} (hv : 2 ≤ v)
    (hp : v ≤ p) (hq : v ≤ q) (hr : v ≤ r) (hs : v ≤ s)
    (hc : C * 2184 * 23 * v ^ 4 ≤ D * 1215 * 22 * (v - 1) ^ 4) :
    C * (2184 * sigmaPE 23 b * (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) ≤
    D * (1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l)) := by
  let x := 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l)
  let y := sigmaPE 23 b * (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)
  have h0 := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (le_refl 23) b).le
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigmaPE_mul_sub_lt_of_le hv hp i).le (sigmaPE_mul_sub_lt_of_le hv hq j).le)
      (sigmaPE_mul_sub_lt_of_le hv hr k).le) (sigmaPE_mul_sub_lt_of_le hv hs l).le)
  have h1 : 22 * (v - 1) ^ 4 * y ≤ 23 * v ^ 4 * x := by
    dsimp only [x, y]
    convert h0 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left (C * 2184) h1
  rw [← mul_assoc _ (23 * v ^ 4)] at h2
  have h3 := h2.trans (Nat.mul_le_mul_right x (by simpa only [mul_assoc] using hc))
  have h4 : 0 < 22 * (v - 1) ^ 4 := by
    have : 0 < v - 1 := by omega
    positivity
  refine Nat.le_of_mul_le_mul_left ?_ h4
  dsimp only [x, y] at h3
  convert h3 using 1 <;> first | rfl | ring

private lemma six_bounds {b p q r s i j k l : ℕ}
    (hb : 1 ≤ b) (hp0 : 29 ≤ p) (hq0 : 31 ≤ q) (hqr : q + 2 ≤ r) (hrs : r + 2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : 1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l) < 10 ^ 21) :
    q ≤ 202599 := by
  have h1 : p ≤ p ^ i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q ^ j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r ^ k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s ^ l := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  by_contra! h'
  have hle : 1215 * 23 ^ 1 * (29 * 202600 * 202602 * 202604) ≤ 1215 * 23 ^ b * (p * q * r * s) := by
    gcongr <;> omega
  omega

private lemma cop_1215 {u : ℕ} (hu : u.Prime) (hu0 : 23 ≤ u) : ¬ u ∣ 1215 := by
  change ¬ u ∣ 243 * 5 ^ 1
  apply not_dvd_extend 1 hu _ (by decide) (by omega)
  change ¬ u ∣ 3 ^ 5
  exact fun hd => (show 3 < u by omega).not_ge (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))

private lemma excludes_six {n b p q r s i j k l : ℕ}
    (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 29 ≤ p) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r) (hrs : r + 2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l))
    (hsig : ∑ d ∈ n.divisors, d =
      2184 * sigmaPE 23 b * (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l))
    (hnmax : n < 10 ^ 21) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hnpos : 0 < n := by
    rw [hn]; have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; positivity
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    have := sum_div_split hnpos; omega
  let d := (∑ z ∈ n.divisors, z) - 2 * n
  have hd : 2 * n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  have hq0 : 31 ≤ q := by omega
  have hr0 : 37 ≤ r := by
    by_contra! hc
    have hr1 : 33 ≤ r := by omega
    interval_cases r <;> revert hr <;> decide
  have hs0 : 41 ≤ s := by
    by_contra! hc
    have hs1 : 39 ≤ s := by omega
    interval_cases s <;> revert hs <;> decide
  have hp1 : p < 61 := by
    by_contra! h61
    have hq67 : 67 ≤ q := by
      by_contra! hc; have : 63 ≤ q := by omega
      interval_cases q <;> revert hq <;> decide
    have hr71 : 71 ≤ r := by
      by_contra! hc; have : 69 ≤ r := by omega
      interval_cases r <;> revert hr <;> decide
    have hs73 : 73 ≤ s := by omega
    have rb := (sigmaPE_mul_sub_lt_of_le (b := 23) (by decide) le_rfl b).le
    have rp := (sigmaPE_mul_sub_lt_of_le (b := 61) (by decide) h61 i).le
    have rq := (sigmaPE_mul_sub_lt_of_le (b := 67) (by decide) hq67 j).le
    have rr := (sigmaPE_mul_sub_lt_of_le (b := 71) (by decide) hr71 k).le
    have rs := (sigmaPE_mul_sub_lt_of_le (b := 73) (by decide) hs73 l).le
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul rb rp) rq) rr) rs
    have hpos : 0 < 22 * 60 * 66 * 70 * 72 := by decide
    have hle : ∑ z ∈ n.divisors, z ≤ 2 * n := by
      rw [hsig, hn]
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 2184 * sigmaPE 23 b * (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) * (22 * 60 * 66 * 70 * 72)
          = 2184 * (sigmaPE 23 b * 22 * (sigmaPE p i * 60) * (sigmaPE q j * 66) * (sigmaPE r k * 70) * (sigmaPE s l * 72)) := by ring
        _ ≤ 2184 * (23 ^ b * 23 * (p ^ i * 61) * (q ^ j * 67) * (r ^ k * 71) * (s ^ l * 73)) :=
            Nat.mul_le_mul_left 2184 hprod
        _ = (2184 * 23 * 61 * 67 * 71 * 73) * (23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l)) := by ring
        _ ≤ (2 * 1215 * 22 * 60 * 66 * 70 * 72) * (23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l)) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 * (1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l)) * (22 * 60 * 66 * 70 * 72) := by ring
    exact hAb.not_ge hle
  have hbound := hnmax
  rw [hn] at hbound
  have hqm : q ≤ 202599 := six_bounds hb hp0 hq0 hqr hrs hi hj hk hl hbound
  have c0 := lift_cover b scaled_base (by decide : Nat.Prime 23)
    (cop_1215 (by decide) le_rfl) (by decide)
  have hm0 : 27945 ≤ 1215 * 23 ^ b :=
    Nat.mul_le_mul_left 1215 (Nat.le_self_pow (by omega : b ≠ 0) 23)
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : 23 < u) : ¬ u ∣ 1215 * 23 ^ b :=
    not_dvd_extend b hu (cop_1215 hu (by omega)) (by decide) hu0
  have c1 := lift_cover i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 810405 ≤ 1215 * 23 ^ b * p ^ i :=
    Nat.mul_le_mul hm0 (hp0.trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬ u ∣ 1215 * 23 ^ b * p ^ i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 25122555 ≤ 1215 * 23 ^ b * p ^ i * q ^ j :=
    Nat.mul_le_mul hm1 (hq0.trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬ u ∣ 1215 * 23 ^ b * p ^ i * q ^ j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have hsig_1215 : ∑ z ∈ (1215 : ℕ).divisors, z = 2184 := by
    rw [show (1215 : ℕ) = 3 ^ 5 * 5 ^ 1 by norm_num, sum_divisors_mul_coprime (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 5,
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 5) 1]
    decide
  have hnot_min : ¬ (b = 1 ∧ i = 1 ∧ j = 1 ∧ p = 29 ∧ q = 31) := by
    rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hd0 := hdef 25122555 (Nat.mem_properDivisors.mpr
      ⟨by rw [hn]; exact ⟨r ^ k * s ^ l, by ring⟩,
       by rw [hn, show 1215 * 23 ^ 1 * (29 ^ 1 * 31 ^ 1 * r ^ k * s ^ l) =
              25122555 * (r ^ k * s ^ l) by ring]
          exact lt_mul_of_one_lt_right (by decide) (by
            have h1 : 1 < r ^ k := one_lt_pow₀ hr.one_lt (by omega)
            have h2 : 1 < s ^ l := one_lt_pow₀ hs.one_lt (by omega)
            exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by omega)))⟩)
    unfold Nat.Deficient at hd0
    have hσm : ∑ z ∈ (25122555 : ℕ).divisors, z = 50319360 := by
      have hc0' : Nat.Coprime 1215 23 :=
        ((by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr (cop_1215 (by decide) le_rfl)).symm
      have hc1' : Nat.Coprime (1215 * 23) 29 := by decide
      have hc2' : Nat.Coprime (1215 * 23 * 29) 31 := by decide
      rw [show (25122555 : ℕ) = 1215 * 23 * 29 * 31 by decide,
        sum_divisors_mul_coprime hc2', sum_divisors_mul_coprime hc1', sum_divisors_mul_coprime hc0',
        hsig_1215,
        show ∑ z ∈ (23 : ℕ).divisors, z = 24 by simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23) 1,
        show ∑ z ∈ (29 : ℕ).divisors, z = 30 by simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 29) 1,
        show ∑ z ∈ (31 : ℕ).divisors, z = 32 by simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 31) 1]
    have := sum_div_split (show 0 < (25122555 : ℕ) by decide)
    omega
  have hm2_big : 29984985 ≤ 1215 * 23 ^ b * p ^ i * q ^ j := by
    by_cases hb2 : 2 ≤ b
    · have : 1215 * 23 ^ 2 * 29 * 31 ≤ 1215 * 23 ^ b * p ^ i * q ^ j := by
        calc 1215 * 23 ^ 2 * 29 * 31
            = 1215 * 23 ^ 2 * (29 * 31) := by ring
          _ ≤ 1215 * 23 ^ b * (p ^ i * q ^ j) := by
              have h1 : 23 ^ 2 ≤ 23 ^ b := Nat.pow_le_pow_right (by decide) hb2
              have h2 : 29 ≤ p ^ i := hp0.trans (Nat.le_self_pow (by omega) _)
              have h3 : 31 ≤ q ^ j := hq0.trans (Nat.le_self_pow (by omega) _)
              gcongr
          _ = 1215 * 23 ^ b * p ^ i * q ^ j := by ring
      omega
    have hb1 : b = 1 := by omega
    by_cases hi2 : 2 ≤ i
    · have : 1215 * 23 * 29 ^ 2 * 31 ≤ 1215 * 23 ^ b * p ^ i * q ^ j := by
        calc 1215 * 23 * 29 ^ 2 * 31
            = 1215 * 23 * (29 ^ 2 * 31) := by ring
          _ ≤ 1215 * 23 ^ b * (p ^ i * q ^ j) := by
              have h1 : 23 ≤ 23 ^ b := Nat.le_self_pow (by omega) _
              have h2 : 29 ^ 2 ≤ p ^ i := (Nat.pow_le_pow_left hp0 2).trans (Nat.pow_le_pow_right (by omega) hi2)
              have h3 : 31 ≤ q ^ j := hq0.trans (Nat.le_self_pow (by omega) _)
              gcongr
          _ = 1215 * 23 ^ b * p ^ i * q ^ j := by ring
      omega
    have hi1 : i = 1 := by omega
    by_cases hj2 : 2 ≤ j
    · have : 1215 * 23 * 29 * 31 ^ 2 ≤ 1215 * 23 ^ b * p ^ i * q ^ j := by
        calc 1215 * 23 * 29 * 31 ^ 2
            = 1215 * 23 * (29 * 31 ^ 2) := by ring
          _ ≤ 1215 * 23 ^ b * (p ^ i * q ^ j) := by
              have h1 : 23 ≤ 23 ^ b := Nat.le_self_pow (by omega) _
              have h2 : 29 ≤ p ^ i := hp0.trans (Nat.le_self_pow (by omega) _)
              have h3 : 31 ^ 2 ≤ q ^ j := (Nat.pow_le_pow_left hq0 2).trans (Nat.pow_le_pow_right (by omega) hj2)
              gcongr
          _ = 1215 * 23 ^ b * p ^ i * q ^ j := by ring
      omega
    have hj1 : j = 1 := by omega
    have hq37 : 37 ≤ q := by
      by_contra! hc
      have hq31 : q = 31 := by
        by_contra hne
        have : 32 ≤ q := by omega
        interval_cases q <;> revert hq <;> decide
      have hp29 : p = 29 := by omega
      exact hnot_min ⟨hb1, hi1, hj1, hp29, hq31⟩
    calc 29984985 = 1215 * 23 ^ 1 * 29 ^ 1 * 37 ^ 1 := by norm_num
      _ ≤ 1215 * 23 ^ b * p ^ i * q ^ j := by
          have h1 : 23 ^ 1 ≤ 23 ^ b := Nat.pow_le_pow_right (by decide) hb
          have h2 : 29 ^ 1 ≤ p ^ i := by rw [pow_one]; exact hp0.trans (Nat.le_self_pow (by omega) _)
          have h3 : 37 ^ 1 ≤ q ^ j := by rw [pow_one]; exact hq37.trans (Nat.le_self_pow (by omega) _)
          gcongr
  have hr_step : 4 * (2 + r) ≤ 1215 * 23 ^ b * p ^ i * q ^ j := by
    by_contra! hgt
    have hr_big : 7496245 ≤ r := by omega
    have h1 : (1215 * 23 ^ b * p ^ i * q ^ j) * (r * s) ≤
        1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l) := by
      have hk1 : r ≤ r ^ k := Nat.le_self_pow (by omega) _
      have hl1 : s ≤ s ^ l := Nat.le_self_pow (by omega) _
      calc (1215 * 23 ^ b * p ^ i * q ^ j) * (r * s)
          = 1215 * 23 ^ b * (p ^ i * q ^ j * r * s) := by ring
        _ ≤ 1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l) := by gcongr
    have h2 : 29984985 * (7496245 * 7496247) ≤ (1215 * 23 ^ b * p ^ i * q ^ j) * (r * s) := by
      gcongr <;> omega
    omega
  have c3 := lift_cover k c2 hr (cop3 hr (by omega)) (by simpa using hr_step)
  have hm3 : 929534535 ≤ 1215 * 23 ^ b * p ^ i * q ^ j * r ^ k :=
    Nat.mul_le_mul hm2 (hr0.trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬ u ∣ 1215 * 23 ^ b * p ^ i * q ^ j * r ^ k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have hd3 : 3 ∣ d := by
    have he := hd
    rw [hsig, hn] at he
    have h3s : 3 ∣ 2184 * sigmaPE 23 b * (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 2184) _) _
    have h3n : 3 ∣ 2 * (1215 * 23 ^ b * (p ^ i * q ^ j * r ^ k * s ^ l)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1215) _) _) _
    omega
  obtain ⟨u, hu⟩ := hd3
  by_cases hstep : 4 * (2 + s) ≤ 1215 * 23 ^ b * p ^ i * q ^ j * r ^ k
  · have c4 : Cover 3 4 1 n := by
      have := lift_cover l c3 hs (cop4 hs (by omega)) (by omega)
      rw [hn]
      simpa only [mul_assoc] using this
    obtain ⟨A, hA, S, _, hsize, hinterval⟩ := c4
    have hub := six_ratio (C := 4) (D := 9) p q r s b i j k l (v := 29) (by decide)
      hp0 (by omega) (by omega) (by omega) (by decide)
    rw [← hsig, ← hn] at hub
    obtain ⟨T, hT, hS⟩ := hinterval u (by omega) (by omega)
    exact pseudoperfect_of_complement hnpos hAb (hT.trans hA) (hS.trans hu.symm)
  · set m3 := 1215 * 23 ^ b * p ^ i * q ^ j * r ^ k
    have hm3_eq : n = m3 * s ^ l := by rw [hn]; dsimp only [m3]; ring
    have hs_big : 232383631 ≤ s := by omega
    have hl1 : l = 1 := by
      by_contra hne
      have hl2 : 2 ≤ l := by omega
      have h1 : m3 * s ^ 2 ≤ n := by
        rw [hm3_eq]; exact Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right hs.pos hl2)
      have h2 : 929534535 * 232383631 ^ 2 ≤ m3 * s ^ 2 := by gcongr
      omega
    subst hl1; rw [pow_one] at hm3_eq
    have hσ_m3 : ∑ z ∈ m3.divisors, z =
        2184 * sigmaPE 23 b * sigmaPE p i * sigmaPE q j * sigmaPE r k := by
      have hc0' : Nat.Coprime 1215 (23 ^ b) :=
        ((by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr
          (cop_1215 (by decide) le_rfl)).symm.pow_right b
      have hc1' : Nat.Coprime (1215 * 23 ^ b) (p ^ i) :=
        (hp.coprime_iff_not_dvd.mpr (cop1 hp (by omega))).symm.pow_right i
      have hc2' : Nat.Coprime (1215 * 23 ^ b * p ^ i) (q ^ j) :=
        (hq.coprime_iff_not_dvd.mpr (cop2 hq (by omega))).symm.pow_right j
      have hc3' : Nat.Coprime (1215 * 23 ^ b * p ^ i * q ^ j) (r ^ k) :=
        (hr.coprime_iff_not_dvd.mpr (cop3 hr (by omega))).symm.pow_right k
      dsimp only [m3]
      rw [sum_divisors_mul_coprime hc3', sum_divisors_mul_coprime hc2',
        sum_divisors_mul_coprime hc1', sum_divisors_mul_coprime hc0',
        hsig_1215,
        sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23) b,
        sum_divisors_prime_pow_eq_sigmaPE hp i,
        sum_divisors_prime_pow_eq_sigmaPE hq j,
        sum_divisors_prime_pow_eq_sigmaPE hr k]
    set s3 := ∑ z ∈ m3.divisors, z
    have hσ_n : ∑ z ∈ n.divisors, z = s3 * (s + 1) := by
      rw [hm3_eq, sum_divisors_mul_coprime (hs.coprime_iff_not_dvd.mpr (cop4 hs (by omega))).symm,
        show s = s ^ 1 by simp, sum_divisors_prime_pow_eq_sigmaPE hs 1]
      simp [sigmaPE, add_comm, s3]
    have hs3_lt : s3 < 2 * m3 := by
      have hd0 := hdef m3 (Nat.mem_properDivisors.mpr
        ⟨by rw [hm3_eq]; exact dvd_mul_right _ _,
         by rw [hm3_eq]; exact lt_mul_of_one_lt_right (by omega) hs.one_lt⟩)
      unfold Nat.Deficient at hd0
      have := sum_div_split (show 0 < m3 by omega); omega
    have h3m3 : 3 ∣ m3 := by
      dsimp only [m3]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1215) _) _) _) _
    have hm3_odd : m3 % 2 = 1 := by
      dsimp only [m3]
      exact Nat.odd_iff.mp ((((((by decide : Odd 1215).mul ((by decide : Odd 23).pow)).mul
        ((hp.odd_of_ne_two (by omega)).pow)).mul ((hq.odd_of_ne_two (by omega)).pow)).mul
        ((hr.odd_of_ne_two (by omega)).pow)))
    have h3s3 : 3 ∣ s3 := by
      rw [hσ_m3]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 2184) _) _) _) _
    have h4s3 : 4 ∣ s3 := by
      rw [hσ_m3]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 4 ∣ 2184) _) _) _) _
    have hgap6 : 6 ≤ 2 * m3 - s3 := by omega
    have hd_val : d + s * (2 * m3 - s3) = s3 := by
      have e1 : 2 * n = 2 * m3 * s := by rw [hm3_eq]; ring
      have e2 : s3 * (s + 1) = s * s3 + s3 := by ring
      have e3 : s * (2 * m3 - s3) + s * s3 = 2 * m3 * s := by
        rw [← mul_add, Nat.sub_add_cancel hs3_lt.le]; ring
      omega
    have h6s : 6 * s ≤ s * (2 * m3 - s3) := by
      rw [Nat.mul_comm s]; exact Nat.mul_le_mul_right s hgap6
    obtain ⟨A, hA, S, _, hsize, hinterval⟩ := c3
    obtain ⟨T, hT, hS⟩ := hinterval u (by omega) (by omega)
    exact pseudoperfect_of_complement hnpos hAb
      (hT.trans (hA.trans (proper_mono (by rw [hm3_eq]; exact dvd_mul_right _ _) hnpos)))
      (hS.trans hu.symm)

/- ### Part 2: v₅ ≥ 2, p₁ ∈ {41, 43, 47, 53, 59, 61} -/

private lemma ratio_bound_5 (a b p1 e p2 i p3 j p4 k : ℕ) {v C D : ℕ}
    (hv : 2 ≤ v) (hp1 : 41 ≤ p1) (hp2 : v ≤ p2) (hp3 : v ≤ p3) (hp4 : v ≤ p4)
    (hc : C * 364 * (5 * 23 * 41 * v ^ 3) ≤ D * 243 * (4 * 22 * 40 * (v - 1) ^ 3)) :
    C * (364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e *
      (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k)) ≤
    D * (243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k)) := by
  let x := 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k)
  let y := sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e *
    (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k)
  have h0 := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul
      (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) (le_refl 5) a).le
      (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (le_refl 23) b).le)
      (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) hp1 e).le)
    (Nat.mul_le_mul (Nat.mul_le_mul
      (sigmaPE_mul_sub_lt_of_le hv hp2 i).le (sigmaPE_mul_sub_lt_of_le hv hp3 j).le)
      (sigmaPE_mul_sub_lt_of_le hv hp4 k).le)
  have h1 : 4 * 22 * 40 * (v - 1) ^ 3 * y ≤ 5 * 23 * 41 * v ^ 3 * x := by
    dsimp only [x, y]
    convert h0 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left (C * 364) h1
  rw [← mul_assoc _ (5 * 23 * 41 * v ^ 3)] at h2
  have h3 := h2.trans (Nat.mul_le_mul_right x (by simpa only [mul_assoc] using hc))
  have h4 : 0 < 4 * 22 * 40 * (v - 1) ^ 3 := by
    have : 0 < v - 1 := by omega
    positivity
  refine Nat.le_of_mul_le_mul_left ?_ h4
  dsimp only [x, y] at h3
  convert h3 using 1 <;> first | rfl | ring

private lemma nondef_29_31 {a b p1 e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e)
    (hp1 : p1 = 29 ∨ p1 = 31) :
    2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e) ≤
      364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e := by
  have hbase : 2 * (243 * 5 ^ 2 * 23 ^ 1 * p1 ^ 1) ≤
      364 * sigmaPE 5 2 * sigmaPE 23 1 * sigmaPE p1 1 := by
    rcases hp1 with rfl | rfl <;> decide
  have r5 := sigmaPE_ratio_mono (p := 5) (by decide) ha
  have r23 := sigmaPE_ratio_mono (p := 23) (by decide) hb
  have rp := sigmaPE_ratio_mono (p := p1) (by rcases hp1 with rfl | rfl <;> decide) he
  have hpos : 0 < 5 ^ 2 * 23 ^ 1 * p1 ^ 1 := by rcases hp1 with rfl | rfl <;> decide
  have h1 : 2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e) * (5 ^ 2 * 23 ^ 1 * p1 ^ 1) ≤
      (364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e) * (5 ^ 2 * 23 ^ 1 * p1 ^ 1) := by
    calc 2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e) * (5 ^ 2 * 23 ^ 1 * p1 ^ 1)
        = (2 * (243 * 5 ^ 2 * 23 ^ 1 * p1 ^ 1)) * (5 ^ a * 23 ^ b * p1 ^ e) := by ring
      _ ≤ (364 * sigmaPE 5 2 * sigmaPE 23 1 * sigmaPE p1 1) * (5 ^ a * 23 ^ b * p1 ^ e) :=
          Nat.mul_le_mul_right _ hbase
      _ = 364 * ((sigmaPE 5 2 * 5 ^ a) * (sigmaPE 23 1 * 23 ^ b) * (sigmaPE p1 1 * p1 ^ e)) := by ring
      _ ≤ 364 * ((sigmaPE 5 a * 5 ^ 2) * (sigmaPE 23 b * 23 ^ 1) * (sigmaPE p1 e * p1 ^ 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul r5 r23) rp)
      _ = (364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e) * (5 ^ 2 * 23 ^ 1 * p1 ^ 1) := by ring
  exact Nat.le_of_mul_le_mul_right h1 hpos

private lemma bounds_ge2 {a b p1 e p2 i p3 j p4 k : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hp1 : 41 ≤ p1) (he : 1 ≤ e)
    (hp2 : 43 ≤ p2) (hp3 : 47 ≤ p3) (hp4 : 53 ≤ p4)
    (hp3lo : p2 + 2 ≤ p3) (hp4lo : p3 + 2 ≤ p4)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k) < 10 ^ 21) :
    a < 16 ∧ b < 8 ∧ e < 7 ∧ i < 7 ∧ p2 ≤ 56000 ∧ p3 ≤ 2100000 := by
  have h1 : p2 ≤ p2 ^ i := Nat.le_self_pow (by omega) _
  have h2 : p3 ≤ p3 ^ j := Nat.le_self_pow (by omega) _
  have h3 : p4 ≤ p4 ^ k := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    suffices 243 * 5 ^ 16 * 23 ^ 1 * 41 ^ 1 * (43 * 47 * 53) ≤
        243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 * p3 * p4) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5 ^ 2 * 23 ^ 8 * 41 ^ 1 * (43 * 47 * 53) ≤
        243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 * p3 * p4) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5 ^ 2 * 23 ^ 1 * 41 ^ 7 * (43 * 47 * 53) ≤
        243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 * p3 * p4) by omega
    gcongr <;> omega
  · by_contra! h
    have hle : 243 * 5 ^ 2 * 23 ^ 1 * 41 ^ 1 * (43 ^ 7 * 47 * 53) ≤
        243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k) := by
      calc 243 * 5 ^ 2 * 23 ^ 1 * 41 ^ 1 * (43 ^ 7 * 47 * 53)
          ≤ 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 * p4) := by gcongr <;> omega
        _ ≤ 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k) := by gcongr
    omega
  · by_contra! h
    have hle : 243 * 5 ^ 2 * 23 ^ 1 * 41 ^ 1 * (56001 * 56003 * 56005) ≤
        243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 * p3 * p4) := by gcongr <;> omega
    omega
  · by_contra! h
    have hle : 243 * 5 ^ 2 * 23 ^ 1 * 41 ^ 1 * (43 * 2100001 * 2100003) ≤
        243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 * p3 * p4) := by gcongr <;> omega
    omega

private lemma cop_243_5 {u a : ℕ} (hu : u.Prime) (hu0 : 23 ≤ u) : ¬ u ∣ 243 * 5 ^ a := by
  apply not_dvd_extend a hu _ (by decide) (by omega)
  change ¬ u ∣ 3 ^ 5
  exact fun hd => (show 3 < u by omega).not_ge (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))

private lemma cover_d_ge23 {m4 p4 k n d : ℕ}
    (hc4 : CoverR m4) (hp4 : p4.Prime) (hcop4 : ¬ p4 ∣ m4) (h3m4 : 3 ∣ m4)
    (hm4_lo : 11577753225 ≤ m4) (hp4_lo : 53 ≤ p4) (hk : 1 ≤ k)
    (hn : n = m4 * p4 ^ k) (hbound : n < 10 ^ 21) (hAb : 2 * n < ∑ z ∈ n.divisors, z)
    (hd_eq : 2 * n + d = ∑ z ∈ n.divisors, z) (hd23 : 23 ≤ d)
    (hodd4 : m4 % 2 = 1) (h4sig : 4 ∣ ∑ z ∈ m4.divisors, z)
    (hdef4 : m4.Deficient) (hub : 3 * (∑ z ∈ n.divisors, z) ≤ 7 * n) :
    n.Pseudoperfect := by
  have hnpos : 0 < n := by rw [hn]; have := hp4.pos; positivity
  obtain ⟨A, hA, S, hsum, hsize, hrat, hiv⟩ := hc4
  have hA_sub : A ⊆ n.properDivisors :=
    hA.trans (proper_mono (by rw [hn]; exact dvd_mul_right _ _) hnpos)
  by_cases hstep : 2 * 23 + p4 * 23 ≤ S + 1
  · have hd_ndvd : ∀ x ∈ A, ¬ p4 ∣ x := fun x hx hpx =>
      hcop4 (hpx.trans (Nat.mem_properDivisors.mp (hA hx)).1)
    obtain ⟨B, hB, hS, hV⟩ :=
      cover_mul_prime_pow_sym (c := 1) (by simpa using hsum) (by decide) hp4.two_le hd_ndvd hstep
        (by simpa using hiv) k
    have hB_sub : B ⊆ n.properDivisors := by
      intro x hx
      obtain ⟨y, hy, j, hj, rfl⟩ := hB x hx
      obtain ⟨hy1, hy2⟩ := Nat.mem_properDivisors.mp (hA hy)
      rw [hn]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hy1 (Nat.pow_dvd_pow p4 hj),
        (Nat.mul_lt_mul_of_pos_right hy2 (pow_pos hp4.pos j)).trans_le
          (Nat.mul_le_mul_left m4 (Nat.pow_le_pow_right hp4.pos hj))⟩
    have hSn : n ≤ 2 * (S * sigmaPE p4 k) := by
      rw [hn, ← mul_assoc]; exact Nat.mul_le_mul hsize (sigmaPE_ge_pow p4 k)
    have hd_ub : d ≤ S * sigmaPE p4 k - 23 := by
      have hd_le : 3 * d ≤ n := by omega
      have hS_big : 100 ≤ S * sigmaPE p4 k := by
        have h1 : 1 ≤ sigmaPE p4 k := sigmaPE_pos p4 k
        nlinarith [hsize, hm4_lo]
      omega
    obtain ⟨T, hT, hTS⟩ := hV d hd23 hd_ub
    exact pseudoperfect_of_complement hnpos hAb (hT.trans hB_sub) (hTS.trans (by omega))
  · -- Large p₄: 23 * p₄ > S - 45 ≥ 0.4616 * σ(m₄) - 45, so k = 1 and σ(m₄) is within 92 of 2*m₄.
    have hσ4 : ∑ z ∈ m4.divisors, z < 2 * m4 := by
      unfold Nat.Deficient at hdef4
      have := sum_div_split (show 0 < m4 by omega)
      omega
    have hS_ge_46 : 46 * m4 ≤ 100 * S := by
      have : 46 * m4 ≤ 46 * (2 * S) := Nat.mul_le_mul_left 46 hsize
      omega
    have hp4_big : 250000000 ≤ p4 := by omega
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have h1 : m4 * p4 ^ 2 ≤ n := by
        rw [hn]; exact Nat.mul_le_mul_left m4 (Nat.pow_le_pow_right hp4.pos hk2)
      have h2 : 11577753225 * 250000000 ^ 2 ≤ m4 * p4 ^ 2 := by gcongr <;> omega
      omega
    subst hk1
    rw [pow_one] at hn
    set s4 := ∑ z ∈ m4.divisors, z
    have hσn : ∑ z ∈ n.divisors, z = s4 * (p4 + 1) := by
      rw [hn, sum_divisors_mul_coprime (hp4.coprime_iff_not_dvd.mpr hcop4).symm]
      rw [show p4 = p4 ^ 1 by simp, sum_divisors_prime_pow_eq_sigmaPE hp4 1]
      simp [sigmaPE, add_comm, s4]
    have hd_val : d + p4 * (2 * m4 - s4) = s4 := by
      have e1 : 2 * n = 2 * m4 * p4 := by rw [hn]; ring
      have e2 : s4 * (p4 + 1) = p4 * s4 + s4 := by ring
      have e3 : p4 * (2 * m4 - s4) + p4 * s4 = 2 * m4 * p4 := by
        rw [← mul_add, Nat.sub_add_cancel hσ4.le]; ring
      omega
    have hgap_ge2 : 2 ≤ 2 * m4 - s4 := by omega
    have hS_923 : 923 * m4 ≤ 1000 * S := by
      have hgap_lt : 2 * m4 - s4 < 50 := by
        by_contra hge
        have h50 : 50 ≤ 2 * m4 - s4 := by omega
        have h1 : 50 * p4 ≤ p4 * (2 * m4 - s4) := by
          rw [Nat.mul_comm p4]; exact Nat.mul_le_mul_right p4 h50
        have h2 : 50 * p4 < s4 := lt_of_le_of_lt h1 (by omega)
        have h3 : S < 23 * p4 + 45 := by omega
        have h4 : 4616 * s4 ≤ 10000 * S := hrat
        have h5 : 4616 * s4 < 230000 * p4 + 450000 := by omega
        have h6 : 230800 * s4 < 230000 * (50 * p4) + 22500000 := by omega
        have h7 : 800 * s4 < 22500000 := by omega
        have h8 : m4 ≤ s4 := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self m4 (by omega))
        omega
      have h1 : 2 * m4 - 50 < s4 := by omega
      have h2 : 4616 * s4 ≤ 10000 * S := hrat
      omega
    have hp4_lo40 : 40 * m4 ≤ 1000 * p4 := by
      have h1 : S < 23 * p4 + 45 := by omega
      omega
    by_cases hd_lo : d ≤ S - 23
    · obtain ⟨T, hT, hTS⟩ := hiv d hd23 hd_lo
      exact pseudoperfect_of_complement hnpos hAb (hT.trans hA_sub) (hTS.trans (by omega))
    · have hp4_2 : 2 * p4 ≤ p4 * (2 * m4 - s4) := by
        rw [Nat.mul_comm p4]; exact Nat.mul_le_mul_right p4 hgap_ge2
      by_cases hd_hi : m4 + 23 ≤ d
      · have hdm_hi : d - m4 ≤ S - 23 := by omega
        obtain ⟨T, hT, hTS⟩ := hiv (d - m4) (by omega) hdm_hi
        have hm4_not : m4 ∉ T := fun hm => (lt_irrefl m4) (Nat.mem_properDivisors.mp (hA (hT hm))).2
        have hm4_mem : m4 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
          ⟨by rw [hn]; exact dvd_mul_right _ _,
           by rw [hn]; exact lt_mul_of_one_lt_right (by omega) hp4.one_lt⟩
        refine pseudoperfect_of_complement hnpos hAb (T := insert m4 T)
          (Finset.insert_subset hm4_mem (hT.trans hA_sub)) ?_
        rw [Finset.sum_insert hm4_not, hTS]; omega
      · -- Middle band: S - 23 < d < m4 + 23. Shift by p4 or 3 * p4.
        have hp4_hi540 : 1000 * p4 ≤ 540 * m4 := by omega
        by_cases hp4_mid : 90 * m4 ≤ 1000 * p4
        · have hsub_lo : 23 ≤ d - p4 := by omega
          have hsub_hi : d - p4 ≤ S - 23 := by omega
          obtain ⟨T, hT, hTS⟩ := hiv (d - p4) hsub_lo hsub_hi
          have hnot : p4 ∉ T := fun hm =>
            hcop4 (Nat.mem_properDivisors.mp (hA (hT hm))).1
          have hmem : p4 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
            ⟨by rw [hn]; exact dvd_mul_left _ _,
             by rw [hn]; exact lt_mul_of_one_lt_left (by omega) (by omega)⟩
          refine pseudoperfect_of_complement hnpos hAb (T := insert p4 T)
            (Finset.insert_subset hmem (hT.trans hA_sub)) ?_
          rw [Finset.sum_insert hnot, hTS]; omega
        · have hsub_lo : 23 ≤ d - 3 * p4 := by omega
          have hsub_hi : d - 3 * p4 ≤ S - 23 := by omega
          obtain ⟨T, hT, hTS⟩ := hiv (d - 3 * p4) hsub_lo hsub_hi
          have hnot : 3 * p4 ∉ T := fun hm =>
            hcop4 ((dvd_mul_left p4 3).trans (Nat.mem_properDivisors.mp (hA (hT hm))).1)
          have hmem : 3 * p4 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
            ⟨by rw [hn]; exact Nat.mul_dvd_mul_right h3m4 p4,
             by rw [hn]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp4.pos⟩
          refine pseudoperfect_of_complement hnpos hAb (T := insert (3 * p4) T)
            (Finset.insert_subset hmem (hT.trans hA_sub)) ?_
          rw [Finset.sum_insert hnot, hTS]; omega

/- ### Modular-inverse certificate for d ∈ {2, 22} -/

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a / b * v) % t) % t)

private def hardXY : List (ℕ × ℕ) :=
  [(6960409597, 6963668261),
   (33161666123, 33197321897),
   (13697264213, 13739200106),
   (31583055281, 31679745626),
   (23049810263, 23134127612),
   (43167737911, 43325647637),
   (12132781117, 12177163432),
   (11796519967, 11878958341),
   (25686465593, 25871999452),
   (21492566071, 21660942229),
   (9730296479, 9816683852)]

private def hasSmallDiv (x p2 : ℕ) : Bool :=
  (x.gcd 7420738134810 != 1) ||
    (List.range ((p2 - 39) / 2)).any fun k => x % (41 + 2 * k) == 0

private lemma no_small_div {x p2 p3 p4 j k : ℕ}
    (hx : x = p3 ^ j * p4 ^ k) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hl3 : p2 < p3) (hl4 : p2 < p4) (h41 : 41 ≤ p2) :
    hasSmallDiv x p2 = false := by
  have hnd : ∀ r, 2 ≤ r → r ≤ p2 → ¬ r ∣ x := by
    intro r hr2 hrp hrd
    have hf := Nat.minFac_prime (by omega : r ≠ 1)
    have hfd : r.minFac ∣ x := (Nat.minFac_dvd r).trans hrd
    have hfl : r.minFac ≤ p2 := (Nat.minFac_le (by omega)).trans hrp
    rw [hx] at hfd
    rcases (hf.dvd_mul.mp hfd) with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hf hp3).mp (hf.dvd_of_dvd_pow h1)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hf hp4).mp (hf.dvd_of_dvd_pow h2)
      omega
  unfold hasSmallDiv
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, List.any_eq_false, beq_iff_eq]
  constructor
  · have hcop : x.Coprime (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37) := by
      have hc : ∀ q : ℕ, q.Prime → q ≤ 37 → x.Coprime q := fun q hq hql =>
        (hq.coprime_iff_not_dvd.mpr (hnd q hq.two_le (by omega))).symm
      repeat' first | apply Nat.Coprime.mul_right | exact hc _ (by decide) (by decide)
    exact hcop
  · intro m hm hmod
    have := List.mem_range.mp hm
    exact hnd (41 + 2 * m) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private def checkRes (m S d p2 w : ℕ) : Bool :=
  let Sh := S / 2
  let dh := d / 2
  let x0 := (w * dh) % Sh
  let K := (10 ^ 21 / m) / Sh
  decide (S = 2 * Sh ∧ 0 < Sh ∧ (m * w + 1) % Sh = 0) &&
    (List.range (K + 1)).all fun k =>
      let x := x0 + Sh * k
      let y := (m * x + dh) / Sh
      decide (10 ^ 21 ≤ m * x ∨ x < (p2 + 2) * (p2 + 4) ∨ y < x) ||
        hasSmallDiv x p2 ||
        hardXY.contains (x, y)

private def checkP2I (m S d p2 i : ℕ) : Bool :=
  let m2 := m * p2 ^ i
  let S2 := S * sigmaPE p2 i
  decide (10 ^ 21 ≤ m2 * ((p2 + 2) * (p2 + 4)) ∨ 2 * m2 ≤ S2 ∨
    S2 * (p2 + 2) * (p2 + 4) ≤ 2 * m2 * (p2 + 1) * (p2 + 3) ∨
    d % Nat.gcd (2 * m2) S2 ≠ 0) ||
  checkRes m2 S2 d p2 (euclid (S2 / 2) 128 (S2 / 2) m2 0 (S2 / 2 - 1))

private def checkP2Loop (m S d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    decide (10 ^ 21 ≤ m * p2 * (p2 + 2) * (p2 + 4) ∨
      S * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * m * (p2 - 1) * (p2 + 1) * (p2 + 3)) ||
    ((p2.gcd 7420738134810 != 1 || (List.range 6).all fun k => checkP2I m S d p2 (k + 1)) &&
      checkP2Loop m S d fuel (p2 + 2))

private def checkP1 (a b p1 e d : ℕ) : Bool :=
  let m := 243 * 5 ^ a * 23 ^ b * p1 ^ e
  let S := 364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e
  decide (10 ^ 21 ≤ m * ((p1 + 2) * (p1 + 4) * (p1 + 6)) ∨ 2 * m ≤ S ∨
    S * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * m * (p1 + 1) * (p1 + 3) * (p1 + 5) ∨
    d % Nat.gcd (2 * m) S ≠ 0) ||
  checkP2Loop m S d 1000 (p1 + 2)

private def p1List : List ℕ := [41, 43, 47, 53, 59, 61]

private def checkB (a b : ℕ) : Bool :=
  p1List.all fun p1 =>
    (List.range 6).all fun e =>
      checkP1 a b p1 (e + 1) 2 && checkP1 a b p1 (e + 1) 22

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private lemma cert_a2 : (List.range 7).all (fun b => checkB 2 (b + 1)) = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private lemma cert_a_rest :
    ((List.range 13).map (· + 3)).all (fun a => (List.range 7).all (fun b => checkB a (b + 1))) = true := by
  decide +kernel

/- ### Fast Pocklington primality proofs for the 11 explicit pairs -/

private def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModF fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (a * sq) % m

private lemma powModF_eq : ∀ fuel a e m, 1 < m → e < 2 ^ fuel → powModF fuel a e m = a ^ e % m
  | 0, a, e, m, hm, h => by
    have : e = 0 := by omega
    subst this; simp [powModF, Nat.mod_eq_of_lt hm]
  | fuel + 1, a, e, m, hm, h => by
    unfold powModF
    split_ifs with hz he
    · subst hz; simp [Nat.mod_eq_of_lt hm]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at h; omega
      dsimp only
      rw [powModF_eq fuel a (e / 2) m hm hlt, ← Nat.mul_mod, ← pow_add,
        show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at h; omega
      dsimp only
      rw [powModF_eq fuel a (e / 2) m hm hlt]
      conv_rhs => rw [show e = 1 + (e / 2 + e / 2) by omega, pow_add, pow_one, pow_add]
      simp [Nat.mul_mod]

private lemma pocklington_dvd_order {n q a : ℕ} (hn : 1 < n) (hq : q.Prime) (hqd : q ∣ n - 1)
    (h1 : a ^ (n - 1) % n = 1) (h2 : Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1)
    (hpos : 1 ≤ a ^ ((n - 1) / q) % n)
    {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) : q ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hmod1 : (a : ZMod r) ^ (n - 1) = 1 := by
    have hd : n ∣ a ^ (n - 1) - 1 := by
      have : a ^ (n - 1) = n * (a ^ (n - 1) / n) + 1 := by
        have := Nat.div_add_mod (a ^ (n - 1)) n; omega
      exact ⟨a ^ (n - 1) / n, by omega⟩
    have hrm : r ∣ a ^ (n - 1) - 1 := hrn.trans hd
    have hge : 1 ≤ a ^ (n - 1) := by
      by_contra h0
      have : a ^ (n - 1) = 0 := by omega
      rw [this, Nat.zero_mod] at h1; exact zero_ne_one h1
    have hz : ((a ^ (n - 1) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrm
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hne : (a : ZMod r) ^ ((n - 1) / q) ≠ 1 := by
    intro heq
    have hz : (((a ^ ((n - 1) / q) : ℕ) - 1 : ℕ) : ZMod r) = 0 := by
      have hge : 1 ≤ a ^ ((n - 1) / q) := by
        by_contra h0
        have : a ^ ((n - 1) / q) = 0 := by omega
        rw [this, Nat.zero_mod] at hpos; omega
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, heq, sub_self]
    have hrm1 : r ∣ a ^ ((n - 1) / q) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hrm2 : r ∣ a ^ ((n - 1) / q) % n - 1 := by
      have hdvd_eq := Nat.div_add_mod (a ^ ((n - 1) / q)) n
      have : r ∣ n * (a ^ ((n - 1) / q) / n) := dvd_mul_of_dvd_left hrn _
      have hsub : a ^ ((n - 1) / q) - 1 =
          n * (a ^ ((n - 1) / q) / n) + (a ^ ((n - 1) / q) % n - 1) := by omega
      rw [hsub] at hrm1
      exact (Nat.dvd_add_right this).mp hrm1
    have hrg : r ∣ Nat.gcd (a ^ ((n - 1) / q) % n - 1) n := Nat.dvd_gcd hrm2 hrn
    rw [h2] at hrg
    exact hr.not_dvd_one hrg
  have hord_dvd : orderOf (a : ZMod r) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hmod1
  have hord_ndvd : ¬ orderOf (a : ZMod r) ∣ (n - 1) / q :=
    fun hd => hne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hq_dvd_ord : q ∣ orderOf (a : ZMod r) := by
    by_contra hnq
    have hcop : Nat.Coprime (orderOf (a : ZMod r)) q :=
      (hq.coprime_iff_not_dvd.mpr hnq).symm
    have hmul : (n - 1) = (n - 1) / q * q := (Nat.div_mul_cancel hqd).symm
    rw [hmul] at hord_dvd
    exact hord_ndvd (hcop.dvd_of_dvd_mul_right hord_dvd)
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    have hn1 : n - 1 ≠ 0 := by omega
    rw [h0, zero_pow hn1] at hmod1
    exact zero_ne_one hmod1
  have hflt : (a : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  exact hq_dvd_ord.trans (orderOf_dvd_of_pow_eq_one hflt)

private lemma prime_of_pocklington1 {n q a : ℕ} (hn : 1 < n) (hq : q.Prime) (hqd : q ∣ n - 1)
    (hsq : n < q ^ 2)
    (h1 : powModF 40 a (n - 1) n = 1)
    (h2 : Nat.gcd (powModF 40 a ((n - 1) / q) n - 1) n = 1)
    (hpos : 1 ≤ powModF 40 a ((n - 1) / q) n)
    (hlt : n - 1 < 2 ^ 40) : n.Prime := by
  rw [powModF_eq 40 a (n - 1) n hn hlt] at h1
  have hlt2 : (n - 1) / q < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  rw [powModF_eq 40 a ((n - 1) / q) n hn hlt2] at h2 hpos
  by_contra hnp
  have hr := Nat.minFac_prime hn.ne'
  have hrsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn.le hnp
  have hqr : q ∣ n.minFac - 1 := pocklington_dvd_order hn hq hqd h1 h2 hpos hr (Nat.minFac_dvd n)
  have hlt_r : q < n.minFac :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hqr)
      (Nat.sub_lt hr.pos one_pos)
  have : q ^ 2 < n.minFac ^ 2 := Nat.pow_lt_pow_left hlt_r (by decide : 2 ≠ 0)
  linarith

private lemma prime_of_pocklington2 {n q1 q2 a : ℕ} (hn : 1 < n)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hne : q1 ≠ q2)
    (hd1 : q1 ∣ n - 1) (hd2 : q2 ∣ n - 1) (hsq : n < (q1 * q2) ^ 2)
    (h1 : powModF 40 a (n - 1) n = 1)
    (hg1 : Nat.gcd (powModF 40 a ((n - 1) / q1) n - 1) n = 1)
    (hg2 : Nat.gcd (powModF 40 a ((n - 1) / q2) n - 1) n = 1)
    (hp1 : 1 ≤ powModF 40 a ((n - 1) / q1) n)
    (hp2 : 1 ≤ powModF 40 a ((n - 1) / q2) n)
    (hlt : n - 1 < 2 ^ 40) : n.Prime := by
  rw [powModF_eq 40 a (n - 1) n hn hlt] at h1
  rw [powModF_eq 40 a ((n - 1) / q1) n hn (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)] at hg1 hp1
  rw [powModF_eq 40 a ((n - 1) / q2) n hn (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)] at hg2 hp2
  by_contra hnp
  have hr := Nat.minFac_prime hn.ne'
  have hrsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn.le hnp
  have h1d : q1 ∣ n.minFac - 1 := pocklington_dvd_order hn hq1 hd1 h1 hg1 hp1 hr (Nat.minFac_dvd n)
  have h2d : q2 ∣ n.minFac - 1 := pocklington_dvd_order hn hq2 hd2 h1 hg2 hp2 hr (Nat.minFac_dvd n)
  have hmd : q1 * q2 ∣ n.minFac - 1 :=
    ((Nat.coprime_primes hq1 hq2).mpr hne).mul_dvd_of_dvd_of_dvd h1d h2d
  have hlt_r : q1 * q2 < n.minFac :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hmd)
      (Nat.sub_lt hr.pos one_pos)
  have : (q1 * q2) ^ 2 < n.minFac ^ 2 := Nat.pow_lt_pow_left hlt_r (by decide : 2 ≠ 0)
  linarith

private lemma is_prime_31583055281 : Nat.Prime 31583055281 :=
  prime_of_pocklington2 (q1 := 857) (q2 := 65809) (a := 3)
    (by decide) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)

private lemma is_prime_25686465593 : Nat.Prime 25686465593 :=
  prime_of_pocklington1 (q := 271619) (a := 3)
    (by decide) (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

private lemma is_prime_674701 : Nat.Prime 674701 :=
  prime_of_pocklington2 (q1 := 13) (q2 := 173) (a := 6)
    (by decide) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)

private lemma sigmaPE_mod2_odd {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    sigmaPE p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have hpow : p ^ (e + 1) % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hp).pow)
    change (sigmaPE p e + p ^ (e + 1)) % 2 = (e + 2) % 2
    omega

private lemma not_hard_odd_y {x y p3 p4 j k : ℕ}
    (hx : x = p3 ^ j * p4 ^ k) (hy : y = sigmaPE p3 j * sigmaPE p4 k)
    (ho3 : p3 % 2 = 1) (ho4 : p4 % 2 = 1) (hyodd : y % 2 = 1)
    {s : ℕ} (h1 : s * s < x) (h2 : x < (s + 1) * (s + 1)) : False := by
  have h1odd : sigmaPE p3 j % 2 = 1 := by
    rw [hy, Nat.mul_mod] at hyodd
    have hlt1 := Nat.mod_lt (sigmaPE p3 j) (by decide : 0 < 2)
    have hlt2 := Nat.mod_lt (sigmaPE p4 k) (by decide : 0 < 2)
    interval_cases h₁ : sigmaPE p3 j % 2 <;> interval_cases h₂ : sigmaPE p4 k % 2 <;> simp_all
  have h2odd : sigmaPE p4 k % 2 = 1 := by
    rw [hy, Nat.mul_mod] at hyodd
    have hlt1 := Nat.mod_lt (sigmaPE p3 j) (by decide : 0 < 2)
    have hlt2 := Nat.mod_lt (sigmaPE p4 k) (by decide : 0 < 2)
    interval_cases h₁ : sigmaPE p3 j % 2 <;> interval_cases h₂ : sigmaPE p4 k % 2 <;> simp_all
  have hj2 : j % 2 = 0 := by have := sigmaPE_mod2_odd ho3 j; omega
  have hk2 : k % 2 = 0 := by have := sigmaPE_mod2_odd ho4 k; omega
  obtain ⟨j', rfl⟩ : ∃ j', j = 2 * j' := ⟨j / 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
  let t := p3 ^ j' * p4 ^ k'
  have hsq : x = t * t := by
    rw [hx]; dsimp only [t]; rw [pow_mul, pow_mul]; ring
  rw [hsq] at h1 h2
  have hs_lt : s < t := by nlinarith
  have ht_lt : t < s + 1 := by nlinarith
  omega

private lemma not_hard_prime_dvd {x y p3 p4 j k q : ℕ}
    (hx : x = p3 ^ j * p4 ^ k) (hy : y = sigmaPE p3 j * sigmaPE p4 k)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hq : q.Prime)
    (hqx : q ∣ x) (hnq2 : ¬ q ^ 2 ∣ x) (hny : ¬ (q + 1) ∣ y) : False := by
  rw [hx] at hqx hnq2
  rcases hq.dvd_mul.mp hqx with h1 | h2
  · have heq := (Nat.prime_dvd_prime_iff_eq hq hp3).mp (hq.dvd_of_dvd_pow h1)
    subst heq
    have hj1 : j = 1 := by
      by_contra hne
      by_cases h0 : j = 0
      · subst h0; simp at h1; exact hq.ne_one h1
      · exact hnq2 ((Nat.pow_dvd_pow q (show 2 ≤ j by omega)).trans (dvd_mul_right _ _))
    subst hj1
    rw [hy] at hny
    exact hny (by simp [sigmaPE, add_comm])
  · have heq := (Nat.prime_dvd_prime_iff_eq hq hp4).mp (hq.dvd_of_dvd_pow h2)
    subst heq
    have hk1 : k = 1 := by
      by_contra hne
      by_cases h0 : k = 0
      · subst h0; simp at h2; exact hq.ne_one h2
      · exact hnq2 ((Nat.pow_dvd_pow q (show 2 ≤ k by omega)).trans (dvd_mul_left _ _))
    subst hk1
    rw [hy] at hny
    exact hny (by simp [sigmaPE, add_comm])

private lemma not_hard_prime {x p3 p4 j k : ℕ}
    (hx : x = p3 ^ j * p4 ^ k) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hpx : x.Prime) : False := by
  have h1 : 1 < p3 ^ j := one_lt_pow₀ hp3.one_lt (by omega)
  have h2 : 1 < p4 ^ k := one_lt_pow₀ hp4.one_lt (by omega)
  rcases hpx.eq_one_or_self_of_dvd (p3 ^ j) ⟨p4 ^ k, hx⟩ with heq | heq <;> nlinarith

private lemma not_hard_3primes {x p3 p4 j k q1 q2 q3 : ℕ}
    (hx : x = p3 ^ j * p4 ^ k) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hd1 : q1 ∣ x) (hd2 : q2 ∣ x) (hd3 : q3 ∣ x) : False := by
  have mem_pair : ∀ q : ℕ, q.Prime → q ∣ x → q = p3 ∨ q = p4 := by
    intro q hq hqd
    rw [hx] at hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp3).mp (hq.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp4).mp (hq.dvd_of_dvd_pow h))
  rcases mem_pair q1 hq1 hd1 with rfl | rfl <;>
  rcases mem_pair q2 hq2 hd2 with rfl | rfl <;>
  rcases mem_pair q3 hq3 hd3 with rfl | rfl <;>
  contradiction

private lemma not_hardXY {x y p3 p4 j k : ℕ}
    (hx : x = p3 ^ j * p4 ^ k) (hy : y = sigmaPE p3 j * sigmaPE p4 k)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (ho3 : p3 % 2 = 1) (ho4 : p4 % 2 = 1)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hmem : hardXY.contains (x, y) = true) : False := by
  have hm := List.contains_iff_mem.mp hmem
  simp only [hardXY, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_hard_odd_y hx hy ho3 ho4 (by decide) (s := 83429) (by decide) (by decide)
  · exact not_hard_odd_y hx hy ho3 ho4 (by decide) (s := 182103) (by decide) (by decide)
  · exact not_hard_prime_dvd hx hy hp3 hp4 (q := 77557) (by norm_num) (by decide) (by decide) (by decide)
  · exact not_hard_prime hx hp3 hp4 hj hk is_prime_31583055281
  · exact not_hard_3primes hx hp3 hp4 (q1 := 127) (q2 := 269) (q3 := 674701)
      (by norm_num) (by norm_num) is_prime_674701 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact not_hard_odd_y hx hy ho3 ho4 (by decide) (s := 207768) (by decide) (by decide)
  · exact not_hard_prime_dvd hx hy hp3 hp4 (q := 281) (by norm_num) (by decide) (by decide) (by decide)
  · exact not_hard_odd_y hx hy ho3 ho4 (by decide) (s := 108611) (by decide) (by decide)
  · exact not_hard_prime hx hp3 hp4 hj hk is_prime_25686465593
  · exact not_hard_odd_y hx hy ho3 ho4 (by decide) (s := 146603) (by decide) (by decide)
  · exact not_hard_prime_dvd hx hy hp3 hp4 (q := 293) (by norm_num) (by decide) (by decide) (by decide)

private lemma cop_small_p2 {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) :
    p.gcd 7420738134810 = 1 := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 37) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma no_gap_cert {a b p1 e p2 i p3 j p4 k d : ℕ}
    (ha : 2 ≤ a) (ha' : a < 16) (hb : 1 ≤ b) (hb' : b < 8)
    (hp1m : p1 ∈ p1List) (he : 1 ≤ e) (he' : e < 7)
    (hp2 : p2.Prime) (hp2lo : p1 + 2 ≤ p2) (hi : 1 ≤ i) (hi' : i < 7)
    (hp3 : p3.Prime) (hp3lo : p2 + 2 ≤ p3) (hj : 1 ≤ j)
    (hp4 : p4.Prime) (hp4lo : p3 + 2 ≤ p4) (hk : 1 ≤ k)
    (hd : d = 2 ∨ d = 22)
    (hsize : 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k) < 10 ^ 21)
    (heq : 2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k)) + d =
      364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k))
    (hdef1 : 364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e < 2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e))
    (hdef2 : 364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * sigmaPE p2 i <
      2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i)) : False := by
  have hp1_41 : 41 ≤ p1 := by
    simp only [p1List, List.mem_cons, List.not_mem_nil, or_false] at hp1m; omega
  have hcb : checkB a b = true := by
    by_cases h2 : a = 2
    · subst h2
      have := List.all_eq_true.mp cert_a2 (b - 1) (List.mem_range.mpr (by omega))
      rwa [show b - 1 + 1 = b by omega] at this
    · have := List.all_eq_true.mp cert_a_rest a
        (List.mem_map.mpr ⟨a - 3, List.mem_range.mpr (by omega), by omega⟩)
      have := List.all_eq_true.mp this (b - 1) (List.mem_range.mpr (by omega))
      rwa [show b - 1 + 1 = b by omega] at this
  have hc1_pair := List.all_eq_true.mp (List.all_eq_true.mp hcb p1 hp1m) (e - 1)
    (List.mem_range.mpr (by omega))
  rw [show e - 1 + 1 = e by omega, Bool.and_eq_true] at hc1_pair
  have hc1 : checkP1 a b p1 e d = true := hd.elim (fun h => h ▸ hc1_pair.1) (fun h => h ▸ hc1_pair.2)
  set m := 243 * 5 ^ a * 23 ^ b * p1 ^ e
  set S := 364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e
  have hsp2 : p2 ≤ p2 ^ i := Nat.le_self_pow (by omega) _
  have hsp3 : p3 ≤ p3 ^ j := Nat.le_self_pow (by omega) _
  have hsp4 : p4 ≤ p4 ^ k := Nat.le_self_pow (by omega) _
  have h1s : m * ((p1 + 2) * (p1 + 4) * (p1 + 6)) < 10 ^ 21 := by
    have : m * ((p1 + 2) * (p1 + 4) * (p1 + 6)) ≤ m * (p2 ^ i * p3 ^ j * p4 ^ k) := by
      gcongr <;> omega
    omega
  have h1a : 2 * m * (p1 + 1) * (p1 + 3) * (p1 + 5) < S * (p1 + 2) * (p1 + 4) * (p1 + 6) := by
    have r2 := (sigmaPE_mul_sub_lt_of_le (b := p1 + 2) (by omega) hp2lo i).le
    have r3 := (sigmaPE_mul_sub_lt_of_le (b := p1 + 4) (by omega) (by omega : p1 + 4 ≤ p3) j).le
    have r4 := (sigmaPE_mul_sub_lt_of_le (b := p1 + 6) (by omega) (by omega : p1 + 6 ≤ p4) k).le
    rw [show p1 + 2 - 1 = p1 + 1 by omega] at r2
    rw [show p1 + 4 - 1 = p1 + 3 by omega] at r3
    rw [show p1 + 6 - 1 = p1 + 5 by omega] at r4
    have hprod : (p1 + 1) * (p1 + 3) * (p1 + 5) * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) ≤
        (p1 + 2) * (p1 + 4) * (p1 + 6) * (p2 ^ i * p3 ^ j * p4 ^ k) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4
      convert this using 1 <;> ring
    have heq' : 2 * m * (p2 ^ i * p3 ^ j * p4 ^ k) < S * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) := by
      have : 0 < d := by rcases hd with rfl | rfl <;> decide
      linarith [heq]
    have hmul := Nat.mul_lt_mul_of_pos_left heq' (show 0 < (p1 + 1) * (p1 + 3) * (p1 + 5) by positivity)
    have hle := Nat.mul_le_mul_left S hprod
    refine Nat.lt_of_mul_lt_mul_right (a := p2 ^ i * p3 ^ j * p4 ^ k) ?_
    calc 2 * m * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p2 ^ i * p3 ^ j * p4 ^ k)
        = (p1 + 1) * (p1 + 3) * (p1 + 5) * (2 * m * (p2 ^ i * p3 ^ j * p4 ^ k)) := by ring
      _ < (p1 + 1) * (p1 + 3) * (p1 + 5) * (S * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k)) := hmul
      _ = S * ((p1 + 1) * (p1 + 3) * (p1 + 5) * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k)) := by ring
      _ ≤ S * ((p1 + 2) * (p1 + 4) * (p1 + 6) * (p2 ^ i * p3 ^ j * p4 ^ k)) := hle
      _ = S * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p2 ^ i * p3 ^ j * p4 ^ k) := by ring
  have h1g : d % Nat.gcd (2 * m) S = 0 := by
    have heq_a : 2 * m * (p2 ^ i * p3 ^ j * p4 ^ k) + d = S * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) := by
      linarith [heq]
    have hmod := congrArg (· % Nat.gcd (2 * m) S) heq_a
    rw [Nat.mul_mod S, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul, Nat.zero_mod,
      Nat.add_mod, Nat.mul_mod (2 * m), Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
      zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
    exact hmod
  simp only [checkP1, Bool.or_eq_true, decide_eq_true_eq] at hc1
  rcases hc1 with (h | h | h | h) | hloop
  · exact h1s.not_ge h
  · exact hdef1.not_ge h
  · exact h1a.not_ge h
  · exact h h1g
  have hreach : ∀ fuel q, q % 2 = 1 → p1 + 2 ≤ q → q ≤ p2 →
      checkP2Loop m S d fuel q = true →
      checkP2I m S d p2 i = true := by
    intro fuel
    induction fuel with
    | zero => intro q _ _ _ h; simp [checkP2Loop] at h
    | succ fuel ih =>
      intro q hqo hlq hqp h
      simp only [checkP2Loop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (hsz | hab) | ⟨hthis, hnext⟩
      · exfalso
        have : m * q * (q + 2) * (q + 4) ≤ m * (p2 ^ i * p3 ^ j * p4 ^ k) := by
          rw [show m * q * (q + 2) * (q + 4) = m * (q * (q + 2) * (q + 4)) by ring]
          gcongr <;> omega
        omega
      · exfalso
        have r2 := (sigmaPE_mul_sub_lt_of_le (b := q) (by omega) hqp i).le
        have r3 := (sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega : q + 2 ≤ p3) j).le
        have r4 := (sigmaPE_mul_sub_lt_of_le (b := q + 4) (by omega) (by omega : q + 4 ≤ p4) k).le
        rw [show q + 2 - 1 = q + 1 by omega] at r3
        rw [show q + 4 - 1 = q + 3 by omega] at r4
        have hprod : (q - 1) * (q + 1) * (q + 3) * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) ≤
            q * (q + 2) * (q + 4) * (p2 ^ i * p3 ^ j * p4 ^ k) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4
          convert this using 1 <;> ring
        have heq' : 2 * m * (p2 ^ i * p3 ^ j * p4 ^ k) < S * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) := by
          have : 0 < d := by rcases hd with rfl | rfl <;> decide
          linarith [heq]
        have hq1 : 0 < q - 1 := by omega
        have hmul := Nat.mul_lt_mul_of_pos_left heq' (show 0 < (q - 1) * (q + 1) * (q + 3) by positivity)
        have hle := Nat.mul_le_mul_left S hprod
        have hcontra : 2 * m * (q - 1) * (q + 1) * (q + 3) < S * q * (q + 2) * (q + 4) := by
          refine Nat.lt_of_mul_lt_mul_right (a := p2 ^ i * p3 ^ j * p4 ^ k) ?_
          calc 2 * m * (q - 1) * (q + 1) * (q + 3) * (p2 ^ i * p3 ^ j * p4 ^ k)
              = (q - 1) * (q + 1) * (q + 3) * (2 * m * (p2 ^ i * p3 ^ j * p4 ^ k)) := by ring
            _ < (q - 1) * (q + 1) * (q + 3) * (S * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k)) := hmul
            _ = S * ((q - 1) * (q + 1) * (q + 3) * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k)) := by ring
            _ ≤ S * (q * (q + 2) * (q + 4) * (p2 ^ i * p3 ^ j * p4 ^ k)) := hle
            _ = S * q * (q + 2) * (q + 4) * (p2 ^ i * p3 ^ j * p4 ^ k) := by ring
        omega
      · rcases Nat.eq_or_lt_of_le hqp with rfl | hlt
        · rcases hthis with hc | hall
          · rw [cop_small_p2 hp2 (by omega)] at hc; simp at hc
          · have := List.all_eq_true.mp hall (i - 1) (List.mem_range.mpr (by omega))
            rwa [show i - 1 + 1 = i by omega] at this
        · have hp2o : p2 % 2 = 1 := hp2.eq_two_or_odd.resolve_left (by omega)
          exact ih (q + 2) (by omega) (by omega) (by omega) hnext
  have hp1o : (p1 + 2) % 2 = 1 := by
    simp only [p1List, List.mem_cons, List.not_mem_nil, or_false] at hp1m; omega
  have hpi := hreach 1000 (p1 + 2) hp1o le_rfl hp2lo hloop
  set m2 := m * p2 ^ i
  set S2 := S * sigmaPE p2 i
  set x := p3 ^ j * p4 ^ k
  set y := sigmaPE p3 j * sigmaPE p4 k
  have heq2 : 2 * m2 * x + d = S2 * y := by
    calc 2 * m2 * x + d
        = 2 * (m * (p2 ^ i * p3 ^ j * p4 ^ k)) + d := by dsimp only [m2, x]; ring
      _ = S * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) := heq
      _ = S2 * y := by dsimp only [S2, y]; ring
  have hsize2 : m2 * x < 10 ^ 21 := by
    dsimp only [m2, x]; rw [show m * p2 ^ i * (p3 ^ j * p4 ^ k) = m * (p2 ^ i * p3 ^ j * p4 ^ k) by ring]
    exact hsize
  have h2s : m2 * ((p2 + 2) * (p2 + 4)) < 10 ^ 21 := by
    have : m2 * ((p2 + 2) * (p2 + 4)) ≤ m2 * x := by
      dsimp only [x]; gcongr <;> omega
    omega
  have h2a : 2 * m2 * (p2 + 1) * (p2 + 3) < S2 * (p2 + 2) * (p2 + 4) := by
    have r3 := (sigmaPE_mul_sub_lt_of_le (b := p2 + 2) (by omega) hp3lo j).le
    have r4 := (sigmaPE_mul_sub_lt_of_le (b := p2 + 4) (by omega) (by omega : p2 + 4 ≤ p4) k).le
    rw [show p2 + 2 - 1 = p2 + 1 by omega] at r3
    rw [show p2 + 4 - 1 = p2 + 3 by omega] at r4
    have hprod : (p2 + 1) * (p2 + 3) * y ≤ (p2 + 2) * (p2 + 4) * x := by
      dsimp only [x, y]; have := Nat.mul_le_mul r3 r4; convert this using 1 <;> ring
    have heq' : 2 * m2 * x < S2 * y := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left heq' (show 0 < (p2 + 1) * (p2 + 3) by positivity)
    have hle := Nat.mul_le_mul_left S2 hprod
    refine Nat.lt_of_mul_lt_mul_right (a := x) ?_
    calc 2 * m2 * (p2 + 1) * (p2 + 3) * x
        = (p2 + 1) * (p2 + 3) * (2 * m2 * x) := by ring
      _ < (p2 + 1) * (p2 + 3) * (S2 * y) := hmul
      _ = S2 * ((p2 + 1) * (p2 + 3) * y) := by ring
      _ ≤ S2 * ((p2 + 2) * (p2 + 4) * x) := hle
      _ = S2 * (p2 + 2) * (p2 + 4) * x := by ring
  have h2g : d % Nat.gcd (2 * m2) S2 = 0 := by
    have hmod := congrArg (· % Nat.gcd (2 * m2) S2) heq2
    rw [Nat.mul_mod S2, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul, Nat.zero_mod,
      Nat.add_mod, Nat.mul_mod (2 * m2), Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
      zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
    exact hmod
  simp only [checkP2I, Bool.or_eq_true, decide_eq_true_eq] at hpi
  rcases hpi with (h | h | h | h) | hres
  · exact h2s.not_ge h
  · exact hdef2.not_ge h
  · exact h2a.not_ge h
  · exact h h2g
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hres
  obtain ⟨⟨hSev, hShpos, hmw⟩, hall⟩ := hres
  set Sh := S2 / 2
  set dh := d / 2
  have hhalf : m2 * x + dh = Sh * y := by
    have hdv : d = 2 * dh := by rcases hd with rfl | rfl <;> decide
    have h2 : 2 * (m2 * x + dh) = 2 * (Sh * y) := by
      calc 2 * (m2 * x + dh) = 2 * m2 * x + 2 * dh := by ring
        _ = 2 * m2 * x + d := by rw [← hdv]
        _ = S2 * y := heq2
        _ = 2 * Sh * y := by dsimp only [S2]; rw [hSev]
        _ = 2 * (Sh * y) := by ring
    omega
  set w := euclid Sh 128 Sh m2 0 (Sh - 1)
  have hxr : x % Sh = (w * dh) % Sh := by
    have he : (m2 * w + 1) * x + w * dh = Sh * (w * y) + x := by linear_combination w * hhalf
    have he' := congrArg (· % Sh) he
    rw [Nat.add_mod, Nat.mul_mod, hmw, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  have hm2pos : 0 < m2 := by have := hp2.pos; positivity
  let kv := x / Sh
  have hkv : kv ≤ (10 ^ 21 / m2) / Sh := Nat.div_le_div_right
    ((Nat.le_div_iff_mul_le hm2pos).mpr (by rw [mul_comm]; exact hsize2.le))
  have hjv := List.all_eq_true.mp hall kv (List.mem_range.mpr (Nat.lt_succ_of_le hkv))
  have hx_eq : (w * dh) % Sh + Sh * kv = x := by rw [← hxr]; exact Nat.mod_add_div x Sh
  have hy_eq : (m2 * x + dh) / Sh = y := by rw [hhalf, Nat.mul_div_cancel_left _ hShpos]
  dsimp only [m2] at hy_eq
  simp only [hx_eq] at hjv
  simp only [hy_eq, Bool.or_eq_true, decide_eq_true_eq] at hjv
  have hxlo : (p2 + 2) * (p2 + 4) ≤ x := by dsimp only [x]; gcongr <;> omega
  have hxy : x ≤ y := Nat.mul_le_mul (sigmaPE_ge_pow _ _) (sigmaPE_ge_pow _ _)
  rcases hjv with ((hbad | hsm) | hhard)
  · rcases hbad with h | h | h
    · exact hsize2.not_ge h
    · exact hxlo.not_gt h
    · exact hxy.not_gt h
  · have hsf := no_small_div (x := x) (p2 := p2) rfl hp3 hp4 (by omega) (by omega) (by omega)
    rw [hsf] at hsm; simp at hsm
  · have ho3 : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
    have ho4 : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
    exact not_hardXY rfl rfl hp3 hp4 ho3 ho4 hj hk hhard

private lemma excludes_ge2 {n a b p1 e p2 i p3 j p4 k : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hp1m : p1 ∈ p1List) (he : 1 ≤ e)
    (hp2 : p2.Prime) (hp2lo : p1 + 2 ≤ p2) (hi : 1 ≤ i)
    (hp3 : p3.Prime) (hp3lo : p2 + 2 ≤ p3) (hj : 1 ≤ j)
    (hp4 : p4.Prime) (hp4lo : p3 + 2 ≤ p4) (hk : 1 ≤ k)
    (hn : n = 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k))
    (hsig : ∑ z ∈ n.divisors, z =
      364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k))
    (hnmax : n < 10 ^ 21) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hp1_41 : 41 ≤ p1 := by
    simp only [p1List, List.mem_cons, List.not_mem_nil, or_false] at hp1m; omega
  have hp1_61 : p1 ≤ 61 := by
    simp only [p1List, List.mem_cons, List.not_mem_nil, or_false] at hp1m; omega
  have hp1 : p1.Prime := by
    simp only [p1List, List.mem_cons, List.not_mem_nil, or_false] at hp1m
    rcases hp1m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp2_43 : 43 ≤ p2 := by omega
  have hp3_47 : 47 ≤ p3 := by
    by_contra! hc; have : 45 ≤ p3 := by omega
    interval_cases p3 <;> revert hp3 <;> decide
  have hp4_53 : 53 ≤ p4 := by
    by_contra! hc; have : 49 ≤ p4 := by omega
    interval_cases p4 <;> revert hp4 <;> decide
  have hnpos : 0 < n := by
    rw [hn]; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity
  have hAb : 2 * n < ∑ z ∈ n.divisors, z := by
    have hAb' : n < ∑ z ∈ n.properDivisors, z := hw.1
    have := sum_div_split hnpos; omega
  have hbound := hnmax; rw [hn] at hbound
  obtain ⟨ha', hb', he', hi', hp2m, hp3m⟩ :=
    bounds_ge2 ha hb hp1_41 he hp2_43 hp3_47 hp4_53 hp3lo hp4lo hi hj hk hbound
  obtain ⟨hc0, hsmall⟩ := base_cover ha ha'
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : 23 < u) : ¬ u ∣ 243 * 5 ^ a * 23 ^ b :=
    not_dvd_extend b hu (cop_243_5 hu (by omega)) (by decide) hu0
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p1 < u) : ¬ u ∣ 243 * 5 ^ a * 23 ^ b * p1 ^ e :=
    not_dvd_extend e hu (cop1 hu (by omega)) (by omega) hu0
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : p2 < u) : ¬ u ∣ 243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i :=
    not_dvd_extend i hu (cop2 hu (by omega)) (by omega) hu0
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : p3 < u) :
      ¬ u ∣ 243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i * p3 ^ j :=
    not_dvd_extend j hu (cop3 hu (by omega)) (by omega) hu0
  have hm0 : 6075 ≤ 243 * 5 ^ a := Nat.mul_le_mul_left 243 (Nat.pow_le_pow_right (n := 5) (by decide) ha)
  have c1 := lift_coverR b hc0 (by decide : Nat.Prime 23) (cop_243_5 (by decide) le_rfl) (le_trans (by decide) hm0)
  have hm1 : 139725 ≤ 243 * 5 ^ a * 23 ^ b :=
    calc 139725 = 6075 * 23 := by norm_num
      _ ≤ 243 * 5 ^ a * 23 ^ b := Nat.mul_le_mul hm0 (Nat.le_self_pow (by omega) 23)
  have c2 := lift_coverR e c1 hp1 (cop1 hp1 (by omega)) (by omega)
  have hm2 : 5728725 ≤ 243 * 5 ^ a * 23 ^ b * p1 ^ e :=
    Nat.mul_le_mul hm1 (hp1_41.trans (Nat.le_self_pow (by omega) _))
  have c3 := lift_coverR i c2 hp2 (cop2 hp2 (by omega)) (by omega)
  have hm3 : 246335175 ≤ 243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i :=
    Nat.mul_le_mul hm2 (hp2_43.trans (Nat.le_self_pow (by omega) _))
  have c4 := lift_coverR j c3 hp3 (cop3 hp3 (by omega)) (by omega)
  have hm4 : 11577753225 ≤ 243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i * p3 ^ j :=
    Nat.mul_le_mul hm3 (hp3_47.trans (Nat.le_self_pow (by omega) _))
  let d := (∑ z ∈ n.divisors, z) - 2 * n
  have hd_eq : 2 * n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  set m4 := 243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i * p3 ^ j
  have hdef_m : ∀ (m0 : ℕ), 0 < m0 → m0 ∣ n → m0 < n → ∑ z ∈ m0.divisors, z < 2 * m0 := by
    intro m0 hm0p hmd hmlt
    have hd0 := hdef m0 (Nat.mem_properDivisors.mpr ⟨hmd, hmlt⟩)
    unfold Nat.Deficient at hd0
    have := sum_div_split hm0p; omega
  have hσ1 : ∑ z ∈ (243 * 5 ^ a * 23 ^ b * p1 ^ e).divisors, z =
      364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e := by
    have hc23 : Nat.Coprime (243 * 5 ^ a) (23 ^ b) :=
      ((by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr
        (cop_243_5 (by decide) le_rfl)).symm.pow_right b
    have hcp1 : Nat.Coprime (243 * 5 ^ a * 23 ^ b) (p1 ^ e) :=
      (hp1.coprime_iff_not_dvd.mpr (cop1 hp1 (by omega))).symm.pow_right e
    rw [sum_divisors_mul_coprime hcp1, sum_divisors_mul_coprime hc23,
      sig_243_5, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23) b,
      sum_divisors_prime_pow_eq_sigmaPE hp1 e]
  by_cases hlow : d < 23
  · have hgap : d ∈ gaps := by
      by_contra hng
      obtain ⟨T, hT, hS⟩ := hsmall d hlow hng
      have hdm : 243 * 5 ^ a ∣ n := by
        rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      exact hw.2 (pseudoperfect_of_complement hnpos hAb (hT.trans (proper_mono hdm hnpos)) hS)
    have hdeven : d % 2 = 0 := by
      have hev : 2 ∣ ∑ z ∈ n.divisors, z := by
        rw [hsig]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (by decide : 2 ∣ 364) _) _) _) _
      omega
    have hd222 : d = 2 ∨ d = 22 := by
      simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hgap
      omega
    have hdef1 : 364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e <
        2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e) := by
      rw [← hσ1]
      exact hdef_m _ (by omega) (by rw [hn]; exact dvd_mul_right _ _)
        (by rw [hn]; exact lt_mul_of_one_lt_right (by omega) (by
          have h1 : 1 < p2 ^ i := one_lt_pow₀ hp2.one_lt (by omega)
          have h2 : 1 < p3 ^ j := one_lt_pow₀ hp3.one_lt (by omega)
          have h3 : 1 < p4 ^ k := one_lt_pow₀ hp4.one_lt (by omega)
          exact lt_of_lt_of_le h1 (le_trans (Nat.le_mul_of_pos_right _ (by omega))
            (Nat.le_mul_of_pos_right _ (by omega)))))
    have hdef2 : 364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * sigmaPE p2 i <
        2 * (243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i) := by
      have hσ2 : ∑ z ∈ (243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i).divisors, z =
          364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * sigmaPE p2 i := by
        have hcp2 : Nat.Coprime (243 * 5 ^ a * 23 ^ b * p1 ^ e) (p2 ^ i) :=
          (hp2.coprime_iff_not_dvd.mpr (cop2 hp2 (by omega))).symm.pow_right i
        rw [sum_divisors_mul_coprime hcp2,
          hσ1, sum_divisors_prime_pow_eq_sigmaPE hp2 i]
      rw [← hσ2]
      refine hdef_m _ (by omega) ?_ ?_
      · rw [hn, show p2 ^ i * p3 ^ j * p4 ^ k = p2 ^ i * (p3 ^ j * p4 ^ k) by ring, ← mul_assoc]
        exact dvd_mul_right _ _
      · rw [hn, show p2 ^ i * p3 ^ j * p4 ^ k = p2 ^ i * (p3 ^ j * p4 ^ k) by ring, ← mul_assoc]
        exact lt_mul_of_one_lt_right (by omega) (by
          have h2 : 1 < p3 ^ j := one_lt_pow₀ hp3.one_lt (by omega)
          have h3 : 1 < p4 ^ k := one_lt_pow₀ hp4.one_lt (by omega)
          exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (by omega)))
    exact no_gap_cert ha ha' hb hb' hp1m he he' hp2 hp2lo hi hi' hp3 hp3lo hj hp4 hp4lo hk
      hd222 hbound (by rw [hsig, hn] at hd_eq; exact hd_eq) hdef1 hdef2
  · have hub := ratio_bound_5 a b p1 e p2 i p3 j p4 k (v := 43) (C := 3) (D := 7)
      (by decide) hp1_41 hp2_43 (by omega) (by omega) (by decide)
    rw [← hsig, ← hn] at hub
    have h4sig : 4 ∣ ∑ z ∈ m4.divisors, z := by
      have hσ4 : ∑ z ∈ m4.divisors, z =
          364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * sigmaPE p2 i * sigmaPE p3 j := by
        have hcp2 : Nat.Coprime (243 * 5 ^ a * 23 ^ b * p1 ^ e) (p2 ^ i) :=
          (hp2.coprime_iff_not_dvd.mpr (cop2 hp2 (by omega))).symm.pow_right i
        have hcp3 : Nat.Coprime (243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i) (p3 ^ j) :=
          (hp3.coprime_iff_not_dvd.mpr (cop3 hp3 (by omega))).symm.pow_right j
        dsimp only [m4]
        rw [sum_divisors_mul_coprime hcp3,
          sum_divisors_prime_pow_eq_sigmaPE hp3 j,
          sum_divisors_mul_coprime hcp2,
          hσ1, sum_divisors_prime_pow_eq_sigmaPE hp2 i]
      rw [hσ4]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 364) _) _) _) _) _
    have hodd4 : m4 % 2 = 1 := by
      dsimp only [m4]
      exact Nat.odd_iff.mp ((((((by decide : Odd 243).mul ((by decide : Odd 5).pow)).mul
        ((by decide : Odd 23).pow)).mul ((hp1.odd_of_ne_two (by omega)).pow)).mul
        ((hp2.odd_of_ne_two (by omega)).pow)).mul ((hp3.odd_of_ne_two (by omega)).pow))
    have h3m4 : 3 ∣ m4 := by
      dsimp only [m4]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 243) _) _) _) _) _
    have hdef4 : m4.Deficient :=
      hdef m4 (Nat.mem_properDivisors.mpr
        ⟨by rw [hn]; dsimp only [m4]; exact ⟨p4 ^ k, by ring⟩,
         by rw [hn]; dsimp only [m4]
            rw [show 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k) =
                243 * 5 ^ a * 23 ^ b * p1 ^ e * p2 ^ i * p3 ^ j * p4 ^ k by ring]
            exact lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ hp4.one_lt (by omega))⟩)
    exact hw.2 (cover_d_ge23 c4 hp4 (cop4 hp4 (by omega)) h3m4 hm4 hp4_53 hk
      (by rw [hn]; dsimp only [m4]; ring) hnmax hAb hd_eq (by omega) hodd4 h4sig hdef4 hub)

end OddWeird23Gap25

open OddWeird23Gap25 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro ⟨h37, h63⟩ xs ys ⟨hxs, hys, hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p23', b⟩, xs3, h23, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  rcases h23 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 5 := (he3_eq rfl).symm
  subst e3
  rcases ys with _ | ⟨⟨p1, e⟩, _ | ⟨⟨p2, i⟩, _ | ⟨⟨p3, j⟩, _ | ⟨⟨p4, k⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨lp1, _, hp1, _, he, lp2, _, hp2, _, hi, lp3, _, hp3, _, hj, lp4, _, hp4, _, hk, _⟩
  have hp1_29 : 29 ≤ p1 := by
    by_contra! hc; change 25 ≤ p1 at lp1; change Nat.Prime p1 at hp1
    interval_cases p1 <;> revert hp1 <;> decide
  by_cases ha2 : 2 ≤ a
  · have hslot3 : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 5, true), (5, 2, false), (23, 1, false)] [(3, 5), (5, a), (23, b)] :=
      .cons (by decide) (.cons ⟨Nat.prime_five, rfl, ha2, by simp⟩ (.cons ⟨by change Nat.Prime 23; decide, rfl, hb, by simp⟩ .nil))
    by_cases hp1_63 : 63 ≤ p1
    · exact h63 [(3, 5), (5, a), (23, b)] [(p1, e), (p2, i), (p3, j), (p4, k)]
        ⟨hslot3, ⟨hp1_63, by omega, hp1, by exact hp1.odd_of_ne_two (by omega), he,
          lp2, by omega, hp2, hp2.odd_of_ne_two (by omega), hi,
          lp3, by omega, hp3, hp3.odd_of_ne_two (by omega), hj,
          lp4, by omega, hp4, hp4.odd_of_ne_two (by omega), hk, trivial⟩, rfl⟩
        hgood hnmax hw hdef
    by_cases hp1_37 : p1 = 37
    · subst p1
      have hslot4 : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          [(3, 5, true), (5, 2, false), (23, 1, false), (37, 1, false)]
          [(3, 5), (5, a), (23, b), (37, e)] :=
        .cons (by decide) (.cons ⟨Nat.prime_five, rfl, ha2, by simp⟩
          (.cons ⟨by change Nat.Prime 23; decide, rfl, hb, by simp⟩ (.cons ⟨by change Nat.Prime 37; decide, rfl, he, by simp⟩ .nil)))
      exact h37 [(3, 5), (5, a), (23, b), (37, e)] [(p2, i), (p3, j), (p4, k)]
        ⟨hslot4, ⟨lp2, by omega, hp2, hp2.odd_of_ne_two (by omega), hi,
          lp3, by omega, hp3, hp3.odd_of_ne_two (by omega), hj,
          lp4, by omega, hp4, hp4.odd_of_ne_two (by omega), hk, trivial⟩, rfl⟩
        hgood hnmax hw hdef
    have hcases : p1 = 29 ∨ p1 = 31 ∨ p1 ∈ p1List := by
      have hlt63 : p1 < 63 := by omega
      change Nat.Prime p1 at hp1
      interval_cases p1 <;> first
        | (left; rfl)
        | (right; left; rfl)
        | (right; right; decide)
        | (exact absurd rfl hp1_37)
        | (exfalso; norm_num at hp1)
    have hn_eq : n = 243 * 5 ^ a * 23 ^ b * p1 ^ e * (p2 ^ i * p3 ^ j * p4 ^ k) := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      ring
    have hsig_eq : ∑ z ∈ n.divisors, z =
        364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE p1 e * (sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) := by
      have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
      dsimp only [n]; rw [hs']
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, show sigmaPE 3 5 = 364 by decide]
      ring
    rcases hcases with rfl | rfl | hp1m
    · have hm := nondef_29_31 ha2 hb he (Or.inl rfl)
      have hσm : ∑ z ∈ (243 * 5 ^ a * 23 ^ b * 29 ^ e).divisors, z =
          364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 29 e := by
        have hc23 : Nat.Coprime (243 * 5 ^ a) (23 ^ b) :=
          ((by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr
            (cop_243_5 (by decide) le_rfl)).symm.pow_right b
        have hc29 : Nat.Coprime (243 * 5 ^ a * 23 ^ b) (29 ^ e) :=
          ((by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr
            (not_dvd_extend b (by decide) (cop_243_5 (by decide) (by decide)) (by decide) (by decide))).symm.pow_right e
        rw [sum_divisors_mul_coprime hc29, sum_divisors_mul_coprime hc23,
          sig_243_5, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23) b,
          sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 29) e]
      have hd0 := hdef (243 * 5 ^ a * 23 ^ b * 29 ^ e) (Nat.mem_properDivisors.mpr
        ⟨by rw [hn_eq]; exact dvd_mul_right _ _,
         by rw [hn_eq]; exact lt_mul_of_one_lt_right (by positivity)
              (by
                have h1 : 1 < p2 ^ i := one_lt_pow₀ hp2.one_lt (by omega)
                have h2 : 1 < p3 ^ j := one_lt_pow₀ hp3.one_lt (by omega)
                have h3 : 1 < p4 ^ k := one_lt_pow₀ hp4.one_lt (by omega)
                exact lt_of_lt_of_le h1 (le_trans (Nat.le_mul_of_pos_right _ (by omega))
                  (Nat.le_mul_of_pos_right _ (by omega))))⟩)
      unfold Nat.Deficient at hd0
      have := sum_div_split (show 0 < 243 * 5 ^ a * 23 ^ b * 29 ^ e by positivity)
      dsimp only at hm
      omega
    · have hm := nondef_29_31 ha2 hb he (Or.inr rfl)
      have hσm : ∑ z ∈ (243 * 5 ^ a * 23 ^ b * 31 ^ e).divisors, z =
          364 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 31 e := by
        have hc23 : Nat.Coprime (243 * 5 ^ a) (23 ^ b) :=
          ((by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr
            (cop_243_5 (by decide) le_rfl)).symm.pow_right b
        have hc31 : Nat.Coprime (243 * 5 ^ a * 23 ^ b) (31 ^ e) :=
          ((by decide : Nat.Prime 31).coprime_iff_not_dvd.mpr
            (not_dvd_extend b (by decide) (cop_243_5 (by decide) (by decide)) (by decide) (by decide))).symm.pow_right e
        rw [sum_divisors_mul_coprime hc31, sum_divisors_mul_coprime hc23,
          sig_243_5, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23) b,
          sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 31) e]
      have hd0 := hdef (243 * 5 ^ a * 23 ^ b * 31 ^ e) (Nat.mem_properDivisors.mpr
        ⟨by rw [hn_eq]; exact dvd_mul_right _ _,
         by rw [hn_eq]; exact lt_mul_of_one_lt_right (by positivity)
              (by
                have h1 : 1 < p2 ^ i := one_lt_pow₀ hp2.one_lt (by omega)
                have h2 : 1 < p3 ^ j := one_lt_pow₀ hp3.one_lt (by omega)
                have h3 : 1 < p4 ^ k := one_lt_pow₀ hp4.one_lt (by omega)
                exact lt_of_lt_of_le h1 (le_trans (Nat.le_mul_of_pos_right _ (by omega))
                  (Nat.le_mul_of_pos_right _ (by omega))))⟩)
      unfold Nat.Deficient at hd0
      have := sum_div_split (show 0 < 243 * 5 ^ a * 23 ^ b * 31 ^ e by positivity)
      dsimp only at hm
      omega
    · exact excludes_ge2 ha2 hb hp1m he hp2 lp2 hi hp3 lp3 hj hp4 lp4 hk hn_eq hsig_eq hnmax hw hdef
  · have ha1 : a = 1 := by change 1 ≤ a at ha; omega
    subst a
    have hn_eq : n = 1215 * 23 ^ b * (p1 ^ e * p2 ^ i * p3 ^ j * p4 ^ k) := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      ring
    have hsig_eq : ∑ z ∈ n.divisors, z =
        2184 * sigmaPE 23 b * (sigmaPE p1 e * sigmaPE p2 i * sigmaPE p3 j * sigmaPE p4 k) := by
      have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
      dsimp only [n]; rw [hs']
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, show sigmaPE 3 5 = 364 by decide,
        show sigmaPE 5 1 = 6 by decide]
      ring
    exact excludes_six hb hp1 hp2 hp3 hp4 hp1_29 lp2 lp3 lp4 he hi hj hk hn_eq hsig_eq hnmax hw hdef

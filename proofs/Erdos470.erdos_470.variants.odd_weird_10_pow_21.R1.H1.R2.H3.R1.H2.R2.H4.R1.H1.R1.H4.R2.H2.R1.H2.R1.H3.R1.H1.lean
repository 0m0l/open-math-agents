import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1

namespace SR1H1

/- ### Part 1: Divisor sums and complement pseudoperfectness -/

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

private lemma abundant_two_mul_lt {n : ℕ} (hn : 0 < n) (hAb : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  unfold Nat.Abundant at hAb
  omega


/- ### Part 2: Verified merged interval-list subset-sum certifier -/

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


/- ### Part 3: Small-difference checker (Good / chk) -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 7, 11, 22]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * u + D ∧ u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (u * q ^ e)) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  3 ∣ u → 5 ∣ u → Nat.Coprime u 154 → s < 2 * u → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (u * T) + D ∧ u * T < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (u * q ^ e * T) + D := hW
        _ = 2 * (u * (q ^ e * T)) + D := by ring
    · calc u * (q ^ e * T) = u * q ^ e * T := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D < 23 ∧ D ∣ 154 ∧ ¬ 3 ∣ D ∧ ¬ 5 ∣ D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl <;> decide

private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * u * (q - 1) ^ ys.length < s * q ^ ys.length ∧ u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (u * T) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * u * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * u * (q - 1) ^ ys.length)
          = 2 * (u * T) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc u * q ^ ys.length ≤ u * T := Nat.mul_le_mul_left _ hqk
      _ < NB := hsz

private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h3u : 3 ∣ u) (h5u : 5 ∣ u) (hD : D ∈ Ds) (hu : Nat.Coprime u 154)
    (h : Sol D u s lo ys) : s % 3 ≠ 0 ∧ s % 5 ≠ 0 ∧ Nat.gcd s u = 1 := by
  obtain ⟨-, -, hD154, hn3, hn5⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  refine ⟨?_, ?_, ?_⟩
  · intro hs3
    have h1 : 3 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hs3) W
    rw [hW] at h1
    have h2 : 3 ∣ 2 * (u * T) := Dvd.dvd.mul_left (Dvd.dvd.mul_right h3u T) 2
    exact hn3 ((Nat.dvd_add_right h2).mp h1)
  · intro hs5
    have h1 : 5 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hs5) W
    rw [hW] at h1
    have h2 : 5 ∣ 2 * (u * T) := Dvd.dvd.mul_left (Dvd.dvd.mul_right h5u T) 2
    exact hn5 ((Nat.dvd_add_right h2).mp h1)
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (u * T) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    have hg154 : Nat.Coprime g 154 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg154 (dvd_trans hgD hD154)

private lemma prime_coprime154 {q : ℕ} (hq : q.Prime) (h47 : 47 ≤ q) : Nat.Coprime q 154 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h' : q ∣ 2 * 7 * 11 := by simpa using h
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0) && !(Nat.beq (q % 17) 0) &&
    !(Nat.beq (q % 19) 0) && !(Nat.beq (q % 23) 0) && !(Nat.beq (q % 29) 0) &&
    !(Nat.beq (q % 31) 0) && !(Nat.beq (q % 37) 0) && !(Nat.beq (q % 41) 0) &&
    !(Nat.beq (q % 43) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 3) 0) && !(Nat.beq (s % 5) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * u)

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let d := 2 * u - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ u s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 7 && lastD u s lo 11 && lastD u s lo 22

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * u * (q - 1) ^ k) (s * q ^ k) && Nat.blt (u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi =>
    qLoop (k + 2) u s hi (fun u' s' lo' => chk (k + 1) u' s' lo' NB) 1000000000 lo

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {u s : ℕ} (h1 : s % 3 ≠ 0) (h2 : s % 5 ≠ 0) (h3 : Nat.gcd s u = 1)
    (h4 : s < 2 * u) : okB u s = true := by
  simp only [okB, beqF h1, beqF h2, Nat.beq_eq.mpr h3, Nat.blt_eq.mpr h4]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h47 : 47 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 43 → q % p ≠ 0 := by
    intro p hp hp43 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  simp only [wheelB,
    beqF (hne 3 (by norm_num) (by norm_num)),
    beqF (hne 5 (by norm_num) (by norm_num)),
    beqF (hne 7 (by norm_num) (by norm_num)),
    beqF (hne 11 (by norm_num) (by norm_num)),
    beqF (hne 13 (by norm_num) (by norm_num)),
    beqF (hne 17 (by norm_num) (by norm_num)),
    beqF (hne 19 (by norm_num) (by norm_num)),
    beqF (hne 23 (by norm_num) (by norm_num)),
    beqF (hne 29 (by norm_num) (by norm_num)),
    beqF (hne 31 (by norm_num) (by norm_num)),
    beqF (hne 37 (by norm_num) (by norm_num)),
    beqF (hne 41 (by norm_num) (by norm_num)),
    beqF (hne 43 (by norm_num) (by norm_num))]
  rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ _ _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := by
      simp only [leafB, Bool.and_eq_true] at h
      simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨hD0, -, -, -, -⟩ := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * u * q ^ e + D := by rw [heq]; ring
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * u - s) - 1) / (2 * u - s)) = true then
        (s - D + (2 * u - s) - 1) / (2 * u - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hq47 : 47 ≤ q) (h3u : 3 ∣ u) (h5u : 5 ∣ u) (hu : Nat.Coprime u 154)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (u * q ^ e) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h3' : 3 ∣ u * q ^ j := Dvd.dvd.mul_right h3u _
        have h5' : 5 ∣ u * q ^ j := Dvd.dvd.mul_right h5u _
        have hcop : Nat.Coprime (u * q ^ j) 154 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime154 hq hq47))
        obtain ⟨hf1, hf2, hf3⟩ := sol_filter h3' h5' hD hcop hsol
        have hok := okB_of hf1 hf2 hf3 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 h3' h5' hcop hdef D hD ys hlen ?_ hsol
        intro x hx
        have hu0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · subst h0; simp at hu
          · exact h0
        have hx1 := hhd x hx
        have : T ≤ u * q ^ j * T := by
          have hp : 0 < u * q ^ j := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ u * q ^ j * T := Nat.mul_le_mul_right T hp
        omega
      · exact eLoop_sound hk hq hq47 h3u h5u hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : u * q ^ j * q ^ k' ≤ u * q ^ e * T :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (h3u : 3 ∣ u) (h5u : 5 ∣ u) (hu : Nat.Coprime u 154)
    (hnext : ∀ q u' s', q % 2 = 1 → 47 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 47 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h47, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h47)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq h47 h3u h5u hu (hnext q · · hodd h47) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk h3u h5u hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := (Ds_pos hD).1
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hqh, c1, c2⟩

private lemma chk_sound :
    ∀ (k u s lo hi : ℕ), chk k u s lo hi = true → lo % 2 = 1 → 47 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chk] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h47 => by
    intro h3u h5u hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) h3u h5u hu ?_ 1000000000 lo hodd h47 h D hD ys hlen hhd hsol
    intro q u' s' _ _ hn
    exact chk_sound (k + 1) u' s' (q + 2) NB hn (by omega) (by omega)

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro h3u h5u hcop hdef D hD ys _ _ hsol
  obtain ⟨hf1, hf2, hf3⟩ := sol_filter h3u h5u hD hcop hsol
  have hok := okB_of hf1 hf2 hf3 hdef
  rw [hok] at h
  cases h

private lemma good_of_big {k u s lo hi : ℕ} (hlo : 2 ≤ lo) (h : NB ≤ u * lo ^ k) : Good k u s lo hi := by
  intro _ _ _ _ D hD ys hlen _ hsol
  have hD0 := (Ds_pos hD).1
  have hc := (sol_cond hD0 hlo le_rfl hsol).2
  rw [hlen] at hc
  omega

private def rootAll : Bool :=
  (List.range 11).all fun i => (List.range 14).all fun j =>
    let a := i + 4
    let b := j + 2
    let u := 3 ^ a * 5 ^ b
    let s := sigmaPE 3 a * sigmaPE 5 b
    !Nat.blt (u * 47 ^ 5) NB || !okB u s || chk 5 u s 47 NB

private lemma rootAll_ok : rootAll = true := by decide +kernel

private lemma root_good {a b : ℕ} (ha : 4 ≤ a) (ha14 : a ≤ 14) (hb : 2 ≤ b) :
    Good 5 (3 ^ a * 5 ^ b) (sigmaPE 3 a * sigmaPE 5 b) 47 NB := by
  by_cases hb15 : b ≤ 15
  · have h1 := List.all_eq_true.mp rootAll_ok (a - 4) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (b - 2) (List.mem_range.mpr (by omega))
    rw [show a - 4 + 4 = a by omega, show b - 2 + 2 = b by omega] at h2
    rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
    · rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
      · simp only [Bool.not_eq_true'] at h4
        have h4' : NB ≤ 3 ^ a * 5 ^ b * 47 ^ 5 := by
          by_contra hlt
          rw [not_le] at hlt
          rw [Nat.blt_eq.mpr hlt] at h4
          cases h4
        exact good_of_big (by norm_num) h4'
      · simp only [Bool.not_eq_true'] at h4
        exact good_of_okB h4
    · exact chk_sound 5 _ _ 47 NB h3 (by norm_num) le_rfl
  · apply good_of_big (by norm_num)
    have ha4 : 3 ^ 4 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hb16 : 5 ^ 16 ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : NB ≤ 3 ^ 4 * 5 ^ 16 * 47 ^ 5 := by decide +kernel
    exact le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha4 hb16))


/- ### Part 4: L5 failure search (HGood / hchk) -/

private def HSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧ s < 2 * u ∧ 2 * (u * q ^ e) < s * sigmaPE q e ∧
      u * q ^ e < NB ∧ s - u < 25 * q + 23
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (u * q ^ e) ∧
      HSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def HGood (k u s lo : ℕ) : Prop :=
  3751 * u ≤ 2025 * s → ∀ ys : List (ℕ × ℕ), ys.length = k → HSol u s lo ys → False

private def okU (x : ℕ) : Bool := Nat.blt (x * (1726 * x - 44550)) (50625 * NB)

private lemma okU_mono {x y : ℕ} (h : x ≤ y) (hy : okU y = true) : okU x = true := by
  simp only [okU, Nat.blt_eq] at hy ⊢
  have : x * (1726 * x - 44550) ≤ y * (1726 * y - 44550) :=
    Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _)
  exact lt_of_le_of_lt this hy

private lemma hsol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 3751 * u ≤ 2025 * s → HSol u s lo ys →
    ∃ W T u3, 2 * (u * T) < s * W ∧ lo ^ (ys.length - 1) * u ≤ u3 ∧ okU u3 = true ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, _, h => h.elim
  | [(q, e)], u, s, lo, hinv, h => by
    obtain ⟨hlo, hq, he, _, hab, hsz, hnl⟩ := h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e, q ^ e, u, hab, by simp, ?_, ?_, pow_pos hq.pos e⟩
    · simp only [okU, Nat.blt_eq]
      have h1 : 1726 * u - 44550 ≤ 50625 * q := by omega
      have h2 : u * q ≤ u * q ^ e := Nat.mul_le_mul_left _ hqe
      calc u * (1726 * u - 44550) ≤ u * (50625 * q) := Nat.mul_le_mul_left _ h1
        _ = 50625 * (u * q) := by ring
        _ < 50625 * NB := by omega
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, hinv, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    have hinv' : 3751 * (u * q ^ e) ≤ 2025 * (s * sigmaPE q e) := by
      calc 3751 * (u * q ^ e) = (3751 * u) * q ^ e := by ring
        _ ≤ (2025 * s) * sigmaPE q e := Nat.mul_le_mul hinv (sigmaPE_ge_pow q e)
        _ = 2025 * (s * sigmaPE q e) := by ring
    obtain ⟨W, T, u3, hab, hu3, hok, hrat, hT⟩ := hsol_total (y :: ys) _ _ _ hinv' hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, u3, ?_, ?_, hok, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (u * (q ^ e * T)) = 2 * (u * q ^ e * T) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · simp only [List.length_cons, Nat.add_sub_cancel] at hu3 ⊢
      have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ (ys.length + 1) * u = lo ^ ys.length * lo * u := by rw [pow_succ]
        _ ≤ (q + 2) ^ ys.length * q ^ e * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = (q + 2) ^ ys.length * (u * q ^ e) := by ring
        _ ≤ u3 := hu3
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma hgood_of_okU {k u s lo : ℕ} (hlo : 1 ≤ lo) (h : okU u = false) : HGood k u s lo := by
  intro hinv ys hlen hsol
  obtain ⟨W, T, u3, -, hu3, hok, -, -⟩ := hsol_total ys _ _ _ hinv hsol
  have hu : u ≤ u3 := le_trans (Nat.le_mul_of_pos_left u (pow_pos hlo _)) hu3
  rw [okU_mono hu hok] at h
  cases h

private def hLeaf (u s lo : ℕ) : Bool :=
  if Nat.blt s (2 * u) then
    Nat.blt (min ((NB - 1) / u) ((2 * u - 1) / (2 * u - s)))
      (max lo ((s - u - 23) / 25 + 1))
  else true

private lemma hleaf_sound {u s lo : ℕ} (h : hLeaf u s lo = true) : HGood 1 u s lo := by
  intro _ ys hlen hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, hdef, hab, hsz, hnl⟩ := hsol
    have hb : Nat.blt s (2 * u) = true := Nat.blt_eq.mpr hdef
    rw [hLeaf, if_pos hb, Nat.blt_eq] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; omega
      · exact h0
    have hA : u * q < NB := by
      calc u * q ≤ u * q ^ e := Nat.mul_le_mul_left _ hqe
        _ < NB := hsz
    have hA' : q ≤ (NB - 1) / u := by
      rw [Nat.le_div_iff_mul_le hu]
      have : q * u = u * q := by ring
      omega
    have hs1 := sigmaPE_mul_sub_lt hq1 e
    have hB : 2 * u * (q - 1) < s * q := by
      have hpos : 0 < q - 1 := by have := hq.two_le; omega
      have e1 : 2 * u * q ^ e * (q - 1) < s * sigmaPE q e * (q - 1) := by
        apply Nat.mul_lt_mul_of_pos_right _ hpos
        calc 2 * u * q ^ e = 2 * (u * q ^ e) := by ring
          _ < s * sigmaPE q e := hab
      have e2 : s * sigmaPE q e * (q - 1) ≤ s * (q * q ^ e) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs1.le
      have e3 : (2 * u * (q - 1)) * q ^ e < (s * q) * q ^ e := by
        calc (2 * u * (q - 1)) * q ^ e = 2 * u * q ^ e * (q - 1) := by ring
          _ < s * (q * q ^ e) := lt_of_lt_of_le e1 e2
          _ = (s * q) * q ^ e := by ring
      exact Nat.lt_of_mul_lt_mul_right e3
    have hB' : q ≤ (2 * u - 1) / (2 * u - s) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d + 1 := ⟨2 * u - s - 1, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [hd] at hB ⊢
      rw [show s + d + 1 - s = d + 1 by omega, show s + d + 1 - 1 = s + d by omega]
      rw [show r + 1 - 1 = r by omega] at hB
      nlinarith
    have hC : (s - u - 23) / 25 + 1 ≤ q := by
      have : (s - u - 23) / 25 < q := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; have := hq.two_le; omega
      omega
    have h1 := le_min hA' hB'
    have h2 := max_le hlo hC
    omega
  · simp at hlen

private def heLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okU (u * pe * q ^ (k - 1)) then
      next (u * pe) (s * se) (q + 2) && heLoop k u s next q f (pe * q) (se + pe * q)
    else true

private lemma heLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (_hk : 1 ≤ k')
    (hq : q.Prime) (hinv : 3751 * u ≤ 2025 * s)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → HGood k' u' s' (q + 2))
    (f : ℕ) : ∀ (j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → heLoop k' u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (u * q ^ e) →
        HSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False := by
  induction f with
  | zero => intro j pe se _ _ h; simp [heLoop] at h
  | succ f ih =>
    intro j pe se hpe hse h e ys hj hlen hdef hsol
    simp only [heLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv_e : 3751 * (u * q ^ e) ≤ 2025 * (s * sigmaPE q e) := by
      calc 3751 * (u * q ^ e) = (3751 * u) * q ^ e := by ring
        _ ≤ (2025 * s) * sigmaPE q e := Nat.mul_le_mul hinv (sigmaPE_ge_pow q e)
        _ = 2025 * (s * sigmaPE q e) := by ring
    subst hpe hse
    by_cases hb : okU (u * q ^ j * q ^ (k' - 1)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hnext _ _ h.1 hinv_e ys hlen hsol
      · exact ih (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hsol
    · exfalso
      apply hb
      obtain ⟨W, T, u3, -, hu3, hok, -, -⟩ := hsol_total ys _ _ _ hinv_e hsol
      apply okU_mono _ hok
      rw [hlen] at hu3
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ (k' - 1) ≤ (q + 2) ^ (k' - 1) := Nat.pow_le_pow_left (by omega) _
      calc u * q ^ j * q ^ (k' - 1) ≤ u * q ^ e * (q + 2) ^ (k' - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = (q + 2) ^ (k' - 1) * (u * q ^ e) := by ring
        _ ≤ u3 := hu3

private def hcondB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * u * (q - 1) ^ k) (s * q ^ k) && okU (u * q ^ (k - 1))

private def hqLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if hcondB k u s q then
      (if wheelB q then heLoop (k - 1) u s next q 80 q (1 + q) else true) &&
        hqLoop k u s next f (q + 2)
    else true

private lemma hqLoop_sound {k' u s : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hinv : 3751 * u ≤ 2025 * s)
    (hnext : ∀ q u' s', q % 2 = 1 → 47 ≤ q → next u' s' (q + 2) = true → HGood k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 47 ≤ q → hqLoop (k' + 1) u s next f q = true →
      ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → HSol u s q ys → False
  | 0, _, _, _, h => by simp [hqLoop] at h
  | f + 1, q, hodd, h47, h => by
    intro ys hlen hsol
    simp only [hqLoop, Nat.add_sub_cancel] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨y, ys⟩⟩
    · simp at hlen
    · simp at hlen; omega
    have hlen' : (y :: ys).length = k' := by simpa using hlen
    by_cases hb : hcondB (k' + 1) u s q = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h47)] at h1
        exact heLoop_sound hk hq hinv (hnext q · · hodd h47) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 e1 (y :: ys) he hlen' hdefq hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact hqLoop_sound hk hinv hnext f (q + 2) (by omega) (by omega) h.2 _ hlen
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      obtain ⟨W, T, u3, hab, hu3, hok, hrat, hT⟩ := hsol_total _ _ _ _ hinv hsol
      rw [hlen] at hu3 hrat
      simp only [Nat.add_sub_cancel] at hu3
      simp only [hcondB, Bool.and_eq_true, Nat.blt_eq, Nat.add_sub_cancel]
      constructor
      · have hr := hrat q (by omega) le_rfl
        have hpos : 0 < (q - 1) ^ (k' + 1) := pow_pos (by omega) _
        have e1 : 2 * u * (q - 1) ^ (k' + 1) * T < s * q ^ (k' + 1) * T := by
          calc 2 * u * (q - 1) ^ (k' + 1) * T
              = 2 * (u * T) * (q - 1) ^ (k' + 1) := by ring
            _ < s * W * (q - 1) ^ (k' + 1) := Nat.mul_lt_mul_of_pos_right hab hpos
            _ = s * (W * (q - 1) ^ (k' + 1)) := by ring
            _ ≤ s * (T * q ^ (k' + 1)) := Nat.mul_le_mul_left _ hr
            _ = s * q ^ (k' + 1) * T := by ring
        exact Nat.lt_of_mul_lt_mul_right e1
      · apply okU_mono _ hok
        calc u * q ^ k' = q ^ k' * u := by ring
          _ ≤ u3 := hu3

private def hchk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, u, s, lo => hLeaf u s lo
  | k + 2, u, s, lo => hqLoop (k + 2) u s (fun u' s' lo' => hchk (k + 1) u' s' lo') 1000000 lo

private lemma hchk_sound : ∀ (k u s lo : ℕ), hchk k u s lo = true → lo % 2 = 1 → 47 ≤ lo →
    HGood k u s lo
  | 0, _, _, _, h, _, _ => by simp [hchk] at h
  | 1, u, s, lo, h, _, _ => hleaf_sound h
  | k + 2, u, s, lo, h, hodd, h47 => by
    intro hinv ys hlen hsol
    exact hqLoop_sound (k' := k + 1) (by omega) hinv
      (fun q u' s' _ _ hn => hchk_sound (k + 1) u' s' (q + 2) hn (by omega) (by omega))
      1000000 lo hodd h47 h ys hlen hsol

private def hardAll : Bool :=
  (List.range 11).all fun i => (List.range 14).all fun j =>
    let a := i + 4
    let b := j + 2
    let u := 3 ^ a * 5 ^ b
    let s := sigmaPE 3 a * sigmaPE 5 b
    !okU u || hchk 5 u s 47

private lemma hardAll_ok : hardAll = true := by decide +kernel

private lemma hard_root {a b : ℕ} (ha : 4 ≤ a) (ha14 : a ≤ 14) (hb : 2 ≤ b) :
    HGood 5 (3 ^ a * 5 ^ b) (sigmaPE 3 a * sigmaPE 5 b) 47 := by
  by_cases hb15 : b ≤ 15
  · have h := List.all_eq_true.mp hardAll_ok (a - 4) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h (b - 2) (List.mem_range.mpr (by omega))
    rw [show a - 4 + 4 = a by omega, show b - 2 + 2 = b by omega] at h2
    rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
    · simp only [Bool.not_eq_true'] at h3
      exact hgood_of_okU (by norm_num) h3
    · exact hchk_sound 5 _ _ 47 h3 (by norm_num) le_rfl
  · apply hgood_of_okU (by norm_num)
    have hbig : 3 ^ 4 * 5 ^ 16 ≤ 3 ^ a * 5 ^ b :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) (Nat.pow_le_pow_right (by norm_num) (by omega))
    cases hc : okU (3 ^ a * 5 ^ b)
    · rfl
    · exfalso
      have h0 : okU (3 ^ 4 * 5 ^ 16) = false := by decide +kernel
      rw [okU_mono hbig hc] at h0
      cases h0


/- ### Part 5: Coverage lifting from base 2025 -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.divisors, d = ∑ d ∈ N.properDivisors, d + N := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right k
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp k]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 23 ≤ t → t < 23 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 46 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 23 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 23 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 23 ≤ x := by
        have h0 : p * 23 = 23 * p := Nat.mul_comm p 23
        have : p * 23 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 23 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 46) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, ← hps1, hsig1]; ring
    rw [← hsig0, hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 23 ≤ t → t < 23 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 46 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq47 : 47 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 25 * q + 23 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq47 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (2 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith


/- ### The base block 2025 = 3^4 * 5^2 -/

private def baseL : List ℕ := [675, 405, 225, 135, 81, 75, 45, 27, 25, 15, 9, 5, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2025 % d) 0 && Nat.blt d 2025) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 23 && Nat.ble 1703 iv.2)

private lemma baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 23 ≤ t → t ≤ 1703 → ∃ T ⊆ (2025 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2025 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma base_sum : ∑ d ∈ (2025 : ℕ).properDivisors, d = 1726 := by
  have h1 := propsum (N := 81 * 5 ^ 2) (by norm_num)
  have hs : ∑ d ∈ (81 * 5 ^ 2 : ℕ).divisors, d = 3751 := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num, sum_divisors_mul_coprime (by norm_num),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
    rfl
  rw [show 81 * 5 ^ 2 = 2025 by norm_num] at h1 hs
  rw [hs] at h1
  generalize ∑ d ∈ (2025 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma cov_2025 : Cov 2025 := by
  intro t ht1 ht2
  rw [base_sum] at ht2
  exact base_facts t ht1 (by omega)

private lemma base_low {N : ℕ} (h : 2025 ∣ N) (hN : N ≠ 0) :
    ∀ t, 23 ≤ t → t ≤ 1703 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2025 % d = 0 ∧ d < 2025) {N : ℕ}
    (hN : 2025 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2025 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2025 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 23)
    (hD : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{5}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 5}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 5}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{5, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{15}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 15}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 5, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 15}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 15}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{5, 15}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 5, 15}, small_sub (by decide) hN hN0, by decide⟩

private lemma sub25 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 25) : R ⊆ Nat.divisors 25 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res3 : ∀ c, c < 3 → ∃ R ⊆ Nat.divisors 25, ∑ d ∈ R, d ≤ 5 ∧ (∑ d ∈ R, d) % 3 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub25 (by decide), by decide⟩
  · exact ⟨{1}, sub25 (by decide), by decide⟩
  · exact ⟨{5}, sub25 (by decide), by decide⟩

private lemma res5 {a : ℕ} (ha : 4 ≤ a) :
    ∀ c, c < 5 → ∃ R ⊆ Nat.divisors (3 ^ a), ∑ d ∈ R, d ≤ 12 ∧ (∑ d ∈ R, d) % 5 = c := by
  have hsub : ∀ R : Finset ℕ, R ⊆ Nat.divisors 81 → R ⊆ Nat.divisors (3 ^ a) := by
    intro R hR d hd
    have h81 := Nat.dvd_of_mem_divisors (hR hd)
    have ha4 : (81 : ℕ) ∣ 3 ^ a := by
      have : 81 = 3 ^ 4 := by norm_num
      rw [this]; exact Nat.pow_dvd_pow 3 ha
    exact Nat.mem_divisors.mpr ⟨h81.trans ha4, by positivity⟩
  have sub81 : ∀ R : Finset ℕ, (∀ d ∈ R, d ∣ 81) → R ⊆ Nat.divisors 81 :=
    fun R h d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩
  intro c hc
  interval_cases c
  · exact ⟨∅, hsub _ (sub81 _ (by decide)), by decide⟩
  · exact ⟨{1}, hsub _ (sub81 _ (by decide)), by decide⟩
  · exact ⟨{3, 9}, hsub _ (sub81 _ (by decide)), by decide⟩
  · exact ⟨{3}, hsub _ (sub81 _ (by decide)), by decide⟩
  · exact ⟨{9}, hsub _ (sub81 _ (by decide)), by decide⟩

private lemma cov_three : ∀ k, Cov (25 * 3 ^ (k + 4))
  | 0 => by rw [show 25 * 3 ^ (0 + 4) = 2025 by norm_num]; exact cov_2025
  | k + 1 => by
    have hN : 25 * 3 ^ (k + 4 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 4) (by norm_num) (by norm_num) (by norm_num) 5 (cov_three k)
      res3 ?_ ?_
    · intro t h1 h2
      exact base_low ⟨3 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have hb := propsum_mono (d := 2025) (N := 25 * 3 ^ (k + 4)) ⟨3 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at hb
      have h25 : ∑ d ∈ (25 : ℕ).divisors, d = 31 := by decide
      rw [h25]
      omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma divs_sub_prop {m N : ℕ} (h : m ∣ N) (hlt : m < N) : m.divisors ⊆ N.properDivisors := by
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [Nat.mem_properDivisors]
  exact ⟨hd.1.trans h, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hlt⟩

private lemma cov_five {a : ℕ} (ha : 4 ≤ a) : ∀ k, Cov (3 ^ a * 5 ^ (k + 2))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 4 := ⟨a - 4, by omega⟩
    rw [show 3 ^ (j + 4) * 5 ^ (0 + 2) = 25 * 3 ^ (j + 4) by ring]
    exact cov_three j
  | k + 1 => by
    have hm : 0 < 3 ^ a := by positivity
    have hnd : ¬ 5 ∣ 3 ^ a := not_dvd_pow (by norm_num) (by norm_num) (by norm_num)
    have hN : 3 ^ a * 5 ^ (k + 2 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 2) (by norm_num) hnd hm 12 (cov_five ha k) (res5 ha) ?_ ?_
    · intro t h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 4 := ⟨a - 4, by omega⟩
      exact base_low ⟨3 ^ j * 5 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, a = j + 4 := ⟨a - 4, by omega⟩
      have hb := propsum_mono (d := 2025) (N := 3 ^ (j + 4) * 5 ^ (k + 2))
        ⟨3 ^ j * 5 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at hb
      have hlt : 3 ^ (j + 4) < 3 ^ (j + 4) * 5 ^ (k + 2) := by
        have : 25 ≤ 5 ^ (k + 2) := Nat.le_self_pow (by omega) 25 |> fun _ => by
          calc 25 = 5 ^ 2 := by norm_num
            _ ≤ 5 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      have hd := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d)
        (divs_sub_prop (m := 3 ^ (j + 4)) (N := 3 ^ (j + 4) * 5 ^ (k + 2))
          ⟨5 ^ (k + 2), rfl⟩ hlt)
      omega

private lemma covM0 {a b : ℕ} (ha : 4 ≤ a) (hb : 2 ≤ b) : Cov (3 ^ a * 5 ^ b) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  exact cov_five ha k


/- ### Part 6: Assembly and prime factorization extraction -/

private lemma inv_step {u s q e : ℕ} (h : 3751 * u ≤ 2025 * s) :
    3751 * (u * q ^ e) ≤ 2025 * (s * sigmaPE q e) := by
  calc 3751 * (u * q ^ e) = (3751 * u) * q ^ e := by ring
    _ ≤ (2025 * s) * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)
    _ = 2025 * (s * sigmaPE q e) := by ring

private lemma inv_zero {a b : ℕ} (ha : 4 ≤ a) (hb : 2 ≤ b) :
    3751 * (3 ^ a * 5 ^ b) ≤ 2025 * (sigmaPE 3 a * sigmaPE 5 b) := by
  have h3 : ∀ k, 4 ≤ k → 121 * 3 ^ k ≤ 81 * sigmaPE 3 k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk with heq | hgt
      · have he : k = 3 := by omega
        subst he; norm_num [sigmaPE]
      · have ih' := ih (by omega)
        rw [pow_succ', sigmaPE_succ_eq]
        nlinarith
  have h5 : ∀ k, 2 ≤ k → 31 * 5 ^ k ≤ 25 * sigmaPE 5 k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk with heq | hgt
      · have he : k = 1 := by omega
        subst he; norm_num [sigmaPE]
      · have ih' := ih (by omega)
        rw [pow_succ', sigmaPE_succ_eq]
        nlinarith
  calc 3751 * (3 ^ a * 5 ^ b) = (121 * 3 ^ a) * (31 * 5 ^ b) := by ring
    _ ≤ (81 * sigmaPE 3 a) * (25 * sigmaPE 5 b) := Nat.mul_le_mul (h3 a ha) (h5 b hb)
    _ = 2025 * (sigmaPE 3 a * sigmaPE 5 b) := by ring

private lemma prop_ge_of_inv {M : ℕ} (hinv : 3751 * M ≤ 2025 * ∑ d ∈ M.divisors, d) (hM : 0 < M) :
    1726 * M ≤ 2025 * ∑ d ∈ M.properDivisors, d := by
  have hp := propsum hM
  omega

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ u) : ¬ q ∣ u * p ^ k := by
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h47 : 47 ≤ q) : ¬ q ∣ 3 ^ a * 5 ^ b := by
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact not_dvd_pow hq (by norm_num) (by omega) h1
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sig_zero (a b : ℕ) :
    ∑ d ∈ (3 ^ a * 5 ^ b).divisors, d = sigmaPE 3 a * sigmaPE 5 b := by
  have hcop : Nat.Coprime (3 ^ a) (5 ^ b) :=
    Nat.Coprime.pow_right b (Nat.Coprime.pow_left a (by norm_num))
  rw [sum_divisors_mul_coprime hcop,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num),
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma prime_ge_69 {q1 q2 q3 q4 q5 : ℕ}
    (hq1 : q1.Prime) (_hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h69 : 69 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4) (h45 : q4 + 2 ≤ q5) :
    71 ≤ q1 ∧ 73 ≤ q2 ∧ 79 ≤ q3 ∧ 83 ≤ q4 ∧ 89 ≤ q5 := by
  have hdvd : ∀ q p, q.Prime → p.Prime → 69 ≤ q → p ≤ 7 → q % p ≠ 0 := by
    intro q p hq hp h69' hp7 hmod
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have h1_71 : 71 ≤ q1 := by
    by_contra hlt
    have h2 := hdvd q1 2 hq1 (by norm_num) h69 (by norm_num)
    have h3 := hdvd q1 3 hq1 (by norm_num) h69 (by norm_num)
    omega
  have h2_73 : 73 ≤ q2 := by omega
  have h3_79 : 79 ≤ q3 := by
    by_contra hlt
    have h2 := hdvd q3 2 hq3 (by norm_num) (by omega) (by norm_num)
    have h3 := hdvd q3 3 hq3 (by norm_num) (by omega) (by norm_num)
    have h7 := hdvd q3 7 hq3 (by norm_num) (by omega) (by norm_num)
    have hc : q3 = 75 ∨ q3 = 76 ∨ q3 = 77 ∨ q3 = 78 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  have h4_83 : 83 ≤ q4 := by
    by_contra hlt
    have h2 := hdvd q4 2 hq4 (by norm_num) (by omega) (by norm_num)
    have h3 := hdvd q4 3 hq4 (by norm_num) (by omega) (by norm_num)
    have hc : q4 = 81 ∨ q4 = 82 := by omega
    rcases hc with rfl | rfl <;> omega
  have h5_89 : 89 ≤ q5 := by
    by_contra hlt
    have h2 := hdvd q5 2 hq5 (by norm_num) (by omega) (by norm_num)
    have h3 := hdvd q5 3 hq5 (by norm_num) (by omega) (by norm_num)
    have h5 := hdvd q5 5 hq5 (by norm_num) (by omega) (by norm_num)
    have hc : q5 = 85 ∨ q5 = 86 ∨ q5 = 87 ∨ q5 = 88 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  exact ⟨h1_71, h2_73, h3_79, h4_83, h5_89⟩

private lemma cop_mul_pows {a b q1 e1 q2 e2 q3 e3 q4 e4 q5 e5 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h47 : 47 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) :
    Nat.Coprime (3 ^ a * 5 ^ b) (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) := by
  have cop3 : ∀ {q}, q.Prime → 47 ≤ q → ∀ e, Nat.Coprime (3 ^ a) (q ^ e) := by
    intro q hq hq47 e
    exact (((Nat.coprime_primes (by norm_num : Nat.Prime 3) hq).mpr (by omega)).pow_left a).pow_right e
  have cop5 : ∀ {q}, q.Prime → 47 ≤ q → ∀ e, Nat.Coprime (5 ^ b) (q ^ e) := by
    intro q hq hq47 e
    exact (((Nat.coprime_primes (by norm_num : Nat.Prime 5) hq).mpr (by omega)).pow_left b).pow_right e
  exact Nat.Coprime.mul_left
    ((((((cop3 hq1 h47 e1).mul_right (cop3 hq2 (by omega) e2)).mul_right
      (cop3 hq3 (by omega) e3)).mul_right (cop3 hq4 (by omega) e4)).mul_right
      (cop3 hq5 (by omega) e5)))
    ((((((cop5 hq1 h47 e1).mul_right (cop5 hq2 (by omega) e2)).mul_right
      (cop5 hq3 (by omega) e3)).mul_right (cop5 hq4 (by omega) e4)).mul_right
      (cop5 hq5 (by omega) e5)))

private lemma abundant_ratio_elim {a b q1 e1 q2 e2 q3 e3 q4 e4 q5 e5 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5)
    (hcop1 : Nat.Coprime (3 ^ a * 5 ^ b) (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5))
    (Anum Aden Bnum Bden C1 C2 C3 C4 C5 : ℕ)
    (hAden : 0 < Aden) (hBden : 0 < Bden)
    (hC1 : C1 ≤ q1) (hC2 : C2 ≤ q2) (hC3 : C3 ≤ q3) (hC4 : C4 ≤ q4) (hC5 : C5 ≤ q5)
    (h1_2 : 2 ≤ C1) (h2_2 : 2 ≤ C2) (h3_2 : 2 ≤ C3) (h4_2 : 2 ≤ C4) (h5_2 : 2 ≤ C5)
    (hAs : sigmaPE 3 a * Aden ≤ 3 ^ a * Anum)
    (hBs : sigmaPE 5 b * Bden ≤ 5 ^ b * Bnum)
    (hAb : 2 * (3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)) <
      ∑ d ∈ (3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)).divisors, d)
    (hineq : Anum * Bnum * C1 * C2 * C3 * C4 * C5 ≤
      2 * Aden * Bden * (C1 - 1) * (C2 - 1) * (C3 - 1) * (C4 - 1) * (C5 - 1)) :
    False := by
  have hlist : ∑ d ∈ (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).divisors, d =
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 := by
    have hpw : ([(q1, e1), (q2, e2), (q3, e3), (q4, e4), (q5, e5)] : List (ℕ × ℕ)).Pairwise
        (fun x y => x.1 < y.1) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨⟨h12, lt_trans h12 h23, lt_trans (lt_trans h12 h23) h34,
          lt_trans (lt_trans (lt_trans h12 h23) h34) h45⟩,
        ⟨h23, lt_trans h23 h34, lt_trans (lt_trans h23 h34) h45⟩,
        ⟨h34, lt_trans h34 h45⟩, h45, by simp⟩
    have h := sum_divisors_eq_prod_sigmaPE [(q1, e1), (q2, e2), (q3, e3), (q4, e4), (q5, e5)]
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
      hpw
    simpa [List.map, List.prod_cons, List.prod_nil, mul_assoc] using h
  rw [sum_divisors_mul_coprime hcop1, sig_zero, hlist] at hAb
  have s1 := (sigmaPE_mul_sub_lt_of_le h1_2 hC1 e1).le
  have s2 := (sigmaPE_mul_sub_lt_of_le h2_2 hC2 e2).le
  have s3 := (sigmaPE_mul_sub_lt_of_le h3_2 hC3 e3).le
  have s4 := (sigmaPE_mul_sub_lt_of_le h4_2 hC4 e4).le
  have s5 := (sigmaPE_mul_sub_lt_of_le h5_2 hC5 e5).le
  set K := Aden * Bden * (C1 - 1) * (C2 - 1) * (C3 - 1) * (C4 - 1) * (C5 - 1)
  have hK0 : 0 < K := by
    have : 1 ≤ C1 - 1 := by omega
    have : 1 ≤ C2 - 1 := by omega
    have : 1 ≤ C3 - 1 := by omega
    have : 1 ≤ C4 - 1 := by omega
    have : 1 ≤ C5 - 1 := by omega
    positivity
  set N := 3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)
  have h1 : 2 * N * K < sigmaPE 3 a * sigmaPE 5 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 * K := by
    have := Nat.mul_lt_mul_of_pos_right hAb hK0
    (convert this using 1; ring)
  have h2 : sigmaPE 3 a * sigmaPE 5 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 * K ≤
      N * (Anum * Bnum * C1 * C2 * C3 * C4 * C5) := by
    calc sigmaPE 3 a * sigmaPE 5 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 * K
        = (sigmaPE 3 a * Aden) * (sigmaPE 5 b * Bden) *
          ((sigmaPE q1 e1 * (C1 - 1)) * (sigmaPE q2 e2 * (C2 - 1)) *
          (sigmaPE q3 e3 * (C3 - 1)) * (sigmaPE q4 e4 * (C4 - 1)) * (sigmaPE q5 e5 * (C5 - 1))) := by ring
      _ ≤ (3 ^ a * Anum) * (5 ^ b * Bnum) *
          ((q1 ^ e1 * C1) * (q2 ^ e2 * C2) * (q3 ^ e3 * C3) * (q4 ^ e4 * C4) * (q5 ^ e5 * C5)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hAs hBs)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4) s5)
      _ = N * (Anum * Bnum * C1 * C2 * C3 * C4 * C5) := by ring
  have h3 : N * (Anum * Bnum * C1 * C2 * C3 * C4 * C5) ≤ N * (2 * K) :=
    Nat.mul_le_mul_left N (by simpa [K, mul_assoc] using hineq)
  have : 2 * N * K < N * (2 * K) := lt_of_lt_of_le h1 (le_trans h2 h3)
  linarith

private lemma sigmaPE_3_bound (a : ℕ) : sigmaPE 3 a * 2 ≤ 3 ^ a * 3 := by
  have := sigmaPE_mul_sub_lt (p := 3) (by norm_num) a
  nlinarith

private lemma sigmaPE_5_bound (b : ℕ) : sigmaPE 5 b * 4 ≤ 5 ^ b * 5 := by
  have := sigmaPE_mul_sub_lt (p := 5) (by norm_num) b
  nlinarith

private lemma sum_prop_mul_ge {M C P : ℕ} (h : 1726 * M ≤ 2025 * P) (hm : 2025 * C ≤ M) :
    1726 * C ≤ P := by nlinarith

private lemma ratio_L1_ok :
    3 * 5 * 71 * 73 * 79 * 83 * 89 ≤
      2 * 2 * 4 * (71 - 1) * (73 - 1) * (79 - 1) * (83 - 1) * (89 - 1) := by decide

private lemma ratio_L2_ok :
    3 * 5 * 47 * 3244 * 3244 * 3244 * 3244 ≤
      2 * 2 * 4 * (47 - 1) * (3244 - 1) * (3244 - 1) * (3244 - 1) * (3244 - 1) := by decide

private lemma ratio_L3_ok :
    3 * 5 * 47 * 49 * 158999 * 158999 * 158999 ≤
      2 * 2 * 4 * (47 - 1) * (49 - 1) * (158999 - 1) * (158999 - 1) * (158999 - 1) := by decide

private lemma ratio_L4_ok :
    3 * 5 * 47 * 49 * 51 * 8108955 * 8108955 ≤
      2 * 2 * 4 * (47 - 1) * (49 - 1) * (51 - 1) * (8108955 - 1) * (8108955 - 1) := by decide

private lemma ratio_a2_ok :
    13 * 5 * 47 * 49 * 51 * 53 * 55 ≤
      2 * 9 * 4 * (47 - 1) * (49 - 1) * (51 - 1) * (53 - 1) * (55 - 1) := by decide

private lemma ratio_b1_ok :
    3 * 6 * 47 * 49 * 51 * 53 * 55 ≤
      2 * 2 * 5 * (47 - 1) * (49 - 1) * (51 - 1) * (53 - 1) * (55 - 1) := by decide

private lemma small_q_prime (q : ℕ) (h47 : q < 47) (hq2 : 2 ≤ q)
    (h2 : q % 2 ≠ 0) (h3 : q % 3 ≠ 0) (h5 : q % 5 ≠ 0) :
    q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨
      q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 := by
  interval_cases q <;> omega

private lemma def_lt_two_mul {d n : ℕ} (hdvd : d ∣ n) (hlt : d < n) (hd0 : 0 < d)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have h := hdef d (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at h
  have hp := propsum hd0
  omega

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 q5 e5 : ℕ}
    (ha : 4 ≤ a) (ha14 : a ≤ 14) (hb : 2 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h47 : 47 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4) (h45 : q4 + 2 ≤ q5)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hn : 3 ^ a * 5 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 < NB)
    (hAb : (3 ^ a * 5 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).Abundant)
    (hdef : ∀ d ∈ (3 ^ a * 5 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).properDivisors,
      d.Deficient)
    (hnp : ¬ (3 ^ a * 5 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).Pseudoperfect) : False := by
  set u0 := 3 ^ a * 5 ^ b
  set S0 := sigmaPE 3 a * sigmaPE 5 b
  have hu0 : 2025 ≤ u0 := by
    have : 2025 = 3 ^ 4 * 5 ^ 2 := by norm_num
    rw [this]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) (Nat.pow_le_pow_right (by norm_num) hb)
  have hu0_pos : 0 < u0 := by omega
  have hS0 : ∑ d ∈ u0.divisors, d = S0 := sig_zero a b
  have hinv0 : 3751 * u0 ≤ 2025 * S0 := inv_zero ha hb
  have hcov0 : Cov u0 := covM0 ha hb
  have h2025 : 2025 ∣ u0 := by
    have := Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 ha) (Nat.pow_dvd_pow 5 hb)
    simpa [u0] using this
  have h3u0 : 3 ∣ u0 := Dvd.dvd.trans ⟨675, by norm_num⟩ h2025
  have h5u0 : 5 ∣ u0 := Dvd.dvd.trans ⟨405, by norm_num⟩ h2025
  have hcop0 : Nat.Coprime u0 154 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by norm_num)) (Nat.Coprime.pow_left b (by norm_num))
  have nd0 : ∀ q, q.Prime → 47 ≤ q → ¬ q ∣ u0 := fun q hq hq47 => nd_zero hq hq47
  have hroot : Good 5 u0 S0 47 NB := root_good ha ha14 hb
  have hhard : HGood 5 u0 S0 47 := hard_root ha ha14 hb
  have hq1_2 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le (pow_ge_self hq1.one_lt.le he1)
  have hq2_2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le (pow_ge_self hq2.one_lt.le he2)
  have hq3_2 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le (pow_ge_self hq3.one_lt.le he3)
  have hq4_2 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le (pow_ge_self hq4.one_lt.le he4)
  have hq5_2 : 2 ≤ q5 ^ e5 := le_trans hq5.two_le (pow_ge_self hq5.one_lt.le he5)
  have hp1 : 0 < u0 * q1 ^ e1 := Nat.mul_pos hu0_pos (by omega)
  have hp2 : 0 < u0 * q1 ^ e1 * q2 ^ e2 := Nat.mul_pos hp1 (by omega)
  have hp3 : 0 < u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.mul_pos hp2 (by omega)
  have hp4 : 0 < u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.mul_pos hp3 (by omega)
  have hp5 : 0 < u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := Nat.mul_pos hp4 (by omega)
  have hAb_full : 2 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) <
      ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).divisors, d :=
    abundant_two_mul_lt hp5 hAb
  have nd1 : ¬ q1 ∣ u0 := nd0 q1 hq1 h47
  have nd2 : ¬ q2 ∣ u0 * q1 ^ e1 := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ u0 * q1 ^ e1 * q2 ^ e2 :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega) (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have nd5 : ¬ q5 ∣ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    nd_step hq5 hq4 (by omega) (nd_step hq5 hq3 (by omega)
      (nd_step hq5 hq2 (by omega) (nd_step hq5 hq1 (by omega) (nd0 q5 hq5 (by omega)))))
  have hs1 := sig_mul_pow hq1 nd1 e1
  have hs2 := sig_mul_pow hq2 nd2 e2
  have hs3 := sig_mul_pow hq3 nd3 e3
  have hs4 := sig_mul_pow hq4 nd4 e4
  have hs5 := sig_mul_pow hq5 nd5 e5
  rw [hS0] at hs1; rw [hs1] at hs2; rw [hs2] at hs3; rw [hs3] at hs4; rw [hs4] at hs5
  have hinv1 := inv_step (q := q1) (e := e1) hinv0
  have hinv2 := inv_step (q := q2) (e := e2) hinv1
  have hinv3 := inv_step (q := q3) (e := e3) hinv2
  have hinv4 := inv_step (q := q4) (e := e4) hinv3
  have hP0 := prop_ge_of_inv (hS0 ▸ hinv0) hu0_pos
  have hP1 := prop_ge_of_inv (hs1 ▸ hinv1) hp1
  have hP2 := prop_ge_of_inv (hs2 ▸ hinv2) hp2
  have hP3 := prop_ge_of_inv (hs3 ▸ hinv3) hp3
  have hP4 := prop_ge_of_inv (hs4 ▸ hinv4) hp4
  have hdvd1 : u0 ∣ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5, by ring⟩
  have g1 : q1 ≤ q1 ^ e1 := pow_ge_self hq1.one_lt.le he1
  have g2 : q2 ≤ q2 ^ e2 := pow_ge_self hq2.one_lt.le he2
  have g3 : q3 ≤ q3 ^ e3 := pow_ge_self hq3.one_lt.le he3
  have g4 : q4 ≤ q4 ^ e4 := pow_ge_self hq4.one_lt.le he4
  have htail5 : 2 ≤ q5 ^ e5 := hq5_2
  have htail4 : 2 ≤ q4 ^ e4 * q5 ^ e5 := le_trans hq4_2 (Nat.le_mul_of_pos_right _ (by omega))
  have htail3 : 2 ≤ q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := le_trans hq3_2 (by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))
  have htail2 : 2 ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := le_trans hq2_2 (by
    rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))
  have htail1 : 2 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := le_trans hq1_2 (by
    rw [mul_assoc, mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _
      (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))))
  have hd0 : S0 < 2 * u0 := by
    rw [← hS0]
    refine def_lt_two_mul hdvd1 ?_ hu0_pos hdef
    calc u0 = u0 * 1 := (mul_one u0).symm
      _ < u0 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hu0_pos
      _ = u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by ring
  have hd1 : S0 * sigmaPE q1 e1 < 2 * (u0 * q1 ^ e1) := by
    rw [← hs1]
    refine def_lt_two_mul ⟨q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5, by ring⟩ ?_ hp1 hdef
    calc u0 * q1 ^ e1 = (u0 * q1 ^ e1) * 1 := (mul_one _).symm
      _ < (u0 * q1 ^ e1) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp1
      _ = u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by ring
  have hd2 : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (u0 * q1 ^ e1 * q2 ^ e2) := by
    rw [← hs2]
    refine def_lt_two_mul ⟨q3 ^ e3 * q4 ^ e4 * q5 ^ e5, by ring⟩ ?_ hp2 hdef
    calc u0 * q1 ^ e1 * q2 ^ e2 = (u0 * q1 ^ e1 * q2 ^ e2) * 1 := (mul_one _).symm
      _ < (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp2
      _ = u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by ring
  have hd3 : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    rw [← hs3]
    refine def_lt_two_mul ⟨q4 ^ e4 * q5 ^ e5, by ring⟩ ?_ hp3 hdef
    calc u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 = (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * 1 := (mul_one _).symm
      _ < (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * (q4 ^ e4 * q5 ^ e5) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp3
      _ = u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by ring
  have hd4 : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 <
      2 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    rw [← hs4]
    refine def_lt_two_mul ⟨q5 ^ e5, by ring⟩ ?_ hp4 hdef
    calc u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
        = (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * 1 := (mul_one _).symm
      _ < u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp4
  have hcop_full : Nat.Coprime u0 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
    cop_mul_pows hq1 hq2 hq3 hq4 hq5 h47 (by omega) (by omega) (by omega) (by omega)
  have hAb_assoc : 2 * (3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)) <
      ∑ d ∈ (3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)).divisors, d := by
    have heq : 3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) =
        u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by dsimp only [u0]; ring
    rw [heq]; exact hAb_full
  have hAs_3 : sigmaPE 3 a * 2 ≤ 3 ^ a * 3 := sigmaPE_3_bound a
  have hBs_5 : sigmaPE 5 b * 4 ≤ 5 ^ b * 5 := sigmaPE_5_bound b
  have h3div : ∀ m, 3 ∣ u0 * m := fun m => Dvd.dvd.mul_right h3u0 m
  by_cases L1 : 25 * q1 + 23 ≤ ∑ d ∈ u0.properDivisors, d
  swap
  · have hsum0 : 1726 * 1 ≤ ∑ d ∈ u0.properDivisors, d := sum_prop_mul_ge hP0 (by simpa using hu0)
    have hlt0 : 1726 * 1 < 25 * q1 + 23 := lt_of_le_of_lt hsum0 (not_le.mp L1)
    have hq69 : 69 ≤ q1 := by omega
    obtain ⟨c1, c2, c3, c4, c5⟩ := prime_ge_69 hq1 hq2 hq3 hq4 hq5 hq69 h12 h23 h34 h45
    exact abundant_ratio_elim hq1 hq2 hq3 hq4 hq5 (by omega) (by omega) (by omega) (by omega) hcop_full
      3 2 5 4 71 73 79 83 89
      (by norm_num) (by norm_num) c1 c2 c3 c4 c5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAs_3 hBs_5 hAb_assoc ratio_L1_ok
  have cov1 := cov_qlift hq1 h47 (nd0 q1 hq1 h47) h3u0 hu0_pos hcov0 L1 e1
  by_cases L2 : 25 * q2 + 23 ≤ ∑ d ∈ (u0 * q1 ^ e1).properDivisors, d
  swap
  · have hm1 : 2025 * 47 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h47 g1)
    have hsum1 : 1726 * 47 ≤ ∑ d ∈ (u0 * q1 ^ e1).properDivisors, d := sum_prop_mul_ge hP1 hm1
    have hlt1 : 1726 * 47 < 25 * q2 + 23 := lt_of_le_of_lt hsum1 (not_le.mp L2)
    have hq3244 : 3244 ≤ q2 := by omega
    exact abundant_ratio_elim hq1 hq2 hq3 hq4 hq5 (by omega) (by omega) (by omega) (by omega) hcop_full
      3 2 5 4 47 3244 3244 3244 3244
      (by norm_num) (by norm_num) h47 hq3244 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAs_3 hBs_5 hAb_assoc ratio_L2_ok
  have h3_1 : 3 ∣ u0 * q1 ^ e1 := Dvd.dvd.mul_right h3u0 _
  have h3_2 : 3 ∣ u0 * q1 ^ e1 * q2 ^ e2 := Dvd.dvd.mul_right h3_1 _
  have h3_3 : 3 ∣ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Dvd.dvd.mul_right h3_2 _
  have h3_4 : 3 ∣ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Dvd.dvd.mul_right h3_3 _
  have cov2 := cov_qlift hq2 (by omega) nd2 h3_1 hp1 cov1 L2 e2
  by_cases L3 : 25 * q3 + 23 ≤ ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2).properDivisors, d
  swap
  · have hm2 : 2025 * (47 * 49) ≤ u0 * q1 ^ e1 * q2 ^ e2 := by
      have hm1 : 2025 * 47 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h47 g1)
      simpa [mul_assoc] using Nat.mul_le_mul hm1 (le_trans (by omega : 49 ≤ q2) g2)
    have hsum2 : 1726 * (47 * 49) ≤ ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2).properDivisors, d := sum_prop_mul_ge hP2 hm2
    have hlt2 : 1726 * (47 * 49) < 25 * q3 + 23 := lt_of_le_of_lt hsum2 (not_le.mp L3)
    have hq158999 : 158999 ≤ q3 := by omega
    exact abundant_ratio_elim hq1 hq2 hq3 hq4 hq5 (by omega) (by omega) (by omega) (by omega) hcop_full
      3 2 5 4 47 49 158999 158999 158999
      (by norm_num) (by norm_num) h47 (by omega) hq158999 (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAs_3 hBs_5 hAb_assoc ratio_L3_ok
  have cov3 := cov_qlift hq3 (by omega) nd3 h3_2 hp2 cov2 L3 e3
  by_cases L4 : 25 * q4 + 23 ≤ ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors, d
  swap
  · have hm3 : 2025 * (47 * 49 * 51) ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
      have hm1 : 2025 * 47 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h47 g1)
      have hm2 : 2025 * 47 * 49 ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul hm1 (le_trans (by omega : 49 ≤ q2) g2)
      simpa [mul_assoc] using Nat.mul_le_mul hm2 (le_trans (by omega : 51 ≤ q3) g3)
    have hsum3 : 1726 * (47 * 49 * 51) ≤ ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors, d := sum_prop_mul_ge hP3 hm3
    have hlt3 : 1726 * (47 * 49 * 51) < 25 * q4 + 23 := lt_of_le_of_lt hsum3 (not_le.mp L4)
    have hq8108955 : 8108955 ≤ q4 := by omega
    exact abundant_ratio_elim hq1 hq2 hq3 hq4 hq5 (by omega) (by omega) (by omega) (by omega) hcop_full
      3 2 5 4 47 49 51 8108955 8108955
      (by norm_num) (by norm_num) h47 (by omega) (by omega) hq8108955 (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAs_3 hBs_5 hAb_assoc ratio_L4_ok
  have cov4 := cov_qlift hq4 (by omega) nd4 h3_3 hp3 cov3 L4 e4
  by_cases L5 : 25 * q5 + 23 ≤ ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, d
  · have cov5 := cov_qlift hq5 (by omega) nd5 h3_4 hp4 cov4 L5 e5
    set n := u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5
    have hps_n := propsum (N := n) hp5
    set diff := ∑ d ∈ n.divisors, d - 2 * n
    have hAb_n : 2 * n < ∑ d ∈ n.divisors, d := hAb_full
    have hdiff_pos : 0 < diff := by omega
    have hn23 : 23 ≤ n := le_trans (le_trans (by norm_num) hu0) (Nat.le_of_dvd hp5 hdvd1)
    have hsum_eq : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 =
        2 * n + diff := by
      have hn_eq_sum : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 =
          ∑ d ∈ n.divisors, d := hs5.symm
      rw [hn_eq_sum]
      dsimp only [diff]
      omega
    by_cases hsm : diff < 23
    · by_cases hDs : diff ∈ Ds
      · exact hroot h3u0 h5u0 hcop0 hd0 diff hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4), (q5, e5)] rfl
          (fun x hx => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx
            have h1e : q1 ≤ n := by
              have hq_rest : 1 ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by omega
              have hq1e1 : q1 ≤ q1 ^ e1 := g1
              calc q1 ≤ u0 * q1 ^ e1 := le_trans hq1e1 (Nat.le_mul_of_pos_left _ hu0_pos)
                _ ≤ (u0 * q1 ^ e1) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
                  Nat.le_mul_of_pos_right _ hq_rest
                _ = n := by dsimp only [n]; ring
            exact lt_of_le_of_lt h1e hn)
          ⟨h47, hq1, he1, fun _ => hd1, h12, hq2, he2, fun _ => hd2, h23, hq3, he3, fun _ => hd3,
            h34, hq4, he4, fun _ => hd4, h45, hq5, he5, fun hne => absurd rfl hne, hsum_eq, hn⟩
      · simp only [Ds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hDs
        obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2025 hdvd1) hp5.ne' diff hsm
          ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2⟩
        exact hnp (pseudoperfect_of_complement hp5 hAb_n hT hs)
    · have hcov_ub : diff + 23 ≤ ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).properDivisors, d := by
        have h1 : diff + n = ∑ d ∈ n.properDivisors, d := by dsimp only [diff]; omega
        have h2 : ∑ d ∈ n.properDivisors, d = ∑ d ∈ (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5).properDivisors, d := rfl
        omega
      obtain ⟨T, hT, hs⟩ := cov5 diff (by omega) hcov_ub
      exact hnp (pseudoperfect_of_complement hp5 hAb_n hT hs)
  · have hpr4 := propsum (N := u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) hp4
    rw [hs4] at hpr4
    have hnl : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < 25 * q5 + 23 := by omega
    have hAb_tail : 2 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) <
        S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5 := by
      rw [← hs5]; exact hAb_full
    exact hhard hinv0 [(q1, e1), (q2, e2), (q3, e3), (q4, e4), (q5, e5)] rfl
      ⟨h47, hq1, he1, hd1, h12, hq2, he2, hd2, h23, hq3, he3, hd3, h34, hq4, he4, hd4,
        h45, hq5, he5, hd4, hAb_tail, hn, hnl⟩

end SR1H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hn hodd hAb hdef h3 hcard h5 hn7 ha2 ha16 ha4mod hsmall
  by_contra hnp
  have hn0 : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz
    have hAb0 : ¬ (0 : ℕ).Abundant := by decide
    exact hAb0 hAb
  set S := n.primeFactors \ ({3, 5} : Finset ℕ)
  have h3p : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn0.ne'⟩
  have h5p : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0.ne'⟩
  have hsub35 : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS_card : S.card = 5 := by
    have hc := Finset.card_sdiff_add_card_inter n.primeFactors ({3, 5} : Finset ℕ)
    have hinter : n.primeFactors ∩ {3, 5} = {3, 5} := Finset.inter_eq_right.mpr hsub35
    have h2 : ({3, 5} : Finset ℕ).card = 2 := by decide
    rw [hinter, h2] at hc
    change S.card + 2 = n.primeFactors.card at hc
    omega
  set L := S.sort (· ≤ ·)
  have hLlen : L.length = 5 := by simpa [L] using hS_card
  rcases hL : L with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | _⟩⟩⟩⟩⟩ <;> simp [hL] at hLlen
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hle : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  rw [hL] at hnd hle
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hle
  have h12' : q1 < q2 := Nat.lt_of_le_of_ne hle.1.1 hnd.1.1
  have h23' : q2 < q3 := Nat.lt_of_le_of_ne hle.2.1.1 hnd.2.1.1
  have h34' : q3 < q4 := Nat.lt_of_le_of_ne hle.2.2.1.1 hnd.2.2.1.1
  have h45' : q4 < q5 := Nat.lt_of_le_of_ne hle.2.2.2.1 hnd.2.2.2.1
  have hmemS : ∀ q ∈ [q1, q2, q3, q4, q5], q ∈ S := by
    intro q hq
    have hmemL : q ∈ L := by rw [hL]; simpa using hq
    exact (Finset.mem_sort (r := (· ≤ ·))).mp hmemL
  have hpf_mem : ∀ q ∈ [q1, q2, q3, q4, q5], q.Prime ∧ q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 := by
    intro q hq
    have hm := Finset.mem_sdiff.mp (hmemS q hq)
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hm.1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact ⟨hp, hdvd, hm.2.1, hm.2.2⟩
  obtain ⟨hq1, hd1n, hq1_3, hq1_5⟩ := hpf_mem q1 (by simp)
  obtain ⟨hq2, hd2n, hq2_3, hq2_5⟩ := hpf_mem q2 (by simp)
  obtain ⟨hq3, hd3n, hq3_3, hq3_5⟩ := hpf_mem q3 (by simp)
  obtain ⟨hq4, hd4n, hq4_3, hq4_5⟩ := hpf_mem q4 (by simp)
  obtain ⟨hq5, hd5n, hq5_3, hq5_5⟩ := hpf_mem q5 (by simp)
  have hnot2 : ¬ 2 ∣ n := by
    intro h2
    obtain ⟨k, rfl⟩ := h2
    rcases hodd with ⟨m, hm⟩
    omega
  have h47 : 47 ≤ q1 := by
    by_contra hlt
    have hq1_2 : q1 ≠ 2 := fun h => hnot2 (h ▸ hd1n)
    have hm2 : q1 % 2 ≠ 0 := fun h => hq1_2 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hm3 : q1 % 3 ≠ 0 := fun h => hq1_3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hm5 : q1 % 5 ≠ 0 := fun h => hq1_5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hcases := SR1H1.small_q_prime q1 (by omega) hq1.two_le hm2 hm3 hm5
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn7 hd1n
    all_goals exact hsmall _ (by simp) hd1n
  have hodd_q : ∀ {q}, q.Prime → 47 ≤ q → q % 2 = 1 := by
    intro q hq hq47
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h12 : q1 + 2 ≤ q2 := by
    have := hodd_q hq1 h47; have := hodd_q hq2 (by omega); omega
  have h23 : q2 + 2 ≤ q3 := by
    have := hodd_q hq2 (by omega); have := hodd_q hq3 (by omega); omega
  have h34 : q3 + 2 ≤ q4 := by
    have := hodd_q hq3 (by omega); have := hodd_q hq4 (by omega); omega
  have h45 : q4 + 2 ≤ q5 := by
    have := hodd_q hq4 (by omega); have := hodd_q hq5 (by omega); omega
  set a := n.factorization 3
  set b := n.factorization 5
  set e1 := n.factorization q1
  set e2 := n.factorization q2
  set e3 := n.factorization q3
  set e4 := n.factorization q4
  set e5 := n.factorization q5
  have hpos_f : ∀ {p}, p ∈ n.primeFactors → 1 ≤ n.factorization p := by
    intro p hp
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    omega
  have hb1 : 1 ≤ b := hpos_f h5p
  have he1 : 1 ≤ e1 := hpos_f (Finset.mem_sdiff.mp (hmemS q1 (by simp))).1
  have he2 : 1 ≤ e2 := hpos_f (Finset.mem_sdiff.mp (hmemS q2 (by simp))).1
  have he3 : 1 ≤ e3 := hpos_f (Finset.mem_sdiff.mp (hmemS q3 (by simp))).1
  have he4 : 1 ≤ e4 := hpos_f (Finset.mem_sdiff.mp (hmemS q4 (by simp))).1
  have he5 : 1 ≤ e5 := hpos_f (Finset.mem_sdiff.mp (hmemS q5 (by simp))).1
  have hS_eq : S = {q1, q2, q3, q4, q5} := by
    ext x
    have hL' : S.sort (· ≤ ·) = [q1, q2, q3, q4, q5] := hL
    rw [← Finset.mem_sort (r := (· ≤ ·)), hL']
    simp
  have hnpf_eq : n.primeFactors = insert 3 (insert 5 {q1, q2, q3, q4, q5}) := by
    ext x
    rw [← hS_eq]
    simp only [S, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hx3 : x = 3
    · subst hx3; simp [h3p]
    · by_cases hx5 : x = 5
      · subst hx5; simp [h5p]
      · simp [hx3, hx5]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := Nat.prod_factorization_pow_eq_self hn0.ne'
  rw [hnpf_eq,
    Finset.prod_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega),
    Finset.prod_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega),
    Finset.prod_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega),
    Finset.prod_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega),
    Finset.prod_insert (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.prod_singleton] at hprod
  have hn_eq : n = 3 ^ a * 5 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by
    rw [← hprod]; ring
  rw [hn_eq] at hn hAb hdef hnp
  have hp_all : 0 < 3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b))
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq1.pos e1) (pow_pos hq2.pos e2))
        (pow_pos hq3.pos e3)) (pow_pos hq4.pos e4)) (pow_pos hq5.pos e5))
  have hAb_full : 2 * (3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)) <
      ∑ d ∈ (3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5)).divisors, d := by
    have heq_p : 3 ^ a * 5 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) =
        3 ^ a * 5 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5 := by ring
    rw [heq_p]
    exact SR1H1.abundant_two_mul_lt (by rw [← heq_p]; exact hp_all) hAb
  have hcop_full : Nat.Coprime (3 ^ a * 5 ^ b) (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5) :=
    SR1H1.cop_mul_pows hq1 hq2 hq3 hq4 hq5 h47 h12' h23' h34' h45'
  by_cases ha_eq2 : a = 2
  · have h2 : SR1H1.sigmaPE 3 2 * 9 ≤ 3 ^ 2 * 13 := by decide
    have hAs2 : SR1H1.sigmaPE 3 a * 9 ≤ 3 ^ a * 13 := by rw [ha_eq2]; exact h2
    have hBs5 : SR1H1.sigmaPE 5 b * 4 ≤ 5 ^ b * 5 := SR1H1.sigmaPE_5_bound b
    exact SR1H1.abundant_ratio_elim hq1 hq2 hq3 hq4 hq5 h12' h23' h34' h45' hcop_full
      13 9 5 4 47 49 51 53 55
      (by norm_num) (by norm_num) h47 (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAs2 hBs5 hAb_full SR1H1.ratio_a2_ok
  by_cases hb_eq1 : b = 1
  · have hAs3 : SR1H1.sigmaPE 3 a * 2 ≤ 3 ^ a * 3 := SR1H1.sigmaPE_3_bound a
    have h1 : SR1H1.sigmaPE 5 1 * 5 ≤ 5 ^ 1 * 6 := by decide
    have hBs1 : SR1H1.sigmaPE 5 b * 5 ≤ 5 ^ b * 6 := by rw [hb_eq1]; exact h1
    exact SR1H1.abundant_ratio_elim hq1 hq2 hq3 hq4 hq5 h12' h23' h34' h45' hcop_full
      3 2 6 5 47 49 51 53 55
      (by norm_num) (by norm_num) h47 (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hAs3 hBs1 hAb_full SR1H1.ratio_b1_ok
  have ha4 : 4 ≤ a := by omega
  have ha14 : a ≤ 14 := by omega
  have hb2 : 2 ≤ b := by omega
  exact SR1H1.core ha4 ha14 hb2 hq1 hq2 hq3 hq4 hq5 h47 h12 h23 h34 h45 he1 he2 he3 he4 he5 hn hAb hdef hnp

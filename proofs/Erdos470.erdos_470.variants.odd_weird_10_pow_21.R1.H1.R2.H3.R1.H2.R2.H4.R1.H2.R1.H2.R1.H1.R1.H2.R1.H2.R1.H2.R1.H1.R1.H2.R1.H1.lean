import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,10,true),(7,1,false),(13,1,false)] 17 4 (10^21)

/-
For each of the 57 possible exponent pairs for 7 and 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 59049 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 105249 = 59049 + 2100 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd10

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

/- ### Verified merged interval-list subset-sum certifier -/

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


/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 15, 18]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (59049 * u) + D ∧ 59049 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (59049 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (59049 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (59049 * (u * T)) + D ∧ 59049 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (59049 * (u * q ^ e * T)) + D := hW
        _ = 2 * (59049 * (u * (q ^ e * T))) + D := by ring
    · calc 59049 * (u * (q ^ e * T)) = 59049 * (u * q ^ e * T) := by ring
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

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D < 27 ∧ D ∣ 90 := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (59049 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 59049 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (59049 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (59049 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (59049 * u) * (q - 1) ^ ys.length)
          = 2 * (59049 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 59049 * u * q ^ ys.length ≤ 59049 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 59049 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds) (hu : Nat.Coprime u 90)
    (h : Sol D u s lo ys) : s % 27 ≠ 0 ∧ Nat.gcd s u = 1 := by
  obtain ⟨hD0, hD27, hD90⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  constructor
  · intro h27
    have h1 : 27 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h27) W
    rw [hW] at h1
    have h2 : 27 ∣ 2 * (59049 * (u * T)) := ⟨4374 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (59049 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    have hg90 : Nat.Coprime g 90 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg90 (dvd_trans hgD hD90)

private lemma prime_coprime90 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : Nat.Coprime q 90 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h' : q ∣ 2 * 3 * 3 * 5 := by simpa using h
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (59049 * u))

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
  let m := 59049 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (59049 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (59049 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (59049 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo


/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (59049 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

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
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := by
      simp only [leafB, Bool.and_eq_true] at h
      simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨hD0, -, -⟩ := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (59049 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 59049 * u * q ^ e < NB := by
      calc 59049 * u * q ^ e = 59049 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (59049 * u) - s) - 1) / (2 * (59049 * u) - s)) = true then
        (s - D + (2 * (59049 * u) - s) - 1) / (2 * (59049 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hq17 : 17 ≤ q) (hu : Nat.Coprime u 90)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (59049 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (59049 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hcop : Nat.Coprime (u * q ^ j) 90 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime90 hq hq17))
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop hsol
        have hok := okB_of hf1 hf2 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hcop hdef D hD ys hlen ?_ hsol
        intro x hx
        have hu0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · subst h0; simp at hu
          · exact h0
        have hx1 := hhd x hx
        have : T ≤ 59049 * (u * q ^ j * T) := by
          have hp : 0 < 59049 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 59049 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 59049 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 59049 * u * q ^ j * q ^ k' ≤ 59049 * (u * q ^ e * T) := by
        calc 59049 * u * q ^ j * q ^ k' ≤ 59049 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 59049 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : Nat.Coprime u 90)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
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
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq h17 hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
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

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))


private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro hu hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hu hsol
  rw [okB_of h1 h2 hdef] at h
  cases h


/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 38 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 19 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 19 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 19 ≤ x := by
        have h0 : p * 19 = 19 * p := Nat.mul_comm p 19
        have : p * 19 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 19 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 38) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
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
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 38 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 22 * q + 19 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (3 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 2) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith


/- ### The base block 3^3 * 7 * 13 -/

private def baseL : List ℕ := [819, 351, 273, 189, 117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2457 % d) 0 && Nat.blt d 2457) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 19 && Nat.ble 2004 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2457 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2457 % d = 0 ∧ d < 2457) {N : ℕ}
    (hN : 2457 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2457 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2457 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 19)
    (hD : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 13}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig27 : ∑ d ∈ Nat.divisors 27, d = 40 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 27 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig27]
  rfl

private lemma base_sum : ∑ d ∈ (2457 : ℕ).properDivisors, d = 2023 := by
  have h1 := propsum (N := 189 * 13 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig189] at h1
  have h2 : sigmaPE 13 1 = 14 := rfl
  rw [h2] at h1
  have e : 189 * 13 ^ 1 = 2457 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (2457 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma base_low {N : ℕ} (h : 2457 ∣ N) (hN : N ≠ 0) :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 320 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub189 (by decide), by decide⟩

private lemma cov_base : Cov 2457 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma cov13 : ∀ k, Cov (189 * 13 ^ (k + 1))
  | 0 => by
    rw [show 189 * 13 ^ (0 + 1) = 2457 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 189 * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 320 (cov13 k) res13 ?_ ?_
    · intro t h1 h2
      exact base_low ⟨13 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have := propsum_mono (d := 2457) (N := 189 * 13 ^ (k + 1)) ⟨13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig189]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 13 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 27 * (7 * 13 ^ (k + 1)) = 189 * 13 ^ (k + 1) by ring]
  exact cov13 k

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (124002900 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 124002900 * x * x ≤ 124002900 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (59049 * (u * q ^ e)) < s * sigmaPE q e ∧ 59049 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (59049 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 59049 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (59049 * (u * T)) < s * W ∧ 59049 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (59049 * (u * (q ^ e * T))) = 2 * (59049 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 59049 * (u * (q ^ e * T)) = 59049 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma invBound {u s q e : ℕ} (h : 105249 * u ≤ s) : 105249 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 105249 * (u * q ^ e) = (105249 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 105249 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 124002900 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 2100 * u ≤ q := by omega
      have h1 : 124002900 * u * u ≤ 59049 * (u * T) := by
        calc 124002900 * u * u = 59049 * u * (2100 * u) := by ring
          _ ≤ 59049 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 59049 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (invBound hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (59049 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (59049 * u) * (t - 1) ^ ys.length * T
          = 2 * (59049 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 59049 * u * t ^ ys.length ≤ 59049 * u * T := Nat.mul_le_mul_left _ htT
      _ = 59049 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 59049 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    59049 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 59049 * u - 19) / 22 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (59049 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 105249 * u ≤ s)
    (hnext : ∀ u' s', 105249 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (59049 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 105249 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  105249 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 105249 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 105249 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (invBound hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

/- ### Assembly of the cases -/

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 59049 * u)
    (hs : ∑ d ∈ (59049 * u).divisors, d = s) :
    ∑ d ∈ (59049 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 59049 * (u * q ^ e) = 59049 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 59049 * u) : ¬ q ∣ 59049 * (u * p ^ k) := by
  rw [show 59049 * (u * p ^ k) = 59049 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (59049 * u0).divisors, d = S0)
    (hcov0 : Cov (59049 * u0)) (h2457 : 2457 ∣ 59049 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 59049 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 59049 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 59049 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 59049 * u0 ∣ 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 59049 * u0 ∈ (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      59049 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 59049 * (u0 * q1 ^ e1) ∈
      (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      59049 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 59049 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      59049 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 59049 * u0) (by omega)
  have hP1 := propsum (N := 59049 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 59049 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 59049 * u := fun u => ⟨19683 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (59049 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 59049 * u0 * q1 ^ e1 = 59049 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (59049 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 59049 * (u0 * q1 ^ e1) * q2 ^ e2 = 59049 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (59049 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 59049 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (59049 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs


/- Increase the exponents of 7 and 3 without losing the central interval.
   Divisors of 9 represent every residue modulo 7, and divisors of 7
   represent every residue modulo 3. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 2457 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    exact base_low (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity) t ht (by omega)
  · have h3 := three_le_prop ((by decide : 3 ∣ 2457).trans hb) (by positivity)
    have hsize := Nat.le_of_dvd (by positivity) hb
    have hbound := Nat.mul_le_mul_left m hk
    rw [Nat.mul_comm m 7] at hbound
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp3)
    omega

private lemma subset_of_dvd {n m : ℕ} (hm : 0 < m) (hn : n ∣ m) {R : Finset ℕ}
    (h : ∀ d ∈ R, d ∣ n) : R ⊆ m.divisors :=
  fun d hd => Nat.mem_divisors.mpr ⟨(h d hd).trans hn, hm.ne'⟩

private lemma residues7 {m : ℕ} (hm : 0 < m) (hd : 9 ∣ m) :
    ∀ c, c < 7 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3,9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3,9}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma residues3 {m : ℕ} (hm : 0 < m) (hd : 7 ∣ m) :
    ∀ c, c < 3 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 3 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,7}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2457 ∣ 27 * (7 ^ a * 13 ^ b) := by
  exact Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 13 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (27 * 13 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 27 * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 27 * 13 ^ b * 7 ^ (k + 1) = 27 * (7 ^ (k + 1) * 13 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) (by decide) 3 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 13 ^ b * 3 ^ (3 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 13 ^ b * 3 ^ (3+0) = 27 * 13 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 3 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 13 ^ b * 3 ^ (3 + k) = 27 * (7 ^ a * 13 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)


/- A seed records the two checks for a given 7-exponent and 13-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 13 ^ b
  let s := 88573 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 88573 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 105249 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    59049 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 59049 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 24957751 2945862870096 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 24957751 2945862870096 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 2945862870096 1795 2591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 2945862870096 2591 3351 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24957751 2945862870096 3351 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 1821915823 215087798474712 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 1821915823 215087798474712 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1821915823 215087798474712 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 27009073 3184716616320 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 27009073 3184716616320 81 1021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27009073 3184716616320 1021 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 2355259543 277587862069992 85 NB :=
  (chkN_sound [] sk_nil 2 2355259543 277587862069992 85 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 2708086927 318909560166744 91 NB :=
  (chkN_sound [] sk_nil 2 2708086927 318909560166744 91 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 3627079183 426473363882952 105 NB :=
  (chkN_sound [] sk_nil 2 3627079183 426473363882952 105 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 37265683 4378985347440 111 NB :=
  (chkN_sound [] sk_nil 2 37265683 4378985347440 111 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 38633231 4538221178256 115 NB :=
  (chkN_sound [] sk_nil 2 38633231 4538221178256 115 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 5867122807 688416305575272 133 NB :=
  (chkN_sound [] sk_nil 2 5867122807 688416305575272 133 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 46838519 5493636163152 139 NB :=
  (chkN_sound [] sk_nil 2 46838519 5493636163152 139 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 51624937 6050961571008 153 NB :=
  (chkN_sound [] sk_nil 2 51624937 6050961571008 153 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 53676259 6289815317232 159 NB :=
  (chkN_sound [] sk_nil 2 53676259 6289815317232 159 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 8427172663 987540813763128 159 NB :=
  (chkN_sound [] sk_nil 2 8427172663 987540813763128 159 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 55727581 6528669063456 165 NB :=
  (chkN_sound [] sk_nil 2 55727581 6528669063456 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 3 341887 39808957704 19 NB :=
  (good_split (chkN_sound [(2, 24957751, 2945862870096, 75), (2, 1821915823, 215087798474712, 75), (2, 27009073, 3184716616320, 81), (2, 2355259543, 277587862069992, 85), (2, 2708086927, 318909560166744, 91), (2, 3627079183, 426473363882952, 105), (2, 37265683, 4378985347440, 111), (2, 38633231, 4538221178256, 115)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil)))))))) 3 341887 39808957704 19 123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5867122807, 688416305575272, 133), (2, 46838519, 5493636163152, 139), (2, 51624937, 6050961571008, 153), (2, 53676259, 6289815317232, 159), (2, 8427172663, 987540813763128, 159), (2, 55727581, 6528669063456, 165)] (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 sk_nil)))))) 3 341887 39808957704 123 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 341887 39808957704 165 NB (by decide +kernel) rfl (by decide))))

private theorem near15 : Good 2 7212790039 851527091059248 75 NB :=
  (chkN_sound [] sk_nil 2 7212790039 851527091059248 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 7805622097 920569828172160 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 7805622097 920569828172160 81 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7805622097 920569828172160 1215 NB (by decide +kernel) rfl (by decide)))

private theorem near17 : Good 2 12548278561 1472911725075456 129 NB :=
  (chkN_sound [] sk_nil 2 12548278561 1472911725075456 129 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 12943499933 1518940216484064 133 NB :=
  (chkN_sound [] sk_nil 2 12943499933 1518940216484064 133 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 13536331991 1587982953596976 139 NB :=
  (chkN_sound [] sk_nil 2 13536331991 1587982953596976 139 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 14919606793 1749082673527104 153 NB :=
  (chkN_sound [] sk_nil 2 14919606793 1749082673527104 153 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 15512438851 1818125410640016 159 NB :=
  (chkN_sound [] sk_nil 2 15512438851 1818125410640016 159 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 16105270909 1887168147752928 165 NB :=
  (chkN_sound [] sk_nil 2 16105270909 1887168147752928 165 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 17093324339 2002239376274448 175 NB :=
  (chkN_sound [] sk_nil 2 17093324339 2002239376274448 175 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 18871820513 2209367587613184 193 NB :=
  (chkN_sound [] sk_nil 2 18871820513 2209367587613184 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 3 98805343 11507122852152 19 NB :=
  (good_split (chkN_sound [(2, 7212790039, 851527091059248, 75), (2, 7805622097, 920569828172160, 81), (2, 12548278561, 1472911725075456, 129), (2, 12943499933, 1518940216484064, 133), (2, 13536331991, 1587982953596976, 139), (2, 14919606793, 1749082673527104, 153), (2, 15512438851, 1818125410640016, 159), (2, 16105270909, 1887168147752928, 165), (2, 17093324339, 2002239376274448, 175), (2, 18871820513, 2209367587613184, 193)] (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil)))))))))) 3 98805343 11507122852152 19 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 98805343 11507122852152 193 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 2 966511 114110367360 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 966511 114110367360 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 114110367360 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 114110367360 3485 4255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 114110367360 4255 5025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 114110367360 5025 5785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 114110367360 5785 6549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 966511 114110367360 6549 NB (by decide +kernel) rfl (by decide))))))))

private theorem near27 : Good 2 1056419 124484037120 49 NB :=
  (chkN_sound [] sk_nil 2 1056419 124484037120 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 49651693 5853343162080 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 49651693 5853343162080 49 1053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49651693 5853343162080 1053 NB (by decide +kernel) rfl (by decide)))

private theorem near29 : Good 2 78242437 9183291155040 61 NB :=
  (chkN_sound [] sk_nil 2 78242437 9183291155040 61 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 4616303783 541816771564800 61 NB :=
  (chkN_sound [] sk_nil 2 4616303783 541816771564800 61 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 1505959 176352385920 69 NB :=
  (chkN_sound [] sk_nil 2 1505959 176352385920 69 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 6760249951 791822212780800 69 NB :=
  (chkN_sound [] sk_nil 2 6760249951 791822212780800 69 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 452936746717 53052090849731040 69 NB :=
  (chkN_sound [] sk_nil 2 452936746717 53052090849731040 69 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 113306557 13260143370720 73 NB :=
  (chkN_sound [] sk_nil 2 113306557 13260143370720 73 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 571178353837 66844569457855200 73 NB :=
  (chkN_sound [] sk_nil 2 571178353837 66844569457855200 73 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 178040317 20775867111840 91 NB :=
  (chkN_sound [] sk_nil 2 178040317 20775867111840 91 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 1410257350957 164565876800454240 91 NB :=
  (chkN_sound [] sk_nil 2 1410257350957 164565876800454240 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 3 22477 2593417440 21 NB :=
  (good_split (chkN_sound [(2, 966511, 114110367360, 45), (2, 1056419, 124484037120, 49), (2, 49651693, 5853343162080, 49), (2, 78242437, 9183291155040, 61), (2, 4616303783, 541816771564800, 61), (2, 1505959, 176352385920, 69), (2, 6760249951, 791822212780800, 69), (2, 452936746717, 53052090849731040, 69), (2, 113306557, 13260143370720, 73), (2, 571178353837, 66844569457855200, 73)] (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil)))))))))) 3 22477 2593417440 21 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 178040317, 20775867111840, 91), (2, 1410257350957, 164565876800454240, 91)] (sk_cons near36 (sk_cons near37 sk_nil)) 3 22477 2593417440 73 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22477 2593417440 93 NB (by decide +kernel) rfl (by decide))))

private theorem near39 : Good 2 2152824583 252605731212216 73 NB :=
  (chkN_sound [] sk_nil 2 2152824583 252605731212216 73 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 31175599 3655940565168 75 NB :=
  (chkN_sound [] sk_nil 2 31175599 3655940565168 75 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 33737977 3952368178560 81 NB :=
  (chkN_sound [] sk_nil 2 33737977 3952368178560 81 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 210558714457 24670682170571520 81 NB :=
  (chkN_sound [] sk_nil 2 210558714457 24670682170571520 81 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 3382766023 395780268480552 91 NB :=
  (chkN_sound [] sk_nil 2 3382766023 395780268480552 91 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 4356469663 509015616796296 103 NB :=
  (chkN_sound [] sk_nil 2 4356469663 509015616796296 103 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 46549867 5434506245520 111 NB :=
  (chkN_sound [] sk_nil 2 46549867 5434506245520 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 3 427063 49404602232 21 NB :=
  (good_split (chkN_sound [(2, 2152824583, 252605731212216, 73), (2, 31175599, 3655940565168, 75), (2, 33737977, 3952368178560, 81), (2, 210558714457, 24670682170571520, 81), (2, 3382766023, 395780268480552, 91), (2, 4356469663, 509015616796296, 103), (2, 46549867, 5434506245520, 111)] (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 sk_nil))))))) 3 427063 49404602232 21 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427063 49404602232 129 NB (by decide +kernel) rfl (by decide)))

private theorem near47 : Good 2 28245519757 3324351398124480 61 NB :=
  (chkN_sound [] sk_nil 2 28245519757 3324351398124480 61 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 40903667077 4800171900200640 73 NB :=
  (chkN_sound [] sk_nil 2 40903667077 4800171900200640 73 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 592336381 69472466382720 75 NB :=
  (chkN_sound [] sk_nil 2 592336381 69472466382720 75 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 43240555813 5072428863051840 75 NB :=
  (chkN_sound [] sk_nil 2 43240555813 5072428863051840 75 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 641021563 75105369062400 81 NB :=
  (chkN_sound [] sk_nil 2 641021563 75105369062400 81 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 64272554437 7520863894486080 91 NB :=
  (chkN_sound [] sk_nil 2 64272554437 7520863894486080 91 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 819533897 95759345554560 103 NB :=
  (chkN_sound [] sk_nil 2 819533897 95759345554560 103 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 82772923597 9672632718123840 103 NB :=
  (chkN_sound [] sk_nil 2 82772923597 9672632718123840 103 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 86083515973 10057547734568640 105 NB :=
  (chkN_sound [] sk_nil 2 86083515973 10057547734568640 105 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 884447473 103269882460800 111 NB :=
  (chkN_sound [] sk_nil 2 884447473 103269882460800 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 3 8114197 938817113280 21 NB :=
  (good_split (chkN_sound [(2, 28245519757, 3324351398124480, 61), (2, 40903667077, 4800171900200640, 73), (2, 592336381, 69472466382720, 75), (2, 43240555813, 5072428863051840, 75), (2, 641021563, 75105369062400, 81), (2, 64272554437, 7520863894486080, 91), (2, 819533897, 95759345554560, 103), (2, 82772923597, 9672632718123840, 103), (2, 86083515973, 10057547734568640, 105), (2, 884447473, 103269882460800, 111)] (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 sk_nil)))))))))) 3 8114197 938817113280 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8114197 938817113280 111 NB (by decide +kernel) rfl (by decide)))

private theorem near58 : Good 2 11254391239 1319986456916208 75 NB :=
  (chkN_sound [] sk_nil 2 11254391239 1319986456916208 75 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 12179409697 1427012385855360 81 NB :=
  (chkN_sound [] sk_nil 2 12179409697 1427012385855360 81 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 15571144043 1819440791965584 103 NB :=
  (chkN_sound [] sk_nil 2 15571144043 1819440791965584 103 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 16804501987 1962142030551120 111 NB :=
  (chkN_sound [] sk_nil 2 16804501987 1962142030551120 111 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 20196236333 2354570436661344 133 NB :=
  (chkN_sound [] sk_nil 2 20196236333 2354570436661344 133 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 21121254791 2461596365600496 139 NB :=
  (chkN_sound [] sk_nil 2 21121254791 2461596365600496 139 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 3 154169743 17837654823192 21 NB :=
  (chkN_sound [(2, 11254391239, 1319986456916208, 75), (2, 12179409697, 1427012385855360, 81), (2, 15571144043, 1819440791965584, 103), (2, 16804501987, 1962142030551120, 111), (2, 20196236333, 2354570436661344, 133), (2, 21121254791, 2461596365600496, 139)] (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 sk_nil)))))) 3 154169743 17837654823192 21 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 96943382627 11267380860454800 43 NB :=
  (chkN_sound [] sk_nil 2 96943382627 11267380860454800 43 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 1475201 171165551040 45 NB :=
  (chkN_sound [] sk_nil 2 1475201 171165551040 45 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 2727646649 316656269424000 45 NB :=
  (chkN_sound [] sk_nil 2 2727646649 316656269424000 45 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 117288805907 13616223475358160 45 NB :=
  (chkN_sound [] sk_nil 2 117288805907 13616223475358160 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 75784163 8780014743120 49 NB :=
  (chkN_sound [] sk_nil 2 75784163 8780014743120 49 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 270698731667 31285254296601360 55 NB :=
  (chkN_sound [] sk_nil 2 270698731667 31285254296601360 55 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 119422667 13774936732560 61 NB :=
  (chkN_sound [] sk_nil 2 119422667 13774936732560 61 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 415710303827 47950788173610960 61 NB :=
  (chkN_sound [] sk_nil 2 415710303827 47950788173610960 61 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 2298569 264528578880 69 NB :=
  (chkN_sound [] sk_nil 2 2298569 264528578880 69 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 10318276241 1187733319171200 69 NB :=
  (chkN_sound [] sk_nil 2 10318276241 1187733319171200 69 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 691324508147 79578136274596560 69 NB :=
  (chkN_sound [] sk_nil 2 691324508147 79578136274596560 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 3 34307 3890126160 31 NB :=
  (good_split (chkN_sound [(2, 96943382627, 11267380860454800, 43), (2, 1475201, 171165551040, 45), (2, 2727646649, 316656269424000, 45), (2, 117288805907, 13616223475358160, 45), (2, 75784163, 8780014743120, 49), (2, 270698731667, 31285254296601360, 55), (2, 119422667, 13774936732560, 61), (2, 415710303827, 47950788173610960, 61), (2, 2298569, 264528578880, 69), (2, 10318276241, 1187733319171200, 69), (2, 691324508147, 79578136274596560, 69)] (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil))))))))))) 3 34307 3890126160 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34307 3890126160 69 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 3 28852187 3275486226720 31 NB :=
  (chkN_sound [] sk_nil 3 28852187 3275486226720 31 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 3 836713423 94989230245752 31 NB :=
  (chkN_sound [] sk_nil 3 836713423 94989230245752 31 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 67808377 7854942742272 45 NB :=
  (chkN_sound [] sk_nil 2 67808377 7854942742272 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 2915760211 337766687385600 45 NB :=
  (chkN_sound [] sk_nil 2 2915760211 337766687385600 45 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 1723631 199174459392 49 NB :=
  (chkN_sound [] sk_nil 2 1723631 199174459392 49 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 81010657 9365349059328 49 NB :=
  (chkN_sound [] sk_nil 2 81010657 9365349059328 49 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 289367609713 33370937916374784 55 NB :=
  (chkN_sound [] sk_nil 2 289367609713 33370937916374784 55 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 2163707 248968074240 61 NB :=
  (chkN_sound [] sk_nil 2 2163707 248968074240 61 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 127658713 14693265848064 61 NB :=
  (chkN_sound [] sk_nil 2 127658713 14693265848064 61 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 7531864067 866906834503680 61 NB :=
  (chkN_sound [] sk_nil 2 7531864067 866906834503680 61 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 444379979953 51147507385185024 61 NB :=
  (chkN_sound [] sk_nil 2 444379979953 51147507385185024 61 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 2457091 282163817472 69 NB :=
  (chkN_sound [] sk_nil 2 2457091 282163817472 69 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 11029881499 1266915540449280 69 NB :=
  (chkN_sound [] sk_nil 2 11029881499 1266915540449280 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 3 36673 4149467904 33 NB :=
  (good_split (chkN_sound [(2, 67808377, 7854942742272, 45), (2, 2915760211, 337766687385600, 45), (2, 1723631, 199174459392, 49), (2, 81010657, 9365349059328, 49), (2, 289367609713, 33370937916374784, 55), (2, 2163707, 248968074240, 61), (2, 127658713, 14693265848064, 61), (2, 7531864067, 866906834503680, 61), (2, 444379979953, 51147507385185024, 61), (2, 2457091, 282163817472, 69), (2, 11029881499, 1266915540449280, 69)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil))))))))))) 3 36673 4149467904 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36673 4149467904 69 NB (by decide +kernel) rfl (by decide)))

private theorem near91 : Good 3 1136863 128763175896 33 NB :=
  (chkN_sound [] sk_nil 3 1136863 128763175896 33 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 3 43771 4927493136 39 NB :=
  (chkN_sound [] sk_nil 3 43771 4927493136 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 4 1183 129670872 17 NB :=
  (good_split (chkN_sound [(3, 341887, 39808957704, 19), (3, 98805343, 11507122852152, 19), (3, 22477, 2593417440, 21), (3, 427063, 49404602232, 21), (3, 8114197, 938817113280, 21), (3, 154169743, 17837654823192, 21), (3, 34307, 3890126160, 31), (3, 28852187, 3275486226720, 31), (3, 836713423, 94989230245752, 31), (3, 36673, 4149467904, 33), (3, 1136863, 128763175896, 33)] (sk_cons near14 (sk_cons near25 (sk_cons near38 (sk_cons near46 (sk_cons near57 (sk_cons near64 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near90 (sk_cons near91 sk_nil))))))))))) 4 1183 129670872 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 43771, 4927493136, 39)] (sk_cons near92 sk_nil) 4 1183 129670872 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 2 207324299 24467516059104 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 207324299 24467516059104 63 1623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 207324299 24467516059104 1623 2625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 207324299 24467516059104 2625 NB (by decide +kernel) rfl (by decide))))

private theorem near95 : Good 2 17133144119 2017780800164496 73 NB :=
  (chkN_sound [] sk_nil 2 17133144119 2017780800164496 73 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 23414050751 2751806281937616 85 NB :=
  (chkN_sound [] sk_nil 2 23414050751 2751806281937616 85 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 26921570039 3161439857249712 91 NB :=
  (chkN_sound [] sk_nil 2 26921570039 3161439857249712 91 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 34670740559 4065948676724976 103 NB :=
  (chkN_sound [] sk_nil 2 34670740559 4065948676724976 103 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 370464731 43410109137120 111 NB :=
  (chkN_sound [] sk_nil 2 370464731 43410109137120 111 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 431642393 50513581541376 129 NB :=
  (chkN_sound [] sk_nil 2 431642393 50513581541376 129 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 58326103199 6824463793711056 133 NB :=
  (chkN_sound [] sk_nil 2 58326103199 6824463793711056 133 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 513212609 59984878080384 153 NB :=
  (chkN_sound [] sk_nil 2 513212609 59984878080384 153 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 533605163 62352702215136 159 NB :=
  (chkN_sound [] sk_nil 2 533605163 62352702215136 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 3 3398759 394637355792 19 NB :=
  (good_split (chkN_sound [(2, 207324299, 24467516059104, 63), (2, 17133144119, 2017780800164496, 73), (2, 23414050751, 2751806281937616, 85), (2, 26921570039, 3161439857249712, 91), (2, 34670740559, 4065948676724976, 103), (2, 370464731, 43410109137120, 111), (2, 431642393, 50513581541376, 129), (2, 58326103199, 6824463793711056, 133), (2, 513212609, 59984878080384, 153), (2, 533605163, 62352702215136, 159)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil)))))))))) 3 3398759 394637355792 19 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3398759 394637355792 159 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 2 4217859919 498076191604592 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217859919 498076191604592 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217859919 498076191604592 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 2 4564533337 538460747680640 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 4564533337 538460747680640 81 1279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4564533337 538460747680640 1279 NB (by decide +kernel) rfl (by decide)))

private theorem near107 : Good 2 5142322367 605768341140720 91 NB :=
  (chkN_sound [] sk_nil 2 5142322367 605768341140720 91 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 7337920681 861537196289024 129 NB :=
  (chkN_sound [] sk_nil 2 7337920681 861537196289024 129 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 931915926487 109421954688052056 129 NB :=
  (chkN_sound [] sk_nil 2 931915926487 109421954688052056 129 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 9071287771 1063459976669264 159 NB :=
  (chkN_sound [] sk_nil 2 9071287771 1063459976669264 159 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 9417961189 1103844532745312 165 NB :=
  (chkN_sound [] sk_nil 2 9417961189 1103844532745312 165 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 10342423637 1211536682281440 181 NB :=
  (chkN_sound [] sk_nil 2 10342423637 1211536682281440 181 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 11035770473 1292305794433536 193 NB :=
  (chkN_sound [] sk_nil 2 11035770473 1292305794433536 193 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 11151328279 1305767313125552 195 NB :=
  (chkN_sound [] sk_nil 2 11151328279 1305767313125552 195 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 11382443891 1332690350509584 199 NB :=
  (chkN_sound [] sk_nil 2 11382443891 1332690350509584 199 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 11498001697 1346151869201600 201 NB :=
  (chkN_sound [] sk_nil 2 11498001697 1346151869201600 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 3 57778903 6730759346008 19 NB :=
  (good_split (chkN_sound [(2, 4217859919, 498076191604592, 75), (2, 4564533337, 538460747680640, 81), (2, 5142322367, 605768341140720, 91), (2, 7337920681, 861537196289024, 129), (2, 931915926487, 109421954688052056, 129)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 sk_nil))))) 3 57778903 6730759346008 19 131 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9071287771, 1063459976669264, 159), (2, 9417961189, 1103844532745312, 165), (2, 10342423637, 1211536682281440, 181), (2, 11035770473, 1292305794433536, 193), (2, 11151328279, 1305767313125552, 195), (2, 11382443891, 1332690350509584, 199), (2, 11498001697, 1346151869201600, 201)] (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 sk_nil))))))) 3 57778903 6730759346008 131 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57778903 6730759346008 213 NB (by decide +kernel) rfl (by decide))))

private theorem near118 : Good 2 154211892107 18082283642389440 159 NB :=
  (chkN_sound [] sk_nil 2 154211892107 18082283642389440 159 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 160105340213 18768952641467520 165 NB :=
  (chkN_sound [] sk_nil 2 160105340213 18768952641467520 165 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 195466028849 22888966635936000 201 NB :=
  (chkN_sound [] sk_nil 2 195466028849 22888966635936000 201 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 3 982241351 114444833179680 19 NB :=
  (chkN_sound [(2, 154211892107, 18082283642389440, 159), (2, 160105340213, 18768952641467520, 165), (2, 195466028849, 22888966635936000, 201)] (sk_cons near118 (sk_cons near119 (sk_cons near120 sk_nil))) 3 982241351 114444833179680 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 2 178534811 21047325642240 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 178534811 21047325642240 49 1105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 178534811 21047325642240 1105 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 2 8391136117 989662791136160 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 8391136117 989662791136160 49 1193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8391136117 989662791136160 1193 NB (by decide +kernel) rfl (by decide)))

private theorem near124 : Good 2 231715393 27186128954560 63 NB :=
  (chkN_sound [] sk_nil 2 231715393 27186128954560 63 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 254507071 29817044659840 69 NB :=
  (chkN_sound [] sk_nil 2 254507071 29817044659840 69 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 269701523 31570988463360 73 NB :=
  (chkN_sound [] sk_nil 2 269701523 31570988463360 73 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 19148808133 2241978666849440 73 NB :=
  (chkN_sound [] sk_nil 2 19148808133 2241978666849440 73 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 277298749 32447960365120 75 NB :=
  (chkN_sound [] sk_nil 2 277298749 32447960365120 75 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 20242808677 2369139592604640 75 NB :=
  (chkN_sound [] sk_nil 2 20242808677 2369139592604640 75 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 300090427 35078876070400 81 NB :=
  (chkN_sound [] sk_nil 2 300090427 35078876070400 81 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 338076557 39463735579200 91 NB :=
  (chkN_sound [] sk_nil 2 338076557 39463735579200 91 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 30088813573 3512710952499680 91 NB :=
  (chkN_sound [] sk_nil 2 30088813573 3512710952499680 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 3 3798613 438485950880 21 NB :=
  (good_split (chkN_sound [(2, 178534811, 21047325642240, 49), (2, 8391136117, 989662791136160, 49), (2, 231715393, 27186128954560, 63), (2, 254507071, 29817044659840, 69), (2, 269701523, 31570988463360, 73), (2, 19148808133, 2241978666849440, 73), (2, 277298749, 32447960365120, 75), (2, 20242808677, 2369139592604640, 75), (2, 300090427, 35078876070400, 81), (2, 338076557, 39463735579200, 91), (2, 30088813573, 3512710952499680, 91)] (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 sk_nil))))))))))) 3 3798613 438485950880 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3798613 438485950880 91 NB (by decide +kernel) rfl (by decide)))

private theorem near134 : Good 2 4402592467 517895756584368 63 NB :=
  (chkN_sound [] sk_nil 2 4402592467 517895756584368 63 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 363827354527 42709693603481832 73 NB :=
  (chkN_sound [] sk_nil 2 363827354527 42709693603481832 73 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 5268676231 618133644955536 75 NB :=
  (chkN_sound [] sk_nil 2 5268676231 618133644955536 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 3 72173647 8353157364264 21 NB :=
  (good_split (chkN_sound [(2, 4402592467, 517895756584368, 63), (2, 363827354527, 42709693603481832, 73), (2, 5268676231, 618133644955536, 75)] (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil))) 3 72173647 8353157364264 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72173647 8353157364264 79 NB (by decide +kernel) rfl (by decide)))

private theorem near138 : Good 2 91877052631 10793770166862080 69 NB :=
  (chkN_sound [] sk_nil 2 91877052631 10793770166862080 69 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 100104848389 11746161652173440 75 NB :=
  (chkN_sound [] sk_nil 2 100104848389 11746161652173440 75 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 108332644147 12698553137484800 81 NB :=
  (chkN_sound [] sk_nil 2 108332644147 12698553137484800 81 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 122045637077 14285872279670400 91 NB :=
  (chkN_sound [] sk_nil 2 122045637077 14285872279670400 91 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 138501228593 16190655250293120 103 NB :=
  (chkN_sound [] sk_nil 2 138501228593 16190655250293120 103 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 149471622937 17460510564041600 111 NB :=
  (chkN_sound [] sk_nil 2 149471622937 17460510564041600 111 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 174155010211 20317685019975680 129 NB :=
  (chkN_sound [] sk_nil 2 174155010211 20317685019975680 129 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 179640207383 20952612676849920 133 NB :=
  (chkN_sound [] sk_nil 2 179640207383 20952612676849920 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 3 1371299293 158731914218560 21 NB :=
  (good_split (chkN_sound [(2, 91877052631, 10793770166862080, 69), (2, 100104848389, 11746161652173440, 75), (2, 108332644147, 12698553137484800, 81), (2, 122045637077, 14285872279670400, 91), (2, 138501228593, 16190655250293120, 103), (2, 149471622937, 17460510564041600, 111), (2, 174155010211, 20317685019975680, 129), (2, 179640207383, 20952612676849920, 133)] (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))))) 3 1371299293 158731914218560 21 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1371299293 158731914218560 133 NB (by decide +kernel) rfl (by decide)))

private theorem near147 : Good 2 249308969 28940072758080 45 NB :=
  (chkN_sound [] sk_nil 2 249308969 28940072758080 45 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 10720285667 1245080857523760 45 NB :=
  (chkN_sound [] sk_nil 2 10720285667 1245080857523760 45 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 460972283681 53539134602448000 45 NB :=
  (chkN_sound [] sk_nil 2 460972283681 53539134602448000 45 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 272500501 31570988463360 49 NB :=
  (chkN_sound [] sk_nil 2 272500501 31570988463360 49 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 12807523547 1484494186704240 49 NB :=
  (chkN_sound [] sk_nil 2 12807523547 1484494186704240 49 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 342075097 39463735579200 61 NB :=
  (chkN_sound [] sk_nil 2 342075097 39463735579200 61 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 20182430723 2329018128099120 61 NB :=
  (chkN_sound [] sk_nil 2 20182430723 2329018128099120 61 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 353670863 40779193431840 63 NB :=
  (chkN_sound [] sk_nil 2 353670863 40779193431840 63 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 1316009281223 151780157953308480 63 NB :=
  (chkN_sound [] sk_nil 2 1316009281223 151780157953308480 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 3 5797883 657728926320 31 NB :=
  (good_split (chkN_sound [(2, 249308969, 28940072758080, 45), (2, 10720285667, 1245080857523760, 45), (2, 460972283681, 53539134602448000, 45), (2, 272500501, 31570988463360, 49), (2, 12807523547, 1484494186704240, 49), (2, 342075097, 39463735579200, 61), (2, 20182430723, 2329018128099120, 61), (2, 353670863, 40779193431840, 63), (2, 1316009281223, 151780157953308480, 63)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 sk_nil))))))))) 3 5797883 657728926320 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5797883 657728926320 65 NB (by decide +kernel) rfl (by decide)))

private theorem near157 : Good 3 4876019603 553807755961440 31 NB :=
  (chkN_sound [] sk_nil 3 4876019603 553807755961440 31 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 13690801033 1583460465817856 49 NB :=
  (chkN_sound [] sk_nil 2 13690801033 1583460465817856 49 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 365666483 42094651284480 61 NB :=
  (chkN_sound [] sk_nil 2 365666483 42094651284480 61 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 21574322497 2484286003305728 61 NB :=
  (chkN_sound [] sk_nil 2 21574322497 2484286003305728 61 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 1272885027323 146573575772559360 61 NB :=
  (chkN_sound [] sk_nil 2 1272885027323 146573575772559360 61 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 415248379 47707271455744 69 NB :=
  (chkN_sound [] sk_nil 2 415248379 47707271455744 69 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 1864049973331 214205648836290560 69 NB :=
  (chkN_sound [] sk_nil 2 1864049973331 214205648836290560 69 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 3 6197737 701577521408 33 NB :=
  (chkN_sound [(2, 13690801033, 1583460465817856, 49), (2, 365666483, 42094651284480, 61), (2, 21574322497, 2484286003305728, 61), (2, 1272885027323, 146573575772559360, 61), (2, 415248379, 47707271455744, 69), (2, 1864049973331, 214205648836290560, 69)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 sk_nil)))))) 3 6197737 701577521408 33 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 3 192129847 21770827461192 33 NB :=
  (chkN_sound [] sk_nil 3 192129847 21770827461192 33 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 3 369665023 41502695250792 45 NB :=
  (chkN_sound [] sk_nil 3 369665023 41502695250792 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 4 199927 21924297544 17 NB :=
  (good_split (chkN_sound [(3, 3398759, 394637355792, 19), (3, 57778903, 6730759346008, 19), (3, 982241351, 114444833179680, 19), (3, 3798613, 438485950880, 21), (3, 72173647, 8353157364264, 21), (3, 1371299293, 158731914218560, 21), (3, 5797883, 657728926320, 31), (3, 4876019603, 553807755961440, 31), (3, 6197737, 701577521408, 33), (3, 192129847, 21770827461192, 33)] (sk_cons near104 (sk_cons near117 (sk_cons near121 (sk_cons near133 (sk_cons near137 (sk_cons near146 (sk_cons near156 (sk_cons near157 (sk_cons near164 (sk_cons near165 sk_nil)))))))))) 4 199927 21924297544 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 369665023, 41502695250792, 45)] (sk_cons near166 sk_nil) 4 199927 21924297544 33 NB (by decide +kernel) rfl (by decide)))

private theorem near168 : Good 2 45376831409 5335511335361280 81 NB :=
  (chkN_sound [] sk_nil 2 45376831409 5335511335361280 81 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 72947564417 8536818136578048 129 NB :=
  (chkN_sound [] sk_nil 2 72947564417 8536818136578048 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 3 574390271 66693891692016 19 NB :=
  (good_split (chkN_sound [(2, 45376831409, 5335511335361280, 81), (2, 72947564417, 8536818136578048, 129)] (sk_cons near168 (sk_cons near169 sk_nil)) 3 574390271 66693891692016 19 131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 574390271 66693891692016 131 NB (by decide +kernel) rfl (by decide)))

private theorem near171 : Good 2 30172383059 3557007556907520 49 NB :=
  (chkN_sound [] sk_nil 2 30172383059 3557007556907520 49 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 46863488581 5483719983565760 75 NB :=
  (chkN_sound [] sk_nil 2 46863488581 5483719983565760 75 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 50715282163 5928345928179200 81 NB :=
  (chkN_sound [] sk_nil 2 50715282163 5928345928179200 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 3 641965597 74104324102240 21 NB :=
  (good_split (chkN_sound [(2, 30172383059, 3557007556907520, 49), (2, 46863488581, 5483719983565760, 75), (2, 50715282163, 5928345928179200, 81)] (sk_cons near171 (sk_cons near172 (sk_cons near173 sk_nil))) 3 641965597 74104324102240 21 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 641965597 74104324102240 89 NB (by decide +kernel) rfl (by decide)))

private theorem near175 : Good 3 979842227 111156486153360 31 NB :=
  (chkN_sound [] sk_nil 3 979842227 111156486153360 31 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 1047417553 118566918563584 33 NB :=
  (chkN_sound [] sk_nil 3 1047417553 118566918563584 33 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 1250143531 140798215794256 39 NB :=
  (chkN_sound [] sk_nil 3 1250143531 140798215794256 39 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 62473388887 7013974276277016 45 NB :=
  (chkN_sound [] sk_nil 3 62473388887 7013974276277016 45 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 1588020161 177850377845376 49 NB :=
  (chkN_sound [] sk_nil 3 1588020161 177850377845376 49 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 74636947567 8362672974937784 49 NB :=
  (chkN_sound [] sk_nil 3 74636947567 8362672974937784 49 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 4 33787663 3705216205112 17 NB :=
  (chkN_sound [(3, 574390271, 66693891692016, 19), (3, 641965597, 74104324102240, 21), (3, 979842227, 111156486153360, 31), (3, 1047417553, 118566918563584, 33), (3, 1250143531, 140798215794256, 39), (3, 62473388887, 7013974276277016, 45), (3, 1588020161, 177850377845376, 49), (3, 74636947567, 8362672974937784, 49)] (sk_cons near170 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil)))))))) 4 33787663 3705216205112 17 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 4 5710115047 626181548584104 17 NB :=
  (chkN_sound [] sk_nil 4 5710115047 626181548584104 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 2 431531191 50940424039968 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 431531191 50940424039968 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431531191 50940424039968 1763 2973 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431531191 50940424039968 2973 3973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 431531191 50940424039968 3973 NB (by decide +kernel) rfl (by decide)))))

private theorem near184 : Good 2 11038573 1300858187904 45 NB :=
  (chkN_sound [] sk_nil 2 11038573 1300858187904 45 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 20410321477 2406587647622400 45 NB :=
  (chkN_sound [] sk_nil 2 20410321477 2406587647622400 45 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 77209170493 9026773225701120 69 NB :=
  (chkN_sound [] sk_nil 2 77209170493 9026773225701120 69 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 1294080151 151165634426208 73 NB :=
  (chkN_sound [] sk_nil 2 1294080151 151165634426208 73 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 18739903 2187806952384 75 NB :=
  (chkN_sound [] sk_nil 2 18739903 2187806952384 75 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 20280169 2365196705280 81 NB :=
  (chkN_sound [] sk_nil 2 20280169 2365196705280 81 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 126568534729 14763557834357760 81 NB :=
  (chkN_sound [] sk_nil 2 126568534729 14763557834357760 81 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 1768482079 206156457823968 85 NB :=
  (chkN_sound [] sk_nil 2 1768482079 206156457823968 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near192 : Good 3 256711 29564958816 33 NB :=
  (good_split (chkN_sound [(2, 431531191, 50940424039968, 43), (2, 11038573, 1300858187904, 45), (2, 20410321477, 2406587647622400, 45), (2, 77209170493, 9026773225701120, 69), (2, 1294080151, 151165634426208, 73), (2, 18739903, 2187806952384, 75), (2, 20280169, 2365196705280, 81), (2, 126568534729, 14763557834357760, 81), (2, 1768482079, 206156457823968, 85)] (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 sk_nil))))))))) 3 256711 29564958816 33 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 256711 29564958816 89 NB (by decide +kernel) rfl (by decide)))

private theorem near193 : Good 2 92152880911 10719293205520080 69 NB :=
  (chkN_sound [] sk_nil 2 92152880911 10719293205520080 69 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 1544547277 179509190881122 73 NB :=
  (chkN_sound [] sk_nil 2 1544547277 179509190881122 73 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 24205363 2808671087520 81 NB :=
  (chkN_sound [] sk_nil 2 24205363 2808671087520 81 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 151065670483 17531724928299840 81 NB :=
  (chkN_sound [] sk_nil 2 151065670483 17531724928299840 81 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 2110768933 244810793665962 85 NB :=
  (chkN_sound [] sk_nil 2 2110768933 244810793665962 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 306397 35108388594 39 NB :=
  (good_split (chkN_sound [(2, 92152880911, 10719293205520080, 69), (2, 1544547277, 179509190881122, 73), (2, 24205363, 2808671087520, 81), (2, 151065670483, 17531724928299840, 81), (2, 2110768933, 244810793665962, 85)] (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 sk_nil))))) 3 306397 35108388594 39 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306397 35108388594 95 NB (by decide +kernel) rfl (by decide)))

private theorem near199 : Good 3 419457493 48098492373780 39 NB :=
  (chkN_sound [] sk_nil 3 419457493 48098492373780 39 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 15519927241 1779645141734823 39 NB :=
  (chkN_sound [] sk_nil 3 15519927241 1779645141734823 39 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 3 13920361 1591888251249 43 NB :=
  (chkN_sound [] sk_nil 3 13920361 1591888251249 43 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 23400126841 2676002954358015 43 NB :=
  (chkN_sound [] sk_nil 3 23400126841 2676002954358015 43 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 3 356083 40651818372 45 NB :=
  (chkN_sound [] sk_nil 3 356083 40651818372 45 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 3 658397467 75205863988200 45 NB :=
  (chkN_sound [] sk_nil 3 658397467 75205863988200 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 3 18292729 2085253501491 49 NB :=
  (chkN_sound [] sk_nil 3 18292729 2085253501491 49 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 3 40408638361 4606369332231843 49 NB :=
  (chkN_sound [] sk_nil 3 40408638361 4606369332231843 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 4 8281 923904963 17 NB :=
  (good_split (chkN_sound [(3, 256711, 29564958816, 33), (3, 306397, 35108388594, 39), (3, 419457493, 48098492373780, 39), (3, 15519927241, 1779645141734823, 39), (3, 13920361, 1591888251249, 43), (3, 23400126841, 2676002954358015, 43), (3, 356083, 40651818372, 45), (3, 658397467, 75205863988200, 45), (3, 18292729, 2085253501491, 49), (3, 40408638361, 4606369332231843, 49)] (sk_cons near192 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))))))) 4 8281 923904963 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8281 923904963 49 NB (by decide +kernel) rfl (by decide)))

private theorem near208 : Good 2 204589897421 23961147001953390 73 NB :=
  (chkN_sound [] sk_nil 2 204589897421 23961147001953390 73 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 2962718213 346787576402220 75 NB :=
  (chkN_sound [] sk_nil 2 2962718213 346787576402220 75 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 3206229299 374905488002400 81 NB :=
  (chkN_sound [] sk_nil 2 3206229299 374905488002400 81 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 279591311909 32677699598009190 85 NB :=
  (chkN_sound [] sk_nil 2 279591311909 32677699598009190 85 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 321475218701 37542098304840330 91 NB :=
  (chkN_sound [] sk_nil 2 321475218701 37542098304840330 91 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 4423784729 515495046003300 111 NB :=
  (chkN_sound [] sk_nil 2 4423784729 515495046003300 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 3 40585181 4686318600030 31 NB :=
  (good_split (chkN_sound [(2, 204589897421, 23961147001953390, 73), (2, 2962718213, 346787576402220, 75), (2, 3206229299, 374905488002400, 81), (2, 279591311909, 32677699598009190, 85), (2, 321475218701, 37542098304840330, 91), (2, 4423784729, 515495046003300, 111)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 sk_nil)))))) 3 40585181 4686318600030 31 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40585181 4686318600030 127 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 1865518837 219944552961408 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1865518837 219944552961408 45 1141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1865518837 219944552961408 1141 NB (by decide +kernel) rfl (by decide)))

private theorem near216 : Good 2 2559665381 299924390401920 61 NB :=
  (chkN_sound [] sk_nil 2 2559665381 299924390401920 61 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 151020257479 17700537773553312 61 NB :=
  (chkN_sound [] sk_nil 2 151020257479 17700537773553312 61 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 2906738653 339914309122176 69 NB :=
  (chkN_sound [] sk_nil 2 2906738653 339914309122176 69 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 218699545519 25558556802083616 73 NB :=
  (chkN_sound [] sk_nil 2 218699545519 25558556802083616 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 3 43384159 4998739840032 33 NB :=
  (good_split (chkN_sound [(2, 1865518837, 219944552961408, 45), (2, 2559665381, 299924390401920, 61), (2, 151020257479, 17700537773553312, 61), (2, 2906738653, 339914309122176, 69), (2, 218699545519, 25558556802083616, 73)] (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 sk_nil))))) 3 43384159 4998739840032 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 43384159 4998739840032 73 NB (by decide +kernel) rfl (by decide)))

private theorem near221 : Good 3 1344908929 155117145660993 33 NB :=
  (chkN_sound [] sk_nil 3 1344908929 155117145660993 33 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 2433711371 284928170881824 49 NB :=
  (chkN_sound [] sk_nil 2 2433711371 284928170881824 49 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 3055084487 356160213602280 61 NB :=
  (chkN_sound [] sk_nil 2 3055084487 356160213602280 61 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 180249984733 21019388606094558 61 NB :=
  (chkN_sound [] sk_nil 2 180249984733 21019388606094558 61 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 3158646673 368032220722356 63 NB :=
  (chkN_sound [] sk_nil 2 3158646673 368032220722356 63 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 3469333231 403648242082584 69 NB :=
  (chkN_sound [] sk_nil 2 3469333231 403648242082584 69 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 275941444597 32072227234885314 75 NB :=
  (chkN_sound [] sk_nil 2 275941444597 32072227234885314 75 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 4090706347 474880284803040 81 NB :=
  (chkN_sound [] sk_nil 2 4090706347 474880284803040 81 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 356719949677 41391752824144974 85 NB :=
  (chkN_sound [] sk_nil 2 356719949677 41391752824144974 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 3 51781093 5936003560038 39 NB :=
  (good_split (chkN_sound [(2, 2433711371, 284928170881824, 49), (2, 3055084487, 356160213602280, 61), (2, 180249984733, 21019388606094558, 61), (2, 3158646673, 368032220722356, 63), (2, 3469333231, 403648242082584, 69), (2, 275941444597, 32072227234885314, 75), (2, 4090706347, 474880284803040, 81), (2, 356719949677, 41391752824144974, 85)] (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))))) 3 51781093 5936003560038 39 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51781093 5936003560038 89 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 3 2352541009 269150898261723 43 NB :=
  (chkN_sound [] sk_nil 3 2352541009 269150898261723 43 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 3 60178027 6873267280044 45 NB :=
  (chkN_sound [] sk_nil 3 60178027 6873267280044 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 4 1399489 156210620001 17 NB :=
  (chkN_sound [(3, 40585181, 4686318600030, 31), (3, 43384159, 4998739840032, 33), (3, 1344908929, 155117145660993, 33), (3, 51781093, 5936003560038, 39), (3, 2352541009, 269150898261723, 43), (3, 60178027, 6873267280044, 45)] (sk_cons near214 (sk_cons near220 (sk_cons near221 (sk_cons near230 (sk_cons near231 (sk_cons near232 sk_nil)))))) 4 1399489 156210620001 17 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 3 7331922871 844789294765536 33 NB :=
  (chkN_sound [] sk_nil 3 7331922871 844789294765536 33 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 3 8751004717 1003187287534074 39 NB :=
  (chkN_sound [] sk_nil 3 8751004717 1003187287534074 39 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 3 13954304819 1583979927685380 61 NB :=
  (chkN_sound [] sk_nil 3 13954304819 1583979927685380 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near237 : Good 4 236513641 26399665461423 17 NB :=
  (good_split (chkN_sound [(3, 7331922871, 844789294765536, 33), (3, 8751004717, 1003187287534074, 39), (3, 13954304819, 1583979927685380, 61)] (sk_cons near234 (sk_cons near235 (sk_cons near236 sk_nil))) 4 236513641 26399665461423 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 236513641 26399665461423 63 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 2 364554463 43050729504000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 364554463 43050729504000 333 2053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 43050729504000 2053 3773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 43050729504000 3773 5493 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 364554463 43050729504000 5493 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 2 382176431 45125463456000 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 382176431 45125463456000 349 2069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 45125463456000 2069 3789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 45125463456000 3789 5373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 45125463456000 5373 6339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 382176431 45125463456000 6339 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 2 388784669 45903488688000 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 388784669 45903488688000 355 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 45903488688000 2075 3795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 45903488688000 3795 4915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 45903488688000 4915 5879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 388784669 45903488688000 5879 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 2 397595653 46940855664000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 397595653 46940855664000 363 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 46940855664000 2083 3491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 46940855664000 3491 4245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 46940855664000 4245 5001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 46940855664000 5001 5751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 46940855664000 5751 6511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 397595653 46940855664000 6511 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 2 404203891 47718880896000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 404203891 47718880896000 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 47718880896000 2089 3281 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 47718880896000 3281 4021 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 47718880896000 4021 4791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 47718880896000 4791 5529 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 404203891 47718880896000 5529 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 2 410812129 48496906128000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 410812129 48496906128000 375 2095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 48496906128000 2095 3105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 48496906128000 3105 3889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 48496906128000 3889 4661 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 410812129 48496906128000 4661 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 2 421825859 49793614848000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 421825859 49793614848000 385 2105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 421825859 49793614848000 2105 3105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 421825859 49793614848000 3105 4081 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 421825859 49793614848000 4081 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 2 437245081 51609007056000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 437245081 51609007056000 399 1935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 437245081 51609007056000 1935 2709 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 437245081 51609007056000 2709 3445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 437245081 51609007056000 3445 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near246 : Good 2 441650573 52127690544000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 441650573 52127690544000 403 1943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 441650573 52127690544000 1943 2943 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 441650573 52127690544000 2943 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 2 450461557 53165057520000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 450461557 53165057520000 411 1819 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 450461557 53165057520000 1819 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 450461557 53165057520000 2583 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 2 463678033 54721107984000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 463678033 54721107984000 423 1719 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 463678033 54721107984000 1719 2469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 463678033 54721107984000 2469 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 2 483502747 57055183680000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 483502747 57055183680000 441 1623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 483502747 57055183680000 1623 2379 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 483502747 57055183680000 2379 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 2 487908239 57573867168000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 487908239 57573867168000 445 1745 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 487908239 57573867168000 1745 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 2 503327461 59389259376000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 503327461 59389259376000 459 1579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 503327461 59389259376000 1579 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 2 509935699 60167284608000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 509935699 60167284608000 465 1561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 509935699 60167284608000 1561 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near253 : Good 2 527557667 62242018560000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 527557667 62242018560000 481 1673 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 527557667 62242018560000 1673 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near254 : Good 2 536368651 63279385536000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 536368651 63279385536000 489 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 536368651 63279385536000 1503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near255 : Good 2 540774143 63798069024000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 540774143 63798069024000 493 1649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 540774143 63798069024000 1649 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 2 549585127 64835436000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 549585127 64835436000000 501 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 549585127 64835436000000 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near257 : Good 2 560598857 66132144720000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 560598857 66132144720000 511 1671 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 560598857 66132144720000 1671 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 2 576018079 67947536928000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 576018079 67947536928000 525 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 576018079 67947536928000 1465 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 2 580423571 68466220416000 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 580423571 68466220416000 529 1671 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 580423571 68466220416000 1671 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 2 595842793 70281612624000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 595842793 70281612624000 543 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 595842793 70281612624000 1449 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 2 602451031 71059637856000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 602451031 71059637856000 549 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 602451031 71059637856000 1453 NB (by decide +kernel) rfl (by decide)))

private theorem near262 : Good 2 606856523 71578321344000 553 NB :=
  (chkN_sound [] sk_nil 2 606856523 71578321344000 553 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 620072999 73134371808000 565 NB :=
  (chkN_sound [] sk_nil 2 620072999 73134371808000 565 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 2 635492221 74949764016000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 635492221 74949764016000 579 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 635492221 74949764016000 1461 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 2 648708697 76505814480000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 648708697 76505814480000 591 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 648708697 76505814480000 1453 NB (by decide +kernel) rfl (by decide)))

private theorem near266 : Good 2 659722427 77802523200000 601 NB :=
  (chkN_sound [] sk_nil 2 659722427 77802523200000 601 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 675141649 79617915408000 615 NB :=
  (chkN_sound [] sk_nil 2 675141649 79617915408000 615 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 679547141 80136598896000 619 NB :=
  (chkN_sound [] sk_nil 2 679547141 80136598896000 619 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 681749887 80395940640000 621 NB :=
  (chkN_sound [] sk_nil 2 681749887 80395940640000 621 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 694966363 81951991104000 633 NB :=
  (chkN_sound [] sk_nil 2 694966363 81951991104000 633 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 705980093 83248699824000 643 NB :=
  (chkN_sound [] sk_nil 2 705980093 83248699824000 643 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 719196569 84804750288000 655 NB :=
  (chkN_sound [] sk_nil 2 719196569 84804750288000 655 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 725804807 85582775520000 661 NB :=
  (chkN_sound [] sk_nil 2 725804807 85582775520000 661 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 728007553 85842117264000 663 NB :=
  (chkN_sound [] sk_nil 2 728007553 85842117264000 663 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 741224029 87398167728000 675 NB :=
  (chkN_sound [] sk_nil 2 741224029 87398167728000 675 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 745629521 87916851216000 679 NB :=
  (chkN_sound [] sk_nil 2 745629521 87916851216000 679 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 761048743 89732243424000 693 NB :=
  (chkN_sound [] sk_nil 2 761048743 89732243424000 693 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 767656981 90510268656000 699 NB :=
  (chkN_sound [] sk_nil 2 767656981 90510268656000 699 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 774265219 91288293888000 705 NB :=
  (chkN_sound [] sk_nil 2 774265219 91288293888000 705 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 780873457 92066319120000 711 NB :=
  (chkN_sound [] sk_nil 2 780873457 92066319120000 711 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 807306409 95178420048000 735 NB :=
  (chkN_sound [] sk_nil 2 807306409 95178420048000 735 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 813914647 95956445280000 741 NB :=
  (chkN_sound [] sk_nil 2 813914647 95956445280000 741 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 827131123 97512495744000 753 NB :=
  (chkN_sound [] sk_nil 2 827131123 97512495744000 753 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 833739361 98290520976000 759 NB :=
  (chkN_sound [] sk_nil 2 833739361 98290520976000 759 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 838144853 98809204464000 763 NB :=
  (chkN_sound [] sk_nil 2 838144853 98809204464000 763 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 866780551 102180647136000 789 NB :=
  (chkN_sound [] sk_nil 2 866780551 102180647136000 789 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 879997027 103736697600000 801 NB :=
  (chkN_sound [] sk_nil 2 879997027 103736697600000 801 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 913038217 107626823760000 831 NB :=
  (chkN_sound [] sk_nil 2 913038217 107626823760000 831 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 926254693 109182874224000 843 NB :=
  (chkN_sound [] sk_nil 2 926254693 109182874224000 843 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 946079407 111516949920000 861 NB :=
  (chkN_sound [] sk_nil 2 946079407 111516949920000 861 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 965904121 113851025616000 879 NB :=
  (chkN_sound [] sk_nil 2 965904121 113851025616000 879 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 976917851 115147734336000 889 NB :=
  (chkN_sound [] sk_nil 2 976917851 115147734336000 889 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 983526089 115925759568000 895 NB :=
  (chkN_sound [] sk_nil 2 983526089 115925759568000 895 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 992337073 116963126544000 903 NB :=
  (chkN_sound [] sk_nil 2 992337073 116963126544000 903 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 998945311 117741151776000 909 NB :=
  (chkN_sound [] sk_nil 2 998945311 117741151776000 909 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 1012161787 119297202240000 921 NB :=
  (chkN_sound [] sk_nil 2 1012161787 119297202240000 921 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 1023175517 120593910960000 931 NB :=
  (chkN_sound [] sk_nil 2 1023175517 120593910960000 931 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 3 1101373 129670872000 21 NB :=
  (good_split (chkN_sound [(2, 364554463, 43050729504000, 333), (2, 382176431, 45125463456000, 349), (2, 388784669, 45903488688000, 355), (2, 397595653, 46940855664000, 363), (2, 404203891, 47718880896000, 369), (2, 410812129, 48496906128000, 375), (2, 421825859, 49793614848000, 385), (2, 437245081, 51609007056000, 399), (2, 441650573, 52127690544000, 403), (2, 450461557, 53165057520000, 411)] (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 sk_nil)))))))))) 3 1101373 129670872000 21 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 463678033, 54721107984000, 423), (2, 483502747, 57055183680000, 441), (2, 487908239, 57573867168000, 445), (2, 503327461, 59389259376000, 459), (2, 509935699, 60167284608000, 465), (2, 527557667, 62242018560000, 481), (2, 536368651, 63279385536000, 489), (2, 540774143, 63798069024000, 493), (2, 549585127, 64835436000000, 501), (2, 560598857, 66132144720000, 511)] (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))))) 3 1101373 129670872000 411 511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 576018079, 67947536928000, 525), (2, 580423571, 68466220416000, 529), (2, 595842793, 70281612624000, 543), (2, 602451031, 71059637856000, 549), (2, 606856523, 71578321344000, 553), (2, 620072999, 73134371808000, 565), (2, 635492221, 74949764016000, 579), (2, 648708697, 76505814480000, 591), (2, 659722427, 77802523200000, 601), (2, 675141649, 79617915408000, 615)] (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil)))))))))) 3 1101373 129670872000 511 615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 679547141, 80136598896000, 619), (2, 681749887, 80395940640000, 621), (2, 694966363, 81951991104000, 633), (2, 705980093, 83248699824000, 643), (2, 719196569, 84804750288000, 655), (2, 725804807, 85582775520000, 661), (2, 728007553, 85842117264000, 663), (2, 741224029, 87398167728000, 675), (2, 745629521, 87916851216000, 679), (2, 761048743, 89732243424000, 693)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil)))))))))) 3 1101373 129670872000 615 693 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 767656981, 90510268656000, 699), (2, 774265219, 91288293888000, 705), (2, 780873457, 92066319120000, 711), (2, 807306409, 95178420048000, 735), (2, 813914647, 95956445280000, 741), (2, 827131123, 97512495744000, 753), (2, 833739361, 98290520976000, 759), (2, 838144853, 98809204464000, 763), (2, 866780551, 102180647136000, 789), (2, 879997027, 103736697600000, 801)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 sk_nil)))))))))) 3 1101373 129670872000 693 801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 913038217, 107626823760000, 831), (2, 926254693, 109182874224000, 843), (2, 946079407, 111516949920000, 861), (2, 965904121, 113851025616000, 879), (2, 976917851, 115147734336000, 889), (2, 983526089, 115925759568000, 895), (2, 992337073, 116963126544000, 903), (2, 998945311, 117741151776000, 909), (2, 1012161787, 119297202240000, 921), (2, 1023175517, 120593910960000, 931)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))))))))) 3 1101373 129670872000 801 931 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1101373 129670872000 931 NB (by decide +kernel) rfl (by decide))))))))

private theorem near299 : Good 3 20926087 2470230111600 21 NB :=
  (chkN_sound [] sk_nil 3 20926087 2470230111600 21 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 8474137763 994510752804000 73 NB :=
  (chkN_sound [] sk_nil 2 8474137763 994510752804000 73 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 122716139 14393466792000 75 NB :=
  (chkN_sound [] sk_nil 2 122716139 14393466792000 75 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 132802397 15560504640000 81 NB :=
  (chkN_sound [] sk_nil 2 132802397 15560504640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 11580705227 1356292485684000 85 NB :=
  (chkN_sound [] sk_nil 2 11580705227 1356292485684000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 1681043 194506308000 31 NB :=
  (good_split (chkN_sound [(2, 8474137763, 994510752804000, 73), (2, 122716139, 14393466792000, 75), (2, 132802397, 15560504640000, 81), (2, 11580705227, 1356292485684000, 85)] (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 sk_nil)))) 3 1681043 194506308000 31 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1681043 194506308000 97 NB (by decide +kernel) rfl (by decide)))

private theorem near305 : Good 3 1413757163 163774311336000 31 NB :=
  (chkN_sound [] sk_nil 3 1413757163 163774311336000 31 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 84457919 9958722969600 49 NB :=
  (chkN_sound [] sk_nil 2 84457919 9958722969600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 2 3969522193 468267452966400 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 3969522193 468267452966400 49 1291 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3969522193 468267452966400 1291 NB (by decide +kernel) rfl (by decide)))

private theorem near308 : Good 2 120397459 14108190873600 69 NB :=
  (chkN_sound [] sk_nil 2 120397459 14108190873600 69 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 9058561057 1060811469657600 73 NB :=
  (chkN_sound [] sk_nil 2 9058561057 1060811469657600 73 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 131179321 15353031244800 75 NB :=
  (chkN_sound [] sk_nil 2 131179321 15353031244800 75 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 9576090433 1120978754265600 75 NB :=
  (chkN_sound [] sk_nil 2 9576090433 1120978754265600 75 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 141961183 16597871616000 81 NB :=
  (chkN_sound [] sk_nil 2 141961183 16597871616000 81 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 12379374553 1446711984729600 85 NB :=
  (chkN_sound [] sk_nil 2 12379374553 1446711984729600 85 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 14233854817 1662069368947200 91 NB :=
  (chkN_sound [] sk_nil 2 14233854817 1662069368947200 91 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 16907756593 1972449568166400 99 NB :=
  (chkN_sound [] sk_nil 2 16907756593 1972449568166400 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near316 : Good 3 1796977 207473395200 33 NB :=
  (good_split (chkN_sound [(2, 84457919, 9958722969600, 49), (2, 3969522193, 468267452966400, 49), (2, 120397459, 14108190873600, 69), (2, 9058561057, 1060811469657600, 73), (2, 131179321, 15353031244800, 75), (2, 9576090433, 1120978754265600, 75), (2, 141961183, 16597871616000, 81), (2, 12379374553, 1446711984729600, 85), (2, 14233854817, 1662069368947200, 91), (2, 16907756593, 1972449568166400, 99)] (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 sk_nil)))))))))) 3 1796977 207473395200 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1796977 207473395200 99 NB (by decide +kernel) rfl (by decide)))

private theorem near317 : Good 2 4400796673 515052703584000 81 NB :=
  (chkN_sound [] sk_nil 2 4400796673 515052703584000 81 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 383760611143 44893281276140400 85 NB :=
  (chkN_sound [] sk_nil 2 383760611143 44893281276140400 85 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 441249499327 51576090105142800 91 NB :=
  (chkN_sound [] sk_nil 2 441249499327 51576090105142800 91 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 568259833687 66332350062824400 103 NB :=
  (chkN_sound [] sk_nil 2 568259833687 66332350062824400 103 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 6071985283 708197467428000 111 NB :=
  (chkN_sound [] sk_nil 2 6071985283 708197467428000 111 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 3 55706287 6438158794800 33 NB :=
  (chkN_sound [(2, 4400796673, 515052703584000, 81), (2, 383760611143, 44893281276140400, 85), (2, 441249499327, 51576090105142800, 91), (2, 568259833687, 66332350062824400, 103), (2, 6071985283, 708197467428000, 111)] (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 sk_nil))))) 3 55706287 6438158794800 33 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 3605373499 424503533666400 43 NB :=
  (chkN_sound [] sk_nil 2 3605373499 424503533666400 43 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 92225497 10840484899200 45 NB :=
  (chkN_sound [] sk_nil 2 92225497 10840484899200 45 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 7465975699 872412659728800 61 NB :=
  (chkN_sound [] sk_nil 2 7465975699 872412659728800 61 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 143700193 16753476662400 69 NB :=
  (chkN_sound [] sk_nil 2 143700193 16753476662400 69 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 645070166377 75223110214176000 69 NB :=
  (chkN_sound [] sk_nil 2 645070166377 75223110214176000 69 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 10811830939 1259713620218400 73 NB :=
  (chkN_sound [] sk_nil 2 10811830939 1259713620218400 73 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 11429527291 1331162270690400 75 NB :=
  (chkN_sound [] sk_nil 2 11429527291 1331162270690400 75 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 169437541 19709972544000 81 NB :=
  (chkN_sound [] sk_nil 2 169437541 19709972544000 81 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 14775382531 1717970481866400 85 NB :=
  (chkN_sound [] sk_nil 2 14775382531 1717970481866400 85 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 16988794459 1973707375624800 91 NB :=
  (chkN_sound [] sk_nil 2 16988794459 1973707375624800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 3 2144779 246374656800 39 NB :=
  (good_split (chkN_sound [(2, 3605373499, 424503533666400, 43), (2, 92225497, 10840484899200, 45), (2, 7465975699, 872412659728800, 61), (2, 143700193, 16753476662400, 69), (2, 645070166377, 75223110214176000, 69), (2, 10811830939, 1259713620218400, 73), (2, 11429527291, 1331162270690400, 75), (2, 169437541, 19709972544000, 81), (2, 14775382531, 1717970481866400, 85), (2, 16988794459, 1973707375624800, 91)] (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 sk_nil)))))))))) 3 2144779 246374656800 39 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2144779 246374656800 91 NB (by decide +kernel) rfl (by decide)))

private theorem near334 : Good 3 2936202451 337533279816000 39 NB :=
  (chkN_sound [] sk_nil 3 2936202451 337533279816000 39 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 5749109093 670268737368000 61 NB :=
  (chkN_sound [] sk_nil 2 5749109093 670268737368000 61 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 339197436487 39557026650334800 61 NB :=
  (chkN_sound [] sk_nil 2 339197436487 39557026650334800 61 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 6528649309 759637902350400 69 NB :=
  (chkN_sound [] sk_nil 2 6528649309 759637902350400 69 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 7113304471 826664776087200 75 NB :=
  (chkN_sound [] sk_nil 2 7113304471 826664776087200 75 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 519271226383 60357699799988400 75 NB :=
  (chkN_sound [] sk_nil 2 519271226383 60357699799988400 75 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 7697959633 893691649824000 81 NB :=
  (chkN_sound [] sk_nil 2 7697959633 893691649824000 81 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 671281568503 77896398427784400 85 NB :=
  (chkN_sound [] sk_nil 2 671281568503 77896398427784400 85 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 771842256367 89492047584250800 91 NB :=
  (chkN_sound [] sk_nil 2 771842256367 89492047584250800 91 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 97442527 11171145622800 43 NB :=
  (chkN_sound [(2, 5749109093, 670268737368000, 61), (2, 339197436487, 39557026650334800, 61), (2, 6528649309, 759637902350400, 69), (2, 7113304471, 826664776087200, 75), (2, 519271226383, 60357699799988400, 75), (2, 7697959633, 893691649824000, 81), (2, 671281568503, 77896398427784400, 85), (2, 771842256367, 89492047584250800, 91)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 sk_nil)))))))) 3 97442527 11171145622800 43 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 12565100821 1458615770779200 73 NB :=
  (chkN_sound [] sk_nil 2 12565100821 1458615770779200 73 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 181958413 21110417961600 75 NB :=
  (chkN_sound [] sk_nil 2 181958413 21110417961600 75 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 196913899 22822073472000 81 NB :=
  (chkN_sound [] sk_nil 2 196913899 22822073472000 81 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 17171390509 1989228979003200 85 NB :=
  (chkN_sound [] sk_nil 2 17171390509 1989228979003200 85 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 19743734101 2285345382302400 91 NB :=
  (chkN_sound [] sk_nil 2 19743734101 2285345382302400 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 3 2492581 285275918400 45 NB :=
  (good_split (chkN_sound [(2, 12565100821, 1458615770779200, 73), (2, 181958413, 21110417961600, 75), (2, 196913899, 22822073472000, 81), (2, 17171390509, 1989228979003200, 85), (2, 19743734101, 2285345382302400, 91)] (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 sk_nil))))) 3 2492581 285275918400 45 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2492581 285275918400 91 NB (by decide +kernel) rfl (by decide)))

private theorem near350 : Good 3 107180983 12273348034800 45 NB :=
  (chkN_sound [] sk_nil 3 107180983 12273348034800 45 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 3 3420053 389012616000 61 NB :=
  (chkN_sound [] sk_nil 3 3420053 389012616000 61 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 3 201783127 22958227887600 61 NB :=
  (chkN_sound [] sk_nil 3 201783127 22958227887600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near353 : Good 4 57967 6483543600 17 NB :=
  (good_split (chkN_sound [(3, 1101373, 129670872000, 21), (3, 20926087, 2470230111600, 21), (3, 1681043, 194506308000, 31), (3, 1413757163, 163774311336000, 31), (3, 1796977, 207473395200, 33), (3, 55706287, 6438158794800, 33), (3, 2144779, 246374656800, 39), (3, 2936202451, 337533279816000, 39), (3, 97442527, 11171145622800, 43), (3, 2492581, 285275918400, 45), (3, 107180983, 12273348034800, 45)] (sk_cons near298 (sk_cons near299 (sk_cons near304 (sk_cons near305 (sk_cons near316 (sk_cons near322 (sk_cons near333 (sk_cons near334 (sk_cons near343 (sk_cons near349 (sk_cons near350 sk_nil))))))))))) 4 57967 6483543600 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 3420053, 389012616000, 61), (3, 201783127, 22958227887600, 61)] (sk_cons near351 (sk_cons near352 sk_nil)) 4 57967 6483543600 45 NB (by decide +kernel) rfl (by decide)))

private theorem near354 : Good 2 19034449889 2236278349488000 69 NB :=
  (chkN_sound [] sk_nil 2 19034449889 2236278349488000 69 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 1432129281947 168148400013708000 73 NB :=
  (chkN_sound [] sk_nil 2 1432129281947 168148400013708000 73 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 20739027491 2433597027384000 75 NB :=
  (chkN_sound [] sk_nil 2 20739027491 2433597027384000 75 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 1513949006843 177685469445348000 75 NB :=
  (chkN_sound [] sk_nil 2 1513949006843 177685469445348000 75 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 22443605093 2630915705280000 81 NB :=
  (chkN_sound [] sk_nil 2 22443605093 2630915705280000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 284096267 32886446316000 31 NB :=
  (good_split (chkN_sound [(2, 19034449889, 2236278349488000, 69), (2, 1432129281947, 168148400013708000, 73), (2, 20739027491, 2433597027384000, 75), (2, 1513949006843, 177685469445348000, 75), (2, 22443605093, 2630915705280000, 81)] (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil))))) 3 284096267 32886446316000 31 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 284096267 32886446316000 95 NB (by decide +kernel) rfl (by decide)))

private theorem near360 : Good 2 14273388311 1683786051379200 49 NB :=
  (chkN_sound [] sk_nil 2 14273388311 1683786051379200 49 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 22169305249 2595836829209600 75 NB :=
  (chkN_sound [] sk_nil 2 22169305249 2595836829209600 75 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 23991439927 2806310085632000 81 NB :=
  (chkN_sound [] sk_nil 2 23991439927 2806310085632000 81 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 27028331057 3157098846336000 91 NB :=
  (chkN_sound [] sk_nil 2 27028331057 3157098846336000 91 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 30672600413 3578045359180800 103 NB :=
  (chkN_sound [] sk_nil 2 30672600413 3578045359180800 103 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 33102113317 3858676367744000 111 NB :=
  (chkN_sound [] sk_nil 2 33102113317 3858676367744000 111 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 38568517351 4490096137011200 129 NB :=
  (chkN_sound [] sk_nil 2 38568517351 4490096137011200 129 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 39783273803 4630411641292800 133 NB :=
  (chkN_sound [] sk_nil 2 39783273803 4630411641292800 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 303689113 35078876070400 33 NB :=
  (good_split (chkN_sound [(2, 14273388311, 1683786051379200, 49), (2, 22169305249, 2595836829209600, 75), (2, 23991439927, 2806310085632000, 81), (2, 27028331057, 3157098846336000, 91), (2, 30672600413, 3578045359180800, 103), (2, 33102113317, 3858676367744000, 111), (2, 38568517351, 4490096137011200, 129), (2, 39783273803, 4630411641292800, 133)] (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))))))) 3 303689113 35078876070400 33 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 303689113 35078876070400 133 NB (by decide +kernel) rfl (by decide)))

private theorem near369 : Good 2 21385591409 2499369920016000 61 NB :=
  (chkN_sound [] sk_nil 2 21385591409 2499369920016000 61 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 22110526711 2582682250683200 63 NB :=
  (chkN_sound [] sk_nil 2 22110526711 2582682250683200 63 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 24285332617 2832619242684800 69 NB :=
  (chkN_sound [] sk_nil 2 24285332617 2832619242684800 69 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 25735203221 2999243904019200 73 NB :=
  (chkN_sound [] sk_nil 2 25735203221 2999243904019200 73 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 28634944429 3332493226688000 81 NB :=
  (chkN_sound [] sk_nil 2 28634944429 3332493226688000 81 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 32259620939 3749054880024000 91 NB :=
  (chkN_sound [] sk_nil 2 32259620939 3749054880024000 91 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 36609232751 4248928864027200 103 NB :=
  (chkN_sound [] sk_nil 2 36609232751 4248928864027200 103 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 3 362467651 41656165333600 39 NB :=
  (chkN_sound [(2, 21385591409, 2499369920016000, 61), (2, 22110526711, 2582682250683200, 63), (2, 24285332617, 2832619242684800, 69), (2, 25735203221, 2999243904019200, 73), (2, 28634944429, 3332493226688000, 81), (2, 32259620939, 3749054880024000, 91), (2, 36609232751, 4248928864027200, 103)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 sk_nil))))))) 3 362467651 41656165333600 39 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 3 16467787063 1888778233415600 43 NB :=
  (chkN_sound [] sk_nil 3 16467787063 1888778233415600 43 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 3 421246189 48233454596800 45 NB :=
  (chkN_sound [] sk_nil 3 421246189 48233454596800 45 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 3 18113586127 2075134762539600 45 NB :=
  (chkN_sound [] sk_nil 3 18113586127 2075134762539600 45 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 3 460431881 52618314105600 49 NB :=
  (chkN_sound [] sk_nil 3 460431881 52618314105600 49 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 3 21640298407 2474156977840400 49 NB :=
  (chkN_sound [] sk_nil 3 21640298407 2474156977840400 49 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 3 577988957 65772892632000 61 NB :=
  (chkN_sound [] sk_nil 3 577988957 65772892632000 61 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 3 34101348463 3881696880165200 61 NB :=
  (chkN_sound [] sk_nil 3 34101348463 3881696880165200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 4 9796423 1096214877200 17 NB :=
  (good_split (chkN_sound [(3, 284096267, 32886446316000, 31), (3, 303689113, 35078876070400, 33), (3, 362467651, 41656165333600, 39), (3, 16467787063, 1888778233415600, 43), (3, 421246189, 48233454596800, 45), (3, 18113586127, 2075134762539600, 45), (3, 460431881, 52618314105600, 49), (3, 21640298407, 2474156977840400, 49), (3, 577988957, 65772892632000, 61), (3, 34101348463, 3881696880165200, 61)] (sk_cons near359 (sk_cons near368 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil)))))))))) 4 9796423 1096214877200 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9796423 1096214877200 61 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 4 1655595487 185260810255600 17 NB :=
  (chkN_sound [] sk_nil 4 1655595487 185260810255600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 2 2875684903 339599585161320 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 2875684903 339599585161320 375 2095 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2875684903 339599585161320 2095 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near387 : Good 2 2952781013 348679787973120 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 2952781013 348679787973120 385 2105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2952781013 348679787973120 2105 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near388 : Good 2 3060715567 361392071909640 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 3060715567 361392071909640 399 2119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3060715567 361392071909640 2119 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 2 3091554011 365024153034360 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 3091554011 365024153034360 403 2123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3091554011 365024153034360 2123 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 2 3153230899 372288315283800 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 3153230899 372288315283800 411 2131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3153230899 372288315283800 2131 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 2 3245746231 383184558657960 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 3245746231 383184558657960 423 2143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3245746231 383184558657960 2143 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near392 : Good 2 3384519229 399528923719200 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 3384519229 399528923719200 441 2161 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3384519229 399528923719200 2161 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near393 : Good 2 3415357673 403161004843920 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 3415357673 403161004843920 445 2165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3415357673 403161004843920 2165 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 2 3523292227 415873288780440 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 3523292227 415873288780440 459 2023 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3523292227 415873288780440 2023 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 2 3569549893 421321410467520 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 3569549893 421321410467520 465 1969 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3569549893 421321410467520 1969 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 2 3692903669 435849734966400 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 3692903669 435849734966400 481 1925 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3692903669 435849734966400 1925 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 2 3754580557 443113897215840 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 3754580557 443113897215840 489 1791 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3754580557 443113897215840 1791 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 2 3785419001 446745978340560 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 3785419001 446745978340560 493 1875 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3785419001 446745978340560 1875 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 2 3847095889 454010140590000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 3847095889 454010140590000 501 1735 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3847095889 454010140590000 1735 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 2 3924191999 463090343401800 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 3924191999 463090343401800 511 1835 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3924191999 463090343401800 1835 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 2 4032126553 475802627338320 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 4032126553 475802627338320 525 1657 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4032126553 475802627338320 1657 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 2 4062964997 479434708463040 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 4062964997 479434708463040 529 1805 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4062964997 479434708463040 1805 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 2 4170899551 492146992399560 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 4170899551 492146992399560 543 1615 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4170899551 492146992399560 1615 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near404 : Good 2 4217157217 497595114086640 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217157217 497595114086640 549 1609 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217157217 497595114086640 1609 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 2 4247995661 501227195211360 553 NB :=
  (good_split (chkN_sound [] sk_nil 2 4247995661 501227195211360 553 1757 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4247995661 501227195211360 1757 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near406 : Good 2 4340510993 512123438585520 565 NB :=
  (good_split (chkN_sound [] sk_nil 2 4340510993 512123438585520 565 1733 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4340510993 512123438585520 1733 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 2 4448445547 524835722522040 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 4448445547 524835722522040 579 1581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4448445547 524835722522040 1581 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 2 4540960879 535731965896200 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 4540960879 535731965896200 591 1579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4540960879 535731965896200 1579 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 2 4618056989 544812168708000 601 NB :=
  (good_split (chkN_sound [] sk_nil 2 4618056989 544812168708000 601 1709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4618056989 544812168708000 1709 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 2 4725991543 557524452644520 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 4725991543 557524452644520 615 1531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4725991543 557524452644520 1531 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 2 4756829987 561156533769240 619 NB :=
  (good_split (chkN_sound [] sk_nil 2 4756829987 561156533769240 619 1713 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4756829987 561156533769240 1713 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 2 4772249209 562972574331600 621 NB :=
  (good_split (chkN_sound [] sk_nil 2 4772249209 562972574331600 621 1539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4772249209 562972574331600 1539 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 2 4864764541 573868817705760 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 4864764541 573868817705760 633 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4864764541 573868817705760 1519 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 2 4941860651 582949020517560 643 NB :=
  (good_split (chkN_sound [] sk_nil 2 4941860651 582949020517560 643 1703 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4941860651 582949020517560 1703 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 2 5034375983 593845263891720 655 NB :=
  (chkN_sound [] sk_nil 2 5034375983 593845263891720 655 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 5080633649 599293385578800 661 NB :=
  (chkN_sound [] sk_nil 2 5080633649 599293385578800 661 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near417 : Good 2 5096052871 601109426141160 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 5096052871 601109426141160 663 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5096052871 601109426141160 1519 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 2 5188568203 612005669515320 675 NB :=
  (good_split (chkN_sound [] sk_nil 2 5188568203 612005669515320 675 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5188568203 612005669515320 1501 NB (by decide +kernel) rfl (by decide)))

private theorem near419 : Good 2 5219406647 615637750640040 679 NB :=
  (chkN_sound [] sk_nil 2 5219406647 615637750640040 679 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 2 5327341201 628350034576560 693 NB :=
  (good_split (chkN_sound [] sk_nil 2 5327341201 628350034576560 693 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5327341201 628350034576560 1503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 2 5373598867 633798156263640 699 NB :=
  (good_split (chkN_sound [] sk_nil 2 5373598867 633798156263640 699 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5373598867 633798156263640 1525 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 2 5419856533 639246277950720 705 NB :=
  (good_split (chkN_sound [] sk_nil 2 5419856533 639246277950720 705 1513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5419856533 639246277950720 1513 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 2 5466114199 644694399637800 711 NB :=
  (good_split (chkN_sound [] sk_nil 2 5466114199 644694399637800 711 1507 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5466114199 644694399637800 1507 NB (by decide +kernel) rfl (by decide)))

private theorem near424 : Good 2 5635725641 664670845823760 733 NB :=
  (chkN_sound [] sk_nil 2 5635725641 664670845823760 733 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 5651144863 666486886386120 735 NB :=
  (chkN_sound [] sk_nil 2 5651144863 666486886386120 735 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 5697402529 671935008073200 741 NB :=
  (chkN_sound [] sk_nil 2 5697402529 671935008073200 741 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 5728240973 675567089197920 745 NB :=
  (chkN_sound [] sk_nil 2 5728240973 675567089197920 745 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 5789917861 682831251447360 753 NB :=
  (chkN_sound [] sk_nil 2 5789917861 682831251447360 753 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 5836175527 688279373134440 759 NB :=
  (chkN_sound [] sk_nil 2 5836175527 688279373134440 759 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 5867013971 691911454259160 763 NB :=
  (chkN_sound [] sk_nil 2 5867013971 691911454259160 763 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 6067463857 715519981569840 789 NB :=
  (chkN_sound [] sk_nil 2 6067463857 715519981569840 789 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 6159979189 726416224944000 801 NB :=
  (chkN_sound [] sk_nil 2 6159979189 726416224944000 801 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 6298752187 742760590005240 819 NB :=
  (chkN_sound [] sk_nil 2 6298752187 742760590005240 819 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 6329590631 746392671129960 823 NB :=
  (chkN_sound [] sk_nil 2 6329590631 746392671129960 823 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 6345009853 748208711692320 825 NB :=
  (chkN_sound [] sk_nil 2 6345009853 748208711692320 825 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 6391267519 753656833379400 831 NB :=
  (chkN_sound [] sk_nil 2 6391267519 753656833379400 831 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 6483782851 764553076753560 843 NB :=
  (chkN_sound [] sk_nil 2 6483782851 764553076753560 843 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 6622555849 780897441814800 861 NB :=
  (chkN_sound [] sk_nil 2 6622555849 780897441814800 861 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 6884682623 811770131374920 895 NB :=
  (chkN_sound [] sk_nil 2 6884682623 811770131374920 895 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 6946359511 819034293624360 903 NB :=
  (chkN_sound [] sk_nil 2 6946359511 819034293624360 903 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 6992617177 824482415311440 909 NB :=
  (chkN_sound [] sk_nil 2 6992617177 824482415311440 909 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 7085132509 835378658685600 921 NB :=
  (chkN_sound [] sk_nil 2 7085132509 835378658685600 921 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 7162228619 844458861497400 931 NB :=
  (chkN_sound [] sk_nil 2 7162228619 844458861497400 931 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 7254743951 855355104871560 943 NB :=
  (chkN_sound [] sk_nil 2 7254743951 855355104871560 943 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 7301001617 860803226558640 949 NB :=
  (chkN_sound [] sk_nil 2 7301001617 860803226558640 949 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 7686482167 906204240617640 999 NB :=
  (chkN_sound [] sk_nil 2 7686482167 906204240617640 999 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 7732739833 911652362304720 1005 NB :=
  (chkN_sound [] sk_nil 2 7732739833 911652362304720 1005 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 7778997499 917100483991800 1011 NB :=
  (chkN_sound [] sk_nil 2 7778997499 917100483991800 1011 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 7856093609 926180686803600 1021 NB :=
  (chkN_sound [] sk_nil 2 7856093609 926180686803600 1021 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 7948608941 937076930177760 1033 NB :=
  (chkN_sound [] sk_nil 2 7948608941 937076930177760 1033 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 7964028163 938892970740120 1035 NB :=
  (chkN_sound [] sk_nil 2 7964028163 938892970740120 1035 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 8102801161 955237335801360 1053 NB :=
  (chkN_sound [] sk_nil 2 8102801161 955237335801360 1053 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near453 : Good 3 7709611 908020281180 21 NB :=
  (good_split (chkN_sound [(2, 2875684903, 339599585161320, 375), (2, 2952781013, 348679787973120, 385), (2, 3060715567, 361392071909640, 399), (2, 3091554011, 365024153034360, 403), (2, 3153230899, 372288315283800, 411), (2, 3245746231, 383184558657960, 423), (2, 3384519229, 399528923719200, 441), (2, 3415357673, 403161004843920, 445), (2, 3523292227, 415873288780440, 459), (2, 3569549893, 421321410467520, 465)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 sk_nil)))))))))) 3 7709611 908020281180 21 465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3692903669, 435849734966400, 481), (2, 3754580557, 443113897215840, 489), (2, 3785419001, 446745978340560, 493), (2, 3847095889, 454010140590000, 501), (2, 3924191999, 463090343401800, 511), (2, 4032126553, 475802627338320, 525), (2, 4062964997, 479434708463040, 529), (2, 4170899551, 492146992399560, 543), (2, 4217157217, 497595114086640, 549), (2, 4247995661, 501227195211360, 553)] (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 sk_nil)))))))))) 3 7709611 908020281180 465 553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4340510993, 512123438585520, 565), (2, 4448445547, 524835722522040, 579), (2, 4540960879, 535731965896200, 591), (2, 4618056989, 544812168708000, 601), (2, 4725991543, 557524452644520, 615), (2, 4756829987, 561156533769240, 619), (2, 4772249209, 562972574331600, 621), (2, 4864764541, 573868817705760, 633), (2, 4941860651, 582949020517560, 643), (2, 5034375983, 593845263891720, 655)] (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 sk_nil)))))))))) 3 7709611 908020281180 553 655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5080633649, 599293385578800, 661), (2, 5096052871, 601109426141160, 663), (2, 5188568203, 612005669515320, 675), (2, 5219406647, 615637750640040, 679), (2, 5327341201, 628350034576560, 693), (2, 5373598867, 633798156263640, 699), (2, 5419856533, 639246277950720, 705), (2, 5466114199, 644694399637800, 711), (2, 5635725641, 664670845823760, 733), (2, 5651144863, 666486886386120, 735)] (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 sk_nil)))))))))) 3 7709611 908020281180 655 735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5697402529, 671935008073200, 741), (2, 5728240973, 675567089197920, 745), (2, 5789917861, 682831251447360, 753), (2, 5836175527, 688279373134440, 759), (2, 5867013971, 691911454259160, 763), (2, 6067463857, 715519981569840, 789), (2, 6159979189, 726416224944000, 801), (2, 6298752187, 742760590005240, 819), (2, 6329590631, 746392671129960, 823), (2, 6345009853, 748208711692320, 825)] (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil)))))))))) 3 7709611 908020281180 735 825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6391267519, 753656833379400, 831), (2, 6483782851, 764553076753560, 843), (2, 6622555849, 780897441814800, 861), (2, 6884682623, 811770131374920, 895), (2, 6946359511, 819034293624360, 903), (2, 6992617177, 824482415311440, 909), (2, 7085132509, 835378658685600, 921), (2, 7162228619, 844458861497400, 931), (2, 7254743951, 855355104871560, 943), (2, 7301001617, 860803226558640, 949)] (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 sk_nil)))))))))) 3 7709611 908020281180 825 949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7686482167, 906204240617640, 999), (2, 7732739833, 911652362304720, 1005), (2, 7778997499, 917100483991800, 1011), (2, 7856093609, 926180686803600, 1021), (2, 7948608941, 937076930177760, 1033), (2, 7964028163, 938892970740120, 1035), (2, 8102801161, 955237335801360, 1053)] (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 sk_nil))))))) 3 7709611 908020281180 949 1053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7709611 908020281180 1053 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near454 : Good 2 59318964341 6964061546510010 73 NB :=
  (chkN_sound [] sk_nil 2 59318964341 6964061546510010 73 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 859012973 100790251210980 75 NB :=
  (chkN_sound [] sk_nil 2 859012973 100790251210980 75 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 929616779 108962433741600 81 NB :=
  (chkN_sound [] sk_nil 2 929616779 108962433741600 81 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 93208791221 10911225708799470 91 NB :=
  (chkN_sound [] sk_nil 2 93208791221 10911225708799470 91 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 120038237501 14032999435496310 103 NB :=
  (chkN_sound [] sk_nil 2 120038237501 14032999435496310 103 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 1282635809 149823346394700 111 NB :=
  (chkN_sound [] sk_nil 2 1282635809 149823346394700 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 3 11767301 1362030421770 31 NB :=
  (good_split (chkN_sound [(2, 59318964341, 6964061546510010, 73), (2, 859012973, 100790251210980, 75), (2, 929616779, 108962433741600, 81), (2, 93208791221, 10911225708799470, 91), (2, 120038237501, 14032999435496310, 103), (2, 1282635809, 149823346394700, 111)] (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 sk_nil)))))) 3 11767301 1362030421770 31 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11767301 1362030421770 127 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near461 : Good 2 591205433 69735957594624 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 591205433 69735957594624 49 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 591205433 69735957594624 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near462 : Good 2 43786938559 5144479705053408 61 NB :=
  (chkN_sound [] sk_nil 2 43786938559 5144479705053408 61 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 842782213 98792606592384 69 NB :=
  (chkN_sound [] sk_nil 2 842782213 98792606592384 69 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 918255247 107509601291712 75 NB :=
  (chkN_sound [] sk_nil 2 918255247 107509601291712 75 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 67032633031 7849653726744864 75 NB :=
  (chkN_sound [] sk_nil 2 67032633031 7849653726744864 75 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 993728281 116226595991040 81 NB :=
  (chkN_sound [] sk_nil 2 993728281 116226595991040 81 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 86655621871 10130600673069024 85 NB :=
  (chkN_sound [] sk_nil 2 86655621871 10130600673069024 85 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 99636983719 11638640756052768 91 NB :=
  (chkN_sound [] sk_nil 2 99636983719 11638640756052768 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near469 : Good 3 12578839 1452832449888 33 NB :=
  (good_split (chkN_sound [(2, 591205433, 69735957594624, 49), (2, 43786938559, 5144479705053408, 61), (2, 842782213, 98792606592384, 69), (2, 918255247, 107509601291712, 75), (2, 67032633031, 7849653726744864, 75), (2, 993728281, 116226595991040, 81), (2, 86655621871, 10130600673069024, 85), (2, 99636983719, 11638640756052768, 91)] (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 sk_nil)))))))) 3 12578839 1452832449888 33 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12578839 1452832449888 97 NB (by decide +kernel) rfl (by decide)))

private theorem near470 : Good 3 389944009 45083206960587 33 NB :=
  (chkN_sound [] sk_nil 3 389944009 45083206960587 33 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 25237614493 2972585994498966 43 NB :=
  (chkN_sound [] sk_nil 2 25237614493 2972585994498966 43 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 705632291 82811449643616 49 NB :=
  (chkN_sound [] sk_nil 2 705632291 82811449643616 49 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 885793727 103514312054520 61 NB :=
  (chkN_sound [] sk_nil 2 885793727 103514312054520 61 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 52261829893 6109069649750922 61 NB :=
  (chkN_sound [] sk_nil 2 52261829893 6109069649750922 61 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 1005901351 117316220328456 69 NB :=
  (chkN_sound [] sk_nil 2 1005901351 117316220328456 69 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 80006691037 9321463800509526 75 NB :=
  (chkN_sound [] sk_nil 2 80006691037 9321463800509526 75 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 1186062787 138019082739360 81 NB :=
  (chkN_sound [] sk_nil 2 1186062787 138019082739360 81 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 103427677717 12030088299269466 85 NB :=
  (chkN_sound [] sk_nil 2 103427677717 12030088299269466 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near479 : Good 3 15013453 1725238534242 39 NB :=
  (good_split (chkN_sound [(2, 25237614493, 2972585994498966, 43), (2, 705632291, 82811449643616, 49), (2, 885793727, 103514312054520, 61), (2, 52261829893, 6109069649750922, 61), (2, 1005901351, 117316220328456, 69), (2, 80006691037, 9321463800509526, 75), (2, 1186062787, 138019082739360, 81), (2, 103427677717, 12030088299269466, 85)] (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 sk_nil)))))))) 3 15013453 1725238534242 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15013453 1725238534242 85 NB (by decide +kernel) rfl (by decide)))

private theorem near480 : Good 3 682097689 78225947223657 43 NB :=
  (chkN_sound [] sk_nil 3 682097689 78225947223657 43 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 138206138707 16003131039572556 91 NB :=
  (chkN_sound [] sk_nil 2 138206138707 16003131039572556 91 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 3 17448067 1997644618596 45 NB :=
  (chkN_sound [(2, 138206138707, 16003131039572556, 91)] (sk_cons near481 sk_nil) 3 17448067 1997644618596 45 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 3 32261475883 3695642544402600 45 NB :=
  (chkN_sound [] sk_nil 3 32261475883 3695642544402600 45 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 3 19071143 2179248674832 49 NB :=
  (chkN_sound [] sk_nil 3 19071143 2179248674832 49 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 3 896343721 102470088731163 49 NB :=
  (chkN_sound [] sk_nil 3 896343721 102470088731163 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 4 405769 45401014059 17 NB :=
  (good_split (chkN_sound [(3, 7709611, 908020281180, 21), (3, 11767301, 1362030421770, 31), (3, 12578839, 1452832449888, 33), (3, 389944009, 45083206960587, 33), (3, 15013453, 1725238534242, 39), (3, 682097689, 78225947223657, 43), (3, 17448067, 1997644618596, 45), (3, 32261475883, 3695642544402600, 45), (3, 19071143, 2179248674832, 49), (3, 896343721, 102470088731163, 49)] (sk_cons near453 (sk_cons near460 (sk_cons near469 (sk_cons near470 (sk_cons near479 (sk_cons near480 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 sk_nil)))))))))) 4 405769 45401014059 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 405769 45401014059 49 NB (by decide +kernel) rfl (by decide)))

private theorem near487 : Good 2 145173192437 17041263184256460 75 NB :=
  (chkN_sound [] sk_nil 2 145173192437 17041263184256460 75 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 200856060769 23489308713434580 103 NB :=
  (chkN_sound [] sk_nil 2 200856060769 23489308713434580 103 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 216765451721 25331607436056900 111 NB :=
  (chkN_sound [] sk_nil 2 216765451721 25331607436056900 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near490 : Good 3 1988673869 230287340327790 31 NB :=
  (good_split (chkN_sound [(2, 145173192437, 17041263184256460, 75), (2, 200856060769, 23489308713434580, 103), (2, 216765451721, 25331607436056900, 111)] (sk_cons near487 (sk_cons near488 (sk_cons near489 sk_nil))) 3 1988673869 230287340327790 31 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1988673869 230287340327790 111 NB (by decide +kernel) rfl (by decide)))

private theorem near491 : Good 2 155185136743 18177347396540224 75 NB :=
  (chkN_sound [] sk_nil 2 155185136743 18177347396540224 75 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 167940079489 19651186374638080 81 NB :=
  (chkN_sound [] sk_nil 2 167940079489 19651186374638080 81 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 189198317399 22107584671467840 91 NB :=
  (chkN_sound [] sk_nil 2 189198317399 22107584671467840 91 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 214708202891 25055262627663552 103 NB :=
  (chkN_sound [] sk_nil 2 214708202891 25055262627663552 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near495 : Good 3 2125823791 245639829682976 33 NB :=
  (good_split (chkN_sound [(2, 155185136743, 18177347396540224, 75), (2, 167940079489, 19651186374638080, 81), (2, 189198317399, 22107584671467840, 91), (2, 214708202891, 25055262627663552, 103)] (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 sk_nil)))) 3 2125823791 245639829682976 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2125823791 245639829682976 103 NB (by decide +kernel) rfl (by decide)))

private theorem near496 : Good 2 169997328319 19835416246900312 69 NB :=
  (chkN_sound [] sk_nil 2 169997328319 19835416246900312 69 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 180146422547 21002205437894448 73 NB :=
  (chkN_sound [] sk_nil 2 180146422547 21002205437894448 73 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 200444611003 23335783819882720 81 NB :=
  (chkN_sound [] sk_nil 2 200444611003 23335783819882720 81 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 225817346573 26252756797368060 91 NB :=
  (chkN_sound [] sk_nil 2 225817346573 26252756797368060 91 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 256264629257 29753124370350468 103 NB :=
  (chkN_sound [] sk_nil 2 256264629257 29753124370350468 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near501 : Good 3 2537273557 291697297748534 39 NB :=
  (good_split (chkN_sound [(2, 169997328319, 19835416246900312, 69), (2, 180146422547, 21002205437894448, 73), (2, 200444611003, 23335783819882720, 81), (2, 225817346573, 26252756797368060, 91), (2, 256264629257, 29753124370350468, 103)] (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 sk_nil))))) 3 2537273557 291697297748534 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2537273557 291697297748534 103 NB (by decide +kernel) rfl (by decide)))

private theorem near502 : Good 3 2948723323 337754765814092 45 NB :=
  (chkN_sound [] sk_nil 3 2948723323 337754765814092 45 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 4 68574961 7676244677593 17 NB :=
  (chkN_sound [(3, 1988673869, 230287340327790, 31), (3, 2125823791, 245639829682976, 33), (3, 2537273557, 291697297748534, 39), (3, 2948723323, 337754765814092, 45)] (sk_cons near490 (sk_cons near495 (sk_cons near501 (sk_cons near502 sk_nil)))) 4 68574961 7676244677593 17 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 4 11589168409 1297288823814839 17 NB :=
  (chkN_sound [] sk_nil 4 11589168409 1297288823814839 17 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 697458886033 81474640465791744 91 NB :=
  (chkN_sound [] sk_nil 2 697458886033 81474640465791744 91 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 9597654157 1118738041597440 111 NB :=
  (chkN_sound [] sk_nil 2 9597654157 1118738041597440 111 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 11182587871 1301804266586112 129 NB :=
  (chkN_sound [] sk_nil 2 11182587871 1301804266586112 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 3 88051873 10170345832704 33 NB :=
  (good_split (chkN_sound [(2, 697458886033, 81474640465791744, 91), (2, 9597654157, 1118738041597440, 111), (2, 11182587871, 1301804266586112, 129)] (sk_cons near505 (sk_cons near506 (sk_cons near507 sk_nil))) 3 88051873 10170345832704 33 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 88051873 10170345832704 129 NB (by decide +kernel) rfl (by decide)))

private theorem near509 : Good 3 105094171 12077285676336 39 NB :=
  (chkN_sound [] sk_nil 3 105094171 12077285676336 39 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 4 2840383 317823307272 17 NB :=
  (chkN_sound [(3, 88051873, 10170345832704, 33), (3, 105094171, 12077285676336, 39)] (sk_cons near508 (sk_cons near509 sk_nil)) 4 2840383 317823307272 17 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 3 28321458893 3224187196820640 61 NB :=
  (chkN_sound [] sk_nil 3 28321458893 3224187196820640 61 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 4 480024727 53736453280344 17 NB :=
  (chkN_sound [(3, 28321458893, 3224187196820640, 61)] (sk_cons near511 sk_nil) 4 480024727 53736453280344 17 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 4 81124178863 9081484918729512 17 NB :=
  (chkN_sound [] sk_nil 4 81124178863 9081484918729512 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 3 616363111 71192939512416 33 NB :=
  (good_split (chkN_sound [] sk_nil 3 616363111 71192939512416 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 616363111 71192939512416 69 NB (by decide +kernel) rfl (by decide)))

private theorem near515 : Good 2 58117076563 6763329253679520 81 NB :=
  (chkN_sound [] sk_nil 2 58117076563 6763329253679520 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 3 735659197 84541615670994 39 NB :=
  (good_split (chkN_sound [(2, 58117076563, 6763329253679520, 81)] (sk_cons near515 sk_nil) 3 735659197 84541615670994 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 735659197 84541615670994 85 NB (by decide +kernel) rfl (by decide)))

private theorem near517 : Good 3 36763077169 4211507328031359 45 NB :=
  (chkN_sound [] sk_nil 3 36763077169 4211507328031359 45 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 3 934486007 106789409268624 49 NB :=
  (chkN_sound [] sk_nil 3 934486007 106789409268624 49 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 3 43920842329 5021327014985091 49 NB :=
  (chkN_sound [] sk_nil 3 43920842329 5021327014985091 49 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 3 1173078179 133486761585780 61 NB :=
  (chkN_sound [] sk_nil 3 1173078179 133486761585780 61 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 4 19882681 2224779359763 17 NB :=
  (chkN_sound [(3, 616363111, 71192939512416, 33), (3, 735659197, 84541615670994, 39), (3, 36763077169, 4211507328031359, 45), (3, 934486007, 106789409268624, 49), (3, 43920842329, 5021327014985091, 49), (3, 1173078179, 133486761585780, 61)] (sk_cons near514 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 sk_nil)))))) 4 19882681 2224779359763 17 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 4 3360173089 376157913499601 17 NB :=
  (chkN_sound [] sk_nil 4 3360173089 376157913499601 17 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 3 4036184243 467204151816000 31 NB :=
  (chkN_sound [] sk_nil 3 4036184243 467204151816000 31 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 470285053693 54818620479744000 111 NB :=
  (chkN_sound [] sk_nil 2 470285053693 54818620479744000 111 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 547946805679 63788940194611200 129 NB :=
  (chkN_sound [] sk_nil 2 547946805679 63788940194611200 129 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 3 4314541777 498351095270400 33 NB :=
  (chkN_sound [(2, 470285053693, 54818620479744000, 111), (2, 547946805679, 63788940194611200, 129)] (sk_cons near524 (sk_cons near525 sk_nil)) 3 4314541777 498351095270400 33 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 3 5149614379 591791925633600 39 NB :=
  (chkN_sound [] sk_nil 3 5149614379 591791925633600 39 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 4 139178767 15573471727200 17 NB :=
  (chkN_sound [(3, 4036184243, 467204151816000, 31), (3, 4314541777, 498351095270400, 33), (3, 5149614379, 591791925633600, 39)] (sk_cons near523 (sk_cons near526 (sk_cons near527 sk_nil))) 4 139178767 15573471727200 17 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 4 23521211623 2633108135034400 17 NB :=
  (chkN_sound [] sk_nil 4 23521211623 2633108135034400 17 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 4 164648481361 18431759685777993 17 NB :=
  (chkN_sound [] sk_nil 4 164648481361 18431759685777993 17 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 4 6819759583 763100244303672 17 NB :=
  (chkN_sound [] sk_nil 4 6819759583 763100244303672 17 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 4 47738317081 5341701726334563 17 NB :=
  (chkN_sound [] sk_nil 4 47738317081 5341701726334563 17 NB (by decide +kernel) rfl (by decide))

private theorem seed1 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 1 * 13 ^ b) * 17 ^ 4 < NB) : Seed 1 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 1 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91) (s := 9920176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1183) (s := 129670872) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near93 (by decide +kernel)
  · exact seed_of_checks (u := 15379) (s := 1686429920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 199927) (s := 21924297544) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near167 (by decide +kernel)
  · exact seed_of_checks (u := 2599051) (s := 285016576656) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 33787663) (s := 3705216205112) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near181 (by decide +kernel)
  · exact seed_of_checks (u := 439239619) (s := 48167811375040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5710115047) (s := 626181548584104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near182 (by decide +kernel)
  · exact seed_of_checks (u := 74231495611) (s := 8140360132301936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 2 * 13 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 2 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 70681254) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8281) (s := 923904963) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near207 (by decide +kernel)
  · exact seed_of_checks (u := 107653) (s := 12015813180) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1399489) (s := 156210620001) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near233 (by decide +kernel)
  · exact seed_of_checks (u := 18193357) (s := 2030743108674) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 236513641) (s := 26399665461423) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near237 (by decide +kernel)
  · exact seed_of_checks (u := 3074677333) (s := 343195656047160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 39970805329) (s := 4461543533661741) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed3 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 3 * 13 ^ b) * 17 ^ 4 < NB) : Seed 3 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 3 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4459) (s := 496008800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57967) (s := 6483543600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near353 (by decide +kernel)
  · exact seed_of_checks (u := 753571) (s := 84321496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9796423) (s := 1096214877200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near384 (by decide +kernel)
  · exact seed_of_checks (u := 127353499) (s := 14250828832800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1655595487) (s := 185260810255600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near385 (by decide +kernel)
  · exact seed_of_checks (u := 21522741331) (s := 2408390568752000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 4 * 13 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 4 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 3473301622) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 405769) (s := 45401014059) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near486 (by decide +kernel)
  · exact seed_of_checks (u := 5274997) (s := 590461275740) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68574961) (s := 7676244677593) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near503 (by decide +kernel)
  · exact seed_of_checks (u := 891474493) (s := 99791428901682) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11589168409) (s := 1297288823814839) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near504 (by decide +kernel)
  · exact seed_of_checks (u := 150659189317) (s := 16864754957685880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 5 * 13 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 5 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 24314351376) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2840383) (s := 317823307272) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near510 (by decide +kernel)
  · exact seed_of_checks (u := 36924979) (s := 4133439733920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480024727) (s := 53736453280344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near512 (by decide +kernel)
  · exact seed_of_checks (u := 6240321451) (s := 698575629383856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 81124178863) (s := 9081484918729512) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near513 (by decide +kernel)

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 6 * 13 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 6 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 170201699654) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19882681) (s := 2224779359763) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near521 (by decide +kernel)
  · exact seed_of_checks (u := 258474853) (s := 28934288941180) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3360173089) (s := 376157913499601) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near522 (by decide +kernel)
  · exact seed_of_checks (u := 43682250157) (s := 4890065032759074) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 7 * 13 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 7 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 1191413137600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 139178767) (s := 15573471727200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near528 (by decide +kernel)
  · exact seed_of_checks (u := 1809323971) (s := 202540233392000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23521211623) (s := 2633108135034400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near529 (by decide +kernel)

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 8 * 13 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 8 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 8339893203222) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 974251369) (s := 109014318299259) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12665267797) (s := 1417781844547740) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164648481361) (s := 18431759685777993) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near530 (by decide +kernel)

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 9 * 13 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 9 * 13 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 58379253662576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6819759583) (s := 763100244303672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near531 (by decide +kernel)
  · exact seed_of_checks (u := 88656874579) (s := 9924473122637920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 10 * 13 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 10 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 408654776878054) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 47738317081) (s := 5341701726334563) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near532 (by decide +kernel)

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 11 * 13 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 11 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 2860583439386400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 59049 * (7 ^ 12 * 13 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 12 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 20024084076944822) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_all {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 59049 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 59049 * (7 ^ 13 * 13 ^ 1) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · exact seed1 hb h
  · exact seed2 hb h
  · exact seed3 hb h
  · exact seed4 hb h
  · exact seed5 hb h
  · exact seed6 hb h
  · exact seed7 hb h
  · exact seed8 hb h
  · exact seed9 hb h
  · exact seed10 hb h
  · exact seed11 hb h
  · exact seed12 hb h

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 59049 * (7 ^ a * 13 ^ b) := by
  rw [show 59049 * (7 ^ a * 13 ^ b) = 3 ^ 10 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma10 (a b : ℕ) :
    ∑ d ∈ (59049 * (7 ^ a * 13 ^ b)).divisors, d = 88573 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 59049 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 59049) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (59049 : ℕ) = 3 ^ 10 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 59049 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (59049 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (59049 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 59049 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨2187, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (59049 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 59049]
    exact cov3 ha hb 7
  have small : 59049 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 59049 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      59049 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha hb small
  exact core_gen hu0 (sigma10 a b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd10

open Odd10

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 10 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 59049 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ha hb hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef


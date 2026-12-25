import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,7,true),(7,3,true),(13,1,false)] 17 4 (10^21)

/-
For each of the 9 possible exponents of 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 2187 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 4057 = 2187 + 85 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd7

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
  | u, s, _, [] => s = 2 * (2187 * u) + D ∧ 2187 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (2187 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (2187 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (2187 * (u * T)) + D ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (2187 * (u * q ^ e * T)) + D := hW
        _ = 2 * (2187 * (u * (q ^ e * T))) + D := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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
    2 * (2187 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 2187 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (2187 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (2187 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (2187 * u) * (q - 1) ^ ys.length)
          = 2 * (2187 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 2187 * u * q ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 2187 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (2187 * (u * T)) := ⟨162 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (2187 * (u * T)) :=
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
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (2187 * u))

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
  let m := 2187 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (2187 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (2187 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (2187 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (2187 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (2187 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 2187 * u * q ^ e < NB := by
      calc 2187 * u * q ^ e = 2187 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s)) = true then
        (s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (2187 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 2187 * (u * q ^ j * T) := by
          have hp : 0 < 2187 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 2187 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 2187 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 2187 * u * q ^ j * q ^ k' ≤ 2187 * (u * q ^ e * T) := by
        calc 2187 * u * q ^ j * q ^ k' ≤ 2187 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 2187 * (u * q ^ e * T) := by ring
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

private def okL (x : ℕ) : Bool := Nat.blt (185895 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 185895 * x * x ≤ 185895 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (2187 * (u * q ^ e)) < s * sigmaPE q e ∧ 2187 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 2187 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (2187 * (u * T)) < s * W ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (2187 * (u * (q ^ e * T))) = 2 * (2187 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 4057 * u ≤ s) : 4057 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 4057 * (u * q ^ e) = (4057 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 4057 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 185895 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 85 * u ≤ q := by omega
      have h1 : 185895 * u * u ≤ 2187 * (u * T) := by
        calc 185895 * u * u = 2187 * u * (85 * u) := by ring
          _ ≤ 2187 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 2187 * (u * T) := by ring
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
    have e1 : 2 * (2187 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (2187 * u) * (t - 1) ^ ys.length * T
          = 2 * (2187 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 2187 * u * t ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ htT
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 2187 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    2187 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 2187 * u - 19) / 22 < q := by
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
      (if Nat.blt (s * se) (2 * (2187 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 4057 * u ≤ s)
    (hnext : ∀ u' s', 4057 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 4057 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  4057 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 4057 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 4057 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 2187 * u)
    (hs : ∑ d ∈ (2187 * u).divisors, d = s) :
    ∑ d ∈ (2187 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 2187 * (u * q ^ e) = 2187 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 2187 * u) : ¬ q ∣ 2187 * (u * p ^ k) := by
  rw [show 2187 * (u * p ^ k) = 2187 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (2187 * u0).divisors, d = S0)
    (hcov0 : Cov (2187 * u0)) (h2457 : 2457 ∣ 2187 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 2187 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 2187 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 2187 * u0 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 2187 * u0 ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 2187 * (u0 * q1 ^ e1) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 2187 * u0) (by omega)
  have hP1 := propsum (N := 2187 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 2187 * u := fun u => ⟨729 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (2187 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 2187 * u0 * q1 ^ e1 = 2187 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 2187 * (u0 * q1 ^ e1) * q2 ^ e2 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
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
  let s := 3280 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 3280 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 4057 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    2187 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 2187 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 344729749 1507802880000 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 315 2035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 2035 3755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 3755 5475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 5475 7195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 7195 8915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 8915 10635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 10635 12355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 12355 14075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 14075 15795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 15795 17515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 17515 19235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 19235 20955 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 20955 22675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 22675 24395 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 24395 26115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 26115 27835 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 27835 29555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 29555 31275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 31275 32995 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 32995 34031 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 34031 34755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 34755 35515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 1507802880000 35515 36243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 344729749 1507802880000 36243 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 107900411437 471947103360000 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 107900411437 471947103360000 315 2035 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 107900411437 471947103360000 2035 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 349135241 1527010560000 319 NB :=
  (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 319 2039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 2039 3759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 3759 5479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 5479 7199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 7199 8919 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 8919 10639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 10639 12359 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 12359 14079 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 14079 15141 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 15141 16089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 16089 17055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 17055 18021 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 18021 18997 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 18997 19935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 19935 20923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 20923 21879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 21879 22855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 22855 23835 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 23835 24811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 24811 25775 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 25775 26745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 1527010560000 26745 27685 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 349135241 1527010560000 27685 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))

private theorem near3 : Good 2 114905143717 502535333760000 325 NB :=
  (chkN_sound [] sk_nil 2 114905143717 502535333760000 325 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 364554463 1594237440000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 333 2053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 2053 3773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 3773 5169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 5169 5899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 5899 6649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 6649 7397 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 7397 8151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 8151 8865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 1594237440000 8865 9625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 364554463 1594237440000 9625 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem near5 : Good 2 125081830237 546972301440000 339 NB :=
  (chkN_sound [] sk_nil 2 125081830237 546972301440000 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 382176431 1671068160000 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 382176431 1671068160000 349 2069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 1671068160000 2069 3429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 1671068160000 3429 4417 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 1671068160000 4417 5405 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 382176431 1671068160000 5405 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 388784669 1699879680000 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 388784669 1699879680000 355 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 1699879680000 2075 3261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 1699879680000 3261 4245 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 388784669 1699879680000 4245 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 397595653 1738295040000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 397595653 1738295040000 363 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 1738295040000 2083 2883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 1738295040000 2883 3631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 1738295040000 3631 4355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 397595653 1738295040000 4355 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 404203891 1767106560000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 404203891 1767106560000 369 2041 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 1767106560000 2041 2803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 1767106560000 2803 3559 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 404203891 1767106560000 3559 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 410812129 1795918080000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 410812129 1795918080000 375 1959 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 1795918080000 1959 2743 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 1795918080000 2743 3513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 410812129 1795918080000 3513 NB (by decide +kernel) rfl (by decide)))))

private theorem near11 : Good 2 158202319093 691577320320000 381 NB :=
  (chkN_sound [] sk_nil 2 158202319093 691577320320000 381 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 2 421825859 1843937280000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 421825859 1843937280000 385 1901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 421825859 1843937280000 1901 2883 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 421825859 1843937280000 2883 NB (by decide +kernel) rfl (by decide))))

private theorem near13 : Good 2 161559303997 706232780160000 385 NB :=
  (chkN_sound [] sk_nil 2 161559303997 706232780160000 385 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 437245081 1911164160000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 437245081 1911164160000 399 1711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 437245081 1911164160000 1711 2461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 437245081 1911164160000 2461 NB (by decide +kernel) rfl (by decide))))

private theorem near15 : Good 2 173586297157 758736973440000 399 NB :=
  (chkN_sound [] sk_nil 2 173586297157 758736973440000 399 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 441650573 1930371840000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 441650573 1930371840000 403 1785 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 441650573 1930371840000 1785 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 2 450461557 1968787200000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 450461557 1968787200000 411 1627 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 450461557 1968787200000 1627 2379 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 450461557 1968787200000 2379 NB (by decide +kernel) rfl (by decide))))

private theorem near18 : Good 2 184238776813 805238766720000 411 NB :=
  (chkN_sound [] sk_nil 2 184238776813 805238766720000 411 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 2 463678033 2026410240000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 463678033 2026410240000 423 1579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 463678033 2026410240000 1579 2335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 463678033 2026410240000 2335 NB (by decide +kernel) rfl (by decide))))

private theorem near20 : Good 2 195208451893 853123512960000 423 NB :=
  (chkN_sound [] sk_nil 2 195208451893 853123512960000 423 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 206495322397 902391212160000 435 NB :=
  (chkN_sound [] sk_nil 2 206495322397 902391212160000 435 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 481300001 2103240960000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 481300001 2103240960000 439 1679 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 481300001 2103240960000 1679 NB (by decide +kernel) rfl (by decide)))

private theorem near23 : Good 2 210328100437 919121101440000 439 NB :=
  (chkN_sound [] sk_nil 2 210328100437 919121101440000 439 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 2 483502747 2112844800000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 483502747 2112844800000 441 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 483502747 2112844800000 1525 NB (by decide +kernel) rfl (by decide)))

private theorem near25 : Good 2 212257705933 927543669120000 441 NB :=
  (chkN_sound [] sk_nil 2 212257705933 927543669120000 441 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 2 487908239 2132052480000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 487908239 2132052480000 445 1661 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 487908239 2132052480000 1661 NB (by decide +kernel) rfl (by decide)))

private theorem near27 : Good 2 222037898173 970232737920000 451 NB :=
  (chkN_sound [] sk_nil 2 222037898173 970232737920000 451 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 503327461 2199279360000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 503327461 2199279360000 459 1483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 503327461 2199279360000 1483 NB (by decide +kernel) rfl (by decide)))

private theorem near29 : Good 2 234064891333 1022727327360000 463 NB :=
  (chkN_sound [] sk_nil 2 234064891333 1022727327360000 463 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 509935699 2228090880000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 509935699 2228090880000 465 1477 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 509935699 2228090880000 1477 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 2 527557667 2304921600000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 527557667 2304921600000 481 1577 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 527557667 2304921600000 1577 NB (by decide +kernel) rfl (by decide)))

private theorem near32 : Good 2 252700122493 1104062248320000 481 NB :=
  (chkN_sound [] sk_nil 2 252700122493 1104062248320000 481 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 536368651 2343336960000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 536368651 2343336960000 489 1393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 536368651 2343336960000 1393 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 2 540774143 2362544640000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 540774143 2362544640000 493 1565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 540774143 2362544640000 1565 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 265520104213 1160014220160000 493 NB :=
  (chkN_sound [] sk_nil 2 265520104213 1160014220160000 493 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 267687606277 1169474002560000 495 NB :=
  (chkN_sound [] sk_nil 2 267687606277 1169474002560000 495 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 2 549585127 2400960000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 549585127 2400960000000 501 1369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 549585127 2400960000000 1369 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 2 560598857 2448979200000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 560598857 2448979200000 511 1571 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 560598857 2448979200000 1571 NB (by decide +kernel) rfl (by decide)))

private theorem near39 : Good 2 285344818213 1246535214720000 511 NB :=
  (chkN_sound [] sk_nil 2 285344818213 1246535214720000 511 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 298957788493 1305944568960000 523 NB :=
  (chkN_sound [] sk_nil 2 298957788493 1305944568960000 523 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 2 576018079 2516206080000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 576018079 2516206080000 525 1329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 576018079 2516206080000 1329 NB (by decide +kernel) rfl (by decide)))

private theorem near42 : Good 2 580423571 2535413760000 529 NB :=
  (chkN_sound [] sk_nil 2 580423571 2535413760000 529 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 2 582626317 2545017600000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 582626317 2545017600000 531 1339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 582626317 2545017600000 1339 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 595842793 2602640640000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 595842793 2602640640000 543 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 595842793 2602640640000 1303 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 2 602451031 2631452160000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 602451031 2631452160000 549 1297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 602451031 2631452160000 1297 NB (by decide +kernel) rfl (by decide)))

private theorem near46 : Good 2 329540713957 1439409133440000 549 NB :=
  (chkN_sound [] sk_nil 2 329540713957 1439409133440000 549 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 606856523 2650659840000 553 NB :=
  (chkN_sound [] sk_nil 2 606856523 2650659840000 553 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 334377944173 1460518373760000 553 NB :=
  (chkN_sound [] sk_nil 2 334377944173 1460518373760000 553 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 620072999 2708282880000 565 NB :=
  (chkN_sound [] sk_nil 2 620072999 2708282880000 565 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 349101098437 1524768063360000 565 NB :=
  (chkN_sound [] sk_nil 2 349101098437 1524768063360000 565 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 2 635492221 2775509760000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 635492221 2775509760000 579 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 635492221 2775509760000 1303 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 2 379498993237 1657416301440000 589 NB :=
  (chkN_sound [] sk_nil 2 379498993237 1657416301440000 589 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 2 648708697 2833132800000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 648708697 2833132800000 591 1291 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 648708697 2833132800000 1291 NB (by decide +kernel) rfl (by decide)))

private theorem near54 : Good 2 382089422533 1668720021120000 591 NB :=
  (chkN_sound [] sk_nil 2 382089422533 1668720021120000 591 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 387296714077 1691442706560000 595 NB :=
  (chkN_sound [] sk_nil 2 387296714077 1691442706560000 595 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 659722427 2881152000000 601 NB :=
  (chkN_sound [] sk_nil 2 659722427 2881152000000 601 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 2 675141649 2948378880000 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 675141649 2948378880000 615 1231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 675141649 2948378880000 1231 NB (by decide +kernel) rfl (by decide)))

private theorem near58 : Good 2 679547141 2967586560000 619 NB :=
  (chkN_sound [] sk_nil 2 679547141 2967586560000 619 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 419280585997 1831005709440000 619 NB :=
  (chkN_sound [] sk_nil 2 419280585997 1831005709440000 619 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 2 681749887 2977190400000 621 NB :=
  (good_split (chkN_sound [] sk_nil 2 681749887 2977190400000 621 1231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 681749887 2977190400000 1231 NB (by decide +kernel) rfl (by decide)))

private theorem near61 : Good 2 435748315093 1902861640320000 631 NB :=
  (chkN_sound [] sk_nil 2 435748315093 1902861640320000 631 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 694966363 3034813440000 633 NB :=
  (chkN_sound [] sk_nil 2 694966363 3034813440000 633 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 705980093 3082832640000 643 NB :=
  (chkN_sound [] sk_nil 2 705980093 3082832640000 643 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 461044650157 2013238573440000 649 NB :=
  (chkN_sound [] sk_nil 2 461044650157 2013238573440000 649 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 719196569 3140455680000 655 NB :=
  (chkN_sound [] sk_nil 2 719196569 3140455680000 655 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 725804807 3169267200000 661 NB :=
  (chkN_sound [] sk_nil 2 725804807 3169267200000 661 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 728007553 3178871040000 663 NB :=
  (chkN_sound [] sk_nil 2 728007553 3178871040000 663 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 481212992533 2101238559360000 663 NB :=
  (chkN_sound [] sk_nil 2 481212992533 2101238559360000 663 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 734615791 3207682560000 669 NB :=
  (chkN_sound [] sk_nil 2 734615791 3207682560000 669 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 741224029 3236494080000 675 NB :=
  (chkN_sound [] sk_nil 2 741224029 3236494080000 675 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 498843771517 2178165317760000 675 NB :=
  (chkN_sound [] sk_nil 2 498843771517 2178165317760000 675 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 745629521 3255701760000 679 NB :=
  (chkN_sound [] sk_nil 2 745629521 3255701760000 679 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 761048743 3322928640000 693 NB :=
  (chkN_sound [] sk_nil 2 761048743 3322928640000 693 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 774265219 3380551680000 705 NB :=
  (chkN_sound [] sk_nil 2 774265219 3380551680000 705 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 780873457 3409363200000 711 NB :=
  (chkN_sound [] sk_nil 2 780873457 3409363200000 711 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 559903890637 2444575839360000 715 NB :=
  (chkN_sound [] sk_nil 2 559903890637 2444575839360000 715 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 569366887453 2485862747520000 721 NB :=
  (chkN_sound [] sk_nil 2 569366887453 2485862747520000 721 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 582107570317 2541449773440000 729 NB :=
  (chkN_sound [] sk_nil 2 582107570317 2541449773440000 729 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 805103663 3515005440000 733 NB :=
  (chkN_sound [] sk_nil 2 805103663 3515005440000 733 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 807306409 3524609280000 735 NB :=
  (chkN_sound [] sk_nil 2 807306409 3524609280000 735 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 813914647 3553420800000 741 NB :=
  (chkN_sound [] sk_nil 2 813914647 3553420800000 741 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 833739361 3639855360000 759 NB :=
  (chkN_sound [] sk_nil 2 833739361 3639855360000 759 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 838144853 3659063040000 763 NB :=
  (chkN_sound [] sk_nil 2 838144853 3659063040000 763 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 637828233133 2784551775360000 763 NB :=
  (chkN_sound [] sk_nil 2 637828233133 2784551775360000 763 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 651309038653 2843365691520000 771 NB :=
  (chkN_sound [] sk_nil 2 651309038653 2843365691520000 771 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 658102307317 2873003141760000 775 NB :=
  (chkN_sound [] sk_nil 2 658102307317 2873003141760000 775 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 866780551 3783912960000 789 NB :=
  (chkN_sound [] sk_nil 2 866780551 3783912960000 789 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 699602041957 3054054733440000 799 NB :=
  (chkN_sound [] sk_nil 2 699602041957 3054054733440000 799 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 913038217 3985593600000 831 NB :=
  (chkN_sound [] sk_nil 2 913038217 3985593600000 831 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 926254693 4043216640000 843 NB :=
  (chkN_sound [] sk_nil 2 926254693 4043216640000 843 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 937268423 4091235840000 853 NB :=
  (chkN_sound [] sk_nil 2 937268423 4091235840000 853 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 946079407 4129651200000 861 NB :=
  (chkN_sound [] sk_nil 2 946079407 4129651200000 861 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 965904121 4216085760000 879 NB :=
  (chkN_sound [] sk_nil 2 965904121 4216085760000 879 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 976917851 4264104960000 889 NB :=
  (chkN_sound [] sk_nil 2 976917851 4264104960000 889 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 983526089 4292916480000 895 NB :=
  (chkN_sound [] sk_nil 2 983526089 4292916480000 895 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 992337073 4331331840000 903 NB :=
  (chkN_sound [] sk_nil 2 992337073 4331331840000 903 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 998945311 4360143360000 909 NB :=
  (chkN_sound [] sk_nil 2 998945311 4360143360000 909 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 3 1101373 4801920000 21 NB :=
  (good_split (chkN_sound [(2, 344729749, 1507802880000, 315), (2, 107900411437, 471947103360000, 315), (2, 349135241, 1527010560000, 319), (2, 114905143717, 502535333760000, 325), (2, 364554463, 1594237440000, 333), (2, 125081830237, 546972301440000, 339), (2, 382176431, 1671068160000, 349), (2, 388784669, 1699879680000, 355), (2, 397595653, 1738295040000, 363), (2, 404203891, 1767106560000, 369)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 1101373 4801920000 21 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 410812129, 1795918080000, 375), (2, 158202319093, 691577320320000, 381), (2, 421825859, 1843937280000, 385), (2, 161559303997, 706232780160000, 385), (2, 437245081, 1911164160000, 399), (2, 173586297157, 758736973440000, 399), (2, 441650573, 1930371840000, 403), (2, 450461557, 1968787200000, 411), (2, 184238776813, 805238766720000, 411), (2, 463678033, 2026410240000, 423), (2, 195208451893, 853123512960000, 423)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 1101373 4801920000 369 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 206495322397, 902391212160000, 435), (2, 481300001, 2103240960000, 439), (2, 210328100437, 919121101440000, 439), (2, 483502747, 2112844800000, 441), (2, 212257705933, 927543669120000, 441), (2, 487908239, 2132052480000, 445), (2, 222037898173, 970232737920000, 451), (2, 503327461, 2199279360000, 459), (2, 234064891333, 1022727327360000, 463), (2, 509935699, 2228090880000, 465)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil)))))))))) 3 1101373 4801920000 423 465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 527557667, 2304921600000, 481), (2, 252700122493, 1104062248320000, 481), (2, 536368651, 2343336960000, 489), (2, 540774143, 2362544640000, 493), (2, 265520104213, 1160014220160000, 493), (2, 267687606277, 1169474002560000, 495), (2, 549585127, 2400960000000, 501), (2, 560598857, 2448979200000, 511), (2, 285344818213, 1246535214720000, 511), (2, 298957788493, 1305944568960000, 523)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 sk_nil)))))))))) 3 1101373 4801920000 465 523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 576018079, 2516206080000, 525), (2, 580423571, 2535413760000, 529), (2, 582626317, 2545017600000, 531), (2, 595842793, 2602640640000, 543), (2, 602451031, 2631452160000, 549), (2, 329540713957, 1439409133440000, 549), (2, 606856523, 2650659840000, 553), (2, 334377944173, 1460518373760000, 553), (2, 620072999, 2708282880000, 565), (2, 349101098437, 1524768063360000, 565)] (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil)))))))))) 3 1101373 4801920000 523 565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 635492221, 2775509760000, 579), (2, 379498993237, 1657416301440000, 589), (2, 648708697, 2833132800000, 591), (2, 382089422533, 1668720021120000, 591), (2, 387296714077, 1691442706560000, 595), (2, 659722427, 2881152000000, 601), (2, 675141649, 2948378880000, 615), (2, 679547141, 2967586560000, 619), (2, 419280585997, 1831005709440000, 619), (2, 681749887, 2977190400000, 621)] (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil)))))))))) 3 1101373 4801920000 565 621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 435748315093, 1902861640320000, 631), (2, 694966363, 3034813440000, 633), (2, 705980093, 3082832640000, 643), (2, 461044650157, 2013238573440000, 649), (2, 719196569, 3140455680000, 655), (2, 725804807, 3169267200000, 661), (2, 728007553, 3178871040000, 663), (2, 481212992533, 2101238559360000, 663), (2, 734615791, 3207682560000, 669), (2, 741224029, 3236494080000, 675), (2, 498843771517, 2178165317760000, 675)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 sk_nil))))))))))) 3 1101373 4801920000 621 675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 745629521, 3255701760000, 679), (2, 761048743, 3322928640000, 693), (2, 774265219, 3380551680000, 705), (2, 780873457, 3409363200000, 711), (2, 559903890637, 2444575839360000, 715), (2, 569366887453, 2485862747520000, 721), (2, 582107570317, 2541449773440000, 729), (2, 805103663, 3515005440000, 733), (2, 807306409, 3524609280000, 735), (2, 813914647, 3553420800000, 741)] (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 sk_nil)))))))))) 3 1101373 4801920000 675 741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 833739361, 3639855360000, 759), (2, 838144853, 3659063040000, 763), (2, 637828233133, 2784551775360000, 763), (2, 651309038653, 2843365691520000, 771), (2, 658102307317, 2873003141760000, 775), (2, 866780551, 3783912960000, 789), (2, 699602041957, 3054054733440000, 799)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 sk_nil))))))) 3 1101373 4801920000 741 799 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 913038217, 3985593600000, 831), (2, 926254693, 4043216640000, 843), (2, 937268423, 4091235840000, 853), (2, 946079407, 4129651200000, 861), (2, 965904121, 4216085760000, 879), (2, 976917851, 4264104960000, 889), (2, 983526089, 4292916480000, 895), (2, 992337073, 4331331840000, 903), (2, 998945311, 4360143360000, 909)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 sk_nil))))))))) 3 1101373 4801920000 799 909 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1101373 4801920000 909 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 35553421813 155510179200000 1701 NB :=
  (good_split (chkN_sound [] sk_nil 2 35553421813 155510179200000 1701 3421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35553421813 155510179200000 3421 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 2 35804534857 156607898112000 1713 NB :=
  (good_split (chkN_sound [] sk_nil 2 35804534857 156607898112000 1713 3433 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35804534857 156607898112000 3433 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 2 35930091379 157156757568000 1719 NB :=
  (good_split (chkN_sound [] sk_nil 2 35930091379 157156757568000 1719 3439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35930091379 157156757568000 3439 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 36055647901 157705617024000 1725 NB :=
  (good_split (chkN_sound [] sk_nil 2 36055647901 157705617024000 1725 3445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36055647901 157705617024000 3445 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 2 36683430511 160449914304000 1755 NB :=
  (good_split (chkN_sound [] sk_nil 2 36683430511 160449914304000 1755 3475 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36683430511 160449914304000 3475 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 2 36808987033 160998773760000 1761 NB :=
  (good_split (chkN_sound [] sk_nil 2 36808987033 160998773760000 1761 3481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36808987033 160998773760000 3481 NB (by decide +kernel) rfl (by decide)))

private theorem near105 : Good 2 37311213121 163194211584000 1785 NB :=
  (chkN_sound [] sk_nil 2 37311213121 163194211584000 1785 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 37436769643 163743071040000 1791 NB :=
  (chkN_sound [] sk_nil 2 37436769643 163743071040000 1791 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 37687882687 164840789952000 1803 NB :=
  (chkN_sound [] sk_nil 2 37687882687 164840789952000 1803 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 38315665297 167585087232000 1833 NB :=
  (chkN_sound [] sk_nil 2 38315665297 167585087232000 1833 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 38566778341 168682806144000 1845 NB :=
  (chkN_sound [] sk_nil 2 38566778341 168682806144000 1845 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 38692334863 169231665600000 1851 NB :=
  (chkN_sound [] sk_nil 2 38692334863 169231665600000 1851 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 39069004429 170878243968000 1869 NB :=
  (chkN_sound [] sk_nil 2 39069004429 170878243968000 1869 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 39194560951 171427103424000 1875 NB :=
  (chkN_sound [] sk_nil 2 39194560951 171427103424000 1875 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 39320117473 171975962880000 1881 NB :=
  (chkN_sound [] sk_nil 2 39320117473 171975962880000 1881 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 39947900083 174720260160000 1911 NB :=
  (chkN_sound [] sk_nil 2 39947900083 174720260160000 1911 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 40199013127 175817979072000 1923 NB :=
  (chkN_sound [] sk_nil 2 40199013127 175817979072000 1923 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 40450126171 176915697984000 1935 NB :=
  (chkN_sound [] sk_nil 2 40450126171 176915697984000 1935 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 40826795737 178562276352000 1953 NB :=
  (chkN_sound [] sk_nil 2 40826795737 178562276352000 1953 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 40952352259 179111135808000 1959 NB :=
  (chkN_sound [] sk_nil 2 40952352259 179111135808000 1959 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 41705691391 182404292544000 1995 NB :=
  (chkN_sound [] sk_nil 2 41705691391 182404292544000 1995 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 41831247913 182953152000000 2001 NB :=
  (chkN_sound [] sk_nil 2 41831247913 182953152000000 2001 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 42082360957 184050870912000 2013 NB :=
  (chkN_sound [] sk_nil 2 42082360957 184050870912000 2013 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 42207917479 184599730368000 2019 NB :=
  (chkN_sound [] sk_nil 2 42207917479 184599730368000 2019 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 42835700089 187344027648000 2049 NB :=
  (chkN_sound [] sk_nil 2 42835700089 187344027648000 2049 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 43086813133 188441746560000 2061 NB :=
  (chkN_sound [] sk_nil 2 43086813133 188441746560000 2061 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 43463482699 190088324928000 2079 NB :=
  (chkN_sound [] sk_nil 2 43463482699 190088324928000 2079 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 43589039221 190637184384000 2085 NB :=
  (chkN_sound [] sk_nil 2 43589039221 190637184384000 2085 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 44719047919 195576919488000 2139 NB :=
  (chkN_sound [] sk_nil 2 44719047919 195576919488000 2139 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 44844604441 196125778944000 2145 NB :=
  (chkN_sound [] sk_nil 2 44844604441 196125778944000 2145 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 45221274007 197772357312000 2163 NB :=
  (chkN_sound [] sk_nil 2 45221274007 197772357312000 2163 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 45597943573 199418935680000 2181 NB :=
  (chkN_sound [] sk_nil 2 45597943573 199418935680000 2181 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 46476839227 203260951872000 2223 NB :=
  (chkN_sound [] sk_nil 2 46476839227 203260951872000 2223 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 46602395749 203809811328000 2229 NB :=
  (chkN_sound [] sk_nil 2 46602395749 203809811328000 2229 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 47104621837 206005249152000 2253 NB :=
  (chkN_sound [] sk_nil 2 47104621837 206005249152000 2253 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 48736856623 213140422080000 2331 NB :=
  (chkN_sound [] sk_nil 2 48736856623 213140422080000 2331 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 48987969667 214238140992000 2343 NB :=
  (chkN_sound [] sk_nil 2 48987969667 214238140992000 2343 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 49113526189 214787000448000 2349 NB :=
  (chkN_sound [] sk_nil 2 49113526189 214787000448000 2349 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 49615752277 216982438272000 2373 NB :=
  (chkN_sound [] sk_nil 2 49615752277 216982438272000 2373 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 49741308799 217531297728000 2379 NB :=
  (chkN_sound [] sk_nil 2 49741308799 217531297728000 2379 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 49866865321 218080157184000 2385 NB :=
  (chkN_sound [] sk_nil 2 49866865321 218080157184000 2385 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 49992421843 218629016640000 2391 NB :=
  (chkN_sound [] sk_nil 2 49992421843 218629016640000 2391 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 51750213151 226313049024000 2475 NB :=
  (chkN_sound [] sk_nil 2 51750213151 226313049024000 2475 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 51875769673 226861908480000 2481 NB :=
  (chkN_sound [] sk_nil 2 51875769673 226861908480000 2481 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 52377995761 229057346304000 2505 NB :=
  (chkN_sound [] sk_nil 2 52377995761 229057346304000 2505 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 53131334893 232350503040000 2541 NB :=
  (chkN_sound [] sk_nil 2 53131334893 232350503040000 2541 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 53382447937 233448221952000 2553 NB :=
  (chkN_sound [] sk_nil 2 53382447937 233448221952000 2553 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 53508004459 233997081408000 2559 NB :=
  (chkN_sound [] sk_nil 2 53508004459 233997081408000 2559 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 56270247943 246071989440000 2691 NB :=
  (chkN_sound [] sk_nil 2 56270247943 246071989440000 2691 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 56646917509 247718567808000 2709 NB :=
  (chkN_sound [] sk_nil 2 56646917509 247718567808000 2709 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 3 20926087 91476576000 21 NB :=
  (good_split (chkN_sound [(2, 35553421813, 155510179200000, 1701), (2, 35804534857, 156607898112000, 1713), (2, 35930091379, 157156757568000, 1719), (2, 36055647901, 157705617024000, 1725)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 sk_nil)))) 3 20926087 91476576000 21 1741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 36683430511, 160449914304000, 1755), (2, 36808987033, 160998773760000, 1761), (2, 37311213121, 163194211584000, 1785), (2, 37436769643, 163743071040000, 1791), (2, 37687882687, 164840789952000, 1803), (2, 38315665297, 167585087232000, 1833), (2, 38566778341, 168682806144000, 1845), (2, 38692334863, 169231665600000, 1851), (2, 39069004429, 170878243968000, 1869), (2, 39194560951, 171427103424000, 1875)] (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 sk_nil)))))))))) 3 20926087 91476576000 1741 1875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 39320117473, 171975962880000, 1881), (2, 39947900083, 174720260160000, 1911), (2, 40199013127, 175817979072000, 1923), (2, 40450126171, 176915697984000, 1935), (2, 40826795737, 178562276352000, 1953), (2, 40952352259, 179111135808000, 1959), (2, 41705691391, 182404292544000, 1995), (2, 41831247913, 182953152000000, 2001), (2, 42082360957, 184050870912000, 2013), (2, 42207917479, 184599730368000, 2019)] (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 sk_nil)))))))))) 3 20926087 91476576000 1875 2019 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 42835700089, 187344027648000, 2049), (2, 43086813133, 188441746560000, 2061), (2, 43463482699, 190088324928000, 2079), (2, 43589039221, 190637184384000, 2085), (2, 44719047919, 195576919488000, 2139), (2, 44844604441, 196125778944000, 2145), (2, 45221274007, 197772357312000, 2163), (2, 45597943573, 199418935680000, 2181), (2, 46476839227, 203260951872000, 2223), (2, 46602395749, 203809811328000, 2229)] (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 sk_nil)))))))))) 3 20926087 91476576000 2019 2229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 47104621837, 206005249152000, 2253)] (sk_cons near133 sk_nil) 3 20926087 91476576000 2229 2271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 48736856623, 213140422080000, 2331), (2, 48987969667, 214238140992000, 2343), (2, 49113526189, 214787000448000, 2349), (2, 49615752277, 216982438272000, 2373), (2, 49741308799, 217531297728000, 2379), (2, 49866865321, 218080157184000, 2385), (2, 49992421843, 218629016640000, 2391)] (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 sk_nil))))))) 3 20926087 91476576000 2271 2437 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 51750213151, 226313049024000, 2475), (2, 51875769673, 226861908480000, 2481), (2, 52377995761, 229057346304000, 2505), (2, 53131334893, 232350503040000, 2541), (2, 53382447937, 233448221952000, 2553), (2, 53508004459, 233997081408000, 2559)] (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 sk_nil)))))) 3 20926087 91476576000 2437 2575 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 56270247943, 246071989440000, 2691), (2, 56646917509, 247718567808000, 2709)] (sk_cons near147 (sk_cons near148 sk_nil)) 3 20926087 91476576000 2575 2717 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20926087 91476576000 2717 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near150 : Good 3 397595653 1738295040000 21 NB :=
  (chkN_sound [] sk_nil 3 397595653 1738295040000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 10560601961 46161817344000 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 10560601961 46161817344000 91 1671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10560601961 46161817344000 1671 2673 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10560601961 46161817344000 2673 NB (by decide +kernel) rfl (by decide))))

private theorem near152 : Good 2 13600391441 59369018112000 103 NB :=
  (chkN_sound [] sk_nil 2 13600391441 59369018112000 103 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 145323269 633853440000 111 NB :=
  (chkN_sound [] sk_nil 2 145323269 633853440000 111 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 22879748801 99647523072000 133 NB :=
  (chkN_sound [] sk_nil 2 22879748801 99647523072000 133 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 201319391 875870208000 153 NB :=
  (chkN_sound [] sk_nil 2 201319391 875870208000 153 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 5159500013213 22442445388800000 159 NB :=
  (chkN_sound [] sk_nil 2 5159500013213 22442445388800000 159 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 51741749969 224770192128000 199 NB :=
  (chkN_sound [] sk_nil 2 51741749969 224770192128000 199 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 265314959 1152460800000 201 NB :=
  (chkN_sound [] sk_nil 2 265314959 1152460800000 201 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 281313851 1221608448000 213 NB :=
  (chkN_sound [] sk_nil 2 281313851 1221608448000 213 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 76156059161 330531519744000 241 NB :=
  (chkN_sound [] sk_nil 2 76156059161 330531519744000 241 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 321311081 1394477568000 243 NB :=
  (chkN_sound [] sk_nil 2 321311081 1394477568000 243 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 3 1333241 5762304000 25 NB :=
  (good_split (chkN_sound [(2, 10560601961, 46161817344000, 91), (2, 13600391441, 59369018112000, 103), (2, 145323269, 633853440000, 111), (2, 22879748801, 99647523072000, 133), (2, 201319391, 875870208000, 153), (2, 5159500013213, 22442445388800000, 159)] (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))))) 3 1333241 5762304000 25 159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 51741749969, 224770192128000, 199), (2, 265314959, 1152460800000, 201), (2, 281313851, 1221608448000, 213), (2, 76156059161, 330531519744000, 241), (2, 321311081, 1394477568000, 243)] (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 sk_nil))))) 3 1333241 5762304000 159 249 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1333241 5762304000 249 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 2 76876009301 335942323200000 111 NB :=
  (good_split (chkN_sound [] sk_nil 2 76876009301 335942323200000 111 1495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76876009301 335942323200000 1495 NB (by decide +kernel) rfl (by decide)))

private theorem near164 : Good 2 89571130103 390914703360000 129 NB :=
  (chkN_sound [] sk_nil 2 89571130103 390914703360000 129 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 114961371707 500859463680000 165 NB :=
  (chkN_sound [] sk_nil 2 114961371707 500859463680000 165 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 136119906377 592480097280000 195 NB :=
  (chkN_sound [] sk_nil 2 136119906377 592480097280000 195 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 140351613311 610804224000000 201 NB :=
  (chkN_sound [] sk_nil 2 140351613311 610804224000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 148815027179 647452477440000 213 NB :=
  (chkN_sound [] sk_nil 2 148815027179 647452477440000 213 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 169973561849 739073111040000 243 NB :=
  (chkN_sound [] sk_nil 2 169973561849 739073111040000 243 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 191132096519 830693744640000 273 NB :=
  (chkN_sound [] sk_nil 2 191132096519 830693744640000 273 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 195363803453 849017871360000 279 NB :=
  (chkN_sound [] sk_nil 2 195363803453 849017871360000 279 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 199595510387 867341998080000 285 NB :=
  (chkN_sound [] sk_nil 2 199595510387 867341998080000 285 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 3 705284489 3054021120000 25 NB :=
  (good_split (chkN_sound [(2, 76876009301, 335942323200000, 111), (2, 89571130103, 390914703360000, 129), (2, 114961371707, 500859463680000, 165), (2, 136119906377, 592480097280000, 195), (2, 140351613311, 610804224000000, 201), (2, 148815027179, 647452477440000, 213), (2, 169973561849, 739073111040000, 243), (2, 191132096519, 830693744640000, 273), (2, 195363803453, 849017871360000, 279), (2, 199595510387, 867341998080000, 285)] (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 sk_nil)))))))))) 3 705284489 3054021120000 25 285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 705284489 3054021120000 285 NB (by decide +kernel) rfl (by decide)))

private theorem near174 : Good 2 2125022165357 9272039812992000 133 NB :=
  (chkN_sound [] sk_nil 2 2125022165357 9272039812992000 133 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 2417009943803 10536408878400000 151 NB :=
  (chkN_sound [] sk_nil 2 2417009943803 10536408878400000 151 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 2449453030297 10676894330112000 153 NB :=
  (chkN_sound [] sk_nil 2 2449453030297 10676894330112000 153 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 2546782289779 11098350685248000 159 NB :=
  (chkN_sound [] sk_nil 2 2546782289779 11098350685248000 159 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 2644111549261 11519807040384000 165 NB :=
  (chkN_sound [] sk_nil 2 2644111549261 11519807040384000 165 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 3422745625117 14891457881472000 213 NB :=
  (chkN_sound [] sk_nil 2 3422745625117 14891457881472000 213 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 3682290317069 16015341495168000 229 NB :=
  (chkN_sound [] sk_nil 2 3682290317069 16015341495168000 229 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 3876948836033 16858254205440000 241 NB :=
  (chkN_sound [] sk_nil 2 3876948836033 16858254205440000 241 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 3909391922527 16998739657152000 243 NB :=
  (chkN_sound [] sk_nil 2 3909391922527 16998739657152000 243 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 4266265873961 18544079625984000 265 NB :=
  (chkN_sound [] sk_nil 2 4266265873961 18544079625984000 265 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 3 16221543247 70242725856000 25 NB :=
  (good_split (chkN_sound [(2, 2125022165357, 9272039812992000, 133), (2, 2417009943803, 10536408878400000, 151), (2, 2449453030297, 10676894330112000, 153), (2, 2546782289779, 11098350685248000, 159), (2, 2644111549261, 11519807040384000, 165)] (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 sk_nil))))) 3 16221543247 70242725856000 25 167 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3422745625117, 14891457881472000, 213), (2, 3682290317069, 16015341495168000, 229), (2, 3876948836033, 16858254205440000, 241), (2, 3909391922527, 16998739657152000, 243), (2, 4266265873961, 18544079625984000, 265)] (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 sk_nil))))) 3 16221543247 70242725856000 167 267 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16221543247 70242725856000 267 NB (by decide +kernel) rfl (by decide))))

private theorem near185 : Good 2 505595535809 2199183321600000 69 NB :=
  (chkN_sound [] sk_nil 2 505595535809 2199183321600000 69 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 8474137763 36828325440000 73 NB :=
  (chkN_sound [] sk_nil 2 8474137763 36828325440000 73 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 122716139 533013120000 75 NB :=
  (chkN_sound [] sk_nil 2 122716139 533013120000 75 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 132802397 576230400000 81 NB :=
  (chkN_sound [] sk_nil 2 132802397 576230400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 828819759677 3596830156800000 81 NB :=
  (chkN_sound [] sk_nil 2 828819759677 3596830156800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 11580705227 50225682240000 85 NB :=
  (chkN_sound [] sk_nil 2 11580705227 50225682240000 85 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 13315541603 57702271680000 91 NB :=
  (chkN_sound [] sk_nil 2 13315541603 57702271680000 91 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 17148319643 74211272640000 103 NB :=
  (chkN_sound [] sk_nil 2 17148319643 74211272640000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 3 1681043 7202880000 31 NB :=
  (good_split (chkN_sound [(2, 505595535809, 2199183321600000, 69), (2, 8474137763, 36828325440000, 73), (2, 122716139, 533013120000, 75), (2, 132802397, 576230400000, 81), (2, 828819759677, 3596830156800000, 81), (2, 11580705227, 50225682240000, 85), (2, 13315541603, 57702271680000, 91), (2, 17148319643, 74211272640000, 103)] (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil)))))))) 3 1681043 7202880000 31 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1681043 7202880000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near194 : Good 2 111686815877 485185996800000 81 NB :=
  (chkN_sound [] sk_nil 2 111686815877 485185996800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 11198370488123 48585312754560000 91 NB :=
  (chkN_sound [] sk_nil 2 11198370488123 48585312754560000 91 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 14421736819763 62485891562880000 103 NB :=
  (chkN_sound [] sk_nil 2 14421736819763 62485891562880000 103 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 154099530767 667130745600000 111 NB :=
  (chkN_sound [] sk_nil 2 154099530767 667130745600000 111 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 179547159701 776297594880000 129 NB :=
  (chkN_sound [] sk_nil 2 179547159701 776297594880000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 3 1413757163 6064824960000 31 NB :=
  (good_split (chkN_sound [(2, 111686815877, 485185996800000, 81), (2, 11198370488123, 48585312754560000, 91), (2, 14421736819763, 62485891562880000, 103), (2, 154099530767, 667130745600000, 111), (2, 179547159701, 776297594880000, 129)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 sk_nil))))) 3 1413757163 6064824960000 31 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1413757163 6064824960000 143 NB (by decide +kernel) rfl (by decide)))

private theorem near200 : Good 2 3238917660433 14070413114880000 81 NB :=
  (chkN_sound [] sk_nil 2 3238917660433 14070413114880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 4140894730427 17939776721472000 103 NB :=
  (chkN_sound [] sk_nil 2 4140894730427 17939776721472000 103 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 4468886392243 19346818032960000 111 NB :=
  (chkN_sound [] sk_nil 2 4468886392243 19346818032960000 111 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 5206867631329 22512660983808000 129 NB :=
  (chkN_sound [] sk_nil 2 5206867631329 22512660983808000 129 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 5370863462237 23216181639552000 133 NB :=
  (chkN_sound [] sk_nil 2 5370863462237 23216181639552000 133 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 5616857208599 24271462623168000 139 NB :=
  (chkN_sound [] sk_nil 2 5616857208599 24271462623168000 139 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 6108844701323 26382024590400000 151 NB :=
  (chkN_sound [] sk_nil 2 6108844701323 26382024590400000 151 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 3 40998957727 175880163936000 31 NB :=
  (chkN_sound [(2, 3238917660433, 14070413114880000, 81), (2, 4140894730427, 17939776721472000, 103), (2, 4468886392243, 19346818032960000, 111), (2, 5206867631329, 22512660983808000, 129), (2, 5370863462237, 23216181639552000, 133), (2, 5616857208599, 24271462623168000, 139), (2, 6108844701323, 26382024590400000, 151)] (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil))))))) 3 40998957727 175880163936000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 2 84457919 368787456000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 84457919 368787456000 49 1089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 84457919 368787456000 1089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 2 3969522193 17340693504000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 3969522193 17340693504000 49 1231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3969522193 17340693504000 1231 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 2 369061339283 1605147402240000 61 NB :=
  (chkN_sound [] sk_nil 2 369061339283 1605147402240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 120397459 522448896000 69 NB :=
  (chkN_sound [] sk_nil 2 120397459 522448896000 69 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 540464193451 2345795543040000 69 NB :=
  (chkN_sound [] sk_nil 2 540464193451 2345795543040000 69 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 9058561057 39283547136000 73 NB :=
  (chkN_sound [] sk_nil 2 9058561057 39283547136000 73 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 131179321 568547328000 75 NB :=
  (chkN_sound [] sk_nil 2 131179321 568547328000 75 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 9576090433 41511638016000 75 NB :=
  (chkN_sound [] sk_nil 2 9576090433 41511638016000 75 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 141961183 614645760000 81 NB :=
  (chkN_sound [] sk_nil 2 141961183 614645760000 81 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 885979743103 3836618833920000 81 NB :=
  (chkN_sound [] sk_nil 2 885979743103 3836618833920000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 3 1796977 7683072000 33 NB :=
  (good_split (chkN_sound [(2, 84457919, 368787456000, 49), (2, 3969522193, 17340693504000, 49), (2, 369061339283, 1605147402240000, 61), (2, 120397459, 522448896000, 69), (2, 540464193451, 2345795543040000, 69), (2, 9058561057, 39283547136000, 73), (2, 131179321, 568547328000, 75), (2, 9576090433, 41511638016000, 75), (2, 141961183, 614645760000, 81), (2, 885979743103, 3836618833920000, 81)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 sk_nil)))))))))) 3 1796977 7683072000 33 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1796977 7683072000 81 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 2 123055187983 538103395296000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 123055187983 538103395296000 49 1769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 123055187983 538103395296000 1769 NB (by decide +kernel) rfl (by decide)))

private theorem near220 : Good 2 4066558951 17642734272000 75 NB :=
  (chkN_sound [] sk_nil 2 4066558951 17642734272000 75 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 4400796673 19073226240000 81 NB :=
  (chkN_sound [] sk_nil 2 4400796673 19073226240000 81 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 383760611143 1662470082144000 85 NB :=
  (chkN_sound [] sk_nil 2 383760611143 1662470082144000 85 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 568259833687 2456393124384000 103 NB :=
  (chkN_sound [] sk_nil 2 568259833687 2456393124384000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near224 : Good 3 55706287 238415328000 33 NB :=
  (good_split (chkN_sound [(2, 123055187983, 538103395296000, 49), (2, 4066558951, 17642734272000, 75), (2, 4400796673, 19073226240000, 81), (2, 383760611143, 1662470082144000, 85), (2, 568259833687, 2456393124384000, 103)] (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 sk_nil))))) 3 55706287 238415328000 33 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 55706287 238415328000 109 NB (by decide +kernel) rfl (by decide)))

private theorem near225 : Good 2 3907963151911 16955236182720000 75 NB :=
  (chkN_sound [] sk_nil 2 3907963151911 16955236182720000 75 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 5406907922507 23370730954560000 103 NB :=
  (chkN_sound [] sk_nil 2 5406907922507 23370730954560000 103 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 5835177856963 25203729460800000 111 NB :=
  (chkN_sound [] sk_nil 2 5835177856963 25203729460800000 111 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 6049312824191 26120228713920000 115 NB :=
  (chkN_sound [] sk_nil 2 6049312824191 26120228713920000 115 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 6798785209489 29327976099840000 129 NB :=
  (chkN_sound [] sk_nil 2 6798785209489 29327976099840000 129 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 7012920176717 30244475352960000 133 NB :=
  (chkN_sound [] sk_nil 2 7012920176717 30244475352960000 133 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 3 53533741807 229124813280000 33 NB :=
  (chkN_sound [(2, 3907963151911, 16955236182720000, 75), (2, 5406907922507, 23370730954560000, 103), (2, 5835177856963, 25203729460800000, 111), (2, 6049312824191, 26120228713920000, 115), (2, 6798785209489, 29327976099840000, 129), (2, 7012920176717, 30244475352960000, 133)] (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 sk_nil)))))) 3 53533741807 229124813280000 33 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 92225497 401440512000 45 NB :=
  (chkN_sound [] sk_nil 2 92225497 401440512000 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 10465837335499 45488328376128000 49 NB :=
  (chkN_sound [] sk_nil 2 10465837335499 45488328376128000 49 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 126541961 547418880000 61 NB :=
  (chkN_sound [] sk_nil 2 126541961 547418880000 61 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 7465975699 32306837568000 61 NB :=
  (chkN_sound [] sk_nil 2 7465975699 32306837568000 61 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 440492566241 1906112540160000 61 NB :=
  (chkN_sound [] sk_nil 2 440492566241 1906112540160000 61 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 25989061408219 112460648993088000 61 NB :=
  (chkN_sound [] sk_nil 2 25989061408219 112460648993088000 61 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 143700193 620408064000 69 NB :=
  (chkN_sound [] sk_nil 2 143700193 620408064000 69 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 645070166377 2785632207360000 69 NB :=
  (chkN_sound [] sk_nil 2 645070166377 2785632207360000 69 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 43219701147259 186637367016768000 69 NB :=
  (chkN_sound [] sk_nil 2 43219701147259 186637367016768000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 2144779 9123648000 39 NB :=
  (good_split (chkN_sound [(2, 92225497, 401440512000, 45), (2, 10465837335499, 45488328376128000, 49), (2, 126541961, 547418880000, 61), (2, 7465975699, 32306837568000, 61), (2, 440492566241, 1906112540160000, 61), (2, 25989061408219, 112460648993088000, 61), (2, 143700193, 620408064000, 69), (2, 645070166377, 2785632207360000, 69), (2, 43219701147259, 186637367016768000, 69)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil))))))))) 3 2144779 9123648000 39 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2144779 9123648000 71 NB (by decide +kernel) rfl (by decide)))

private theorem near242 : Good 2 10220920731931 44260367468160000 61 NB :=
  (chkN_sound [] sk_nil 2 10220920731931 44260367468160000 61 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 196725564217 849959047680000 69 NB :=
  (chkN_sound [] sk_nil 2 196725564217 849959047680000 69 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 14801396555491 63909420746880000 73 NB :=
  (chkN_sound [] sk_nil 2 14801396555491 63909420746880000 73 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 15647022861379 67534246097280000 75 NB :=
  (chkN_sound [] sk_nil 2 15647022861379 67534246097280000 75 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 231959993629 999951820800000 81 NB :=
  (chkN_sound [] sk_nil 2 231959993629 999951820800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 20227498684939 87158300580480000 85 NB :=
  (chkN_sound [] sk_nil 2 20227498684939 87158300580480000 85 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 23257659614371 100132675455360000 91 NB :=
  (chkN_sound [] sk_nil 2 23257659614371 100132675455360000 91 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 296556447551 1274938571520000 103 NB :=
  (chkN_sound [] sk_nil 2 296556447551 1274938571520000 103 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 29952201202651 128781295121280000 103 NB :=
  (chkN_sound [] sk_nil 2 29952201202651 128781295121280000 103 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 31150171802659 133906048202880000 105 NB :=
  (chkN_sound [] sk_nil 2 31150171802659 133906048202880000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 3 2936202451 12499397760000 39 NB :=
  (good_split (chkN_sound [(2, 10220920731931, 44260367468160000, 61), (2, 196725564217, 849959047680000, 69), (2, 14801396555491, 63909420746880000, 73), (2, 15647022861379, 67534246097280000, 75), (2, 231959993629, 999951820800000, 81), (2, 20227498684939, 87158300580480000, 85), (2, 23257659614371, 100132675455360000, 91), (2, 296556447551, 1274938571520000, 103), (2, 29952201202651, 128781295121280000, 103), (2, 31150171802659, 133906048202880000, 105)] (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 sk_nil)))))))))) 3 2936202451 12499397760000 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2936202451 12499397760000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near253 : Good 3 108639490687 462477957216000 39 NB :=
  (chkN_sound [] sk_nil 3 108639490687 462477957216000 39 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 8676674461 37407917184000 61 NB :=
  (chkN_sound [] sk_nil 2 8676674461 37407917184000 61 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 30203503798741 130217593570944000 61 NB :=
  (chkN_sound [] sk_nil 2 30203503798741 130217593570944000 61 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 167002927 718367232000 69 NB :=
  (chkN_sound [] sk_nil 2 167002927 718367232000 69 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 749676139303 3225468871680000 69 NB :=
  (chkN_sound [] sk_nil 2 749676139303 3225468871680000 69 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 12565100821 54014877312000 73 NB :=
  (chkN_sound [] sk_nil 2 12565100821 54014877312000 73 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 63340673238661 272289757153920000 73 NB :=
  (chkN_sound [] sk_nil 2 63340673238661 272289757153920000 73 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 181958413 781752576000 75 NB :=
  (chkN_sound [] sk_nil 2 181958413 781752576000 75 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 13282964149 57078502272000 75 NB :=
  (chkN_sound [] sk_nil 2 13282964149 57078502272000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 3 2492581 10564224000 45 NB :=
  (good_split (chkN_sound [(2, 8676674461, 37407917184000, 61), (2, 30203503798741, 130217593570944000, 61), (2, 167002927, 718367232000, 69), (2, 749676139303, 3225468871680000, 69), (2, 12565100821, 54014877312000, 73), (2, 63340673238661, 272289757153920000, 73), (2, 181958413, 781752576000, 75), (2, 13282964149, 57078502272000, 75)] (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 sk_nil)))))))) 3 2492581 10564224000 45 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2492581 10564224000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 3 107180983 454501728000 45 NB :=
  (chkN_sound [] sk_nil 3 107180983 454501728000 45 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 4608782269 19543814400000 45 NB :=
  (chkN_sound [] sk_nil 3 4608782269 19543814400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 2724449 11524608000 49 NB :=
  (chkN_sound [] sk_nil 3 2724449 11524608000 49 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 128049103 541896672000 49 NB :=
  (chkN_sound [] sk_nil 3 128049103 541896672000 49 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 201783127 850179936000 61 NB :=
  (chkN_sound [] sk_nil 3 201783127 850179936000 61 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 702407065087 2959490762976000 61 NB :=
  (chkN_sound [] sk_nil 3 702407065087 2959490762976000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 4 57967 240096000 17 NB :=
  (good_split (chkN_sound [(3, 1101373, 4801920000, 21), (3, 20926087, 91476576000, 21), (3, 397595653, 1738295040000, 21), (3, 1333241, 5762304000, 25), (3, 705284489, 3054021120000, 25), (3, 16221543247, 70242725856000, 25), (3, 1681043, 7202880000, 31), (3, 1413757163, 6064824960000, 31), (3, 40998957727, 175880163936000, 31), (3, 1796977, 7683072000, 33), (3, 55706287, 238415328000, 33), (3, 53533741807, 229124813280000, 33)] (sk_cons near98 (sk_cons near149 (sk_cons near150 (sk_cons near162 (sk_cons near173 (sk_cons near184 (sk_cons near193 (sk_cons near199 (sk_cons near207 (sk_cons near218 (sk_cons near224 (sk_cons near231 sk_nil)))))))))))) 4 57967 240096000 17 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2144779, 9123648000, 39), (3, 2936202451, 12499397760000, 39), (3, 108639490687, 462477957216000, 39), (3, 2492581, 10564224000, 45), (3, 107180983, 454501728000, 45), (3, 4608782269, 19543814400000, 45), (3, 2724449, 11524608000, 49), (3, 128049103, 541896672000, 49), (3, 201783127, 850179936000, 61), (3, 702407065087, 2959490762976000, 61)] (sk_cons near241 (sk_cons near252 (sk_cons near253 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil)))))))))) 4 57967 240096000 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 57967 240096000 61 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 2 67193665357 293904846080000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 67193665357 293904846080000 363 2083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67193665357 293904846080000 2083 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 2 68310457579 298776197120000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 68310457579 298776197120000 369 2089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 68310457579 298776197120000 2089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 2 69427249801 303647548160000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 69427249801 303647548160000 375 2095 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 69427249801 303647548160000 2095 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 2 71288570171 311766466560000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 71288570171 311766466560000 385 2105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 71288570171 311766466560000 2105 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 2 73894418689 323132952320000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 73894418689 323132952320000 399 2119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73894418689 323132952320000 2119 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 2 74638946837 326380519680000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 74638946837 326380519680000 403 2123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 74638946837 326380519680000 2123 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 2 76128003133 332875654400000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 76128003133 332875654400000 411 2131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76128003133 332875654400000 2131 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 2 78361587577 342618356480000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 78361587577 342618356480000 423 2143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 78361587577 342618356480000 2143 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 2 81339700169 355608625920000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 81339700169 355608625920000 439 2113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 81339700169 355608625920000 2113 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near279 : Good 2 81711964243 357232409600000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 81711964243 357232409600000 441 2079 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 81711964243 357232409600000 2079 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near280 : Good 2 82456492391 360479976960000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 82456492391 360479976960000 445 2057 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 82456492391 360479976960000 2057 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near281 : Good 2 83573284613 365351328000000 451 NB :=
  (good_split (chkN_sound [] sk_nil 2 83573284613 365351328000000 451 2015 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 83573284613 365351328000000 2015 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 2 85062340909 371846462720000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 85062340909 371846462720000 459 1903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85062340909 371846462720000 1903 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 2 86179133131 376717813760000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 86179133131 376717813760000 465 1869 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 86179133131 376717813760000 1869 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 2 89157245723 389708083200000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 89157245723 389708083200000 481 1769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 89157245723 389708083200000 1769 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near285 : Good 2 90646302019 396203217920000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 90646302019 396203217920000 489 1713 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 90646302019 396203217920000 1713 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 2 91390830167 399450785280000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 91390830167 399450785280000 493 1719 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 91390830167 399450785280000 1719 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 2 92879886463 405945920000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 92879886463 405945920000000 501 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 92879886463 405945920000000 1659 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 2 94741206833 414064838400000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 94741206833 414064838400000 511 1669 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 94741206833 414064838400000 1669 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 2 96974791277 423807540480000 523 NB :=
  (good_split (chkN_sound [] sk_nil 2 96974791277 423807540480000 523 1775 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 96974791277 423807540480000 1775 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 97347055351 425431324160000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 97347055351 425431324160000 525 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 97347055351 425431324160000 1593 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 98091583499 428678891520000 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 98091583499 428678891520000 529 1623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98091583499 428678891520000 1623 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 98463847573 430302675200000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 98463847573 430302675200000 531 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98463847573 430302675200000 1593 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 100697432017 440045377280000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 100697432017 440045377280000 543 1543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100697432017 440045377280000 1543 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 2 101814224239 444916728320000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 101814224239 444916728320000 549 1539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 101814224239 444916728320000 1539 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 2 102558752387 448164295680000 553 NB :=
  (good_split (chkN_sound [] sk_nil 2 102558752387 448164295680000 553 1581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102558752387 448164295680000 1581 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 103675544609 453035646720000 559 NB :=
  (good_split (chkN_sound [] sk_nil 2 103675544609 453035646720000 559 1713 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 103675544609 453035646720000 1713 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 2 104792336831 457906997760000 565 NB :=
  (good_split (chkN_sound [] sk_nil 2 104792336831 457906997760000 565 1545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 104792336831 457906997760000 1545 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 2 107398185349 469273483520000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 107398185349 469273483520000 579 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 107398185349 469273483520000 1503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 2 109631769793 479016185600000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 109631769793 479016185600000 591 1495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 109631769793 479016185600000 1495 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 2 111493090163 487135104000000 601 NB :=
  (good_split (chkN_sound [] sk_nil 2 111493090163 487135104000000 601 1505 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 111493090163 487135104000000 1505 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near301 : Good 2 114098938681 498501589760000 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 114098938681 498501589760000 615 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 114098938681 498501589760000 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near302 : Good 2 114843466829 501749157120000 619 NB :=
  (good_split (chkN_sound [] sk_nil 2 114843466829 501749157120000 619 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 114843466829 501749157120000 1491 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 2 115215730903 503372940800000 621 NB :=
  (good_split (chkN_sound [] sk_nil 2 115215730903 503372940800000 621 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 115215730903 503372940800000 1461 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 2 117449315347 513115642880000 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 117449315347 513115642880000 633 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 117449315347 513115642880000 1449 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near305 : Good 2 119310635717 521234561280000 643 NB :=
  (good_split (chkN_sound [] sk_nil 2 119310635717 521234561280000 643 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 119310635717 521234561280000 1487 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 2 121544220161 530977263360000 655 NB :=
  (good_split (chkN_sound [] sk_nil 2 121544220161 530977263360000 655 1473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 121544220161 530977263360000 1473 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 2 122661012383 535848614400000 661 NB :=
  (good_split (chkN_sound [] sk_nil 2 122661012383 535848614400000 661 1469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 122661012383 535848614400000 1469 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 2 123033276457 537472398080000 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 123033276457 537472398080000 663 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 123033276457 537472398080000 1435 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near309 : Good 2 124150068679 542343749120000 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 124150068679 542343749120000 669 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 124150068679 542343749120000 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 2 125266860901 547215100160000 675 NB :=
  (good_split (chkN_sound [] sk_nil 2 125266860901 547215100160000 675 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 125266860901 547215100160000 1425 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near311 : Good 2 126011389049 550462667520000 679 NB :=
  (good_split (chkN_sound [] sk_nil 2 126011389049 550462667520000 679 1473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 126011389049 550462667520000 1473 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near312 : Good 2 128617237567 561829153280000 693 NB :=
  (good_split (chkN_sound [] sk_nil 2 128617237567 561829153280000 693 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 128617237567 561829153280000 1425 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near313 : Good 2 130850822011 571571855360000 705 NB :=
  (good_split (chkN_sound [] sk_nil 2 130850822011 571571855360000 705 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 130850822011 571571855360000 1425 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near314 : Good 2 131967614233 576443206400000 711 NB :=
  (good_split (chkN_sound [] sk_nil 2 131967614233 576443206400000 711 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 131967614233 576443206400000 1413 NB (by decide +kernel) rfl (by decide)))

private theorem near315 : Good 2 133828934603 584562124800000 721 NB :=
  (chkN_sound [] sk_nil 2 133828934603 584562124800000 721 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 136062519047 594304826880000 733 NB :=
  (chkN_sound [] sk_nil 2 136062519047 594304826880000 733 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 2 136434783121 595928610560000 735 NB :=
  (good_split (chkN_sound [] sk_nil 2 136434783121 595928610560000 735 1423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 136434783121 595928610560000 1423 NB (by decide +kernel) rfl (by decide)))

private theorem near318 : Good 2 137551575343 600799961600000 741 NB :=
  (chkN_sound [] sk_nil 2 137551575343 600799961600000 741 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 138296103491 604047528960000 745 NB :=
  (chkN_sound [] sk_nil 2 138296103491 604047528960000 745 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 139785159787 610542663680000 753 NB :=
  (chkN_sound [] sk_nil 2 139785159787 610542663680000 753 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 140901952009 615414014720000 759 NB :=
  (chkN_sound [] sk_nil 2 140901952009 615414014720000 759 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 141646480157 618661582080000 763 NB :=
  (chkN_sound [] sk_nil 2 141646480157 618661582080000 763 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 143880064601 628404284160000 775 NB :=
  (chkN_sound [] sk_nil 2 143880064601 628404284160000 775 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 146485913119 639770769920000 789 NB :=
  (chkN_sound [] sk_nil 2 146485913119 639770769920000 789 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 148719497563 649513472000000 801 NB :=
  (chkN_sound [] sk_nil 2 148719497563 649513472000000 801 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 152069874229 664127525120000 819 NB :=
  (chkN_sound [] sk_nil 2 152069874229 664127525120000 819 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 152814402377 667375092480000 823 NB :=
  (chkN_sound [] sk_nil 2 152814402377 667375092480000 823 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 153186666451 668998876160000 825 NB :=
  (chkN_sound [] sk_nil 2 153186666451 668998876160000 825 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 154303458673 673870227200000 831 NB :=
  (chkN_sound [] sk_nil 2 154303458673 673870227200000 831 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 156537043117 683612929280000 843 NB :=
  (chkN_sound [] sk_nil 2 156537043117 683612929280000 843 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 158398363487 691731847680000 853 NB :=
  (chkN_sound [] sk_nil 2 158398363487 691731847680000 853 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 159887419783 698226982400000 861 NB :=
  (chkN_sound [] sk_nil 2 159887419783 698226982400000 861 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 163237796449 712841035520000 879 NB :=
  (chkN_sound [] sk_nil 2 163237796449 712841035520000 879 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 167332701263 730702656000000 901 NB :=
  (chkN_sound [] sk_nil 2 167332701263 730702656000000 901 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 167704965337 732326439680000 903 NB :=
  (chkN_sound [] sk_nil 2 167704965337 732326439680000 903 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 168821757559 737197790720000 909 NB :=
  (chkN_sound [] sk_nil 2 168821757559 737197790720000 909 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 171055342003 746940492800000 921 NB :=
  (chkN_sound [] sk_nil 2 171055342003 746940492800000 921 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 172916662373 755059411200000 931 NB :=
  (chkN_sound [] sk_nil 2 172916662373 755059411200000 931 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 175150246817 764802113280000 943 NB :=
  (chkN_sound [] sk_nil 2 175150246817 764802113280000 943 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 181851000149 794030219520000 979 NB :=
  (chkN_sound [] sk_nil 2 181851000149 794030219520000 979 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 182967792371 798901570560000 985 NB :=
  (chkN_sound [] sk_nil 2 182967792371 798901570560000 985 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 184084584593 803772921600000 991 NB :=
  (chkN_sound [] sk_nil 2 184084584593 803772921600000 991 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 184456848667 805396705280000 993 NB :=
  (chkN_sound [] sk_nil 2 184456848667 805396705280000 993 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 185573640889 810268056320000 999 NB :=
  (chkN_sound [] sk_nil 2 185573640889 810268056320000 999 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 186690433111 815139407360000 1005 NB :=
  (chkN_sound [] sk_nil 2 186690433111 815139407360000 1005 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 187807225333 820010758400000 1011 NB :=
  (chkN_sound [] sk_nil 2 187807225333 820010758400000 1011 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 191902130147 837872378880000 1033 NB :=
  (chkN_sound [] sk_nil 2 191902130147 837872378880000 1033 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 192274394221 839496162560000 1035 NB :=
  (chkN_sound [] sk_nil 2 192274394221 839496162560000 1035 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 3 186132037 811891840000 21 NB :=
  (good_split (chkN_sound [(2, 67193665357, 293904846080000, 363), (2, 68310457579, 298776197120000, 369), (2, 69427249801, 303647548160000, 375), (2, 71288570171, 311766466560000, 385), (2, 73894418689, 323132952320000, 399), (2, 74638946837, 326380519680000, 403), (2, 76128003133, 332875654400000, 411), (2, 78361587577, 342618356480000, 423), (2, 81339700169, 355608625920000, 439), (2, 81711964243, 357232409600000, 441)] (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 sk_nil)))))))))) 3 186132037 811891840000 21 441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 82456492391, 360479976960000, 445), (2, 83573284613, 365351328000000, 451), (2, 85062340909, 371846462720000, 459), (2, 86179133131, 376717813760000, 465), (2, 89157245723, 389708083200000, 481), (2, 90646302019, 396203217920000, 489), (2, 91390830167, 399450785280000, 493), (2, 92879886463, 405945920000000, 501), (2, 94741206833, 414064838400000, 511), (2, 96974791277, 423807540480000, 523)] (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 sk_nil)))))))))) 3 186132037 811891840000 441 523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 97347055351, 425431324160000, 525), (2, 98091583499, 428678891520000, 529), (2, 98463847573, 430302675200000, 531), (2, 100697432017, 440045377280000, 543), (2, 101814224239, 444916728320000, 549), (2, 102558752387, 448164295680000, 553), (2, 103675544609, 453035646720000, 559), (2, 104792336831, 457906997760000, 565), (2, 107398185349, 469273483520000, 579), (2, 109631769793, 479016185600000, 591)] (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil)))))))))) 3 186132037 811891840000 523 591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 111493090163, 487135104000000, 601), (2, 114098938681, 498501589760000, 615), (2, 114843466829, 501749157120000, 619), (2, 115215730903, 503372940800000, 621), (2, 117449315347, 513115642880000, 633), (2, 119310635717, 521234561280000, 643), (2, 121544220161, 530977263360000, 655), (2, 122661012383, 535848614400000, 661), (2, 123033276457, 537472398080000, 663), (2, 124150068679, 542343749120000, 669)] (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 sk_nil)))))))))) 3 186132037 811891840000 591 669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 125266860901, 547215100160000, 675), (2, 126011389049, 550462667520000, 679), (2, 128617237567, 561829153280000, 693), (2, 130850822011, 571571855360000, 705), (2, 131967614233, 576443206400000, 711), (2, 133828934603, 584562124800000, 721), (2, 136062519047, 594304826880000, 733), (2, 136434783121, 595928610560000, 735), (2, 137551575343, 600799961600000, 741), (2, 138296103491, 604047528960000, 745)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 sk_nil)))))))))) 3 186132037 811891840000 669 745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 139785159787, 610542663680000, 753), (2, 140901952009, 615414014720000, 759), (2, 141646480157, 618661582080000, 763), (2, 143880064601, 628404284160000, 775), (2, 146485913119, 639770769920000, 789), (2, 148719497563, 649513472000000, 801), (2, 152069874229, 664127525120000, 819), (2, 152814402377, 667375092480000, 823), (2, 153186666451, 668998876160000, 825), (2, 154303458673, 673870227200000, 831)] (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 sk_nil)))))))))) 3 186132037 811891840000 745 831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 156537043117, 683612929280000, 843), (2, 158398363487, 691731847680000, 853), (2, 159887419783, 698226982400000, 861), (2, 163237796449, 712841035520000, 879), (2, 167332701263, 730702656000000, 901), (2, 167704965337, 732326439680000, 903), (2, 168821757559, 737197790720000, 909), (2, 171055342003, 746940492800000, 921), (2, 172916662373, 755059411200000, 931), (2, 175150246817, 764802113280000, 943)] (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil)))))))))) 3 186132037 811891840000 831 943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 181851000149, 794030219520000, 979), (2, 182967792371, 798901570560000, 985), (2, 184084584593, 803772921600000, 991), (2, 184456848667, 805396705280000, 993), (2, 185573640889, 810268056320000, 999), (2, 186690433111, 815139407360000, 1005), (2, 187807225333, 820010758400000, 1011), (2, 191902130147, 837872378880000, 1033), (2, 192274394221, 839496162560000, 1035)] (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 sk_nil))))))))) 3 186132037 811891840000 943 1035 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186132037 811891840000 1035 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near350 : Good 2 22757090629 99375561216000 103 NB :=
  (chkN_sound [] sk_nil 2 22757090629 99375561216000 103 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 24559632461 107169722880000 111 NB :=
  (chkN_sound [] sk_nil 2 24559632461 107169722880000 111 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 25460903377 111066803712000 115 NB :=
  (chkN_sound [] sk_nil 2 25460903377 111066803712000 115 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 28615351583 124706586624000 129 NB :=
  (chkN_sound [] sk_nil 2 28615351583 124706586624000 129 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 3634149651041 15838710771456000 129 NB :=
  (chkN_sound [] sk_nil 2 3634149651041 15838710771456000 129 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 29516622499 128603667456000 133 NB :=
  (chkN_sound [] sk_nil 2 29516622499 128603667456000 133 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 3866677547369 16848054706944000 133 NB :=
  (chkN_sound [] sk_nil 2 3866677547369 16848054706944000 133 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 33572341621 146140531200000 151 NB :=
  (chkN_sound [] sk_nil 2 33572341621 146140531200000 151 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 34022977079 148089071616000 153 NB :=
  (chkN_sound [] sk_nil 2 34022977079 148089071616000 153 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 35374883453 153934692864000 159 NB :=
  (chkN_sound [] sk_nil 2 35374883453 153934692864000 159 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 5553856702121 24168721049856000 159 NB :=
  (chkN_sound [] sk_nil 2 5553856702121 24168721049856000 159 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 43486321697 189008420352000 195 NB :=
  (chkN_sound [] sk_nil 2 43486321697 189008420352000 195 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 44838228071 194854041600000 201 NB :=
  (chkN_sound [] sk_nil 2 44838228071 194854041600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 8922807386129 38776928548608000 201 NB :=
  (chkN_sound [] sk_nil 2 8922807386129 38776928548608000 201 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 47542040819 206545284096000 213 NB :=
  (chkN_sound [] sk_nil 2 47542040819 206545284096000 213 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 51147124483 222133607424000 229 NB :=
  (chkN_sound [] sk_nil 2 51147124483 222133607424000 229 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near366 : Good 3 225317729 974270208000 25 NB :=
  (good_split (chkN_sound [(2, 22757090629, 99375561216000, 103), (2, 24559632461, 107169722880000, 111), (2, 25460903377, 111066803712000, 115), (2, 28615351583, 124706586624000, 129), (2, 3634149651041, 15838710771456000, 129), (2, 29516622499, 128603667456000, 133), (2, 3866677547369, 16848054706944000, 133), (2, 33572341621, 146140531200000, 151), (2, 34022977079, 148089071616000, 153), (2, 35374883453, 153934692864000, 159), (2, 5553856702121, 24168721049856000, 159)] (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil))))))))))) 3 225317729 974270208000 25 159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 43486321697, 189008420352000, 195), (2, 44838228071, 194854041600000, 201), (2, 8922807386129, 38776928548608000, 201), (2, 47542040819, 206545284096000, 213), (2, 51147124483, 222133607424000, 229)] (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 sk_nil))))) 3 225317729 974270208000 159 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 225317729 974270208000 231 NB (by decide +kernel) rfl (by decide))))

private theorem near367 : Good 2 988939105427 4312363508160000 61 NB :=
  (chkN_sound [] sk_nil 2 988939105427 4312363508160000 61 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 19034449889 82812967680000 69 NB :=
  (chkN_sound [] sk_nil 2 19034449889 82812967680000 69 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 1432129281947 6226804466880000 73 NB :=
  (chkN_sound [] sk_nil 2 1432129281947 6226804466880000 73 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 20739027491 90119994240000 75 NB :=
  (chkN_sound [] sk_nil 2 20739027491 90119994240000 75 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 1513949006843 6579977417280000 75 NB :=
  (chkN_sound [] sk_nil 2 1513949006843 6579977417280000 75 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 22443605093 97427020800000 81 NB :=
  (chkN_sound [] sk_nil 2 22443605093 97427020800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 1957139183363 8491982700480000 85 NB :=
  (chkN_sound [] sk_nil 2 1957139183363 8491982700480000 85 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 2250326530907 9756098295360000 91 NB :=
  (chkN_sound [] sk_nil 2 2250326530907 9756098295360000 91 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 2673061776203 11577983584320000 99 NB :=
  (chkN_sound [] sk_nil 2 2673061776203 11577983584320000 99 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 28693722967 124219451520000 103 NB :=
  (chkN_sound [] sk_nil 2 28693722967 124219451520000 103 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 2898066019667 12547382441280000 103 NB :=
  (chkN_sound [] sk_nil 2 2898066019667 12547382441280000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near378 : Good 3 284096267 1217837760000 31 NB :=
  (good_split (chkN_sound [(2, 988939105427, 4312363508160000, 61), (2, 19034449889, 82812967680000, 69), (2, 1432129281947, 6226804466880000, 73), (2, 20739027491, 90119994240000, 75), (2, 1513949006843, 6579977417280000, 75), (2, 22443605093, 97427020800000, 81), (2, 1957139183363, 8491982700480000, 85), (2, 2250326530907, 9756098295360000, 91), (2, 2673061776203, 11577983584320000, 99), (2, 28693722967, 124219451520000, 103), (2, 2898066019667, 12547382441280000, 103)] (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 sk_nil))))))))))) 3 284096267 1217837760000 31 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 284096267 1217837760000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near379 : Good 3 238924960547 1025419393920000 31 NB :=
  (chkN_sound [] sk_nil 3 238924960547 1025419393920000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near380 : Good 2 14273388311 62353293312000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 14273388311 62353293312000 49 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14273388311 62353293312000 1215 NB (by decide +kernel) rfl (by decide)))

private theorem near381 : Good 2 1057141802353 4599854408704000 61 NB :=
  (chkN_sound [] sk_nil 2 1057141802353 4599854408704000 61 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 20347170571 88333832192000 69 NB :=
  (chkN_sound [] sk_nil 2 20347170571 88333832192000 69 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 21561927023 93529939968000 73 NB :=
  (chkN_sound [] sk_nil 2 21561927023 93529939968000 73 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 1530896818633 6641924764672000 73 NB :=
  (chkN_sound [] sk_nil 2 1530896818633 6641924764672000 73 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 22169305249 96127993856000 75 NB :=
  (chkN_sound [] sk_nil 2 22169305249 96127993856000 75 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 1618359283177 7018642578432000 75 NB :=
  (chkN_sound [] sk_nil 2 1618359283177 7018642578432000 75 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 23991439927 103922155520000 81 NB :=
  (chkN_sound [] sk_nil 2 23991439927 103922155520000 81 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 2092114299457 9058114880512000 85 NB :=
  (chkN_sound [] sk_nil 2 2092114299457 9058114880512000 85 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 27028331057 116912424960000 91 NB :=
  (chkN_sound [] sk_nil 2 27028331057 116912424960000 91 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 2405521464073 10406504848384000 91 NB :=
  (chkN_sound [] sk_nil 2 2405521464073 10406504848384000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 3 303689113 1299026944000 33 NB :=
  (good_split (chkN_sound [(2, 14273388311, 62353293312000, 49), (2, 1057141802353, 4599854408704000, 61), (2, 20347170571, 88333832192000, 69), (2, 21561927023, 93529939968000, 73), (2, 1530896818633, 6641924764672000, 73), (2, 22169305249, 96127993856000, 75), (2, 1618359283177, 7018642578432000, 75), (2, 23991439927, 103922155520000, 81), (2, 2092114299457, 9058114880512000, 85), (2, 27028331057, 116912424960000, 91), (2, 2405521464073, 10406504848384000, 91)] (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil))))))))))) 3 303689113 1299026944000 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 303689113 1299026944000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near392 : Good 2 442475037641 1934900633088000 49 NB :=
  (chkN_sound [] sk_nil 2 442475037641 1934900633088000 49 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 743734637737 3224834388480000 81 NB :=
  (chkN_sound [] sk_nil 2 743734637737 3224834388480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 1026165512827 4434147284160000 111 NB :=
  (chkN_sound [] sk_nil 2 1026165512827 4434147284160000 111 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 1063822962839 4595389003584000 115 NB :=
  (chkN_sound [] sk_nil 2 1063822962839 4595389003584000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 3 9414362503 40310429856000 33 NB :=
  (good_split (chkN_sound [(2, 442475037641, 1934900633088000, 49), (2, 743734637737, 3224834388480000, 81), (2, 1026165512827, 4434147284160000, 111), (2, 1063822962839, 4595389003584000, 115)] (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 sk_nil)))) 3 9414362503 40310429856000 33 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9414362503 40310429856000 125 NB (by decide +kernel) rfl (by decide)))

private theorem near397 : Good 2 17035979597 74044535808000 49 NB :=
  (chkN_sound [] sk_nil 2 17035979597 74044535808000 49 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 21385591409 92555669760000 61 NB :=
  (chkN_sound [] sk_nil 2 21385591409 92555669760000 61 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 1261749893131 5462327110336000 61 NB :=
  (chkN_sound [] sk_nil 2 1261749893131 5462327110336000 61 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 22110526711 95640858752000 63 NB :=
  (chkN_sound [] sk_nil 2 22110526711 95640858752000 63 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 24285332617 104896425728000 69 NB :=
  (chkN_sound [] sk_nil 2 24285332617 104896425728000 69 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 25735203221 111066803712000 73 NB :=
  (chkN_sound [] sk_nil 2 25735203221 111066803712000 73 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 1827199428691 7887285658048000 73 NB :=
  (chkN_sound [] sk_nil 2 1827199428691 7887285658048000 73 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 1931590112179 8334638061888000 75 NB :=
  (chkN_sound [] sk_nil 2 1931590112179 8334638061888000 75 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 28634944429 123407559680000 81 NB :=
  (chkN_sound [] sk_nil 2 28634944429 123407559680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 2497039647739 10756511420608000 85 NB :=
  (chkN_sound [] sk_nil 2 2497039647739 10756511420608000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 3 362467651 1542594496000 39 NB :=
  (good_split (chkN_sound [(2, 17035979597, 74044535808000, 49), (2, 21385591409, 92555669760000, 61), (2, 1261749893131, 5462327110336000, 61), (2, 22110526711, 95640858752000, 63), (2, 24285332617, 104896425728000, 69), (2, 25735203221, 111066803712000, 73), (2, 1827199428691, 7887285658048000, 73), (2, 1931590112179, 8334638061888000, 75), (2, 28634944429, 123407559680000, 81), (2, 2497039647739, 10756511420608000, 85)] (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 sk_nil)))))))))) 3 362467651 1542594496000 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 362467651 1542594496000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near408 : Good 3 496218214219 2113354459520000 39 NB :=
  (chkN_sound [] sk_nil 3 496218214219 2113354459520000 39 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 28223494663 121459019264000 69 NB :=
  (chkN_sound [] sk_nil 2 28223494663 121459019264000 69 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 2123502038749 9132646551424000 73 NB :=
  (chkN_sound [] sk_nil 2 2123502038749 9132646551424000 73 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 30750971797 132175991552000 75 NB :=
  (chkN_sound [] sk_nil 2 30750971797 132175991552000 75 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 2244820941181 9650633545344000 75 NB :=
  (chkN_sound [] sk_nil 2 2244820941181 9650633545344000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 3 421246189 1786162048000 45 NB :=
  (good_split (chkN_sound [(2, 28223494663, 121459019264000, 69), (2, 2123502038749, 9132646551424000, 73), (2, 30750971797, 132175991552000, 75), (2, 2244820941181, 9650633545344000, 75)] (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))) 3 421246189 1786162048000 45 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 421246189 1786162048000 79 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 3 18113586127 76845562656000 45 NB :=
  (chkN_sound [] sk_nil 3 18113586127 76845562656000 45 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 3 460431881 1948540416000 49 NB :=
  (chkN_sound [] sk_nil 3 460431881 1948540416000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 4 9796423 40594592000 17 NB :=
  (good_split (chkN_sound [(3, 186132037, 811891840000, 21), (3, 225317729, 974270208000, 25), (3, 284096267, 1217837760000, 31), (3, 238924960547, 1025419393920000, 31), (3, 303689113, 1299026944000, 33), (3, 9414362503, 40310429856000, 33), (3, 362467651, 1542594496000, 39), (3, 496218214219, 2113354459520000, 39), (3, 421246189, 1786162048000, 45), (3, 18113586127, 76845562656000, 45)] (sk_cons near349 (sk_cons near366 (sk_cons near378 (sk_cons near379 (sk_cons near391 (sk_cons near396 (sk_cons near407 (sk_cons near408 (sk_cons near413 (sk_cons near414 sk_nil)))))))))) 4 9796423 40594592000 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 460431881, 1948540416000, 49)] (sk_cons near415 sk_nil) 4 9796423 40594592000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near417 : Good 2 5978355303557 26015032745472000 159 NB :=
  (chkN_sound [] sk_nil 2 5978355303557 26015032745472000 159 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 6206827480763 27002945381376000 165 NB :=
  (chkN_sound [] sk_nil 2 6206827480763 27002945381376000 165 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 6587614442773 28649466441216000 175 NB :=
  (chkN_sound [] sk_nil 2 6587614442773 28649466441216000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 3 38078696201 164652105984000 25 NB :=
  (good_split (chkN_sound [(2, 5978355303557, 26015032745472000, 159), (2, 6206827480763, 27002945381376000, 165), (2, 6587614442773, 28649466441216000, 175)] (sk_cons near417 (sk_cons near418 (sk_cons near419 sk_nil))) 3 38078696201 164652105984000 25 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38078696201 164652105984000 191 NB (by decide +kernel) rfl (by decide)))

private theorem near421 : Good 2 3504895645979 15230319803520000 75 NB :=
  (chkN_sound [] sk_nil 2 3504895645979 15230319803520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 3792969260717 16465210598400000 81 NB :=
  (chkN_sound [] sk_nil 2 3792969260717 16465210598400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 4849239181423 20993143512960000 103 NB :=
  (chkN_sound [] sk_nil 2 4849239181423 20993143512960000 103 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 5233337334407 22639664572800000 111 NB :=
  (chkN_sound [] sk_nil 2 5233337334407 22639664572800000 111 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 6097558178621 26344336957440000 129 NB :=
  (chkN_sound [] sk_nil 2 6097558178621 26344336957440000 129 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 6289607255113 27167597487360000 133 NB :=
  (chkN_sound [] sk_nil 2 6289607255113 27167597487360000 133 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 6577680869851 28402488282240000 139 NB :=
  (chkN_sound [] sk_nil 2 6577680869851 28402488282240000 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near428 : Good 3 48012269123 205815132480000 31 NB :=
  (good_split (chkN_sound [(2, 3504895645979, 15230319803520000, 75), (2, 3792969260717, 16465210598400000, 81), (2, 4849239181423, 20993143512960000, 103), (2, 5233337334407, 22639664572800000, 111), (2, 6097558178621, 26344336957440000, 129), (2, 6289607255113, 27167597487360000, 133), (2, 6577680869851, 28402488282240000, 139)] (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 sk_nil))))))) 3 48012269123 205815132480000 31 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 48012269123 205815132480000 143 NB (by decide +kernel) rfl (by decide)))

private theorem near429 : Good 2 3746612587081 16245674457088000 75 NB :=
  (chkN_sound [] sk_nil 2 3746612587081 16245674457088000 75 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 4054553347663 17562891304960000 81 NB :=
  (chkN_sound [] sk_nil 2 4054553347663 17562891304960000 81 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 4567787948633 19758252718080000 91 NB :=
  (chkN_sound [] sk_nil 2 4567787948633 19758252718080000 91 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 5183669469797 22392686413824000 103 NB :=
  (chkN_sound [] sk_nil 2 5183669469797 22392686413824000 103 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 5594257150573 24148975544320000 111 NB :=
  (chkN_sound [] sk_nil 2 5594257150573 24148975544320000 111 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 5799550990961 25027120109568000 115 NB :=
  (chkN_sound [] sk_nil 2 5799550990961 25027120109568000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 3 51323460097 219536141312000 33 NB :=
  (good_split (chkN_sound [(2, 3746612587081, 16245674457088000, 75), (2, 4054553347663, 17562891304960000, 81), (2, 4567787948633, 19758252718080000, 91), (2, 5183669469797, 22392686413824000, 103), (2, 5594257150573, 24148975544320000, 111), (2, 5799550990961, 25027120109568000, 115)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 sk_nil)))))) 3 51323460097 219536141312000 33 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51323460097 219536141312000 125 NB (by decide +kernel) rfl (by decide)))

private theorem near436 : Good 2 4104221212273 17727543410944000 69 NB :=
  (chkN_sound [] sk_nil 2 4104221212273 17727543410944000 69 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 4349249344349 18770340082176000 73 NB :=
  (chkN_sound [] sk_nil 2 4349249344349 18770340082176000 73 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 4839305608501 20855933424640000 81 NB :=
  (chkN_sound [] sk_nil 2 4839305608501 20855933424640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 5451875938691 23462925102720000 91 NB :=
  (chkN_sound [] sk_nil 2 5451875938691 23462925102720000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near440 : Good 3 61257033019 260699167808000 39 NB :=
  (good_split (chkN_sound [(2, 4104221212273, 17727543410944000, 69), (2, 4349249344349, 18770340082176000, 73), (2, 4839305608501, 20855933424640000, 81), (2, 5451875938691, 23462925102720000, 91)] (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 sk_nil)))) 3 61257033019 260699167808000 39 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 61257033019 260699167808000 95 NB (by decide +kernel) rfl (by decide)))

private theorem near441 : Good 3 71190605941 301862194304000 45 NB :=
  (chkN_sound [] sk_nil 3 71190605941 301862194304000 45 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 4 1655595487 6860504416000 17 NB :=
  (chkN_sound [(3, 38078696201, 164652105984000, 25), (3, 48012269123, 205815132480000, 31), (3, 51323460097, 219536141312000, 33), (3, 61257033019, 260699167808000, 39), (3, 71190605941, 301862194304000, 45)] (sk_cons near420 (sk_cons near428 (sk_cons near435 (sk_cons near440 (sk_cons near441 sk_nil))))) 4 1655595487 6860504416000 17 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 4 279795637303 1159425264672000 17 NB :=
  (chkN_sound [] sk_nil 4 279795637303 1159425264672000 17 NB (by decide +kernel) rfl (by decide))

private theorem seed3 {b : ℕ} (hb : 1 ≤ b)
    (h : 2187 * (7 ^ 3 * 13 ^ b) * 17 ^ 4 < NB) : Seed 3 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 3 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4459) (s := 18368000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57967) (s := 240096000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near269 (by decide +kernel)
  · exact seed_of_checks (u := 753571) (s := 3122560000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9796423) (s := 40594592000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near416 (by decide +kernel)
  · exact seed_of_checks (u := 127353499) (s := 527731008000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1655595487) (s := 6860504416000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near442 (by decide +kernel)
  · exact seed_of_checks (u := 21522741331) (s := 89186558720000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 279795637303) (s := 1159425264672000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near443 (by decide +kernel)
  · exact seed_of_checks (u := 3637343284939) (s := 15072528442048000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 2187 * (7 ^ a * 13 ^ b) := by
  rw [show 2187 * (7 ^ a * 13 ^ b) = 3 ^ 7 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma7 (a b : ℕ) :
    ∑ d ∈ (2187 * (7 ^ a * 13 ^ b)).divisors, d = 3280 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 2187 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 2187) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (2187 : ℕ) = 3 ^ 7 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haeq : a = 3)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 2187 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨81, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (2187 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 2187]
    exact cov3 ha hb 4
  have small : 2187 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 2187 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      2187 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  subst a
  obtain ⟨hg, hl⟩ := seed3 hb small
  exact core_gen hu0 (sigma7 3 b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd7

open Odd7

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, haeq⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 7 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ((by decide : 1 ≤ 3).trans ha) hb (haeq rfl).symm hq1 hq2 hq3 hq4 (by omega)
    h12 h23 h34 he1 he2 he3 he4 hn hW hdef


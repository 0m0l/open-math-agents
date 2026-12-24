import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
The ratios 13/9 and 7/6 combined with 23,29,31,37,41 imply the first
free prime p is 17 or 19. Prove interval coverage with margin 56 at
3087·p. Lift through powers of p and 7 using divisors of 3087 and 9,
respectively. For the remaining four primes check the conditions for
lifting and exclude the 22 small gaps common to the initial 3087 base
by gcd divisibility and a last-prime search. There are 118 exponent
pairs (a,b) left by the size bound.

Adapted from S105 by @adammcarter, PR #242664, with first-prime splitting,
common exceptional excesses and a gcd divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FivePrimes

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

private def Ds : List ℕ := [2, 5, 6, 14, 15, 18, 23, 26, 27, 35, 36, 39, 42, 43, 44, 45, 46, 47, 48, 51, 54, 55]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (9 * u) + D ∧ 9 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (9 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (9 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (9 * (u * T)) + D ∧ 9 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (9 * (u * q ^ e * T)) + D := hW
        _ = 2 * (9 * (u * (q ^ e * T))) + D := by ring
    · calc 9 * (u * (q ^ e * T)) = 9 * (u * q ^ e * T) := by ring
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (9 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 9 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (9 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (9 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (9 * u) * (q - 1) ^ ys.length)
          = 2 * (9 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 9 * u * q ^ ys.length ≤ 9 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 9 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (9 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (9 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (9 * (u * T)) := by
    rw [show 2 * (9 * (u * T)) = 2 * (9 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (9 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (9 * u))) 0) && Nat.blt s (2 * (9 * u))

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
  let m := 9 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (9 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (9 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (9 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (9 * u)) ∣ D)
    (hlt : s < 2 * (9 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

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
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (9 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 9 * u * q ^ e < NB := by
      calc 9 * u * q ^ e = 9 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (9 * u) - s) - 1) / (2 * (9 * u) - s)) = true then
        (s - D + (2 * (9 * u) - s) - 1) / (2 * (9 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (9 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 9 * (u * q ^ j * T) := by
          have hp : 0 < 9 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 9 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 9 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 9 * u * q ^ j * q ^ k' ≤ 9 * (u * q ^ e * T) := by
        calc 9 * u * q ^ j * q ^ k' ≤ 9 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 9 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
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
        exact eLoop_sound hk hq hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := Ds_pos hD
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
  intro _ hdef D hD ys _ _ hsol
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 56 ≤ t → t + 56 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 56 ≤ t → t + 56 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 56 ≤ t → t < 56 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 112 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 56 ≤ t → t + 56 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 56 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 56 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 56 ≤ x := by
        have h0 : p * 56 = 56 * p := Nat.mul_comm p 56
        have : p * 56 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 56 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 112) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 56 ≤ t → t < 56 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 112 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 61 * q + 56 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (5 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 4) (by omega) (by omega)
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


private lemma sig3087 : ∑ d ∈ Nat.divisors 3087, d = 5200 := by
  rw [show (3087 : ℕ) = 3 ^ 2 * 7 ^ 3 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 3087 % d = 0 ∧ d < 3087) {N : ℕ}
    (hN : 3087 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (3087 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 3087 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 56)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{49}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 49}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 49}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 49}, small_sub (by decide) hN hN0, by decide⟩

private lemma sub3087 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 3087) : R ⊆ Nat.divisors 3087 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [17493, 7497, 5831, 3087, 2499, 1071, 1029, 833, 441, 357, 343, 153, 147, 119, 63, 51, 49, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (52479 % d) 0 && Nat.blt d 52479) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 56 && Nat.ble 41065 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 56 ≤ t → t ≤ 41065 → ∃ T ⊆ (52479 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (52479 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (52479 : ℕ).properDivisors, d = 41121 := by
  have h := propsum (N := 3087 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3087,
    show sigmaPE 17 1 = 18 by rfl, show 3087 * 17 ^ 1 = 52479 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 5200 * 18 = 41121 + 52479))

private lemma cov_base17 : Cov 52479 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 3087, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3087 (by decide), by decide⟩
  · exact ⟨{1}, sub3087 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub3087 (by decide), by decide⟩
  · exact ⟨{3}, sub3087 (by decide), by decide⟩
  · exact ⟨{21}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 7, 49}, sub3087 (by decide), by decide⟩
  · exact ⟨{7}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub3087 (by decide), by decide⟩
  · exact ⟨{9}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub3087 (by decide), by decide⟩
  · exact ⟨{147}, sub3087 (by decide), by decide⟩
  · exact ⟨{63}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub3087 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub3087 (by decide), by decide⟩
  · exact ⟨{49}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub3087 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (3087 * 17 ^ (k + 1))
  | 0 => by
    rw [show 3087 * 17 ^ (0 + 1) = 52479 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 52479) (N := 3087 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig3087]
      omega

private def baseL19 : List ℕ := [19551, 8379, 6517, 3087, 2793, 1197, 1029, 931, 441, 399, 343, 171, 147, 133, 63, 57, 49, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (58653 % d) 0 && Nat.blt d 58653) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 56 && Nat.ble 45291 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 56 ≤ t → t ≤ 45291 → ∃ T ⊆ (58653 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (58653 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (58653 : ℕ).properDivisors, d = 45347 := by
  have h := propsum (N := 3087 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3087,
    show sigmaPE 19 1 = 20 by rfl, show 3087 * 19 ^ 1 = 58653 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 5200 * 20 = 45347 + 58653))

private lemma cov_base19 : Cov 58653 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 3087, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3087 (by decide), by decide⟩
  · exact ⟨{1}, sub3087 (by decide), by decide⟩
  · exact ⟨{21}, sub3087 (by decide), by decide⟩
  · exact ⟨{3}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub3087 (by decide), by decide⟩
  · exact ⟨{3, 21}, sub3087 (by decide), by decide⟩
  · exact ⟨{63}, sub3087 (by decide), by decide⟩
  · exact ⟨{7}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub3087 (by decide), by decide⟩
  · exact ⟨{9}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub3087 (by decide), by decide⟩
  · exact ⟨{49}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub3087 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub3087 (by decide), by decide⟩
  · exact ⟨{147}, sub3087 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub3087 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub3087 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub3087 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub3087 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (3087 * 19 ^ (k + 1))
  | 0 => by
    rw [show 3087 * 19 ^ (0 + 1) = 58653 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 58653) (N := 3087 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig3087]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (x * x) (2 * NB)

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : x * x ≤ y * y := Nat.mul_le_mul h h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (9 * (u * q ^ e)) < s * sigmaPE q e ∧ 9 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (9 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 9 * u + 61 * q + 56 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (9 * (u * T)) < s * W ∧ 9 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (9 * (u * (q ^ e * T))) = 2 * (9 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 9 * (u * (q ^ e * T)) = 9 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 15 * u ≤ s) : 15 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 15 * (u * q ^ e) = (15 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 15 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : 2 * NB ≤ u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu100 : 100 ≤ u := by
        by_contra! hu
        have : u * u ≤ 99 * 99 := Nat.mul_le_mul (by omega) (by omega)
        exact (by decide : ¬ 2 * NB ≤ 99 * 99) (hNB.trans this)
      have huq : u ≤ 18 * q := by omega
      have h1 : u * u ≤ 2 * (9 * (u * T)) := by
        calc u * u ≤ u * (18 * T) := Nat.mul_le_mul_left _ (huq.trans (Nat.mul_le_mul_left 18 hqT))
          _ = 2 * (9 * (u * T)) := by ring
      omega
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
    have e1 : 2 * (9 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (9 * u) * (t - 1) ^ ys.length * T
          = 2 * (9 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 9 * u * t ^ ys.length ≤ 9 * u * T := Nat.mul_le_mul_left _ htT
      _ = 9 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 9 * u - 56) / 61 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    9 * u + 61 * q + 56 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 9 * u - 56) / 61 < q := by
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
      (if Nat.blt (s * se) (2 * (9 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 15 * u ≤ s)
    (hnext : ∀ u' s', 15 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 15 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  15 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 15 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 15 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 9 * u)
    (hs : ∑ d ∈ (9 * u).divisors, d = s) :
    ∑ d ∈ (9 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 9 * (u * q ^ e) = 9 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 9 * u) : ¬ q ∣ 9 * (u * p ^ k) := by
  rw [show 9 * (u * p ^ k) = 9 * u * p ^ k by ring]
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

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (hcov0 : Cov (9 * u0)) (h3087 : 3087 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 9 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 9 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 19 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (hlo19.trans hlo) g1)
  have hb2 : 91 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 19 * 21 * 23 * 25 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 9 * u0 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 9 * u0 ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 9 * (u0 * q1 ^ e1) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 9 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 9 * u0) (by omega)
  have hP1 := propsum (N := 9 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 56
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h3087 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 9 * u := fun u => ⟨3 * u, by ring⟩
  have L1 : 61 * q1 + 56 ≤ ∑ d ∈ (9 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 9 * u0 * q1 ^ e1 = 9 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 61 * q2 + 56 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 9 * (u0 * q1 ^ e1) * q2 ^ e2 = 9 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 61 * q3 + 56 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 61 * q4 + 56 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 2640520445133781 46661529387283200 25 NB :=
  (chkN_sound [] sk_nil 2 2640520445133781 46661529387283200 25 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 22490167 393260400 31 NB :=
  (chkN_sound [] sk_nil 2 22490167 393260400 31 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 652214843 11417660280 31 NB :=
  (chkN_sound [] sk_nil 2 652214843 11417660280 31 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 18914230447 331125256800 31 NB :=
  (chkN_sound [] sk_nil 2 18914230447 331125256800 31 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 548512682963 9602645555880 31 NB :=
  (chkN_sound [] sk_nil 2 548512682963 9602645555880 31 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 15906867805927 278476734229200 31 NB :=
  (chkN_sound [] sk_nil 2 15906867805927 278476734229200 31 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 13377675824784607 234198933880017600 31 NB :=
  (chkN_sound [] sk_nil 2 13377675824784607 234198933880017600 31 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 24041213 419477760 33 NB :=
  (chkN_sound [] sk_nil 2 24041213 419477760 33 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 745277603 13016919240 33 NB :=
  (chkN_sound [] sk_nil 2 745277603 13016919240 33 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 23103605693 403537605120 33 NB :=
  (chkN_sound [] sk_nil 2 23103605693 403537605120 33 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 716211776483 12509678867400 33 NB :=
  (chkN_sound [] sk_nil 2 716211776483 12509678867400 33 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 688279517200163 12021801811049160 33 NB :=
  (chkN_sound [] sk_nil 2 688279517200163 12021801811049160 33 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 21336665033205053 372675856155632640 33 NB :=
  (chkN_sound [] sk_nil 2 21336665033205053 372675856155632640 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 3 775523 13108680 21 NB :=
  (good_split (chkN_sound [(2, 2640520445133781, 46661529387283200, 25), (2, 22490167, 393260400, 31), (2, 652214843, 11417660280, 31), (2, 18914230447, 331125256800, 31), (2, 548512682963, 9602645555880, 31), (2, 15906867805927, 278476734229200, 31), (2, 13377675824784607, 234198933880017600, 31), (2, 24041213, 419477760, 33), (2, 745277603, 13016919240, 33), (2, 23103605693, 403537605120, 33), (2, 716211776483, 12509678867400, 33), (2, 688279517200163, 12021801811049160, 33), (2, 21336665033205053, 372675856155632640, 33)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 sk_nil))))))))))))) 3 775523 13108680 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 775523 13108680 33 NB (by decide +kernel) rfl (by decide)))

private theorem near14 : Good 2 427313173 7491610620 31 NB :=
  (chkN_sound [] sk_nil 2 427313173 7491610620 31 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 12392082017 217506428334 31 NB :=
  (chkN_sound [] sk_nil 2 12392082017 217506428334 31 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 359370378493 6307936142040 31 NB :=
  (chkN_sound [] sk_nil 2 359370378493 6307936142040 31 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 302230488312613 5304981787066260 31 NB :=
  (chkN_sound [] sk_nil 2 302230488312613 5304981787066260 31 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 456783047 7991051328 33 NB :=
  (chkN_sound [] sk_nil 2 456783047 7991051328 33 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 14160274457 247972311522 33 NB :=
  (chkN_sound [] sk_nil 2 14160274457 247972311522 33 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 438968508167 7687391377536 33 NB :=
  (chkN_sound [] sk_nil 2 438968508167 7687391377536 33 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 13608023753177 238309382423970 33 NB :=
  (chkN_sound [] sk_nil 2 13608023753177 238309382423970 33 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 13077310826803097 229015324500486498 33 NB :=
  (chkN_sound [] sk_nil 2 13077310826803097 229015324500486498 33 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 27615644262857 481016590002234 39 NB :=
  (chkN_sound [] sk_nil 2 27615644262857 481016590002234 39 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 37805816995851233 658511721202431798 39 NB :=
  (chkN_sound [] sk_nil 2 37805816995851233 658511721202431798 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 3 14734937 249720354 21 NB :=
  (good_split (chkN_sound [(2, 427313173, 7491610620, 31), (2, 12392082017, 217506428334, 31), (2, 359370378493, 6307936142040, 31), (2, 302230488312613, 5304981787066260, 31), (2, 456783047, 7991051328, 33), (2, 14160274457, 247972311522, 33), (2, 438968508167, 7687391377536, 33), (2, 13608023753177, 238309382423970, 33), (2, 13077310826803097, 229015324500486498, 33), (2, 27615644262857, 481016590002234, 39), (2, 37805816995851233, 658511721202431798, 39)] (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil))))))))))) 3 14734937 249720354 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14734937 249720354 39 NB (by decide +kernel) rfl (by decide)))

private theorem near26 : Good 2 235449558323 4133193021360 31 NB :=
  (chkN_sound [] sk_nil 2 235449558323 4133193021360 31 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 6828037191367 119867342961600 31 NB :=
  (chkN_sound [] sk_nil 2 6828037191367 119867342961600 31 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 198013078549643 3476157691228560 31 NB :=
  (chkN_sound [] sk_nil 2 198013078549643 3476157691228560 31 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 5742379277939647 100808577790970400 31 NB :=
  (chkN_sound [] sk_nil 2 5742379277939647 100808577790970400 31 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 8678877893 151850949120 33 NB :=
  (chkN_sound [] sk_nil 2 8678877893 151850949120 33 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 269045214683 4712124764880 33 NB :=
  (chkN_sound [] sk_nil 2 269045214683 4712124764880 33 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 8340401655173 146080613053440 33 NB :=
  (chkN_sound [] sk_nil 2 8340401655173 146080613053440 33 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 258552451310363 4528503749998800 33 NB :=
  (chkN_sound [] sk_nil 2 258552451310363 4528503749998800 33 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 470619152843 8176224541680 43 NB :=
  (chkN_sound [] sk_nil 2 470619152843 8176224541680 43 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 791110795929083 13744432758934800 43 NB :=
  (chkN_sound [] sk_nil 2 791110795929083 13744432758934800 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 279963803 4745342160 21 NB :=
  (good_split (chkN_sound [(2, 235449558323, 4133193021360, 31), (2, 6828037191367, 119867342961600, 31), (2, 198013078549643, 3476157691228560, 31), (2, 5742379277939647, 100808577790970400, 31), (2, 8678877893, 151850949120, 33), (2, 269045214683, 4712124764880, 33), (2, 8340401655173, 146080613053440, 33), (2, 258552451310363, 4528503749998800, 33), (2, 470619152843, 8176224541680, 43), (2, 791110795929083, 13744432758934800, 43)] (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil)))))))))) 3 279963803 4745342160 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 279963803 4745342160 43 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 2 129732706635973 2277496072533240 31 NB :=
  (chkN_sound [] sk_nil 2 129732706635973 2277496072533240 31 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 164898679967 2885189007168 33 NB :=
  (chkN_sound [] sk_nil 2 164898679967 2885189007168 33 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 5111859078977 89531021378682 33 NB :=
  (chkN_sound [] sk_nil 2 5111859078977 89531021378682 33 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 158467631448287 2775551824895616 33 NB :=
  (chkN_sound [] sk_nil 2 158467631448287 2775551824895616 33 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 4912496574896897 86042196733920570 33 NB :=
  (chkN_sound [] sk_nil 2 4912496574896897 86042196733920570 33 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 9969247578891377 173672239205504754 39 NB :=
  (chkN_sound [] sk_nil 2 9969247578891377 173672239205504754 39 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 8941763904017 155349395604702 43 NB :=
  (chkN_sound [] sk_nil 2 8941763904017 155349395604702 43 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 15031105122652577 261146120822075970 43 NB :=
  (chkN_sound [] sk_nil 2 15031105122652577 261146120822075970 43 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 228730427051 3967134884856 45 NB :=
  (chkN_sound [] sk_nil 2 228730427051 3967134884856 45 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 9835408363193 170676962205282 45 NB :=
  (chkN_sound [] sk_nil 2 9835408363193 170676962205282 45 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 422922559617299 7339199536983600 45 NB :=
  (chkN_sound [] sk_nil 2 422922559617299 7339199536983600 45 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 18185670063543857 315585670252451274 45 NB :=
  (chkN_sound [] sk_nil 2 18185670063543857 315585670252451274 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 3 5319312257 90162156474 21 NB :=
  (good_split (chkN_sound [(2, 129732706635973, 2277496072533240, 31), (2, 164898679967, 2885189007168, 33), (2, 5111859078977, 89531021378682, 33), (2, 158467631448287, 2775551824895616, 33), (2, 4912496574896897, 86042196733920570, 33), (2, 9969247578891377, 173672239205504754, 39), (2, 8941763904017, 155349395604702, 43), (2, 15031105122652577, 261146120822075970, 43), (2, 228730427051, 3967134884856, 45), (2, 9835408363193, 170676962205282, 45), (2, 422922559617299, 7339199536983600, 45), (2, 18185670063543857, 315585670252451274, 45)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 sk_nil)))))))))))) 3 5319312257 90162156474 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5319312257 90162156474 45 NB (by decide +kernel) rfl (by decide)))

private theorem near50 : Good 3 1920271724777 32548551595794 21 NB :=
  (chkN_sound [] sk_nil 3 1920271724777 32548551595794 21 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 902178151 15620303088 33 NB :=
  (chkN_sound [] sk_nil 2 902178151 15620303088 33 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 866993203111 15011614640880 33 NB :=
  (chkN_sound [] sk_nil 2 866993203111 15011614640880 33 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 833180468189671 14426162173258992 33 NB :=
  (chkN_sound [] sk_nil 2 833180468189671 14426162173258992 33 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 25828594513879801 447211027386759168 33 NB :=
  (chkN_sound [] sk_nil 2 25828594513879801 447211027386759168 33 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 34735267 597755808 39 NB :=
  (chkN_sound [] sk_nil 2 34735267 597755808 39 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 47552580523 818925456960 39 NB :=
  (chkN_sound [] sk_nil 2 47552580523 818925456960 39 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 1759445479351 30300257637936 39 NB :=
  (chkN_sound [] sk_nil 2 1759445479351 30300257637936 39 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 2408680861231519 41481053304090192 39 NB :=
  (chkN_sound [] sk_nil 2 2408680861231519 41481053304090192 39 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 1578107671 27103506768 43 NB :=
  (chkN_sound [] sk_nil 2 1578107671 27103506768 43 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 2652798994951 45561655554480 43 NB :=
  (chkN_sound [] sk_nil 2 2652798994951 45561655554480 43 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 938791 15730416 25 NB :=
  (chkN_sound [(2, 902178151, 15620303088, 33), (2, 866993203111, 15011614640880, 33), (2, 833180468189671, 14426162173258992, 33), (2, 25828594513879801, 447211027386759168, 33), (2, 34735267, 597755808, 39), (2, 47552580523, 818925456960, 39), (2, 1759445479351, 30300257637936, 39), (2, 2408680861231519, 41481053304090192, 39), (2, 1578107671, 27103506768, 43), (2, 2652798994951, 45561655554480, 43)] (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil)))))))))) 3 938791 15730416 25 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 3 496620439 8337120480 25 NB :=
  (chkN_sound [] sk_nil 3 496620439 8337120480 25 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 3 11422270097 191754426474 25 NB :=
  (chkN_sound [] sk_nil 3 11422270097 191754426474 25 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 3 995485813 16556262840 31 NB :=
  (chkN_sound [] sk_nil 3 995485813 16556262840 31 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 3 28869088577 480132277794 31 NB :=
  (chkN_sound [] sk_nil 3 28869088577 480132277794 31 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 3 704088201304453 11709946694000880 31 NB :=
  (chkN_sound [] sk_nil 3 704088201304453 11709946694000880 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 4 40817 655434 19 NB :=
  (good_split (chkN_sound [(3, 775523, 13108680, 21), (3, 14734937, 249720354, 21), (3, 279963803, 4745342160, 21), (3, 5319312257, 90162156474, 21), (3, 1920271724777, 32548551595794, 21), (3, 938791, 15730416, 25), (3, 496620439, 8337120480, 25), (3, 11422270097, 191754426474, 25), (3, 995485813, 16556262840, 31), (3, 28869088577, 480132277794, 31), (3, 704088201304453, 11709946694000880, 31)] (sk_cons near13 (sk_cons near25 (sk_cons near36 (sk_cons near49 (sk_cons near50 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 sk_nil))))))))))) 4 40817 655434 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 40817 655434 31 NB (by decide +kernel) rfl (by decide)))

private theorem near68 : Good 2 3689393241331 65409565475020 25 NB :=
  (chkN_sound [] sk_nil 2 3689393241331 65409565475020 25 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 382332839 6707274600 31 NB :=
  (chkN_sound [] sk_nil 2 382332839 6707274600 31 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 11087652331 194734539220 31 NB :=
  (chkN_sound [] sk_nil 2 11087652331 194734539220 31 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 321541917599 5647525213200 31 NB :=
  (chkN_sound [] sk_nil 2 321541917599 5647525213200 31 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 9324715610371 163778454758620 31 NB :=
  (chkN_sound [] sk_nil 2 9324715610371 163778454758620 31 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 270416752700759 4749575411575800 31 NB :=
  (chkN_sound [] sk_nil 2 270416752700759 4749575411575800 31 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 7842085828322011 137737687159274020 31 NB :=
  (chkN_sound [] sk_nil 2 7842085828322011 137737687159274020 31 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 408700621 7154426240 33 NB :=
  (chkN_sound [] sk_nil 2 408700621 7154426240 33 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 12669719251 222010789260 33 NB :=
  (chkN_sound [] sk_nil 2 12669719251 222010789260 33 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 392761296781 6882558042880 33 NB :=
  (chkN_sound [] sk_nil 2 392761296781 6882558042880 33 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 12175600200211 213359522905100 33 NB :=
  (chkN_sound [] sk_nil 2 12175600200211 213359522905100 33 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 11700751792402771 205038508666227340 33 NB :=
  (chkN_sound [] sk_nil 2 11700751792402771 205038508666227340 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 3 13183891 223575820 21 NB :=
  (good_split (chkN_sound [(2, 3689393241331, 65409565475020, 25), (2, 382332839, 6707274600, 31), (2, 11087652331, 194734539220, 31), (2, 321541917599, 5647525213200, 31), (2, 9324715610371, 163778454758620, 31), (2, 270416752700759, 4749575411575800, 31), (2, 7842085828322011, 137737687159274020, 31), (2, 408700621, 7154426240, 33), (2, 12669719251, 222010789260, 33), (2, 392761296781, 6882558042880, 33), (2, 12175600200211, 213359522905100, 33), (2, 11700751792402771, 205038508666227340, 33)] (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil)))))))))))) 3 13183891 223575820 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13183891 223575820 33 NB (by decide +kernel) rfl (by decide)))

private theorem near81 : Good 2 7264323941 127773581130 31 NB :=
  (chkN_sound [] sk_nil 2 7264323941 127773581130 31 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 210665394289 3709692972141 31 NB :=
  (chkN_sound [] sk_nil 2 210665394289 3709692972141 31 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 177169596597049 3119979563151711 31 NB :=
  (chkN_sound [] sk_nil 2 177169596597049 3119979563151711 31 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 5137918301314421 90479411590518990 31 NB :=
  (chkN_sound [] sk_nil 2 5137918301314421 90479411590518990 31 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 7765311799 136291819872 33 NB :=
  (chkN_sound [] sk_nil 2 7765311799 136291819872 33 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 240724665769 4229305535403 33 NB :=
  (chkN_sound [] sk_nil 2 240724665769 4229305535403 33 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 7462464638839 131112730716864 33 NB :=
  (chkN_sound [] sk_nil 2 7462464638839 131112730716864 33 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 231336403804009 4064498911342155 33 NB :=
  (chkN_sound [] sk_nil 2 231336403804009 4064498911342155 33 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 469465952468569 8204005173926991 39 NB :=
  (chkN_sound [] sk_nil 2 469465952468569 8204005173926991 39 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 421080294649 7338462676233 43 NB :=
  (chkN_sound [] sk_nil 2 421080294649 7338462676233 43 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 707835975304969 12336134641761255 43 NB :=
  (chkN_sound [] sk_nil 2 707835975304969 12336134641761255 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 250493929 4259119371 21 NB :=
  (good_split (chkN_sound [(2, 7264323941, 127773581130, 31), (2, 210665394289, 3709692972141, 31), (2, 177169596597049, 3119979563151711, 31), (2, 5137918301314421, 90479411590518990, 31), (2, 7765311799, 136291819872, 33), (2, 240724665769, 4229305535403, 33), (2, 7462464638839, 131112730716864, 33), (2, 231336403804009, 4064498911342155, 33), (2, 469465952468569, 8204005173926991, 39), (2, 421080294649, 7338462676233, 43), (2, 707835975304969, 12336134641761255, 43)] (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 sk_nil))))))))))) 3 250493929 4259119371 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 250493929 4259119371 43 NB (by decide +kernel) rfl (by decide)))

private theorem near93 : Good 2 4002642491491 70493903197640 31 NB :=
  (chkN_sound [] sk_nil 2 4002642491491 70493903197640 31 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 116076632253239 2044404127178400 31 NB :=
  (chkN_sound [] sk_nil 2 116076632253239 2044404127178400 31 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 3366222335343931 59287800622620440 31 NB :=
  (chkN_sound [] sk_nil 2 3366222335343931 59287800622620440 31 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 147540924181 2589902298880 33 NB :=
  (chkN_sound [] sk_nil 2 147540924181 2589902298880 33 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 4573768649611 80367905712120 33 NB :=
  (chkN_sound [] sk_nil 2 4573768649611 80367905712120 33 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 141786828137941 2491486011522560 33 NB :=
  (chkN_sound [] sk_nil 2 141786828137941 2491486011522560 33 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 4395391672276171 77236147291646200 33 NB :=
  (chkN_sound [] sk_nil 2 4395391672276171 77236147291646200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 3 4759384651 80934446840 21 NB :=
  (good_split (chkN_sound [(2, 4002642491491, 70493903197640, 31), (2, 116076632253239, 2044404127178400, 31), (2, 3366222335343931, 59287800622620440, 31), (2, 147540924181, 2589902298880, 33), (2, 4573768649611, 80367905712120, 33), (2, 141786828137941, 2491486011522560, 33), (2, 4395391672276171, 77236147291646200, 33)] (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil))))))) 3 4759384651 80934446840 21 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4759384651 80934446840 35 NB (by decide +kernel) rfl (by decide)))

private theorem near101 : Good 2 2803277559439 49208501400032 33 NB :=
  (chkN_sound [] sk_nil 2 2803277559439 49208501400032 33 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 86901604342609 1527001309069743 33 NB :=
  (chkN_sound [] sk_nil 2 86901604342609 1527001309069743 33 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 2693949734620879 47338578346830784 33 NB :=
  (chkN_sound [] sk_nil 2 2693949734620879 47338578346830784 33 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 83512441773247249 1467497466517423055 33 NB :=
  (chkN_sound [] sk_nil 2 83512441773247249 1467497466517423055 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 90428308369 1537765668751 21 NB :=
  (good_split (chkN_sound [(2, 2803277559439, 49208501400032, 33), (2, 86901604342609, 1527001309069743, 33), (2, 2693949734620879, 47338578346830784, 33), (2, 83512441773247249, 1467497466517423055, 33)] (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 sk_nil)))) 3 90428308369 1537765668751 21 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 90428308369 1537765668751 35 NB (by decide +kernel) rfl (by decide)))

private theorem near106 : Good 3 32644619321209 555133629994931 21 NB :=
  (chkN_sound [] sk_nil 3 32644619321209 555133629994931 21 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 15337028567 266412947112 33 NB :=
  (chkN_sound [] sk_nil 2 15337028567 266412947112 33 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 475447885577 8259069651456 33 NB :=
  (chkN_sound [] sk_nil 2 475447885577 8259069651456 33 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 14738884452887 256031427486120 33 NB :=
  (chkN_sound [] sk_nil 2 14738884452887 256031427486120 33 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 590499539 10195057392 39 NB :=
  (chkN_sound [] sk_nil 2 590499539 10195057392 39 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 808393868891 13967228627040 39 NB :=
  (chkN_sound [] sk_nil 2 808393868891 13967228627040 39 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 29910573148967 516787727491464 39 NB :=
  (chkN_sound [] sk_nil 2 29910573148967 516787727491464 39 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 40947574640935823 707482409130871608 39 NB :=
  (chkN_sound [] sk_nil 2 40947574640935823 707482409130871608 39 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 26827830407 462265365432 43 NB :=
  (chkN_sound [] sk_nil 2 26827830407 462265365432 43 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 45097582914167 777079347512520 43 NB :=
  (chkN_sound [] sk_nil 2 45097582914167 777079347512520 43 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 3 15959447 268290984 25 NB :=
  (chkN_sound [(2, 15337028567, 266412947112, 33), (2, 475447885577, 8259069651456, 33), (2, 14738884452887, 256031427486120, 33), (2, 590499539, 10195057392, 39), (2, 808393868891, 13967228627040, 39), (2, 29910573148967, 516787727491464, 39), (2, 40947574640935823, 707482409130871608, 39), (2, 26827830407, 462265365432, 43), (2, 45097582914167, 777079347512520, 43)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil))))))))) 3 15959447 268290984 25 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 15783893083 272002342612 45 NB :=
  (chkN_sound [] sk_nil 2 15783893083 272002342612 45 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 678707402569 11702282603739 45 NB :=
  (chkN_sound [] sk_nil 2 678707402569 11702282603739 45 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 29184418310467 503204333832200 45 NB :=
  (chkN_sound [] sk_nil 2 29184418310467 503204333832200 45 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 1254929987350081 21637792536656023 45 NB :=
  (chkN_sound [] sk_nil 2 1254929987350081 21637792536656023 45 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 53961989456053483 930425085258080412 45 NB :=
  (chkN_sound [] sk_nil 2 53961989456053483 930425085258080412 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 3 367067281 6181871423 25 NB :=
  (good_split (chkN_sound [(2, 15783893083, 272002342612, 45), (2, 678707402569, 11702282603739, 45), (2, 29184418310467, 503204333832200, 45), (2, 1254929987350081, 21637792536656023, 45), (2, 53961989456053483, 930425085258080412, 45)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 sk_nil))))) 3 367067281 6181871423 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 367067281 6181871423 45 NB (by decide +kernel) rfl (by decide)))

private theorem near123 : Good 3 8442547463 142194221520 25 NB :=
  (chkN_sound [] sk_nil 3 8442547463 142194221520 25 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 3 194178591649 3270478273751 25 NB :=
  (chkN_sound [] sk_nil 3 194178591649 3270478273751 25 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 3 490774505809 8188922737931 31 NB :=
  (chkN_sound [] sk_nil 3 490774505809 8188922737931 31 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 3 14232460668461 237478770578790 31 NB :=
  (chkN_sound [] sk_nil 3 14232460668461 237478770578790 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 4 693889 11178791 19 NB :=
  (good_split (chkN_sound [(3, 13183891, 223575820, 21), (3, 250493929, 4259119371, 21), (3, 4759384651, 80934446840, 21), (3, 90428308369, 1537765668751, 21), (3, 32644619321209, 555133629994931, 21), (3, 15959447, 268290984, 25), (3, 367067281, 6181871423, 25), (3, 8442547463, 142194221520, 25), (3, 194178591649, 3270478273751, 25), (3, 490774505809, 8188922737931, 31), (3, 14232460668461, 237478770578790, 31)] (sk_cons near80 (sk_cons near92 (sk_cons near100 (sk_cons near105 (sk_cons near106 (sk_cons near116 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil))))))))))) 4 693889 11178791 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 693889 11178791 31 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 2 215385227267 3774906579600 33 NB :=
  (chkN_sound [] sk_nil 2 215385227267 3774906579600 33 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 6676942045277 117025905484800 33 NB :=
  (chkN_sound [] sk_nil 2 6676942045277 117025905484800 33 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 206985203403587 3627806871546000 33 NB :=
  (chkN_sound [] sk_nil 2 206985203403587 3627806871546000 33 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 376756053107 6550014135600 43 NB :=
  (chkN_sound [] sk_nil 2 376756053107 6550014135600 43 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 633326925272867 11010733425666000 43 NB :=
  (chkN_sound [] sk_nil 2 633326925272867 11010733425666000 43 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 9637424321 167266756800 45 NB :=
  (chkN_sound [] sk_nil 2 9637424321 167266756800 45 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 414409245803 7196272059600 45 NB :=
  (chkN_sound [] sk_nil 2 414409245803 7196272059600 45 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 17819597569529 309443500080000 45 NB :=
  (chkN_sound [] sk_nil 2 17819597569529 309443500080000 45 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 766242695489747 13306074304957200 45 NB :=
  (chkN_sound [] sk_nil 2 766242695489747 13306074304957200 45 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 32948435906059121 572161198914676800 45 NB :=
  (chkN_sound [] sk_nil 2 32948435906059121 572161198914676800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 3 224126147 3801517200 21 NB :=
  (good_split (chkN_sound [(2, 215385227267, 3774906579600, 33), (2, 6676942045277, 117025905484800, 33), (2, 206985203403587, 3627806871546000, 33), (2, 376756053107, 6550014135600, 43), (2, 633326925272867, 11010733425666000, 43), (2, 9637424321, 167266756800, 45), (2, 414409245803, 7196272059600, 45), (2, 17819597569529, 309443500080000, 45), (2, 766242695489747, 13306074304957200, 45), (2, 32948435906059121, 572161198914676800, 45)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil)))))))))) 3 224126147 3801517200 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224126147 3801517200 45 NB (by decide +kernel) rfl (by decide)))

private theorem near139 : Good 2 3932718864668153 69109720902951300 33 NB :=
  (chkN_sound [] sk_nil 2 3932718864668153 69109720902951300 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 3 4258396793 72418902660 21 NB :=
  (good_split (chkN_sound [(2, 3932718864668153, 69109720902951300, 33)] (sk_cons near139 sk_nil) 3 4258396793 72418902660 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4258396793 72418902660 33 NB (by decide +kernel) rfl (by decide)))

private theorem near141 : Good 2 178729171799003 3105968803984800 49 NB :=
  (chkN_sound [] sk_nil 2 178729171799003 3105968803984800 49 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 3 80909539067 1376149226400 21 NB :=
  (chkN_sound [(2, 178729171799003, 3105968803984800, 49)] (sk_cons near141 sk_nil) 3 80909539067 1376149226400 21 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 3 1537281242273 26147025377460 21 NB :=
  (chkN_sound [] sk_nil 3 1537281242273 26147025377460 21 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 3 271310599 4561820640 25 NB :=
  (chkN_sound [] sk_nil 3 271310599 4561820640 25 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 4 11796113 190075860 19 NB :=
  (chkN_sound [(3, 224126147, 3801517200, 21), (3, 4258396793, 72418902660, 21), (3, 80909539067, 1376149226400, 21), (3, 1537281242273, 26147025377460, 21), (3, 271310599, 4561820640, 25)] (sk_cons near138 (sk_cons near140 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil))))) 4 11796113 190075860 19 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 3204331523659 56289699494860 31 NB :=
  (chkN_sound [] sk_nil 2 3204331523659 56289699494860 31 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 92925614186111 1632465911871600 31 NB :=
  (chkN_sound [] sk_nil 2 92925614186111 1632465911871600 31 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 2694842811397219 47341576070797060 31 NB :=
  (chkN_sound [] sk_nil 2 2694842811397219 47341576070797060 31 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 118114479469 2068048661120 33 NB :=
  (chkN_sound [] sk_nil 2 118114479469 2068048661120 33 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 3661548863539 64174135015380 33 NB :=
  (chkN_sound [] sk_nil 2 3661548863539 64174135015380 33 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 113508014769709 1989462811997440 33 NB :=
  (chkN_sound [] sk_nil 2 113508014769709 1989462811997440 33 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 3518748457860979 61673411798441300 33 NB :=
  (chkN_sound [] sk_nil 2 3518748457860979 61673411798441300 33 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 5216087819131 90929514568620 39 NB :=
  (chkN_sound [] sk_nil 2 5216087819131 90929514568620 39 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 7140824224390339 124484961252225860 39 NB :=
  (chkN_sound [] sk_nil 2 7140824224390339 124484961252225860 39 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 156215924459 2714313867720 43 NB :=
  (chkN_sound [] sk_nil 2 156215924459 2714313867720 43 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 6404852902819 111351495097180 43 NB :=
  (chkN_sound [] sk_nil 2 6404852902819 111351495097180 43 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 10766557729638739 187184577572227300 43 NB :=
  (chkN_sound [] sk_nil 2 10766557729638739 187184577572227300 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 3 3810144499 64626520660 21 NB :=
  (good_split (chkN_sound [(2, 3204331523659, 56289699494860, 31), (2, 92925614186111, 1632465911871600, 31), (2, 2694842811397219, 47341576070797060, 31), (2, 118114479469, 2068048661120, 33), (2, 3661548863539, 64174135015380, 33), (2, 113508014769709, 1989462811997440, 33), (2, 3518748457860979, 61673411798441300, 33), (2, 5216087819131, 90929514568620, 39), (2, 7140824224390339, 124484961252225860, 39), (2, 156215924459, 2714313867720, 43), (2, 6404852902819, 111351495097180, 43), (2, 10766557729638739, 187184577572227300, 43)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 sk_nil)))))))))))) 3 3810144499 64626520660 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3810144499 64626520660 43 NB (by decide +kernel) rfl (by decide)))

private theorem near159 : Good 2 2244175109911 39396326994336 33 NB :=
  (chkN_sound [] sk_nil 2 2244175109911 39396326994336 33 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 69569428407241 1222517272042989 33 NB :=
  (chkN_sound [] sk_nil 2 69569428407241 1222517272042989 33 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 121692205153561 2121245981601279 43 NB :=
  (chkN_sound [] sk_nil 2 121692205153561 2121245981601279 43 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 3112888055683 54169949617212 45 NB :=
  (chkN_sound [] sk_nil 2 3112888055683 54169949617212 45 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 133854186394369 2330538968758689 45 NB :=
  (chkN_sound [] sk_nil 2 133854186394369 2330538968758689 45 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 5755730014957867 100214406791842200 45 NB :=
  (chkN_sound [] sk_nil 2 5755730014957867 100214406791842200 45 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 3402459037607 59094490491504 49 NB :=
  (chkN_sound [] sk_nil 2 3402459037607 59094490491504 49 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 159915574767529 2778672188319261 49 NB :=
  (chkN_sound [] sk_nil 2 159915574767529 2778672188319261 49 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 3 72392745481 1231135218573 21 NB :=
  (chkN_sound [(2, 2244175109911, 39396326994336, 33), (2, 69569428407241, 1222517272042989, 33), (2, 121692205153561, 2121245981601279, 43), (2, 3112888055683, 54169949617212, 45), (2, 133854186394369, 2330538968758689, 45), (2, 5755730014957867, 100214406791842200, 45), (2, 3402459037607, 59094490491504, 49), (2, 159915574767529, 2778672188319261, 49)] (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 sk_nil)))))))) 3 72392745481 1231135218573 21 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 2312151897917659 40309241225179160 43 NB :=
  (chkN_sound [] sk_nil 2 2312151897917659 40309241225179160 43 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 59144873057977 1029371221072480 45 NB :=
  (chkN_sound [] sk_nil 2 59144873057977 1029371221072480 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 3 1375462164139 23394800478920 21 NB :=
  (good_split (chkN_sound [(2, 2312151897917659, 40309241225179160, 43), (2, 59144873057977, 1029371221072480, 45)] (sk_cons near168 (sk_cons near169 sk_nil)) 3 1375462164139 23394800478920 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1375462164139 23394800478920 45 NB (by decide +kernel) rfl (by decide)))

private theorem near171 : Good 3 26133781118641 444504440425513 21 NB :=
  (chkN_sound [] sk_nil 3 26133781118641 444504440425513 21 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 3 4612280183 77551824792 25 NB :=
  (chkN_sound [] sk_nil 3 4612280183 77551824792 25 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 3 106082444209 1786923296249 25 NB :=
  (chkN_sound [] sk_nil 3 106082444209 1786923296249 25 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 3 4890821799269 81623295593580 31 NB :=
  (chkN_sound [] sk_nil 3 4890821799269 81623295593580 31 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 3 141833832178801 2367078803539853 31 NB :=
  (chkN_sound [] sk_nil 3 141833832178801 2367078803539853 31 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 4 200533921 3231326033 19 NB :=
  (chkN_sound [(3, 3810144499, 64626520660, 21), (3, 72392745481, 1231135218573, 21), (3, 1375462164139, 23394800478920, 21), (3, 26133781118641, 444504440425513, 21), (3, 4612280183, 77551824792, 25), (3, 106082444209, 1786923296249, 25), (3, 4890821799269, 81623295593580, 31), (3, 141833832178801, 2367078803539853, 31)] (sk_cons near158 (sk_cons near167 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil)))))))) 4 200533921 3231326033 19 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 1851002488914691 32180604669340660 43 NB :=
  (chkN_sound [] sk_nil 2 1851002488914691 32180604669340660 43 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 47348665689073 821791413494480 45 NB :=
  (chkN_sound [] sk_nil 2 47348665689073 821791413494480 45 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 2035992624630139 35355707857842060 45 NB :=
  (chkN_sound [] sk_nil 2 2035992624630139 35355707857842060 45 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 1101131760211 18677077579420 21 NB :=
  (chkN_sound [(2, 1851002488914691, 32180604669340660, 43), (2, 47348665689073, 821791413494480, 45), (2, 2035992624630139, 35355707857842060, 45)] (sk_cons near177 (sk_cons near178 (sk_cons near179 sk_nil))) 3 1101131760211 18677077579420 21 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 3 20921503444009 355798327887951 21 NB :=
  (chkN_sound [] sk_nil 3 20921503444009 355798327887951 21 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 3 30657826376401 516421195070963 25 NB :=
  (chkN_sound [] sk_nil 3 30657826376401 516421195070963 25 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 3 1680674791901 28015616369130 31 NB :=
  (chkN_sound [] sk_nil 3 1680674791901 28015616369130 31 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 3 48739568965129 813386728583741 31 NB :=
  (chkN_sound [] sk_nil 3 48739568965129 813386728583741 31 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 4 57954303169 933853878971 19 NB :=
  (chkN_sound [(3, 1101131760211, 18677077579420, 21), (3, 20921503444009, 355798327887951, 21), (3, 30657826376401, 516421195070963, 25), (3, 1680674791901, 28015616369130, 31), (3, 48739568965129, 813386728583741, 31)] (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 sk_nil))))) 4 57954303169 933853878971 19 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 4 985223153873 15875515978920 19 NB :=
  (chkN_sound [] sk_nil 4 985223153873 15875515978920 19 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 4 16748793615841 269883771678053 19 NB :=
  (chkN_sound [] sk_nil 4 16748793615841 269883771678053 19 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 4 284729491469297 4588024118563314 19 NB :=
  (chkN_sound [] sk_nil 4 284729491469297 4588024118563314 19 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 3 6571537 110118528 25 NB :=
  (chkN_sound [] sk_nil 3 6571537 110118528 25 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 3 3476343073 58362819840 25 NB :=
  (chkN_sound [] sk_nil 3 3476343073 58362819840 25 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 3 6968400691 115899750720 31 NB :=
  (chkN_sound [] sk_nil 3 6968400691 115899750720 31 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 3 5860424981131 97471828003680 31 NB :=
  (chkN_sound [] sk_nil 3 5860424981131 97471828003680 31 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 4 285719 4588272 19 NB :=
  (chkN_sound [(3, 6571537, 110118528, 25), (3, 3476343073, 58362819840, 25), (3, 6968400691, 115899750720, 31), (3, 5860424981131, 97471828003680, 31)] (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil)))) 4 285719 4588272 19 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 3 111716129 1878132672 25 NB :=
  (chkN_sound [] sk_nil 3 111716129 1878132672 25 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 3 1359250141543 22894515527208 25 NB :=
  (chkN_sound [] sk_nil 3 1359250141543 22894515527208 25 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 3 4084924543 68160564888 31 NB :=
  (chkN_sound [] sk_nil 3 4084924543 68160564888 31 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 3 118462811747 1976734637280 31 NB :=
  (chkN_sound [] sk_nil 3 118462811747 1976734637280 31 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 3 3435421540663 57325382736648 31 NB :=
  (chkN_sound [] sk_nil 3 3435421540663 57325382736648 31 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 3 99627224679227 1662436177618320 31 NB :=
  (chkN_sound [] sk_nil 3 99627224679227 1662436177618320 31 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 2889189515697583 48210649229186808 31 NB :=
  (chkN_sound [] sk_nil 3 2889189515697583 48210649229186808 31 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 3 150573913 2504176896 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 2504176896 33 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 4667791303 77707739304 33 NB :=
  (chkN_sound [] sk_nil 3 4667791303 77707739304 33 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 3 144701530393 2409018173952 33 NB :=
  (chkN_sound [] sk_nil 3 144701530393 2409018173952 33 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 3 4485747442183 74679641648040 33 NB :=
  (chkN_sound [] sk_nil 3 4485747442183 74679641648040 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 4 4857223 78255528 19 NB :=
  (good_split (chkN_sound [(3, 111716129, 1878132672, 25), (3, 1359250141543, 22894515527208, 25), (3, 4084924543, 68160564888, 31), (3, 118462811747, 1976734637280, 31), (3, 3435421540663, 57325382736648, 31), (3, 99627224679227, 1662436177618320, 31), (3, 2889189515697583, 48210649229186808, 31), (3, 150573913, 2504176896, 33), (3, 4667791303, 77707739304, 33), (3, 144701530393, 2409018173952, 33), (3, 4485747442183, 74679641648040, 33)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 sk_nil))))))))))) 4 4857223 78255528 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4857223 78255528 33 NB (by decide +kernel) rfl (by decide)))

private theorem near206 : Good 4 82572791 1330598880 19 NB :=
  (chkN_sound [] sk_nil 4 82572791 1330598880 19 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 3 32285961281 542890460736 25 NB :=
  (chkN_sound [] sk_nil 3 32285961281 542890460736 25 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 4 1403737447 22620435864 19 NB :=
  (chkN_sound [(3, 32285961281, 542890460736, 25)] (sk_cons near207 sk_nil) 4 1403737447 22620435864 19 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 4 405680122183 6537310552968 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 6537310552968 19 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 4 6896562077111 111134279655360 19 NB :=
  (chkN_sound [] sk_nil 4 6896562077111 111134279655360 19 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 4 117241555310887 1889282754396024 19 NB :=
  (chkN_sound [] sk_nil 4 117241555310887 1889282754396024 19 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 36518602547 637866220680 33 NB :=
  (chkN_sound [] sk_nil 2 36518602547 637866220680 33 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 1132076678957 19774495203840 33 NB :=
  (chkN_sound [] sk_nil 2 1132076678957 19774495203840 33 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 33725696342807987 589102624483818120 33 NB :=
  (chkN_sound [] sk_nil 2 33725696342807987 589102624483818120 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 3 38000627 642362760 21 NB :=
  (good_split (chkN_sound [(2, 36518602547, 637866220680, 33), (2, 1132076678957, 19774495203840, 33), (2, 33725696342807987, 589102624483818120, 33)] (sk_cons near212 (sk_cons near213 (sk_cons near214 sk_nil))) 3 38000627 642362760 21 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 642362760 37 NB (by decide +kernel) rfl (by decide)))

private theorem near216 : Good 2 21509456900183 376704133633152 33 NB :=
  (chkN_sound [] sk_nil 2 21509456900183 376704133633152 33 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 1353166568879993 23571186752565738 39 NB :=
  (chkN_sound [] sk_nil 2 1353166568879993 23571186752565738 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 3 722011913 12237010578 21 NB :=
  (good_split (chkN_sound [(2, 21509456900183, 376704133633152, 33), (2, 1353166568879993, 23571186752565738, 39)] (sk_cons near216 (sk_cons near217 sk_nil)) 3 722011913 12237010578 21 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 722011913 12237010578 41 NB (by decide +kernel) rfl (by decide)))

private theorem near219 : Good 2 23060338489307 400658354843760 43 NB :=
  (chkN_sound [] sk_nil 2 23060338489307 400658354843760 43 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 38764429000525067 673516460975763600 43 NB :=
  (chkN_sound [] sk_nil 2 38764429000525067 673516460975763600 43 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 589883732921 10231554041280 45 NB :=
  (chkN_sound [] sk_nil 2 589883732921 10231554041280 45 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 25365000515603 440189359094160 45 NB :=
  (chkN_sound [] sk_nil 2 25365000515603 440189359094160 45 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 1090695022170929 18928374976368000 45 NB :=
  (chkN_sound [] sk_nil 2 1090695022170929 18928374976368000 45 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 644756638309 11161695317760 49 NB :=
  (chkN_sound [] sk_nil 2 644756638309 11161695317760 49 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 30303562000523 524832215253840 49 NB :=
  (chkN_sound [] sk_nil 2 30303562000523 524832215253840 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near226 : Good 3 13718226347 232535319120 21 NB :=
  (good_split (chkN_sound [(2, 23060338489307, 400658354843760, 43), (2, 38764429000525067, 673516460975763600, 43), (2, 589883732921, 10231554041280, 45), (2, 25365000515603, 440189359094160, 45), (2, 1090695022170929, 18928374976368000, 45), (2, 644756638309, 11161695317760, 49), (2, 30303562000523, 524832215253840, 49)] (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 sk_nil))))))) 3 13718226347 232535319120 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13718226347 232535319120 49 NB (by decide +kernel) rfl (by decide)))

private theorem near227 : Good 3 260646300593 4418203181418 21 NB :=
  (chkN_sound [] sk_nil 3 260646300593 4418203181418 21 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 3 24334401511 408542715360 25 NB :=
  (chkN_sound [] sk_nil 3 24334401511 408542715360 25 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 3 296076663184337 4970756979115434 25 NB :=
  (chkN_sound [] sk_nil 3 296076663184337 4970756979115434 25 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 4 2000033 32118138 19 NB :=
  (chkN_sound [(3, 38000627, 642362760, 21), (3, 722011913, 12237010578, 21), (3, 13718226347, 232535319120, 21), (3, 260646300593, 4418203181418, 21), (3, 24334401511, 408542715360, 25), (3, 296076663184337, 4970756979115434, 25)] (sk_cons near215 (sk_cons near218 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))) 4 2000033 32118138 19 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 20026330429 350587319680 33 NB :=
  (chkN_sound [] sk_nil 2 20026330429 350587319680 33 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 19245303542269 337265001532160 33 NB :=
  (chkN_sound [] sk_nil 2 19245303542269 337265001532160 33 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 596604409810339 10455226003350700 33 NB :=
  (chkN_sound [] sk_nil 2 596604409810339 10455226003350700 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near234 : Good 3 646010659 10955853740 21 NB :=
  (good_split (chkN_sound [(2, 20026330429, 350587319680, 33), (2, 19245303542269, 337265001532160, 33), (2, 596604409810339, 10455226003350700, 33)] (sk_cons near231 (sk_cons near232 (sk_cons near233 sk_nil))) 3 646010659 10955853740 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 646010659 10955853740 33 NB (by decide +kernel) rfl (by decide)))

private theorem near235 : Good 2 365660767303111 6424898279187648 33 NB :=
  (chkN_sound [] sk_nil 2 365660767303111 6424898279187648 33 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 11335483786396441 199172055363830835 33 NB :=
  (chkN_sound [] sk_nil 2 11335483786396441 199172055363830835 33 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 23003831670959881 402019685168760087 39 NB :=
  (chkN_sound [] sk_nil 2 23003831670959881 402019685168760087 39 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 20632934437801 359605630686081 43 NB :=
  (chkN_sound [] sk_nil 2 20632934437801 359605630686081 43 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 527790708403 9183196604868 45 NB :=
  (chkN_sound [] sk_nil 2 527790708403 9183196604868 45 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 22695000461329 395086163023071 45 NB :=
  (chkN_sound [] sk_nil 2 22695000461329 395086163023071 45 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 975885019837147 16988913719005800 45 NB :=
  (chkN_sound [] sk_nil 2 975885019837147 16988913719005800 45 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 41963055852997321 730523498626263147 45 NB :=
  (chkN_sound [] sk_nil 2 41963055852997321 730523498626263147 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 3 12274202521 208709013747 21 NB :=
  (good_split (chkN_sound [(2, 365660767303111, 6424898279187648, 33), (2, 11335483786396441, 199172055363830835, 33), (2, 23003831670959881, 402019685168760087, 39), (2, 20632934437801, 359605630686081, 43), (2, 527790708403, 9183196604868, 45), (2, 22695000461329, 395086163023071, 45), (2, 975885019837147, 16988913719005800, 45), (2, 41963055852997321, 730523498626263147, 45)] (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 sk_nil)))))))) 3 12274202521 208709013747 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12274202521 208709013747 47 NB (by decide +kernel) rfl (by decide)))

private theorem near244 : Good 2 392025754318219 6833450829835240 43 NB :=
  (chkN_sound [] sk_nil 2 392025754318219 6833450829835240 43 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 16073055927046979 280175450042298720 43 NB :=
  (chkN_sound [] sk_nil 2 16073055927046979 280175450042298720 43 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 10028023459657 174504838370720 45 NB :=
  (chkN_sound [] sk_nil 2 10028023459657 174504838370720 45 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 431205008765251 7507674068994840 45 NB :=
  (chkN_sound [] sk_nil 2 431205008765251 7507674068994840 45 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 18541815376905793 322833950985832000 45 NB :=
  (chkN_sound [] sk_nil 2 18541815376905793 322833950985832000 45 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 10960862851253 190368914586240 49 NB :=
  (chkN_sound [] sk_nil 2 10960862851253 190368914586240 49 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 515160554008891 8951305004607160 49 NB :=
  (chkN_sound [] sk_nil 2 515160554008891 8951305004607160 49 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 3 233209847899 3966019053880 21 NB :=
  (chkN_sound [(2, 392025754318219, 6833450829835240, 43), (2, 16073055927046979, 280175450042298720, 43), (2, 10028023459657, 174504838370720, 45), (2, 431205008765251, 7507674068994840, 45), (2, 18541815376905793, 322833950985832000, 45), (2, 10960862851253, 190368914586240, 49), (2, 515160554008891, 8951305004607160, 49)] (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil))))))) 3 233209847899 3966019053880 21 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 3 4430987110081 75354909816407 21 NB :=
  (chkN_sound [] sk_nil 3 4430987110081 75354909816407 21 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 782012903 13147024488 25 NB :=
  (chkN_sound [] sk_nil 3 782012903 13147024488 25 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 9514750990801 160262776301407 25 NB :=
  (chkN_sound [] sk_nil 3 9514750990801 160262776301407 25 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 4 34000561 547792687 19 NB :=
  (chkN_sound [(3, 646010659, 10955853740, 21), (3, 12274202521, 208709013747, 21), (3, 233209847899, 3966019053880, 21), (3, 4430987110081, 75354909816407, 21), (3, 782012903, 13147024488, 25), (3, 9514750990801, 160262776301407, 25)] (sk_cons near234 (sk_cons near243 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 sk_nil)))))) 4 34000561 547792687 19 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 20582375705595683 358826464999688400 39 NB :=
  (chkN_sound [] sk_nil 2 20582375705595683 358826464999688400 39 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 18461046602243 320969400289200 43 NB :=
  (chkN_sound [] sk_nil 2 18461046602243 320969400289200 43 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 472233791729 8196548817600 45 NB :=
  (chkN_sound [] sk_nil 2 472233791729 8196548817600 45 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 20306053044347 352637884357200 45 NB :=
  (chkN_sound [] sk_nil 2 20306053044347 352637884357200 45 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 873160280906921 15163615312560000 45 NB :=
  (chkN_sound [] sk_nil 2 873160280906921 15163615312560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 37545892078997603 652035644725280400 45 NB :=
  (chkN_sound [] sk_nil 2 37545892078997603 652035644725280400 45 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 24259638277427 420445697302800 49 NB :=
  (chkN_sound [] sk_nil 2 24259638277427 420445697302800 49 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 10982181203 186285200400 21 NB :=
  (chkN_sound [(2, 20582375705595683, 358826464999688400, 39), (2, 18461046602243, 320969400289200, 43), (2, 472233791729, 8196548817600, 45), (2, 20306053044347, 352637884357200, 45), (2, 873160280906921, 15163615312560000, 45), (2, 37545892078997603, 652035644725280400, 45), (2, 24259638277427, 420445697302800, 49)] (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 sk_nil))))))) 3 10982181203 186285200400 21 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 208661442857 3548733067620 21 NB :=
  (chkN_sound [] sk_nil 3 208661442857 3548733067620 21 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 3964567414283 67435242544800 21 NB :=
  (chkN_sound [] sk_nil 3 3964567414283 67435242544800 21 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 533803945619777 8888644908386100 33 NB :=
  (chkN_sound [] sk_nil 3 533803945619777 8888644908386100 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 4 578009537 9314260020 19 NB :=
  (good_split (chkN_sound [(3, 10982181203, 186285200400, 21), (3, 208661442857, 3548733067620, 21), (3, 3964567414283, 67435242544800, 21), (3, 533803945619777, 8888644908386100, 33)] (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil)))) 4 578009537 9314260020 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 578009537 9314260020 33 NB (by decide +kernel) rfl (by decide)))

private theorem near268 : Good 2 8027974459393 139342900119280 45 NB :=
  (chkN_sound [] sk_nil 2 8027974459393 139342900119280 45 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 345202901753899 5994911589222660 45 NB :=
  (chkN_sound [] sk_nil 2 345202901753899 5994911589222660 45 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 412413850716259 7147657399300340 49 NB :=
  (chkN_sound [] sk_nil 2 412413850716259 7147657399300340 49 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 3 186697080451 3166884093620 21 NB :=
  (chkN_sound [(2, 8027974459393, 139342900119280, 45), (2, 345202901753899, 5994911589222660, 45), (2, 412413850716259, 7147657399300340, 49)] (sk_cons near268 (sk_cons near269 (sk_cons near270 sk_nil))) 3 186697080451 3166884093620 21 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 3 3547244528569 60329141983461 21 NB :=
  (chkN_sound [] sk_nil 3 3547244528569 60329141983461 21 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 4 9826162129 158344204681 19 NB :=
  (chkN_sound [(3, 186697080451, 3166884093620, 21), (3, 3547244528569, 60329141983461, 21)] (sk_cons near271 (sk_cons near272 sk_nil)) 4 9826162129 158344204681 19 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 4 2839760855281 45761507270947 19 NB :=
  (chkN_sound [] sk_nil 4 2839760855281 45761507270947 19 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 4 48275934539777 777945625390440 19 NB :=
  (chkN_sound [] sk_nil 4 48275934539777 777945625390440 19 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 4 820690887176209 13225075633421821 19 NB :=
  (chkN_sound [] sk_nil 4 820690887176209 13225075633421821 19 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 6487581043321 113582701440000 31 NB :=
  (chkN_sound [] sk_nil 2 6487581043321 113582701440000 31 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 188139850256309 3293902838304000 31 NB :=
  (chkN_sound [] sk_nil 2 188139850256309 3293902838304000 31 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 5456055657432961 95523186807360000 31 NB :=
  (chkN_sound [] sk_nil 2 5456055657432961 95523186807360000 31 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 8246136059 143889408000 33 NB :=
  (chkN_sound [] sk_nil 2 8246136059 143889408000 33 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 255630217829 4465068192000 33 NB :=
  (chkN_sound [] sk_nil 2 255630217829 4465068192000 33 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 7924536752699 138421610496000 33 NB :=
  (chkN_sound [] sk_nil 2 7924536752699 138421610496000 33 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 245660639333669 4291074421920000 33 NB :=
  (chkN_sound [] sk_nil 2 245660639333669 4291074421920000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 3 266004389 4496544000 21 NB :=
  (good_split (chkN_sound [(2, 6487581043321, 113582701440000, 31), (2, 188139850256309, 3293902838304000, 31), (2, 5456055657432961, 95523186807360000, 31), (2, 8246136059, 143889408000, 33), (2, 255630217829, 4465068192000, 33), (2, 7924536752699, 138421610496000, 33), (2, 245660639333669, 4291074421920000, 33)] (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 sk_nil))))))) 3 266004389 4496544000 21 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 4496544000 37 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 2 123264039823099 2163750462432000 31 NB :=
  (chkN_sound [] sk_nil 2 123264039823099 2163750462432000 31 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 156676585121 2741093222400 33 NB :=
  (chkN_sound [] sk_nil 2 156676585121 2741093222400 33 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 4856974138751 85059549057600 33 NB :=
  (chkN_sound [] sk_nil 2 4856974138751 85059549057600 33 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 150566198301281 2636931679948800 33 NB :=
  (chkN_sound [] sk_nil 2 150566198301281 2636931679948800 33 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 4667552147339711 81744967737576000 33 NB :=
  (chkN_sound [] sk_nil 2 4667552147339711 81744967737576000 33 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 9472165982159951 164998478998267200 39 NB :=
  (chkN_sound [] sk_nil 2 9472165982159951 164998478998267200 39 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 8495914180271 147590738193600 43 NB :=
  (chkN_sound [] sk_nil 2 8495914180271 147590738193600 43 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 14281631737035551 248103628588296000 43 NB :=
  (chkN_sound [] sk_nil 2 14281631737035551 248103628588296000 43 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 217325585813 3769003180800 45 NB :=
  (chkN_sound [] sk_nil 2 217325585813 3769003180800 45 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 9345000189959 162152795937600 45 NB :=
  (chkN_sound [] sk_nil 2 9345000189959 162152795937600 45 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 401835008168237 6972655884480000 45 NB :=
  (chkN_sound [] sk_nil 2 401835008168237 6972655884480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 17278905351234191 299824288691803200 45 NB :=
  (chkN_sound [] sk_nil 2 17278905351234191 299824288691803200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 3 5054083391 85659163200 21 NB :=
  (good_split (chkN_sound [(2, 123264039823099, 2163750462432000, 31), (2, 156676585121, 2741093222400, 33), (2, 4856974138751, 85059549057600, 33), (2, 150566198301281, 2636931679948800, 33), (2, 4667552147339711, 81744967737576000, 33), (2, 9472165982159951, 164998478998267200, 39), (2, 8495914180271, 147590738193600, 43), (2, 14281631737035551, 248103628588296000, 43), (2, 217325585813, 3769003180800, 45), (2, 9345000189959, 162152795937600, 45), (2, 401835008168237, 6972655884480000, 45), (2, 17278905351234191, 299824288691803200, 45)] (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 sk_nil)))))))))))) 3 5054083391 85659163200 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5054083391 85659163200 45 NB (by decide +kernel) rfl (by decide)))

private theorem near298 : Good 2 2860757767724339 50108622999552000 33 NB :=
  (chkN_sound [] sk_nil 2 2860757767724339 50108622999552000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 3 96027584429 1627748928000 21 NB :=
  (good_split (chkN_sound [(2, 2860757767724339, 50108622999552000, 33)] (sk_cons near298 sk_nil) 3 96027584429 1627748928000 21 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 96027584429 1627748928000 41 NB (by decide +kernel) rfl (by decide)))

private theorem near300 : Good 3 1824524104151 30927454459200 21 NB :=
  (chkN_sound [] sk_nil 3 1824524104151 30927454459200 21 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 3 322005313 5395852800 25 NB :=
  (chkN_sound [] sk_nil 3 322005313 5395852800 25 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 3 2072536642290359 34795335068769600 25 NB :=
  (chkN_sound [] sk_nil 3 2072536642290359 34795335068769600 25 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 3 406006699 6744816000 31 NB :=
  (chkN_sound [] sk_nil 3 406006699 6744816000 31 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 3 11774194271 195824491200 31 NB :=
  (chkN_sound [] sk_nil 3 11774194271 195824491200 31 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 3 341451633859 5679135072000 31 NB :=
  (chkN_sound [] sk_nil 3 341451633859 5679135072000 31 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 3 9902097381911 164695141915200 31 NB :=
  (chkN_sound [] sk_nil 3 9902097381911 164695141915200 31 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 3 287160824075419 4776159340368000 31 NB :=
  (chkN_sound [] sk_nil 3 287160824075419 4776159340368000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 4 14000231 224827200 19 NB :=
  (good_split (chkN_sound [(3, 266004389, 4496544000, 21), (3, 5054083391, 85659163200, 21), (3, 96027584429, 1627748928000, 21), (3, 1824524104151, 30927454459200, 21), (3, 322005313, 5395852800, 25), (3, 2072536642290359, 34795335068769600, 25), (3, 406006699, 6744816000, 31), (3, 11774194271, 195824491200, 31), (3, 341451633859, 5679135072000, 31), (3, 9902097381911, 164695141915200, 31), (3, 287160824075419, 4776159340368000, 31)] (sk_cons near284 (sk_cons near297 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 sk_nil))))))))))) 4 14000231 224827200 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14000231 224827200 31 NB (by decide +kernel) rfl (by decide)))

private theorem near309 : Good 2 3803064749533 66797909776000 31 NB :=
  (chkN_sound [] sk_nil 2 3803064749533 66797909776000 31 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 110288877736457 1937216074560000 31 NB :=
  (chkN_sound [] sk_nil 2 110288877736457 1937216074560000 31 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 3198377454357253 56179342853296000 31 NB :=
  (chkN_sound [] sk_nil 2 3198377454357253 56179342853296000 31 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 140184313003 2454113792000 33 NB :=
  (chkN_sound [] sk_nil 2 140184313003 2454113792000 33 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 4345713703093 76154218608000 33 NB :=
  (chkN_sound [] sk_nil 2 4345713703093 76154218608000 33 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 134717124795883 2360857467904000 33 NB :=
  (chkN_sound [] sk_nil 2 134717124795883 2360857467904000 33 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 4176230868672373 73186658196080000 33 NB :=
  (chkN_sound [] sk_nil 2 4176230868672373 73186658196080000 33 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 8475095878774693 147723922579376000 39 NB :=
  (chkN_sound [] sk_nil 2 8475095878774693 147723922579376000 39 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 185405059133 3221024352000 43 NB :=
  (chkN_sound [] sk_nil 2 185405059133 3221024352000 43 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 7601607424453 132138689488000 43 NB :=
  (chkN_sound [] sk_nil 2 7601607424453 132138689488000 43 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 311665904402573 5417762960064000 43 NB :=
  (chkN_sound [] sk_nil 2 311665904402573 5417762960064000 43 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 12778302080505493 222128358053680000 43 NB :=
  (chkN_sound [] sk_nil 2 12778302080505493 222128358053680000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 3 4522074613 76691056000 21 NB :=
  (good_split (chkN_sound [(2, 3803064749533, 66797909776000, 31), (2, 110288877736457, 1937216074560000, 31), (2, 3198377454357253, 56179342853296000, 31), (2, 140184313003, 2454113792000, 33), (2, 4345713703093, 76154218608000, 33), (2, 134717124795883, 2360857467904000, 33), (2, 4176230868672373, 73186658196080000, 33), (2, 8475095878774693, 147723922579376000, 39), (2, 185405059133, 3221024352000, 43), (2, 7601607424453, 132138689488000, 43), (2, 311665904402573, 5417762960064000, 43), (2, 12778302080505493, 222128358053680000, 43)] (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 sk_nil)))))))))))) 3 4522074613 76691056000 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 76691056000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near322 : Good 2 2663501947057 46750867737600 33 NB :=
  (chkN_sound [] sk_nil 2 2663501947057 46750867737600 33 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 82568560358767 1450737864482400 33 NB :=
  (chkN_sound [] sk_nil 2 82568560358767 1450737864482400 33 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 144430541064607 2517242034746400 43 NB :=
  (chkN_sound [] sk_nil 2 144430541064607 2517242034746400 43 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 3694534958821 64282443139200 45 NB :=
  (chkN_sound [] sk_nil 2 3694534958821 64282443139200 45 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 158865003229303 2765606019602400 45 NB :=
  (chkN_sound [] sk_nil 2 158865003229303 2765606019602400 45 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 6831195138860029 118922519807520000 45 NB :=
  (chkN_sound [] sk_nil 2 6831195138860029 118922519807520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 4038212629409 70126301606400 49 NB :=
  (chkN_sound [] sk_nil 2 4038212629409 70126301606400 49 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 189795993582223 3297397140117600 49 NB :=
  (chkN_sound [] sk_nil 2 189795993582223 3297397140117600 49 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 3 85919417647 1460964616800 21 NB :=
  (chkN_sound [(2, 2663501947057, 46750867737600, 33), (2, 82568560358767, 1450737864482400, 33), (2, 144430541064607, 2517242034746400, 43), (2, 3694534958821, 64282443139200, 45), (2, 158865003229303, 2765606019602400, 45), (2, 6831195138860029, 118922519807520000, 45), (2, 4038212629409, 70126301606400, 49), (2, 189795993582223, 3297397140117600, 49)] (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 sk_nil)))))))) 3 85919417647 1460964616800 21 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 70196164217599 1221535139968000 45 NB :=
  (chkN_sound [] sk_nil 2 70196164217599 1221535139968000 45 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 3018435061356757 52553773180896000 45 NB :=
  (chkN_sound [] sk_nil 2 3018435061356757 52553773180896000 45 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 76726039958771 1332583789056000 49 NB :=
  (chkN_sound [] sk_nil 2 76726039958771 1332583789056000 49 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 3606123878062237 62659200247904000 49 NB :=
  (chkN_sound [] sk_nil 2 3606123878062237 62659200247904000 49 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 3 1632468935293 27762162272000 21 NB :=
  (chkN_sound [(2, 70196164217599, 1221535139968000, 45), (2, 3018435061356757, 52553773180896000, 45), (2, 76726039958771, 1332583789056000, 49), (2, 3606123878062237, 62659200247904000, 49)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))) 3 1632468935293 27762162272000 21 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 3 31016909770567 527484917720800 21 NB :=
  (chkN_sound [] sk_nil 3 31016909770567 527484917720800 21 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 3 5474090321 92029267200 25 NB :=
  (chkN_sound [] sk_nil 3 5474090321 92029267200 25 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 3 125904077383 2120507698400 25 NB :=
  (chkN_sound [] sk_nil 3 125904077383 2120507698400 25 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 3 5804677775603 96860803728000 31 NB :=
  (chkN_sound [] sk_nil 3 5804677775603 96860803728000 31 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 4 238003927 3834552800 19 NB :=
  (chkN_sound [(3, 4522074613, 76691056000, 21), (3, 85919417647, 1460964616800, 21), (3, 1632468935293, 27762162272000, 21), (3, 31016909770567, 527484917720800, 21), (3, 5474090321, 92029267200, 25), (3, 125904077383, 2120507698400, 25), (3, 5804677775603, 96860803728000, 31)] (sk_cons near321 (sk_cons near330 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil))))))) 4 238003927 3834552800 19 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 3 76875268421 1303997760000 21 NB :=
  (chkN_sound [] sk_nil 3 76875268421 1303997760000 21 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 3 1460630099999 24841157328000 21 NB :=
  (chkN_sound [] sk_nil 3 1460630099999 24841157328000 21 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 1132255367905319 19074944433168000 25 NB :=
  (chkN_sound [] sk_nil 3 1132255367905319 19074944433168000 25 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 4 4046066759 65199888000 19 NB :=
  (chkN_sound [(3, 76875268421, 1303997760000, 21), (3, 1460630099999, 24841157328000, 21), (3, 1132255367905319, 19074944433168000, 25)] (sk_cons near341 (sk_cons near342 (sk_cons near343 sk_nil))) 4 4046066759 65199888000 19 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 2416420312277293 41964424801104000 45 NB :=
  (chkN_sound [] sk_nil 2 2416420312277293 41964424801104000 45 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 2886896955013813 50033653870096000 49 NB :=
  (chkN_sound [] sk_nil 2 2886896955013813 50033653870096000 49 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 3 1306879563157 22168211728000 21 NB :=
  (chkN_sound [(2, 2416420312277293, 41964424801104000, 45), (2, 2886896955013813, 50033653870096000, 49)] (sk_cons near345 (sk_cons near346 sk_nil)) 3 1306879563157 22168211728000 21 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 24830711699983 422304433418400 21 NB :=
  (chkN_sound [] sk_nil 3 24830711699983 422304433418400 21 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 3 36386278363687 612951054279200 25 NB :=
  (chkN_sound [] sk_nil 3 36386278363687 612951054279200 25 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 3 57846616453423 965425620754400 31 NB :=
  (chkN_sound [] sk_nil 3 57846616453423 965425620754400 31 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 3 1677551877149267 27998451412464000 31 NB :=
  (chkN_sound [] sk_nil 3 1677551877149267 27998451412464000 31 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 3 2132277181993 35469138764800 33 NB :=
  (chkN_sound [] sk_nil 3 2132277181993 35469138764800 33 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 3 66100592641783 1100651712295200 33 NB :=
  (chkN_sound [] sk_nil 3 66100592641783 1100651712295200 33 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 2049118371895273 34121311491737600 33 NB :=
  (chkN_sound [] sk_nil 3 2049118371895273 34121311491737600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near355 : Good 4 68783134903 1108410586400 19 NB :=
  (good_split (chkN_sound [(3, 1306879563157, 22168211728000, 21), (3, 24830711699983, 422304433418400, 21), (3, 36386278363687, 612951054279200, 25), (3, 57846616453423, 965425620754400, 31), (3, 1677551877149267, 27998451412464000, 31), (3, 2132277181993, 35469138764800, 33), (3, 66100592641783, 1100651712295200, 33), (3, 2049118371895273, 34121311491737600, 33)] (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 sk_nil)))))))) 4 68783134903 1108410586400 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 68783134903 1108410586400 33 NB (by decide +kernel) rfl (by decide)))

private theorem near356 : Good 4 19878325986967 320330884296800 19 NB :=
  (chkN_sound [] sk_nil 4 19878325986967 320330884296800 19 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 4 337931541778439 5445625045536000 19 NB :=
  (chkN_sound [] sk_nil 4 337931541778439 5445625045536000 19 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 3 2254037191 37770975216 25 NB :=
  (chkN_sound [] sk_nil 3 2254037191 37770975216 25 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 4 98001617 1573790634 19 NB :=
  (chkN_sound [(3, 2254037191, 37770975216, 25)] (sk_cons near358 sk_nil) 4 98001617 1573790634 19 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 3 38318632247 644204966184 25 NB :=
  (chkN_sound [] sk_nil 3 38318632247 644204966184 25 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 4 1666027489 26841873591 19 NB :=
  (chkN_sound [(3, 38318632247, 644204966184, 25)] (sk_cons near360 sk_nil) 4 1666027489 26841873591 19 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 4 28322467313 456399283860 19 NB :=
  (chkN_sound [] sk_nil 4 28322467313 456399283860 19 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 4 481481944321 7758875258433 19 NB :=
  (chkN_sound [] sk_nil 4 481481944321 7758875258433 19 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 4 139148281908769 2242316523477771 19 NB :=
  (chkN_sound [] sk_nil 4 139148281908769 2242316523477771 19 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 12525880673621 218788378585920 33 NB :=
  (chkN_sound [] sk_nil 2 12525880673621 218788378585920 33 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 388302300882251 6782660066856960 33 NB :=
  (chkN_sound [] sk_nil 2 388302300882251 6782660066856960 33 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 12037371327349781 210262682403259200 33 NB :=
  (chkN_sound [] sk_nil 2 12037371327349781 210262682403259200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 13034215061 220330693440 21 NB :=
  (good_split (chkN_sound [(2, 12525880673621, 218788378585920, 33), (2, 388302300882251, 6782660066856960, 33), (2, 12037371327349781, 210262682403259200, 33)] (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil))) 3 13034215061 220330693440 21 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13034215061 220330693440 35 NB (by decide +kernel) rfl (by decide)))

private theorem near369 : Good 2 416299794833279 7231947400385136 43 NB :=
  (chkN_sound [] sk_nil 2 416299794833279 7231947400385136 43 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 10648953704837 184681187241408 45 NB :=
  (chkN_sound [] sk_nil 2 10648953704837 184681187241408 45 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 457905009307991 7945488351090576 45 NB :=
  (chkN_sound [] sk_nil 2 457905009307991 7945488351090576 45 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 19689915400243613 341660196396604800 45 NB :=
  (chkN_sound [] sk_nil 2 19689915400243613 341660196396604800 45 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 3 247650086159 4197299710032 21 NB :=
  (chkN_sound [(2, 416299794833279, 7231947400385136, 43), (2, 10648953704837, 184681187241408, 45), (2, 457905009307991, 7945488351090576, 45), (2, 19689915400243613, 341660196396604800, 45)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil)))) 3 247650086159 4197299710032 21 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 3 4705351637021 79759711025280 21 NB :=
  (chkN_sound [] sk_nil 3 4705351637021 79759711025280 21 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 15778260337 264396832128 25 NB :=
  (chkN_sound [] sk_nil 3 15778260337 264396832128 25 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 4 686011319 11016534672 19 NB :=
  (chkN_sound [(3, 13034215061, 220330693440, 21), (3, 247650086159, 4197299710032, 21), (3, 4705351637021, 79759711025280, 21), (3, 15778260337, 264396832128, 25)] (sk_cons near368 (sk_cons near373 (sk_cons near374 (sk_cons near375 sk_nil)))) 4 686011319 11016534672 19 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 212939971451557 3731557345882080 33 NB :=
  (chkN_sound [] sk_nil 2 212939971451557 3731557345882080 33 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 6601139114998267 115682035584727040 33 NB :=
  (chkN_sound [] sk_nil 2 6601139114998267 115682035584727040 33 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 303345287114653 5287312372261920 39 NB :=
  (chkN_sound [] sk_nil 2 303345287114653 5287312372261920 39 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 9084847897517 157830220067520 43 NB :=
  (chkN_sound [] sk_nil 2 9084847897517 157830220067520 43 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 372478763798197 6474796885150880 43 NB :=
  (chkN_sound [] sk_nil 2 372478763798197 6474796885150880 43 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 15271629315726077 265470430153568640 43 NB :=
  (chkN_sound [] sk_nil 2 15271629315726077 265470430153568640 43 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 9528011209591 165345944832640 45 NB :=
  (chkN_sound [] sk_nil 2 9528011209591 165345944832640 45 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 409704482012413 7113633490186080 45 NB :=
  (chkN_sound [] sk_nil 2 409704482012413 7113633490186080 45 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 17617292726533759 305889997940384000 45 NB :=
  (chkN_sound [] sk_nil 2 17617292726533759 305889997940384000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 3 221581656037 3757862382560 21 NB :=
  (good_split (chkN_sound [(2, 212939971451557, 3731557345882080, 33), (2, 6601139114998267, 115682035584727040, 33), (2, 303345287114653, 5287312372261920, 39), (2, 9084847897517, 157830220067520, 43), (2, 372478763798197, 6474796885150880, 43), (2, 15271629315726077, 265470430153568640, 43), (2, 9528011209591, 165345944832640, 45), (2, 409704482012413, 7113633490186080, 45), (2, 17617292726533759, 305889997940384000, 45)] (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 sk_nil))))))))) 3 221581656037 3757862382560 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 221581656037 3757862382560 45 NB (by decide +kernel) rfl (by decide)))

private theorem near387 : Good 3 4210051464703 71587278387768 21 NB :=
  (chkN_sound [] sk_nil 3 4210051464703 71587278387768 21 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 268230425729 4509434859072 25 NB :=
  (chkN_sound [] sk_nil 3 268230425729 4509434859072 25 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 338203580267 5636793573840 31 NB :=
  (chkN_sound [] sk_nil 3 338203580267 5636793573840 31 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 9807903827743 163654906760488 31 NB :=
  (chkN_sound [] sk_nil 3 9807903827743 163654906760488 31 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 4 11662192423 187893119128 19 NB :=
  (chkN_sound [(3, 221581656037, 3757862382560, 21), (3, 4210051464703, 71587278387768, 21), (3, 268230425729, 4509434859072, 25), (3, 338203580267, 5636793573840, 31), (3, 9807903827743, 163654906760488, 31)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil))))) 4 11662192423 187893119128 19 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 4 198257271191 3194795054880 19 NB :=
  (chkN_sound [] sk_nil 4 198257271191 3194795054880 19 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 4 3370373610247 54312127962664 19 NB :=
  (chkN_sound [] sk_nil 4 3370373610247 54312127962664 19 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 3 91239505427 1542314858760 21 NB :=
  (chkN_sound [] sk_nil 3 91239505427 1542314858760 21 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 3 1733550603113 29381098059378 21 NB :=
  (chkN_sound [] sk_nil 3 1733550603113 29381098059378 21 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 110447822359 1850777830512 25 NB :=
  (chkN_sound [] sk_nil 3 110447822359 1850777830512 25 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 139260297757 2313472288140 31 NB :=
  (chkN_sound [] sk_nil 3 139260297757 2313472288140 31 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 4038548634953 67167812098998 31 NB :=
  (chkN_sound [] sk_nil 3 4038548634953 67167812098998 31 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 4614798142913 76575932737434 33 NB :=
  (chkN_sound [] sk_nil 3 4614798142913 76575932737434 33 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 143058742430303 2373931030603392 33 NB :=
  (chkN_sound [] sk_nil 3 143058742430303 2373931030603392 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 4 4802079233 77115742938 19 NB :=
  (good_split (chkN_sound [(3, 91239505427, 1542314858760, 21), (3, 1733550603113, 29381098059378, 21), (3, 110447822359, 1850777830512, 25), (3, 139260297757, 2313472288140, 31), (3, 4038548634953, 67167812098998, 31), (3, 4614798142913, 76575932737434, 33), (3, 143058742430303, 2373931030603392, 33)] (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 sk_nil))))))) 4 4802079233 77115742938 19 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4802079233 77115742938 35 NB (by decide +kernel) rfl (by decide)))

private theorem near402 : Good 3 1551071592259 26305036757740 21 NB :=
  (chkN_sound [] sk_nil 3 1551071592259 26305036757740 21 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 29470360252921 501110950234947 21 NB :=
  (chkN_sound [] sk_nil 3 29470360252921 501110950234947 21 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 993257266474487 16730003377922640 25 NB :=
  (chkN_sound [] sk_nil 3 993257266474487 16730003377922640 25 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 68655326794201 1145584350799577 31 NB :=
  (chkN_sound [] sk_nil 3 68655326794201 1145584350799577 31 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 3 1991004477031829 33223261425025620 31 NB :=
  (chkN_sound [] sk_nil 3 1991004477031829 33223261425025620 31 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 3 2530695755791 42088058812384 33 NB :=
  (chkN_sound [] sk_nil 3 2530695755791 42088058812384 33 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 3 78451568429521 1306045075021791 33 NB :=
  (chkN_sound [] sk_nil 3 78451568429521 1306045075021791 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 4 81635346961 1315251837887 19 NB :=
  (good_split (chkN_sound [(3, 1551071592259, 26305036757740, 21), (3, 29470360252921, 501110950234947, 21), (3, 993257266474487, 16730003377922640, 25), (3, 68655326794201, 1145584350799577, 31), (3, 1991004477031829, 33223261425025620, 31), (3, 2530695755791, 42088058812384, 33), (3, 78451568429521, 1306045075021791, 33)] (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 sk_nil))))))) 4 81635346961 1315251837887 19 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 81635346961 1315251837887 35 NB (by decide +kernel) rfl (by decide)))

private theorem near410 : Good 4 1387800898337 22363565452020 19 NB :=
  (chkN_sound [] sk_nil 4 1387800898337 22363565452020 19 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 4 23592615271729 380184896892281 19 NB :=
  (chkN_sound [] sk_nil 4 23592615271729 380184896892281 19 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 4 33614554631 539810200800 19 NB :=
  (chkN_sound [] sk_nil 4 33614554631 539810200800 19 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 4 571447428727 9206762869200 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 9206762869200 19 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 4 9714606288359 156544958232000 19 NB :=
  (chkN_sound [] sk_nil 4 9714606288359 156544958232000 19 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 4 165148306902103 2661294279399600 19 NB :=
  (chkN_sound [] sk_nil 4 165148306902103 2661294279399600 19 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 3 4470735765923 75573428116680 21 NB :=
  (chkN_sound [] sk_nil 3 4470735765923 75573428116680 21 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 4 235301882417 3778671405834 19 NB :=
  (chkN_sound [(3, 4470735765923, 75573428116680, 21)] (sk_cons near416 sk_nil) 4 235301882417 3778671405834 19 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 4 4000132001089 64447340088391 19 NB :=
  (chkN_sound [] sk_nil 4 4000132001089 64447340088391 19 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 4 68002244018513 1095814707691860 19 NB :=
  (chkN_sound [] sk_nil 4 68002244018513 1095814707691860 19 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 4 1647113176919 26450699841072 19 NB :=
  (chkN_sound [] sk_nil 4 1647113176919 26450699841072 19 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 4 28000924007623 451131380622728 19 NB :=
  (chkN_sound [] sk_nil 4 28000924007623 451131380622728 19 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 4 476015708129591 7670702953910880 19 NB :=
  (chkN_sound [] sk_nil 4 476015708129591 7670702953910880 19 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 4 11529792238433 185154898887738 19 NB :=
  (chkN_sound [] sk_nil 4 11529792238433 185154898887738 19 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 4 196006468053361 3157919664363087 19 NB :=
  (chkN_sound [] sk_nil 4 196006468053361 3157919664363087 19 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 4 564959819683217 9072590045501034 19 NB :=
  (chkN_sound [] sk_nil 4 564959819683217 9072590045501034 19 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 3 1049237 17478240 25 NB :=
  (chkN_sound [] sk_nil 3 1049237 17478240 25 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 3 24132451 402727780 25 NB :=
  (chkN_sound [] sk_nil 3 24132451 402727780 25 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 555046373 9263467200 25 NB :=
  (chkN_sound [] sk_nil 3 555046373 9263467200 25 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 3 12766066579 213060473860 25 NB :=
  (chkN_sound [] sk_nil 3 12766066579 213060473860 25 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 4 45619 728260 21 NB :=
  (chkN_sound [(3, 1049237, 17478240, 25), (3, 24132451, 402727780, 25), (3, 555046373, 9263467200, 25), (3, 12766066579, 213060473860, 25)] (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil)))) 4 45619 728260 21 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 3 19935503 332960472 25 NB :=
  (chkN_sound [] sk_nil 3 19935503 332960472 25 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 3 10545881087 176469050160 25 NB :=
  (chkN_sound [] sk_nil 3 10545881087 176469050160 25 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 4 866761 13873353 21 NB :=
  (chkN_sound [(3, 19935503, 332960472, 25), (3, 10545881087, 176469050160, 25)] (sk_cons near431 (sk_cons near432 sk_nil)) 4 866761 13873353 21 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 3 378774557 6327122880 25 NB :=
  (chkN_sound [] sk_nil 3 378774557 6327122880 25 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 3 4608550035019 77127891537320 25 NB :=
  (chkN_sound [] sk_nil 3 4608550035019 77127891537320 25 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 4 16468459 263630120 21 NB :=
  (chkN_sound [(3, 378774557, 6327122880, 25), (3, 4608550035019, 77127891537320, 25)] (sk_cons near434 (sk_cons near435 sk_nil)) 4 16468459 263630120 21 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 3 7196716583 120216208632 25 NB :=
  (chkN_sound [] sk_nil 3 7196716583 120216208632 25 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 4 312900721 5009008693 21 NB :=
  (chkN_sound [(3, 7196716583, 120216208632, 25)] (sk_cons near437 sk_nil) 4 312900721 5009008693 21 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 4 112957160281 1808252866433 21 NB :=
  (chkN_sound [] sk_nil 4 112957160281 1808252866433 21 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 4 2146186045339 34356804498640 21 NB :=
  (chkN_sound [] sk_nil 4 2146186045339 34356804498640 21 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 4 40777534861441 652779285510573 21 NB :=
  (chkN_sound [] sk_nil 4 40777534861441 652779285510573 21 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 4 2235331 35686820 21 NB :=
  (chkN_sound [] sk_nil 4 2235331 35686820 21 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 4 42471289 679833921 21 NB :=
  (chkN_sound [] sk_nil 4 42471289 679833921 21 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 4 806954491 12918628840 21 NB :=
  (chkN_sound [] sk_nil 4 806954491 12918628840 21 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 4 15332135329 245455732301 21 NB :=
  (chkN_sound [] sk_nil 4 15332135329 245455732301 21 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 4 5534900853769 88609555047481 21 NB :=
  (chkN_sound [] sk_nil 4 5534900853769 88609555047481 21 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 4 105163116221611 1683581547686480 21 NB :=
  (chkN_sound [] sk_nil 4 105163116221611 1683581547686480 21 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 3 359888291 5995392000 25 NB :=
  (chkN_sound [] sk_nil 3 359888291 5995392000 25 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 3 11067050015077 182994602128000 31 NB :=
  (chkN_sound [] sk_nil 3 11067050015077 182994602128000 31 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 4 15647317 249808000 21 NB :=
  (chkN_sound [(3, 359888291, 5995392000, 25), (3, 11067050015077, 182994602128000, 31)] (sk_cons near448 (sk_cons near449 sk_nil)) 4 15647317 249808000 21 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 4 297299023 4758842400 21 NB :=
  (chkN_sound [] sk_nil 4 297299023 4758842400 21 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 4 5648681437 90430496000 21 NB :=
  (chkN_sound [] sk_nil 4 5648681437 90430496000 21 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 4 107324947303 1718191914400 21 NB :=
  (chkN_sound [] sk_nil 4 107324947303 1718191914400 21 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 4 38744305976383 620267530906400 21 NB :=
  (chkN_sound [] sk_nil 4 38744305976383 620267530906400 21 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 4 766718533 12240594080 21 NB :=
  (chkN_sound [] sk_nil 4 766718533 12240594080 21 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 4 14567652127 233183317224 21 NB :=
  (chkN_sound [] sk_nil 4 14567652127 233183317224 21 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 4 276785390413 4431095056960 21 NB :=
  (chkN_sound [] sk_nil 4 276785390413 4431095056960 21 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 4 5258922417847 84191418111944 21 NB :=
  (chkN_sound [] sk_nil 4 5258922417847 84191418111944 21 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 4 5367029731 85684158820 21 NB :=
  (chkN_sound [] sk_nil 4 5367029731 85684158820 21 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 4 101973564889 1632283225521 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 1632283225521 21 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 4 1937497732891 31017665492840 21 NB :=
  (chkN_sound [] sk_nil 4 1937497732891 31017665492840 21 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 4 36812456924929 589339928571901 21 NB :=
  (chkN_sound [] sk_nil 4 36812456924929 589339928571901 21 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 4 262984456819 4198523784260 21 NB :=
  (chkN_sound [] sk_nil 4 262984456819 4198523784260 21 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 4 4996704679561 79981878090153 21 NB :=
  (chkN_sound [] sk_nil 4 4996704679561 79981878090153 21 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 4 94937388911659 1519865609902120 21 NB :=
  (chkN_sound [] sk_nil 4 94937388911659 1519865609902120 21 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 4 1840891197733 29389666490080 21 NB :=
  (chkN_sound [] sk_nil 4 1840891197733 29389666490080 21 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 4 34976932756927 559873146636024 21 NB :=
  (chkN_sound [] sk_nil 4 34976932756927 559873146636024 21 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 4 90203668688917 1440093658016000 21 NB :=
  (chkN_sound [] sk_nil 4 90203668688917 1440093658016000 21 NB (by decide +kernel) rfl (by decide))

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

private lemma covSeven {m : ℕ} (hm : 0 < m) (h9 : 9 ∣ m) (h45 : 45 ≤ m) (hnd : ¬ 7 ∣ m)
    (hcov : Cov (m * 7 ^ 3)) : ∀ j, Cov (m * 7 ^ (3 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h45 hnd hcov j
    have hd : m ∣ m * 7 ^ (3 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (3 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 3 ≤ 7 ^ (3 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 45 * 343 ≤ m * 7 ^ (3 + j) := Nat.mul_le_mul h45 hund
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 3+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
    · intro t ht ht'
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))
        (by positivity)), hs⟩
    · have hu := propsum_mono hd (by positivity)
      have hs := propsum hm
      have hv := Nat.le_of_dvd (by positivity) hd
      omega

private def Seed (p a b : ℕ) : Prop :=
  let u := 7 ^ a * p ^ b
  let s := 13 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 13 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 15 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    9 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 9 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h : 9 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 16 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 17 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 4 * 17 ^ 10) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 40817) (s := 655434) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near67 (by decide +kernel)
    · exact seed_of_checks (u := 693889) (s := 11178791) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near127 (by decide +kernel)
    · exact seed_of_checks (u := 11796113) (s := 190075860) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near145 (by decide +kernel)
    · exact seed_of_checks (u := 200533921) (s := 3231326033) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near176 (by decide +kernel)
    · exact seed_of_checks (u := 3409076657) (s := 54932578974) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 57954303169) (s := 933853878971) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near185 (by decide +kernel)
    · exact seed_of_checks (u := 985223153873) (s := 15875515978920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near186 (by decide +kernel)
    · exact seed_of_checks (u := 16748793615841) (s := 269883771678053) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near187 (by decide +kernel)
    · exact seed_of_checks (u := 284729491469297) (s := 4588024118563314) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near188 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 5 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 4588272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near193 (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 78255528) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near205 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 1330598880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near206 (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 22620435864) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near208 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 384547664592) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 6537310552968) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near209 (by decide +kernel)
    · exact seed_of_checks (u := 6896562077111) (s := 111134279655360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near210 (by decide +kernel)
    · exact seed_of_checks (u := 117241555310887) (s := 1889282754396024) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near211 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 6 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 32118138) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near230 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 547792687) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near255 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 9314260020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near267 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 158344204681) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near273 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 2691853263918) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2839760855281) (s := 45761507270947) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near274 (by decide +kernel)
    · exact seed_of_checks (u := 48275934539777) (s := 777945625390440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near275 (by decide +kernel)
    · exact seed_of_checks (u := 820690887176209) (s := 13225075633421821) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near276 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 7 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 224827200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near308 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 3834552800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near340 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 65199888000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near344 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 1108410586400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near355 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 18842992459200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 19878325986967) (s := 320330884296800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near356 (by decide +kernel)
    · exact seed_of_checks (u := 337931541778439) (s := 5445625045536000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near357 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 8 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 1573790634) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near359 (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 26841873591) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near361 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 456399283860) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near362 (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 7758875258433) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near363 (by decide +kernel)
    · exact seed_of_checks (u := 8185193053457) (s := 131900966826174) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 139148281908769) (s := 2242316523477771) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near364 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 9 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 11016534672) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near376 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 187893119128) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near391 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 3194795054880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near392 (by decide +kernel)
    · exact seed_of_checks (u := 3370373610247) (s := 54312127962664) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near393 (by decide +kernel)
    · exact seed_of_checks (u := 57296351374199) (s := 923306787394992) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 10 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 77115742938) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near401 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 1315251837887) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near409 (by decide +kernel)
    · exact seed_of_checks (u := 1387800898337) (s := 22363565452020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near410 (by decide +kernel)
    · exact seed_of_checks (u := 23592615271729) (s := 380184896892281) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near411 (by decide +kernel)
    · exact seed_of_checks (u := 401074459619393) (s := 6463147531376718) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 11 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 539810200800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near412 (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 9206762869200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near413 (by decide +kernel)
    · exact seed_of_checks (u := 9714606288359) (s := 156544958232000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near414 (by decide +kernel)
    · exact seed_of_checks (u := 165148306902103) (s := 2661294279399600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near415 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 12 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 3778671405834) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near417 (by decide +kernel)
    · exact seed_of_checks (u := 4000132001089) (s := 64447340088391) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near418 (by decide +kernel)
    · exact seed_of_checks (u := 68002244018513) (s := 1095814707691860) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near419 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 13 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1647113176919) (s := 26450699841072) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near420 (by decide +kernel)
    · exact seed_of_checks (u := 28000924007623) (s := 451131380622728) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near421 (by decide +kernel)
    · exact seed_of_checks (u := 476015708129591) (s := 7670702953910880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near422 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 14 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 11529792238433) (s := 185154898887738) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near423 (by decide +kernel)
    · exact seed_of_checks (u := 196006468053361) (s := 3157919664363087) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near424 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 15 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 80708545669031) (s := 1296084292214400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 16 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 564959819683217) (s := 9072590045501034) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near425 (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h : 9 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 15 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 16 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 4 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45619) (s := 728260) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near430 (by decide +kernel)
    · exact seed_of_checks (u := 866761) (s := 13873353) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near433 (by decide +kernel)
    · exact seed_of_checks (u := 16468459) (s := 263630120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near436 (by decide +kernel)
    · exact seed_of_checks (u := 312900721) (s := 5009008693) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near438 (by decide +kernel)
    · exact seed_of_checks (u := 5945113699) (s := 95171201580) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 112957160281) (s := 1808252866433) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near439 (by decide +kernel)
    · exact seed_of_checks (u := 2146186045339) (s := 34356804498640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near440 (by decide +kernel)
    · exact seed_of_checks (u := 40777534861441) (s := 652779285510573) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near441 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 5 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 5098080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 97118424) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 1845504960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 35064849144) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 666232388640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 790700121967) (s := 12658415639064) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15023302317373) (s := 240509897397120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 285442744030087) (s := 4569688050800184) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 6 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 35686820) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near442 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 679833921) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near443 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 12918628840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near444 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 245455732301) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near445 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 4663660698060) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 5534900853769) (s := 88609555047481) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near446 (by decide +kernel)
    · exact seed_of_checks (u := 105163116221611) (s := 1683581547686480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near447 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 7 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 249808000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near450 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 4758842400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near451 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 90430496000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near452 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 1718191914400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near453 (by decide +kernel)
    · exact seed_of_checks (u := 2039173998757) (s := 32645658864000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 38744305976383) (s := 620267530906400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near454 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 8 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 1748656260) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 33311901753) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 633013566120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 12027345189093) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14274217991299) (s := 228519646025580) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 271210141834681) (s := 4341873361918833) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 9 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 12240594080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near455 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 233183317224) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near456 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 4431095056960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near457 (by decide +kernel)
    · exact seed_of_checks (u := 5258922417847) (s := 84191418111944) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near458 (by decide +kernel)
    · exact seed_of_checks (u := 99919525939093) (s := 1599637556156640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 10 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 85684158820) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near459 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 1632283225521) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near460 (by decide +kernel)
    · exact seed_of_checks (u := 1937497732891) (s := 31017665492840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near461 (by decide +kernel)
    · exact seed_of_checks (u := 36812456924929) (s := 589339928571901) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near462 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 11 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 599789112000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 11425982583600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 13562484130237) (s := 217123658544000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 257687198474503) (s := 4125379501791600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 12 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 4198523784260) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near463 (by decide +kernel)
    · exact seed_of_checks (u := 4996704679561) (s := 79981878090153) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near464 (by decide +kernel)
    · exact seed_of_checks (u := 94937388911659) (s := 1519865609902120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near465 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 13 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1840891197733) (s := 29389666490080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near466 (by decide +kernel)
    · exact seed_of_checks (u := 34976932756927) (s := 559873146636024) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near467 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 14 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 12886238384131) (s := 205727665430820) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 244838529298489) (s := 3919112026457121) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 15 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 90203668688917) (s := 1440093658016000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near468 (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (9 * 7 ^ a).divisors, d = 13 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (9 : ℕ) = 3 ^ 2 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 9 * 7 ^ a := by
  rw [show 9 * 7 ^ a = 3 ^ 2 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (3087 * p ^ (k+1)))
    (seeds : ∀ {a b}, 4 ≤ a → 1 ≤ b → 9 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 4 ≤ a)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha2 : 3 ≤ a := by omega
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h49 : 7 ^ 3 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
    exact le_trans (by decide : 91 ≤ 7 ^ 3 * 17) (Nat.mul_le_mul h49 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 3087 ∣ 9 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 9 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha2) _)
  have hcov : Cov (9 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (9 * p ^ b * 7 ^ 3) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 9 * p ^ (j + 1) * 7 ^ 3 = 3087 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 9 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 9) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h45 : 45 ≤ 9 * p ^ b := by
      have : 17 ≤ p ^ b := hp17.trans (pow_ge_self hp.pos hb)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 3 + j := ⟨a-3, by omega⟩
    rw [show 9 * (7 ^ (3+j) * p ^ b) = 9 * p ^ b * 7 ^ (3+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 9) _) h45 hnd hstart j
  have hsig : ∑ d ∈ (9 * (7 ^ a * p ^ b)).divisors, d = 13 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 9 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 9 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      9 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds ha hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound23 {a q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h23 : 23 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (9 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h29 : 29 ≤ q1 := prime_gap hp1 (a := 25) (by omega) (by decide)
  have h31 : 31 ≤ q2 := by omega
  have h37 : 37 ≤ q3 := prime_gap hp3 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q4 := prime_gap hp4 (a := 39) (by omega) (by decide)
  have s0 := sig37 a
  have s1 := sig_step (e := e0) hp0 (nd250 q0 hp0 (by omega)) s0
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) h23 e0).le
  have s2 := sig_step (e := e1) hp1 (nd_step hp1 hp0 (by omega) (nd250 q1 hp1 (by omega))) s1
  have b1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 29) h29 e1).le
  have s3 := sig_step (e := e2) hp2 (nd_step hp2 hp1 (by omega) (nd_step hp2 hp0 (by omega) (nd250 q2 hp2 (by omega)))) s2
  have b2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 31) h31 e2).le
  have s4 := sig_step (e := e3) hp3 (nd_step hp3 hp2 (by omega) (nd_step hp3 hp1 (by omega) (nd_step hp3 hp0 (by omega) (nd250 q3 hp3 (by omega))))) s3
  have b3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 37) h37 e3).le
  have s5 := sig_step (e := e4) hp4 (nd_step hp4 hp3 (by omega) (nd_step hp4 hp2 (by omega) (nd_step hp4 hp1 (by omega) (nd_step hp4 hp0 (by omega) (nd250 q4 hp4 (by omega)))))) s4
  have b4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) h41 e4).le
  have b7 := (sigmaPE_mul_sub_lt (by decide : 1 ≤ 7) a).le
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 13 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (13 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 159667200 ≤ (2 * (9 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 159667200 := by
    calc (13 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 159667200 =
          (13 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (23 - 1)) * (sigmaPE q1 e1 * (29 - 1)) * (sigmaPE q2 e2 * (31 - 1)) * (sigmaPE q3 e3 * (37 - 1)) * (sigmaPE q4 e4 * (41 - 1))) := by norm_num; ring
      _ ≤ (13 * (7 * 7 ^ a)) * ((q0 ^ e0 * 23) * (q1 ^ e1 * 29) * (q2 ^ e2 * 31) * (q3 ^ e3 * 37) * (q4 ^ e4 * 41)) := hprod
      _ = (13 * 7 * 31367009) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (18 * 159667200) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (9 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 159667200 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 9 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst e3
  change 4 ≤ a at ha
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 9 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp23 : 23 ≤ p
  · exact FivePrimes.bound23 hp hq1 hq2 hq3 hq4 hp23 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

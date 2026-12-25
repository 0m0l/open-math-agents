import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-
The first free prime is ≤29, by the geometric upper bound for 31,37,41,43,47.
For 17, 19, 23 and 29, prove interval coverage with margin
46 by lifting from the first power. Check its four later lifts, and separately
exclude the ten exceptional excesses of 15752961 below 46. The size constraint
leaves 24 first prime powers. All checks are reduced by the kernel.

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

private def Ds : List ℕ := [2, 5, 6, 14, 15, 18, 23, 26, 42, 45]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (6561 * u) + D ∧ 6561 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (6561 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (6561 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (6561 * (u * T)) + D ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (6561 * (u * q ^ e * T)) + D := hW
        _ = 2 * (6561 * (u * (q ^ e * T))) + D := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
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
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (6561 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 6561 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (6561 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (6561 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (6561 * u) * (q - 1) ^ ys.length)
          = 2 * (6561 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 6561 * u * q ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (6561 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (6561 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (6561 * (u * T)) := by
    rw [show 2 * (6561 * (u * T)) = 2 * (6561 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (6561 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (6561 * u))) 0) && Nat.blt s (2 * (6561 * u))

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
  let m := 6561 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (6561 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (6561 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (6561 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (6561 * u)) ∣ D)
    (hlt : s < 2 * (6561 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (6561 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 6561 * u * q ^ e < NB := by
      calc 6561 * u * q ^ e = 6561 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s)) = true then
        (s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (6561 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 6561 * (u * q ^ j * T) := by
          have hp : 0 < 6561 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 6561 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 6561 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 6561 * u * q ^ j * q ^ k' ≤ 6561 * (u * q ^ e * T) := by
        calc 6561 * u * q ^ j * q ^ k' ≤ 6561 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 6561 * (u * q ^ e * T) := by ring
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
  ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 92 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 46 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 46 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 46 ≤ x := by
        have h0 : p * 46 = 46 * p := Nat.mul_comm p 46
        have : p * 46 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 46 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 92) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 92 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 50 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (4 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 3) (by omega) (by omega)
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


private lemma sig15752961 : ∑ d ∈ Nat.divisors 15752961, d = 27564641 := by
  rw [show (15752961 : ℕ) = 3 ^ 8 * 7 ^ 4 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 15752961 % d = 0 ∧ d < 15752961) {N : ℕ}
    (hN : 15752961 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (15752961 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 15752961 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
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
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩

private lemma sub15752961 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 15752961) : R ⊆ Nat.divisors 15752961 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [89266779, 38257191, 29755593, 15752961, 12752397, 9918531, 5465313, 5250987, 4250799, 3306177, 2250423, 1821771, 1750329, 1416933, 1102059, 780759, 750141, 607257, 583443, 472311, 367353, 321489, 260253, 250047, 202419, 194481, 157437, 122451, 111537, 107163, 86751, 83349, 67473, 64827, 52479, 45927, 40817, 37179, 35721, 28917, 27783, 22491, 21609, 17493, 15309, 12393, 11907, 9639, 9261, 7497, 7203, 6561, 5831, 5103, 4131, 3969, 3213, 3087, 2499, 2401, 2187, 1701, 1377, 1323, 1071, 1029, 833, 729, 567, 459, 441, 357, 343, 243, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (267800337 % d) 0 && Nat.blt d 267800337) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 228363155 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 228363155 → ∃ T ⊆ (267800337 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (267800337 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (267800337 : ℕ).properDivisors, d = 228363201 := by
  have h := propsum (N := 15752961 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig15752961,
    show sigmaPE 17 1 = 18 by rfl, show 15752961 * 17 ^ 1 = 267800337 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 27564641 * 18 = 228363201 + 267800337))

private lemma cov_base17 : Cov 267800337 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 15752961, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub15752961 (by decide), by decide⟩
  · exact ⟨{1}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub15752961 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{147}, sub15752961 (by decide), by decide⟩
  · exact ⟨{63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{49}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub15752961 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (15752961 * 17 ^ (k + 1))
  | 0 => by
    rw [show 15752961 * 17 ^ (0 + 1) = 267800337 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 267800337) (N := 15752961 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig15752961]
      omega

private def baseL19 : List ℕ := [99768753, 42758037, 33256251, 15752961, 14252679, 11085417, 6108291, 5250987, 4750893, 3695139, 2250423, 2036097, 1750329, 1583631, 1231713, 872613, 750141, 678699, 583443, 527877, 410571, 321489, 290871, 250047, 226233, 194481, 175959, 136857, 124659, 107163, 96957, 83349, 75411, 64827, 58653, 45927, 45619, 41553, 35721, 32319, 27783, 25137, 21609, 19551, 15309, 13851, 11907, 10773, 9261, 8379, 7203, 6561, 6517, 5103, 4617, 3969, 3591, 3087, 2793, 2401, 2187, 1701, 1539, 1323, 1197, 1029, 931, 729, 567, 513, 441, 399, 343, 243, 189, 171, 147, 133, 81, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (299306259 % d) 0 && Nat.blt d 299306259) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 251986515 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 251986515 → ∃ T ⊆ (299306259 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (299306259 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (299306259 : ℕ).properDivisors, d = 251986561 := by
  have h := propsum (N := 15752961 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig15752961,
    show sigmaPE 19 1 = 20 by rfl, show 15752961 * 19 ^ 1 = 299306259 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 27564641 * 20 = 251986561 + 299306259))

private lemma cov_base19 : Cov 299306259 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 15752961, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub15752961 (by decide), by decide⟩
  · exact ⟨{1}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub15752961 (by decide), by decide⟩
  · exact ⟨{81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{49}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{147}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub15752961 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (15752961 * 19 ^ (k + 1))
  | 0 => by
    rw [show 15752961 * 19 ^ (0 + 1) = 299306259 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 299306259) (N := 15752961 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig15752961]
      omega

private def baseL23 : List ℕ := [120772701, 51759729, 40257567, 17253243, 15752961, 13419189, 7394247, 5751081, 5250987, 4473063, 2464749, 2250423, 1917027, 1750329, 1491021, 1056321, 821583, 750141, 639009, 583443, 497007, 352107, 321489, 273861, 250047, 213003, 194481, 165669, 150903, 117369, 107163, 91287, 83349, 71001, 64827, 55223, 50301, 45927, 39123, 35721, 30429, 27783, 23667, 21609, 16767, 15309, 13041, 11907, 10143, 9261, 7889, 7203, 6561, 5589, 5103, 4347, 3969, 3381, 3087, 2401, 2187, 1863, 1701, 1449, 1323, 1127, 1029, 729, 621, 567, 483, 441, 343, 243, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (362318103 % d) 0 && Nat.blt d 362318103) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 299233235 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 299233235 → ∃ T ⊆ (362318103 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (362318103 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (362318103 : ℕ).properDivisors, d = 299233281 := by
  have h := propsum (N := 15752961 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig15752961,
    show sigmaPE 23 1 = 24 by rfl, show 15752961 * 23 ^ 1 = 362318103 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 27564641 * 24 = 299233281 + 362318103))

private lemma cov_base23 : Cov 362318103 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 15752961, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub15752961 (by decide), by decide⟩
  · exact ⟨{1}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3}, sub15752961 (by decide), by decide⟩
  · exact ⟨{27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub15752961 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (15752961 * 23 ^ (k + 1))
  | 0 => by
    rw [show 15752961 * 23 ^ (0 + 1) = 362318103 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 362318103) (N := 15752961 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig15752961]
      omega

private def baseL29 : List ℕ := [152278623, 65262267, 50759541, 21754089, 16919847, 15752961, 9323181, 7251363, 5639949, 5250987, 3107727, 2417121, 2250423, 1879983, 1750329, 1331883, 1035909, 805707, 750141, 626661, 583443, 443961, 345303, 321489, 268569, 250047, 208887, 194481, 190269, 147987, 115101, 107163, 89523, 83349, 69629, 64827, 63423, 49329, 45927, 38367, 35721, 29841, 27783, 21609, 21141, 16443, 15309, 12789, 11907, 9947, 9261, 7203, 7047, 6561, 5481, 5103, 4263, 3969, 3087, 2401, 2349, 2187, 1827, 1701, 1421, 1323, 1029, 783, 729, 609, 567, 441, 343, 261, 243, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (456835869 % d) 0 && Nat.blt d 456835869) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 370103315 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 370103315 → ∃ T ⊆ (456835869 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (456835869 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (456835869 : ℕ).properDivisors, d = 370103361 := by
  have h := propsum (N := 15752961 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig15752961,
    show sigmaPE 29 1 = 30 by rfl, show 15752961 * 29 ^ 1 = 456835869 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 27564641 * 30 = 370103361 + 456835869))

private lemma cov_base29 : Cov 456835869 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 15752961, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub15752961 (by decide), by decide⟩
  · exact ⟨{1}, sub15752961 (by decide), by decide⟩
  · exact ⟨{147}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub15752961 (by decide), by decide⟩
  · exact ⟨{63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub15752961 (by decide), by decide⟩
  · exact ⟨{9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub15752961 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{49}, sub15752961 (by decide), by decide⟩
  · exact ⟨{21}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub15752961 (by decide), by decide⟩
  · exact ⟨{81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub15752961 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub15752961 (by decide), by decide⟩
  · exact ⟨{27}, sub15752961 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub15752961 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (15752961 * 29 ^ (k + 1))
  | 0 => by
    rw [show 15752961 * 29 ^ (0 + 1) = 456835869 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 456835869) (N := 15752961 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig15752961]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (656100 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 656100 * x * x ≤ 656100 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (6561 * (u * q ^ e)) < s * sigmaPE q e ∧ 6561 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 6561 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (6561 * (u * T)) < s * W ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (6561 * (u * (q ^ e * T))) = 2 * (6561 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 11573 * u ≤ s) : 11573 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 11573 * (u * q ^ e) = (11573 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 11573 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 656100 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 100 * u ≤ q := by omega
      have h1 : 656100 * u * u ≤ 6561 * (u * T) := by
        calc 656100 * u * u = 6561 * u * (100 * u) := by ring
          _ ≤ 6561 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 6561 * (u * T) := by ring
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
    have e1 : 2 * (6561 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (6561 * u) * (t - 1) ^ ys.length * T
          = 2 * (6561 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 6561 * u * t ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ htT
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 6561 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    6561 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 6561 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (6561 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 11573 * u ≤ s)
    (hnext : ∀ u' s', 11573 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 11573 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  11573 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 11573 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 11573 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 6561 * u)
    (hs : ∑ d ∈ (6561 * u).divisors, d = s) :
    ∑ d ∈ (6561 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 6561 * (u * q ^ e) = 6561 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 6561 * u) : ¬ q ∣ 6561 * (u * p ^ k) := by
  rw [show 6561 * (u * p ^ k) = 6561 * u * p ^ k by ring]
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
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (6561 * u0).divisors, d = S0)
    (hcov0 : Cov (6561 * u0)) (h15752961 : 15752961 ∣ 6561 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 6561 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 6561 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 6561 * u0 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 6561 * u0 ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 6561 * (u0 * q1 ^ e1) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 6561 * u0) (by omega)
  have hP1 := propsum (N := 6561 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h15752961 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 6561 * u := fun u => ⟨2187 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (6561 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 6561 * u0 * q1 ^ e1 = 6561 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 6561 * (u0 * q1 ^ e1) * q2 ^ e2 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 1303654163 17097795519480 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1303654163 17097795519480 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1303654163 17097795519480 1763 2805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1303654163 17097795519480 2805 3765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1303654163 17097795519480 3765 NB (by decide +kernel) rfl (by decide)))))

private theorem near1 : Good 2 33347489 436623913440 45 NB :=
  (chkN_sound [] sk_nil 2 33347489 436623913440 45 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 61659507161 807754239864000 45 NB :=
  (chkN_sound [] sk_nil 2 61659507161 807754239864000 45 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 2699595563 35138301761160 61 NB :=
  (chkN_sound [] sk_nil 2 2699595563 35138301761160 61 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 47306903 615242787120 63 NB :=
  (chkN_sound [] sk_nil 2 47306903 615242787120 63 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 176028986063 2289933653660640 63 NB :=
  (chkN_sound [] sk_nil 2 176028986063 2289933653660640 63 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 3909411443 50737683395880 73 NB :=
  (chkN_sound [] sk_nil 2 3909411443 50737683395880 73 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 56613179 734322036240 75 NB :=
  (chkN_sound [] sk_nil 2 56613179 734322036240 75 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 301691630891 3913936453159200 75 NB :=
  (chkN_sound [] sk_nil 2 301691630891 3913936453159200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 3 775523 9923270760 21 NB :=
  (good_split (chkN_sound [(2, 1303654163, 17097795519480, 43), (2, 33347489, 436623913440, 45), (2, 61659507161, 807754239864000, 45), (2, 2699595563, 35138301761160, 61), (2, 47306903, 615242787120, 63), (2, 176028986063, 2289933653660640, 63), (2, 3909411443, 50737683395880, 73), (2, 56613179, 734322036240, 75), (2, 301691630891, 3913936453159200, 75)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 sk_nil))))))))) 3 775523 9923270760 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 775523 9923270760 79 NB (by decide +kernel) rfl (by decide)))

private theorem near10 : Good 2 20437357619 265824577118880 75 NB :=
  (chkN_sound [] sk_nil 2 20437357619 265824577118880 75 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 22117140437 287377921209600 81 NB :=
  (chkN_sound [] sk_nil 2 22117140437 287377921209600 81 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 2217593283563 28777306585126320 91 NB :=
  (chkN_sound [] sk_nil 2 2217593283563 28777306585126320 91 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 2855910754403 37010684027781360 103 NB :=
  (chkN_sound [] sk_nil 2 2855910754403 37010684027781360 103 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 28836271709 373591297572480 105 NB :=
  (chkN_sound [] sk_nil 2 28836271709 373591297572480 105 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 30516054527 395144641663200 111 NB :=
  (chkN_sound [] sk_nil 2 30516054527 395144641663200 111 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 3574857800507 46278621986790960 115 NB :=
  (chkN_sound [] sk_nil 2 3574857800507 46278621986790960 115 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 35555402981 459804673935360 129 NB :=
  (chkN_sound [] sk_nil 2 35555402981 459804673935360 129 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 3 279963803 3592224015120 21 NB :=
  (chkN_sound [(2, 20437357619, 265824577118880, 75), (2, 22117140437, 287377921209600, 81), (2, 2217593283563, 28777306585126320, 91), (2, 2855910754403, 37010684027781360, 103), (2, 28836271709, 373591297572480, 105), (2, 30516054527, 395144641663200, 111), (2, 3574857800507, 46278621986790960, 115), (2, 35555402981, 459804673935360, 129)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 sk_nil)))))))) 3 279963803 3592224015120 21 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 3 5319312257 68252752450818 21 NB :=
  (chkN_sound [] sk_nil 3 5319312257 68252752450818 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 3 11422270097 145158100840818 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 11422270097 145158100840818 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11422270097 145158100840818 89 NB (by decide +kernel) rfl (by decide)))

private theorem near21 : Good 2 75828557273 975381602686686 49 NB :=
  (chkN_sound [] sk_nil 2 75828557273 975381602686686 49 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 2093952917 26793823379076 63 NB :=
  (chkN_sound [] sk_nil 2 2093952917 26793823379076 63 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 7791598804157 99726610616920872 63 NB :=
  (chkN_sound [] sk_nil 2 7791598804157 99726610616920872 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 3 34327097 432158441598 31 NB :=
  (good_split (chkN_sound [(2, 75828557273, 975381602686686, 49), (2, 2093952917, 26793823379076, 63), (2, 7791598804157, 99726610616920872, 63)] (sk_cons near21 (sk_cons near22 (sk_cons near23 sk_nil))) 3 34327097 432158441598 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34327097 432158441598 63 NB (by decide +kernel) rfl (by decide)))

private theorem near25 : Good 3 1265327 15877233216 33 NB :=
  (chkN_sound [] sk_nil 3 1265327 15877233216 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 1510229 18854214444 39 NB :=
  (chkN_sound [] sk_nil 3 1510229 18854214444 39 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 115339086737 1437090552280890 43 NB :=
  (chkN_sound [] sk_nil 3 115339086737 1437090552280890 43 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 1755131 21831195672 45 NB :=
  (chkN_sound [] sk_nil 3 1755131 21831195672 45 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 3245237219 40387711993200 45 NB :=
  (chkN_sound [] sk_nil 3 3245237219 40387711993200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 4 40817 496163538 19 NB :=
  (good_split (chkN_sound [(3, 775523, 9923270760, 21), (3, 279963803, 3592224015120, 21), (3, 5319312257, 68252752450818, 21), (3, 11422270097, 145158100840818, 25), (3, 34327097, 432158441598, 31), (3, 1265327, 15877233216, 33), (3, 1510229, 18854214444, 39), (3, 115339086737, 1437090552280890, 43), (3, 1755131, 21831195672, 45), (3, 3245237219, 40387711993200, 45)] (sk_cons near9 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 4 40817 496163538 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 40817 496163538 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 2 619642877 8123850995520 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 619642877 8123850995520 49 1383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619642877 8123850995520 1383 2059 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 619642877 8123850995520 2059 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 2 29123215219 381990243685180 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 29123215219 381990243685180 49 1769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29123215219 381990243685180 1769 NB (by decide +kernel) rfl (by decide)))

private theorem near33 : Good 2 37033549819 484553862503620 55 NB :=
  (chkN_sound [] sk_nil 2 37033549819 484553862503620 55 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 777849569 10154813744400 61 NB :=
  (chkN_sound [] sk_nil 2 777849569 10154813744400 61 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 804217351 10493307535880 63 NB :=
  (chkN_sound [] sk_nil 2 804217351 10493307535880 63 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 2992492763071 39056090648545360 63 NB :=
  (chkN_sound [] sk_nil 2 2992492763071 39056090648545360 63 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 936056261 12185776493280 73 NB :=
  (chkN_sound [] sk_nil 2 936056261 12185776493280 73 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 66459994531 865359377918620 73 NB :=
  (chkN_sound [] sk_nil 2 66459994531 865359377918620 73 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 962424043 12524270284760 75 NB :=
  (chkN_sound [] sk_nil 2 962424043 12524270284760 75 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 70256955139 914440977683220 75 NB :=
  (chkN_sound [] sk_nil 2 70256955139 914440977683220 75 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 5128757725147 66754360617770800 75 NB :=
  (chkN_sound [] sk_nil 2 5128757725147 66754360617770800 75 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 124047230419 1609030237800180 99 NB :=
  (chkN_sound [] sk_nil 2 124047230419 1609030237800180 99 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 134488872091 1743750766809220 103 NB :=
  (chkN_sound [] sk_nil 2 134488872091 1743750766809220 103 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1357940773 17601677156960 105 NB :=
  (chkN_sound [] sk_nil 2 1357940773 17601677156960 105 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 139867899619 1813141994062620 105 NB :=
  (chkN_sound [] sk_nil 2 139867899619 1813141994062620 105 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 150942368059 1955986374067180 109 NB :=
  (chkN_sound [] sk_nil 2 150942368059 1955986374067180 109 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 1437044119 18617158531400 111 NB :=
  (chkN_sound [] sk_nil 2 1437044119 18617158531400 111 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 168345104179 2180407757818420 115 NB :=
  (chkN_sound [] sk_nil 2 168345104179 2180407757818420 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 3 13183891 169246895740 21 NB :=
  (good_split (chkN_sound [(2, 619642877, 8123850995520, 49), (2, 29123215219, 381990243685180, 49), (2, 37033549819, 484553862503620, 55), (2, 777849569, 10154813744400, 61), (2, 804217351, 10493307535880, 63), (2, 2992492763071, 39056090648545360, 63), (2, 936056261, 12185776493280, 73), (2, 66459994531, 865359377918620, 73), (2, 962424043, 12524270284760, 75), (2, 70256955139, 914440977683220, 75), (2, 5128757725147, 66754360617770800, 75)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 sk_nil))))))))))) 3 13183891 169246895740 21 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 124047230419, 1609030237800180, 99), (2, 134488872091, 1743750766809220, 103), (2, 1357940773, 17601677156960, 105), (2, 139867899619, 1813141994062620, 105), (2, 150942368059, 1955986374067180, 109), (2, 1437044119, 18617158531400, 111), (2, 168345104179, 2180407757818420, 115)] (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 sk_nil))))))) 3 13183891 169246895740 75 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13183891 169246895740 125 NB (by decide +kernel) rfl (by decide))))

private theorem near50 : Good 2 14779141811 193449201830820 61 NB :=
  (chkN_sound [] sk_nil 2 14779141811 193449201830820 61 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 15280129669 199897508558514 63 NB :=
  (chkN_sound [] sk_nil 2 15280129669 199897508558514 63 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 18286056817 238587348924678 75 NB :=
  (chkN_sound [] sk_nil 2 18286056817 238587348924678 75 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 1334882147641 17420100624865341 75 NB :=
  (chkN_sound [] sk_nil 2 1334882147641 17420100624865341 75 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 19789020391 257932269107760 81 NB :=
  (chkN_sound [] sk_nil 2 19789020391 257932269107760 81 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 1984162411609 25828692597778317 91 NB :=
  (chkN_sound [] sk_nil 2 1984162411609 25828692597778317 91 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 2356897377961 30652026030093429 99 NB :=
  (chkN_sound [] sk_nil 2 2356897377961 30652026030093429 99 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 2555288569729 33218452107715641 103 NB :=
  (chkN_sound [] sk_nil 2 2555288569729 33218452107715641 103 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 25800874687 335311949840088 105 NB :=
  (chkN_sound [] sk_nil 2 25800874687 335311949840088 105 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 2657490092761 34540354986892911 105 NB :=
  (chkN_sound [] sk_nil 2 2657490092761 34540354986892911 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 3 250493929 3224153363847 21 NB :=
  (good_split (chkN_sound [(2, 14779141811, 193449201830820, 61), (2, 15280129669, 199897508558514, 63), (2, 18286056817, 238587348924678, 75), (2, 1334882147641, 17420100624865341, 75), (2, 19789020391, 257932269107760, 81), (2, 1984162411609, 25828692597778317, 91), (2, 2356897377961, 30652026030093429, 99), (2, 2555288569729, 33218452107715641, 103), (2, 25800874687, 335311949840088, 105), (2, 2657490092761, 34540354986892911, 105)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil)))))))))) 3 250493929 3224153363847 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 250493929 3224153363847 105 NB (by decide +kernel) rfl (by decide)))

private theorem near61 : Good 2 280803694409 3676042575472800 61 NB :=
  (chkN_sound [] sk_nil 2 280803694409 3676042575472800 61 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 290322463711 3798577327988560 63 NB :=
  (chkN_sound [] sk_nil 2 290322463711 3798577327988560 63 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 395028926033 5146459605661920 85 NB :=
  (chkN_sound [] sk_nil 2 395028926033 5146459605661920 85 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 423585233939 5514063863209200 91 NB :=
  (chkN_sound [] sk_nil 2 423585233939 5514063863209200 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 3 4759384651 61267376257880 21 NB :=
  (good_split (chkN_sound [(2, 280803694409, 3676042575472800, 61), (2, 290322463711, 3798577327988560, 63), (2, 395028926033, 5146459605661920, 85), (2, 423585233939, 5514063863209200, 91)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil)))) 3 4759384651 61267376257880 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4759384651 61267376257880 103 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 590499539 7717658445744 39 NB :=
  (chkN_sound [] sk_nil 2 590499539 7717658445744 39 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 686256221 8936236095072 45 NB :=
  (chkN_sound [] sk_nil 2 686256221 8936236095072 45 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 1268887752629 16532036775883200 45 NB :=
  (chkN_sound [] sk_nil 2 1268887752629 16532036775883200 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 750094009 9748621194624 49 NB :=
  (chkN_sound [] sk_nil 2 750094009 9748621194624 49 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 35254418423 458388292422216 49 NB :=
  (chkN_sound [] sk_nil 2 35254418423 458388292422216 49 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 44830086623 581464635004344 55 NB :=
  (chkN_sound [] sk_nil 2 44830086623 581464635004344 55 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 941607373 12185776493280 61 NB :=
  (chkN_sound [] sk_nil 2 941607373 12185776493280 61 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 55554835007 719163909378408 61 NB :=
  (chkN_sound [] sk_nil 2 55554835007 719163909378408 61 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 973526267 12591969043056 63 NB :=
  (chkN_sound [] sk_nil 2 973526267 12591969043056 63 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 59385102287 768313207901304 63 NB :=
  (chkN_sound [] sk_nil 2 59385102287 768313207901304 63 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 3622491239507 46867308778254432 63 NB :=
  (chkN_sound [] sk_nil 2 3622491239507 46867308778254432 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 3 15959447 203096274888 25 NB :=
  (good_split (chkN_sound [(2, 590499539, 7717658445744, 39), (2, 686256221, 8936236095072, 45), (2, 1268887752629, 16532036775883200, 45), (2, 750094009, 9748621194624, 49), (2, 35254418423, 458388292422216, 49), (2, 44830086623, 581464635004344, 55), (2, 941607373, 12185776493280, 61), (2, 55554835007, 719163909378408, 61), (2, 973526267, 12591969043056, 63), (2, 59385102287, 768313207901304, 63), (2, 3622491239507, 46867308778254432, 63)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 sk_nil))))))))))) 3 15959447 203096274888 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15959447 203096274888 63 NB (by decide +kernel) rfl (by decide)))

private theorem near78 : Good 2 13581489397 177827713354018 39 NB :=
  (chkN_sound [] sk_nil 2 13581489397 177827713354018 39 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 678707402569 8858627931030423 45 NB :=
  (chkN_sound [] sk_nil 2 678707402569 8858627931030423 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 17252162207 224624480026128 49 NB :=
  (chkN_sound [] sk_nil 2 17252162207 224624480026128 49 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 810851623729 10562030237895227 49 NB :=
  (chkN_sound [] sk_nil 2 810851623729 10562030237895227 49 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 1277761205161 16570735078594151 61 NB :=
  (chkN_sound [] sk_nil 2 1277761205161 16570735078594151 61 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 22391104141 290139953367082 63 NB :=
  (chkN_sound [] sk_nil 2 22391104141 290139953367082 63 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 1365857352601 17703216832059213 63 NB :=
  (chkN_sound [] sk_nil 2 1365857352601 17703216832059213 63 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1850386163521 23927186799449843 73 NB :=
  (chkN_sound [] sk_nil 2 1850386163521 23927186799449843 73 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 26795911513 346296073373614 75 NB :=
  (chkN_sound [] sk_nil 2 26795911513 346296073373614 75 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1956101540449 25284293032941033 75 NB :=
  (chkN_sound [] sk_nil 2 1956101540449 25284293032941033 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 367067281 4679676667211 25 NB :=
  (good_split (chkN_sound [(2, 13581489397, 177827713354018, 39), (2, 678707402569, 8858627931030423, 45), (2, 17252162207, 224624480026128, 49), (2, 810851623729, 10562030237895227, 49), (2, 1277761205161, 16570735078594151, 61), (2, 22391104141, 290139953367082, 63), (2, 1365857352601, 17703216832059213, 63), (2, 1850386163521, 23927186799449843, 73), (2, 26795911513, 346296073373614, 75), (2, 1956101540449, 25284293032941033, 75)] (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil)))))))))) 3 367067281 4679676667211 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 367067281 4679676667211 75 NB (by decide +kernel) rfl (by decide)))

private theorem near89 : Good 2 312374256131 4090358976244320 39 NB :=
  (chkN_sound [] sk_nil 2 312374256131 4090358976244320 39 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 3 8442547463 107641025690640 25 NB :=
  (chkN_sound [(2, 312374256131, 4090358976244320, 39)] (sk_cons near89 sk_nil) 3 8442547463 107641025690640 25 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 744542897 9647073057180 39 NB :=
  (chkN_sound [] sk_nil 2 744542897 9647073057180 39 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 1019279225993 13216490088336600 39 NB :=
  (chkN_sound [] sk_nil 2 1019279225993 13216490088336600 39 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 33826394861 437418602040030 43 NB :=
  (chkN_sound [] sk_nil 2 33826394861 437418602040030 43 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 865279583 11170295118840 45 NB :=
  (chkN_sound [] sk_nil 2 865279583 11170295118840 45 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 37207022069 480576560453730 45 NB :=
  (chkN_sound [] sk_nil 2 37207022069 480576560453730 45 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 1599901948967 20665045969854000 45 NB :=
  (chkN_sound [] sk_nil 2 1599901948967 20665045969854000 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 945770707 12185776493280 49 NB :=
  (chkN_sound [] sk_nil 2 945770707 12185776493280 49 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 44451223229 572985365527770 49 NB :=
  (chkN_sound [] sk_nil 2 44451223229 572985365527770 49 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 56524891829 726830793755430 55 NB :=
  (chkN_sound [] sk_nil 2 56524891829 726830793755430 55 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 1187244079 15232220616600 61 NB :=
  (chkN_sound [] sk_nil 2 1187244079 15232220616600 61 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 70047400661 898954886723010 61 NB :=
  (chkN_sound [] sk_nil 2 70047400661 898954886723010 61 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 4132796638999 53038592187001200 61 NB :=
  (chkN_sound [] sk_nil 2 4132796638999 53038592187001200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 3 20122781 253870343610 31 NB :=
  (good_split (chkN_sound [(2, 744542897, 9647073057180, 39), (2, 1019279225993, 13216490088336600, 39), (2, 33826394861, 437418602040030, 43), (2, 865279583, 11170295118840, 45), (2, 37207022069, 480576560453730, 45), (2, 1599901948967, 20665045969854000, 45), (2, 945770707, 12185776493280, 49), (2, 44451223229, 572985365527770, 49), (2, 56524891829, 726830793755430, 55), (2, 1187244079, 15232220616600, 61), (2, 70047400661, 898954886723010, 61), (2, 4132796638999, 53038592187001200, 61)] (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 sk_nil)))))))))))) 3 20122781 253870343610 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20122781 253870343610 61 NB (by decide +kernel) rfl (by decide)))

private theorem near104 : Good 2 21591744013 280086687760126 39 NB :=
  (chkN_sound [] sk_nil 2 21591744013 280086687760126 39 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 23925986609 309569496998034 43 NB :=
  (chkN_sound [] sk_nil 2 23925986609 309569496998034 43 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 980965450969 12699720079228871 43 NB :=
  (chkN_sound [] sk_nil 2 980965450969 12699720079228871 43 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 25093107907 324310901616988 45 NB :=
  (chkN_sound [] sk_nil 2 25093107907 324310901616988 45 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1079003640001 13952739471839961 45 NB :=
  (chkN_sound [] sk_nil 2 1079003640001 13952739471839961 45 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 27427350503 353793710854896 49 NB :=
  (chkN_sound [] sk_nil 2 27427350503 353793710854896 49 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 1289085473641 16635675112489589 49 NB :=
  (chkN_sound [] sk_nil 2 1289085473641 16635675112489589 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 583560649 7370702309477 31 NB :=
  (good_split (chkN_sound [(2, 21591744013, 280086687760126, 39), (2, 23925986609, 309569496998034, 43), (2, 980965450969, 12699720079228871, 43), (2, 25093107907, 324310901616988, 45), (2, 1079003640001, 13952739471839961, 45), (2, 27427350503, 353793710854896, 49), (2, 1289085473641, 16635675112489589, 49)] (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil))))))) 3 583560649 7370702309477 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 583560649 7370702309477 55 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 3 16923258821 213758829319620 31 NB :=
  (chkN_sound [] sk_nil 3 16923258821 213758829319620 31 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 490774505809 6199014512613767 31 NB :=
  (chkN_sound [] sk_nil 3 490774505809 6199014512613767 31 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 924954037 11914981460096 45 NB :=
  (chkN_sound [] sk_nil 2 924954037 11914981460096 45 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 39773023591 512614997817312 45 NB :=
  (chkN_sound [] sk_nil 2 39773023591 512614997817312 45 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1710240014413 22042715701177600 45 NB :=
  (chkN_sound [] sk_nil 2 1710240014413 22042715701177600 45 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 1010996273 12998161592832 49 NB :=
  (chkN_sound [] sk_nil 2 1010996273 12998161592832 49 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 47516824831 611184389896288 49 NB :=
  (chkN_sound [] sk_nil 2 47516824831 611184389896288 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 3 21510559 270795033184 33 NB :=
  (good_split (chkN_sound [(2, 924954037, 11914981460096, 45), (2, 39773023591, 512614997817312, 45), (2, 1710240014413, 22042715701177600, 45), (2, 1010996273, 12998161592832, 49), (2, 47516824831, 611184389896288, 49)] (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 sk_nil))))) 3 21510559 270795033184 33 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21510559 270795033184 55 NB (by decide +kernel) rfl (by decide)))

private theorem near120 : Good 3 666827329 8403108373491 33 NB :=
  (chkN_sound [] sk_nil 3 666827329 8403108373491 33 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 3 25673893 321569101906 39 NB :=
  (chkN_sound [] sk_nil 3 25673893 321569101906 39 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 3 1166427409 14580620068001 43 NB :=
  (chkN_sound [] sk_nil 3 1166427409 14580620068001 43 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 3 47823523769 597813885132828 43 NB :=
  (chkN_sound [] sk_nil 3 47823523769 597813885132828 43 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 3 29837227 372343170628 45 NB :=
  (chkN_sound [] sk_nil 3 29837227 372343170628 45 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 3 1283000761 16019218681791 45 NB :=
  (chkN_sound [] sk_nil 3 1283000761 16019218681791 45 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 3 55169032723 688834865661800 45 NB :=
  (chkN_sound [] sk_nil 3 55169032723 688834865661800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 4 693889 8462344787 19 NB :=
  (good_split (chkN_sound [(3, 13183891, 169246895740, 21), (3, 250493929, 3224153363847, 21), (3, 4759384651, 61267376257880, 21), (3, 15959447, 203096274888, 25), (3, 367067281, 4679676667211, 25), (3, 8442547463, 107641025690640, 25), (3, 20122781, 253870343610, 31), (3, 583560649, 7370702309477, 31), (3, 16923258821, 213758829319620, 31), (3, 490774505809, 6199014512613767, 31)] (sk_cons near49 (sk_cons near60 (sk_cons near65 (sk_cons near77 (sk_cons near88 (sk_cons near90 (sk_cons near103 (sk_cons near111 (sk_cons near112 (sk_cons near113 sk_nil)))))))))) 4 693889 8462344787 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 21510559, 270795033184, 33), (3, 666827329, 8403108373491, 33), (3, 25673893, 321569101906, 39), (3, 1166427409, 14580620068001, 43), (3, 47823523769, 597813885132828, 43), (3, 29837227, 372343170628, 45), (3, 1283000761, 16019218681791, 45), (3, 55169032723, 688834865661800, 45)] (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil)))))))) 4 693889 8462344787 31 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 693889 8462344787 47 NB (by decide +kernel) rfl (by decide))))

private theorem near128 : Good 2 1129819907027 14713928184805200 73 NB :=
  (chkN_sound [] sk_nil 2 1129819907027 14713928184805200 73 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 16361208731 212953390509600 75 NB :=
  (chkN_sound [] sk_nil 2 16361208731 212953390509600 75 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 17705965613 230219881632000 81 NB :=
  (chkN_sound [] sk_nil 2 17705965613 230219881632000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near131 : Good 3 224126147 2877748520400 21 NB :=
  (good_split (chkN_sound [(2, 1129819907027, 14713928184805200, 73), (2, 16361208731, 212953390509600, 75), (2, 17705965613, 230219881632000, 81)] (sk_cons near128 (sk_cons near129 (sk_cons near130 sk_nil))) 3 224126147 2877748520400 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224126147 2877748520400 99 NB (by decide +kernel) rfl (by decide)))

private theorem near132 : Good 3 597508511789 7490779398601200 39 NB :=
  (chkN_sound [] sk_nil 3 597508511789 7490779398601200 39 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 19829265953 247918035032460 43 NB :=
  (chkN_sound [] sk_nil 3 19829265953 247918035032460 43 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 507232859 6331046744880 45 NB :=
  (chkN_sound [] sk_nil 3 507232859 6331046744880 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 4 11796113 143887426020 19 NB :=
  (good_split (chkN_sound [(3, 224126147, 2877748520400, 21), (3, 597508511789, 7490779398601200, 39), (3, 19829265953, 247918035032460, 43), (3, 507232859, 6331046744880, 45)] (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil)))) 4 11796113 143887426020 19 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11796113 143887426020 53 NB (by decide +kernel) rfl (by decide)))

private theorem near136 : Good 2 179076791453 2348269254701760 49 NB :=
  (chkN_sound [] sk_nil 2 179076791453 2348269254701760 49 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 270520259429 3522403882052640 73 NB :=
  (chkN_sound [] sk_nil 2 270520259429 3522403882052640 73 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 278140548427 3620248434331880 75 NB :=
  (chkN_sound [] sk_nil 2 278140548427 3620248434331880 75 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 301001415421 3913782091169600 81 NB :=
  (chkN_sound [] sk_nil 2 301001415421 3913782091169600 81 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 316241993417 4109471195728080 85 NB :=
  (chkN_sound [] sk_nil 2 316241993417 4109471195728080 85 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 339102860411 4403004852565800 91 NB :=
  (chkN_sound [] sk_nil 2 339102860411 4403004852565800 91 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 392444883397 5087916718520480 105 NB :=
  (chkN_sound [] sk_nil 2 392444883397 5087916718520480 105 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 415305750391 5381450375358200 111 NB :=
  (chkN_sound [] sk_nil 2 415305750391 5381450375358200 111 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 499128929369 6457740450429840 133 NB :=
  (chkN_sound [] sk_nil 2 499128929369 6457740450429840 133 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 3 3810144499 48922276139620 21 NB :=
  (chkN_sound [(2, 179076791453, 2348269254701760, 49), (2, 270520259429, 3522403882052640, 73), (2, 278140548427, 3620248434331880, 75), (2, 301001415421, 3913782091169600, 81), (2, 316241993417, 4109471195728080, 85), (2, 339102860411, 4403004852565800, 91), (2, 392444883397, 5087916718520480, 105), (2, 415305750391, 5381450375358200, 111), (2, 499128929369, 6457740450429840, 133)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil))))))))) 3 3810144499 48922276139620 21 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 170654366771 2230855791966672 39 NB :=
  (chkN_sound [] sk_nil 2 170654366771 2230855791966672 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 3 4612280183 58706731367544 25 NB :=
  (good_split (chkN_sound [(2, 170654366771, 2230855791966672, 39)] (sk_cons near146 sk_nil) 3 4612280183 58706731367544 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4612280183 58706731367544 87 NB (by decide +kernel) rfl (by decide)))

private theorem near148 : Good 3 106082444209 1352700935260493 25 NB :=
  (chkN_sound [] sk_nil 3 106082444209 1352700935260493 25 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 343113538831 4403004852565800 61 NB :=
  (chkN_sound [] sk_nil 2 343113538831 4403004852565800 61 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 20243698791029 259850669715591630 61 NB :=
  (chkN_sound [] sk_nil 2 20243698791029 259850669715591630 61 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 354744506249 4549771680984660 63 NB :=
  (chkN_sound [] sk_nil 2 354744506249 4549771680984660 63 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 21639414881189 277609455954273690 63 NB :=
  (chkN_sound [] sk_nil 2 21639414881189 277609455954273690 63 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 3 5815483709 73383414209430 31 NB :=
  (chkN_sound [(2, 343113538831, 4403004852565800, 61), (2, 20243698791029, 259850669715591630, 61), (2, 354744506249, 4549771680984660, 63), (2, 21639414881189, 277609455954273690, 63)] (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 sk_nil)))) 3 5815483709 73383414209430 31 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 3 168649027561 2130565125880451 31 NB :=
  (chkN_sound [] sk_nil 3 168649027561 2130565125880451 31 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 3 6216551551 78275641823392 33 NB :=
  (chkN_sound [] sk_nil 3 6216551551 78275641823392 33 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 3 7419755077 92952324665278 39 NB :=
  (chkN_sound [] sk_nil 3 7419755077 92952324665278 39 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 3 337097521201 4214654089428263 43 NB :=
  (chkN_sound [] sk_nil 3 337097521201 4214654089428263 43 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 3 8622958603 107629007507164 45 NB :=
  (chkN_sound [] sk_nil 3 8622958603 107629007507164 45 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 4 200533921 2446113806981 19 NB :=
  (chkN_sound [(3, 3810144499, 48922276139620, 21), (3, 4612280183, 58706731367544, 25), (3, 106082444209, 1352700935260493, 25), (3, 5815483709, 73383414209430, 31), (3, 168649027561, 2130565125880451, 31), (3, 6216551551, 78275641823392, 33), (3, 7419755077, 92952324665278, 39), (3, 337097521201, 4214654089428263, 43), (3, 8622958603, 107629007507164, 45)] (sk_cons near145 (sk_cons near147 (sk_cons near148 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 sk_nil))))))))) 4 200533921 2446113806981 19 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 4 57954303169 706927386381047 19 NB :=
  (chkN_sound [] sk_nil 4 57954303169 706927386381047 19 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 4 985223153873 12017765596042440 19 NB :=
  (chkN_sound [] sk_nil 4 985223153873 12017765596042440 19 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 882408317 11524225109280 31 NB :=
  (chkN_sound [] sk_nil 2 882408317 11524225109280 31 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 742105394597 9692270247734880 31 NB :=
  (chkN_sound [] sk_nil 2 742105394597 9692270247734880 31 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 32526347 423392885760 33 NB :=
  (chkN_sound [] sk_nil 2 32526347 423392885760 33 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 31257819467 407303956101120 33 NB :=
  (chkN_sound [] sk_nil 2 31257819467 407303956101120 33 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 968992403477 12626435870162400 33 NB :=
  (chkN_sound [] sk_nil 2 968992403477 12626435870162400 33 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 1966439065157 25485883368797280 39 NB :=
  (chkN_sound [] sk_nil 2 1966439065157 25485883368797280 39 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 1763767397 22797060692640 43 NB :=
  (chkN_sound [] sk_nil 2 1763767397 22797060692640 43 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 2964892994357 38322414727490400 43 NB :=
  (chkN_sound [] sk_nil 2 2964892994357 38322414727490400 43 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 45117191 582165217920 45 NB :=
  (chkN_sound [] sk_nil 2 45117191 582165217920 45 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 1940039213 25046335398240 45 NB :=
  (chkN_sound [] sk_nil 2 1940039213 25046335398240 45 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 83421686159 1077005653152000 45 NB :=
  (chkN_sound [] sk_nil 2 83421686159 1077005653152000 45 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 12713983503557 163089365102458080 61 NB :=
  (chkN_sound [] sk_nil 2 12713983503557 163089365102458080 61 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 64003457 820323716160 63 NB :=
  (chkN_sound [] sk_nil 2 64003457 820323716160 63 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 3904210877 50052977713440 63 NB :=
  (chkN_sound [] sk_nil 2 3904210877 50052977713440 63 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 238156863497 3053244871547520 63 NB :=
  (chkN_sound [] sk_nil 2 238156863497 3053244871547520 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 3 1049237 13231027680 25 NB :=
  (good_split (chkN_sound [(2, 882408317, 11524225109280, 31), (2, 742105394597, 9692270247734880, 31), (2, 32526347, 423392885760, 33), (2, 31257819467, 407303956101120, 33), (2, 968992403477, 12626435870162400, 33), (2, 1966439065157, 25485883368797280, 39), (2, 1763767397, 22797060692640, 43), (2, 2964892994357, 38322414727490400, 43), (2, 45117191, 582165217920, 45), (2, 1940039213, 25046335398240, 45), (2, 83421686159, 1077005653152000, 45)] (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 sk_nil))))))))))) 3 1049237 13231027680 25 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12713983503557, 163089365102458080, 61), (2, 64003457, 820323716160, 63), (2, 3904210877, 50052977713440, 63), (2, 238156863497, 3053244871547520, 63)] (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil)))) 3 1049237 13231027680 45 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1049237 13231027680 67 NB (by decide +kernel) rfl (by decide))))

private theorem near178 : Good 2 20295391291 265537353559660 31 NB :=
  (chkN_sound [] sk_nil 2 20295391291 265537353559660 31 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 748105981 9755677742720 33 NB :=
  (chkN_sound [] sk_nil 2 748105981 9755677742720 33 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 23191285411 302730874953780 33 NB :=
  (chkN_sound [] sk_nil 2 23191285411 302730874953780 33 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 718929847741 9384961988496640 33 NB :=
  (chkN_sound [] sk_nil 2 718929847741 9384961988496640 33 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 40566650131 525282273459580 43 NB :=
  (chkN_sound [] sk_nil 2 40566650131 525282273459580 43 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 1037695393 13414056896240 45 NB :=
  (chkN_sound [] sk_nil 2 1037695393 13414056896240 45 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 44620901899 577109311467780 45 NB :=
  (chkN_sound [] sk_nil 2 44620901899 577109311467780 45 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 1134225197 14633516614080 49 NB :=
  (chkN_sound [] sk_nil 2 1134225197 14633516614080 49 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 53308584259 688080145791220 49 NB :=
  (chkN_sound [] sk_nil 2 53308584259 688080145791220 49 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 2505503460173 32340071717116800 49 NB :=
  (chkN_sound [] sk_nil 2 2505503460173 32340071717116800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 3 24132451 304864929460 25 NB :=
  (good_split (chkN_sound [(2, 20295391291, 265537353559660, 31), (2, 748105981, 9755677742720, 33), (2, 23191285411, 302730874953780, 33), (2, 718929847741, 9384961988496640, 33), (2, 40566650131, 525282273459580, 43), (2, 1037695393, 13414056896240, 45), (2, 44620901899, 577109311467780, 45), (2, 1134225197, 14633516614080, 49), (2, 53308584259, 688080145791220, 49), (2, 2505503460173, 32340071717116800, 49)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil)))))))))) 3 24132451 304864929460 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24132451 304864929460 49 NB (by decide +kernel) rfl (by decide)))

private theorem near189 : Good 2 17206437563 224398229452800 33 NB :=
  (chkN_sound [] sk_nil 2 17206437563 224398229452800 33 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 533399564453 6963357557707200 33 NB :=
  (chkN_sound [] sk_nil 2 533399564453 6963357557707200 33 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 933032953013 12082442167099200 43 NB :=
  (chkN_sound [] sk_nil 2 933032953013 12082442167099200 43 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 23866994039 308547565497600 45 NB :=
  (chkN_sound [] sk_nil 2 23866994039 308547565497600 45 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 1026280743677 13274557761067200 45 NB :=
  (chkN_sound [] sk_nil 2 1026280743677 13274557761067200 45 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 26087179531 336597344179200 49 NB :=
  (chkN_sound [] sk_nil 2 26087179531 336597344179200 49 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 1226097437957 15827087621092800 49 NB :=
  (chkN_sound [] sk_nil 2 1226097437957 15827087621092800 49 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 32747736007 420746680224000 61 NB :=
  (chkN_sound [] sk_nil 2 32747736007 420746680224000 61 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 1932116424413 24831066577886400 61 NB :=
  (chkN_sound [] sk_nil 2 1932116424413 24831066577886400 61 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 33857828753 434771569564800 63 NB :=
  (chkN_sound [] sk_nil 2 33857828753 434771569564800 63 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 2065327553933 26528078188123200 63 NB :=
  (chkN_sound [] sk_nil 2 2065327553933 26528078188123200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 3 555046373 7012444670400 25 NB :=
  (good_split (chkN_sound [(2, 17206437563, 224398229452800, 33), (2, 533399564453, 6963357557707200, 33), (2, 933032953013, 12082442167099200, 43), (2, 23866994039, 308547565497600, 45), (2, 1026280743677, 13274557761067200, 45), (2, 26087179531, 336597344179200, 49), (2, 1226097437957, 15827087621092800, 49), (2, 32747736007, 420746680224000, 61), (2, 1932116424413, 24831066577886400, 61), (2, 33857828753, 434771569564800, 63), (2, 2065327553933, 26528078188123200, 63)] (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 sk_nil))))))))))) 3 555046373 7012444670400 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 555046373 7012444670400 63 NB (by decide +kernel) rfl (by decide)))

private theorem near201 : Good 2 523408729739 6774044705904840 43 NB :=
  (chkN_sound [] sk_nil 2 523408729739 6774044705904840 43 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 21459757919299 277897119720810460 43 NB :=
  (chkN_sound [] sk_nil 2 21459757919299 277897119720810460 43 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 548940862897 7096618263328880 45 NB :=
  (chkN_sound [] sk_nil 2 548940862897 7096618263328880 45 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 23604457104571 305315872101853860 45 NB :=
  (chkN_sound [] sk_nil 2 23604457104571 305315872101853860 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 600005129213 7741765378176960 49 NB :=
  (chkN_sound [] sk_nil 2 600005129213 7741765378176960 49 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 28200241073011 364024259553029140 49 NB :=
  (chkN_sound [] sk_nil 2 28200241073011 364024259553029140 49 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 35859881020411 461764047452513260 55 NB :=
  (chkN_sound [] sk_nil 2 35859881020411 461764047452513260 55 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 753197928161 9677206722721200 61 NB :=
  (chkN_sound [] sk_nil 2 753197928161 9677206722721200 61 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 778730061319 9999780280145240 63 NB :=
  (chkN_sound [] sk_nil 2 778730061319 9999780280145240 63 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 855326460793 10967500952417360 69 NB :=
  (chkN_sound [] sk_nil 2 855326460793 10967500952417360 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near211 : Good 3 12766066579 161286778712020 25 NB :=
  (good_split (chkN_sound [(2, 523408729739, 6774044705904840, 43), (2, 21459757919299, 277897119720810460, 43), (2, 548940862897, 7096618263328880, 45), (2, 23604457104571, 305315872101853860, 45), (2, 600005129213, 7741765378176960, 49), (2, 28200241073011, 364024259553029140, 49), (2, 35859881020411, 461764047452513260, 55), (2, 753197928161, 9677206722721200, 61), (2, 778730061319, 9999780280145240, 63), (2, 855326460793, 10967500952417360, 69)] (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 sk_nil)))))))))) 3 12766066579 161286778712020 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12766066579 161286778712020 69 NB (by decide +kernel) rfl (by decide)))

private theorem near212 : Good 2 56886893 727706522400 45 NB :=
  (chkN_sound [] sk_nil 2 56886893 727706522400 45 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 2446136399 31307919247800 45 NB :=
  (chkN_sound [] sk_nil 2 2446136399 31307919247800 45 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 105183865157 1346257066440000 45 NB :=
  (chkN_sound [] sk_nil 2 105183865157 1346257066440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 4522906201751 57889070395704600 45 NB :=
  (chkN_sound [] sk_nil 2 4522906201751 57889070395704600 45 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 62178697 793861660800 49 NB :=
  (chkN_sound [] sk_nil 2 62178697 793861660800 49 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 2922398759 37328036842200 49 NB :=
  (chkN_sound [] sk_nil 2 2922398759 37328036842200 49 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 137352741673 1754434270368000 49 NB :=
  (chkN_sound [] sk_nil 2 137352741673 1754434270368000 49 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 6455578858631 82458427246080600 49 NB :=
  (chkN_sound [] sk_nil 2 6455578858631 82458427246080600 49 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 3716169359 47350540309800 55 NB :=
  (chkN_sound [] sk_nil 2 3716169359 47350540309800 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 3 1322951 16538784600 31 NB :=
  (good_split (chkN_sound [(2, 56886893, 727706522400, 45), (2, 2446136399, 31307919247800, 45), (2, 105183865157, 1346257066440000, 45), (2, 4522906201751, 57889070395704600, 45), (2, 62178697, 793861660800, 49), (2, 2922398759, 37328036842200, 49), (2, 137352741673, 1754434270368000, 49), (2, 6455578858631, 82458427246080600, 49), (2, 3716169359, 47350540309800, 55)] (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 sk_nil))))))))) 3 1322951 16538784600 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1322951 16538784600 55 NB (by decide +kernel) rfl (by decide)))

private theorem near222 : Good 2 1649719897 21127746033680 45 NB :=
  (chkN_sound [] sk_nil 2 1649719897 21127746033680 45 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 3050332089553 39086330162308000 45 NB :=
  (chkN_sound [] sk_nil 2 3050332089553 39086330162308000 45 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 1803182213 23048450218560 49 NB :=
  (chkN_sound [] sk_nil 2 1803182213 23048450218560 49 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 84749564011 1083757336318540 49 NB :=
  (chkN_sound [] sk_nil 2 84749564011 1083757336318540 49 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 3983229508517 50937074983017600 49 NB :=
  (chkN_sound [] sk_nil 2 3983229508517 50937074983017600 49 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 107768911411 1374744020327860 55 NB :=
  (chkN_sound [] sk_nil 2 107768911411 1374744020327860 55 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 2263569161 28810562773200 61 NB :=
  (chkN_sound [] sk_nil 2 2263569161 28810562773200 61 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 133550580499 1700303379665020 61 NB :=
  (chkN_sound [] sk_nil 2 133550580499 1700303379665020 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 3 38365579 480176046220 31 NB :=
  (good_split (chkN_sound [(2, 1649719897, 21127746033680, 45), (2, 3050332089553, 39086330162308000, 45), (2, 1803182213, 23048450218560, 49), (2, 84749564011, 1083757336318540, 49), (2, 3983229508517, 50937074983017600, 49), (2, 107768911411, 1374744020327860, 55), (2, 2263569161, 28810562773200, 61), (2, 133550580499, 1700303379665020, 61)] (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))))) 3 38365579 480176046220 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38365579 480176046220 61 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 3 1112601791 13925656633200 31 NB :=
  (chkN_sound [] sk_nil 3 1112601791 13925656633200 31 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 66466883 846785771520 49 NB :=
  (chkN_sound [] sk_nil 2 66466883 846785771520 49 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 146825344547 1871396555059200 49 NB :=
  (chkN_sound [] sk_nil 2 146825344547 1871396555059200 49 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 3972456901 50507242997120 55 NB :=
  (chkN_sound [] sk_nil 2 3972456901 50507242997120 55 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 11158631434909 141875798212903040 55 NB :=
  (chkN_sound [] sk_nil 2 11158631434909 141875798212903040 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 3 1414189 17641370240 33 NB :=
  (good_split (chkN_sound [(2, 66466883, 846785771520, 49), (2, 146825344547, 1871396555059200, 49), (2, 3972456901, 50507242997120, 55), (2, 11158631434909, 141875798212903040, 55)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 sk_nil)))) 3 1414189 17641370240 33 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1414189 17641370240 55 NB (by decide +kernel) rfl (by decide)))

private theorem near237 : Good 3 1359035629 16970998170880 33 NB :=
  (chkN_sound [] sk_nil 3 1359035629 16970998170880 33 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 3 42130104499 526101494590100 33 NB :=
  (chkN_sound [] sk_nil 3 42130104499 526101494590100 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 4 45619 551292820 21 NB :=
  (good_split (chkN_sound [(3, 1049237, 13231027680, 25), (3, 24132451, 304864929460, 25), (3, 555046373, 7012444670400, 25), (3, 12766066579, 161286778712020, 25), (3, 1322951, 16538784600, 31), (3, 38365579, 480176046220, 31), (3, 1112601791, 13925656633200, 31), (3, 1414189, 17641370240, 33), (3, 1359035629, 16970998170880, 33), (3, 42130104499, 526101494590100, 33)] (sk_cons near177 (sk_cons near188 (sk_cons near200 (sk_cons near211 (sk_cons near221 (sk_cons near230 (sk_cons near231 (sk_cons near236 (sk_cons near237 (sk_cons near238 sk_nil)))))))))) 4 45619 551292820 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 45619 551292820 33 NB (by decide +kernel) rfl (by decide)))

private theorem near240 : Good 2 16765758023 219536488331784 31 NB :=
  (chkN_sound [] sk_nil 2 16765758023 219536488331784 31 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 857226629 11090247401376 45 NB :=
  (chkN_sound [] sk_nil 2 857226629 11090247401376 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 19935503 252051077304 25 NB :=
  (good_split (chkN_sound [(2, 16765758023, 219536488331784, 31), (2, 857226629, 11090247401376, 45)] (sk_cons near240 (sk_cons near241 sk_nil)) 3 19935503 252051077304 25 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19935503 252051077304 47 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 19716212467 255537783873372 45 NB :=
  (chkN_sound [] sk_nil 2 19716212467 255537783873372 45 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 1012863100921 13107926777322741 49 NB :=
  (chkN_sound [] sk_nil 2 1012863100921 13107926777322741 49 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 1596096176689 20564983924900233 61 NB :=
  (chkN_sound [] sk_nil 2 1596096176689 20564983924900233 61 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 27969510709 360075968185206 63 NB :=
  (chkN_sound [] sk_nil 2 27969510709 360075968185206 63 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 30720610123 394922029622484 69 NB :=
  (chkN_sound [] sk_nil 2 30720610123 394922029622484 69 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 33471709537 429768091059762 75 NB :=
  (chkN_sound [] sk_nil 2 33471709537 429768091059762 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 3 458516569 5807676906213 25 NB :=
  (good_split (chkN_sound [(2, 19716212467, 255537783873372, 45), (2, 1012863100921, 13107926777322741, 49), (2, 1596096176689, 20564983924900233, 61), (2, 27969510709, 360075968185206, 63), (2, 30720610123, 394922029622484, 69), (2, 33471709537, 429768091059762, 75)] (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))))) 3 458516569 5807676906213 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 458516569 5807676906213 85 NB (by decide +kernel) rfl (by decide)))

private theorem near250 : Good 3 10545881087 133587070971120 25 NB :=
  (chkN_sound [] sk_nil 3 10545881087 133587070971120 25 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 3 25136069 315063846630 31 NB :=
  (chkN_sound [] sk_nil 3 25136069 315063846630 31 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 3 728946001 9147353680491 31 NB :=
  (chkN_sound [] sk_nil 3 728946001 9147353680491 31 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 26869591 336068103072 33 NB :=
  (chkN_sound [] sk_nil 3 26869591 336068103072 33 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 832957321 10428613323453 33 NB :=
  (chkN_sound [] sk_nil 3 832957321 10428613323453 33 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 800471985481 10022233471941405 33 NB :=
  (chkN_sound [] sk_nil 3 800471985481 10022233471941405 33 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 3 1624449662521 20229419923982841 39 NB :=
  (chkN_sound [] sk_nil 3 1624449662521 20229419923982841 39 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 1457025241 18095166924783 43 NB :=
  (chkN_sound [] sk_nil 3 1457025241 18095166924783 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 4 866761 10502128221 21 NB :=
  (good_split (chkN_sound [(3, 19935503, 252051077304, 25), (3, 458516569, 5807676906213, 25), (3, 10545881087, 133587070971120, 25), (3, 25136069, 315063846630, 31), (3, 728946001, 9147353680491, 31), (3, 26869591, 336068103072, 33), (3, 832957321, 10428613323453, 33), (3, 800471985481, 10022233471941405, 33), (3, 1624449662521, 20229419923982841, 39), (3, 1457025241, 18095166924783, 43)] (sk_cons near242 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))))) 4 866761 10502128221 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 866761 10502128221 43 NB (by decide +kernel) rfl (by decide)))

private theorem near259 : Good 2 10984462153 143688960604800 31 NB :=
  (chkN_sound [] sk_nil 2 10984462153 143688960604800 31 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 318549402437 4171769489559360 31 NB :=
  (chkN_sound [] sk_nil 2 318549402437 4171769489559360 31 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 636720030317 8252535970735680 43 NB :=
  (chkN_sound [] sk_nil 2 636720030317 8252535970735680 43 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 16287305951 210743808887040 45 NB :=
  (chkN_sound [] sk_nil 2 16287305951 210743808887040 45 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 17802404179 229902336967680 49 NB :=
  (chkN_sound [] sk_nil 2 17802404179 229902336967680 49 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 836712996413 10810199469501120 49 NB :=
  (chkN_sound [] sk_nil 2 836712996413 10810199469501120 49 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 39325510831411 508084164698572800 49 NB :=
  (chkN_sound [] sk_nil 2 39325510831411 508084164698572800 49 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 1063977730613 13712716473718080 55 NB :=
  (chkN_sound [] sk_nil 2 1063977730613 13712716473718080 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 3 378774557 4789632020160 25 NB :=
  (good_split (chkN_sound [(2, 10984462153, 143688960604800, 31), (2, 318549402437, 4171769489559360, 31), (2, 636720030317, 8252535970735680, 43), (2, 16287305951, 210743808887040, 45), (2, 17802404179, 229902336967680, 49), (2, 836712996413, 10810199469501120, 49), (2, 39325510831411, 508084164698572800, 49), (2, 1063977730613, 13712716473718080, 55)] (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil)))))))) 3 378774557 4789632020160 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 378774557 4789632020160 57 NB (by decide +kernel) rfl (by decide)))

private theorem near268 : Good 2 270066259141 3531555342864640 33 NB :=
  (chkN_sound [] sk_nil 2 270066259141 3531555342864640 33 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 531420703471 6842388476800240 63 NB :=
  (chkN_sound [] sk_nil 2 531420703471 6842388476800240 63 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 583691592337 7504555103587360 69 NB :=
  (chkN_sound [] sk_nil 2 583691592337 7504555103587360 69 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 635962481203 8166721730374480 75 NB :=
  (chkN_sound [] sk_nil 2 635962481203 8166721730374480 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 3 8711814811 110361104464520 25 NB :=
  (good_split (chkN_sound [(2, 270066259141, 3531555342864640, 33), (2, 531420703471, 6842388476800240, 63), (2, 583691592337, 7504555103587360, 69), (2, 635962481203, 8166721730374480, 75)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 sk_nil)))) 3 8711814811 110361104464520 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8711814811 110361104464520 85 NB (by decide +kernel) rfl (by decide)))

private theorem near273 : Good 3 200371740653 2538504970684800 25 NB :=
  (chkN_sound [] sk_nil 3 200371740653 2538504970684800 25 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 3 477585311 5987040025200 31 NB :=
  (chkN_sound [] sk_nil 3 477585311 5987040025200 31 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 3 13849974019 173823728731640 31 NB :=
  (chkN_sound [] sk_nil 3 13849974019 173823728731640 31 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 3 510522229 6386176026880 33 NB :=
  (chkN_sound [] sk_nil 3 510522229 6386176026880 33 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 4 16468459 199568000840 21 NB :=
  (chkN_sound [(3, 378774557, 4789632020160, 25), (3, 8711814811, 110361104464520, 25), (3, 200371740653, 2538504970684800, 25), (3, 477585311, 5987040025200, 31), (3, 13849974019, 173823728731640, 31), (3, 510522229, 6386176026880, 33)] (sk_cons near267 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 sk_nil)))))) 4 16468459 199568000840 21 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 208704780907 2730110098032720 31 NB :=
  (chkN_sound [] sk_nil 2 208704780907 2730110098032720 31 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 424606278397 5460220196065440 61 NB :=
  (chkN_sound [] sk_nil 2 424606278397 5460220196065440 61 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 438999711563 5642227535934288 63 NB :=
  (chkN_sound [] sk_nil 2 438999711563 5642227535934288 63 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 26778982405343 344266883361925992 63 NB :=
  (chkN_sound [] sk_nil 2 26778982405343 344266883361925992 63 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 482180011061 6188249555540832 69 NB :=
  (chkN_sound [] sk_nil 2 482180011061 6188249555540832 69 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 525360310559 6734271575147376 75 NB :=
  (chkN_sound [] sk_nil 2 525360310559 6734271575147376 75 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 568540610057 7280293594753920 81 NB :=
  (chkN_sound [] sk_nil 2 568540610057 7280293594753920 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near285 : Good 3 7196716583 91003669934424 25 NB :=
  (good_split (chkN_sound [(2, 208704780907, 2730110098032720, 31), (2, 424606278397, 5460220196065440, 61), (2, 438999711563, 5642227535934288, 63), (2, 26778982405343, 344266883361925992, 63), (2, 482180011061, 6188249555540832, 69), (2, 525360310559, 6734271575147376, 75), (2, 568540610057, 7280293594753920, 81)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 sk_nil))))))) 3 7196716583 91003669934424 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7196716583 91003669934424 81 NB (by decide +kernel) rfl (by decide)))

private theorem near286 : Good 3 165524481409 2096876228072353 25 NB :=
  (chkN_sound [] sk_nil 3 165524481409 2096876228072353 25 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 3 9074120909 113754587418030 31 NB :=
  (chkN_sound [] sk_nil 3 9074120909 113754587418030 31 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 3 9699922351 121338226579232 33 NB :=
  (chkN_sound [] sk_nil 3 9699922351 121338226579232 33 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 4 312900721 3791819580601 21 NB :=
  (chkN_sound [(3, 7196716583, 91003669934424, 25), (3, 165524481409, 2096876228072353, 25), (3, 9074120909, 113754587418030, 31), (3, 9699922351, 121338226579232, 33)] (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 sk_nil)))) 4 312900721 3791819580601 21 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 4 112957160281 1368847419889781 21 NB :=
  (chkN_sound [] sk_nil 4 112957160281 1368847419889781 21 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 3 1601467 19846541520 31 NB :=
  (chkN_sound [] sk_nil 3 1601467 19846541520 31 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 3 46442543 576211255464 31 NB :=
  (chkN_sound [] sk_nil 3 46442543 576211255464 31 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 3 53069303 656920524312 33 NB :=
  (chkN_sound [] sk_nil 3 53069303 656920524312 33 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 3 1645148393 20365197805056 33 NB :=
  (chkN_sound [] sk_nil 3 1645148393 20365197805056 33 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 3 50999600183 631321793508120 33 NB :=
  (chkN_sound [] sk_nil 3 50999600183 631321793508120 33 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 3 2043251 25138952592 39 NB :=
  (chkN_sound [] sk_nil 3 2043251 25138952592 39 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 3 92829863 1139853034632 43 NB :=
  (chkN_sound [] sk_nil 3 92829863 1139853034632 43 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 156046999703 1916120736374520 43 NB :=
  (chkN_sound [] sk_nil 3 156046999703 1916120736374520 43 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 4 55223 661551384 25 NB :=
  (chkN_sound [(3, 1601467, 19846541520, 31), (3, 46442543, 576211255464, 31), (3, 53069303, 656920524312, 33), (3, 1645148393, 20365197805056, 33), (3, 50999600183, 631321793508120, 33), (3, 2043251, 25138952592, 39), (3, 92829863, 1139853034632, 43), (3, 156046999703, 1916120736374520, 43)] (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 sk_nil)))))))) 4 55223 661551384 25 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 3 30977176181 385044405907980 31 NB :=
  (chkN_sound [] sk_nil 3 30977176181 385044405907980 31 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 3 898338109249 11166303014577893 31 NB :=
  (chkN_sound [] sk_nil 3 898338109249 11166303014577893 31 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 3 39373999 487783887136 33 NB :=
  (chkN_sound [] sk_nil 3 39373999 487783887136 33 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 3 1220593969 15136543747689 33 NB :=
  (chkN_sound [] sk_nil 3 1220593969 15136543747689 33 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 3 1172990804209 14546706325416265 33 NB :=
  (chkN_sound [] sk_nil 3 1172990804209 14546706325416265 33 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 3 46994773 579243365974 39 NB :=
  (chkN_sound [] sk_nil 3 46994773 579243365974 39 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 3 2135086849 26264113672979 43 NB :=
  (chkN_sound [] sk_nil 3 2135086849 26264113672979 43 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 4 1270129 15243246473 25 NB :=
  (chkN_sound [(3, 30977176181, 385044405907980, 31), (3, 898338109249, 11166303014577893, 31), (3, 39373999, 487783887136, 33), (3, 1220593969, 15136543747689, 33), (3, 1172990804209, 14546706325416265, 33), (3, 46994773, 579243365974, 39), (3, 2135086849, 26264113672979, 43)] (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil))))))) 4 1270129 15243246473 25 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 3 870283499897 10793554836679680 33 NB :=
  (chkN_sound [] sk_nil 3 870283499897 10793554836679680 33 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 3 1080879779 13323644873760 39 NB :=
  (chkN_sound [] sk_nil 3 1080879779 13323644873760 39 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 3 49106997527 604122108354960 43 NB :=
  (chkN_sound [] sk_nil 3 49106997527 604122108354960 43 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 4 29212967 350622233520 25 NB :=
  (chkN_sound [(3, 870283499897, 10793554836679680, 33), (3, 1080879779, 13323644873760, 39), (3, 49106997527, 604122108354960, 43)] (sk_cons near308 (sk_cons near309 (sk_cons near310 sk_nil))) 4 29212967 350622233520 25 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 3 24860234917 306444879552838 39 NB :=
  (chkN_sound [] sk_nil 3 24860234917 306444879552838 39 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 4 671898241 8064338935601 25 NB :=
  (chkN_sound [(3, 24860234917, 306444879552838, 39)] (sk_cons near312 sk_nil) 4 671898241 8064338935601 25 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 4 355434169489 4266035958484313 25 NB :=
  (chkN_sound [] sk_nil 4 355434169489 4266035958484313 25 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 4 69629 826939230 31 NB :=
  (chkN_sound [] sk_nil 4 69629 826939230 31 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 4 2019241 24008802311 31 NB :=
  (chkN_sound [] sk_nil 4 2019241 24008802311 31 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 4 58557989 696282831660 31 NB :=
  (chkN_sound [] sk_nil 4 58557989 696282831660 31 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 4 1698181681 20192229682781 31 NB :=
  (chkN_sound [] sk_nil 4 1698181681 20192229682781 31 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 4 49247268749 585574688365290 31 NB :=
  (chkN_sound [] sk_nil 4 49247268749 585574688365290 31 NB (by decide +kernel) rfl (by decide))

private def Seed (p b : ℕ) : Prop :=
  let u := 2401 * p ^ b
  let s := 27564641 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 2401 * p ^ b = u)
    (hs : 27564641 * sigmaPE p b = s) (hinv : 11573 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds17 {b : ℕ} (hb : 1 ≤ b) (h : 6561 * (2401 * 17 ^ b) * 19 ^ 4 < NB) : Seed 17 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (2401 * 17 ^ 8) * 19 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 40817) (s := 496163538) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near30 (by decide +kernel)
  · exact seed_of_checks (u := 693889) (s := 8462344787) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near127 (by decide +kernel)
  · exact seed_of_checks (u := 11796113) (s := 143887426020) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near135 (by decide +kernel)
  · exact seed_of_checks (u := 200533921) (s := 2446113806981) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near159 (by decide +kernel)
  · exact seed_of_checks (u := 3409076657) (s := 41583962283318) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57954303169) (s := 706927386381047) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near160 (by decide +kernel)
  · exact seed_of_checks (u := 985223153873) (s := 12017765596042440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near161 (by decide +kernel)

private lemma seeds19 {b : ℕ} (hb : 1 ≤ b) (h : 6561 * (2401 * 19 ^ b) * 21 ^ 4 < NB) : Seed 19 b := by
  have hb' : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (2401 * 19 ^ 7) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 45619) (s := 551292820) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near239 (by decide +kernel)
  · exact seed_of_checks (u := 866761) (s := 10502128221) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near258 (by decide +kernel)
  · exact seed_of_checks (u := 16468459) (s := 199568000840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near277 (by decide +kernel)
  · exact seed_of_checks (u := 312900721) (s := 3791819580601) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near289 (by decide +kernel)
  · exact seed_of_checks (u := 5945113699) (s := 72044599596060) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 112957160281) (s := 1368847419889781) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near290 (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 6561 * (2401 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (2401 * 23 ^ 7) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 55223) (s := 661551384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near299 (by decide +kernel)
  · exact seed_of_checks (u := 1270129) (s := 15243246473) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near307 (by decide +kernel)
  · exact seed_of_checks (u := 29212967) (s := 350622233520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near311 (by decide +kernel)
  · exact seed_of_checks (u := 671898241) (s := 8064338935601) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near313 (by decide +kernel)
  · exact seed_of_checks (u := 15453659543) (s := 185479823083464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 355434169489) (s := 4266035958484313) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near314 (by decide +kernel)

private lemma seeds29 {b : ℕ} (hb : 1 ≤ b) (h : 6561 * (2401 * 29 ^ b) * 31 ^ 4 < NB) : Seed 29 b := by
  have hb' : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (2401 * 29 ^ 6) * 31 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 69629) (s := 826939230) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near315 (by decide +kernel)
  · exact seed_of_checks (u := 2019241) (s := 24008802311) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near316 (by decide +kernel)
  · exact seed_of_checks (u := 58557989) (s := 696282831660) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near317 (by decide +kernel)
  · exact seed_of_checks (u := 1698181681) (s := 20192229682781) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near318 (by decide +kernel)
  · exact seed_of_checks (u := 49247268749) (s := 585574688365290) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near319 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 6561 * 2401 := by
  rw [show 6561 * 2401 = 3 ^ 8 * 7 ^ 4 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (15752961 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 6561 * (2401 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * ((2401 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * ((2401 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * ((2401 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 2401 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 15752961 ∣ 6561 * (2401 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (6561 * (2401 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (6561 * (2401 * p ^ b)).divisors, d = 27564641 * sigmaPE p b := by
    rw [show 6561 * (2401 * p ^ b) = 15752961 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig15752961]
  have small : 6561 * (2401 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 6561 * (2401 * p ^ b) * (p+2) ^ 4 =
      6561 * (2401 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (6561 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h37 : 37 ≤ q1 := prime_gap hp1 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q2 := prime_gap hp2 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q3 := by omega
  have h47 : 47 ≤ q4 := prime_gap hp4 (a := 45) (by omega) (by decide)
  have s0 : ∑ d ∈ (6561 * 2401).divisors, d = 27564641 := sig15752961
  have s1 := sig_step (e := e0) hp0 (nd250 q0 hp0 (by omega)) s0
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 31) h31 e0).le
  have s2 := sig_step (e := e1) hp1 (nd_step hp1 hp0 (by omega) (nd250 q1 hp1 (by omega))) s1
  have b1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 37) h37 e1).le
  have s3 := sig_step (e := e2) hp2 (nd_step hp2 hp1 (by omega) (nd_step hp2 hp0 (by omega) (nd250 q2 hp2 (by omega)))) s2
  have b2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) h41 e2).le
  have s4 := sig_step (e := e3) hp3 (nd_step hp3 hp2 (by omega) (nd_step hp3 hp1 (by omega) (nd_step hp3 hp0 (by omega) (nd250 q3 hp3 (by omega))))) s3
  have b3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) h43 e3).le
  have s5 := sig_step (e := e4) hp4 (nd_step hp4 hp3 (by omega) (nd_step hp4 hp2 (by omega) (nd_step hp4 hp1 (by omega) (nd_step hp4 hp0 (by omega) (nd250 q4 hp4 (by omega)))))) s4
  have b4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 47) h47 e4).le
  have hprod := Nat.mul_le_mul_left 27564641 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (27564641 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 ≤ (2 * (6561 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by
    calc (27564641 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 =
          27564641 * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ 27564641 * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (27564641 * 95041567) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (31505922 * 83462400) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (6561 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 6561 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, ha_eq⟩
  have he3 : e3 = 8 := (he3_eq rfl).symm
  have ha : a = 4 := (ha_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 6561 * (2401 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

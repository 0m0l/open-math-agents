import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-
The size bound restricts the exponent of 17 to [1,9]. The proper divisors
of 86751 = 3^6·7^1·17 cover [24,70617]. Lift this interval using explicit
residue representatives modulo 17, then certify the four remaining lifts
under σ(m) ≥ 1322·(m/729). Prune exceptional excesses by divisibility by
gcd(σ(m),2m) at partial products, and finally check exact prime windows.

Adapted from S105 by @adammcarter, PR #242664, with a different initial
interval, exceptional excesses and divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Seventeen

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

private def Ds : List ℕ := [2, 5, 6, 14, 15, 23]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (729 * u) + D ∧ 729 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (729 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (729 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (729 * (u * T)) + D ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (729 * (u * q ^ e * T)) + D := hW
        _ = 2 * (729 * (u * (q ^ e * T))) + D := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (729 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 729 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (729 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (729 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (729 * u) * (q - 1) ^ ys.length)
          = 2 * (729 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 729 * u * q ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (729 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (729 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (729 * (u * T)) := by
    rw [show 2 * (729 * (u * T)) = 2 * (729 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (729 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (729 * u))) 0) && Nat.blt s (2 * (729 * u))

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
  let m := 729 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (729 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (729 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (729 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (729 * u)) ∣ D)
    (hlt : s < 2 * (729 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (729 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 729 * u * q ^ e < NB := by
      calc 729 * u * q ^ e = 729 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s)) = true then
        (s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (729 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 729 * (u * q ^ j * T) := by
          have hp : 0 < 729 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 729 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 729 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 729 * u * q ^ j * q ^ k' ≤ 729 * (u * q ^ e * T) := by
        calc 729 * u * q ^ j * q ^ k' ≤ 729 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 729 * (u * q ^ e * T) := by ring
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
  ∀ t, 24 ≤ t → t + 24 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 24 ≤ t → t + 24 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 24 ≤ t → t < 24 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 48 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 24 ≤ t → t + 24 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 24 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 24 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 24 ≤ x := by
        have h0 : p * 24 = 24 * p := Nat.mul_comm p 24
        have : p * 24 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 24 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 48) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 24 ≤ t → t < 24 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 48 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 27 * q + 24 ≤ ∑ d ∈ M.properDivisors, d) :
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

private def baseL : List ℕ := [28917, 12393, 9639, 5103, 4131, 3213, 1701, 1377, 1071, 729, 567, 459, 357, 243, 189, 153, 119, 81, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (86751 % d) 0 && Nat.blt d 86751) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 24 && Nat.ble 70617 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 24 ≤ t → t ≤ 70617 → ∃ T ⊆ (86751 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (86751 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 86751 % d = 0 ∧ d < 86751) {N : ℕ}
    (hN : 86751 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (86751 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 86751 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 24)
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
  · exact ⟨{17}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 17}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 17}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig5103 : ∑ d ∈ Nat.divisors 5103, d = 8744 := by
  rw [show (5103 : ℕ) = 3 ^ 6 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (86751 : ℕ).properDivisors, d = 70641 := by
  have h := propsum (N := 5103 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig5103,
    show sigmaPE 17 1 = 18 by rfl, show 5103 * 17 ^ 1 = 86751 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 8744 * 18 = 70641 + 86751))

private lemma cov_base : Cov 86751 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub5103 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 5103) : R ⊆ Nat.divisors 5103 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 5103, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub5103 (by decide), by decide⟩
  · exact ⟨{1}, sub5103 (by decide), by decide⟩
  · exact ⟨{189}, sub5103 (by decide), by decide⟩
  · exact ⟨{3}, sub5103 (by decide), by decide⟩
  · exact ⟨{21}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub5103 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub5103 (by decide), by decide⟩
  · exact ⟨{7}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub5103 (by decide), by decide⟩
  · exact ⟨{9}, sub5103 (by decide), by decide⟩
  · exact ⟨{27}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{63}, sub5103 (by decide), by decide⟩
  · exact ⟨{81}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub5103 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub5103 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub5103 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (5103 * 17 ^ (k + 1))
  | 0 => by
    rw [show 5103 * 17 ^ (0 + 1) = 86751 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 86751) (N := 5103 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig5103]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (15309 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 15309 * x * x ≤ 15309 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (729 * (u * q ^ e)) < s * sigmaPE q e ∧ 729 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (729 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 729 * u + 27 * q + 24 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (729 * (u * T)) < s * W ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (729 * (u * (q ^ e * T))) = 2 * (729 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 1322 * u ≤ s) : 1322 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1322 * (u * q ^ e) = (1322 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1322 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 15309 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 21 * u ≤ q := by omega
      have h1 : 15309 * u * u ≤ 729 * (u * T) := by
        calc 15309 * u * u = 729 * u * (21 * u) := by ring
          _ ≤ 729 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 729 * (u * T) := by ring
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
    have e1 : 2 * (729 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (729 * u) * (t - 1) ^ ys.length * T
          = 2 * (729 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 729 * u * t ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ htT
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 729 * u - 24) / 27 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    729 * u + 27 * q + 24 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 729 * u - 24) / 27 < q := by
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
      (if Nat.blt (s * se) (2 * (729 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 1322 * u ≤ s)
    (hnext : ∀ u' s', 1322 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1322 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1322 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1322 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1322 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 729 * u)
    (hs : ∑ d ∈ (729 * u).divisors, d = s) :
    ∑ d ∈ (729 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 729 * (u * q ^ e) = 729 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 729 * u) : ¬ q ∣ 729 * (u * p ^ k) := by
  rw [show 729 * (u * p ^ k) = 729 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (729 * u0).divisors, d = S0)
    (hcov0 : Cov (729 * u0)) (h4750893 : 86751 ∣ 729 * u0)
    (nd0 : ∀ q, q.Prime → 19 ≤ q → ¬ q ∣ 729 * u0)
    (hroot : Good 4 u0 S0 19 NB) (hlift : LG 4 u0 S0 19)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 19 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 729 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 19 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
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
  have hdvd1 : 729 * u0 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 729 * u0 ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 729 * (u0 * q1 ^ e1) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 729 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 729 * u0) (by omega)
  have hP1 := propsum (N := 729 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 24
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h4750893 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 19 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 729 * u := fun u => ⟨243 * u, by ring⟩
  have L1 : 27 * q1 + 24 ≤ ∑ d ∈ (729 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 729 * u0 * q1 ^ e1 = 729 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 27 * q2 + 24 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 729 * (u0 * q1 ^ e1) * q2 ^ e2 = 729 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 27 * q3 + 24 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 27 * q4 + 24 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 884051 1288515840 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 884051 1288515840 25 1745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 884051 1288515840 1745 3183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 884051 1288515840 3183 3871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 884051 1288515840 3871 4569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 884051 1288515840 4569 5257 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 884051 1288515840 5257 5949 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 884051 1288515840 5949 NB (by decide +kernel) rfl (by decide))))))))

private theorem near1 : Good 2 937439993 1356162921600 31 NB :=
  (chkN_sound [] sk_nil 2 937439993 1356162921600 31 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 27185759797 39328778414560 31 NB :=
  (chkN_sound [] sk_nil 2 27185759797 39328778414560 31 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 22863223989277 33075504257289760 31 NB :=
  (chkN_sound [] sk_nil 2 22863223989277 33075504257289760 31 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 1191547 1718021120 33 NB :=
  (chkN_sound [] sk_nil 2 1191547 1718021120 33 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 36937957 53312342880 33 NB :=
  (chkN_sound [] sk_nil 2 36937957 53312342880 33 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 1145076667 1652736317440 33 NB :=
  (chkN_sound [] sk_nil 2 1145076667 1652736317440 33 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 35497376677 51234879528800 33 NB :=
  (chkN_sound [] sk_nil 2 35497376677 51234879528800 33 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 34112978986597 49236720945197920 33 NB :=
  (chkN_sound [] sk_nil 2 34112978986597 49236720945197920 33 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 98618825982733 141575494682309920 39 NB :=
  (chkN_sound [] sk_nil 2 98618825982733 141575494682309920 39 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 3056010559 4370216224000 45 NB :=
  (chkN_sound [] sk_nil 2 3056010559 4370216224000 45 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 131408454037 187919351320160 45 NB :=
  (chkN_sound [] sk_nil 2 131408454037 187919351320160 45 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 242974231514413 347462882953254880 45 NB :=
  (chkN_sound [] sk_nil 2 242974231514413 347462882953254880 45 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 1806539 2577031680 49 NB :=
  (chkN_sound [] sk_nil 2 1806539 2577031680 49 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 84907333 121174177120 49 NB :=
  (chkN_sound [] sk_nil 2 84907333 121174177120 49 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 187560298597 267676334289760 49 NB :=
  (chkN_sound [] sk_nil 2 187560298597 267676334289760 49 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 107969533 153709202080 55 NB :=
  (chkN_sound [] sk_nil 2 107969533 153709202080 55 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 303286418197 431772047803360 55 NB :=
  (chkN_sound [] sk_nil 2 303286418197 431772047803360 55 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 2267783 3221289600 61 NB :=
  (chkN_sound [] sk_nil 2 2267783 3221289600 61 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 133799197 190109774560 61 NB :=
  (chkN_sound [] sk_nil 2 133799197 190109774560 61 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 7894152623 11216530387200 61 NB :=
  (chkN_sound [] sk_nil 2 7894152623 11216530387200 61 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 465755004757 661775346532960 61 NB :=
  (chkN_sound [] sk_nil 2 465755004757 661775346532960 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 3 38437 53688160 21 NB :=
  (good_split (chkN_sound [(2, 884051, 1288515840, 25), (2, 937439993, 1356162921600, 31), (2, 27185759797, 39328778414560, 31), (2, 22863223989277, 33075504257289760, 31), (2, 1191547, 1718021120, 33), (2, 36937957, 53312342880, 33), (2, 1145076667, 1652736317440, 33), (2, 35497376677, 51234879528800, 33), (2, 34112978986597, 49236720945197920, 33), (2, 98618825982733, 141575494682309920, 39)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 38437 53688160 21 39 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3056010559, 4370216224000, 45), (2, 131408454037, 187919351320160, 45), (2, 242974231514413, 347462882953254880, 45), (2, 1806539, 2577031680, 49), (2, 84907333, 121174177120, 49), (2, 187560298597, 267676334289760, 49), (2, 107969533, 153709202080, 55), (2, 303286418197, 431772047803360, 55), (2, 2267783, 3221289600, 61), (2, 133799197, 190109774560, 61), (2, 7894152623, 11216530387200, 61), (2, 465755004757, 661775346532960, 61)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 sk_nil)))))))))))) 3 38437 53688160 39 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38437 53688160 61 NB (by decide +kernel) rfl (by decide))))

private theorem near23 : Good 2 21756456673 31484626847232 33 NB :=
  (chkN_sound [] sk_nil 2 21756456673 31484626847232 33 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 674450156863 976024455023640 33 NB :=
  (chkN_sound [] sk_nil 2 674450156863 976024455023640 33 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 1368705400783 1970060726686008 39 NB :=
  (chkN_sound [] sk_nil 2 1368705400783 1970060726686008 39 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 1227639343 1762214528904 43 NB :=
  (chkN_sound [] sk_nil 2 1227639343 1762214528904 43 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 2063661735583 2962325578984440 43 NB :=
  (chkN_sound [] sk_nil 2 2063661735583 2962325578984440 43 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 31403029 45001415712 45 NB :=
  (chkN_sound [] sk_nil 2 31403029 45001415712 45 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 58064200621 83252619067200 45 NB :=
  (chkN_sound [] sk_nil 2 58064200621 83252619067200 45 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 2496760626703 3579863642649048 45 NB :=
  (chkN_sound [] sk_nil 2 2496760626703 3579863642649048 45 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 1613239327 2308368074136 49 NB :=
  (chkN_sound [] sk_nil 2 1613239327 2308368074136 49 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 3563645673343 5099234168219928 49 NB :=
  (chkN_sound [] sk_nil 2 3563645673343 5099234168219928 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 3 730303 1022759448 21 NB :=
  (good_split (chkN_sound [(2, 21756456673, 31484626847232, 33), (2, 674450156863, 976024455023640, 33), (2, 1368705400783, 1970060726686008, 39), (2, 1227639343, 1762214528904, 43), (2, 2063661735583, 2962325578984440, 43), (2, 31403029, 45001415712, 45), (2, 58064200621, 83252619067200, 45), (2, 2496760626703, 3579863642649048, 45), (2, 1613239327, 2308368074136, 49), (2, 3563645673343, 5099234168219928, 49)] (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 sk_nil)))))))))) 3 730303 1022759448 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 730303 1022759448 49 NB (by decide +kernel) rfl (by decide)))

private theorem near34 : Good 2 11669511637 16927984224320 31 NB :=
  (chkN_sound [] sk_nil 2 11669511637 16927984224320 31 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 430148467 621923645440 33 NB :=
  (chkN_sound [] sk_nil 2 430148467 621923645440 33 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 13334602477 19299068122560 33 NB :=
  (chkN_sound [] sk_nil 2 13334602477 19299068122560 33 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 413372676787 598290546913280 33 NB :=
  (chkN_sound [] sk_nil 2 413372676787 598290546913280 33 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 12814552980397 18547026389425600 33 NB :=
  (chkN_sound [] sk_nil 2 12814552980397 18547026389425600 33 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 26005402614877 37436324570096320 39 NB :=
  (chkN_sound [] sk_nil 2 26005402614877 37436324570096320 39 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 23325147517 33486701284160 43 NB :=
  (chkN_sound [] sk_nil 2 23325147517 33486701284160 43 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 39209572976077 56291961133457600 43 NB :=
  (chkN_sound [] sk_nil 2 39209572976077 56291961133457600 43 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 596657551 855145012480 45 NB :=
  (chkN_sound [] sk_nil 2 596657551 855145012480 45 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 25656274693 36790670650560 45 NB :=
  (chkN_sound [] sk_nil 2 25656274693 36790670650560 45 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1103219811799 1582018273088000 45 NB :=
  (chkN_sound [] sk_nil 2 1103219811799 1582018273088000 45 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 47438451907357 68026805177897920 45 NB :=
  (chkN_sound [] sk_nil 2 47438451907357 68026805177897920 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 3 13875757 19435113920 21 NB :=
  (good_split (chkN_sound [(2, 11669511637, 16927984224320, 31), (2, 430148467, 621923645440, 33), (2, 13334602477, 19299068122560, 33), (2, 413372676787, 598290546913280, 33), (2, 12814552980397, 18547026389425600, 33), (2, 26005402614877, 37436324570096320, 39), (2, 23325147517, 33486701284160, 43), (2, 39209572976077, 56291961133457600, 43), (2, 596657551, 855145012480, 45), (2, 25656274693, 36790670650560, 45), (2, 1103219811799, 1582018273088000, 45), (2, 47438451907357, 68026805177897920, 45)] (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 sk_nil)))))))))))) 3 13875757 19435113920 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13875757 19435113920 45 NB (by decide +kernel) rfl (by decide)))

private theorem near47 : Good 2 8172820873 11816635164416 33 NB :=
  (chkN_sound [] sk_nil 2 8172820873 11816635164416 33 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 253357447063 366684959945784 33 NB :=
  (chkN_sound [] sk_nil 2 253357447063 366684959945784 33 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 7854080858953 11367603028168192 33 NB :=
  (chkN_sound [] sk_nil 2 7854080858953 11367603028168192 33 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 243476506627543 352396063143062840 33 NB :=
  (chkN_sound [] sk_nil 2 243476506627543 352396063143062840 33 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 54145992841157 77147856829680960 61 NB :=
  (chkN_sound [] sk_nil 2 54145992841157 77147856829680960 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 3 263639383 369269848888 21 NB :=
  (good_split (chkN_sound [(2, 8172820873, 11816635164416, 33), (2, 253357447063, 366684959945784, 33), (2, 7854080858953, 11367603028168192, 33), (2, 243476506627543, 352396063143062840, 33)] (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil)))) 3 263639383 369269848888 21 37 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 54145992841157, 77147856829680960, 61)] (sk_cons near51 sk_nil) 3 263639383 369269848888 37 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 263639383 369269848888 61 NB (by decide +kernel) rfl (by decide))))

private theorem near53 : Good 2 6947688660199 9864678716117872 75 NB :=
  (chkN_sound [] sk_nil 2 6947688660199 9864678716117872 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 3 95173817263 133306469136728 21 NB :=
  (good_split (chkN_sound [(2, 6947688660199, 9864678716117872, 75)] (sk_cons near53 sk_nil) 3 95173817263 133306469136728 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 95173817263 133306469136728 75 NB (by decide +kernel) rfl (by decide)))

private theorem near55 : Good 2 1721573 2448180096 39 NB :=
  (chkN_sound [] sk_nil 2 1721573 2448180096 39 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 87202837169 124098313492032 39 NB :=
  (chkN_sound [] sk_nil 2 87202837169 124098313492032 39 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 119380684084361 169890593618771904 39 NB :=
  (chkN_sound [] sk_nil 2 119380684084361 169890593618771904 39 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 78215249 111005639616 43 NB :=
  (chkN_sound [] sk_nil 2 78215249 111005639616 43 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 131479833569 186603186077760 43 NB :=
  (chkN_sound [] sk_nil 2 131479833569 186603186077760 43 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 221017600229489 313679958502597824 43 NB :=
  (chkN_sound [] sk_nil 2 221017600229489 313679958502597824 43 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 2000747 2834734848 45 NB :=
  (chkN_sound [] sk_nil 2 2000747 2834734848 45 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 3699381203 5244259468800 45 NB :=
  (chkN_sound [] sk_nil 2 3699381203 5244259468800 45 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 159073391729 225503221584192 45 NB :=
  (chkN_sound [] sk_nil 2 159073391729 225503221584192 45 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 102782561 145409012544 49 NB :=
  (chkN_sound [] sk_nil 2 102782561 145409012544 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 3 46529 64425792 25 NB :=
  (good_split (chkN_sound [(2, 1721573, 2448180096, 39), (2, 87202837169, 124098313492032, 39), (2, 119380684084361, 169890593618771904, 39), (2, 78215249, 111005639616, 43), (2, 131479833569, 186603186077760, 43), (2, 221017600229489, 313679958502597824, 43), (2, 2000747, 2834734848, 45), (2, 3699381203, 5244259468800, 45), (2, 159073391729, 225503221584192, 45), (2, 102782561, 145409012544, 49)] (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil)))))))))) 3 46529 64425792 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46529 64425792 49 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 2005665254887 2859431973378904 39 NB :=
  (chkN_sound [] sk_nil 2 2005665254887 2859431973378904 39 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 1798950727 2557754946152 43 NB :=
  (chkN_sound [] sk_nil 2 1798950727 2557754946152 43 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 3024036172087 4299648412541720 43 NB :=
  (chkN_sound [] sk_nil 2 3024036172087 4299648412541720 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 1070167 1484477624 25 NB :=
  (good_split (chkN_sound [(2, 2005665254887, 2859431973378904, 39), (2, 1798950727, 2557754946152, 43), (2, 3024036172087, 4299648412541720, 43)] (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil))) 3 1070167 1484477624 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1070167 1484477624 43 NB (by decide +kernel) rfl (by decide)))

private theorem near70 : Good 2 1058395163 1502409469440 45 NB :=
  (chkN_sound [] sk_nil 2 1058395163 1502409469440 45 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 1956972656387 2779457518464000 45 NB :=
  (chkN_sound [] sk_nil 2 1956972656387 2779457518464000 45 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 84149824224641 119516707439621760 45 NB :=
  (chkN_sound [] sk_nil 2 84149824224641 119516707439621760 45 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 54371974769 77066776648320 49 NB :=
  (chkN_sound [] sk_nil 2 54371974769 77066776648320 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 3 24613841 34145669760 25 NB :=
  (good_split (chkN_sound [(2, 1058395163, 1502409469440, 45), (2, 1956972656387, 2779457518464000, 45), (2, 84149824224641, 119516707439621760, 45), (2, 54371974769, 77066776648320, 49)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil)))) 3 24613841 34145669760 25 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24613841 34145669760 53 NB (by decide +kernel) rfl (by decide)))

private theorem near75 : Good 2 28675592427979 40885481807509280 39 NB :=
  (chkN_sound [] sk_nil 2 28675592427979 40885481807509280 39 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 951644934583 1353163372154024 43 NB :=
  (chkN_sound [] sk_nil 2 951644934583 1353163372154024 43 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 24343088749 34555535911072 45 NB :=
  (chkN_sound [] sk_nil 2 24343088749 34555535911072 45 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 1046752816207 1486673397264984 45 NB :=
  (chkN_sound [] sk_nil 2 1046752816207 1486673397264984 45 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 45010371096901 63927741435483200 45 NB :=
  (chkN_sound [] sk_nil 2 45010371096901 63927741435483200 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 26607562121 37696948266624 49 NB :=
  (chkN_sound [] sk_nil 2 26607562121 37696948266624 49 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 1250555419687 1772541921620216 49 NB :=
  (chkN_sound [] sk_nil 2 1250555419687 1772541921620216 49 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 1590226425487 2248465893486344 55 NB :=
  (chkN_sound [] sk_nil 2 1590226425487 2248465893486344 55 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 33400982237 47121185333280 61 NB :=
  (chkN_sound [] sk_nil 2 33400982237 47121185333280 61 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 1970657951983 2780935287752408 61 NB :=
  (chkN_sound [] sk_nil 2 1970657951983 2780935287752408 61 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 3 566118343 785353088888 25 NB :=
  (chkN_sound [(2, 28675592427979, 40885481807509280, 39), (2, 951644934583, 1353163372154024, 43), (2, 24343088749, 34555535911072, 45), (2, 1046752816207, 1486673397264984, 45), (2, 45010371096901, 63927741435483200, 45), (2, 26607562121, 37696948266624, 49), (2, 1250555419687, 1772541921620216, 49), (2, 1590226425487, 2248465893486344, 55), (2, 33400982237, 47121185333280, 61), (2, 1970657951983, 2780935287752408, 61)] (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 sk_nil)))))))))) 3 566118343 785353088888 25 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 3 58667 80532240 31 NB :=
  (chkN_sound [] sk_nil 3 58667 80532240 31 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 73157749 102877252192 45 NB :=
  (chkN_sound [] sk_nil 2 73157749 102877252192 45 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 135268677901 190322916555200 45 NB :=
  (chkN_sound [] sk_nil 2 135268677901 190322916555200 45 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 5816553149743 8183887749992968 45 NB :=
  (chkN_sound [] sk_nil 2 5816553149743 8183887749992968 45 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 79963121 112229729664 49 NB :=
  (chkN_sound [] sk_nil 2 79963121 112229729664 49 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 3758266687 5277135413576 49 NB :=
  (chkN_sound [] sk_nil 2 3758266687 5277135413576 49 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 8302011111583 11657304358319048 49 NB :=
  (chkN_sound [] sk_nil 2 8302011111583 11657304358319048 49 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 3 1701343 2338119368 31 NB :=
  (chkN_sound [(2, 73157749, 102877252192, 45), (2, 135268677901, 190322916555200, 45), (2, 5816553149743, 8183887749992968, 45), (2, 79963121, 112229729664, 49), (2, 3758266687, 5277135413576, 49), (2, 8302011111583, 11657304358319048, 49)] (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 sk_nil)))))) 3 1701343 2338119368 31 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 3 1430829463 1966438920728 31 NB :=
  (chkN_sound [] sk_nil 3 1430829463 1966438920728 31 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 3 1203327578383 1653775212864488 31 NB :=
  (chkN_sound [] sk_nil 3 1203327578383 1653775212864488 31 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 3 1868282983 2561743976440 33 NB :=
  (chkN_sound [] sk_nil 3 1868282983 2561743976440 33 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 3 102471019 139750280480 39 NB :=
  (chkN_sound [] sk_nil 3 102471019 139750280480 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 4 2023 2684408 19 NB :=
  (good_split (chkN_sound [(3, 38437, 53688160, 21), (3, 730303, 1022759448, 21), (3, 13875757, 19435113920, 21), (3, 263639383, 369269848888, 21), (3, 95173817263, 133306469136728, 21), (3, 46529, 64425792, 25), (3, 1070167, 1484477624, 25), (3, 24613841, 34145669760, 25), (3, 566118343, 785353088888, 25), (3, 58667, 80532240, 31), (3, 1701343, 2338119368, 31), (3, 1430829463, 1966438920728, 31), (3, 1203327578383, 1653775212864488, 31)] (sk_cons near22 (sk_cons near33 (sk_cons near46 (sk_cons near52 (sk_cons near54 (sk_cons near65 (sk_cons near69 (sk_cons near74 (sk_cons near85 (sk_cons near86 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil))))))))))))) 4 2023 2684408 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1868282983, 2561743976440, 33), (3, 102471019, 139750280480, 39)] (sk_cons near96 (sk_cons near97 sk_nil)) 4 2023 2684408 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 255490739 372456625920 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 25 1745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 1745 3465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 3465 5185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 5185 6905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 6905 8181 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 8181 9121 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 9121 10073 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 10073 11013 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 11013 11955 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 11955 12891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 12891 13843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 372456625920 13843 14807 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 255490739 372456625920 14807 NB (by decide +kernel) rfl (by decide))))))))))))))

private theorem near100 : Good 2 7856684581333 11368322883669280 31 NB :=
  (chkN_sound [] sk_nil 2 7856684581333 11368322883669280 31 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 344357083 496608834560 33 NB :=
  (chkN_sound [] sk_nil 2 344357083 496608834560 33 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 330927156763 477737698846720 33 NB :=
  (chkN_sound [] sk_nil 2 330927156763 477737698846720 33 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 10258741859653 14809884183274400 33 NB :=
  (chkN_sound [] sk_nil 2 10258741859653 14809884183274400 33 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 20818729517173 29893073934843680 39 NB :=
  (chkN_sound [] sk_nil 2 20818729517173 29893073934843680 39 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 18673040533 26739281935840 43 NB :=
  (chkN_sound [] sk_nil 2 18673040533 26739281935840 43 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 31389381135973 44949384733242400 43 NB :=
  (chkN_sound [] sk_nil 2 31389381135973 44949384733242400 43 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 477656599 682837147520 45 NB :=
  (chkN_sound [] sk_nil 2 477656599 682837147520 45 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 20539233757 29377516369440 45 NB :=
  (chkN_sound [] sk_nil 2 20539233757 29377516369440 45 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 883187051551 1263248722912000 45 NB :=
  (chkN_sound [] sk_nil 2 883187051551 1263248722912000 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 37977043216693 54319710604242080 45 NB :=
  (chkN_sound [] sk_nil 2 37977043216693 54319710604242080 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 11108293 15519026080 21 NB :=
  (good_split (chkN_sound [(2, 255490739, 372456625920, 25), (2, 7856684581333, 11368322883669280, 31), (2, 344357083, 496608834560, 33), (2, 330927156763, 477737698846720, 33), (2, 10258741859653, 14809884183274400, 33), (2, 20818729517173, 29893073934843680, 39), (2, 18673040533, 26739281935840, 43), (2, 31389381135973, 44949384733242400, 43), (2, 477656599, 682837147520, 45), (2, 20539233757, 29377516369440, 45), (2, 883187051551, 1263248722912000, 45), (2, 37977043216693, 54319710604242080, 45)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil)))))))))))) 3 11108293 15519026080 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11108293 15519026080 45 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 2 9075475381 13008047660256 45 NB :=
  (chkN_sound [] sk_nil 2 9075475381 13008047660256 45 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 466226165503 667253717481768 49 NB :=
  (chkN_sound [] sk_nil 2 466226165503 667253717481768 49 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 734691390727 1046852199203784 61 NB :=
  (chkN_sound [] sk_nil 2 734691390727 1046852199203784 61 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 12874511587 18329521703088 63 NB :=
  (chkN_sound [] sk_nil 2 12874511587 18329521703088 63 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 47906057615227 68222479778893536 63 NB :=
  (chkN_sound [] sk_nil 2 47906057615227 68222479778893536 63 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 3 211057567 295637446824 21 NB :=
  (chkN_sound [(2, 9075475381, 13008047660256, 45), (2, 466226165503, 667253717481768, 49), (2, 734691390727, 1046852199203784, 61), (2, 12874511587, 18329521703088, 63), (2, 47906057615227, 68222479778893536, 63)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 sk_nil))))) 3 211057567 295637446824 21 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 124312906963 179772398110720 33 NB :=
  (chkN_sound [] sk_nil 2 124312906963 179772398110720 33 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 6740967632413 9679620060774080 43 NB :=
  (chkN_sound [] sk_nil 2 6740967632413 9679620060774080 43 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 172434032239 247187047402240 45 NB :=
  (chkN_sound [] sk_nil 2 172434032239 247187047402240 45 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 7414663386277 10634660925737280 45 NB :=
  (chkN_sound [] sk_nil 2 7414663386277 10634660925737280 45 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 188474407331 269658597166080 49 NB :=
  (chkN_sound [] sk_nil 2 188474407331 269658597166080 49 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 8858297144557 12679571954246720 49 NB :=
  (chkN_sound [] sk_nil 2 8858297144557 12679571954246720 49 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 11264353408357 16084011743468480 55 NB :=
  (chkN_sound [] sk_nil 2 11264353408357 16084011743468480 55 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 236595532607 337073246457600 61 NB :=
  (chkN_sound [] sk_nil 2 236595532607 337073246457600 61 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 13959136423813 19892939428439360 61 NB :=
  (chkN_sound [] sk_nil 2 13959136423813 19892939428439360 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 4010093773 5617887440960 21 NB :=
  (good_split (chkN_sound [(2, 124312906963, 179772398110720, 33), (2, 6740967632413, 9679620060774080, 43), (2, 172434032239, 247187047402240, 45), (2, 7414663386277, 10634660925737280, 45), (2, 188474407331, 269658597166080, 49), (2, 8858297144557, 12679571954246720, 49), (2, 11264353408357, 16084011743468480, 55), (2, 236595532607, 337073246457600, 61), (2, 13959136423813, 19892939428439360, 61)] (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil))))))))) 3 4010093773 5617887440960 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4010093773 5617887440960 61 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 2 214022714758783 305598444674484472 55 NB :=
  (chkN_sound [] sk_nil 2 214022714758783 305598444674484472 55 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 4495315119533 6404438239772640 61 NB :=
  (chkN_sound [] sk_nil 2 4495315119533 6404438239772640 61 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 4647698682907 6617919514431728 63 NB :=
  (chkN_sound [] sk_nil 2 4647698682907 6617919514431728 63 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 283509619657327 403799831017664952 63 NB :=
  (chkN_sound [] sk_nil 2 283509619657327 403799831017664952 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 3 76191781687 106740637329544 21 NB :=
  (good_split (chkN_sound [(2, 214022714758783, 305598444674484472, 55), (2, 4495315119533, 6404438239772640, 61), (2, 4647698682907, 6617919514431728, 63), (2, 283509619657327, 403799831017664952, 63)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil)))) 3 76191781687 106740637329544 21 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 76191781687 106740637329544 67 NB (by decide +kernel) rfl (by decide)))

private theorem near133 : Good 2 578215883 819404577024 45 NB :=
  (chkN_sound [] sk_nil 2 578215883 819404577024 45 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 45972210209681 65183652725090496 45 NB :=
  (chkN_sound [] sk_nil 2 45972210209681 65183652725090496 45 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 29704160129 42031730235072 49 NB :=
  (chkN_sound [] sk_nil 2 29704160129 42031730235072 49 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 65616489724961 92848985985176256 49 NB :=
  (chkN_sound [] sk_nil 2 65616489724961 92848985985176256 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 3 13446881 18622831296 25 NB :=
  (good_split (chkN_sound [(2, 578215883, 819404577024, 45), (2, 45972210209681, 65183652725090496, 45), (2, 29704160129, 42031730235072, 49), (2, 65616489724961, 92848985985176256, 49)] (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil)))) 3 13446881 18622831296 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13446881 18622831296 55 NB (by decide +kernel) rfl (by decide)))

private theorem near138 : Good 3 309278263 429101071112 25 NB :=
  (chkN_sound [] sk_nil 3 309278263 429101071112 25 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 3 163608201127 227013089449544 25 NB :=
  (chkN_sound [] sk_nil 3 163608201127 227013089449544 25 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 3 16954763 23278539120 31 NB :=
  (chkN_sound [] sk_nil 3 16954763 23278539120 31 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 3 491688127 675853585784 31 NB :=
  (chkN_sound [] sk_nil 3 491688127 675853585784 31 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 3 18124057 24830441728 33 NB :=
  (chkN_sound [] sk_nil 3 18124057 24830441728 33 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 3 561845767 770519644872 33 NB :=
  (chkN_sound [] sk_nil 3 561845767 770519644872 33 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 3 539933782087 740494209163720 33 NB :=
  (chkN_sound [] sk_nil 3 539933782087 740494209163720 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 4 584647 775951304 19 NB :=
  (good_split (chkN_sound [(3, 11108293, 15519026080, 21), (3, 211057567, 295637446824, 21), (3, 4010093773, 5617887440960, 21), (3, 76191781687, 106740637329544, 21), (3, 13446881, 18622831296, 25), (3, 309278263, 429101071112, 25), (3, 163608201127, 227013089449544, 25), (3, 16954763, 23278539120, 31), (3, 491688127, 675853585784, 31), (3, 18124057, 24830441728, 33), (3, 561845767, 770519644872, 33), (3, 539933782087, 740494209163720, 33)] (sk_cons near111 (sk_cons near117 (sk_cons near127 (sk_cons near132 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil)))))))))))) 4 584647 775951304 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 584647 775951304 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 73836823571 107640040439040 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 73836823571 107640040439040 25 1745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73836823571 107640040439040 1745 3465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73836823571 107640040439040 3465 NB (by decide +kernel) rfl (by decide))))

private theorem near147 : Good 2 5396508714037 7727657903186080 43 NB :=
  (chkN_sound [] sk_nil 2 5396508714037 7727657903186080 43 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 138042757111 197340074138240 45 NB :=
  (chkN_sound [] sk_nil 2 138042757111 197340074138240 45 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 5935838555773 8490108189629280 45 NB :=
  (chkN_sound [] sk_nil 2 5935838555773 8490108189629280 45 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 255241057898239 365079137155744000 45 NB :=
  (chkN_sound [] sk_nil 2 255241057898239 365079137155744000 45 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 150883943819 215280080878080 49 NB :=
  (chkN_sound [] sk_nil 2 150883943819 215280080878080 49 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 7091545359493 10122648802954720 49 NB :=
  (chkN_sound [] sk_nil 2 7091545359493 10122648802954720 49 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 9017723365693 12840559824040480 55 NB :=
  (chkN_sound [] sk_nil 2 9017723365693 12840559824040480 55 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 189407503943 269100101097600 61 NB :=
  (chkN_sound [] sk_nil 2 189407503943 269100101097600 61 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 11175042732637 15881390966443360 61 NB :=
  (chkN_sound [] sk_nil 2 11175042732637 15881390966443360 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 3 3210296677 4485001684960 21 NB :=
  (good_split (chkN_sound [(2, 73836823571, 107640040439040, 25), (2, 5396508714037, 7727657903186080, 43), (2, 138042757111, 197340074138240, 45), (2, 5935838555773, 8490108189629280, 45), (2, 255241057898239, 365079137155744000, 45), (2, 150883943819, 215280080878080, 49), (2, 7091545359493, 10122648802954720, 49), (2, 9017723365693, 12840559824040480, 55), (2, 189407503943, 269100101097600, 61), (2, 11175042732637, 15881390966443360, 61)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 sk_nil)))))))))) 3 3210296677 4485001684960 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3210296677 4485001684960 61 NB (by decide +kernel) rfl (by decide)))

private theorem near157 : Good 3 60995636863 85439282098488 21 NB :=
  (chkN_sound [] sk_nil 3 60995636863 85439282098488 21 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 3 1158917100397 1623570609955520 21 NB :=
  (chkN_sound [] sk_nil 3 1158917100397 1623570609955520 21 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 3 3886148609 5382002021952 25 NB :=
  (chkN_sound [] sk_nil 3 3886148609 5382002021952 25 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 3 142097868703 195321823380008 31 NB :=
  (chkN_sound [] sk_nil 3 142097868703 195321823380008 31 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 3 5237852473 7176002695936 33 NB :=
  (chkN_sound [] sk_nil 3 5237852473 7176002695936 33 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 3 5033576226553 6903314593490432 33 NB :=
  (chkN_sound [] sk_nil 3 5033576226553 6903314593490432 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 4 168962983 224250084248 19 NB :=
  (good_split (chkN_sound [(3, 3210296677, 4485001684960, 21), (3, 60995636863, 85439282098488, 21), (3, 1158917100397, 1623570609955520, 21), (3, 3886148609, 5382002021952, 25), (3, 142097868703, 195321823380008, 31), (3, 5237852473, 7176002695936, 33), (3, 5033576226553, 6903314593490432, 33)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 sk_nil))))))) 4 168962983 224250084248 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 168962983 224250084248 33 NB (by decide +kernel) rfl (by decide)))

private theorem near164 : Good 4 48830302087 64808274505064 19 NB :=
  (chkN_sound [] sk_nil 4 48830302087 64808274505064 19 NB (by decide +kernel) rfl (by decide))


private def Seed (b : ℕ) : Prop :=
  let u := 7 * 17 ^ b
  let s := 8744 * sigmaPE 17 b
  Good 4 u s 19 NB ∧ LG 4 u s 19

private lemma seed_of_checks {b u s : ℕ} (hu : 7 * 17 ^ b = u)
    (hs : 8744 * sigmaPE 17 b = s) (hinv : 1322 * u ≤ s)
    (hg : Good 4 u s 19 NB) (hl : lchk [] 4 u s 19 0 = true) : Seed b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 19 0 hl rfl (by decide) hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds {b : ℕ} (hb : 1 ≤ b) (h : 729 * (7 * 17 ^ b) * 19 ^ 4 < NB) : Seed b := by
  have hb9 : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 * 17 ^ 10) * 19 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 119) (s := 157392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2023) (s := 2684408) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near98 (by decide +kernel)
  · exact seed_of_checks (u := 34391) (s := 45643680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 584647) (s := 775951304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near145 (by decide +kernel)
  · exact seed_of_checks (u := 9938999) (s := 13191180912) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 168962983) (s := 224250084248) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near163 (by decide +kernel)
  · exact seed_of_checks (u := 2872370711) (s := 3812251440960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 48830302087) (s := 64808274505064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near164 (by decide +kernel)
  · exact seed_of_checks (u := 830115135479) (s := 1101740666594832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma nd_zero {q b : ℕ} (hq : q.Prime) (hlo : 19 ≤ q) : ¬ q ∣ 729 * (7 * 17 ^ b) := by
  rw [show 729 * (7 * 17 ^ b) = 3 ^ 6 * 7 ^ 1 * 17 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h1 | h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma core {b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 19 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * ((7 * 17 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * ((7 * 17 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * ((7 * 17 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 * 17 ^ b := by
    have h := pow_ge_self (q := 17) (by decide) hb
    omega
  have hbase : 86751 ∣ 729 * (7 * 17 ^ b) := by
    rw [show 729 * (7 * 17 ^ b) = 5103 * 17 ^ b by ring]
    exact Nat.mul_dvd_mul_left 5103 (Nat.pow_dvd_pow 17 hb)
  have hcov : Cov (729 * (7 * 17 ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact cov17 j
  have hsig : ∑ d ∈ (729 * (7 * 17 ^ b)).divisors, d = 8744 * sigmaPE 17 b := by
    rw [show 729 * (7 * 17 ^ b) = 5103 * 17 ^ b by ring, sig_mul_pow (by decide) (by decide), sig5103]
  have small : 729 * (7 * 17 ^ b) * 19 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (7 * 17 ^ b) * 19 ^ 4 =
      729 * (7 * 17 ^ b * 19 * 19 * 19 * 19) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen hu0 hsig hcov hbase (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Seventeen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h17, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, hae⟩
  rcases h17 with ⟨_, rfl, hb, _⟩
  have ha : a = 1 := (hae rfl).symm
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h19, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 729 * (7 * 17 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Seventeen.core hb hq1 hq2 hq3 hq4 h19 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


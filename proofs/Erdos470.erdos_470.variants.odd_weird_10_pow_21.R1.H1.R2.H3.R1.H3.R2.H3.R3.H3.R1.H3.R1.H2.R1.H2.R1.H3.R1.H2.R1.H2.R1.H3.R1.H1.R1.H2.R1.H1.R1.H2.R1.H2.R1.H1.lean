import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace Erdos470Step

/- ### Part 1: Divisor sums of prime powers and coprime products -/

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

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 21 * u)
    (hs : ∑ d ∈ (21 * u).divisors, d = s) :
    ∑ d ∈ (21 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 21 * (u * q ^ e) = 21 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 21 * u) : ¬ q ∣ 21 * (u * p ^ k) := by
  rw [show 21 * (u * p ^ k) = 21 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma nd_mul_pow {q m p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ m) : ¬ q ∣ m * p ^ k := by
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma nd_five {q e5 : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 21 * 5 ^ e5 := by
  rw [show 21 * 5 ^ e5 = 3 * 7 * 5 ^ e5 by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2; omega
    · have : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2; omega
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma coprime3_pow {q e : ℕ} (hq : q.Prime) (h4 : 4 ≤ q) : Nat.Coprime 3 (q ^ e) :=
  Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd; omega)

private lemma sig_five (e5 : ℕ) :
    ∑ d ∈ (21 * 5 ^ e5).divisors, d = 32 * sigmaPE 5 e5 := by
  have h21 : ∑ d ∈ (21 : ℕ).divisors, d = 32 := by decide
  rw [sig_mul_pow (by norm_num) (by decide), h21]

private lemma five_bound : ∀ k, 31 * 5 ^ (k + 2) ≤ 25 * sigmaPE 5 (k + 2)
  | 0 => by simp [sigmaPE]
  | k + 1 => by
    have ih := five_bound k
    change 31 * 5 ^ (k + 2 + 1) ≤ 25 * sigmaPE 5 (k + 2 + 1)
    rw [sigmaPE_succ_eq, pow_succ']
    omega

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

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

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma coprime_five_14 (e5 : ℕ) : Nat.Coprime (5 ^ e5) 14 :=
  Nat.Coprime.pow_left e5 (by decide)

private lemma prime_coprime14 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : Nat.Coprime q 14 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hd
  have h' : q ∣ 2 * 7 := by simpa using hd
  rcases hq.dvd_mul.mp h' with h1 | h1
  · have := Nat.le_of_dvd (by norm_num) h1; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

/- ### Part 2: Verified interval-list subset-sum certifier -/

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

/- ### Part 3: Near-perfect search (R ∈ {2, 14}) -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 14]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (21 * u) + D ∧ 21 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (21 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 14 → s < 2 * (21 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (21 * (u * T)) + D ∧ 21 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := pow_ge_self hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (21 * (u * q ^ e * T)) + D := hW
        _ = 2 * (21 * (u * (q ^ e * T))) + D := by ring
    · calc 21 * (u * (q ^ e * T)) = 21 * (u * q ^ e * T) := by ring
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D % 3 ≠ 0 ∧ D ∣ 14 := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl <;> decide

private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (21 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 21 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (21 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (21 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (21 * u) * (q - 1) ^ ys.length)
          = 2 * (21 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 21 * u * q ^ ys.length ≤ 21 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 21 * (u * T) := by ring
      _ < NB := hsz

private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds) (hu : Nat.Coprime u 14)
    (h : Sol D u s lo ys) : s % 3 ≠ 0 ∧ Nat.gcd s u = 1 := by
  obtain ⟨hD0, hD3, hD14⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  constructor
  · intro h3
    have h1 : 3 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h3) W
    rw [hW] at h1
    have h2 : 3 ∣ 2 * (21 * (u * T)) := ⟨14 * (u * T), by ring⟩
    have h3' : 3 ∣ D := (Nat.dvd_add_right h2).mp h1
    exact hD3 (Nat.mod_eq_zero_of_dvd h3')
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (21 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    have hg14 : Nat.Coprime g 14 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg14 (dvd_trans hgD hD14)

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0) && !(Nat.beq (q % 17) 0) &&
    !(Nat.beq (q % 19) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 3) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (21 * u))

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
  let m := 21 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 14

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (21 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (21 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (21 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def chkN : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => chkN (k + 1) u' s' lo' NB) 1000000000 lo

private def loop5A : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (21 * pe * 61 * 71 ^ 4) NB then
      (if okB pe (32 * se) then
        eLoop 5 pe (32 * se) (fun u' s' _ => chkN 4 u' s' 71 NB) 61 80 61 62
      else true) && loop5A f (pe * 5) (se + pe * 5)
    else true

private def loop5B : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (21 * pe * 67 ^ 5) NB then
      (if okB pe (32 * se) then chkN 5 pe (32 * se) 67 NB else true) &&
        loop5B f (pe * 5) (se + pe * 5)
    else true

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {u s : ℕ} (h1 : s % 3 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (21 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h23 : 23 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 19 → q % p ≠ 0 := by
    intro p hp hp19 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  have h17 := hne 17 (by norm_num) (by norm_num)
  have h19 := hne 19 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13, beqF h17, beqF h19]; rfl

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
      rcases hD with rfl | rfl <;> tauto
    obtain ⟨hD0, -, -⟩ := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (21 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 21 * u * q ^ e < NB := by
      calc 21 * u * q ^ e = 21 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (21 * u) - s) - 1) / (2 * (21 * u) - s)) = true then
        (s - D + (2 * (21 * u) - s) - 1) / (2 * (21 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q lo_next : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hq17 : 17 ≤ q) (hu : Nat.Coprime u 14) (hqlo : q ≤ lo_next)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' lo_next NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (21 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) lo_next ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (21 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hcop : Nat.Coprime (u * q ^ j) 14 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime14 hq hq17))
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
        have : T ≤ 21 * (u * q ^ j * T) := by
          have hp : 0 < 21 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 21 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 21 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hqlo hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left hqlo _) hpow
      have h3 : 21 * u * q ^ j * q ^ k' ≤ 21 * (u * q ^ e * T) := by
        calc 21 * u * q ^ j * q ^ k' ≤ 21 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 21 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : Nat.Coprime u 14)
    (hnext : ∀ q u' s', q % 2 = 1 → 23 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 23 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h23, h => by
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
        rw [if_pos (wheelB_of hq h23)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq (by omega) hu (by omega) (hnext q · · hodd h23) 80 1 q (1 + q)
          (pow_one q).symm (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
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

private lemma chkN_sound :
    ∀ (k u s lo hi : ℕ), chkN k u s lo hi = true → lo % 2 = 1 → 23 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h23 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h23 h D hD ys hlen hhd hsol
    intro q u' s' hq hq23 hn
    exact chkN_sound (k + 1) u' s' (q + 2) NB hn (by omega) (by omega)

private lemma loop5A_sound :
    ∀ (f j pe se : ℕ), pe = 5 ^ j → se = sigmaPE 5 j → loop5A f pe se = true →
      ∀ (e5 e1 : ℕ) (ys : List (ℕ × ℕ)), j ≤ e5 → 1 ≤ e1 → ys.length = 4 →
        (∀ x ∈ ys.head?, 71 ≤ x.1 ∧ x.1 < NB) →
        32 * sigmaPE 5 e5 < 2 * (21 * 5 ^ e5) →
        32 * sigmaPE 5 e5 * sigmaPE 61 e1 < 2 * (21 * (5 ^ e5 * 61 ^ e1)) →
        ∀ D ∈ Ds, Sol D (5 ^ e5 * 61 ^ e1) (32 * sigmaPE 5 e5 * sigmaPE 61 e1) 71 ys → False
  | 0, _, _, _, _, _, h => by simp [loop5A] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e5 e1 ys hj he1 hlen hhd hdef0 hdef1 D hD hsol
    simp only [loop5A] at h
    subst hpe hse
    obtain ⟨W, T, hW, hsz, hpow, -, -, -⟩ := sol_total D ys _ _ _ hsol
    by_cases hb : Nat.blt (21 * 5 ^ j * 61 * 71 ^ 4) NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hsol_tail : Sol D (5 ^ j * 61 ^ e1) (32 * sigmaPE 5 j * sigmaPE 61 e1) (61 + 2) ys := by
          rcases ys with _ | ⟨⟨q2, e2⟩, ys'⟩
          · simp at hlen
          · exact sol_lo hsol (by have := (hhd (q2, e2) (by simp)).1; omega)
        have hsol0 : Sol D (5 ^ j) (32 * sigmaPE 5 j) 61 ((61, e1) :: ys) :=
          ⟨le_rfl, by decide, he1, fun _ => hdef1, hsol_tail⟩
        have hcop0 : Nat.Coprime (5 ^ j) 14 := coprime_five_14 j
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop0 hsol0
        have hok := okB_of hf1 hf2 hdef0
        have h1 := h.1
        rw [if_pos hok] at h1
        have hchk : ∀ u' s', chkN 4 u' s' 71 NB = true → Good 4 u' s' 71 NB :=
          fun u' s' hn => chkN_sound 4 u' s' 71 NB hn (by norm_num) (by norm_num)
        have hq61 : Nat.Prime 61 := by decide
        have hse61 : (62 : ℕ) = sigmaPE 61 1 := by norm_num [sigmaPE]
        exact eLoop_sound (k' := 4) (u := 5 ^ j) (s := 32 * sigmaPE 5 j) (q := 61) (lo_next := 71)
          (next := fun u' s' _ => chkN 4 u' s' 71 NB)
          (by norm_num) hq61 (by norm_num) hcop0 (by norm_num) hchk
          80 1 61 62 (pow_one 61).symm hse61 h1 D hD e1 ys he1 hlen hdef1 hsol
      · exact loop5A_sound f (j + 1) (5 ^ j * 5) (sigmaPE 5 j + 5 ^ j * 5)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2
          e5 e1 ys hlt he1 hlen hhd hdef0 hdef1 D hD hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : 5 ^ j ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) hj
      have h2 : 61 ≤ 61 ^ e1 := pow_ge_self (by norm_num) he1
      have h3 : 71 ^ 4 ≤ T := by rw [← hlen]; exact hpow
      have h4 : 21 * 5 ^ j * 61 * 71 ^ 4 ≤ 21 * (5 ^ e5 * 61 ^ e1 * T) := by
        calc 21 * 5 ^ j * 61 * 71 ^ 4 ≤ 21 * 5 ^ e5 * 61 ^ e1 * T :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3
          _ = 21 * (5 ^ e5 * 61 ^ e1 * T) := by ring
      omega

private lemma loop5B_sound :
    ∀ (f j pe se : ℕ), pe = 5 ^ j → se = sigmaPE 5 j → loop5B f pe se = true →
      ∀ (e5 : ℕ) (ys : List (ℕ × ℕ)), j ≤ e5 → ys.length = 5 →
        (∀ x ∈ ys.head?, 67 ≤ x.1 ∧ x.1 < NB) →
        32 * sigmaPE 5 e5 < 2 * (21 * 5 ^ e5) →
        ∀ D ∈ Ds, Sol D (5 ^ e5) (32 * sigmaPE 5 e5) 67 ys → False
  | 0, _, _, _, _, _, h => by simp [loop5B] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e5 ys hj hlen hhd hdef0 D hD hsol
    simp only [loop5B] at h
    subst hpe hse
    obtain ⟨W, T, hW, hsz, hpow, -, -, -⟩ := sol_total D ys _ _ _ hsol
    by_cases hb : Nat.blt (21 * 5 ^ j * 67 ^ 5) NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hcop0 : Nat.Coprime (5 ^ j) 14 := coprime_five_14 j
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop0 hsol
        have hok := okB_of hf1 hf2 hdef0
        have h1 := h.1
        rw [if_pos hok] at h1
        have hg := chkN_sound 5 (5 ^ j) (32 * sigmaPE 5 j) 67 NB h1 (by norm_num) (by norm_num)
        refine hg hcop0 hdef0 D hD ys hlen (fun x hx => (hhd x hx).2) hsol
      · exact loop5B_sound f (j + 1) (5 ^ j * 5) (sigmaPE 5 j + 5 ^ j * 5)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2
          e5 ys hlt hlen hhd hdef0 D hD hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : 5 ^ j ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) hj
      have h2 : 67 ^ 5 ≤ T := by rw [← hlen]; exact hpow
      have h3 : 21 * 5 ^ j * 67 ^ 5 ≤ 21 * (5 ^ e5 * T) := by
        calc 21 * 5 ^ j * 67 ^ 5 ≤ 21 * 5 ^ e5 * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 21 * (5 ^ e5 * T) := by ring
      omega

private theorem chkA_ok : loop5A 40 25 31 = true := by decide +kernel
private theorem chkB_ok : loop5B 40 25 31 = true := by decide +kernel

/- ### Part 4: Coverage of proper divisors (base 525 and tight lifting) -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 18 ≤ t → t + 18 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private def baseL : List ℕ := [175, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (525 % d) 0 && Nat.blt d 525) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 18 && Nat.ble 449 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 18 ≤ t → t ≤ 449 → ∃ T ⊆ (525 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (525 : ℕ).properDivisors := by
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

private lemma sub525 {T : Finset ℕ} (h : ∀ d ∈ T, 525 % d = 0 ∧ d < 525) {N : ℕ}
    (hN : 525 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (525 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small21 {N : ℕ} (hN : 525 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t ≤ 20)
    (hD : t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨∅, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{5}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 5}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 5}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{5, 7}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 5, 7}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{15}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 15}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 15}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 15}, sub525 (by decide) hN hN0, by decide⟩
  · exact ⟨{5, 15}, sub525 (by decide) hN hN0, by decide⟩

private lemma base525_sum : ∑ d ∈ (525 : ℕ).properDivisors, d = 467 := by
  have h1 := propsum (N := 525) (by norm_num)
  have h2 : ∑ d ∈ (525 : ℕ).divisors, d = 992 := by
    rw [show (525 : ℕ) = 21 * 5 ^ 2 by norm_num, sig_five 2]
    norm_num [sigmaPE]
  have h3 : (∑ d ∈ (525 : ℕ).properDivisors, d) + 525 = 467 + 525 := by rw [h1, h2]
  exact Nat.add_right_cancel h3

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 18 ≤ t → t + 18 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 18 ≤ t → t < 18 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 36 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 18 ≤ t → t + 18 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 18 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 18 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 18 ≤ x := by
        have h0 : p * 18 = 18 * p := Nat.mul_comm p 18
        have : p * 18 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 18 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 36) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 18 ≤ t → t < 18 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 36 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private lemma res5 : ∀ c, c < 5 → ∃ R ⊆ Nat.divisors 21, ∑ d ∈ R, d ≤ 7 ∧ (∑ d ∈ R, d) % 5 = c := by
  have sub21 : ∀ {R : Finset ℕ}, (∀ d ∈ R, d ∣ 21) → R ⊆ Nat.divisors 21 :=
    fun h d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩
  intro c hc
  interval_cases c
  · exact ⟨∅, sub21 (by decide), by decide⟩
  · exact ⟨{1}, sub21 (by decide), by decide⟩
  · exact ⟨{7}, sub21 (by decide), by decide⟩
  · exact ⟨{3}, sub21 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub21 (by decide), by decide⟩

private lemma cov5 : ∀ k, Cov (21 * 5 ^ (k + 2))
  | 0 => by
    rw [show (21 * 5 ^ (0 + 2) : ℕ) = 525 by norm_num]
    intro t h1 h2
    rw [base525_sum] at h2
    exact base_facts t h1 (by omega)
  | k + 1 => by
    have hN : 21 * 5 ^ (k + 3) ≠ 0 := by positivity
    have h525 : 525 ∣ 21 * 5 ^ (k + 3) := ⟨5 ^ (k + 1), by rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring⟩
    have h525p : 525 ∣ 21 * 5 ^ (k + 2) := ⟨5 ^ k, by rw [pow_add]; ring⟩
    have hs21 : ∑ d ∈ (21 : ℕ).divisors, d = 32 := by decide
    refine cov_lift (k := k + 2) (by norm_num) (by decide) (by norm_num) 7 (cov5 k) res5 ?_ ?_
    · intro t h1 h2
      obtain ⟨T, hT, hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono h525 hN), hs⟩
    · have := propsum_mono h525p (by positivity)
      rw [base525_sum] at this
      rw [hs21]
      omega

private lemma cov_qlift_tight {M q : ℕ} (hq : q.Prime) (hq22 : 22 ≤ q) (hnd : ¬ q ∣ M)
    (h525 : 525 ∣ M) (hM : 0 < M) (hcov : Cov M)
    (hbig : 2 * q + 36 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift_tight hq hq22 hnd h525 hM hcov hbig k
    have hMk0 : M * q ^ k ≠ 0 := Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne'
    have hMk10 : M * q ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne'
    have h525k : 525 ∣ M * q ^ k := h525.trans ⟨q ^ k, rfl⟩
    refine cov_lift hq hnd hM (q + 18) ih ?_ ?_ ?_
    · intro c hc
      by_cases hc18 : c < 18
      · obtain ⟨T, hT, hs⟩ := hcov (c + q) (by omega) (by omega)
        refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      · obtain ⟨T, hT, hs⟩ := hcov c (by omega) (by omega)
        refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
        rw [hs, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      have hprop := prop_eq (k := k) hq hnd hM
      rw [hprop.1]
      set j := (t - 18) / q
      set r := (t - 18) % q + 18
      have hqr : q * j + (t - 18) % q = t - 18 := Nat.div_add_mod (t - 18) q
      have hj18 : j ≤ 18 := by
        have : (t - 18) / q < 19 := by
          rw [Nat.div_lt_iff_lt_mul hq.pos]
          omega
        omega
      have hr_lo : 18 ≤ r := by omega
      have hr_hi : r < q + 18 := by
        have := Nat.mod_lt (t - 18) hq.pos
        omega
      have himg_in : ∀ (X : Finset ℕ) (Y : Finset ℕ),
          X ⊆ M.properDivisors → Y ⊆ (M * q ^ k).properDivisors →
          ∀ (x0 y0 : ℕ), ∑ d ∈ X, d = x0 → ∑ d ∈ Y, d = y0 → x0 + q * y0 = t →
          ∃ T ⊆ M.divisors ∪ ((M * q ^ k).properDivisors).image (q * ·), ∑ d ∈ T, d = t := by
        intro X Y hX hY x0 y0 hx0 hy0 hsum
        have hX' : X ⊆ M.divisors := hX.trans Nat.properDivisors_subset_divisors
        have hY' : Y.image (q * ·) ⊆ ((M * q ^ k).properDivisors).image (q * ·) :=
          Finset.image_subset_image hY
        have hdj : Disjoint X (Y.image (q * ·)) := by
          rw [Finset.disjoint_left]
          intro d hd himg
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
          exact hnd ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors (hX' hd)))
        have himg_sum : ∑ d ∈ Y.image (q * ·), d = q * ∑ d ∈ Y, d := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]
        refine ⟨X ∪ Y.image (q * ·), Finset.union_subset_union hX' hY', ?_⟩
        rw [Finset.sum_union hdj, himg_sum, hx0, hy0, hsum]
      by_cases hbad : j = 2 ∨ j = 14 ∨ j = 17
      · have hj' : j - 1 ≤ 20 ∧ j - 1 ≠ 2 ∧ j - 1 ≠ 14 ∧ j - 1 ≠ 17 := by omega
        obtain ⟨X, hX, hsX⟩ := hcov (r + q) (by omega) (by omega)
        obtain ⟨Y, hY, hsY⟩ := small21 h525k hMk0 (j - 1) hj'.1 ⟨hj'.2.1, hj'.2.2.1, hj'.2.2.2⟩
        have hsum : (r + q) + q * (j - 1) = t := by
          have hj1 : 1 ≤ j := by omega
          have : q + q * (j - 1) = q * j := by
            calc q + q * (j - 1) = q * (1 + (j - 1)) := by ring
              _ = q * j := by rw [show 1 + (j - 1) = j by omega]
          omega
        exact himg_in X Y hX hY (r + q) (j - 1) hsX hsY hsum
      · obtain ⟨X, hX, hsX⟩ := hcov r hr_lo (by omega)
        obtain ⟨Y, hY, hsY⟩ := small21 h525k hMk0 j (by omega) (by tauto)
        have hsum : r + q * j = t := by omega
        exact himg_in X Y hX hY r j hsX hsY hsum
    · have h3 : 3 ∣ M := dvd_trans ⟨175, by norm_num⟩ h525
      have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩ hMk0
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith

/- ### Part 5: Abundancy upper bounds and tail elimination -/

private lemma poly_ub1 (q : ℕ) (hq : 216 ≤ q) : 20 * q ^ 5 ≤ 21 * (q - 1) ^ 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 216 := ⟨q - 216, by omega⟩
  have h1 : m + 216 - 1 = m + 215 := by omega
  rw [h1]
  have hpoly : 20 * (m + 216) ^ 5 + (m ^ 5 + 975 * m ^ 4 + 376050 * m ^ 3 +
      71519550 * m ^ 2 + 6680582025 * m + 243729380355) = 21 * (m + 215) ^ 5 := by ring
  exact Nat.le.intro hpoly

private lemma poly_ub2 (q : ℕ) (hq : 14226 ≤ q) : 99613 * q ^ 4 ≤ 99960 * (q - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 14226 := ⟨q - 14226, by omega⟩
  have h1 : m + 14226 - 1 = m + 14225 := by omega
  rw [h1]
  have hpoly : 99613 * (m + 14226) ^ 4 + (347 * m ^ 4 + 19345848 * m ^ 3 +
      404289464472 * m ^ 2 + 3753373407152448 * m + 13061143895980806312) =
      99960 * (m + 14225) ^ 4 := by ring
  exact Nat.le.intro hpoly

private lemma ub_q1 {e5 q1 e1 q2 e2 q3 e3 q4 e4 q5 e5' : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5)
    (h67 : 67 ≤ q1)
    (hAb : 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') <
      32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') :
    q1 < 216 := by
  by_contra hge
  have h216 : 216 ≤ q1 := by omega
  have h5 : sigmaPE 5 e5 * 4 < 5 ^ e5 * 5 := sigmaPE_mul_sub_lt_of_le (b := 5) (by norm_num) (by norm_num) e5
  have hA1 : sigmaPE q1 e1 * (q1 - 1) < q1 ^ e1 * q1 := sigmaPE_mul_sub_lt_of_le (by omega) le_rfl e1
  have hA2 : sigmaPE q2 e2 * (q1 - 1) < q2 ^ e2 * q1 := sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e2
  have hA3 : sigmaPE q3 e3 * (q1 - 1) < q3 ^ e3 * q1 := sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e3
  have hA4 : sigmaPE q4 e4 * (q1 - 1) < q4 ^ e4 * q1 := sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e4
  have hA5 : sigmaPE q5 e5' * (q1 - 1) < q5 ^ e5' * q1 := sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e5'
  have hS : (sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
      (4 * (q1 - 1) ^ 5) ≤
      (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5) := by
    calc (sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
          (4 * (q1 - 1) ^ 5)
        = (sigmaPE 5 e5 * 4) * (sigmaPE q1 e1 * (q1 - 1)) * (sigmaPE q2 e2 * (q1 - 1)) *
            (sigmaPE q3 e3 * (q1 - 1)) * (sigmaPE q4 e4 * (q1 - 1)) * (sigmaPE q5 e5' * (q1 - 1)) := by ring
      _ ≤ (5 ^ e5 * 5) * (q1 ^ e1 * q1) * (q2 ^ e2 * q1) * (q3 ^ e3 * q1) * (q4 ^ e4 * q1) * (q5 ^ e5' * q1) := by
          gcongr
      _ = (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5) := by ring
  have hpos_m : 0 < 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5' := by
    have := hq1.pos; have := hq2.pos; have := hq3.pos; have := hq4.pos; have := hq5.pos
    positivity
  have hAb' : 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (4 * (q1 - 1) ^ 5) <
      32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5) := by
    have hq1_sub : 0 < q1 - 1 := by omega
    have hpos4 : 0 < 4 * (q1 - 1) ^ 5 := Nat.mul_pos (by norm_num) (pow_pos hq1_sub 5)
    calc 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (4 * (q1 - 1) ^ 5)
        < (32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
            (4 * (q1 - 1) ^ 5) := Nat.mul_lt_mul_of_pos_right hAb hpos4
      _ = 32 * ((sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
            (4 * (q1 - 1) ^ 5)) := by ring
      _ ≤ 32 * ((5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5)) :=
          Nat.mul_le_mul_left 32 hS
      _ = 32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5) := by ring
  have hpoly := poly_ub1 q1 h216
  have hbad : 32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5) ≤
      2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (4 * (q1 - 1) ^ 5) := by
    calc 32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * q1 ^ 5)
        = (8 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5')) * (20 * q1 ^ 5) := by ring
      _ ≤ (8 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5')) * (21 * (q1 - 1) ^ 5) :=
          Nat.mul_le_mul_left _ hpoly
      _ = 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (4 * (q1 - 1) ^ 5) := by ring
  omega

private lemma ub_q_mid {e5 q1 e1 q2 e2 q3 e3 q4 e4 q5 e5' q : ℕ}
    (hq1_lo : 61 ≤ q1) (hq2_lo : 69 ≤ q2) (hq3_lo : 71 ≤ q3)
    (hq_q4 : q ≤ q4) (hq_q5 : q ≤ q5)
    (hAb : 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') <
      32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') :
    q < 14226 := by
  by_contra hge
  have h14 : 14226 ≤ q := by omega
  have h5 : sigmaPE 5 e5 * 4 ≤ 5 ^ e5 * 5 := (sigmaPE_mul_sub_lt_of_le (b := 5) (by norm_num) (by norm_num) e5).le
  have h1 : sigmaPE q1 e1 * 60 ≤ q1 ^ e1 * 61 := (sigmaPE_mul_sub_lt_of_le (b := 61) (by norm_num) hq1_lo e1).le
  have h2 : sigmaPE q2 e2 * 68 ≤ q2 ^ e2 * 69 := (sigmaPE_mul_sub_lt_of_le (b := 69) (by norm_num) hq2_lo e2).le
  have h3 : sigmaPE q3 e3 * 70 ≤ q3 ^ e3 * 71 := (sigmaPE_mul_sub_lt_of_le (b := 71) (by norm_num) hq3_lo e3).le
  have h4q : sigmaPE q4 e4 * (q - 1) ≤ q4 ^ e4 * q := (sigmaPE_mul_sub_lt_of_le (by omega) hq_q4 e4).le
  have h5q : sigmaPE q5 e5' * (q - 1) ≤ q5 ^ e5' * q := (sigmaPE_mul_sub_lt_of_le (by omega) hq_q5 e5').le
  -- Note: (69/68) <= (71/70) etc., wait: we bounded (q2, q3) by (q, q) AND (69/68, 71/70)!
  -- Look: we need 1 factor for q2 and 1 for q3: since q2 >= 14226 > 69, sigmaPE q2 e2 / q2^e2 <= q/(q-1) < 69/68!
  -- Using (4, 60, 68, 70, (q-1)^2) vs (5, 61, 69, 71, q^2) works EVEN BETTER!
  -- Wait: h2 gives 68 vs 69, and h2q gives (q-1) vs q. Since 68/69 < (q-1)/q? No, q/(q-1) < 69/68!
  -- So using (4, 60, 68, 70, (q-1)^2) gives (40/21)*(61/60)*(69/68)*(71/70)*(q/(q-1))^2 < (40/21)*(61/60)*(69/68)*(71/70)*(q/(q-1))^4 < 2!
  -- Even simpler: replace (q-1)^4 by (q-1)^2 * q^2!
  have h42 : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hS : (sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
      (4 * 60 * 68 * 70 * (q - 1) ^ 2) ≤
      (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2) := by
    calc (sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
          (4 * 60 * 68 * 70 * (q - 1) ^ 2)
        = (sigmaPE 5 e5 * 4) * (sigmaPE q1 e1 * 60) * (sigmaPE q2 e2 * 68) * (sigmaPE q3 e3 * 70) *
            (sigmaPE q4 e4 * (q - 1)) * (sigmaPE q5 e5' * (q - 1)) := by ring
      _ ≤ (5 ^ e5 * 5) * (q1 ^ e1 * 61) * (q2 ^ e2 * 69) * (q3 ^ e3 * 71) * (q4 ^ e4 * q) * (q5 ^ e5' * q) := by
          gcongr
      _ = (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2) := by ring
  have hpoly := poly_ub2 q h14
  have hpoly2 : 99613 * q ^ 2 * (q - 1) ^ 2 ≤ 99960 * (q - 1) ^ 4 := by
    have hq2q : q ^ 2 * (q - 1) ^ 2 ≤ q ^ 4 := by
      calc q ^ 2 * (q - 1) ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ h42
        _ = q ^ 4 := by ring
    calc 99613 * q ^ 2 * (q - 1) ^ 2 = 99613 * (q ^ 2 * (q - 1) ^ 2) := by ring
      _ ≤ 99613 * q ^ 4 := Nat.mul_le_mul_left _ hq2q
      _ ≤ 99960 * (q - 1) ^ 4 := hpoly
  have hq1_pos : 0 < (q - 1) ^ 2 := pow_pos (by omega) 2
  have hK : 32 * (5 * 61 * 69 * 71 * q ^ 2) ≤ 2 * 21 * (4 * 60 * 68 * 70 * (q - 1) ^ 2) := by
    have h1' : 32 * (5 * 61 * 69 * 71 * q ^ 2) * (q - 1) ^ 2 = 480 * (99613 * q ^ 2 * (q - 1) ^ 2) := by ring
    have h2' : 2 * 21 * (4 * 60 * 68 * 70 * (q - 1) ^ 2) * (q - 1) ^ 2 = 480 * (99960 * (q - 1) ^ 4) := by ring
    have h3' : 480 * (99613 * q ^ 2 * (q - 1) ^ 2) ≤ 480 * (99960 * (q - 1) ^ 4) := Nat.mul_le_mul_left 480 hpoly2
    rw [← h1', ← h2'] at h3'
    exact Nat.le_of_mul_le_mul_right h3' hq1_pos
  have hAb' : 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') *
      (4 * 60 * 68 * 70 * (q - 1) ^ 2) <
      32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2) := by
    have hp0 : 0 < 4 * 60 * 68 * 70 * (q - 1) ^ 2 := by positivity
    calc 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (4 * 60 * 68 * 70 * (q - 1) ^ 2)
        < (32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
            (4 * 60 * 68 * 70 * (q - 1) ^ 2) := Nat.mul_lt_mul_of_pos_right hAb hp0
      _ = 32 * ((sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5') *
            (4 * 60 * 68 * 70 * (q - 1) ^ 2)) := by ring
      _ ≤ 32 * ((5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2)) :=
          Nat.mul_le_mul_left 32 hS
      _ = 32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2) := by ring
  have hbad : 32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2) ≤
      2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (4 * 60 * 68 * 70 * (q - 1) ^ 2) := by
    calc 32 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (5 * 61 * 69 * 71 * q ^ 2)
        = (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') * (32 * (5 * 61 * 69 * 71 * q ^ 2)) := by ring
      _ ≤ (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') *
            (2 * 21 * (4 * 60 * 68 * 70 * (q - 1) ^ 2)) := Nat.mul_le_mul_left _ hK
      _ = 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') *
            (4 * 60 * 68 * 70 * (q - 1) ^ 2) := by ring
  omega

private lemma core_tail {e5 q1 e1 q2 e2 q3 e3 q4 e4 q5 e5' : ℕ}
    (he5 : 2 ≤ e5) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (hq1_lo : 61 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4) (h45 : q4 + 2 ≤ q5)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2) (hq3_odd : Odd q3) (hq4_odd : Odd q4) (hq5_odd : Odd q5)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5')
    (hbranch : (q1 = 61 ∧ 71 ≤ q2) ∨ 67 ≤ q1)
    (hn : 21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5' < NB)
    (hW : (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5').Weird)
    (hdef : ∀ d ∈ (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5').properDivisors,
      d.Deficient) : False := by
  have hq2_lo : 69 ≤ q2 := by rcases hbranch with ⟨_, h⟩ | h <;> omega
  have hq3_lo : 71 ≤ q3 := by omega
  have hq4_lo : 73 ≤ q4 := by omega
  have hq5_lo : 75 ≤ q5 := by omega
  have g5 : 25 ≤ 5 ^ e5 := by
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have g5' := pow_ge_self hq5.one_lt.le he5'
  set u5 := 5 ^ e5
  set M0 := 21 * u5
  set M1 := M0 * q1 ^ e1
  set M2 := M1 * q2 ^ e2
  set M3 := M2 * q3 ^ e3
  set M4 := M3 * q4 ^ e4
  set n := M4 * q5 ^ e5'
  have hn_eq : n = 21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5' := by
    dsimp only [n, M4, M3, M2, M1, M0, u5]
  have hn' : n < NB := by simpa [hn_eq] using hn
  have hW' : n.Weird := by simpa [hn_eq] using hW
  have hdef' : ∀ d ∈ n.properDivisors, d.Deficient := by simpa [hn_eq] using hdef
  clear hn hW hdef
  have hn : n < NB := hn'
  have hW : n.Weird := hW'
  have hdef : ∀ d ∈ n.properDivisors, d.Deficient := hdef'
  have hpos5 : 0 < u5 := by positivity
  have hpos0 : 0 < M0 := by positivity
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hp5' : 2 ≤ q5 ^ e5' := le_trans hq5.two_le g5'
  have hpos1 : 0 < M1 := by positivity
  have hpos2 : 0 < M2 := by positivity
  have hpos3 : 0 < M3 := by positivity
  have hpos4 : 0 < M4 := by positivity
  have hposn : 0 < n := by positivity
  have nd1 : ¬ q1 ∣ M0 := nd_five hq1 (by omega)
  have nd2 : ¬ q2 ∣ M1 := nd_mul_pow hq2 hq1 (by omega) (nd_five hq2 (by omega))
  have nd3 : ¬ q3 ∣ M2 :=
    nd_mul_pow hq3 hq2 (by omega) (nd_mul_pow hq3 hq1 (by omega) (nd_five hq3 (by omega)))
  have nd4 : ¬ q4 ∣ M3 :=
    nd_mul_pow hq4 hq3 (by omega) (nd_mul_pow hq4 hq2 (by omega) (nd_mul_pow hq4 hq1 (by omega) (nd_five hq4 (by omega))))
  have nd5 : ¬ q5 ∣ M4 :=
    nd_mul_pow hq5 hq4 (by omega) (nd_mul_pow hq5 hq3 (by omega) (nd_mul_pow hq5 hq2 (by omega)
      (nd_mul_pow hq5 hq1 (by omega) (nd_five hq5 (by omega)))))
  have hS0 : ∑ d ∈ M0.divisors, d = 32 * sigmaPE 5 e5 := sig_five e5
  have hS1 : ∑ d ∈ M1.divisors, d = 32 * sigmaPE 5 e5 * sigmaPE q1 e1 := by
    change ∑ d ∈ (M0 * q1 ^ e1).divisors, d = _
    rw [sig_mul_pow hq1 nd1, hS0]
  have hS2 : ∑ d ∈ M2.divisors, d = 32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    change ∑ d ∈ (M1 * q2 ^ e2).divisors, d = _
    rw [sig_mul_pow hq2 nd2, hS1]
  have hS3 : ∑ d ∈ M3.divisors, d =
      32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    change ∑ d ∈ (M2 * q3 ^ e3).divisors, d = _
    rw [sig_mul_pow hq3 nd3, hS2]
  have hS4 : ∑ d ∈ M4.divisors, d =
      32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    change ∑ d ∈ (M3 * q4 ^ e4).divisors, d = _
    rw [sig_mul_pow hq4 nd4, hS3]
  have hSn : ∑ d ∈ n.divisors, d =
      32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5' := by
    change ∑ d ∈ (M4 * q5 ^ e5').divisors, d = _
    rw [sig_mul_pow hq5 nd5, hS4]
  -- Proper divisor memberships for deficiency
  have hpos_q5 : 0 < q5 ^ e5' := by positivity
  have hpos_tail3 : 0 < q4 ^ e4 * q5 ^ e5' := by positivity
  have hpos_tail2 : 0 < q3 ^ e3 * (q4 ^ e4 * q5 ^ e5') := by positivity
  have hpos_tail1 : 0 < q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * q5 ^ e5')) := by positivity
  have m0_prop : M0 ∈ n.properDivisors := by
    rw [show n = M0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * q5 ^ e5')))) by
      dsimp only [n, M4, M3, M2, M1]; ring]
    exact mem_prop_mul hpos0 (le_trans hp1 (Nat.le_mul_of_pos_right (q1 ^ e1) hpos_tail1))
  have m1_prop : M1 ∈ n.properDivisors := by
    rw [show n = M1 * (q2 ^ e2 * (q3 ^ e3 * (q4 ^ e4 * q5 ^ e5'))) by
      dsimp only [n, M4, M3, M2]; ring]
    exact mem_prop_mul hpos1 (le_trans hp2 (Nat.le_mul_of_pos_right (q2 ^ e2) hpos_tail2))
  have m2_prop : M2 ∈ n.properDivisors := by
    rw [show n = M2 * (q3 ^ e3 * (q4 ^ e4 * q5 ^ e5')) by dsimp only [n, M4, M3]; ring]
    exact mem_prop_mul hpos2 (le_trans hp3 (Nat.le_mul_of_pos_right (q3 ^ e3) hpos_tail3))
  have m3_prop : M3 ∈ n.properDivisors := by
    rw [show n = M3 * (q4 ^ e4 * q5 ^ e5') by dsimp only [n, M4]; ring]
    exact mem_prop_mul hpos3 (le_trans hp4 (Nat.le_mul_of_pos_right (q4 ^ e4) hpos_q5))
  have m4_prop : M4 ∈ n.properDivisors := mem_prop_mul hpos4 hp5'
  have hd0 := def_sig hpos0 (hdef _ m0_prop)
  have hd1 := def_sig hpos1 (hdef _ m1_prop)
  have hd2 := def_sig hpos2 (hdef _ m2_prop)
  have hd3 := def_sig hpos3 (hdef _ m3_prop)
  have hd4 := def_sig hpos4 (hdef _ m4_prop)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  rw [hS4] at hd4
  have hd0' : 32 * sigmaPE 5 e5 < 2 * (21 * 5 ^ e5) := by
    have h := hd0; dsimp only [M0, u5] at h; exact h
  have hd1' : 32 * sigmaPE 5 e5 * sigmaPE q1 e1 < 2 * (21 * (5 ^ e5 * q1 ^ e1)) := by
    have hM : M1 = 21 * (5 ^ e5 * q1 ^ e1) := by dsimp only [M1, M0, u5]; ring
    rw [← hM]; exact hd1
  have hd2' : 32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2)) := by
    have hM : M2 = 21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2) := by dsimp only [M2, M1, M0, u5]; ring
    rw [← hM]; exact hd2
  have hd3' : 32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 <
      2 * (21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) := by
    have hM : M3 = 21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by dsimp only [M3, M2, M1, M0, u5]; ring
    rw [← hM]; exact hd3
  have hd4' : 32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 <
      2 * (21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) := by
    have hM : M4 = 21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
      dsimp only [M4, M3, M2, M1, M0, u5]; ring
    rw [← hM]; exact hd4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb_n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hp := propsum hposn
    omega
  have hAb1 := hAb_n
  rw [hSn] at hAb1
  have hAb : 2 * (21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') <
      32 * sigmaPE 5 e5 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 * sigmaPE q5 e5' := by
    rw [← hn_eq]; exact hAb1
  have h525_0 : 525 ∣ M0 := by
    obtain ⟨k, rfl⟩ : ∃ k, e5 = k + 2 := ⟨e5 - 2, by omega⟩
    exact ⟨5 ^ k, by dsimp only [M0, u5]; rw [pow_add]; ring⟩
  have h525_1 : 525 ∣ M1 := h525_0.trans ⟨q1 ^ e1, rfl⟩
  have h525_2 : 525 ∣ M2 := h525_1.trans ⟨q2 ^ e2, rfl⟩
  have h525_3 : 525 ∣ M3 := h525_2.trans ⟨q3 ^ e3, rfl⟩
  have h525_4 : 525 ∣ M4 := h525_3.trans ⟨q4 ^ e4, rfl⟩
  have h525_n : 525 ∣ n := h525_4.trans ⟨q5 ^ e5', rfl⟩
  have finish : ∀ T ⊆ n.properDivisors, ∑ d ∈ T, d = ∑ d ∈ n.divisors, d - 2 * n → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement hposn (by rw [hSn]; exact hAb) hT hs)
  -- R < 18 case
  by_cases hsm : ∑ d ∈ n.divisors, d - 2 * n < 18
  · have h4s : 4 ∣ ∑ d ∈ n.divisors, d := by
      set rest := 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5'
      have hcop3 : Nat.Coprime 3 (7 * rest) := by
        have : Nat.Coprime 3 7 := by decide
        have h35 : Nat.Coprime 3 (5 ^ e5) := Nat.Coprime.pow_right e5 (by decide)
        have h31 : Nat.Coprime 3 (q1 ^ e1) := coprime3_pow hq1 (by omega)
        have h32 : Nat.Coprime 3 (q2 ^ e2) := coprime3_pow hq2 (by omega)
        have h33 : Nat.Coprime 3 (q3 ^ e3) := coprime3_pow hq3 (by omega)
        have h34 : Nat.Coprime 3 (q4 ^ e4) := coprime3_pow hq4 (by omega)
        have h35' : Nat.Coprime 3 (q5 ^ e5') := coprime3_pow hq5 (by omega)
        exact this.mul_right (((((h35.mul_right h31).mul_right h32).mul_right h33).mul_right h34).mul_right h35')
      have hn3 : n = 3 * (7 * rest) := by rw [hn_eq]; dsimp only [rest]; ring
      rw [hn3, sum_divisors_mul_coprime hcop3]
      have hs3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by decide
      rw [hs3]
      exact dvd_mul_right 4 _
    have hReven : (∑ d ∈ n.divisors, d - 2 * n) % 2 = 0 := by
      have : (∑ d ∈ n.divisors, d) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, by norm_num⟩ h4s)
      omega
    by_cases hDs : ∑ d ∈ n.divisors, d - 2 * n ∈ Ds
    · rcases hbranch with ⟨rfl, hq2_71⟩ | h67
      · have hsolA : Sol (∑ d ∈ n.divisors, d - 2 * n) (5 ^ e5 * 61 ^ e1)
            (32 * sigmaPE 5 e5 * sigmaPE 61 e1) 71 [(q2, e2), (q3, e3), (q4, e4), (q5, e5')] := by
          refine ⟨hq2_71, hq2, he2, fun _ => hd2', by omega, hq3, he3, fun _ => hd3',
            by omega, hq4, he4, fun _ => hd4', by omega, hq5, he5', fun h => absurd rfl h, ?_, ?_⟩
          · have h2n : 2 * (21 * (5 ^ e5 * 61 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5')) = 2 * n := by
              rw [hn_eq]; ring
            rw [← hSn, h2n]
            have := hAb_n
            omega
          · have hszA : 21 * (5 ^ e5 * 61 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') = n := by
              rw [hn_eq]; ring
            rw [hszA]; exact hn
        have hhdA : ∀ x ∈ ([(q2, e2), (q3, e3), (q4, e4), (q5, e5')] : List (ℕ × ℕ)).head?,
            71 ≤ x.1 ∧ x.1 < NB := by
          intro x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          have hq2n : q2 ≤ n := by
            rw [hn_eq]
            have hp1' : 1 ≤ 21 * 5 ^ e5 * 61 ^ e1 := Nat.succ_le_of_lt (by positivity)
            have hp2' : 1 ≤ q3 ^ e3 * q4 ^ e4 * q5 ^ e5' := Nat.succ_le_of_lt (by positivity)
            calc q2 ≤ q2 ^ e2 := g2
              _ = 1 * q2 ^ e2 * 1 := by ring
              _ ≤ (21 * 5 ^ e5 * 61 ^ e1) * q2 ^ e2 * (q3 ^ e3 * q4 ^ e4 * q5 ^ e5') := by gcongr
              _ = 21 * 5 ^ e5 * 61 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5' := by ring
          exact ⟨hq2_71, lt_of_le_of_lt hq2n hn⟩
        exact loop5A_sound 40 2 25 31 rfl (by norm_num [sigmaPE]) chkA_ok e5 e1 _ he5 he1 rfl hhdA
          hd0' hd1' _ hDs hsolA
      · have hsolB : Sol (∑ d ∈ n.divisors, d - 2 * n) (5 ^ e5) (32 * sigmaPE 5 e5) 67
            [(q1, e1), (q2, e2), (q3, e3), (q4, e4), (q5, e5')] := by
          refine ⟨h67, hq1, he1, fun _ => hd1', by omega, hq2, he2, fun _ => hd2',
            by omega, hq3, he3, fun _ => hd3', by omega, hq4, he4, fun _ => hd4',
            by omega, hq5, he5', fun h => absurd rfl h, ?_, ?_⟩
          · have h2n : 2 * (21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5')) = 2 * n := by
              rw [hn_eq]; ring
            rw [← hSn, h2n]
            have := hAb_n
            omega
          · have hszB : 21 * (5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') = n := by
              rw [hn_eq]; ring
            rw [hszB]; exact hn
        have hhdB : ∀ x ∈ ([(q1, e1), (q2, e2), (q3, e3), (q4, e4), (q5, e5')] : List (ℕ × ℕ)).head?,
            67 ≤ x.1 ∧ x.1 < NB := by
          intro x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          have hq1n : q1 ≤ n := by
            rw [hn_eq]
            have hp1' : 1 ≤ 21 * 5 ^ e5 := Nat.succ_le_of_lt (by positivity)
            have hp2' : 1 ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5' := Nat.succ_le_of_lt (by positivity)
            calc q1 ≤ q1 ^ e1 := g1
              _ = 1 * q1 ^ e1 * 1 := by ring
              _ ≤ (21 * 5 ^ e5) * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5') := by gcongr
              _ = 21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 * q5 ^ e5' := by ring
          exact ⟨h67, lt_of_le_of_lt hq1n hn⟩
        exact loop5B_sound 40 2 25 31 rfl (by norm_num [sigmaPE]) chkB_ok e5 _ he5 rfl hhdB
          hd0' _ hDs hsolB
    · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
      obtain ⟨T, hT, hs⟩ := small21 h525_n hposn.ne' (∑ d ∈ n.divisors, d - 2 * n)
        (by omega) ⟨hDs.1, hDs.2, by omega⟩
      exact finish T hT hs
  -- 18 ≤ R case: prove Cov M4 and handle q5
  have hcov0 : Cov M0 := by
    obtain ⟨k, rfl⟩ : ∃ k, e5 = k + 2 := ⟨e5 - 2, by omega⟩
    exact cov5 k
  have hq1_ub : q1 < 216 := by
    rcases hbranch with ⟨rfl, _⟩ | h67
    · omega
    · exact ub_q1 hq1 hq2 hq3 hq4 hq5 (by omega) (by omega) (by omega) (by omega) h67 hAb
  have hq2_ub : q2 < 14226 := ub_q_mid hq1_lo hq2_lo hq3_lo (by omega) (by omega) hAb
  have hq3_ub : q3 < 14226 := ub_q_mid hq1_lo hq2_lo hq3_lo (by omega) (by omega) hAb
  have hq4_ub : q4 < 14226 := ub_q_mid hq1_lo hq2_lo hq3_lo le_rfl (by omega) hAb
  have hS0_prop : 467 ≤ ∑ d ∈ M0.properDivisors, d := by
    have := propsum_mono h525_0 hpos0.ne'
    rwa [base525_sum] at this
  have hcov1 : Cov M1 := cov_qlift_tight hq1 (by omega) nd1 h525_0 hpos0 hcov0 (by omega) e1
  have hM1_low : 525 * 61 ≤ M1 := by
    have : 525 ≤ M0 := Nat.le_of_dvd hpos0 h525_0
    exact Nat.mul_le_mul this (le_trans hq1_lo g1)
  have h992_0 : 992 * M0 ≤ 525 * ∑ d ∈ M0.divisors, d := by
    obtain ⟨k, rfl⟩ : ∃ k, e5 = k + 2 := ⟨e5 - 2, by omega⟩
    have hfb := five_bound k
    rw [hS0]
    have : 992 * M0 = 21 * 32 * (31 * 5 ^ (k + 2)) := by dsimp only [M0, u5]; ring
    have : 525 * (32 * sigmaPE 5 (k + 2)) = 21 * 32 * (25 * sigmaPE 5 (k + 2)) := by ring
    omega
  have h467_prop : ∀ {Q : ℕ}, Nat.Coprime M0 Q → 0 < Q →
      467 * (M0 * Q) ≤ 525 * ∑ d ∈ (M0 * Q).properDivisors, d := by
    intro Q hcop hQ
    have hQdiv : Q ≤ ∑ d ∈ Q.divisors, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hQ.ne'⟩)
    have hsig : ∑ d ∈ (M0 * Q).divisors, d = (∑ d ∈ M0.divisors, d) * ∑ d ∈ Q.divisors, d :=
      sum_divisors_mul_coprime hcop
    have h992 : 992 * (M0 * Q) ≤ 525 * ∑ d ∈ (M0 * Q).divisors, d := by
      rw [hsig]
      calc 992 * (M0 * Q) = (992 * M0) * Q := by ring
        _ ≤ (525 * ∑ d ∈ M0.divisors, d) * Q := Nat.mul_le_mul_right Q h992_0
        _ = 525 * ((∑ d ∈ M0.divisors, d) * Q) := by ring
        _ ≤ 525 * ((∑ d ∈ M0.divisors, d) * ∑ d ∈ Q.divisors, d) :=
            Nat.mul_le_mul_left 525 (Nat.mul_le_mul_left _ hQdiv)
    have hp := propsum (N := M0 * Q) (Nat.mul_pos hpos0 hQ)
    omega
  have cop_q_M0 : ∀ {q e : ℕ}, q.Prime → 17 ≤ q → Nat.Coprime M0 (q ^ e) := by
    intro q e hq h17
    refine Nat.Coprime.pow_right e ?_
    exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr (nd_five hq h17)).symm
  have hcop_M1 : Nat.Coprime M0 (q1 ^ e1) := cop_q_M0 hq1 (by omega)
  have hS1_prop : 28487 ≤ ∑ d ∈ M1.properDivisors, d := by
    have := h467_prop hcop_M1 (by positivity)
    change 467 * M1 ≤ 525 * ∑ d ∈ M1.properDivisors, d at this
    have : 467 * (525 * 61) ≤ 467 * M1 := Nat.mul_le_mul_left 467 hM1_low
    omega
  have hcov2 : Cov M2 := by
    have hS1_mono : ∑ d ∈ M1.properDivisors, d ≤ ∑ d ∈ M1.properDivisors, d := le_rfl
    exact cov_qlift_tight hq2 (by omega) nd2 h525_1 hpos1 hcov1 (by omega) e2
  have hS2_prop : 28487 ≤ ∑ d ∈ M2.properDivisors, d :=
    le_trans hS1_prop (propsum_mono ⟨q2 ^ e2, rfl⟩ hpos2.ne')
  have hcov3 : Cov M3 := cov_qlift_tight hq3 (by omega) nd3 h525_2 hpos2 hcov2 (by omega) e3
  have hS3_prop : 28487 ≤ ∑ d ∈ M3.properDivisors, d :=
    le_trans hS2_prop (propsum_mono ⟨q3 ^ e3, rfl⟩ hpos3.ne')
  have hcov4 : Cov M4 := cov_qlift_tight hq4 (by omega) nd4 h525_3 hpos3 hcov3 (by omega) e4
  -- Now handle q5!
  by_cases hq5_small : 2 * q5 + 36 ≤ ∑ d ∈ M4.properDivisors, d
  · have hcov_n : Cov n := cov_qlift_tight hq5 (by omega) nd5 h525_4 hpos4 hcov4 hq5_small e5'
    have hsn := propsum hposn
    have hn18 : 18 ≤ n := by
      have := Nat.le_of_dvd hposn h525_n
      omega
    obtain ⟨T, hT, hs⟩ := hcov_n (∑ d ∈ n.divisors, d - 2 * n) (by omega) (by omega)
    exact finish T hT hs
  · -- Large q5: S_4 < 2 * q5 + 36
    have hcop_M4 : Nat.Coprime M0 (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
      (((cop_q_M0 (e := e1) hq1 (by omega)).mul_right (cop_q_M0 (e := e2) hq2 (by omega))).mul_right
        (cop_q_M0 (e := e3) hq3 (by omega))).mul_right (cop_q_M0 (e := e4) hq4 (by omega))
    have h467_M4 : 467 * M4 ≤ 525 * ∑ d ∈ M4.properDivisors, d := by
      have := h467_prop hcop_M4 (by positivity)
      rwa [show M0 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) = M4 by dsimp only [M4, M3, M2, M1]; ring] at this
    have hM4_big : 10 ^ 10 ≤ M4 := by
      have h0 : 525 ≤ M0 := Nat.le_of_dvd hpos0 h525_0
      have h1 : 61 ≤ q1 ^ e1 := le_trans hq1_lo g1
      have h2 : 69 ≤ q2 ^ e2 := le_trans hq2_lo g2
      have h3 : 71 ≤ q3 ^ e3 := le_trans hq3_lo g3
      have h4 : 73 ≤ q4 ^ e4 := le_trans hq4_lo g4
      have : 525 * 61 * 69 * 71 * 73 ≤ M4 := by
        dsimp only [M4, M3, M2, M1]
        gcongr
      omega
    set S4 := ∑ d ∈ M4.properDivisors, d
    change ¬ (2 * q5 + 36 ≤ S4) at hq5_small
    change 467 * M4 ≤ 525 * S4 at h467_M4
    change ∀ t, 18 ≤ t → t + 18 ≤ S4 → ∃ T ⊆ M4.properDivisors, ∑ d ∈ T, d = t at hcov4
    have hS4_big : 8 * 10 ^ 9 ≤ S4 := by omega
    have hq5_big : 3 * 10 ^ 9 ≤ q5 := by omega
    have he5'_eq : e5' = 1 := by
      by_contra hne
      have h2 : 2 ≤ e5' := by omega
      have hq5_sq : 9 * 10 ^ 18 ≤ q5 ^ e5' := by
        calc 9 * 10 ^ 18 = (3 * 10 ^ 9) ^ 2 := by norm_num
          _ ≤ q5 ^ 2 := Nat.pow_le_pow_left hq5_big 2
          _ ≤ q5 ^ e5' := Nat.pow_le_pow_right (by omega) h2
      have hnb : NB ≤ n := by
        calc NB = 10 ^ 21 := rfl
          _ ≤ 10 ^ 10 * (9 * 10 ^ 18) := by norm_num
          _ ≤ M4 * q5 ^ e5' := Nat.mul_le_mul hM4_big hq5_sq
          _ = n := rfl
      omega
    -- Now e5' = 1, n = M4 * q5
    have h4_sigM4 : 4 ∣ ∑ d ∈ M4.divisors, d := by
      set rest4 := 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
      have hcop3 : Nat.Coprime 3 (7 * rest4) := by
        have : Nat.Coprime 3 7 := by decide
        have h35 : Nat.Coprime 3 (5 ^ e5) := Nat.Coprime.pow_right e5 (by decide)
        have h31 : Nat.Coprime 3 (q1 ^ e1) := coprime3_pow hq1 (by omega)
        have h32 : Nat.Coprime 3 (q2 ^ e2) := coprime3_pow hq2 (by omega)
        have h33 : Nat.Coprime 3 (q3 ^ e3) := coprime3_pow hq3 (by omega)
        have h34 : Nat.Coprime 3 (q4 ^ e4) := coprime3_pow hq4 (by omega)
        exact this.mul_right ((((h35.mul_right h31).mul_right h32).mul_right h33).mul_right h34)
      have hM4_3 : M4 = 3 * (7 * rest4) := by dsimp only [M4, M3, M2, M1, M0, u5, rest4]; ring
      rw [hM4_3, sum_divisors_mul_coprime hcop3]
      have hs3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by decide
      rw [hs3]
      exact dvd_mul_right 4 _
    have hp4_sum := propsum hpos4
    change S4 + M4 = ∑ d ∈ M4.divisors, d at hp4_sum
    set d := 2 * M4 - ∑ d ∈ M4.divisors, d
    have hd_pos : 0 < d := by omega
    have hd_even : d % 2 = 0 := by
      have : (∑ d ∈ M4.divisors, d) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, by norm_num⟩ h4_sigM4)
      omega
    have hd_ge2 : 2 ≤ d := by omega
    have hn_eq1 : n = M4 * q5 := by dsimp only [n]; rw [he5'_eq, pow_one]
    have hsig_n1 : ∑ d ∈ n.divisors, d = (∑ d ∈ M4.divisors, d) * (q5 + 1) := by
      have hcop5 : Nat.Coprime M4 q5 := ((Nat.Prime.coprime_iff_not_dvd hq5).mpr nd5).symm
      rw [hn_eq1, sum_divisors_mul_coprime hcop5]
      have hsq5 : ∑ d ∈ q5.divisors, d = q5 + 1 := by
        rw [← pow_one q5, sum_divisors_prime_pow_eq_sigmaPE hq5 1]
        simp [sigmaPE, add_comm]
      rw [hsq5]
    have hR_eq : ∑ d ∈ n.divisors, d - 2 * n = M4 + S4 - d * q5 := by
      rw [hsig_n1, hn_eq1]
      have hM4s : ∑ d ∈ M4.divisors, d = M4 + S4 := by omega
      have hd_eq : ∑ d ∈ M4.divisors, d + d = 2 * M4 := by omega
      have h1 : (∑ d ∈ M4.divisors, d) * (q5 + 1) = (∑ d ∈ M4.divisors, d) * q5 + (M4 + S4) := by
        rw [mul_add, mul_one, hM4s]
      have h2 : 2 * (M4 * q5) = (∑ d ∈ M4.divisors, d) * q5 + d * q5 := by
        calc 2 * (M4 * q5) = (2 * M4) * q5 := by ring
          _ = (∑ d ∈ M4.divisors, d + d) * q5 := by rw [← hd_eq]
          _ = (∑ d ∈ M4.divisors, d) * q5 + d * q5 := by ring
      rw [h1, h2, Nat.add_sub_add_left]
    by_cases hq5_mid : q5 ≤ S4 - 36
    · have h3q5 : M4 + 18 ≤ 3 * q5 := by omega
      have hR_ub : ∑ d ∈ n.divisors, d - 2 * n ≤ q5 + S4 - 18 := by
        have h1 : M4 + S4 - d * q5 ≤ M4 + S4 - 2 * q5 :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_right q5 hd_ge2) (M4 + S4)
        rw [hR_eq]; omega
      by_cases hR_low : ∑ d ∈ n.divisors, d - 2 * n ≤ S4 - 18
      · obtain ⟨T, hT, hs⟩ := hcov4 (∑ d ∈ n.divisors, d - 2 * n) (by omega) (by omega)
        exact finish T (hT.trans (prop_mono ⟨q5, hn_eq1⟩ hposn.ne')) hs
      · set t := ∑ d ∈ n.divisors, d - 2 * n - q5
        have ht1 : 18 ≤ t := by omega
        have ht2 : t + 18 ≤ S4 := by omega
        obtain ⟨T, hT, hs⟩ := hcov4 t ht1 ht2
        have hT_n : T ⊆ n.properDivisors := hT.trans (prop_mono ⟨q5, hn_eq1⟩ hposn.ne')
        have hq5_not : q5 ∉ T := by
          intro hmem
          have hmem' := Nat.mem_properDivisors.mp (hT hmem)
          exact nd5 hmem'.1
        have hq5_mem : q5 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors, hn_eq1]
          exact ⟨dvd_mul_left q5 M4, lt_mul_of_one_lt_left (by omega) (by omega)⟩
        refine finish (insert q5 T) (Finset.insert_subset_iff.mpr ⟨hq5_mem, hT_n⟩) ?_
        rw [Finset.sum_insert hq5_not, hs]
        omega
    · -- S4 - 36 < q5
      have hAb1 : 2 * (M4 * q5) < (2 * M4 - d) * (q5 + 1) := by
        have h1 := hAb_n
        rw [hsig_n1, hn_eq1] at h1
        have : ∑ d ∈ M4.divisors, d = 2 * M4 - d := by omega
        rwa [this] at h1
      have hsub : 2 * M4 - d + d = 2 * M4 := by omega
      have hd_q5 : d * (q5 + 1) < 2 * M4 := by
        have h1 : (2 * M4 - d) * (q5 + 1) + d * (q5 + 1) = 2 * (M4 * q5) + 2 * M4 := by
          calc (2 * M4 - d) * (q5 + 1) + d * (q5 + 1) = ((2 * M4 - d) + d) * (q5 + 1) := by ring
            _ = 2 * M4 * (q5 + 1) := by rw [hsub]
            _ = 2 * (M4 * q5) + 2 * M4 := by ring
        linarith
      have h3_q5 : 2 * M4 ≤ 3 * (q5 + 1) := by omega
      have hd_lt3 : d < 3 := by
        have : d * (q5 + 1) < 3 * (q5 + 1) := lt_of_lt_of_le hd_q5 h3_q5
        exact Nat.lt_of_mul_lt_mul_right this
      have hd_eq2 : d = 2 := by omega
      have hS4_eq : S4 = M4 - 2 := by omega
      have hR_ub : ∑ d ∈ n.divisors, d - 2 * n ≤ S4 - 18 := by
        rw [hR_eq, hd_eq2]
        omega
      obtain ⟨T, hT, hs⟩ := hcov4 (∑ d ∈ n.divisors, d - 2 * n) (by omega) (by omega)
      exact finish T (hT.trans (prop_mono ⟨q5, hn_eq1⟩ hposn.ne')) hs

end Erdos470Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro ⟨h53, h59, h61_67⟩ xs ys ⟨hxs, hys, hlen⟩ ⟨hpr, hpw⟩ n hn hW hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7, e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, he5, _⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3 he7
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3'⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨⟨q5, e5'⟩, _ | _⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h53_q1, _, hq1, hq1_odd, he1, h12, _, hq2, hq2_odd, he2, h23, _, hq3, hq3_odd, he3',
    h34, _, hq4, hq4_odd, he4, h45, _, hq5, hq5_odd, he5', _⟩
  by_cases hq1_lt : q1 < 67
  · have hq1_cases : q1 = 53 ∨ q1 = 59 ∨ q1 = 61 := by
      have hodd : q1 % 2 = 1 := Nat.odd_iff.mp hq1_odd
      interval_cases q1 <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | exact absurd hq1 (by decide)
    rcases hq1_cases with rfl | rfl | rfl
    · refine h53 [(3, 1), (5, e5), (7, 1), (53, e1)] [(q2, e2), (q3, e3'), (q4, e4), (q5, e5')]
        ⟨?_, ?_, rfl⟩ ⟨?_, ?_⟩ hn hW hdef
      · refine List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, he5, fun h => absurd h (by decide)⟩
            (List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
              (List.Forall₂.cons ⟨hq1, rfl, he1, fun h => absurd h (by decide)⟩ List.Forall₂.nil)))
      · simp only [List.foldr]
        exact ⟨h12, by omega, hq2, hq2_odd, he2, h23, by omega, hq3, hq3_odd, he3', h34, by omega,
          hq4, hq4_odd, he4, h45, by omega, hq5, hq5_odd, he5', trivial⟩
      · simpa [List.cons_append] using hpr
      · simpa [List.cons_append] using hpw
    · refine h59 [(3, 1), (5, e5), (7, 1), (59, e1)] [(q2, e2), (q3, e3'), (q4, e4), (q5, e5')]
        ⟨?_, ?_, rfl⟩ ⟨?_, ?_⟩ hn hW hdef
      · refine List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, he5, fun h => absurd h (by decide)⟩
            (List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
              (List.Forall₂.cons ⟨hq1, rfl, he1, fun h => absurd h (by decide)⟩ List.Forall₂.nil)))
      · simp only [List.foldr]
        exact ⟨h12, by omega, hq2, hq2_odd, he2, h23, by omega, hq3, hq3_odd, he3', h34, by omega,
          hq4, hq4_odd, he4, h45, by omega, hq5, hq5_odd, he5', trivial⟩
      · simpa [List.cons_append] using hpr
      · simpa [List.cons_append] using hpw
    · by_cases hq2_lt : q2 < 71
      · have hq2_eq : q2 = 67 := by
          have hodd2 : q2 % 2 = 1 := Nat.odd_iff.mp hq2_odd
          interval_cases q2 <;> first | rfl | exact absurd hq2 (by decide)
        subst hq2_eq
        refine h61_67 [(3, 1), (5, e5), (7, 1), (61, e1), (67, e2)] [(q3, e3'), (q4, e4), (q5, e5')]
          ⟨?_, ?_, rfl⟩ ⟨?_, ?_⟩ hn hW hdef
        · refine List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
            (List.Forall₂.cons ⟨by norm_num, rfl, he5, fun h => absurd h (by decide)⟩
              (List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
                (List.Forall₂.cons ⟨hq1, rfl, he1, fun h => absurd h (by decide)⟩
                  (List.Forall₂.cons ⟨hq2, rfl, he2, fun h => absurd h (by decide)⟩ List.Forall₂.nil))))
        · simp only [List.foldr]
          exact ⟨h23, by omega, hq3, hq3_odd, he3', h34, by omega, hq4, hq4_odd, he4, h45,
            by omega, hq5, hq5_odd, he5', trivial⟩
        · simpa [List.cons_append] using hpr
        · simpa [List.cons_append] using hpw
      · have hn_eq : n = 21 * 5 ^ e5 * 61 ^ e1 * q2 ^ e2 * q3 ^ e3' * q4 ^ e4 * q5 ^ e5' := by
          dsimp only [n]
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil]
          ring
        rw [hn_eq] at hn hW hdef
        exact Erdos470Step.core_tail he5 hq1 hq2 hq3 hq4 hq5 (by omega) h12 h23 h34 h45
          hq1_odd hq2_odd hq3_odd hq4_odd hq5_odd he1 he2 he3' he4 he5'
          (Or.inl ⟨rfl, by omega⟩) hn hW hdef
  · have hn_eq : n = 21 * 5 ^ e5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3' * q4 ^ e4 * q5 ^ e5' := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      ring
    rw [hn_eq] at hn hW hdef
    exact Erdos470Step.core_tail he5 hq1 hq2 hq3 hq4 hq5 (by omega) h12 h23 h34 h45
      hq1_odd hq2_odd hq3_odd hq4_odd hq5_odd he1 he2 he3' he4 he5'
      (Or.inr (by omega)) hn hW hdef

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace Erdos470W2C7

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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private def PP (A : ℕ) : Prop :=
  ∀ t, 18 ≤ t → t + 18 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 14, 17]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 7 => [7]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [5, 7]
  | 13 => [1, 5, 7]
  | 15 => [3, 5, 7]
  | 16 => [1, 3, 5, 7]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 14 => 1
  | 17 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 18 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 105 % x = 0 ∧ x < 105 := by decide

private lemma shift_ok : ∀ b, b < 18 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 105 ∣ B) (hB : 105 ≤ B) (hb : b < 18) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 105 ≤ A) (hP0 : 105 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 18 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 18) q
  have hml := Nat.mod_lt (t - 18) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 18 ≤ a ∧ a ≤ 2 * q + 17 ∧
      (b < 18 → bad b = false) ∧ q * b + 18 ≤ t := by
    by_cases hbad : (t - 18) / q < 18 ∧ bad ((t - 18) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 18) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 18) / q) ≤ q * ((t - 18) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 18) / q - shf ((t - 18) / q)) =
          q * ((t - 18) / q) - q * shf ((t - 18) / q) := Nat.mul_sub _ _ _
      exact ⟨18 + (t - 18) % q + q * shf ((t - 18) / q), (t - 18) / q - shf ((t - 18) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨18 + (t - 18) % q, (t - 18) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 18) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 18 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 18 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 105 ≤ A) (hP0 : 105 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

private lemma grow' {A q : ℕ} (hA : 3045 ≤ A) (hP0 : 105 ∣ A) (hP : PP A)
    (hr : 1867 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1867 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1867 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 3045 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1867 * A) = 1867 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step (by omega) hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1867 * (A * q ^ e) = (1867 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma lift_step {A q B Umax : ℕ} (hApos : 0 < A) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hqA : ¬ q ∣ A) (hAB : A ∣ B) (hBpos : 0 < B) (hB : 3045 ≤ B)
    (hPB : PP B) (hrB : 1867 * B ≤ 1000 * ∑ d ∈ B.divisors, d)
    (hσN : ∑ d ∈ (q * B).divisors, d = (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d)
    (hcov : ∀ r, r < q → ∃ U ⊆ A.divisors, ∑ d ∈ U, d ≤ Umax ∧ (∑ d ∈ U, d) % q = r)
    (hlo : q * 18 + Umax + 18 + B ≤ ∑ d ∈ B.divisors, d) :
    PP (q * B) ∧ 1867 * (q * B) ≤ 1000 * ∑ d ∈ (q * B).divisors, d := by
  have hσA_le : ∑ d ∈ A.divisors, d ≤ ∑ d ∈ B.divisors, d :=
    Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hBpos.ne' hAB)
  have hhi : (∑ d ∈ B.divisors, d) + q * B + 36 * q ≤ q * ∑ d ∈ B.divisors, d := by
    have k1 : q * (1867 * B) ≤ q * (1000 * ∑ d ∈ B.divisors, d) := Nat.mul_le_mul_left q hrB
    have k2 : 3 * ∑ d ∈ B.divisors, d ≤ q * ∑ d ∈ B.divisors, d := Nat.mul_le_mul_right _ hq3
    have k3 : q * 3045 ≤ q * B := Nat.mul_le_mul_left q hB
    have e1 : q * (1867 * B) = 1867 * (q * B) := by ring
    have e2 : q * (1000 * ∑ d ∈ B.divisors, d) = 1000 * (q * ∑ d ∈ B.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  have hhalf : ∀ t, 18 ≤ t → 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d →
      ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht ht2
    by_cases hsm : t + 18 + B ≤ ∑ d ∈ B.divisors, d
    · obtain ⟨U, hU, hUs⟩ := hPB t ht hsm
      refine ⟨U, fun x hx => ?_, hUs⟩
      have hx' := Nat.mem_properDivisors.mp (hU hx)
      refine Nat.mem_properDivisors.mpr ⟨dvd_trans hx'.1 (dvd_mul_left B q), ?_⟩
      have hBqB : B ≤ q * B := Nat.le_mul_of_pos_left B hq.pos
      omega
    · obtain ⟨U, hU, hUmax, hUmod⟩ := hcov (t % q) (Nat.mod_lt t hq.pos)
      set u := ∑ d ∈ U, d
      have hu_le : u ≤ t := by omega
      have hdm_t := Nat.div_add_mod t q
      have hdm_u := Nat.div_add_mod u q
      have hdiv_le : u / q ≤ t / q := Nat.div_le_div_right hu_le
      have hmul_le : q * (u / q) ≤ q * (t / q) := Nat.mul_le_mul_left q hdiv_le
      have hsub : q * (t / q - u / q) = q * (t / q) - q * (u / q) := Nat.mul_sub _ _ _
      set v := t / q - u / q
      have hv_eq : u + q * v = t := by omega
      have hv18 : 18 ≤ v := by
        have : q * 18 ≤ q * v := by omega
        exact Nat.le_of_mul_le_mul_left this hq.pos
      have hv_hi : v + 18 + B ≤ ∑ d ∈ B.divisors, d := by
        have : q * (v + 18 + B) ≤ q * ∑ d ∈ B.divisors, d := by
          rw [Nat.mul_add, Nat.mul_add]
          omega
        exact Nat.le_of_mul_le_mul_left this hq.pos
      obtain ⟨V, hV, hVs⟩ := hPB v hv18 hv_hi
      obtain ⟨W, hW, hWs⟩ := combine hApos hq hqA hAB hBpos hU hV
      exact ⟨W, hW, by rw [hWs, hVs]; omega⟩
  have hNpos : 0 < q * B := Nat.mul_pos hq.pos hBpos
  have hsN := sum_div_split hNpos
  rw [hσN] at hsN
  refine ⟨?_, ?_⟩
  · intro t ht htle
    rw [hσN] at htle
    by_cases hh : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d
    · exact hhalf t ht hh
    · obtain ⟨U, hU, hUs⟩ := hhalf
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ B.divisors, d) - q * B - t) (by omega) (by omega)
      refine ⟨(q * B).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega
  · rw [hσN]
    have k1 : q * (1867 * B) ≤ q * (1000 * ∑ d ∈ B.divisors, d) := Nat.mul_le_mul_left q hrB
    have e1 : q * (1867 * B) = 1867 * (q * B) := by ring
    have e2 : q * (1000 * ∑ d ∈ B.divisors, d) = 1000 * (q * ∑ d ∈ B.divisors, d) := by ring
    rw [e1, e2] at k1
    omega

private lemma lift_pow {A q e0 Umax : ℕ} (hApos : 0 < A) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hqA : ¬ q ∣ A) (hB0 : 3045 ≤ A * q ^ e0)
    (hP0 : PP (A * q ^ e0)) (hr0 : 1867 * (A * q ^ e0) ≤ 1000 * ∑ d ∈ (A * q ^ e0).divisors, d)
    (hcov : ∀ r, r < q → ∃ U ⊆ A.divisors, ∑ d ∈ U, d ≤ Umax ∧ (∑ d ∈ U, d) % q = r)
    (hlo0 : 1000 * (q * 18 + Umax + 18) ≤ 867 * 3045) :
    ∀ k, PP (A * q ^ (e0 + k)) ∧ 1867 * (A * q ^ (e0 + k)) ≤ 1000 * ∑ d ∈ (A * q ^ (e0 + k)).divisors, d := by
  intro k
  induction k with
  | zero => simpa using ⟨hP0, hr0⟩
  | succ k ih =>
    have hpow_le : q ^ e0 ≤ q ^ (e0 + k) := Nat.pow_le_pow_right hq.pos (Nat.le_add_right e0 k)
    have hB : 3045 ≤ A * q ^ (e0 + k) := le_trans hB0 (Nat.mul_le_mul_left A hpow_le)
    have hBpos : 0 < A * q ^ (e0 + k) := by omega
    have hN : A * q ^ (e0 + (k + 1)) = q * (A * q ^ (e0 + k)) := by
      rw [show e0 + (k + 1) = (e0 + k) + 1 by omega, pow_succ]; ring
    have hσN : ∑ d ∈ (q * (A * q ^ (e0 + k))).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ (e0 + k)).divisors, d := by
      rw [← hN, show e0 + (k + 1) = (e0 + k) + 1 by omega,
        sig_mul_pow hq hqA ((e0 + k) + 1), sigmaPE_succ_eq, sig_mul_pow hq hqA (e0 + k)]
      ring
    have hloB : q * 18 + Umax + 18 + A * q ^ (e0 + k) ≤ ∑ d ∈ (A * q ^ (e0 + k)).divisors, d := by
      have := ih.2; omega
    rw [hN]
    exact lift_step hApos hq hq3 hqA (dvd_mul_right A _) hBpos hB ih.1 ih.2 hσN hcov hloB

private lemma cov_of_iv {C A q a b : ℕ} (hCpos : 0 < C) (hApos : 0 < A) (hCA : C ∣ A)
    (hq : 0 < q) (hv : ValidIvs C.properDivisors [(a, b)]) (hab : a + q ≤ b + 1) :
    ∀ r, r < q → ∃ U ⊆ A.divisors, ∑ d ∈ U, d ≤ a + q - 1 ∧ (∑ d ∈ U, d) % q = r := by
  intro r hr
  have hdm := Nat.div_add_mod a q
  have hml := Nat.mod_lt a hq
  have hsubC : C.properDivisors ⊆ A.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_properDivisors.mp hx).1 hCA, hApos.ne'⟩
  by_cases hle : a % q ≤ r
  · set u := q * (a / q) + r
    have hu1 : a ≤ u := by omega
    have hu2 : u ≤ a + q - 1 := by omega
    have humod : u % q = r := by
      change (q * (a / q) + r) % q = r
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    obtain ⟨U, hU, hUs⟩ := hv (a, b) (List.mem_singleton_self _) u hu1 (by omega)
    exact ⟨U, hU.trans hsubC, by omega, by rwa [hUs]⟩
  · set u := q * (a / q + 1) + r
    have hmul : q * (a / q + 1) = q * (a / q) + q := by ring
    have hu1 : a ≤ u := by omega
    have hu2 : u ≤ a + q - 1 := by omega
    have humod : u % q = r := by
      change (q * (a / q + 1) + r) % q = r
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    obtain ⟨U, hU, hUs⟩ := hv (a, b) (List.mem_singleton_self _) u hu1 (by omega)
    exact ⟨U, hU.trans hsubC, by omega, by rwa [hUs]⟩

private def res7 : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1, 3, 5]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | _ => []

private lemma res7_ok : ∀ r, r < 7 →
    (res7 r).sum ≤ 9 ∧ (res7 r).sum % 7 = r ∧ (res7 r).Nodup ∧ ∀ x ∈ res7 r, 15 % x = 0 := by decide

private lemma cov7 {A : ℕ} (hApos : 0 < A) (h15 : 15 ∣ A) :
    ∀ r, r < 7 → ∃ U ⊆ A.divisors, ∑ d ∈ U, d ≤ 9 ∧ (∑ d ∈ U, d) % 7 = r := by
  intro r hr
  obtain ⟨hle, hmod, hnd, hx⟩ := res7_ok r hr
  refine ⟨(res7 r).toFinset, ?_, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx') h15, hApos.ne'⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hle
  · rw [List.sum_toFinset _ hnd]; simpa using hmod

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 37 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 37 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

private lemma finish {A r e : ℕ} (hA : 3045 ≤ A) (hP0 : 105 ∣ A) (hP : PP A)
    (hr0 : 1867 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
    (hg1 : 6 ∣ ∑ d ∈ A.divisors, d) (hg2 : 6 ∣ 2 * A)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : 6 ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : 6 ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : 6 ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : 6 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * 6 ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 35 + A ≤ ∑ d ∈ A.divisors, d := by
    by_cases hr41 : r ≤ 41 <;> omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 105 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 105 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad (by decide : holesOK 6 = true) gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def ivOK (P a b : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  containedB [(a, b)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))

private lemma validIvs_of_ivOK {P a b : ℕ} {fs : List (ℕ × ℕ)} (hok : ivOK P a b fs = true) :
    ValidIvs P.properDivisors [(a, b)] := by
  unfold ivOK at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  exact validIvs_contained hv hc

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 36) ||
    containedB [(18, S - P - 18)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1867 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1867 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private def minTail : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, lo => lo * minTail k (lo + 2)

private def abDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, lo => (lo - 1) * abDen k (lo + 2)

private lemma abDen_pos : ∀ k lo, 2 ≤ lo → 0 < abDen k lo
  | 0, _, _ => by simp [abDen]
  | k + 1, lo, hlo => Nat.mul_pos (by omega) (abDen_pos k (lo + 2) (by omega))

private lemma minTail_pos : ∀ k lo, 1 ≤ lo → 0 < minTail k lo
  | 0, _, _ => by simp [minTail]
  | k + 1, lo, hlo => Nat.mul_pos (by omega) (minTail_pos k (lo + 2) (by omega))

private def prodPow (qs : List (ℕ × ℕ)) : ℕ :=
  (qs.map fun x => x.1 ^ x.2).prod

private def prodSig (qs : List (ℕ × ℕ)) : ℕ :=
  (qs.map fun x => sigmaPE x.1 x.2).prod

private def QChain : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | lo, (q, f) :: rest => lo ≤ q ∧ q.Prime ∧ 0 < f ∧ QChain (q + 2) rest

private lemma qchain_mono {lo1 lo2 : ℕ} {qs : List (ℕ × ℕ)} (hle : lo1 ≤ lo2) (h : QChain lo2 qs) :
    QChain lo1 qs := by
  cases qs with
  | nil => trivial
  | cons hd tl =>
    rcases hd with ⟨q, f⟩
    exact ⟨le_trans hle h.1, h.2⟩

private lemma prodPow_pos : ∀ {lo : ℕ} {qs : List (ℕ × ℕ)}, QChain lo qs → 0 < prodPow qs
  | _, [], _ => by simp [prodPow]
  | _, (q, f) :: rest, h => by
    simp only [prodPow, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos h.2.1.pos f) (prodPow_pos h.2.2.2)

private lemma prodSig_ab_le : ∀ {lo : ℕ} {qs : List (ℕ × ℕ)},
    2 ≤ lo → QChain lo qs → prodSig qs * abDen qs.length lo ≤ prodPow qs * minTail qs.length lo
  | _, [], _, _ => by simp [prodSig, abDen, prodPow, minTail]
  | lo, (q, f) :: rest, hlo, h => by
    simp only [List.length_cons, prodSig, abDen, prodPow, minTail, List.map_cons, List.prod_cons]
    have h1 : sigmaPE q f * (lo - 1) ≤ q ^ f * lo :=
      le_of_lt (sigmaPE_mul_sub_lt_of_le hlo h.1 f)
    have h2 := prodSig_ab_le (lo := lo + 2) (by omega) (qchain_mono (by have := h.1; omega) h.2.2.2)
    have hm := Nat.mul_le_mul h1 h2
    calc sigmaPE q f * prodSig rest * ((lo - 1) * abDen rest.length (lo + 2))
        = (sigmaPE q f * (lo - 1)) * (prodSig rest * abDen rest.length (lo + 2)) := by ring
      _ ≤ (q ^ f * lo) * (prodPow rest * minTail rest.length (lo + 2)) := hm
      _ = q ^ f * prodPow rest * (lo * minTail rest.length (lo + 2)) := by ring

private lemma prodSig_ab_lt {lo q f : ℕ} {rest : List (ℕ × ℕ)} (hlo : 2 ≤ lo)
    (h : QChain lo ((q, f) :: rest)) :
    prodSig ((q, f) :: rest) * abDen ((q, f) :: rest).length lo <
      prodPow ((q, f) :: rest) * minTail ((q, f) :: rest).length lo := by
  simp only [List.length_cons, prodSig, abDen, prodPow, minTail, List.map_cons, List.prod_cons]
  have h1 : sigmaPE q f * (lo - 1) < q ^ f * lo :=
    sigmaPE_mul_sub_lt_of_le hlo h.1 f
  have h2 := prodSig_ab_le (lo := lo + 2) (by omega) (qchain_mono (by have := h.1; omega) h.2.2.2)
  have hpos : 0 < prodPow rest * minTail rest.length (lo + 2) :=
    Nat.mul_pos (prodPow_pos h.2.2.2) (minTail_pos rest.length (lo + 2) (by omega))
  have hm : (sigmaPE q f * (lo - 1)) * (prodSig rest * abDen rest.length (lo + 2)) <
      (q ^ f * lo) * (prodPow rest * minTail rest.length (lo + 2)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) (Nat.mul_lt_mul_of_pos_right h1 hpos)
  calc sigmaPE q f * prodSig rest * ((lo - 1) * abDen rest.length (lo + 2))
      = (sigmaPE q f * (lo - 1)) * (prodSig rest * abDen rest.length (lo + 2)) := by ring
    _ < (q ^ f * lo) * (prodPow rest * minTail rest.length (lo + 2)) := hm
    _ = q ^ f * prodPow rest * (lo * minTail rest.length (lo + 2)) := by ring

private lemma ab_bound_contra {A S num den lo q f : ℕ} {rest : List (ℕ × ℕ)}
    (len : ℕ) (hlen : ((q, f) :: rest).length = len)
    (hlo : 2 ≤ lo) (hden_p : 0 < den)
    (hch : QChain lo ((q, f) :: rest))
    (hrat : den * S ≤ num * A)
    (hab : 2 * (A * prodPow ((q, f) :: rest)) < S * prodSig ((q, f) :: rest))
    (hcut : num * minTail len lo ≤ 2 * den * abDen len lo) :
    False := by
  subst hlen
  have hlt_ab := prodSig_ab_lt hlo hch
  have hda := abDen_pos ((q, f) :: rest).length lo hlo
  have h1 : (2 * den * abDen ((q, f) :: rest).length lo) * (A * prodPow ((q, f) :: rest)) <
      (den * S) * (prodSig ((q, f) :: rest) * abDen ((q, f) :: rest).length lo) := by
    have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hab hden_p) hda
    calc (2 * den * abDen ((q, f) :: rest).length lo) * (A * prodPow ((q, f) :: rest))
        = den * (2 * (A * prodPow ((q, f) :: rest))) * abDen ((q, f) :: rest).length lo := by ring
      _ < den * (S * prodSig ((q, f) :: rest)) * abDen ((q, f) :: rest).length lo := this
      _ = (den * S) * (prodSig ((q, f) :: rest) * abDen ((q, f) :: rest).length lo) := by ring
  have h2 : (den * S) * (prodSig ((q, f) :: rest) * abDen ((q, f) :: rest).length lo) ≤
      (num * A) * (prodPow ((q, f) :: rest) * minTail ((q, f) :: rest).length lo) :=
    Nat.mul_le_mul hrat (le_of_lt hlt_ab)
  have h3 : (num * A) * (prodPow ((q, f) :: rest) * minTail ((q, f) :: rest).length lo) ≤
      (2 * den * abDen ((q, f) :: rest).length lo) * (A * prodPow ((q, f) :: rest)) := by
    have := Nat.mul_le_mul_right (A * prodPow ((q, f) :: rest)) hcut
    calc (num * A) * (prodPow ((q, f) :: rest) * minTail ((q, f) :: rest).length lo)
        = (num * minTail ((q, f) :: rest).length lo) * (A * prodPow ((q, f) :: rest)) := by ring
      _ ≤ (2 * den * abDen ((q, f) :: rest).length lo) * (A * prodPow ((q, f) :: rest)) := this
  omega

private def IV105 : PLift (ivOK 105 18 69 [(3, 1), (5, 1), (7, 1)] = true) := ⟨by decide +kernel⟩
private def IV735 : PLift (ivOK 735 123 510 [(3, 1), (5, 1), (7, 2)] = true) := ⟨by decide +kernel⟩
private def IV3885 : PLift (ivOK 3885 108 3303 [(3, 1), (5, 1), (7, 1), (37, 1)] = true) := ⟨by decide +kernel⟩

private def B1OK : PLift (([29, 31, 41, 43, 47] : List ℕ).all (fun q =>
    baseOK (105 * q) (192 * (q + 1)) [(3, 1), (5, 1), (7, 1), (q, 1)]) = true) := ⟨by decide +kernel⟩

private def B37OK : PLift (([41, 43, 47, 53, 59, 61] : List ℕ).all (fun q =>
    baseOK (105 * 37 * q) (192 * 38 * (q + 1)) [(3, 1), (5, 1), (7, 1), (37, 1), (q, 1)]) = true) := ⟨by decide +kernel⟩

private def B2OK : PLift (([29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ).all (fun q =>
    baseOK (735 * q) (1368 * (q + 1)) [(3, 1), (5, 1), (7, 2), (q, 1)]) = true) := ⟨by decide +kernel⟩

private lemma sig_15_7 (b : ℕ) : ∑ d ∈ (15 * 7 ^ b).divisors, d = 24 * sigmaPE 7 b := by
  have h15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by decide
  rw [sig_mul_pow (A := 15) (q := 7) (by norm_num) (by decide) b, h15]

private lemma ndvd_15_7 {b q : ℕ} (hq : q.Prime) (h : 7 < q) : ¬ q ∣ 15 * 7 ^ b := by
  have h15 : ¬ q ∣ 15 := by
    intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    rcases (Nat.Prime.dvd_mul hq).mp (show q ∣ 3 * 5 by simpa using hd) with h3 | h5
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  exact ndvd_mul2 hq h15 (ndvd_pow hq (by norm_num) (by omega))

private lemma prime_mem_list_51 {q : ℕ} (hq : q.Prime) (h1 : 29 ≤ q) (h2 : q ≤ 51) :
    q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by
  have hnot : ∀ n ∈ ([30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51] : List ℕ),
      ¬ n.Prime := by decide
  interval_cases q
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | exact absurd hq (hnot _ (by simp))

private lemma prime_mem_list_69 {q : ℕ} (hq : q.Prime) (h1 : 29 ≤ q) (h2 : q ≤ 69) :
    q ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by
  have hnot : ∀ n ∈ ([30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51,
      52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69] : List ℕ), ¬ n.Prime := by decide
  interval_cases q
  all_goals first | (simp; done) | exact absurd hq (hnot _ (by simp))

private lemma prime_mem_list_37_61 {q : ℕ} (hq : q.Prime) (h1 : 39 ≤ q) (h2 : q ≤ 61) :
    q ∈ ([41, 43, 47, 53, 59, 61] : List ℕ) := by
  have hnot : ∀ n ∈ ([39, 40, 42, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60] : List ℕ),
      ¬ n.Prime := by decide
  interval_cases q
  all_goals first | (simp; done) | exact absurd hq (hnot _ (by simp))

private lemma succ_mul_le {a b : ℕ} (h : a ≤ b) : (b + 1) * a ≤ (a + 1) * b := by
  nlinarith

private lemma get_G2_b1 {q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (ho1 : q1 % 2 = 1) (ho2 : q2 % 2 = 1)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hq2_le : q2 ≤ 120)
    (habN : 2 * (105 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
      192 * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5) :
    PP (105 * q1 ^ f1 * q2 ^ f2) ∧ 1867 * (105 * q1 ^ f1 * q2 ^ f2) ≤ 1000 * ∑ d ∈ (105 * q1 ^ f1 * q2 ^ f2).divisors, d := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have l2 : 31 ≤ q2 := by omega
  have h105_1 : 105 ∣ 105 * q1 ^ f1 := dvd_mul_right 105 _
  have hA1_le : 3045 ≤ 105 * q1 ^ f1 := by omega
  have nd1 : ¬ q1 ∣ 105 := by rw [show (105 : ℕ) = 15 * 7 ^ 1 by norm_num]; exact ndvd_15_7 hp1 (by omega)
  have nd2 : ¬ q2 ∣ 105 * q1 ^ f1 := by
    rw [show (105 : ℕ) = 15 * 7 ^ 1 by norm_num]
    exact ndvd_mul2 hp2 (ndvd_15_7 hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have hq1_51 : q1 ≤ 51 := by
    by_contra hgt
    have hch : QChain 53 [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
      simp only [QChain]; exact ⟨by omega, hp1, hf1, hc2, hp2, hf2, hc3, hp3, hf3, hc4, hp4, hf4, hc5, hp5, hf5, trivial⟩
    have hrat_b1 : 35 * 192 ≤ 64 * 105 := by decide
    have hab1 : 2 * (105 * prodPow [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)]) <
        192 * prodSig [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
      simp only [prodPow, prodSig, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      calc 2 * (105 * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * (q4 ^ f4 * (q5 ^ f5 * 1))))))
          = 2 * (105 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
        _ < 192 * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := habN
        _ = 192 * (sigmaPE q1 f1 * (sigmaPE q2 f2 * (sigmaPE q3 f3 * (sigmaPE q4 f4 * (sigmaPE q5 f5 * 1))))) := by ring
    exact ab_bound_contra 5 rfl (by norm_num) (by norm_num) hch hrat_b1 hab1 (by decide +kernel)
  by_cases hq37 : q1 = 37
  · subst hq37
    have hq2_61 : q2 ≤ 61 := by
      by_contra hgt
      have hch : QChain 63 [(q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
        simp only [QChain]; exact ⟨by omega, hp2, hf2, hc3, hp3, hf3, hc4, hp4, hf4, hc5, hp5, hf5, trivial⟩
      have hrat37 : 315 * (192 * sigmaPE 37 f1) ≤ 592 * (105 * 37 ^ f1) := by
        have h37 : sigmaPE 37 f1 * 36 < 37 ^ f1 * 37 :=
          sigmaPE_mul_sub_lt_of_le (p := 37) (b := 37) (by norm_num) le_rfl f1
        omega
      have hab2 : 2 * ((105 * 37 ^ f1) * prodPow [(q2, f2), (q3, f3), (q4, f4), (q5, f5)]) <
          (192 * sigmaPE 37 f1) * prodSig [(q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
        simp only [prodPow, prodSig, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        calc 2 * (105 * 37 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * (q4 ^ f4 * (q5 ^ f5 * 1)))))
            = 2 * (105 * 37 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
          _ < 192 * sigmaPE 37 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := habN
          _ = 192 * sigmaPE 37 f1 * (sigmaPE q2 f2 * (sigmaPE q3 f3 * (sigmaPE q4 f4 * (sigmaPE q5 f5 * 1)))) := by ring
      exact ab_bound_contra 4 rfl (by norm_num) (by norm_num) hch hrat37 hab2 (by decide +kernel)
    have hq2_mem : q2 ∈ ([41, 43, 47, 53, 59, 61] : List ℕ) :=
      prime_mem_list_37_61 hp2 (by omega) hq2_61
    have hbok := List.all_eq_true.mp B37OK.down q2 hq2_mem
    have hsig_base : ∑ d ∈ (105 * 37 * q2).divisors, d = 192 * 38 * (q2 + 1) := by
      have h105s : ∑ d ∈ (105 : ℕ).divisors, d = 192 := by decide
      have h37nd : ¬ 37 ∣ 105 := by decide
      have hq2nd : ¬ q2 ∣ 105 * 37 := by
        rw [show (105 : ℕ) = 15 * 7 ^ 1 by norm_num]
        exact ndvd_mul2 hp2 (ndvd_15_7 hp2 (by omega)) (by rw [show (37 : ℕ) = 37 ^ 1 by ring]; exact ndvd_pow hp2 (by norm_num) (by omega))
      rw [show (105 * 37 * q2 : ℕ) = (105 * 37) * q2 ^ 1 by ring, sig_mul_pow hp2 hq2nd 1,
        show (105 * 37 : ℕ) = 105 * 37 ^ 1 by ring, sig_mul_pow (by norm_num) h37nd 1, h105s]
      simp [sigmaPE]; ring
    have hB0_pp := pp_of_baseOK hsig_base hbok
    have hbase_eq : (105 * q2) * 37 ^ 1 = 105 * 37 * q2 := by ring
    rw [← hbase_eq] at hB0_pp
    have hnd37 : ¬ 37 ∣ 105 * q2 :=
      ndvd_mul2 (by norm_num) (by decide) (by rw [show q2 = q2 ^ 1 by ring]; exact ndvd_pow (by norm_num) hp2 (by omega))
    have hcov37 := cov_of_iv (by norm_num) (Nat.mul_pos (by norm_num) hp2.pos) (dvd_mul_right 105 q2)
      (by norm_num : 0 < 37) (validIvs_of_ivOK IV105.down) (by norm_num : 18 + 37 ≤ 69 + 1)
    have hL1 := lift_pow (Nat.mul_pos (by norm_num) hp2.pos) (by norm_num) (by norm_num) hnd37
      (by rw [pow_one]; omega) hB0_pp.1 hB0_pp.2 hcov37 (by norm_num) (f1 - 1)
    rw [show 1 + (f1 - 1) = f1 by omega, show (105 * q2) * 37 ^ f1 = (105 * 37 ^ f1) * q2 ^ 1 by ring] at hL1
    have h3885_dvd : 3885 ∣ 105 * 37 ^ f1 := by
      rw [show (3885 : ℕ) = 105 * 37 ^ 1 by norm_num]
      exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow 37 hf1)
    have hcov_q2 := cov_of_iv (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) f1))
      h3885_dvd hp2.pos (validIvs_of_ivOK IV3885.down) (by omega : 108 + q2 ≤ 3303 + 1)
    have hL2 := lift_pow (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) f1)) hp2 (by omega) nd2
      (by rw [pow_one]; exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 105 (Nat.le_self_pow hf1.ne' 37)) l2))
      hL1.1 hL1.2 hcov_q2 (by omega) (f2 - 1)
    rw [show 1 + (f2 - 1) = f2 by omega] at hL2
    exact hL2
  · have hq1_mem : q1 ∈ ([29, 31, 41, 43, 47] : List ℕ) := by
      rcases prime_mem_list_51 hp1 l1 hq1_51 with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl hq37
      · simp
      · simp
      · simp
    have hbok := List.all_eq_true.mp B1OK.down q1 hq1_mem
    have hsig_base : ∑ d ∈ (105 * q1).divisors, d = 192 * (q1 + 1) := by
      have h105s : ∑ d ∈ (105 : ℕ).divisors, d = 192 := by decide
      rw [show (105 * q1 : ℕ) = 105 * q1 ^ 1 by ring, sig_mul_pow hp1 nd1 1, h105s]
      simp [sigmaPE]; ring
    have hB0_pp := pp_of_baseOK hsig_base hbok
    rw [show (105 * q1 : ℕ) = 105 * q1 ^ 1 by ring] at hB0_pp
    have hcov_q1 := cov_of_iv (by norm_num) (by norm_num) (dvd_refl 105)
      hp1.pos (validIvs_of_ivOK IV105.down) (by omega : 18 + q1 ≤ 69 + 1)
    have hL1 := lift_pow (by norm_num) hp1 (by omega) nd1
      (by rw [pow_one]; omega) hB0_pp.1 hB0_pp.2 hcov_q1 (by omega) (f1 - 1)
    rw [show 1 + (f1 - 1) = f1 by omega] at hL1
    exact grow' hA1_le h105_1 hL1.1 hL1.2 hp2 nd2 (by omega) (by have := hL1.2; omega) f2

private lemma get_G2_b2 {b q1 q2 f1 f2 : ℕ} (hb2 : 2 ≤ b)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2)
    (hf1 : 0 < f1) (hq1_le : q1 ≤ 69) (hq2_le : q2 ≤ 120) :
    PP (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) ∧
      1867 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) ≤ 1000 * ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2).divisors, d := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have h105_0 : 105 ∣ 15 * 7 ^ b := by
    rw [show (105 : ℕ) = 15 * 7 ^ 1 by norm_num]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 (by omega))
  have h105_1 : 105 ∣ 15 * 7 ^ b * q1 ^ f1 := Dvd.dvd.mul_right h105_0 _
  have hA0_le : 105 ≤ 15 * 7 ^ b := by
    calc (105 : ℕ) = 15 * 7 ^ 1 := by norm_num
      _ ≤ 15 * 7 ^ b := by gcongr <;> omega
  have hA1_le : 3045 ≤ 15 * 7 ^ b * q1 ^ f1 := by
    have := Nat.mul_le_mul hA0_le (show 29 ≤ q1 ^ f1 by omega); omega
  have nd2 : ¬ q2 ∣ 15 * 7 ^ b * q1 ^ f1 :=
    ndvd_mul2 hp2 (ndvd_15_7 hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have hq1_mem : q1 ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) :=
    prime_mem_list_69 hp1 l1 hq1_le
  have hbok := List.all_eq_true.mp B2OK.down q1 hq1_mem
  have hndq1 : ¬ q1 ∣ 735 := by
    rw [show (735 : ℕ) = 15 * 7 ^ 2 by norm_num]; exact ndvd_15_7 hp1 (by omega)
  have hsig_base : ∑ d ∈ (735 * q1).divisors, d = 1368 * (q1 + 1) := by
    have h735s : ∑ d ∈ (735 : ℕ).divisors, d = 1368 := by
      rw [show (735 : ℕ) = 15 * 7 ^ 2 by norm_num, sig_15_7 2]; decide
    rw [show (735 * q1 : ℕ) = 735 * q1 ^ 1 by ring, sig_mul_pow hp1 hndq1 1, h735s]
    simp [sigmaPE]; ring
  have hB0_pp := pp_of_baseOK hsig_base hbok
  rw [show (735 * q1 : ℕ) = 735 * q1 ^ 1 by ring] at hB0_pp
  have hcov_q1 := cov_of_iv (by norm_num) (by norm_num) (dvd_refl 735)
    hp1.pos (validIvs_of_ivOK IV735.down) (by omega : 123 + q1 ≤ 510 + 1)
  have hL1 := lift_pow (by norm_num) hp1 (by omega) hndq1
    (by rw [pow_one]; omega) hB0_pp.1 hB0_pp.2 hcov_q1 (by omega) (f1 - 1)
  rw [show 1 + (f1 - 1) = f1 by omega, show 735 * q1 ^ f1 = (15 * q1 ^ f1) * 7 ^ 2 by ring] at hL1
  have hnd7 : ¬ 7 ∣ 15 * q1 ^ f1 :=
    ndvd_mul2 (by norm_num) (by decide) (ndvd_pow (by norm_num) hp1 (by omega))
  have hcov_7 := cov7 (Nat.mul_pos (by norm_num) (pow_pos hp1.pos f1)) (dvd_mul_right 15 _)
  have hL2 := lift_pow (Nat.mul_pos (by norm_num) (pow_pos hp1.pos f1)) (by norm_num) (by norm_num) hnd7
    (by rw [show (7 : ℕ) ^ 2 = 49 by norm_num]; omega) hL1.1 hL1.2 hcov_7 (by norm_num) (b - 2)
  rw [show 2 + (b - 2) = b by omega, show (15 * q1 ^ f1) * 7 ^ b = 15 * 7 ^ b * q1 ^ f1 by ring] at hL2
  exact grow' hA1_le h105_1 hL2.1 hL2.2 hp2 nd2 (by omega) (by have := hL2.2; omega) f2

private lemma get_hq4_small {q1 q2 q3 q4 q5 f4 f5 : ℕ}
    (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc5 : q4 + 2 ≤ q5)
    (ho1 : q1 % 2 = 1) (ho2 : q2 % 2 = 1) (ho3 : q3 % 2 = 1) (hq3_37 : 37 ≤ q3)
    (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hA3_def : 192 * (q1 + 1) * (q2 + 1) * (q3 + 1) < 2 * (105 * q1 * q2 * q3))
    (habN : 2 * (105 * q1 * q2 * q3 * q4 ^ f4 * q5 ^ f5) <
      192 * (q1 + 1) * (q2 + 1) * (q3 + 1) * sigmaPE q4 f4 * sigmaPE q5 f5) :
    q4 ≤ 2106 := by
  have hstep_rat : ∀ a1 a2 a3 : ℕ, 0 < a1 → 0 < a2 → 0 < a3 →
      a1 ≤ q1 → a2 ≤ q2 → a3 ≤ q3 →
      10000 * 192 * (a1 + 1) * (a2 + 1) * (a3 + 1) ≤ 19981 * 105 * a1 * a2 * a3 →
      10000 * (192 * (q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 19981 * (105 * q1 * q2 * q3) := by
    intro a1 a2 a3 ha1 ha2 ha3 h1 h2 h3 hnum
    have m1 := succ_mul_le h1
    have m2 := succ_mul_le h2
    have m3 := succ_mul_le h3
    have hm : ((q1 + 1) * (q2 + 1) * (q3 + 1)) * (a1 * a2 * a3) ≤
        ((a1 + 1) * (a2 + 1) * (a3 + 1)) * (q1 * q2 * q3) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3
      calc ((q1 + 1) * (q2 + 1) * (q3 + 1)) * (a1 * a2 * a3)
          = ((q1 + 1) * a1) * ((q2 + 1) * a2) * ((q3 + 1) * a3) := by ring
        _ ≤ ((a1 + 1) * q1) * ((a2 + 1) * q2) * ((a3 + 1) * q3) := this
        _ = ((a1 + 1) * (a2 + 1) * (a3 + 1)) * (q1 * q2 * q3) := by ring
    have hpos : 0 < a1 * a2 * a3 := Nat.mul_pos (Nat.mul_pos ha1 ha2) ha3
    have htot : (10000 * (192 * (q1 + 1) * (q2 + 1) * (q3 + 1))) * (a1 * a2 * a3) ≤
        (19981 * (105 * q1 * q2 * q3)) * (a1 * a2 * a3) := by
      calc (10000 * (192 * (q1 + 1) * (q2 + 1) * (q3 + 1))) * (a1 * a2 * a3)
          = 10000 * 192 * (((q1 + 1) * (q2 + 1) * (q3 + 1)) * (a1 * a2 * a3)) := by ring
        _ ≤ 10000 * 192 * (((a1 + 1) * (a2 + 1) * (a3 + 1)) * (q1 * q2 * q3)) := Nat.mul_le_mul_left _ hm
        _ = (10000 * 192 * (a1 + 1) * (a2 + 1) * (a3 + 1)) * (q1 * q2 * q3) := by ring
        _ ≤ (19981 * 105 * a1 * a2 * a3) * (q1 * q2 * q3) := Nat.mul_le_mul_right _ hnum
        _ = (19981 * (105 * q1 * q2 * q3)) * (a1 * a2 * a3) := by ring
    exact Nat.le_of_mul_le_mul_right htot hpos
  have h33 : ¬ (33 : ℕ).Prime := by decide
  have h35 : ¬ (35 : ℕ).Prime := by decide
  have h39 : ¬ (39 : ℕ).Prime := by decide
  have hrat3 : 10000 * (192 * (q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ 19981 * (105 * q1 * q2 * q3) := by
    by_cases hq1_29 : q1 = 29
    · by_cases hq2_31 : q2 = 31
      · by_cases hq3_43 : 43 ≤ q3
        · exact hstep_rat 29 31 43 (by norm_num) (by norm_num) (by norm_num)
            (by omega) (by omega) hq3_43 (by norm_num)
        · exfalso
          have : q3 = 37 ∨ q3 = 39 ∨ q3 = 41 := by omega
          rcases this with rfl | rfl | rfl
          · rw [hq1_29, hq2_31] at hA3_def; norm_num at hA3_def
          · exact h39 hp3
          · rw [hq1_29, hq2_31] at hA3_def; norm_num at hA3_def
      · have hq2_37 : 37 ≤ q2 := by
          by_contra hc
          have : q2 = 33 ∨ q2 = 35 := by omega
          rcases this with rfl | rfl
          · exact h33 hp2
          · exact h35 hp2
        exact hstep_rat 29 37 39 (by norm_num) (by norm_num) (by norm_num)
          (by omega) hq2_37 (by omega) (by norm_num)
    · have hq1_31 : 31 ≤ q1 := by omega
      have hq2_37 : 37 ≤ q2 := by
        by_contra hc
        have : q2 = 33 ∨ q2 = 35 := by omega
        rcases this with rfl | rfl
        · exact h33 hp2
        · exact h35 hp2
      exact hstep_rat 31 37 39 (by norm_num) (by norm_num) (by norm_num)
        hq1_31 hq2_37 (by omega) (by norm_num)
  by_contra hgt
  have hch : QChain 2107 [(q4, f4), (q5, f5)] := by
    simp only [QChain]; exact ⟨by omega, hp4, hf4, hc5, hp5, hf5, trivial⟩
  have hab4 : 2 * ((105 * q1 * q2 * q3) * prodPow [(q4, f4), (q5, f5)]) <
      (192 * (q1 + 1) * (q2 + 1) * (q3 + 1)) * prodSig [(q4, f4), (q5, f5)] := by
    simp only [prodPow, prodSig, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    calc 2 * (105 * q1 * q2 * q3 * (q4 ^ f4 * (q5 ^ f5 * 1)))
        = 2 * (105 * q1 * q2 * q3 * q4 ^ f4 * q5 ^ f5) := by ring
      _ < 192 * (q1 + 1) * (q2 + 1) * (q3 + 1) * sigmaPE q4 f4 * sigmaPE q5 f5 := habN
      _ = 192 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (sigmaPE q4 f4 * (sigmaPE q5 f5 * 1)) := by ring
  exact ab_bound_contra 2 rfl (by norm_num) (by norm_num) hch hrat3 hab4 (by decide +kernel)

private lemma get_q_bounds {b q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ}
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (ho1 : q1 % 2 = 1)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (habN : 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5) :
    q1 ≤ 69 ∧ q2 ≤ 120 ∧ q3 ≤ 2704 := by
  have l2 : 31 ≤ q2 := by omega
  have hrat0 : 15 * (24 * sigmaPE 7 b) ≤ 28 * (15 * 7 ^ b) := by
    have h7 : sigmaPE 7 b * 6 < 7 * 7 ^ b := sigmaPE_mul_sub_lt (by norm_num) b
    omega
  have hrat1 : 15 * ((24 * sigmaPE 7 b) * sigmaPE q1 f1) ≤ 29 * (15 * 7 ^ b * q1 ^ f1) := by
    have hq1 : sigmaPE q1 f1 * 28 < q1 ^ f1 * 29 := sigmaPE_mul_sub_lt_of_le (by norm_num) l1 f1
    have hmul := Nat.mul_le_mul hrat0 (le_of_lt hq1)
    have h28 : 28 * (15 * ((24 * sigmaPE 7 b) * sigmaPE q1 f1)) ≤ 28 * (29 * (15 * 7 ^ b * q1 ^ f1)) := by
      calc 28 * (15 * ((24 * sigmaPE 7 b) * sigmaPE q1 f1))
          = (15 * (24 * sigmaPE 7 b)) * (sigmaPE q1 f1 * 28) := by ring
        _ ≤ (28 * (15 * 7 ^ b)) * (q1 ^ f1 * 29) := hmul
        _ = 28 * (29 * (15 * 7 ^ b * q1 ^ f1)) := by ring
    exact Nat.le_of_mul_le_mul_left h28 (by norm_num)
  have hrat2 : 450 * (((24 * sigmaPE 7 b) * sigmaPE q1 f1) * sigmaPE q2 f2) ≤ 899 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) := by
    have hq2 : sigmaPE q2 f2 * 30 < q2 ^ f2 * 31 := sigmaPE_mul_sub_lt_of_le (by norm_num) l2 f2
    have hmul := Nat.mul_le_mul hrat1 (le_of_lt hq2)
    calc 450 * (((24 * sigmaPE 7 b) * sigmaPE q1 f1) * sigmaPE q2 f2)
        = (15 * ((24 * sigmaPE 7 b) * sigmaPE q1 f1)) * (sigmaPE q2 f2 * 30) := by ring
      _ ≤ (29 * (15 * 7 ^ b * q1 ^ f1)) * (q2 ^ f2 * 31) := hmul
      _ = 899 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) := by ring
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    have hch : QChain 71 [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
      simp only [QChain]; exact ⟨by omega, hp1, hf1, hc2, hp2, hf2, hc3, hp3, hf3, hc4, hp4, hf4, hc5, hp5, hf5, trivial⟩
    have hab1 : 2 * ((15 * 7 ^ b) * prodPow [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)]) <
        (24 * sigmaPE 7 b) * prodSig [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
      simp only [prodPow, prodSig, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      calc 2 * (15 * 7 ^ b * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * (q4 ^ f4 * (q5 ^ f5 * 1))))))
          = 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
        _ < 24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := habN
        _ = 24 * sigmaPE 7 b * (sigmaPE q1 f1 * (sigmaPE q2 f2 * (sigmaPE q3 f3 * (sigmaPE q4 f4 * (sigmaPE q5 f5 * 1))))) := by ring
    exact ab_bound_contra 5 rfl (by norm_num) (by norm_num) hch hrat0 hab1 (by decide +kernel)
  · by_contra hgt
    have hch : QChain 121 [(q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
      simp only [QChain]; exact ⟨by omega, hp2, hf2, hc3, hp3, hf3, hc4, hp4, hf4, hc5, hp5, hf5, trivial⟩
    have hab2 : 2 * ((15 * 7 ^ b * q1 ^ f1) * prodPow [(q2, f2), (q3, f3), (q4, f4), (q5, f5)]) <
        ((24 * sigmaPE 7 b) * sigmaPE q1 f1) * prodSig [(q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
      simp only [prodPow, prodSig, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      calc 2 * (15 * 7 ^ b * q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * (q4 ^ f4 * (q5 ^ f5 * 1)))))
          = 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
        _ < 24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := habN
        _ = 24 * sigmaPE 7 b * sigmaPE q1 f1 * (sigmaPE q2 f2 * (sigmaPE q3 f3 * (sigmaPE q4 f4 * (sigmaPE q5 f5 * 1)))) := by ring
    exact ab_bound_contra 4 rfl (by norm_num) (by norm_num) hch hrat1 hab2 (by decide +kernel)
  · by_contra hgt
    have hch : QChain 2705 [(q3, f3), (q4, f4), (q5, f5)] := by
      simp only [QChain]; exact ⟨by omega, hp3, hf3, hc4, hp4, hf4, hc5, hp5, hf5, trivial⟩
    have hab3 : 2 * ((15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) * prodPow [(q3, f3), (q4, f4), (q5, f5)]) <
        (((24 * sigmaPE 7 b) * sigmaPE q1 f1) * sigmaPE q2 f2) * prodSig [(q3, f3), (q4, f4), (q5, f5)] := by
      simp only [prodPow, prodSig, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      calc 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * (q4 ^ f4 * (q5 ^ f5 * 1))))
          = 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
        _ < 24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := habN
        _ = 24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * (sigmaPE q3 f3 * (sigmaPE q4 f4 * (sigmaPE q5 f5 * 1))) := by ring
    exact ab_bound_contra 3 rfl (by norm_num) (by norm_num) hch hrat2 hab3 (by decide +kernel)

private lemma get_hstep4 {b q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ}
    (hb : 1 ≤ b)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (ho1 : q1 % 2 = 1) (ho2 : q2 % 2 = 1) (ho3 : q3 % 2 = 1)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hlt : 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21)
    (hdef : ∀ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient)
    (hsig3 : ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d =
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3)
    (habN : 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5)
    (hG3_2 : 1867 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) ≤
      1000 * ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d)
    (hA0_le : 105 ≤ 15 * 7 ^ b)
    (hA3_le : 3045 * 31 * 33 ≤ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) :
    2 * q4 + 35 + 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 ≤
      ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have k2 := Nat.le_self_pow hf2.ne' q2
  have k3 := Nat.le_self_pow hf3.ne' q3
  have k4 := Nat.le_self_pow hf4.ne' q4
  have k5 := Nat.le_self_pow hf5.ne' q5
  have l2 : 31 ≤ q2 := by omega
  have l3 : 33 ≤ q3 := by omega
  have l4 : 35 ≤ q4 := by omega
  have l5 : 37 ≤ q5 := by omega
  by_cases hA3big : 24448305 ≤ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3
  · have sz3 : (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * q4 ^ 2 < 10 ^ 21 := by
      calc (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * q4 ^ 2
          = (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * (q4 * q4) := by ring
        _ ≤ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * (q4 ^ f4 * q5 ^ f5) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (show q4 ≤ q4 ^ f4 by omega) (show q4 ≤ q5 ^ f5 by omega))
        _ = 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
        _ < 10 ^ 21 := hlt
    have hs := size_ok (QB := 6500000) sz3 hA3big (by norm_num) (by norm_num)
    omega
  · have hq3_37 : 37 ≤ q3 := by
      have h33 : ¬ (33 : ℕ).Prime := by decide
      have h35 : ¬ (35 : ℕ).Prime := by decide
      by_contra hc
      have : q3 = 33 ∨ q3 = 35 := by omega
      rcases this with rfl | rfl
      · exact h33 hp3
      · exact h35 hp3
    have hb1 : b = 1 := by
      by_contra hne
      have h1 : 15 * 7 ^ 2 ≤ 15 * 7 ^ b := by gcongr <;> omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1
        (show 29 ≤ q1 ^ f1 by omega)) (show 31 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)
      have h3 : 24448305 ≤ 15 * 7 ^ 2 * 29 * 31 * 37 := by norm_num
      exact hA3big (le_trans h3 h2)
    have hf1_eq : f1 = 1 := by
      by_contra hne
      have hp : 29 ^ 2 ≤ q1 ^ f1 := le_trans (Nat.pow_le_pow_left l1 2) (Nat.pow_le_pow_right hp1.pos (by omega))
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA0_le hp)
        (show 31 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)
      have hnum : 24448305 ≤ 105 * 29 ^ 2 * 31 * 37 := by norm_num
      exact hA3big (le_trans hnum hmul)
    have hf2_eq : f2 = 1 := by
      by_contra hne
      have hp : 31 ^ 2 ≤ q2 ^ f2 := le_trans (Nat.pow_le_pow_left l2 2) (Nat.pow_le_pow_right hp2.pos (by omega))
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA0_le
        (show 29 ≤ q1 ^ f1 by omega)) hp) (show 37 ≤ q3 ^ f3 by omega)
      have hnum : 24448305 ≤ 105 * 29 * 31 ^ 2 * 37 := by norm_num
      exact hA3big (le_trans hnum hmul)
    have hf3_eq : f3 = 1 := by
      by_contra hne
      have hp : 37 ^ 2 ≤ q3 ^ f3 := le_trans (Nat.pow_le_pow_left hq3_37 2) (Nat.pow_le_pow_right hp3.pos (by omega))
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA0_le
        (show 29 ≤ q1 ^ f1 by omega)) (show 31 ≤ q2 ^ f2 by omega)) hp
      have hnum : 24448305 ≤ 105 * 29 * 31 * 37 ^ 2 := by norm_num
      exact hA3big (le_trans hnum hmul)
    have hA3_eq : 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 = 105 * q1 * q2 * q3 := by
      rw [hb1, hf1_eq, hf2_eq, hf3_eq]; ring
    have hS3_eq : ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d =
        192 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      rw [hsig3, hb1, hf1_eq, hf2_eq, hf3_eq]; simp [sigmaPE]; ring
    have hA3_def : 192 * (q1 + 1) * (q2 + 1) * (q3 + 1) < 2 * (105 * q1 * q2 * q3) := by
      rw [← hS3_eq, ← hA3_eq]
      by_contra hge
      have hdvd : 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 ∣
          15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 :=
        Dvd.dvd.mul_right (dvd_mul_right _ _) _
      have hlt_d : 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 <
          15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        have h45 : 2 ≤ q4 ^ f4 * q5 ^ f5 :=
          le_trans (by norm_num) (Nat.mul_le_mul (show 35 ≤ q4 ^ f4 by omega) (show 37 ≤ q5 ^ f5 by omega))
        have heq : 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 =
            (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * (q4 ^ f4 * q5 ^ f5) := by ring
        have hmul := Nat.mul_le_mul_left (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) h45
        omega
      exact nd_contra hdef hdvd hlt_d (by omega)
    have habS : 2 * (105 * q1 * q2 * q3 * q4 ^ f4 * q5 ^ f5) <
        192 * (q1 + 1) * (q2 + 1) * (q3 + 1) * sigmaPE q4 f4 * sigmaPE q5 f5 := by
      have h2 : 24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 =
          192 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
        rw [hb1, hf1_eq, hf2_eq, hf3_eq]; simp [sigmaPE]; ring
      rwa [hA3_eq, h2] at habN
    have hq4_le := get_hq4_small hp2 hp3 hp4 hp5 l1 hc2 hc3 hc5 ho1 ho2 ho3 hq3_37 hf4 hf5 hA3_def habS
    omega

private lemma mainC {b q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ}
    (hb : 1 ≤ b)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (ho1 : q1 % 2 = 1) (ho2 : q2 % 2 = 1) (ho3 : q3 % 2 = 1)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hlt : 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21)
    (hw : (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) :
    False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have k2 := Nat.le_self_pow hf2.ne' q2
  have k3 := Nat.le_self_pow hf3.ne' q3
  have k4 := Nat.le_self_pow hf4.ne' q4
  have k5 := Nat.le_self_pow hf5.ne' q5
  have l2 : 31 ≤ q2 := by omega
  have l3 : 33 ≤ q3 := by omega
  have l4 : 35 ≤ q4 := by omega
  have l5 : 37 ≤ q5 := by omega
  have nd1 : ¬ q1 ∣ 15 * 7 ^ b := ndvd_15_7 hp1 (by omega)
  have nd2 : ¬ q2 ∣ 15 * 7 ^ b * q1 ^ f1 :=
    ndvd_mul2 hp2 (ndvd_15_7 hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 :=
    ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_15_7 hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_15_7 hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_15_7 hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hsig0 : ∑ d ∈ (15 * 7 ^ b).divisors, d = 24 * sigmaPE 7 b := sig_15_7 b
  have hsig1 : ∑ d ∈ (15 * 7 ^ b * q1 ^ f1).divisors, d = 24 * sigmaPE 7 b * sigmaPE q1 f1 := by
    rw [sig_mul_pow hp1 nd1 f1, hsig0]
  have hsig2 : ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2).divisors, d =
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 := by
    rw [sig_mul_pow hp2 nd2 f2, hsig1]
  have hsig3 : ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d =
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 := by
    rw [sig_mul_pow hp3 nd3 f3, hsig2]
  have hsigN : ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).divisors, d =
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := by
    rw [sig_mul_pow hp5 nd5 f5, sig_mul_pow hp4 nd4 f4, hsig3]
  have habN : 2 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
      24 * sigmaPE 7 b * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := by
    rw [← hsigN]; exact Nat.abundant_iff_sum_divisors.mp hw.1
  obtain ⟨hq1_le, hq2_le, hq3_le⟩ := get_q_bounds hp1 hp2 hp3 hp4 hp5 l1 hc2 hc3 hc4 hc5 ho1 hf1 hf2 hf3 hf4 hf5 habN
  have h105_0 : 105 ∣ 15 * 7 ^ b := by
    rw [show (105 : ℕ) = 15 * 7 ^ 1 by norm_num]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb)
  have h105_1 : 105 ∣ 15 * 7 ^ b * q1 ^ f1 := Dvd.dvd.mul_right h105_0 _
  have h105_2 : 105 ∣ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 := Dvd.dvd.mul_right h105_1 _
  have h105_3 : 105 ∣ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right h105_2 _
  have h105_4 : 105 ∣ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right h105_3 _
  have hA0_le : 105 ≤ 15 * 7 ^ b := by
    calc (105 : ℕ) = 15 * 7 ^ 1 := by norm_num
      _ ≤ 15 * 7 ^ b := by gcongr <;> omega
  have hA1_le : 3045 ≤ 15 * 7 ^ b * q1 ^ f1 := by
    have := Nat.mul_le_mul hA0_le (show 29 ≤ q1 ^ f1 by omega)
    omega
  have hA2_le : 3045 * 31 ≤ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul hA1_le (show 31 ≤ q2 ^ f2 by omega)
  have hA3_le : 3045 * 31 * 33 ≤ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul hA2_le (show 33 ≤ q3 ^ f3 by omega)
  have hA4_le : 3045 * 31 * 33 * 35 ≤ 15 * 7 ^ b * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul hA3_le (show 35 ≤ q4 ^ f4 by omega)
  have G2 : PP (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) ∧
      1867 * (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2) ≤ 1000 * ∑ d ∈ (15 * 7 ^ b * q1 ^ f1 * q2 ^ f2).divisors, d := by
    by_cases hb1 : b = 1
    · have hA0_eq : 15 * 7 ^ b = 105 := by rw [hb1]; norm_num
      have hab1 : 2 * (105 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
          192 * sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4 * sigmaPE q5 f5 := by
        have hs7 : 24 * sigmaPE 7 b = 192 := by rw [hb1]; decide
        rwa [hA0_eq, hs7] at habN
      rw [hA0_eq]
      exact get_G2_b1 hp1 hp2 hp3 hp4 hp5 l1 hc2 hc3 hc4 hc5 ho1 ho2 hf1 hf2 hf3 hf4 hf5 hq2_le hab1
    · exact get_G2_b2 (by omega) hp1 hp2 l1 hc2 hf1 hq1_le hq2_le
  have G3 := grow' (by omega) h105_2 G2.1 G2.2 hp3 nd3 (by omega) (by have := G2.2; omega) f3
  have hstep4 := get_hstep4 hb hp1 hp2 hp3 hp4 hp5 l1 hc2 hc3 hc4 hc5 ho1 ho2 ho3 hf1 hf2 hf3 hf4 hf5
    hlt hdef hsig3 habN G3.2 hA0_le hA3_le
  have G4 := grow' (le_trans (by norm_num) hA3_le) h105_3 G3.1 G3.2 hp4 nd4 (by omega) hstep4 f4
  have g0_1 : 6 ∣ ∑ d ∈ (15 * 7 ^ b).divisors, d := by
    rw [hsig0]; exact dvd_mul_of_dvd_left (by decide : 6 ∣ 24) _
  have g0_2 : 6 ∣ 2 * (15 * 7 ^ b) := by
    rcases dvd_trans (by decide : 3 ∣ 105) h105_0 with ⟨u, hu⟩
    exact ⟨u, by omega⟩
  have c1 := carry (e := f1) hp1 nd1 g0_1 g0_2
  have c2 := carry (e := f2) hp2 nd2 c1.1 c1.2
  have c3 := carry (e := f3) hp3 nd3 c2.1 c2.2
  have c4 := carry (e := f4) hp4 nd4 c3.1 c3.2
  exact hw.2 (finish (le_trans (by norm_num) hA4_le) h105_4 G4.1 G4.2 hp5 nd5 l5 hf5 c4.1 c4.2 hw.1 hdef)

end Erdos470W2C7

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro xs ys hm _hpw
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨-, rfl, hb2⟩⟩ := hs
  subst hb0; subst hb1
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hc1, -, hp1, ho1, hf1, hc2, -, hp2, ho2, hf2, hc3, -, hp3, ho3, hf3,
    hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := ht
  suffices H : ∀ N : ℕ, N = 15 * 7 ^ b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 →
      N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact H _ (by simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hlt hw hdef
  exact Erdos470W2C7.mainC hb2 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5
    (Nat.odd_iff.mp ho1) (Nat.odd_iff.mp ho2) (Nat.odd_iff.mp ho3)
    hf1 hf2 hf3 hf4 hf5 hlt hw hdef

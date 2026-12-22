import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted reduction from upstream blob 6d4a6d9a3dcdfee05e5fd6ab19247facbf5fa46f

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 3, false), (7, 1, true), (11, 1, false), (23, 1, false)] 75 6 (10 ^ 21)) →
  closes [(3, 3, false), (7, 1, false), (11, 1, false), (23, 1, false)] 29 6 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 3, false), (7, 1, true), (11, 1, false), (23, 1, false)] 75 6 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := fun connective covered => connective covered

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1


-- Adapted proof from upstream blob ae6505392e445b9cbd00e740d4fac30063e00c22
namespace Child0

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1 (s193, extending the s185 and s188 general gap method). The link fixes the prefix and leaves 6 more primes, the first at least 29. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 7, small sums other than 2, 5, 6 come from divisors of 47817) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search showing that n1 times the next primes would have a non-deficient proper divisor. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S193A201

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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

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


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 7) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t + 7 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | _ => 0

private lemma rep_ok : ∀ b, b < 7 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 47817 % x = 0 ∧ x < 47817 := by decide

private lemma shift_ok : ∀ b, b < 7 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 47817 ∣ B) (hB : 47817 ≤ B) (hb : b < 7) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 7 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 7) q
  have hml := Nat.mod_lt (t - 7) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 7 ≤ a ∧ a ≤ 3 * q + 6 ∧
      (b < 7 → bad b = false) ∧ q * b + 7 ≤ t := by
    by_cases hbad : (t - 7) / q < 7 ∧ bad ((t - 7) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 7) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 7) / q) ≤ q * ((t - 7) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 7) / q - shf ((t - 7) / q)) =
          q * ((t - 7) / q) - q * shf ((t - 7) / q) := Nat.mul_sub _ _ _
      exact ⟨7 + (t - 7) % q + q * shf ((t - 7) / q), (t - 7) / q - shf ((t - 7) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨7 + (t - 7) % q, (t - 7) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 7) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 7 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 7 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1927/1000 -/

private lemma grow' {A q : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hP : PP A)
    (hr : 1927 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1927 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1927 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 47817 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1927 * A) = 1927 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1927 * (A * q ^ e) = (1927 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hP : PP A)
    (hr : 1927 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q) (hs : 4 * q + 15 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1927 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 15 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 15 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 47817 ≤ A) (hP0 : 47817 ∣ A) (hP : PP A)
    (hr0 : 1927 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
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
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 14 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 13 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 47817 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 47817 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 7 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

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

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 14) ||
    containedB [(7, S - P - 7)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1927 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1927 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19].any (fun d => q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) (h : 19 < q) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d hd hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero (by simpa using hc)
  have hd2 : 2 ≤ d ∧ d ≤ 19 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

/- ### A non-deficient proper divisor A1 * q2 * ... (for the few cases with a small gcd) -/

private def loopBB (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, cap, num, den =>
    decide (cap < q ^ k) ||
      (rec (q + 2) (cap / q) (num * (q + 1)) (den * q) && loopBB rec k f (q + 1) cap num den)

private def okBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => decide (2 * den ≤ num) || decide (cap < lo)
  | m + 1, lo, cap, num, den =>
    decide (2 * den ≤ num) || loopBB (okBB m) (m + 2) 100000 lo cap num den

private def segBB (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n + 1, q, cap, num, den =>
    decide (cap < q ^ k) ||
      (rec (q + 2) (cap / q) (num * (q + 1)) (den * q) && segBB rec k n (q + 1) cap num den)

private lemma loop_of_seg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {k cap num den : ℕ} (f : ℕ) : ∀ (n q : ℕ),
    segBB rec k n q cap num den = true → loopBB rec k f (q + n) cap num den = true →
    loopBB rec k (f + n) q cap num den = true
  | 0, _, _, h => h
  | n + 1, q, hs, hl => by
    simp only [segBB, Bool.or_eq_true, Bool.and_eq_true] at hs
    show loopBB rec k ((f + n) + 1) q cap num den = true
    simp only [loopBB, Bool.or_eq_true, Bool.and_eq_true]
    rcases hs with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, loop_of_seg f n (q + 1) h2 ?_⟩
      rw [show q + 1 + n = q + (n + 1) by omega]
      exact hl

private lemma seg_one (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k q cap num den : ℕ)
    (h : rec (q + 2) (cap / q) (num * (q + 1)) (den * q) = true) : segBB rec k 1 q cap num den = true := by
  simp only [segBB, h, Bool.and_self, Bool.or_true]

private lemma okBB_of_loop (m lo cap num den : ℕ)
    (h : loopBB (okBB m) (m + 2) 100000 lo cap num den = true) : okBB (m + 1) lo cap num den = true := by
  simp only [okBB, h, Bool.or_true]

private def chainC : ℕ → List ℕ → ℕ → Prop
  | lo, [], z => lo ≤ z
  | lo, y :: ys, z => lo ≤ y ∧ chainC (y + 2) ys z

private lemma chain_pow : ∀ (ys : List ℕ) (lo z : ℕ), chainC lo ys z → lo ^ (ys.length + 1) ≤ ys.prod * z
  | [], lo, z, h => by
    simp only [chainC] at h
    simpa using h
  | y :: ys, lo, z, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := chain_pow ys (y + 2) z h2
    have k1 : lo ^ (ys.length + 1) ≤ (y + 2) ^ (ys.length + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo * lo ^ (ys.length + 1) ≤ y * (ys.prod * z) := Nat.mul_le_mul h1 (k1.trans ih)
    have e1 : lo ^ ((y :: ys).length + 1) = lo * lo ^ (ys.length + 1) := by
      rw [List.length_cons, pow_succ' lo (ys.length + 1)]
    have e2 : (y :: ys).prod * z = y * (ys.prod * z) := by rw [List.prod_cons]; ring
    rw [e1, e2]; exact k2

private lemma prod_le_succ : ∀ ys : List ℕ, ys.prod ≤ (ys.map (· + 1)).prod
  | [] => le_refl _
  | y :: ys => by
    simp only [List.prod_cons, List.map_cons]
    exact Nat.mul_le_mul (by omega) (prod_le_succ ys)

private lemma okBB_sound : ∀ (m lo cap num den : ℕ) (ys : List ℕ) (z : ℕ), 0 < lo →
    okBB m lo cap num den = true → ys.length = m → chainC lo ys z → ys.prod * z ≤ cap →
    2 * (den * ys.prod) ≤ num * (ys.map (· + 1)).prod := by
  intro m
  induction m with
  | zero =>
    intro lo cap num den ys z hlo h hl hc hcap
    cases ys with
    | nil =>
      simp only [okBB, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [chainC] at hc
      simp only [List.prod_nil, List.map_nil, mul_one, one_mul] at hcap ⊢
      omega
    | cons y ys => simp at hl
  | succ m ih =>
    intro lo cap num den ys z hlo h hl hc hcap
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hl' : ys.length = m := by simpa using hl
      obtain ⟨hy, hc'⟩ := hc
      simp only [okBB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have k1 := prod_le_succ (y :: ys)
        have k2 := Nat.mul_le_mul h k1
        calc 2 * (den * (y :: ys).prod) = 2 * den * (y :: ys).prod := by ring
          _ ≤ num * ((y :: ys).map (· + 1)).prod := k2
      · have key : ∀ f q, 0 < q → q ≤ y → loopBB (okBB m) (m + 2) f q cap num den = true →
            2 * (den * (y :: ys).prod) ≤ num * ((y :: ys).map (· + 1)).prod := by
          intro f
          induction f with
          | zero => intro q _ _ h; simp [loopBB] at h
          | succ f ihf =>
            intro q hq0 hqy h
            simp only [loopBB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with h | ⟨h1, h2⟩
            · exfalso
              have cp := chain_pow ys (y + 2) z hc'
              have k1 : q ^ (m + 2) ≤ y ^ (m + 2) := Nat.pow_le_pow_left hqy _
              have k2 : y ^ (ys.length + 1) ≤ (y + 2) ^ (ys.length + 1) := Nat.pow_le_pow_left (by omega) _
              have k3 : y ^ (m + 2) = y * y ^ (ys.length + 1) := by rw [hl', pow_succ' y (m + 1)]
              have k4 : y * y ^ (ys.length + 1) ≤ y * (ys.prod * z) := Nat.mul_le_mul_left y (k2.trans cp)
              have k5 : (y :: ys).prod * z = y * (ys.prod * z) := by rw [List.prod_cons]; ring
              omega
            · by_cases hqe : q = y
              · subst hqe
                have hcap' : ys.prod * z ≤ cap / q := by
                  rw [Nat.le_div_iff_mul_le hq0]
                  have k5 : (q :: ys).prod * z = q * (ys.prod * z) := by rw [List.prod_cons]; ring
                  rw [k5] at hcap
                  calc ys.prod * z * q = q * (ys.prod * z) := by ring
                    _ ≤ cap := hcap
                have := ih (q + 2) (cap / q) (num * (q + 1)) (den * q) ys z (by omega) h1 hl' hc' hcap'
                simp only [List.prod_cons, List.map_cons]
                calc 2 * (den * (q * ys.prod)) = 2 * (den * q * ys.prod) := by ring
                  _ ≤ num * (q + 1) * (ys.map (· + 1)).prod := this
                  _ = num * ((q + 1) * (ys.map (· + 1)).prod) := by ring
              · exact ihf (q + 1) (by omega) (by omega) h2
        exact key 100000 lo hlo hy h

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- The link: n = 3^e * 7^e * 11^e * 23^e times 6 further primes, the first at least 29. -/

private def PF (b0 b1 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 11 ^ b2 * 23 ^ b3

private def SF (b0 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 23 b3

private lemma sigPF (b0 b1 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3).divisors, d = SF b0 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 11 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b0 b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 47817 ≤ PF b0 b1 b2 b3 := by
  unfold PF
  calc (47817 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 11 ^ b2 * 23 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 47817 ∣ PF b0 b1 b2 b3 := by
  unfold PF
  rw [show (47817 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 23 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 b1 _b2 _b3 q : ℕ) : Bool :=
  (b1 == 1 && decide (75 ≤ q))

private def caseOK (b0 b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 b3 q ||
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)))) ||
  okBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e)

private def qsR (b0 b1 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b0 b1 b2 b3 q e))

private def qsOK (b0 b1 b2 b3 : ℕ) : Bool := qsR b0 b1 b2 b3 29 246

private def boxOK (b0 b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3) ||
    (baseOK (PF b0 b1 b2 b3) (SF b0 b1 b2 b3) [(3, b0), (7, b1), (11, b2), (23, b3)] && qsOK b0 b1 b2 b3)

private def baseB (b0 b1 b2 b3 : ℕ) : Bool := baseOK (PF b0 b1 b2 b3) (SF b0 b1 b2 b3) [(3, b0), (7, b1), (11, b2), (23, b3)]

private lemma box_of {b0 b1 b2 b3 : ℕ} (hb : baseB b0 b1 b2 b3 = true) (hq : qsOK b0 b1 b2 b3 = true) : boxOK b0 b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 b3 lo a = true) (h2 : qsR b0 b1 b2 b3 (lo + 2 * a) c = true) : qsR b0 b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b1 b2 b3 q e : ℕ} (h : okBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true) : caseOK b0 b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true]

private def X0 : PLift (boxOK 3 1 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 1 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 3 1 1 3 = true) := ⟨by decide +kernel⟩
private def XB1 : PLift (baseB 3 1 1 4 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 3 1 1 4 29 19 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (loopBB (okBB 3) 5 99948 121 25654252438 76393528320 38979892413 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segBB (okBB 3) 5 19 102 25654252438 76393528320 38979892413 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segBB (okBB 3) 5 33 69 25654252438 76393528320 38979892413 = true) := ⟨by decide +kernel⟩
private lemma O6 : okBB 4 69 25654252438 76393528320 38979892413 = true :=
  okBB_of_loop 3 69 25654252438 76393528320 38979892413 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 25654252438) (num := 76393528320) (den := 38979892413) 99967 33 69 S5.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 25654252438) (num := 76393528320) (den := 38979892413) 99948 19 102 S4.down T3.down))

private def C7 : PLift (caseOK 3 1 1 4 67 2 = true) := ⟨by decide +kernel⟩
private def C8 : PLift (caseOK 3 1 1 4 67 3 = true) := ⟨by decide +kernel⟩
private def C9 : PLift (caseOK 3 1 1 4 67 4 = true) := ⟨by decide +kernel⟩
private def C10 : PLift (caseOK 3 1 1 4 67 5 = true) := ⟨by decide +kernel⟩
private lemma QH11 : qsR 3 1 1 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) O6)
    · exact C7.down
    · exact C8.down
    · exact C9.down
    · exact C10.down
  show (smallDiv 67 || (List.range' 1 5).all (fun e => caseOK 3 1 1 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS12 : PLift (qsR 3 1 1 4 69 2 = true) := ⟨by decide +kernel⟩
private def T13 : PLift (loopBB (okBB 3) 5 99956 119 23545683745 83134133760 42470629047 = true) := ⟨by decide +kernel⟩
private def S14 : PLift (segBB (okBB 3) 5 27 92 23545683745 83134133760 42470629047 = true) := ⟨by decide +kernel⟩
private def S15 : PLift (segBB (okBB 3) 5 17 75 23545683745 83134133760 42470629047 = true) := ⟨by decide +kernel⟩
private lemma O16 : okBB 4 75 23545683745 83134133760 42470629047 = true :=
  okBB_of_loop 3 75 23545683745 83134133760 42470629047 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 23545683745) (num := 83134133760) (den := 42470629047) 99983 17 75 S15.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 23545683745) (num := 83134133760) (den := 42470629047) 99956 27 92 S14.down T13.down))

private def C17 : PLift (caseOK 3 1 1 4 73 2 = true) := ⟨by decide +kernel⟩
private def C18 : PLift (caseOK 3 1 1 4 73 3 = true) := ⟨by decide +kernel⟩
private def C19 : PLift (caseOK 3 1 1 4 73 4 = true) := ⟨by decide +kernel⟩
private def C20 : PLift (caseOK 3 1 1 4 73 5 = true) := ⟨by decide +kernel⟩
private lemma QH21 : qsR 3 1 1 4 73 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 4 73 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 73) (e := 1) O16)
    · exact C17.down
    · exact C18.down
    · exact C19.down
    · exact C20.down
  show (smallDiv 73 || (List.range' 1 5).all (fun e => caseOK 3 1 1 4 73 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS22 : PLift (qsR 3 1 1 4 75 223 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of XB1.down (qs_split 29 19 227 QS2.down (qs_split 67 1 226 QH11 (qs_split 69 2 224 QS12.down (qs_split 73 1 223 QH21 QS22.down))))⟩

private def X4 : PLift (boxOK 3 1 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 3 1 1 6 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 3 1 2 1 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 3 1 2 2 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 3 1 2 3 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 3 1 2 4 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 3 1 2 5 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 1 3 1 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 3 1 3 2 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 3 1 3 3 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 3 1 3 4 = true) := ⟨by decide +kernel⟩
private def XB23 : PLift (baseB 3 1 4 1 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 3 1 4 1 29 16 = true) := ⟨by decide +kernel⟩
private def T25 : PLift (loopBB (okBB 3) 5 99871 192 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S26 : PLift (segBB (okBB 3) 5 13 179 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S27 : PLift (segBB (okBB 3) 5 17 162 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S28 : PLift (segBB (okBB 3) 5 8 154 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S29 : PLift (segBB (okBB 3) 5 13 141 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segBB (okBB 3) 5 78 63 257578603432 7668556800 3882310047 = true) := ⟨by decide +kernel⟩
private lemma O31 : okBB 4 63 257578603432 7668556800 3882310047 = true :=
  okBB_of_loop 3 63 257578603432 7668556800 3882310047 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99922 78 63 S30.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99909 13 141 S29.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99901 8 154 S28.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99884 17 162 S27.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 257578603432) (num := 7668556800) (den := 3882310047) 99871 13 179 S26.down T25.down)))))

private def C32 : PLift (caseOK 3 1 4 1 61 2 = true) := ⟨by decide +kernel⟩
private def C33 : PLift (caseOK 3 1 4 1 61 3 = true) := ⟨by decide +kernel⟩
private def C34 : PLift (caseOK 3 1 4 1 61 4 = true) := ⟨by decide +kernel⟩
private def C35 : PLift (caseOK 3 1 4 1 61 5 = true) := ⟨by decide +kernel⟩
private lemma QH36 : qsR 3 1 4 1 61 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 4 1 61 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 61) (e := 1) O31)
    · exact C32.down
    · exact C33.down
    · exact C34.down
    · exact C35.down
  show (smallDiv 61 || (List.range' 1 5).all (fun e => caseOK 3 1 4 1 61 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS37 : PLift (qsR 3 1 4 1 63 2 = true) := ⟨by decide +kernel⟩
private def T38 : PLift (loopBB (okBB 3) 5 99881 188 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segBB (okBB 3) 5 22 166 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segBB (okBB 3) 5 10 156 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segBB (okBB 3) 5 6 150 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segBB (okBB 3) 5 4 146 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segBB (okBB 3) 5 3 143 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segBB (okBB 3) 5 3 140 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segBB (okBB 3) 5 4 136 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segBB (okBB 3) 5 4 132 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segBB (okBB 3) 5 5 127 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S48 : PLift (segBB (okBB 3) 5 9 118 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private def S49 : PLift (segBB (okBB 3) 5 49 69 234511862827 8410675200 4264176609 = true) := ⟨by decide +kernel⟩
private lemma O50 : okBB 4 69 234511862827 8410675200 4264176609 = true :=
  okBB_of_loop 3 69 234511862827 8410675200 4264176609 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99951 49 69 S49.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99942 9 118 S48.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99937 5 127 S47.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99933 4 132 S46.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99929 4 136 S45.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99926 3 140 S44.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99923 3 143 S43.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99919 4 146 S42.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99913 6 150 S41.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99903 10 156 S40.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 234511862827) (num := 8410675200) (den := 4264176609) 99881 22 166 S39.down T38.down)))))))))))

private def C51 : PLift (caseOK 3 1 4 1 67 2 = true) := ⟨by decide +kernel⟩
private def C52 : PLift (caseOK 3 1 4 1 67 3 = true) := ⟨by decide +kernel⟩
private def C53 : PLift (caseOK 3 1 4 1 67 4 = true) := ⟨by decide +kernel⟩
private def C54 : PLift (caseOK 3 1 4 1 67 5 = true) := ⟨by decide +kernel⟩
private lemma QH55 : qsR 3 1 4 1 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 4 1 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) O50)
    · exact C51.down
    · exact C52.down
    · exact C53.down
    · exact C54.down
  show (smallDiv 67 || (List.range' 1 5).all (fun e => caseOK 3 1 4 1 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS56 : PLift (qsR 3 1 4 1 69 2 = true) := ⟨by decide +kernel⟩
private def T57 : PLift (loopBB (okBB 3) 5 99890 185 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segBB (okBB 3) 5 26 159 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S59 : PLift (segBB (okBB 3) 5 8 151 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S60 : PLift (segBB (okBB 3) 5 5 146 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segBB (okBB 3) 5 4 142 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S62 : PLift (segBB (okBB 3) 5 3 139 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segBB (okBB 3) 5 3 136 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segBB (okBB 3) 5 2 134 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segBB (okBB 3) 5 2 132 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segBB (okBB 3) 5 2 130 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segBB (okBB 3) 5 2 128 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segBB (okBB 3) 5 2 126 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segBB (okBB 3) 5 2 124 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segBB (okBB 3) 5 2 122 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segBB (okBB 3) 5 3 119 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segBB (okBB 3) 5 3 116 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segBB (okBB 3) 5 4 112 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S74 : PLift (segBB (okBB 3) 5 6 106 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private def S75 : PLift (segBB (okBB 3) 5 31 75 215236915197 9152793600 4646043171 = true) := ⟨by decide +kernel⟩
private lemma O76 : okBB 4 75 215236915197 9152793600 4646043171 = true :=
  okBB_of_loop 3 75 215236915197 9152793600 4646043171 (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99969 31 75 S75.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99963 6 106 S74.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99959 4 112 S73.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99956 3 116 S72.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99953 3 119 S71.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99951 2 122 S70.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99949 2 124 S69.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99947 2 126 S68.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99945 2 128 S67.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99943 2 130 S66.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99941 2 132 S65.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99939 2 134 S64.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99936 3 136 S63.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99933 3 139 S62.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99929 4 142 S61.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99924 5 146 S60.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99916 8 151 S59.down (loop_of_seg (rec := okBB 3) (k := 5) (cap := 215236915197) (num := 9152793600) (den := 4646043171) 99890 26 159 S58.down T57.down))))))))))))))))))

private def C77 : PLift (caseOK 3 1 4 1 73 2 = true) := ⟨by decide +kernel⟩
private def C78 : PLift (caseOK 3 1 4 1 73 3 = true) := ⟨by decide +kernel⟩
private def C79 : PLift (caseOK 3 1 4 1 73 4 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 3 1 4 1 73 5 = true) := ⟨by decide +kernel⟩
private lemma QH81 : qsR 3 1 4 1 73 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 4 1 73 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 73) (e := 1) O76)
    · exact C77.down
    · exact C78.down
    · exact C79.down
    · exact C80.down
  show (smallDiv 73 || (List.range' 1 5).all (fun e => caseOK 3 1 4 1 73 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS82 : PLift (qsR 3 1 4 1 75 223 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of XB23.down (qs_split 29 16 230 QS24.down (qs_split 61 1 229 QH36 (qs_split 63 2 227 QS37.down (qs_split 67 1 226 QH55 (qs_split 69 2 224 QS56.down (qs_split 73 1 223 QH81 QS82.down))))))⟩

private def X16 : PLift (boxOK 3 1 4 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 3 1 4 3 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 3 1 5 1 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 1 5 2 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 1 5 3 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 3 1 6 1 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 3 1 6 2 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 3 1 7 1 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 3 2 1 1 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 3 2 1 2 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 3 2 1 3 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 3 2 1 4 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 3 2 1 5 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 3 2 2 1 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 3 2 2 2 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 3 2 2 3 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 3 2 2 4 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 3 2 3 1 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 3 2 3 2 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 3 2 3 3 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 3 2 3 4 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 3 2 4 1 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 3 2 4 2 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 3 2 4 3 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 3 2 5 1 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 3 2 5 2 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 3 2 6 1 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 3 2 7 1 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 3 3 1 1 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 3 3 1 2 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 3 3 1 3 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 3 3 1 4 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 3 3 1 5 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 3 3 2 1 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 3 3 2 2 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 3 3 2 3 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 3 3 2 4 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 3 3 3 1 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 3 3 3 2 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 3 3 3 3 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 3 3 4 1 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 3 3 4 2 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 3 3 5 1 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 3 3 6 1 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 3 4 1 1 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 3 4 1 2 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 3 4 1 3 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 3 4 1 4 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 3 4 2 1 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 3 4 2 2 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 3 4 2 3 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 3 4 3 1 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 3 4 3 2 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 3 4 4 1 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 3 4 4 2 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 3 4 5 1 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 3 5 1 1 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 3 5 1 2 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 3 5 1 3 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 3 5 2 1 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 3 5 2 2 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 3 5 3 1 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 3 5 3 2 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 3 5 4 1 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 3 6 1 1 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 3 6 1 2 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 3 6 1 3 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 3 6 2 1 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 3 6 2 2 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 3 6 3 1 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 3 7 1 1 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 3 7 1 2 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 3 7 2 1 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 3 8 1 1 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 3 8 2 1 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 3 9 1 1 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 4 1 1 1 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 4 1 1 2 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 4 1 1 3 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 4 1 1 4 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 4 1 1 5 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 4 1 2 1 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 4 1 2 2 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 4 1 2 3 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 4 1 2 4 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 4 1 2 5 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 4 1 3 1 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 4 1 3 2 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 4 1 3 3 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 4 1 3 4 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 4 1 4 1 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 4 1 4 2 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 4 1 4 3 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 4 1 5 1 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 4 1 5 2 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 4 1 6 1 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 4 1 6 2 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 4 1 7 1 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 4 2 1 1 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 4 2 1 2 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 4 2 1 3 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 4 2 1 4 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 4 2 1 5 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 4 2 2 1 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 4 2 2 2 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 4 2 2 3 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 4 2 2 4 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 4 2 3 1 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 4 2 3 2 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 4 2 3 3 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 4 2 4 1 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 4 2 4 2 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 4 2 5 1 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 4 2 5 2 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 4 2 6 1 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 4 3 1 1 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 4 3 1 2 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 4 3 1 3 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 4 3 1 4 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 4 3 2 1 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 4 3 3 1 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 4 3 4 1 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 4 3 5 1 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 4 4 1 1 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 4 4 1 2 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 4 4 1 3 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 4 4 1 4 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 4 4 2 1 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 4 5 1 1 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 4 5 1 2 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 4 5 1 3 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 4 5 2 1 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 4 6 1 1 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 4 6 1 2 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 4 6 2 1 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 4 7 1 1 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 4 7 1 2 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 4 7 2 1 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 4 8 1 1 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 5 1 1 1 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 5 1 1 2 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 5 1 1 3 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 5 1 1 4 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 5 1 1 5 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 5 1 2 1 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 5 1 2 2 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 5 1 2 3 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 5 1 2 4 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 5 1 3 1 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 5 1 3 2 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 5 1 3 3 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 5 1 3 4 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 5 1 4 1 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 5 1 4 2 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 5 1 4 3 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 5 1 5 1 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 5 1 5 2 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 5 1 6 1 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 5 2 1 1 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 5 2 1 2 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 5 2 1 3 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 5 2 1 4 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 5 2 2 1 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 5 2 3 1 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 5 3 1 1 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 5 3 1 2 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 5 3 1 3 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 5 3 1 4 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 5 4 1 1 = true) := ⟨by decide +kernel⟩
private def X185 : PLift (boxOK 5 4 1 2 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 5 4 1 3 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 5 5 1 1 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 5 5 1 2 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 5 5 1 3 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 5 6 1 1 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 5 6 1 2 = true) := ⟨by decide +kernel⟩
private def X192 : PLift (boxOK 5 7 1 1 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 5 8 1 1 = true) := ⟨by decide +kernel⟩
private def X194 : PLift (boxOK 6 1 1 1 = true) := ⟨by decide +kernel⟩
private def X195 : PLift (boxOK 6 1 1 2 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 6 1 1 3 = true) := ⟨by decide +kernel⟩
private def X197 : PLift (boxOK 6 1 1 4 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 6 1 1 5 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 6 1 2 1 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 6 1 2 2 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 6 1 2 3 = true) := ⟨by decide +kernel⟩
private def X202 : PLift (boxOK 6 1 2 4 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 6 1 3 1 = true) := ⟨by decide +kernel⟩
private def X204 : PLift (boxOK 6 1 3 2 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 6 1 3 3 = true) := ⟨by decide +kernel⟩
private def X206 : PLift (boxOK 6 1 4 1 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 6 1 4 2 = true) := ⟨by decide +kernel⟩
private def X208 : PLift (boxOK 6 1 5 1 = true) := ⟨by decide +kernel⟩
private def X209 : PLift (boxOK 6 1 5 2 = true) := ⟨by decide +kernel⟩
private def X210 : PLift (boxOK 6 1 6 1 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 6 2 1 1 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 6 2 1 2 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 6 2 1 3 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 6 2 1 4 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 6 3 1 1 = true) := ⟨by decide +kernel⟩
private def X216 : PLift (boxOK 6 3 1 2 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 6 3 1 3 = true) := ⟨by decide +kernel⟩
private def X218 : PLift (boxOK 6 4 1 1 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 6 4 1 2 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 6 4 1 3 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 6 5 1 1 = true) := ⟨by decide +kernel⟩
private def X222 : PLift (boxOK 6 5 1 2 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 6 6 1 1 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 6 6 1 2 = true) := ⟨by decide +kernel⟩
private def X225 : PLift (boxOK 6 7 1 1 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 7 1 1 1 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 7 1 1 2 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 7 1 1 3 = true) := ⟨by decide +kernel⟩
private def X229 : PLift (boxOK 7 1 1 4 = true) := ⟨by decide +kernel⟩
private def X230 : PLift (boxOK 7 1 2 1 = true) := ⟨by decide +kernel⟩
private def X231 : PLift (boxOK 7 1 2 2 = true) := ⟨by decide +kernel⟩
private def X232 : PLift (boxOK 7 1 2 3 = true) := ⟨by decide +kernel⟩
private def X233 : PLift (boxOK 7 1 2 4 = true) := ⟨by decide +kernel⟩
private def X234 : PLift (boxOK 7 1 3 1 = true) := ⟨by decide +kernel⟩
private def X235 : PLift (boxOK 7 1 3 2 = true) := ⟨by decide +kernel⟩
private def X236 : PLift (boxOK 7 1 3 3 = true) := ⟨by decide +kernel⟩
private def X237 : PLift (boxOK 7 1 4 1 = true) := ⟨by decide +kernel⟩
private def X238 : PLift (boxOK 7 1 4 2 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 7 1 5 1 = true) := ⟨by decide +kernel⟩
private def X240 : PLift (boxOK 7 1 6 1 = true) := ⟨by decide +kernel⟩
private def X241 : PLift (boxOK 7 2 1 1 = true) := ⟨by decide +kernel⟩
private def X242 : PLift (boxOK 7 2 1 2 = true) := ⟨by decide +kernel⟩
private def X243 : PLift (boxOK 7 2 1 3 = true) := ⟨by decide +kernel⟩
private def X244 : PLift (boxOK 7 2 1 4 = true) := ⟨by decide +kernel⟩
private def X245 : PLift (boxOK 7 3 1 1 = true) := ⟨by decide +kernel⟩
private def X246 : PLift (boxOK 7 3 1 2 = true) := ⟨by decide +kernel⟩
private def X247 : PLift (boxOK 7 3 1 3 = true) := ⟨by decide +kernel⟩
private def X248 : PLift (boxOK 7 4 1 1 = true) := ⟨by decide +kernel⟩
private def X249 : PLift (boxOK 7 4 1 2 = true) := ⟨by decide +kernel⟩
private def X250 : PLift (boxOK 7 5 1 1 = true) := ⟨by decide +kernel⟩
private def X251 : PLift (boxOK 7 5 1 2 = true) := ⟨by decide +kernel⟩
private def X252 : PLift (boxOK 7 6 1 1 = true) := ⟨by decide +kernel⟩
private def X253 : PLift (boxOK 7 7 1 1 = true) := ⟨by decide +kernel⟩
private def X254 : PLift (boxOK 8 1 1 1 = true) := ⟨by decide +kernel⟩
private def X255 : PLift (boxOK 8 1 1 2 = true) := ⟨by decide +kernel⟩
private def X256 : PLift (boxOK 8 1 1 3 = true) := ⟨by decide +kernel⟩
private def X257 : PLift (boxOK 8 1 1 4 = true) := ⟨by decide +kernel⟩
private def X258 : PLift (boxOK 8 1 2 1 = true) := ⟨by decide +kernel⟩
private def X259 : PLift (boxOK 8 1 2 2 = true) := ⟨by decide +kernel⟩
private def X260 : PLift (boxOK 8 1 2 3 = true) := ⟨by decide +kernel⟩
private def X261 : PLift (boxOK 8 1 3 1 = true) := ⟨by decide +kernel⟩
private def X262 : PLift (boxOK 8 1 3 2 = true) := ⟨by decide +kernel⟩
private def X263 : PLift (boxOK 8 1 4 1 = true) := ⟨by decide +kernel⟩
private def X264 : PLift (boxOK 8 1 4 2 = true) := ⟨by decide +kernel⟩
private def X265 : PLift (boxOK 8 1 5 1 = true) := ⟨by decide +kernel⟩
private def X266 : PLift (boxOK 8 2 1 1 = true) := ⟨by decide +kernel⟩
private def X267 : PLift (boxOK 8 2 1 2 = true) := ⟨by decide +kernel⟩
private def X268 : PLift (boxOK 8 2 1 3 = true) := ⟨by decide +kernel⟩
private def X269 : PLift (boxOK 8 3 1 1 = true) := ⟨by decide +kernel⟩
private def X270 : PLift (boxOK 8 3 1 2 = true) := ⟨by decide +kernel⟩
private def X271 : PLift (boxOK 8 3 1 3 = true) := ⟨by decide +kernel⟩
private def X272 : PLift (boxOK 8 4 1 1 = true) := ⟨by decide +kernel⟩
private def X273 : PLift (boxOK 8 4 1 2 = true) := ⟨by decide +kernel⟩
private def X274 : PLift (boxOK 8 5 1 1 = true) := ⟨by decide +kernel⟩
private def X275 : PLift (boxOK 8 5 1 2 = true) := ⟨by decide +kernel⟩
private def X276 : PLift (boxOK 8 6 1 1 = true) := ⟨by decide +kernel⟩
private def X277 : PLift (boxOK 9 1 1 1 = true) := ⟨by decide +kernel⟩
private def X278 : PLift (boxOK 9 1 1 2 = true) := ⟨by decide +kernel⟩
private def X279 : PLift (boxOK 9 1 1 3 = true) := ⟨by decide +kernel⟩
private def X280 : PLift (boxOK 9 1 1 4 = true) := ⟨by decide +kernel⟩
private def X281 : PLift (boxOK 9 1 2 1 = true) := ⟨by decide +kernel⟩
private def X282 : PLift (boxOK 9 1 2 2 = true) := ⟨by decide +kernel⟩
private def X283 : PLift (boxOK 9 1 2 3 = true) := ⟨by decide +kernel⟩
private def X284 : PLift (boxOK 9 1 3 1 = true) := ⟨by decide +kernel⟩
private def X285 : PLift (boxOK 9 1 3 2 = true) := ⟨by decide +kernel⟩
private def X286 : PLift (boxOK 9 1 4 1 = true) := ⟨by decide +kernel⟩
private def X287 : PLift (boxOK 9 1 5 1 = true) := ⟨by decide +kernel⟩
private def X288 : PLift (boxOK 9 2 1 1 = true) := ⟨by decide +kernel⟩
private def X289 : PLift (boxOK 9 2 1 2 = true) := ⟨by decide +kernel⟩
private def X290 : PLift (boxOK 9 2 1 3 = true) := ⟨by decide +kernel⟩
private def X291 : PLift (boxOK 9 3 1 1 = true) := ⟨by decide +kernel⟩
private def X292 : PLift (boxOK 9 3 1 2 = true) := ⟨by decide +kernel⟩
private def X293 : PLift (boxOK 9 4 1 1 = true) := ⟨by decide +kernel⟩
private def X294 : PLift (boxOK 9 4 1 2 = true) := ⟨by decide +kernel⟩
private def X295 : PLift (boxOK 9 5 1 1 = true) := ⟨by decide +kernel⟩
private def X296 : PLift (boxOK 9 6 1 1 = true) := ⟨by decide +kernel⟩
private def X297 : PLift (boxOK 10 1 1 1 = true) := ⟨by decide +kernel⟩
private def X298 : PLift (boxOK 10 1 1 2 = true) := ⟨by decide +kernel⟩
private def X299 : PLift (boxOK 10 1 1 3 = true) := ⟨by decide +kernel⟩
private def X300 : PLift (boxOK 10 1 2 1 = true) := ⟨by decide +kernel⟩
private def X301 : PLift (boxOK 10 1 2 2 = true) := ⟨by decide +kernel⟩
private def X302 : PLift (boxOK 10 1 2 3 = true) := ⟨by decide +kernel⟩
private def X303 : PLift (boxOK 10 1 3 1 = true) := ⟨by decide +kernel⟩
private def X304 : PLift (boxOK 10 1 3 2 = true) := ⟨by decide +kernel⟩
private def X305 : PLift (boxOK 10 1 4 1 = true) := ⟨by decide +kernel⟩
private def X306 : PLift (boxOK 10 2 1 1 = true) := ⟨by decide +kernel⟩
private def X307 : PLift (boxOK 10 2 1 2 = true) := ⟨by decide +kernel⟩
private def X308 : PLift (boxOK 10 2 1 3 = true) := ⟨by decide +kernel⟩
private def X309 : PLift (boxOK 10 3 1 1 = true) := ⟨by decide +kernel⟩
private def X310 : PLift (boxOK 10 3 1 2 = true) := ⟨by decide +kernel⟩
private def X311 : PLift (boxOK 10 4 1 1 = true) := ⟨by decide +kernel⟩
private def X312 : PLift (boxOK 10 5 1 1 = true) := ⟨by decide +kernel⟩
private def X313 : PLift (boxOK 11 1 1 1 = true) := ⟨by decide +kernel⟩
private def X314 : PLift (boxOK 11 1 1 2 = true) := ⟨by decide +kernel⟩
private def X315 : PLift (boxOK 11 1 1 3 = true) := ⟨by decide +kernel⟩
private def X316 : PLift (boxOK 11 1 2 1 = true) := ⟨by decide +kernel⟩
private def X317 : PLift (boxOK 11 1 2 2 = true) := ⟨by decide +kernel⟩
private def X318 : PLift (boxOK 11 1 3 1 = true) := ⟨by decide +kernel⟩
private def X319 : PLift (boxOK 11 1 4 1 = true) := ⟨by decide +kernel⟩
private def X320 : PLift (boxOK 11 2 1 1 = true) := ⟨by decide +kernel⟩
private def X321 : PLift (boxOK 11 2 1 2 = true) := ⟨by decide +kernel⟩
private def X322 : PLift (boxOK 11 3 1 1 = true) := ⟨by decide +kernel⟩
private def X323 : PLift (boxOK 11 3 1 2 = true) := ⟨by decide +kernel⟩
private def X324 : PLift (boxOK 11 4 1 1 = true) := ⟨by decide +kernel⟩
private def X325 : PLift (boxOK 12 1 1 1 = true) := ⟨by decide +kernel⟩
private def X326 : PLift (boxOK 12 1 1 2 = true) := ⟨by decide +kernel⟩
private def X327 : PLift (boxOK 12 1 1 3 = true) := ⟨by decide +kernel⟩
private def X328 : PLift (boxOK 12 1 2 1 = true) := ⟨by decide +kernel⟩
private def X329 : PLift (boxOK 12 1 2 2 = true) := ⟨by decide +kernel⟩
private def X330 : PLift (boxOK 12 1 3 1 = true) := ⟨by decide +kernel⟩
private def X331 : PLift (boxOK 12 2 1 1 = true) := ⟨by decide +kernel⟩
private def X332 : PLift (boxOK 12 2 1 2 = true) := ⟨by decide +kernel⟩
private def X333 : PLift (boxOK 12 3 1 1 = true) := ⟨by decide +kernel⟩
private def X334 : PLift (boxOK 12 4 1 1 = true) := ⟨by decide +kernel⟩
private def X335 : PLift (boxOK 13 1 1 1 = true) := ⟨by decide +kernel⟩
private def X336 : PLift (boxOK 13 1 1 2 = true) := ⟨by decide +kernel⟩
private def X337 : PLift (boxOK 13 1 2 1 = true) := ⟨by decide +kernel⟩
private def X338 : PLift (boxOK 13 1 3 1 = true) := ⟨by decide +kernel⟩
private def X339 : PLift (boxOK 13 2 1 1 = true) := ⟨by decide +kernel⟩
private def X340 : PLift (boxOK 13 2 1 2 = true) := ⟨by decide +kernel⟩
private def X341 : PLift (boxOK 13 3 1 1 = true) := ⟨by decide +kernel⟩
private def X342 : PLift (boxOK 14 1 1 1 = true) := ⟨by decide +kernel⟩
private def X343 : PLift (boxOK 14 1 1 2 = true) := ⟨by decide +kernel⟩
private def X344 : PLift (boxOK 14 1 2 1 = true) := ⟨by decide +kernel⟩
private def X345 : PLift (boxOK 14 2 1 1 = true) := ⟨by decide +kernel⟩
private def X346 : PLift (boxOK 14 3 1 1 = true) := ⟨by decide +kernel⟩
private def X347 : PLift (boxOK 15 1 1 1 = true) := ⟨by decide +kernel⟩
private def X348 : PLift (boxOK 15 1 1 2 = true) := ⟨by decide +kernel⟩
private def X349 : PLift (boxOK 15 1 2 1 = true) := ⟨by decide +kernel⟩
private def X350 : PLift (boxOK 15 2 1 1 = true) := ⟨by decide +kernel⟩
private def X351 : PLift (boxOK 16 1 1 1 = true) := ⟨by decide +kernel⟩
private def X352 : PLift (boxOK 16 2 1 1 = true) := ⟨by decide +kernel⟩
private def X353 : PLift (boxOK 17 1 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3] => boxOK b0 b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3] => decide (PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 5, 3], [3, 1, 6, 1], [3, 1, 6, 2], [3, 1, 7, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 2, 4], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 3, 3], [3, 2, 3, 4], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 4, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[3, 2, 5, 1], [3, 2, 5, 2], [3, 2, 6, 1], [3, 2, 7, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 2, 4], [3, 3, 3, 1], [3, 3, 3, 2], [3, 3, 3, 3], [3, 3, 4, 1], [3, 3, 4, 2], [3, 3, 5, 1], [3, 3, 6, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 2, 3], [3, 4, 3, 1], [3, 4, 3, 2], [3, 4, 4, 1], [3, 4, 4, 2], [3, 4, 5, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 2, 1], [3, 5, 2, 2], [3, 5, 3, 1], [3, 5, 3, 2], [3, 5, 4, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 2, 1], [3, 6, 2, 2], [3, 6, 3, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 2, 1], [3, 8, 1, 1], [3, 8, 2, 1], [3, 9, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).map (fun b3 => [3, b1, b2, b3])))

private lemma cover3 : (allB3).filter liveP = liveL0 ++ (liveL1 ++ (liveL2)) := by decide +kernel

private lemma boxv3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b1 b2 b3 < 2 * PF 3 b1 b2 b3) (hs : PF 3 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 3 b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 10 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 1 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 1 7 ≤ PF 3 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 7 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [3, b1, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b1, b2, b3] ∈ liveL0 ++ (liveL1 ++ (liveL2)) := by
    rw [← cover3]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 _ h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC1 _ h
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 6, 1], [4, 1, 6, 2], [4, 1, 7, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 1, 4], [4, 2, 1, 5], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 2, 4], [4, 2, 3, 1], [4, 2, 3, 2], [4, 2, 3, 3], [4, 2, 4, 1], [4, 2, 4, 2], [4, 2, 5, 1], [4, 2, 5, 2], [4, 2, 6, 1], [4, 3, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL4 : List (List ℕ) :=
  [[4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 1, 4], [4, 3, 2, 1], [4, 3, 3, 1], [4, 3, 4, 1], [4, 3, 5, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 1, 3], [4, 4, 1, 4], [4, 4, 2, 1], [4, 5, 1, 1], [4, 5, 1, 2], [4, 5, 1, 3], [4, 5, 2, 1], [4, 6, 1, 1], [4, 6, 1, 2], [4, 6, 2, 1], [4, 7, 1, 1], [4, 7, 1, 2], [4, 7, 2, 1], [4, 8, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 7).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [4, b1, b2, b3])))

private lemma cover4 : (allB4).filter liveP = liveL3 ++ (liveL4) := by decide +kernel

private lemma boxv4 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b1 b2 b3 < 2 * PF 4 b1 b2 b3) (hs : PF 4 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 4 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 1 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 1 1 6 ≤ PF 4 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [4, b1, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b1, b2, b3] ∈ liveL3 ++ (liveL4) := by
    rw [← cover4]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC3 _ h
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 3, 4], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 4, 3], [5, 1, 5, 1], [5, 1, 5, 2], [5, 1, 6, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 2, 1], [5, 2, 3, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 1, 4], [5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 1, 3], [5, 5, 1, 1], [5, 5, 1, 2], [5, 5, 1, 3], [5, 6, 1, 1], [5, 6, 1, 2], [5, 7, 1, 1], [5, 8, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [5, b1, b2, b3])))

private lemma cover5 : (allB5).filter liveP = liveL5 := by decide +kernel

private lemma boxv5 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b1 b2 b3 < 2 * PF 5 b1 b2 b3) (hs : PF 5 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 5 b1 b2 b3 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 1 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 9 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 1 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 1 6 ≤ PF 5 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [5, b1, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b1, b2, b3] ∈ liveL5 := by
    rw [← cover5]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 5, 1], [6, 1, 5, 2], [6, 1, 6, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 1, 4], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 1, 3], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 1, 3], [6, 5, 1, 1], [6, 5, 1, 2], [6, 6, 1, 1], [6, 6, 1, 2], [6, 7, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).map (fun b3 => [6, b1, b2, b3])))

private lemma cover6 : (allB6).filter liveP = liveL6 := by decide +kernel

private lemma boxv6 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b1 b2 b3 < 2 * PF 6 b1 b2 b3) (hs : PF 6 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 6 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 1 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 1 6 ≤ PF 6 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 6 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [6, b1, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b1, b2, b3] ∈ liveL6 := by
    rw [← cover6]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 _ hlv

private def liveL7 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 5, 1], [7, 1, 6, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 1, 4], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 1, 3], [7, 4, 1, 1], [7, 4, 1, 2], [7, 5, 1, 1], [7, 5, 1, 2], [7, 6, 1, 1], [7, 7, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b1 => (List.range' 1 6).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [7, b1, b2, b3])))

private lemma cover7 : (allB7).filter liveP = liveL7 := by decide +kernel

private lemma boxv7 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b1 b2 b3 < 2 * PF 7 b1 b2 b3) (hs : PF 7 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 7 b1 b2 b3 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 8 1 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 8 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 7 1 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 7 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 1 5 ≤ PF 7 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [7, b1, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b1, b2, b3] ∈ liveL7 := by
    rw [← cover7]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 _ hlv

private def liveL8 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 4, 1], [8, 1, 4, 2], [8, 1, 5, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 3, 1, 1], [8, 3, 1, 2], [8, 3, 1, 3], [8, 4, 1, 1], [8, 4, 1, 2], [8, 5, 1, 1], [8, 5, 1, 2], [8, 6, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [8, b1, b2, b3])))

private lemma cover8 : (allB8).filter liveP = liveL8 := by decide +kernel

private lemma boxv8 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b1 b2 b3 < 2 * PF 8 b1 b2 b3) (hs : PF 8 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 8 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 1 6 1 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 1 5 ≤ PF 8 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [8, b1, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b1, b2, b3] ∈ liveL8 := by
    rw [← cover8]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 _ hlv

private def liveL9 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 4, 1], [9, 1, 5, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 1, 3], [9, 3, 1, 1], [9, 3, 1, 2], [9, 4, 1, 1], [9, 4, 1, 2], [9, 5, 1, 1], [9, 6, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b1 => (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).map (fun b3 => [9, b1, b2, b3])))

private lemma cover9 : (allB9).filter liveP = liveL9 := by decide +kernel

private lemma boxv9 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b1 b2 b3 < 2 * PF 9 b1 b2 b3) (hs : PF 9 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 9 b1 b2 b3 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 7 1 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 7 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 1 6 1 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 6 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 1 5 ≤ PF 9 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 5 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [9, b1, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b1, b2, b3] ∈ liveL9 := by
    rw [← cover9]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 _ hlv

private def liveL10 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 2, 3], [10, 1, 3, 1], [10, 1, 3, 2], [10, 1, 4, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 1, 3], [10, 3, 1, 1], [10, 3, 1, 2], [10, 4, 1, 1], [10, 5, 1, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [10, b1, b2, b3])))

private lemma cover10 : (allB10).filter liveP = liveL10 := by decide +kernel

private lemma boxv10 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b1 b2 b3 < 2 * PF 10 b1 b2 b3) (hs : PF 10 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 10 b1 b2 b3 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 1 5 1 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 1 4 ≤ PF 10 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [10, b1, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b1, b2, b3] ∈ liveL10 := by
    rw [← cover10]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 _ hlv

private def liveL11 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 3, 1], [11, 1, 4, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 3, 1, 1], [11, 3, 1, 2], [11, 4, 1, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [11, b1, b2, b3])))

private lemma cover11 : (allB11).filter liveP = liveL11 := by decide +kernel

private lemma boxv11 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b1 b2 b3 < 2 * PF 11 b1 b2 b3) (hs : PF 11 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 11 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 5 1 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 5 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 1 5 1 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 1 5 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 1 4 ≤ PF 11 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [11, b1, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b1, b2, b3] ∈ liveL11 := by
    rw [← cover11]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 _ hlv

private def liveL12 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 1, 3], [12, 1, 2, 1], [12, 1, 2, 2], [12, 1, 3, 1], [12, 2, 1, 1], [12, 2, 1, 2], [12, 3, 1, 1], [12, 4, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).map (fun b3 => [12, b1, b2, b3])))

private lemma cover12 : (allB12).filter liveP = liveL12 := by decide +kernel

private lemma boxv12 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b1 b2 b3 < 2 * PF 12 b1 b2 b3) (hs : PF 12 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 12 b1 b2 b3 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 4 1 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 1 4 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 1 4 ≤ PF 12 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 4 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [12, b1, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b1, b2, b3] ∈ liveL12 := by
    rw [← cover12]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 _ hlv

private def liveL13 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 2, 1], [13, 1, 3, 1], [13, 2, 1, 1], [13, 2, 1, 2], [13, 3, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [13, b1, b2, b3])))

private lemma cover13 : (allB13).filter liveP = liveL13 := by decide +kernel

private lemma boxv13 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b1 b2 b3 < 2 * PF 13 b1 b2 b3) (hs : PF 13 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 13 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 4 1 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 13 4 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 1 4 1 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 13 1 4 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 1 3 ≤ PF 13 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [13, b1, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b1, b2, b3] ∈ liveL13 := by
    rw [← cover13]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 _ hlv

private def liveL14 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 1, 1, 2], [14, 1, 2, 1], [14, 2, 1, 1], [14, 3, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [14, b1, b2, b3])))

private lemma cover14 : (allB14).filter liveP = liveL14 := by decide +kernel

private lemma boxv14 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b1 b2 b3 < 2 * PF 14 b1 b2 b3) (hs : PF 14 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 14 b1 b2 b3 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 4 1 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 14 4 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 3 1 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 14 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 1 1 3 ≤ PF 14 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [14, b1, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b1, b2, b3] ∈ liveL14 := by
    rw [← cover14]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 _ hlv

private def liveL15 : List (List ℕ) :=
  [[15, 1, 1, 1], [15, 1, 1, 2], [15, 1, 2, 1], [15, 2, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).map (fun b3 => [15, b1, b2, b3])))

private lemma cover15 : (allB15).filter liveP = liveL15 := by decide +kernel

private lemma boxv15 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b1 b2 b3 < 2 * PF 15 b1 b2 b3) (hs : PF 15 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 15 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 3 1 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 15 3 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 3 1 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 15 1 3 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 15 1 1 3 ≤ PF 15 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 3 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [15, b1, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b1, b2, b3] ∈ liveL15 := by
    rw [← cover15]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 _ hlv

private def liveL16 : List (List ℕ) :=
  [[16, 1, 1, 1], [16, 2, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, fun _ h => nomatch h⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [16, b1, b2, b3])))

private lemma cover16 : (allB16).filter liveP = liveL16 := by decide +kernel

private lemma boxv16 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 16 b1 b2 b3 < 2 * PF 16 b1 b2 b3) (hs : PF 16 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 16 b1 b2 b3 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 3 1 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 16 3 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 2 1 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 16 1 2 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 16 1 1 2 ≤ PF 16 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 2 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [16, b1, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [16, b1, b2, b3] ∈ liveL16 := by
    rw [← cover16]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 _ hlv

private def liveL17 : List (List ℕ) :=
  [[17, 1, 1, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X353.down, fun _ h => nomatch h⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).map (fun b3 => [17, b1, b2, b3])))

private lemma cover17 : (allB17).filter liveP = liveL17 := by decide +kernel

private lemma boxv17 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 17 b1 b2 b3 < 2 * PF 17 b1 b2 b3) (hs : PF 17 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK 17 b1 b2 b3 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 2 1 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 17 2 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 2 1 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 17 1 2 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 17 1 1 2 ≤ PF 17 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 17 1 1 2 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  have hm : [17, b1, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩⟩
  have hlv : [17, b1, b2, b3] ∈ liveL17 := by
    rw [← cover17]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 _ hlv

private lemma box_all {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) : boxOK b0 b1 b2 b3 = true := by
  have u0 : b0 ≤ 17 := by
    by_contra hc
    have k1 : PF 18 1 1 1 ≤ PF b0 b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 18 1 1 1 * 1498331835 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1498331835 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2 b3) (2 * PF b0 b1 b2 b3) with hna | hab
  · interval_cases b0
    · exact boxv3 hb1 hb2 hb3 hna hs
    · exact boxv4 hb1 hb2 hb3 hna hs
    · exact boxv5 hb1 hb2 hb3 hna hs
    · exact boxv6 hb1 hb2 hb3 hna hs
    · exact boxv7 hb1 hb2 hb3 hna hs
    · exact boxv8 hb1 hb2 hb3 hna hs
    · exact boxv9 hb1 hb2 hb3 hna hs
    · exact boxv10 hb1 hb2 hb3 hna hs
    · exact boxv11 hb1 hb2 hb3 hna hs
    · exact boxv12 hb1 hb2 hb3 hna hs
    · exact boxv13 hb1 hb2 hb3 hna hs
    · exact boxv14 hb1 hb2 hb3 hna hs
    · exact boxv15 hb1 hb2 hb3 hna hs
    · exact boxv16 hb1 hb2 hb3 hna hs
    · exact boxv17 hb1 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 b3 q e : ℕ} (h : qsOK b0 b1 b2 b3 = true) (hq : q.Prime) (hlo : 29 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 47817 ≤ PF b0 b1 b2 b3) : caseOK b0 b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 519 := by
    by_contra hc
    have k1 : 520 * RQ 520 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 47817 * (q * RQ q) ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := by
      calc 47817 * (q * RQ q) = 47817 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 47817 * (520 * RQ 520) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 47817 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 29 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 47817 * 29 ^ 6 * RQ 29 ≤ PF b0 b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 47817 * 29 ^ 6 * RQ 29 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 29 246 2 := List.mem_range'.mpr ⟨(q - 29) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq (by omega)
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 q e : ℕ} (h : caseOK b0 b1 b2 b3 q e = true) (hs : PF b0 b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 b3 q = false) :
    (14 ≤ Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 * q ^ e))) = true) ∨
    okBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q ^ e)) (SF b0 b1 b2 b3 * sigmaPE q e) (PF b0 b1 b2 b3 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 : ℕ} (h : boxOK b0 b1 b2 b3 = true) (hs : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 ≤ SF b0 b1 b2 b3 ∨ (baseOK (PF b0 b1 b2 b3) (SF b0 b1 b2 b3) [(3, b0), (7, b1), (11, b2), (23, b3)] = true ∧ qsOK b0 b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 b3 q1 = false)
    (hlt : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 31 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 33 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 35 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 37 ≤ q5 := by omega
  have k6 := Nat.le_self_pow hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 39 ≤ q6 := by omega
  have hP := P0_le hb0 hb1 hb2 hb3
  have hPd := P0_dvd hb0 hb1 hb2 hb3
  have hPpos : 0 < PF b0 b1 b2 b3 := by omega
  have s0 : PF b0 b1 b2 b3 * 1498331835 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * 1498331835 = PF b0 b1 b2 b3 * (29 * 31 * 33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 29 ≤ q1 ^ f1 by omega)) (show 31 ≤ q2 ^ f2 by omega)) (show 33 ≤ q3 ^ f3 by omega)) (show 35 ≤ q4 ^ f4 by omega)) (show 37 ≤ q5 ^ f5 by omega)) (show 39 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 b3 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ 6 = PF b0 b1 b2 b3 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 5 = PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 47817 * 29 ≤ PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 29 ≤ q1 ^ f1 by omega)
  have M2 : 47817 * 29 * 31 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 31 ≤ q2 ^ f2 by omega)
  have M3 : 47817 * 29 * 31 * 33 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 33 ≤ q3 ^ f3 by omega)
  have M4 : 47817 * 29 * 31 * 33 * 35 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 35 ≤ q4 ^ f4 by omega)
  have M5 : 47817 * 29 * 31 * 33 * 35 * 37 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul M4 (show 37 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 b3 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1).divisors, d = SF b0 b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 525) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 937) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2197) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 8900) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 141919) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have hpos1 : 0 < PF b0 b1 b2 b3 * q1 ^ f1 := Nat.mul_pos hPpos (pow_pos z1 _)
    have hcap : ([q2, q3, q4, q5]).prod * q6 ≤ (10 ^ 21 - 1) / (PF b0 b1 b2 b3 * q1 ^ f1) := by
      rw [Nat.le_div_iff_mul_le hpos1]
      have : PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q3 * q4 * q5 * q6) ≤ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by
        calc PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q3 * q4 * q5 * q6) ≤ PF b0 b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q3 ≤ q3 ^ f3 by omega)) (show q4 ≤ q4 ^ f4 by omega)) (show q5 ≤ q5 ^ f5 by omega)) (show q6 ≤ q6 ^ f6 by omega))
          _ = PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      have e : ([q2, q3, q4, q5]).prod * q6 * (PF b0 b1 b2 b3 * q1 ^ f1) = PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * q3 * q4 * q5 * q6) := by simp only [List.prod_cons, List.prod_nil]; ring
      omega
    have bb := okBB_sound 4 (q1 + 2) _ _ _ [q2, q3, q4, q5] q6 (by omega) hbb rfl
      (by simp only [chainC]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) hcap
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil] at bb
    have hσd : ∑ x ∈ (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1).divisors, x = SF b0 b1 b2 b3 * sigmaPE q1 f1 * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
      rw [sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1) hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))) 1,
        sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1) hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))) 1,
        sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1) hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))) 1,
        sig_mul_pow (A := PF b0 b1 b2 b3 * q1 ^ f1) hp2 (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))) 1,
        hσ1]
      simp only [sigmaPE_one]
    have hdd : PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1 ∣ PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow q2 hf2)) (pow_dvd_pow q3 hf3)) (pow_dvd_pow q4 hf4)) (pow_dvd_pow q5 hf5)
    have hle := Nat.le_of_dvd hApos hdd
    refine nd_contra hdef (d := PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1) (Dvd.dvd.mul_right hdd _) (by omega) ?_
    rw [hσd]
    calc 2 * (PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ 1 * q3 ^ 1 * q4 ^ 1 * q5 ^ 1) = 2 * (PF b0 b1 b2 b3 * q1 ^ f1 * (q2 * (q3 * (q4 * (q5 * 1))))) := by ring
      _ ≤ _ := bb
      _ = _ := by ring

end Erdos470S193A201

theorem result : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  have prem0 := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S193A201.covB b0 b1 b2 b3 q1 = true
  · simp only [Erdos470S193A201.covB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    obtain ⟨hx0, hx1⟩ := hcv
    exact prem0 [(3, b0), (7, b1), (11, b2), (23, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S193A201.covB b0 b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S193A201.PF b0 b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S193A201.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S193A201.mainC hb0 hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef

end Child0

-- Adapted proof from upstream blob dd30a867f1fca41541b417b31ae37e9e765bc7e5
namespace Child1

/-
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2:
close the prefix 3^(>=3) * 7 * 11^(>=1) * 23^(>=1) with 6 remaining odd primes >= 75 (hence >= 79) below 10^21.

Every candidate is divisible by 3^2 * 7 * 11 * 23 = 15939. Proper divisors of 15939 cover
[7, sigma(15939) - 15939 - 7], leaving only the three small gaps [2, 5, 6]. Extending this
coverage across higher prime powers and the remaining tail primes restricts sigma(n) - 2n
to [2, 5, 6], and Fang's abundance, gcd, and modular excess pruning (arXiv:2207.12906) rules
out all candidates below 10^21.
-/

-- Credit: @waleed2247
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H2.lean (via LTS Wiki)

namespace Odd470Step4C
open Finset ArithmeticFunction

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x :=
        (Finset.add_sum_erase E (fun x : ℕ => x) hdE).symm
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    dsimp only [D] at hle ⊢
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    dsimp only [D] at this ⊢
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hxn | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · rw [hxn]
        exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with rfl | hxlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (_ha : 0 < a) (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  omega

-- Central coverage invariant with threshold 7 from seed 15939 = 3^2 * 7 * 11 * 23.
def Strong (n : ℕ) : Prop :=
  15939 ≤ n ∧ 3 * n ≤ 4 * (∑ d ∈ n.properDivisors, d) ∧
  Covered n.properDivisors 7 ((∑ d ∈ n.properDivisors, d) - 7)

lemma Strong.gap {n : ℕ} (h : Strong n) : GapUpTo n 7 := by
  rintro d hd
  obtain ⟨hl, hm, hc⟩ := h
  obtain ⟨hdv, _⟩ := Nat.mem_properDivisors.mp hd
  have hd2 : 2 * d ≤ n := by
    obtain ⟨a, ha⟩ := hdv
    have hh : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    simpa [ha, mul_comm d a] using Nat.mul_le_mul_right d hh
  by_cases hh : d ≤ 7
  · omega
  obtain ⟨t, ht, he⟩ := hc (d - 1) (by omega) (by omega)
  have hs : t ⊆ n.properDivisors.filter (· < d) := by
    intro x hx
    have hxle := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
    exact mem_filter.mpr ⟨ht hx, by omega⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hs
  omega

lemma Strong.mul {n q : ℕ} (h : Strong n) (hq : q.Prime)
    (budget : ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 16 * q + 40 ≤ u) : Strong (n * q) := by
  obtain ⟨u, hu, hqu, hub⟩ := budget
  have hn := h.1
  have hn0 : 0 < n := by omega
  have hu' := Nat.le_of_dvd hn0 hu
  have hp := hq.two_le
  have ht := h.2.1
  refine ⟨hn.trans (Nat.le_mul_of_pos_right _ hq.pos), ?_, ?_⟩
  · have hs := properDivisors_sum_mul_prime_ge hn0 hq
    nlinarith [Nat.mul_le_mul_left q ht]
  by_cases hd : q ∣ n
  · apply cover_raise_existing_prime hn0 hq hd h.gap h.2.2
    have huq : u ∣ ordCompl[q] n := by
      have hh := (hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right (n.factorization q)
      exact hh.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hu)
    have hmem := Nat.mem_divisors.mpr ⟨huq, (Nat.ordCompl_pos q hn0.ne').ne'⟩
    have := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hmem
    omega
  · apply cover_mul_fresh_prime hn0 hq hd h.gap h.2.2
    · omega
    · nlinarith

lemma Strong.times {n m : ℕ} (h : Strong n) (hm : 0 < m)
    (budget : ∀ q : ℕ, q.Prime → q ∣ m → ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 16 * q + 40 ≤ u) :
    Strong (n * m) := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simpa
  | prime_mul q k hq ih =>
    have hk := ih (Nat.pos_of_mul_pos_left hm)
      (fun p hp hpk => budget p hp (dvd_mul_of_dvd_right hpk q))
    obtain ⟨u, hu, hqu, hub⟩ := budget q hq (dvd_mul_right q k)
    rw [mul_comm q k, ← mul_assoc]
    exact hk.mul hq ⟨u, dvd_mul_of_dvd_left hu k, hqu, hub⟩

lemma Strong.power {n p e : ℕ} (h : Strong n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hb : 16 * p + 40 ≤ n) : Strong (n * p ^ e) := by
  apply h.times (pow_pos hp.pos _)
  intro q hq hqe
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqe)
  subst q
  exact ⟨n, dvd_refl _, hpn, hb⟩

lemma base_sum : ∑ d ∈ Nat.properDivisors 15939, d = 14013 := by
  have h : sigma 1 15939 = 29952 := by
    rw [show (15939 : ℕ) = 3^2 * (7^1 * (11^1 * 23^1)) by decide]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^1 * (11^1 * 23^1))),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7^1) (11^1 * 23^1)),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11^1) (23^1)),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.add_right_cancel (h.trans (by decide : (29952 : ℕ) = 14013 + 15939))

def seed : List ℕ := [1, 3, 7, 9, 11, 21, 23]
def extra : List ℕ :=
  [33, 63, 69, 77, 99, 161, 207, 231, 253, 483, 693, 759, 1449, 1771, 2277, 5313]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma base_strong : Strong 15939 := by
  unfold Strong
  rw [base_sum]
  refine ⟨by decide, by decide, ?_⟩
  have hseed : Covered seed.toFinset 7 68 :=
    cover_of_bitIntervalOk (by decide) (by decide +kernel)
  have hc := cover_of_growIntervalOk (ws := extra) (by decide +kernel) hseed (by decide +kernel)
  have sub : (seed ++ extra).toFinset ⊆ Nat.properDivisors 15939 := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    exact (show ∀ x ∈ seed ++ extra, x ∣ 15939 ∧ x < 15939 by decide +kernel) x
      (List.mem_toFinset.mp hx)
  intro x hl hu
  obtain ⟨t, ht, he⟩ := hc x hl (hu.trans (by decide))
  exact ⟨t, ht.trans sub, he⟩

def holes : List ℕ := [2, 5, 6]

def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _, _ => 0
  | k + 1, a, b, x, y, neg =>
    if b = 0 then (if neg then x else m - x)
    else coeff m k b (a % b) y (x + a / b * y) (!neg)

def outside (b s g w e : ℕ) : Bool :=
  e % g != 0 || decide (10^21 * g ≤ b * (w * e % s))

def reject (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  let w := coeff s 100 s (2 * b) 0 1 true
  (2 * b * w + g) % s == 0 && holes.all (outside b s g w)

def common (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  !(holes.any fun e => e % g == 0)

def cut (b s r p : ℕ) : Bool :=
  decide (10^21 ≤ b * p ^ r) || decide (s * p ^ r ≤ 2 * b * (p - 1) ^ r)

def powers (b s p low : ℕ) (step : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, v, t =>
    let z := v * p
    let u := t * p + 1
    let x := b * z
    let y := s * u
    decide (10^21 ≤ x * low) ||
      (step x y && powers b s p low step k z u)

def scan (b s r : ℕ) (step : ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => cut b s (r + 1) 2600
  | p :: ps =>
    cut b s (r + 1) p ||
    (powers b s p (p ^ r) (fun x y => step x y ps) 71 1 1 && scan b s r step ps)

def run : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | r + 1, b, s, ps =>
    decide (2 * b ≤ s) || common b s ||
    (decide (r ≤ 1) && reject b s) ||
    scan b s r (run r) ps

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e * p + 1

def fixedSpec (r minLo : ℕ) (ps : List ℕ) : List (ℕ × ℕ × Bool) → ℕ → ℕ → Bool
  | [], b, s => run r b s ps
  | (q, e0, exact) :: qs, b, s =>
    if exact then
      fixedSpec r minLo ps qs (b * q ^ e0) (s * geom q e0)
    else
      let low := (qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r
      powers b s q low (fixedSpec r minLo ps qs) 71 (q ^ (e0 - 1)) (geom q (e0 - 1))

def factor40 : ℕ := 815915283247897734345611269596115894272000000000
def list_main : List ℕ :=
  [
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
   443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
   647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
   863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
   1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201,
   1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
   1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
   1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
   1667, 1669, 1681, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1763, 1777,
   1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1849, 1861, 1867, 1871, 1873, 1877, 1879, 1889,
   1901, 1907, 1913, 1927, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
   2017, 2021, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
   2131, 2137, 2141, 2143, 2153, 2161, 2173, 2179, 2203, 2207, 2209, 2213, 2221, 2237, 2239, 2243,
   2251, 2267, 2269, 2273, 2279, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351,
   2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2419, 2423, 2437, 2441, 2447, 2459,
   2467, 2473, 2477, 2491, 2501, 2503, 2521, 2531, 2537, 2539, 2543, 2549, 2551, 2557, 2579, 2591,
   2593]

def valF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * valF xs

def sumF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => geom p e * sumF xs

def Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) ∧ xs.Pairwise (fun a b => a.1 < b.1)

lemma Valid.tail {a : ℕ × ℕ} {xs : List (ℕ × ℕ)} (h : Valid (a :: xs)) : Valid xs :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.2).2⟩

lemma Valid.lo {p e : ℕ} {xs : List (ℕ × ℕ)} (h : Valid ((p, e) :: xs)) :
    ∀ x ∈ xs, p + 1 ≤ x.1 := (List.pairwise_cons.mp h.2).1

lemma valF_map (xs : List (ℕ × ℕ)) :
    valF xs = (xs.map fun (p, e) => p ^ e).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [valF, ih]

lemma geom_eq_sum (p e : ℕ) : geom p e = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom_sum_succ, ← ih, geom, Nat.mul_comm p]

lemma geom_step (p i : ℕ) : geom p (i + 1) = geom p i * p + 1 := rfl

lemma geom_lb (p i : ℕ) : p ^ i ≤ geom p i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, pow_succ]
    exact le_trans (Nat.mul_le_mul_right p ih) (Nat.le_succ _)

lemma Valid.sigma {xs : List (ℕ × ℕ)} (h : Valid xs) : sigma 1 (valF xs) = sumF xs := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    have hp : p.Prime := (h.1 _ (.head _)).1
    have hc : p.Coprime (valF xs) := by
      rw [valF_map]
      apply Nat.coprime_list_prod_right_iff.mpr
      intro z hz
      obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp hz
      have hq' : q.Prime := (h.tail.1 _ hq).1
      have hlt : p < q := h.lo _ hq
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd))).pow_right f
    rw [valF, sumF, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
      sigma_one_apply_prime_pow hp, ← geom_eq_sum, ih h.tail]

lemma sumF_lb (xs : List (ℕ × ℕ)) : valF xs ≤ sumF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a
    rw [valF, sumF]
    exact Nat.mul_le_mul (geom_lb _ _) ih

lemma Valid.min {xs : List (ℕ × ℕ)} (h : Valid xs) :
    (xs.map Prod.fst).prod ≤ valF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨hp, he⟩ := h.1 (p, e) (.head _)
    have hl : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    rw [pow_one] at hl
    rw [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul hl (ih h.tail)

lemma Valid.bounds {xs : List (ℕ × ℕ)} (h : Valid xs) {p : ℕ} (hp : 2 ≤ p)
    (lo : ∀ a ∈ xs, p ≤ a.1) :
    p ^ xs.length ≤ valF xs ∧ sumF xs * (p - 1) ^ xs.length ≤ valF xs * p ^ xs.length := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨q, e⟩ := a
    have hpq : p ≤ q := lo _ (.head _)
    have he : 1 ≤ e := (h.1 _ (.head _)).2
    have hq : 1 ≤ q := by omega
    obtain ⟨hb, hs⟩ := ih h.tail (fun a ha => lo a (.tail _ ha))
    have hg : geom q e * (q - 1) ≤ q ^ e * q := by
      rw [geom_eq_sum, geom_sum_mul_of_one_le hq, pow_succ]
      exact Nat.sub_le _ _
    have hg' : geom q e * (p - 1) ≤ q ^ e * p := by
      have hh := Nat.mul_le_mul_right (q - p) (geom_lb q e)
      rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hg ⊢
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
      have h2 := Nat.mul_le_mul_left (geom q e) hpq
      have h3 := Nat.mul_le_mul_left (q ^ e) hpq
      omega
    have hqe : q ≤ q ^ e := by simpa using (Nat.pow_le_pow_right hq he : q ^ 1 ≤ q ^ e)
    simp only [valF, sumF, List.length_cons, pow_succ]
    constructor
    · rw [mul_comm (p ^ xs.length)]
      exact Nat.mul_le_mul (hpq.trans hqe) hb
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul hg' hs

structure Live (b s : ℕ) (xs : List (ℕ × ℕ)) : Prop where
  valid : Valid xs
  pos : 0 < b
  cap : b * valF xs < 10^21
  tiny : ∃ e ∈ holes, s * sumF xs = 2 * (b * valF xs) + e

lemma Live.tail {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) :
    Live (b * p ^ i) (s * geom p i) xs := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  refine ⟨h.valid.tail, Nat.mul_pos h.pos (pow_pos hp.pos _), ?_, ?_⟩
  · rw [mul_assoc]
    exact h.cap
  · obtain ⟨e, he, eq⟩ := h.tiny
    exact ⟨e, he, by rw [mul_assoc, mul_assoc b]; exact eq⟩

lemma Live.uncommon {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    common b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have hg := Nat.gcd_dvd_left (2 * b) s
  have hg' := Nat.gcd_dvd_right (2 * b) s
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  simp only [common, Bool.not_eq_false', List.any_eq_true, beq_iff_eq]
  exact ⟨e, he, Nat.mod_eq_zero_of_dvd he'⟩

lemma Live.accept {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    reject b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  let g := Nat.gcd (2 * b) s
  let w := coeff s 100 s (2 * b) 0 1 true
  have hg : g ∣ 2 * b := Nat.gcd_dvd_left _ _
  have hg' : g ∣ s := Nat.gcd_dvd_right _ _
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' : g ∣ e := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  apply Bool.eq_false_iff.mpr
  intro hr
  simp only [reject, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
  have hm : 2 * b * w + g ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hr.1)
  have hn : 2 * b * valF xs + e ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr
    ⟨sumF xs, by rw [Nat.mul_assoc]; exact eq.symm⟩
  have hc : w * e ≡ g * valF xs [MOD s] := by
    have hh := (hn.mul_left w).trans (by simpa using (hm.mul_right (valF xs)).symm :
      w * 0 ≡ (2 * b * w + g) * valF xs [MOD s])
    rw [mul_add, add_mul, show w * (2 * b * valF xs) = 2 * b * w * valF xs by ac_rfl] at hh
    exact Nat.ModEq.add_left_cancel' _ hh
  have hl : w * e % s ≤ g * valF xs := le_trans hc.le (Nat.mod_le _ _)
  have ht : outside b s g w e = true := hr.2 e he
  simp only [outside, Nat.mod_eq_zero_of_dvd he', bne_self_eq_false, Bool.false_or,
    decide_eq_true_eq] at ht
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left s (Nat.mul_pos (by decide) h.pos)
  have hb := ht.trans (Nat.mul_le_mul_left b hl)
  rw [mul_left_comm b g, mul_comm (10^21)] at hb
  exact (Nat.mul_lt_mul_of_pos_left h.cap hg0).not_ge hb

lemma Live.def {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) (hb : 10 ≤ b) :
    s < 2 * b := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have he' : e ≤ 6 := by simp [holes] at he; omega
  have hi : 0 < i := (h.valid.1 _ (.head _)).2
  have hpos : 1 ≤ valF xs :=
    le_trans (List.prod_pos (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact (h.valid.tail.1 a ha).1.pos)) h.valid.tail.min
  have hh : p ^ i + 1 ≤ geom p i := by
    obtain _ | i := i
    · omega
    rw [geom_step, pow_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (geom_lb _ _)) _
  have hs : valF ((p, i) :: xs) + 1 ≤ sumF ((p, i) :: xs) := by
    rw [valF, sumF]
    have := Nat.mul_le_mul hh (sumF_lb xs)
    rw [add_mul, one_mul] at this
    omega
  by_contra! hle
  have hh' := Nat.mul_le_mul hle hs
  rw [eq, mul_add, mul_one, mul_assoc] at hh'
  omega

lemma Live.nocut {b s p : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs)
    (hp : 2 ≤ p) (lo : ∀ a ∈ xs, p ≤ a.1) : cut b s xs.length p = false := by
  obtain ⟨hv, hs⟩ := h.valid.bounds hp lo
  have h1 := lt_of_le_of_lt (Nat.mul_le_mul_left b hv) h.cap
  obtain ⟨e, he, eq⟩ := h.tiny
  have he' : 0 < e := by simp [holes] at he; omega
  have h2 : 2 * b * (p - 1) ^ xs.length < s * p ^ xs.length := by
    have ht : 2 * b * valF xs < s * sumF xs := by rw [eq, mul_assoc]; omega
    have hp' : 0 < (p - 1) ^ xs.length := pow_pos (by omega) _
    have hl := (Nat.mul_lt_mul_of_pos_right ht hp').trans_le
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left s hs :
        s * sumF xs * (p - 1) ^ xs.length ≤ s * (valF xs * p ^ xs.length))
    rw [mul_right_comm (2 * b), mul_comm (valF xs) (p ^ xs.length), ← mul_assoc s] at hl
    exact lt_of_mul_lt_mul_right hl (Nat.zero_le _)
  simp only [cut, decide_eq_false h1.not_ge, decide_eq_false h2.not_ge, Bool.false_or]

lemma powers_extract_from {b s p u e0 i : ℕ} {step : ℕ → ℕ → Bool} (hp : 0 < p)
    (he0 : 1 ≤ e0) (hi : e0 ≤ i) (live : b * p ^ i * u < 10^21)
    (h : powers b s p u step 71 (p ^ (e0 - 1)) (geom p (e0 - 1)) = true) :
    step (b * p ^ i) (s * geom p i) = true := by
  suffices aux : ∀ fuel done : ℕ, done < i →
      powers b s p u step fuel (p ^ done) (geom p done) = true →
      step (b * p ^ i) (s * geom p i) = true by
    exact aux 71 (e0 - 1) (by omega) h
  intro fuel
  induction fuel with
  | zero => simp [powers]
  | succ k ih =>
    intro d hd ok
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right u
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp hd))) live
    rw [powers, ← pow_succ, ← geom_step, decide_eq_false hh.not_ge, Bool.false_or,
      Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show d + 1 ≤ i from hd) with he | hl
    · exact he ▸ ok.1
    · exact ih _ hl ok.2

lemma powers_extract {b s p u i : ℕ} {step : ℕ → ℕ → Bool} (hp : 0 < p)
    (hi : 0 < i) (live : b * p ^ i * u < 10^21)
    (h : powers b s p u step 71 1 1 = true) :
    step (b * p ^ i) (s * geom p i) = true :=
  powers_extract_from hp (e0 := 1) le_rfl hi live (by simpa [geom] using h)

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x :: ps)) :
    Atlas (x + 1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩

theorem Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le

def sieve (a : ℕ) := (List.range' a (2600 - a)).filter fun n => n.gcd factor40 == 1

lemma sieve_sound {a : ℕ} (ha : 41 ≤ a) (hh : a ≤ 2600) : Atlas a 2600 (sieve a) := by
  refine ⟨hh, ?_, ?_, ?_⟩
  · intro p hp hl ht
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr ⟨hl, by omega⟩, ?_⟩
    rw [beq_iff_eq, show factor40 = Nat.factorial 40 by decide +kernel]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := hp.dvd_factorial.mp hd; omega)
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    obtain ⟨hl, ht⟩ := List.mem_range'_1.mp (List.mem_filter.mp hp).1
    exact ⟨hl, by omega⟩

lemma scan_extract {b s p i r lo : ℕ} {xs : List (ℕ × ℕ)} {ps : List ℕ}
    (h : Live b s ((p, i) :: xs)) (hlen : xs.length = r) (ha : Atlas lo 2600 ps)
    (hl : lo ≤ p) (hlo : 2 ≤ lo) {step : ℕ → ℕ → List ℕ → Bool}
    (hscan : scan b s r step ps = true) :
    ∃ qs, Atlas (p + 1) 2600 qs ∧ step (b * p ^ i) (s * geom p i) qs = true := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  have hi : 0 < i := (h.valid.1 _ (.head _)).2
  have hmin : ∀ a ∈ xs, p ≤ a.1 := fun a ha => Nat.le_trans (Nat.le_succ p) (h.valid.lo a ha)
  subst r
  induction ps generalizing lo with
  | nil =>
    have hh : 2600 ≤ p := ha.head_le hp hl
    have hc := h.nocut (by decide : 2 ≤ 2600) (by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh
      · exact hh.trans (hmin _ hm))
    rw [List.length_cons] at hc
    rw [scan, hc] at hscan
    contradiction
  | cons q qs ih =>
    have hh : q ≤ p := ha.head_le hp hl
    have hq := (ha.bounds q (.head _)).1
    have hc := h.nocut (hlo.trans hq) (by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh
      · exact hh.trans (hmin _ hm))
    rw [List.length_cons] at hc
    rw [scan, hc, Bool.false_or, Bool.and_eq_true] at hscan
    rcases eq_or_lt_of_le hh with eq | ht
    · subst q
      have hcap := h.tail.cap
      have hlow := (h.valid.tail.bounds hp.two_le hmin).1
      exact ⟨qs, ha.tail, powers_extract hp.pos hi
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ hlow) hcap) hscan.1⟩
    · exact ih ha.tail ht (by omega) hscan.2

lemma run_sound {r b s lo : ℕ} {xs : List (ℕ × ℕ)} {ps : List ℕ}
    (h : Live b s xs) (hb : 10 ≤ b) (hlen : xs.length = r) (ha : Atlas lo 2600 ps)
    (hlo : 2 ≤ lo) (hl : ∀ a ∈ xs, lo ≤ a.1) (hr : run r b s ps = true) : False := by
  induction r generalizing b s lo xs ps with
  | zero => simp [run] at hr
  | succ r ih =>
    obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
    · simp at hlen
    have hp : p.Prime := (h.valid.1 _ (.head _)).1
    have hh := h.def hb
    rw [run, decide_eq_false hh.not_ge, h.uncommon, h.accept] at hr
    simp only [Bool.and_false, Bool.false_or] at hr
    obtain ⟨qs, hat, hgo⟩ := scan_extract h (by simpa using hlen : xs.length = r) ha
      (hl _ (.head _)) hlo hr
    exact ih h.tail (hb.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)))
      (by simpa using hlen) hat (by have := hp.two_le; omega) h.valid.lo hgo

lemma valF_append (xs ys : List (ℕ × ℕ)) :
    valF (xs ++ ys) = valF xs * valF ys := by
  simp only [valF_map, List.map_append, List.prod_append]

lemma Valid.left {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid xs :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), (List.pairwise_append.mp h.2).1⟩

lemma Valid.right {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid ys :=
  ⟨fun a ha => h.1 a (List.mem_append_right _ ha), (List.pairwise_append.mp h.2).2.1⟩

lemma Valid.fresh {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) (a : ℕ × ℕ) (ha : a ∈ ys) :
    ¬ a.1 ∣ valF xs := by
  have hp := (h.right.1 _ ha).1
  apply hp.coprime_iff_not_dvd.mp
  rw [valF_map]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro t ht
  obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp ht
  have hq' : q.Prime := (h.left.1 _ hq).1
  have hlt : q < a.1 := (List.pairwise_append.mp h.2).2.2 _ hq _ ha
  exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd).symm)).pow_right f

def SlotFit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ 1 ≤ s.2.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

lemma specs_prod_le_valF {specs : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (hfit : List.Forall₂ SlotFit specs xs) :
    (specs.map fun (p, e, _) => p ^ e).prod ≤ valF xs := by
  induction hfit with
  | nil => simp [valF]
  | @cons s x qs xs' hx _ ih =>
    obtain ⟨q, e0, ex⟩ := s
    obtain ⟨p, i⟩ := x
    obtain ⟨hp, heq, _, hle, _⟩ := hx
    dsimp only at hp heq hle
    subst p
    simp only [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hle) ih

lemma fixedSpec_sound {r minLo b s : ℕ} {ps : List ℕ} {specs : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)}
    (hfit : List.Forall₂ SlotFit specs xs)
    (h : Live b s (xs ++ ys))
    (hb : 10 ≤ b * valF xs)
    (ha : Atlas minLo 2600 ps) (hlo : 2 ≤ minLo) (hlen : ys.length = r)
    (hl : ∀ a ∈ ys, minLo ≤ a.1)
    (hr : fixedSpec r minLo ps specs b s = true) : False := by
  induction hfit generalizing b s with
  | nil =>
    simp only [List.nil_append] at h
    simp only [valF, mul_one] at hb
    simp only [fixedSpec] at hr
    exact run_sound h hb hlen ha hlo hl hr
  | @cons s0 x0 qs xs' hx hrest ih =>
    obtain ⟨q, e0, ex⟩ := s0
    obtain ⟨p, i⟩ := x0
    obtain ⟨hp, heq, he0, hi, hex⟩ := hx
    dsimp only at hp heq he0 hi hex
    subst p
    rw [List.cons_append] at h
    have hb' : 10 ≤ b * q ^ i * valF xs' := by
      simpa only [valF, mul_assoc] using hb
    cases ex with
    | true =>
      have hi_eq : e0 = i := hex rfl
      subst i
      simp only [fixedSpec, ↓reduceIte] at hr
      exact ih h.tail hb' hr
    | false =>
      simp only [fixedSpec, Bool.false_eq_true, ↓reduceIte] at hr
      have hspecs_le : (qs.map fun (p, e, _) => p ^ e).prod ≤ valF xs' :=
        specs_prod_le_valF hrest
      have hys_le : minLo ^ r ≤ valF ys := by
        rw [← hlen]
        exact (h.tail.valid.right.bounds hlo hl).1
      have hlow : (qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r ≤ valF (xs' ++ ys) := by
        rw [valF_append]
        exact Nat.mul_le_mul hspecs_le hys_le
      have hcap : b * q ^ i * ((qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r) < 10^21 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left (b * q ^ i) hlow) h.tail.cap
      have hh := powers_extract_from hp.pos he0 hi hcap hr
      exact ih h.tail hb' hh

lemma room {n p k : ℕ} (hn : 47817 ≤ n) (hp : 60 ≤ p)
    (floor : 750000000000000 ≤ n * 60 ^ (k + 1)) (bound : n * p ^ (k + 1) < 10^21) :
    16 * p + 40 ≤ n := by
  by_cases hk : k < 4
  · interval_cases k
    · norm_num at floor bound
      by_contra! h
      have hn' : 12500000000000 ≤ n := by omega
      have hp' : 781249999998 ≤ p := by omega
      have := Nat.mul_le_mul hn' hp'
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 208333333334 ≤ n := by omega
      have hp' : 13020833331 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 2)
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 3472222223 ≤ n := by omega
      have hp' : 217013887 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 3)
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 57870371 ≤ n := by omega
      have hp' : 3616896 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 4)
      omega
  · have hh := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ k + 1)
    by_contra! h
    have ht : 2987 ≤ p := by omega
    have := Nat.mul_le_mul hn ((Nat.pow_le_pow_left ht 5).trans hh)
    omega

lemma Strong.grow {n : ℕ} {xs : List (ℕ × ℕ)} (h : Strong n)
    (hv : Valid xs) (hl : ∀ a ∈ xs, 60 ≤ a.1)
    (hf : ∀ a ∈ xs, ¬ a.1 ∣ n) (hn : 47817 ≤ n)
    (floor : 750000000000000 ≤ n * 60 ^ xs.length) (bound : n * valF xs < 10^21) :
    Strong (n * valF xs) := by
  induction xs generalizing n with
  | nil => simpa [valF]
  | cons a xs ih =>
    obtain ⟨p, i⟩ := a
    have hp : p.Prime := (hv.1 _ (.head _)).1
    have hi : 1 ≤ i := (hv.1 _ (.head _)).2
    have hp60 : 60 ≤ p := hl _ (.head _)
    have hmin : ∀ a ∈ (p, i) :: xs, p ≤ a.1 := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact Nat.le_of_lt (hv.lo _ hb)
    have hroom := room hn hp60 floor (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hv.bounds hp.two_le hmin).1) bound)
    have hpow : 60 ≤ p ^ i := hp60.trans (by simpa using (Nat.pow_le_pow_right hp.pos hi))
    rw [valF, ← mul_assoc] at bound ⊢
    refine ih (h.power hp (hf _ (.head _)) hroom) hv.tail
      (fun a ha => hl a (.tail _ ha)) ?_ (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))) ?_ bound
    · intro a ha hd
      have ha' := (hv.tail.1 a ha).1
      rcases ha'.dvd_mul.mp hd with hd | hd
      · exact hf a (.tail _ ha) hd
      · have he := (Nat.prime_dvd_prime_iff_eq ha' hp).mp (ha'.dvd_of_dvd_pow hd)
        exact (Nat.ne_of_lt (hv.lo _ ha)) he.symm
    · rw [List.length_cons, pow_succ', ← mul_assoc] at floor
      exact floor.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hpow))

lemma small_budget {q : ℕ} (hq : q ∈ [3, 7, 11, 23]) :
    ∃ u, u ∣ (15939 : ℕ) ∧ ¬ q ∣ u ∧ 16 * q + 40 ≤ u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨1771, by decide⟩
  · exact ⟨2277, by decide⟩
  · exact ⟨1449, by decide⟩
  · exact ⟨693, by decide⟩

lemma core {a b c d : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Strong (3 ^ a * (7 ^ b * (11 ^ c * 23 ^ d))) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show 3 ^ (a' + 2) * (7 ^ (b' + 1) * (11 ^ (c' + 1) * 23 ^ (d' + 1))) =
    15939 * (3 ^ a' * (7 ^ b' * (11 ^ c' * 23 ^ d'))) by ring]
  apply base_strong.times (by positivity)
  intro q hq hdiv
  apply small_budget
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hdiv
  rcases hdiv with h | h | h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h)))
  · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h))))
  · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow h))))

lemma base_dvd {a b c d : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    15939 ∣ 3 ^ a * (7 ^ b * (11 ^ c * 23 ^ d)) := by
  rw [show (15939 : ℕ) = 3^2 * (7^1 * (11^1 * 23^1)) by decide]
  exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha)
    (Nat.mul_dvd_mul (pow_dvd_pow 7 hb)
      (Nat.mul_dvd_mul (pow_dvd_pow 11 hc) (pow_dvd_pow 23 hd)))

lemma Strong.small {n : ℕ} (h : Strong n) (hd : 15939 ∣ n) (hw : n.Weird) :
    (sigma 1 n - 2 * n) ∈ holes := by
  rw [sigma_one_apply]
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  have hn := h.1
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  have ht := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  by_cases hh : 7 ≤ e
  · obtain ⟨t, hsub, he⟩ := h.2.2 e hh (by unfold e; omega)
    exact (hw.2 (pseudoperfect_of_excess_subset hw.1 hsub he)).elim
  by_contra hbad
  have hok : (subsetBits seed).testBit e = true := by
    have table : ∀ x : Fin 7, x.val ∉ holes → (subsetBits seed).testBit x.val = true := by
      decide +kernel
    exact table ⟨e, by omega⟩ hbad
  obtain ⟨t, hsub, he⟩ := testBit_subsetBits (by decide : seed.Nodup) hok
  apply hw.2
  apply pseudoperfect_of_excess_subset hw.1 _ he
  intro x hx
  have hx' := List.mem_toFinset.mp (hsub hx)
  obtain ⟨hx1, hx2⟩ := (show ∀ x ∈ seed, x ∣ 15939 ∧ x < 15939 by decide) x hx'
  exact Nat.mem_properDivisors.mpr ⟨hx1.trans hd, hx2.trans_le hn⟩

lemma tail_data {ys : List (ℕ × ℕ)} {lo : ℕ}
    (h : ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo) : ∀ a ∈ ys, lo ≤ a.1 ∧ 0 < a.2 := by
  induction ys generalizing lo with
  | nil => simp
  | cons a ys ih =>
    rw [List.foldr_cons] at h
    obtain ⟨hl, -, -, -, he, ht⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hl, he⟩
    · obtain ⟨h1, h2⟩ := ih ht _ hb
      exact ⟨by omega, h2⟩

lemma live_of_pre {pre ys : List (ℕ × ℕ)}
    (hstrong0 : Strong (valF pre)) (hdvd0 : 15939 ∣ valF pre)
    (hn0 : 47817 ≤ valF pre) (hfloor : 750000000000000 ≤ valF pre * 60 ^ ys.length)
    (hl : ∀ x ∈ ys, 60 ≤ x.1) (hv : Valid (pre ++ ys))
    (hcap : valF (pre ++ ys) < 10^21) (hw : (valF (pre ++ ys)).Weird) :
    Live 1 1 (pre ++ ys) := by
  have hstrong : Strong (valF (pre ++ ys)) := by
    rw [valF_append] at hcap ⊢
    exact hstrong0.grow hv.right hl hv.fresh hn0 hfloor hcap
  have hsmall : (sigma 1 (valF (pre ++ ys)) - 2 * valF (pre ++ ys)) ∈ holes := by
    apply hstrong.small _ hw
    rw [valF_append]
    exact dvd_mul_of_dvd_left hdvd0 _
  have he : 2 * valF (pre ++ ys) < sigma 1 (valF (pre ++ ys)) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  refine ⟨hv, by decide, by simpa using hcap,
    sigma 1 (valF (pre ++ ys)) - 2 * valF (pre ++ ys), hsmall, ?_⟩
  rw [one_mul, one_mul, ← hv.sigma]
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma table_main : Atlas 79 2600 list_main := by
  rw [show list_main = sieve 79 by decide +kernel]
  exact sieve_sound (by decide) (by decide)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma checked_main :
    fixedSpec 6 79 list_main [(3, 3, false), (7, 1, true), (11, 1, false), (23, 1, false)] 1 1 = true := by
  decide +kernel

end Odd470Step4C

open Odd470Step4C

theorem result : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2]
  intro xs ys ⟨hslots, hys, hlen⟩ hpair hcap hw _
  rcases xs with _ | ⟨⟨p0, a⟩, _ | ⟨⟨p1, b⟩, _ | ⟨⟨p2, c⟩, _ | ⟨⟨p3, d⟩, _ | ⟨x5, xt⟩⟩⟩⟩⟩ <;> simp at hslots
  obtain ⟨⟨hp0, rfl, ha⟩, ⟨hp1, rfl, _, rfl⟩, ⟨hp2, rfl, hc⟩, ⟨hp3, rfl, hd⟩⟩ := hslots
  let pre : List (ℕ × ℕ) := [(3, a), (7, 1), (11, c), (23, d)]
  have hv : Valid (pre ++ ys) := by
    refine ⟨fun x hx => ⟨hpair.1 x hx, ?_⟩, hpair.2⟩
    simp only [pre, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx
    · omega
    · decide
    · omega
    · omega
    · exact (tail_data hys _ hx).2
  have hl_min : ∀ x ∈ ys, 79 ≤ x.1 := by
    intro x hx
    have hx_lo := (tail_data hys _ hx).1
    have hxp : x.1.Prime := (hv.right.1 x hx).1
    have h75 : x.1 ≠ 75 := fun h => (by decide : ¬ Nat.Prime 75) (h ▸ hxp)
    have h76 : x.1 ≠ 76 := fun h => (by decide : ¬ Nat.Prime 76) (h ▸ hxp)
    have h77 : x.1 ≠ 77 := fun h => (by decide : ¬ Nat.Prime 77) (h ▸ hxp)
    have h78 : x.1 ≠ 78 := fun h => (by decide : ¬ Nat.Prime 78) (h ▸ hxp)
    omega
  have hl60 : ∀ x ∈ ys, 60 ≤ x.1 := fun x hx => le_trans (by decide) (hl_min x hx)
  have hn_eq : (((pre ++ ys).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod) = valF (pre ++ ys) := by
    rw [← valF_map]
  change ((pre ++ ys).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod < 10 ^ 21 at hcap
  change ((pre ++ ys).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.Weird at hw
  rw [hn_eq] at hcap hw
  have hstrong0 : Strong (valF pre) := by
    simp only [pre, valF, mul_one]
    exact core (le_trans (by decide) ha) le_rfl hc hd
  have hdvd0 : 15939 ∣ valF pre := by
    simp only [pre, valF, mul_one]
    exact base_dvd (le_trans (by decide) ha) le_rfl hc hd
  have hfit : List.Forall₂ SlotFit [(3, 3, false), (7, 1, true), (11, 1, false), (23, 1, false)] pre :=
    .cons ⟨hp0, rfl, by decide, ha, fun h => by cases h⟩
      (.cons ⟨hp1, rfl, by decide, by decide, fun _ => rfl⟩
        (.cons ⟨hp2, rfl, by decide, hc, fun h => by cases h⟩
          (.cons ⟨hp3, rfl, by decide, hd, fun h => by cases h⟩ .nil)))
  have hn0 : 47817 ≤ valF pre :=
    le_trans (by decide : 47817 ≤ ([(3, 3, false), (7, 1, true), (11, 1, false), (23, 1, false)].map fun (p, e, _) => p ^ e).prod) (specs_prod_le_valF hfit)
  have hfloor : 750000000000000 ≤ valF pre * 60 ^ ys.length := by
    rw [hlen]
    exact le_trans (by decide : 750000000000000 ≤ 47817 * 60 ^ 6) (Nat.mul_le_mul_right _ hn0)
  have hlive : Live 1 1 (pre ++ ys) :=
    live_of_pre hstrong0 hdvd0 hn0 hfloor hl60 hv hcap hw
  have hb10 : 10 ≤ 1 * valF pre := by omega
  exact fixedSpec_sound hfit hlive hb10 table_main (by decide) hlen hl_min checked_main

end Child1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.main Child0.result Child1.result

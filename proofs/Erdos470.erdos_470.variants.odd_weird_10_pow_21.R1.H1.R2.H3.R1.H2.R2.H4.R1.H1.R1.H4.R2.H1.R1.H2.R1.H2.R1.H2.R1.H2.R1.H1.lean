import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Erdos470BatchW2_8

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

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
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt (by omega) e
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
    calc (sigmaPE p e * (b - 1)) * p = sigmaPE p e * ((b - 1) * p) := by ring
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

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬ p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : C ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih hstep'

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hexp : p * (C + 1) = p * C + p := by ring
  have hpC : p ≤ p * C := Nat.le_mul_of_pos_right p hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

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

private def divs315 : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private lemma base315_cover_small :
    ∀ t, 3 ≤ t → t ≤ 306 → ∃ T ⊆ divs315.toFinset, ∑ d ∈ T, d = t := by
  have hnd : nodupBool divs315 = true := by decide
  have hvalid := validIvs_subsetSumIvs divs315 (nodup_of_nodupBool hnd)
  have hcov : (subsetSumIvs divs315).any (fun iv => decide (iv.1 ≤ 3) && decide (306 ≤ iv.2)) = true := by
    decide +kernel
  obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
  rw [Bool.and_eq_true] at hcond
  intro t ht1 ht2
  exact hvalid iv hiv t (le_trans (of_decide_eq_true hcond.1) ht1) (le_trans ht2 (of_decide_eq_true hcond.2))

private lemma base315_b_cover {b : ℕ} (hb : b ∈ ([0, 1, 3, 4, 5, 6] : List ℕ)) :
    ∃ U ⊆ divs315.toFinset, ∑ d ∈ U, d = b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by intro x hx; rw [Finset.mem_singleton.mp hx, List.mem_toFinset]; decide, by simp⟩
  · exact base315_cover_small 3 (by decide) (by decide)
  · exact base315_cover_small 4 (by decide) (by decide)
  · exact base315_cover_small 5 (by decide) (by decide)
  · exact base315_cover_small 6 (by decide) (by decide)

private def resCovered315 (p q : ℕ) : Bool :=
  (List.range p).all fun r =>
    ([0, 1, 3, 4, 5, 6] : List ℕ).any fun b =>
      let a := 3 + (r + p - (b * q + 3) % p) % p
      decide (a ≤ 306)

private lemma residues_315_mul {m p q : ℕ}
    (h315q : 315 * q ∣ m) (hm315q : 315 * q < m)
    (hp : p.Prime) (hp7 : 7 < p) (hq315 : 315 < q) (hpq : p ≠ q) (hq : q.Prime)
    (hcov : resCovered315 p q = true) :
    Residues m p (306 + 6 * q) := by
  have hdiv : ∀ d ∈ divs315.toFinset, d ∣ 315 ∧ d ≤ 315 := by
    have hall : divs315.all (fun d => decide (315 % d = 0) && decide (d ≤ 315)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    rw [Bool.and_eq_true] at h1
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true h1.1), of_decide_eq_true h1.2⟩
  have hnd315 : ¬ p ∣ 315 := by
    intro h
    have h315eq : 315 = 3 * 3 * 5 * 7 := by decide
    rw [h315eq] at h
    rcases hp.dvd_mul.mp h with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    · have := Nat.le_of_dvd (by decide) h7; omega
  have hndq : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  intro r hr
  have hr_ck := List.all_eq_true.mp hcov r (List.mem_range.mpr hr)
  obtain ⟨b, hb_mem, ha_ok⟩ := List.any_eq_true.mp hr_ck
  have hb_le : b ≤ 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
    rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a := 3 + (r + p - (b * q + 3) % p) % p
  have ha_le : a ≤ 306 := of_decide_eq_true ha_ok
  have ha_ge : 3 ≤ a := Nat.le_add_right _ _
  have hrem : (a + q * b) % p = r := by
    have hm1 := Nat.mod_lt (b * q + 3) hp.pos
    have h1 : a + q * b = (b * q + 3) + (r + p - (b * q + 3) % p) % p := by dsimp only [a]; ring
    rw [h1]
    calc
      ((b * q + 3) + (r + p - (b * q + 3) % p) % p) % p
          = ((b * q + 3) % p + ((r + p - (b * q + 3) % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = ((b * q + 3) % p + (r + p - (b * q + 3) % p)) % p := by
        have h := Nat.add_mod ((b * q + 3) % p) (r + p - (b * q + 3) % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by
        rw [show (b * q + 3) % p + (r + p - (b * q + 3) % p) = r + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨T, hT, hTsum⟩ := base315_cover_small a ha_ge ha_le
  obtain ⟨U, hU, hUsum⟩ := base315_b_cover hb_mem
  have hdisj : Disjoint T (U.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxT hxU
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxU
    have hxle := (hdiv (q * u) (hT hxT)).2
    have hupos : 0 < u := Nat.pos_of_dvd_of_pos (hdiv u (hU hu)).1 (by decide)
    have hle : q ≤ q * u := Nat.le_mul_of_pos_right q hupos
    omega
  refine ⟨a + q * b, Nat.add_le_add ha_le (by rw [mul_comm]; exact Nat.mul_le_mul_right q hb_le), hrem, T ∪ U.image (q * ·), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxd, hxle⟩ := hdiv x (hT hx)
      have h315m : 315 ∣ m := dvd_trans (dvd_mul_right 315 q) h315q
      have h315lt : 315 < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right 315 hq.pos) hm315q
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxd h315m, lt_of_le_of_lt hxle h315lt⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hud, hule⟩ := hdiv u (hU hu)
      have hmuld : q * u ∣ 315 * q := by
        rw [mul_comm 315 q]; exact Nat.mul_dvd_mul_left q hud
      have hmullt : q * u < m := lt_of_le_of_lt (by rw [mul_comm q u]; exact Nat.mul_le_mul_right q hule) hm315q
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hmuld h315q, hmullt⟩
  · intro x hx hpx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hnd315 (dvd_trans hpx (hdiv x (hT hx)).1)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      rcases hp.dvd_mul.mp hpx with hq' | hu'
      · exact hndq hq'
      · exact hnd315 (dvd_trans hu' (hdiv u (hU hu)).1)
  · rw [Finset.sum_union hdisj, hTsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq.pos he),
      ← Finset.mul_sum, hUsum]

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def properDivsBase (pA pB : ℕ) : List ℕ :=
  let d1 := 315 * pA * pB
  let raw := [1, pA].flatMap fun x =>
    [1, pB].flatMap fun y =>
      divs315.map fun d => d * x * y
  sortDesc (raw.filter (· < d1))

private structure BoxSpec where
  pB : ℕ
  b2 : ℕ
  b3 : ℕ
  L_cut : ℕ
  N_range : ℕ
  excs : List (ℕ × ℕ × ℕ)

private def checkSpec (pA : ℕ) (s : BoxSpec) : Bool :=
  let nxt := s.pB + 2
  let d1 := 315 * pA * s.pB
  let L := properDivsBase pA s.pB
  let S := L.sum
  let T0 := S - s.L_cut
  let ivs := subsetSumIvs L
  decide (315 < pA) &&
  decide (pA < s.pB) &&
  resCovered315 pA s.pB &&
  resCovered315 s.pB pA &&
  decide (pA % 2 = 1) &&
  decide (s.pB % 2 = 1) &&
  decide (nxt ≤ s.b2) &&
  decide (nxt + 2 ≤ s.b3) &&
  decide (624 * pA * s.pB * s.b2 * (s.b2 + 2) ≤ 2 * (pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1) * 315) &&
  decide (624 * pA * s.pB * nxt * s.b3 ≤ 2 * (pA - 1) * (s.pB - 1) * (nxt - 1) * (s.b3 - 1) * 315) &&
  decide (0 < s.L_cut) &&
  decide (s.L_cut = 12 * s.N_range) &&
  decide (s.L_cut ≤ S) &&
  decide (pA * s.L_cut + (306 + 6 * s.pB) ≤ T0 + 1) &&
  decide (s.pB * s.L_cut + (306 + 6 * pA) ≤ T0 + 1) &&
  decide (s.b2 * (s.L_cut + 1) + s.L_cut ≤ T0 + 2) &&
  decide (s.b3 * (s.L_cut + 1) + s.L_cut ≤ T0 + 2) &&
  decide (624 * pA * s.pB * nxt * (nxt + 2) * d1 ≤ (2 * d1 + T0) * (pA - 1) * (s.pB - 1) * (nxt - 1) * (nxt + 1) * 315) &&
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  ivs.any (fun iv => decide (iv.1 ≤ s.L_cut) && decide (T0 ≤ iv.2)) &&
  s.excs.all (fun ex => decide (s.b2 ≤ ex.1) && decide (ex.2.1 + (s.b2 - 1) ≤ ex.1) && decide (ex.1 ≤ ex.2.2 + nxt)) &&
  s.excs.all (fun ex => ivs.any (fun iv => decide (iv.1 ≤ ex.2.1) && decide (ex.2.2 ≤ iv.2))) &&
  (List.range s.N_range).all (fun k =>
    let t := 6 + 12 * k
    s.excs.any (fun ex => decide (t = ex.1)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma tail_ratio_bound {pA pB e a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hpA : 2 ≤ pA) (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hpB : b1 ≤ pB) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (624 * sigmaPE pA e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      ((pA - 1) * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 315 <
    (315 * pA ^ e * pB ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (624 * pA * b1 * b2 * b3) := by
  have hA : sigmaPE pA e * (pA - 1) < pA ^ e * pA := sigmaPE_mul_sub_lt_of_le hpA le_rfl e
  have hB : sigmaPE pB a1 * (b1 - 1) < pB ^ a1 * b1 := sigmaPE_mul_sub_lt_of_le hb1 hpB a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 := sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 := sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE pA e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        ((pA - 1) * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 315
      = (624 * 315) * ((((sigmaPE pA e * (pA - 1)) * (sigmaPE pB a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (624 * 315) * ((((pA ^ e * pA) * (pB ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (315 * pA ^ e * pB ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (624 * pA * b1 * b2 * b3) := by ring

set_option maxHeartbeats 1600000 in
private lemma box_generic {pA e a1 p2 a2 p3 a3 n : ℕ} {s : BoxSpec}
    (hspec : checkSpec pA s = true)
    (hpA_p : pA.Prime) (hpB_p : s.pB.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (he : 1 ≤ e) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (_ha3 : 1 ≤ a3)
    (hp2_nxt : s.pB + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 315 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d = 624 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hweird : n.Weird) : False := by
  dsimp only [checkSpec] at hspec
  simp only [Bool.and_eq_true] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpA315_b, hpAB_b⟩, hresA_b⟩, hresB_b⟩,
    hpA_odd_b⟩, hpB_odd_b⟩, hb2_ge_b⟩, hb3_ge_b⟩, hb2_c_b⟩, hb3_c_b⟩,
    hLpos_b⟩, hL12_b⟩, hLleS_b⟩, hstepA_b⟩, hstepB_b⟩, hstep2_b⟩, hstep3_b⟩,
    hupper_b⟩, hnd_b⟩, hall_div⟩, hmain_iv⟩, hexcs_b⟩, hmid_all⟩, hsmall_all⟩
  have hpA315 : 315 < pA := of_decide_eq_true hpA315_b
  have hpA7 : 7 < pA := by omega
  have hpAB : pA < s.pB := of_decide_eq_true hpAB_b
  have hpA_odd : Odd pA := Nat.odd_iff.mpr (of_decide_eq_true hpA_odd_b)
  have hpB_odd : Odd s.pB := Nat.odd_iff.mpr (of_decide_eq_true hpB_odd_b)
  have hb2_ge : s.pB + 2 ≤ s.b2 := of_decide_eq_true hb2_ge_b
  have hb3_ge : s.pB + 4 ≤ s.b3 := of_decide_eq_true hb3_ge_b
  have hb2_c : 624 * pA * s.pB * s.b2 * (s.b2 + 2) ≤
      2 * (pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1) * 315 := of_decide_eq_true hb2_c_b
  have hb3_c : 624 * pA * s.pB * (s.pB + 2) * s.b3 ≤
      2 * (pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1) * 315 := of_decide_eq_true hb3_c_b
  have hLpos : 0 < s.L_cut := of_decide_eq_true hLpos_b
  have hL12 : s.L_cut = 12 * s.N_range := of_decide_eq_true hL12_b
  set d1 := 315 * pA * s.pB with hd1_def
  set L0 := properDivsBase pA s.pB
  set S0 := L0.sum
  set T0 := S0 - s.L_cut
  set ivs0 := subsetSumIvs L0
  have hLleS : s.L_cut ≤ S0 := of_decide_eq_true hLleS_b
  have hstepA : pA * s.L_cut + (306 + 6 * s.pB) ≤ T0 + 1 := of_decide_eq_true hstepA_b
  have hstepB : s.pB * s.L_cut + (306 + 6 * pA) ≤ T0 + 1 := of_decide_eq_true hstepB_b
  have hstep2 : s.b2 * (s.L_cut + 1) + s.L_cut ≤ T0 + 2 := of_decide_eq_true hstep2_b
  have hstep3 : s.b3 * (s.L_cut + 1) + s.L_cut ≤ T0 + 2 := of_decide_eq_true hstep3_b
  have hupper_c : 624 * pA * s.pB * (s.pB + 2) * (s.pB + 4) * d1 ≤
      (2 * d1 + T0) * (pA - 1) * (s.pB - 1) * (s.pB + 1) * (s.pB + 3) * 315 := of_decide_eq_true hupper_b
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hpA_p.pos e))
      (pow_pos hpB_p.pos a1)) (pow_pos hp2_p.pos a2)) (pow_pos hp3_p.pos a3)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (315 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3) <
      624 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < s.b2 := by
    by_contra hge
    have hlt := tail_ratio_bound (pA := pA) (pB := s.pB) (e := e) (a1 := a1)
      (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (b1 := s.pB) (b2 := s.b2) (b3 := s.b2 + 2)
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    set n0 := 315 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3
    set s0 := 624 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3
    have hb2_c' : 624 * pA * s.pB * s.b2 * (s.b2 + 2) ≤
        2 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315 := by
      calc 624 * pA * s.pB * s.b2 * (s.b2 + 2)
          ≤ 2 * (pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1) * 315 := hb2_c
        _ = 2 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315 := by ring
    have hfin : s0 * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315) <
        (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315) := by
      calc s0 * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315)
          = s0 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315 := by ring
        _ < n0 * (624 * pA * s.pB * s.b2 * (s.b2 + 2)) := hlt
        _ ≤ n0 * (2 * ((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315) :=
            Nat.mul_le_mul_left _ hb2_c'
        _ = (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.b2 - 1) * (s.b2 + 2 - 1)) * 315) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hp3_lt : p3 < s.b3 := by
    by_contra hge
    have hlt := tail_ratio_bound (pA := pA) (pB := s.pB) (e := e) (a1 := a1)
      (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (b1 := s.pB) (b2 := s.pB + 2) (b3 := s.b3)
      (by omega) (by omega) (by omega) (by omega) le_rfl hp2_nxt (by omega)
    set n0 := 315 * pA ^ e * s.pB ^ a1 * p2 ^ a2 * p3 ^ a3
    set s0 := 624 * sigmaPE pA e * sigmaPE s.pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3
    have hb3_c' : 624 * pA * s.pB * (s.pB + 2) * s.b3 ≤
        2 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315 := by
      calc 624 * pA * s.pB * (s.pB + 2) * s.b3
          ≤ 2 * (pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1) * 315 := hb3_c
        _ = 2 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315 := by ring
    have hfin : s0 * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315) <
        (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315) := by
      calc s0 * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315)
          = s0 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315 := by ring
        _ < n0 * (624 * pA * s.pB * (s.pB + 2) * s.b3) := hlt
        _ ≤ n0 * (2 * ((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315) :=
            Nat.mul_le_mul_left _ hb3_c'
        _ = (2 * n0) * (((pA - 1) * (s.pB - 1) * (s.pB + 2 - 1) * (s.b3 - 1)) * 315) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hA0_sub_d1 : A0 ⊆ d1.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hA0_div d hd)
  have hcov0 : Covered d1.properDivisors s.L_cut T0 := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ s.L_cut := of_decide_eq_true hcond.1
    have hhi : T0 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
    exact ⟨T, hT.trans hA0_sub_d1, hs⟩
  have hd1_pos : 0 < d1 := by rw [hd1_def]; exact Nat.mul_pos (Nat.mul_pos (by decide) hpA_p.pos) hpB_p.pos
  have hd1_315B : 315 * s.pB ∣ d1 := by rw [hd1_def]; exact ⟨pA, by ring⟩
  have hd1_gt315B : 315 * s.pB < d1 := by
    rw [hd1_def]
    have h1 : 315 * 2 ≤ 315 * pA := Nat.mul_le_mul_left 315 (by omega)
    have h2 : 315 * s.pB < (315 * pA) * s.pB := Nat.mul_lt_mul_of_pos_right (by omega) hpB_p.pos
    exact h2
  have hd1_315A : 315 * pA ∣ d1 := by rw [hd1_def]; exact ⟨s.pB, by ring⟩
  have hd1_gt315A : 315 * pA < d1 := by
    rw [hd1_def]
    have h1 : (315 * pA) * 2 ≤ (315 * pA) * s.pB := Nat.mul_le_mul_left (315 * pA) (by omega)
    have hpos : 0 < 315 * pA := Nat.mul_pos (by decide) hpA_p.pos
    omega
  have hd1_gt315 : 315 < d1 := lt_of_le_of_lt (Nat.le_mul_of_pos_right 315 hpA_p.pos) hd1_gt315A
  have hresA : Residues d1 pA (306 + 6 * s.pB) :=
    residues_315_mul hd1_315B hd1_gt315B hpA_p hpA7 (by omega) (by omega) hpB_p hresA_b
  have hresB : Residues d1 s.pB (306 + 6 * pA) :=
    residues_315_mul hd1_315A hd1_gt315A hpB_p (by omega) hpA315 (by omega) hpA_p hresB_b
  let m1 := d1 * pA ^ (e - 1)
  let m2 := m1 * s.pB ^ (a1 - 1)
  let m3 := m2 * p2 ^ a2
  let m4 := m3 * p3 ^ a3
  let K := pA ^ (e - 1) * s.pB ^ (a1 - 1) * p2 ^ a2 * p3 ^ a3
  have hm1_pos : 0 < m1 := Nat.mul_pos hd1_pos (pow_pos hpA_p.pos _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hpB_p.pos _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp2_p.pos _)
  have hm2_eq : m2 = 315 * pA ^ e * s.pB ^ a1 := by
    dsimp only [m2, m1, d1]
    have hpe : pA * pA ^ (e - 1) = pA ^ e := by
      rw [← pow_succ', show e - 1 + 1 = e by omega]
    have hpa : s.pB * s.pB ^ (a1 - 1) = s.pB ^ a1 := by
      rw [← pow_succ', show a1 - 1 + 1 = a1 by omega]
    calc 315 * pA * s.pB * pA ^ (e - 1) * s.pB ^ (a1 - 1)
        = 315 * (pA * pA ^ (e - 1)) * (s.pB * s.pB ^ (a1 - 1)) := by ring
      _ = 315 * pA ^ e * s.pB ^ a1 := by rw [hpe, hpa]
  have hn_m4 : n = m4 := by
    rw [hn_eq]; dsimp only [m4, m3]; rw [hm2_eq]
  have hn_d1K : n = d1 * K := by
    rw [hn_m4]; dsimp only [m4, m3, m2, m1, K]; ring
  have hcov1 : Covered m1.properDivisors s.L_cut (T0 * pA ^ (e - 1)) :=
    cover_mul_pow hd1_pos hpA_p.pos hresA hcov0 hstepA (e - 1)
  have hcov2 : Covered m2.properDivisors s.L_cut (T0 * pA ^ (e - 1) * s.pB ^ (a1 - 1)) := by
    have hresB1 : Residues m1 s.pB (306 + 6 * pA) := residues_mono (dvd_mul_right d1 _) hm1_pos hresB
    have hstB1 : s.pB * s.L_cut + (306 + 6 * pA) ≤ T0 * pA ^ (e - 1) + 1 := by
      have : T0 ≤ T0 * pA ^ (e - 1) := Nat.le_mul_of_pos_right T0 (pow_pos hpA_p.pos _)
      omega
    exact cover_mul_pow hm1_pos hpB_p.pos hresB1 hcov1 hstB1 (a1 - 1)
  have hnd_m2 : ∀ p, p.Prime → s.pB + 2 ≤ p → ¬ p ∣ m2 := by
    intro p hp hp_ge hd
    rw [hm2_eq] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h315 | hA
      · have h315eq : 315 = 3 * 3 * 5 * 7 := by decide
        rw [h315eq] at h315
        rcases hp.dvd_mul.mp h315 with h1' | h7
        · rcases hp.dvd_mul.mp h1' with h2' | h5
          · rcases hp.dvd_mul.mp h2' with h3 | h3
            · have := Nat.le_of_dvd (by decide) h3; omega
            · have := Nat.le_of_dvd (by decide) h3; omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hB); omega
  have hnd_m2_p2 : ¬ p2 ∣ m2 := hnd_m2 p2 hp2_p hp2_nxt
  have hnd_m2_p3 : ¬ p3 ∣ m2 := hnd_m2 p3 hp3_p (by omega)
  have hnd_m3_p3 : ¬ p3 ∣ m3 := by
    intro hd
    dsimp only [m3] at hd
    rcases hp3_p.dvd_mul.mp hd with h1 | h2
    · exact hnd_m2_p3 h1
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow h2); omega
  have hcov3 : Covered m3.properDivisors s.L_cut (T0 * pA ^ (e - 1) * s.pB ^ (a1 - 1) * p2 ^ a2) := by
    have hTle : T0 ≤ T0 * pA ^ (e - 1) * s.pB ^ (a1 - 1) := by
      have h1 : 1 ≤ pA ^ (e - 1) * s.pB ^ (a1 - 1) := Nat.mul_pos (pow_pos hpA_p.pos _) (pow_pos hpB_p.pos _)
      have h2 := Nat.le_mul_of_pos_right T0 h1
      rwa [← mul_assoc] at h2
    have hst2 : p2 * (s.L_cut + 1) + s.L_cut ≤ T0 * pA ^ (e - 1) * s.pB ^ (a1 - 1) + 2 := by
      have : p2 * (s.L_cut + 1) ≤ s.b2 * (s.L_cut + 1) := Nat.mul_le_mul_right _ (le_of_lt hp2_lt)
      omega
    exact cover_mul_fresh_pow hm2_pos hp2_p.pos hLpos hnd_m2_p2 hcov2 hst2 a2
  have hcov4 : Covered n.properDivisors s.L_cut (T0 * K) := by
    have hTle : T0 ≤ T0 * pA ^ (e - 1) * s.pB ^ (a1 - 1) * p2 ^ a2 := by
      have h1 : 1 ≤ pA ^ (e - 1) * s.pB ^ (a1 - 1) * p2 ^ a2 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hpA_p.pos _) (pow_pos hpB_p.pos _)) (pow_pos hp2_p.pos _)
      have h2 := Nat.le_mul_of_pos_right T0 h1
      rwa [← mul_assoc, ← mul_assoc] at h2
    have hst3 : p3 * (s.L_cut + 1) + s.L_cut ≤ T0 * pA ^ (e - 1) * s.pB ^ (a1 - 1) * p2 ^ a2 + 2 := by
      have : p3 * (s.L_cut + 1) ≤ s.b3 * (s.L_cut + 1) := Nat.mul_le_mul_right _ (le_of_lt hp3_lt)
      omega
    rw [hn_m4]
    simpa only [K, mul_assoc] using cover_mul_fresh_pow hm3_pos hp3_p.pos hLpos hnd_m3_p3 hcov3 hst3 a3
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_hi : Δ ≤ T0 * K := by
    have hlt := tail_ratio_bound (pA := pA) (pB := s.pB) (e := e) (a1 := a1)
      (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (b1 := s.pB) (b2 := s.pB + 2) (b3 := s.pB + 4)
      (by omega) (by omega) (by omega) (by omega) le_rfl hp2_nxt (by omega)
    rw [← hsig_eq, ← hn_eq] at hlt
    have heq1 : s.pB + 2 - 1 = s.pB + 1 := by omega
    have heq2 : s.pB + 4 - 1 = s.pB + 3 := by omega
    rw [heq1, heq2] at hlt
    set D := ((pA - 1) * (s.pB - 1) * (s.pB + 1) * (s.pB + 3)) * 315
    have hupper' : 624 * pA * s.pB * (s.pB + 2) * (s.pB + 4) * d1 ≤ (2 * d1 + T0) * D := by
      dsimp only [D]
      calc 624 * pA * s.pB * (s.pB + 2) * (s.pB + 4) * d1
          ≤ (2 * d1 + T0) * (pA - 1) * (s.pB - 1) * (s.pB + 1) * (s.pB + 3) * 315 := hupper_c
        _ = (2 * d1 + T0) * (((pA - 1) * (s.pB - 1) * (s.pB + 1) * (s.pB + 3)) * 315) := by ring
    have hsig_D : (∑ d ∈ n.divisors, d) * D < ((2 * d1 + T0) * K) * D := by
      calc (∑ d ∈ n.divisors, d) * D
          = (∑ d ∈ n.divisors, d) * ((pA - 1) * (s.pB - 1) * (s.pB + 1) * (s.pB + 3)) * 315 := by dsimp only [D]; ring
        _ < n * (624 * pA * s.pB * (s.pB + 2) * (s.pB + 4)) := hlt
        _ = (624 * pA * s.pB * (s.pB + 2) * (s.pB + 4) * d1) * K := by rw [hn_d1K]; ring
        _ ≤ ((2 * d1 + T0) * D) * K := Nat.mul_le_mul_right K hupper'
        _ = ((2 * d1 + T0) * K) * D := by ring
    have hsig_le : ∑ d ∈ n.divisors, d < (2 * d1 + T0) * K := Nat.lt_of_mul_lt_mul_right hsig_D
    have h2n : (2 * d1 + T0) * K = 2 * n + T0 * K := by rw [hn_d1K]; ring
    dsimp only [Δ]; omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 315).mul (Odd.pow hpA_odd)).mul
        (Odd.pow hpB_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 624) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hA0_sub_n : A0 ⊆ n.properDivisors :=
    hA0_sub_d1.trans (properDivisors_mono ⟨K, hn_d1K⟩ hn_pos)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : s.L_cut ≤ Δ
    · exact hcov4 Δ hDel_big hDel_hi
    · set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range s.N_range := List.mem_range.mpr (by dsimp only [k]; clear * - hDel_big hDel_mod12 hL12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · obtain ⟨ex, hex_mem, hex_eq⟩ := List.any_eq_true.mp hexcept
        have hD : Δ = ex.1 := of_decide_eq_true hex_eq
        have hex_ok := List.all_eq_true.mp hexcs_b ex hex_mem
        simp only [Bool.and_eq_true] at hex_ok
        have hex_b2 : s.b2 ≤ ex.1 := of_decide_eq_true hex_ok.1.1
        have hex_lo : ex.2.1 + (s.b2 - 1) ≤ ex.1 := of_decide_eq_true hex_ok.1.2
        have hex_hi : ex.1 ≤ ex.2.2 + (s.pB + 2) := of_decide_eq_true hex_ok.2
        have hmid_ex := List.all_eq_true.mp hmid_all ex hex_mem
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmid_ex
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ ex.2.1 := of_decide_eq_true hcond.1
        have hhi : ex.2.2 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : ex.2.1 ≤ Δ - p2 := by omega
        have hrem_hi : Δ - p2 ≤ ex.2.2 := by omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hnd_d1_p2 : ¬ p2 ∣ d1 := fun h => hnd_m2_p2 (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_right d1 _) _))
        have hp2_notMem : p2 ∉ T := fun hmem => hnd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ K := by
            dsimp only [K]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p2 (by omega)) _) _
          refine ⟨(by rw [hn_d1K]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hK_pos : 0 < K :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hpA_p.pos _) (pow_pos hpB_p.pos _))
              (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)
          have hp2_le_K : p2 ≤ K := Nat.le_of_dvd hK_pos hp2_dvd
          have hd1_ge2 : 2 ≤ d1 := by omega
          have h2 : 2 * K ≤ d1 * K := Nat.mul_le_mul_right K hd1_ge2
          rw [hn_d1K]; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

private def specs : List BoxSpec :=
[
  ⟨337, 560, 1620, 996, 83, [(978, 419, 639)]⟩,
  ⟨347, 547, 1270, 996, 83, [(990, 444, 641)]⟩,
  ⟨349, 544, 1219, 996, 83, [(990, 447, 639)]⟩,
  ⟨353, 540, 1130, 996, 83, []⟩,
  ⟨359, 533, 1021, 324, 27, []⟩,
  ⟨367, 524, 909, 324, 27, []⟩,
  ⟨373, 518, 842, 324, 27, []⟩,
  ⟨379, 513, 786, 324, 27, []⟩,
  ⟨383, 509, 754, 324, 27, []⟩,
  ⟨389, 504, 711, 324, 27, []⟩,
  ⟨397, 497, 662, 324, 27, []⟩,
  ⟨401, 494, 641, 324, 27, []⟩,
  ⟨409, 488, 604, 324, 27, []⟩,
  ⟨419, 481, 564, 324, 27, []⟩,
  ⟨421, 480, 557, 324, 27, []⟩,
  ⟨431, 474, 525, 324, 27, []⟩,
  ⟨433, 473, 519, 324, 27, []⟩,
  ⟨439, 469, 503, 324, 27, []⟩,
  ⟨443, 467, 493, 324, 27, []⟩,
  ⟨449, 464, 478, 324, 27, []⟩
]

set_option maxHeartbeats 16000000 in
private lemma all_specs_ok : specs.all (checkSpec 331) = true := by
  decide +kernel

private def isPrimeFast (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range 23).all (fun d => Nat.ble d 1 || Nat.ble n d || (n % d != 0))

private lemma isPrimeFast_of_prime {n : ℕ} (hp : n.Prime) : isPrimeFast n = true := by
  simp only [isPrimeFast, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases hd1 : d ≤ 1
  · exact Or.inl (Or.inl hd1)
  · by_cases hdn : n ≤ d
    · exact Or.inl (Or.inr hdn)
    · refine Or.inr fun hmod => ?_
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma primes_covered :
    (List.range 62).all (fun k =>
      let q := 333 + 2 * k
      !(isPrimeFast q) || specs.any (fun s => decide (s.pB = q))) = true := by
  decide +kernel

theorem solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n _hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨pA', e⟩, xs4, hA, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases hA with ⟨hpA_p, rfl, he_lo, _⟩
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3; subst he5; subst he7
  rcases ys with _ | ⟨⟨pB, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hpB_nxt, _, hpB_p, hpB_odd, ha1_pos, hp2_nxt, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 315 * 331 ^ e * pB ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 331 e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1 = 624 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 1 * (sigmaPE 7 1 *
          (sigmaPE 331 e * (sigmaPE pB a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1))))))
        = (sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1) *
          sigmaPE 331 e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 624 * sigmaPE 331 e * sigmaPE pB a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hpB_lt : pB < 457 := by
    by_contra hge
    have hlt := tail_ratio_bound (pA := 331) (pB := pB) (e := e) (a1 := a1)
      (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (b1 := 457) (b2 := 459) (b3 := 461)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    rw [← hsig_eq, ← hn_eq] at hlt
    have hcap_c : 624 * 331 * 457 * 459 * 461 ≤
        2 * ((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315 := by decide
    have hn_pos : 0 < n := by
      rw [hn_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hpA_p.pos e))
        (pow_pos hpB_p.pos a1)) (pow_pos hp2_p.pos a2)) (pow_pos hp3_p.pos a3)
    have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
      have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
        rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
      omega
    have hfin : (∑ d ∈ n.divisors, d) * (((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315) <
        (2 * n) * (((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315) := by
      calc (∑ d ∈ n.divisors, d) * (((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315)
          = (∑ d ∈ n.divisors, d) * ((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315 := by ring
        _ < n * (624 * 331 * 457 * 459 * 461) := hlt
        _ ≤ n * (2 * ((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315) :=
            Nat.mul_le_mul_left _ hcap_c
        _ = (2 * n) * (((331 - 1) * (457 - 1) * (459 - 1) * (461 - 1)) * 315) := by ring
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  obtain ⟨m, hm⟩ := hpB_odd
  set k := (pB - 333) / 2
  have hk_lt : k < 62 := by omega
  have hq_eq : 333 + 2 * k = pB := by omega
  have hcov := List.all_eq_true.mp primes_covered k (List.mem_range.mpr hk_lt)
  dsimp only at hcov
  rw [hq_eq] at hcov
  rcases Bool.or_eq_true_iff.mp hcov with hnp | hmem
  · simp only [Bool.not_eq_true'] at hnp
    rw [isPrimeFast_of_prime hpB_p] at hnp
    cases hnp
  · obtain ⟨s, hs_mem, hs_eq⟩ := List.any_eq_true.mp hmem
    have hspB : s.pB = pB := of_decide_eq_true hs_eq
    have hspec : checkSpec 331 s = true := List.all_eq_true.mp all_specs_ok s hs_mem
    rw [← hspB] at hpB_p hp2_nxt hn_eq hsig_eq
    exact box_generic hspec hpA_p hpB_p hp2_p hp3_p hp2_odd hp3_odd he_lo ha1_pos ha2_pos ha3_pos
      hp2_nxt hp23 hn_eq hsig_eq hweird

end Erdos470BatchW2_8

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Erdos470BatchW2_8.solution

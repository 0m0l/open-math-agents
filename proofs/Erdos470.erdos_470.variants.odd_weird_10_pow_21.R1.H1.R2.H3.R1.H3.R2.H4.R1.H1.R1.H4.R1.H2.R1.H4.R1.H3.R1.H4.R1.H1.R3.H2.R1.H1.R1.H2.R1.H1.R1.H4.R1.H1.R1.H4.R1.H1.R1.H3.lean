import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
  closes [(3, 2, true), (5, 3, false), (11, 2, false), (257, 1, false)] 259 4 (10 ^ 21)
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
  closes [(3, 2, true), (5, 3, false), (11, 2, false), (271, 1, false)] 273 4 (10 ^ 21)
def H3 : Prop :=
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
  closes [(3, 2, true), (5, 3, false), (11, 2, false), (277, 1, false)] 279 4 (10 ^ 21)
theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
end
section
namespace Erdos470P257H1
private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
private def LIMIT : ℕ := 10 ^ 21
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _
private lemma sigmaPE_ge_one_add (p : ℕ) {e : ℕ} (he : 1 ≤ e) :
    p + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp [sigmaPE, add_comm]
    | succ m ih =>
      have h := ih (by omega)
      simp only [sigmaPE] at h ⊢
      omega
private lemma sigmaPE_mul_ge_succ (p : ℕ) {e : ℕ} (he : 1 ≤ e) :
    p ^ e * (p + 1) ≤ sigmaPE p e * p := by
  cases e with
  | zero => omega
  | succ k =>
    have hge : p ^ k + p ^ (k + 1) ≤ sigmaPE p (k + 1) := by
      simp only [sigmaPE]
      cases k with
      | zero => simp [sigmaPE]
      | succ m =>
        simp only [sigmaPE]
        omega
    have hpow : (p ^ k + p ^ (k + 1)) * p = p ^ (k + 1) * (p + 1) := by
      rw [pow_succ]; ring
    calc
      p ^ (k + 1) * (p + 1) = (p ^ k + p ^ (k + 1)) * p := hpow.symm
      _ ≤ sigmaPE p (k + 1) * p := Nat.mul_le_mul_right p hge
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
private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega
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
private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys
private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)
private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => powList p k ++ [p ^ (k + 1)]
private def mulLists (l1 l2 : List ℕ) : List ℕ :=
  l1.flatMap fun a => l2.map fun b => a * b
private def baseBC (b c : ℕ) : List ℕ :=
  let m := 9 * 5 ^ b * 11 ^ c
  sortDesc ((mulLists [1, 3, 9] (mulLists (powList 5 b) (powList 11 c))).filter (· < m))
private def checkBC (b c : ℕ) : Bool :=
  let L := baseBC b c
  let S := L.sum
  let m := 9 * 5 ^ b * 11 ^ c
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (m % d = 0) && decide (d < m)) &&
  decide (S + m = 13 * sigmaPE 5 b * sigmaPE 11 c) &&
  decide (23 ≤ m) &&
  decide (133599 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 23) && decide (S - 23 ≤ iv.2)) &&
  [4, 6, 8, 10, 12, 14, 16, 18, 20].all (fun t =>
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))
private def validBC : List (ℕ × ℕ) :=
  [(3, 2), (3, 3), (3, 4), (3, 5),
   (4, 2), (4, 3), (4, 4),
   (5, 2), (5, 3), (5, 4),
   (6, 2), (6, 3),
   (7, 2), (8, 2)]
private lemma ok_3_2 : checkBC 3 2 = true := by decide +kernel
private lemma ok_3_3 : checkBC 3 3 = true := by decide +kernel
private lemma ok_3_4 : checkBC 3 4 = true := by decide +kernel
private lemma ok_3_5 : checkBC 3 5 = true := by decide +kernel
private lemma ok_4_2 : checkBC 4 2 = true := by decide +kernel
private lemma ok_4_3 : checkBC 4 3 = true := by decide +kernel
private lemma ok_4_4 : checkBC 4 4 = true := by decide +kernel
private lemma ok_5_2 : checkBC 5 2 = true := by decide +kernel
private lemma ok_5_3 : checkBC 5 3 = true := by decide +kernel
private lemma ok_5_4 : checkBC 5 4 = true := by decide +kernel
private lemma ok_6_2 : checkBC 6 2 = true := by decide +kernel
private lemma ok_6_3 : checkBC 6 3 = true := by decide +kernel
private lemma ok_7_2 : checkBC 7 2 = true := by decide +kernel
private lemma ok_8_2 : checkBC 8 2 = true := by decide +kernel
private lemma all_bc_ok : validBC.all (fun p => checkBC p.1 p.2) = true := by
  simp only [validBC, List.all_cons, List.all_nil,
    ok_3_2, ok_3_3, ok_3_4, ok_3_5,
    ok_4_2, ok_4_3, ok_4_4,
    ok_5_2, ok_5_3, ok_5_4,
    ok_6_2, ok_6_3, ok_7_2, ok_8_2, Bool.and_self]
private lemma sigma_tail5_lt_two {d p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1 : 259 ≤ p1) (hp2 : 261 ≤ p2) (hp3 : 263 ≤ p3) (hp4 : 265 ≤ p4) :
    sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 <
      2 * (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
  have h0 : sigmaPE 257 d * 256 < 257 ^ d * 257 :=
    sigmaPE_mul_sub_lt_of_le (b := 257) (by decide) le_rfl d
  have h1 : sigmaPE p1 e1 * 258 < p1 ^ e1 * 259 :=
    sigmaPE_mul_sub_lt_of_le (b := 259) (by decide) hp1 e1
  have h2 : sigmaPE p2 e2 * 260 < p2 ^ e2 * 261 :=
    sigmaPE_mul_sub_lt_of_le (b := 261) (by decide) hp2 e2
  have h3 : sigmaPE p3 e3 * 262 < p3 ^ e3 * 263 :=
    sigmaPE_mul_sub_lt_of_le (b := 263) (by decide) hp3 e3
  have h4 : sigmaPE p4 e4 * 264 < p4 ^ e4 * 265 :=
    sigmaPE_mul_sub_lt_of_le (b := 265) (by decide) hp4 e4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt h0 h1) h2) h3) h4
  have hL : (sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) *
      (256 * 258 * 260 * 262 * 264) <
      (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (257 * 259 * 261 * 263 * 265) := by
    calc (sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) *
          (256 * 258 * 260 * 262 * 264)
        = ((((sigmaPE 257 d * 256) * (sigmaPE p1 e1 * 258)) * (sigmaPE p2 e2 * 260)) *
            (sigmaPE p3 e3 * 262)) * (sigmaPE p4 e4 * 264) := by ring
      _ < ((((257 ^ d * 257) * (p1 ^ e1 * 259)) * (p2 ^ e2 * 261)) *
            (p3 ^ e3 * 263)) * (p4 ^ e4 * 265) := hm
      _ = (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) *
            (257 * 259 * 261 * 263 * 265) := by ring
  have hR : (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (257 * 259 * 261 * 263 * 265) ≤
      (2 * (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) * (256 * 258 * 260 * 262 * 264) := by
    calc (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (257 * 259 * 261 * 263 * 265)
        ≤ (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) *
            (2 * (256 * 258 * 260 * 262 * 264)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) *
            (256 * 258 * 260 * 262 * 264) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hL hR)
private lemma am_gm_cube (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  zify
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hid : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * (a * b * c)) =
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2) := by
    ring
  have h1 : (0 : ℤ) ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) :=
    mul_nonneg (by omega) (by nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)])
  have h2 : (0 : ℤ) ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))) (mul_nonneg hc (sq_nonneg _))
  linarith
private lemma case_4_2_2_impossible {p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1_pos : 0 < p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (hd7_def : 13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
      sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 <
      2 * (9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)) :
    False := by
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have hp4_pos : 0 < p4 := by omega
  have hm_val : 9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 = 44954600625 := by norm_num
  have hsm_val : 13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 = 89537591143 := by decide
  rw [hm_val] at hn_lt hd7_def
  rw [hsm_val] at hd7_def
  set P := p1 * p2 * p3
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos
  have hp1_le : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_pos he1
  have hp2_le : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_pos he2
  have hp3_le : p3 ≤ p3 ^ e3 := by simpa using Nat.pow_le_pow_right hp3_pos he3
  have hp4_le : p4 ≤ p4 ^ e4 := by simpa using Nat.pow_le_pow_right hp4_pos he4
  have hprod4_lt : P * p4 < 22244664308 := by
    have h1 : 44954600625 * (P * p4) ≤
        44954600625 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hmul : p1 * p2 * p3 * p4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_le hp2_le) hp3_le) hp4_le
      calc 44954600625 * (P * p4) = 44954600625 * (p1 * p2 * p3 * p4) := by rfl
        _ ≤ 44954600625 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left _ hmul
        _ = 44954600625 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h2 : LIMIT ≤ 44954600625 * 22244664308 := by norm_num [LIMIT]
    have h3 : 44954600625 * (P * p4) < 44954600625 * 22244664308 := lt_of_le_of_lt h1 (lt_of_lt_of_le hn_lt h2)
    exact Nat.lt_of_mul_lt_mul_left h3
  have hP_lt_p4_cube : P < p4 ^ 3 := by
    have h1 : p1 * p2 < p4 * p4 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have h2 : p1 * p2 * p3 < p4 * p4 * p4 := Nat.mul_lt_mul_of_lt_of_lt h1 hp34
    simpa [P, pow_succ, pow_zero, mul_assoc] using h2
  have hP_lt : P < 58000000 := by
    by_contra hge
    have hP_ge : 58000000 ≤ P := by omega
    have hP4_lt : P ^ 4 < (P * p4) ^ 3 := by
      have h1 : P ^ 3 * P < P ^ 3 * p4 ^ 3 := Nat.mul_lt_mul_of_pos_left hP_lt_p4_cube (pow_pos hP_pos 3)
      calc P ^ 4 = P ^ 3 * P := by ring
        _ < P ^ 3 * p4 ^ 3 := h1
        _ = (P * p4) ^ 3 := by ring
    have hP4_ge : 58000000 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hP_ge 4
    have hB3_lt : (P * p4) ^ 3 < 22244664308 ^ 3 := Nat.pow_lt_pow_left hprod4_lt (by decide)
    have hconst : 22244664308 ^ 3 ≤ 58000000 ^ 4 := by norm_num
    omega
  set Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos (pow_pos hp1_pos e1) (pow_pos hp2_pos e2)) (pow_pos hp3_pos e3)
  have hs1 := sigmaPE_mul_ge_succ p1 he1
  have hs2 := sigmaPE_mul_ge_succ p2 he2
  have hs3 := sigmaPE_mul_ge_succ p3 he3
  have hsig_ge : Q * ((p1 + 1) * (p2 + 1) * (p3 + 1)) ≤
      sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * P := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
    calc Q * ((p1 + 1) * (p2 + 1) * (p3 + 1))
        = (p1 ^ e1 * (p1 + 1)) * (p2 ^ e2 * (p2 + 1)) * (p3 ^ e3 * (p3 + 1)) := by dsimp only [Q]; ring
      _ ≤ (sigmaPE p1 e1 * p1) * (sigmaPE p2 e2 * p2) * (sigmaPE p3 e3 * p3) := hm
      _ = sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * P := by dsimp only [P]; ring
  set S2 := p2 * p3 + p1 * p3 + p1 * p2
  have hexp : P + S2 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    dsimp only [P, S2]
    have : (p1 + 1) * (p2 + 1) * (p3 + 1) =
        (p1 * p2 * p3 + (p2 * p3 + p1 * p3 + p1 * p2)) + (p1 + p2 + p3 + 1) := by ring
    omega
  have hlt_QP : 89537591143 * (P + S2) * Q < 2 * 44954600625 * P * Q := by
    calc 89537591143 * (P + S2) * Q
        = 89537591143 * (Q * (P + S2)) := by ring
      _ ≤ 89537591143 * (Q * ((p1 + 1) * (p2 + 1) * (p3 + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hexp)
      _ ≤ 89537591143 * (sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * P) :=
          Nat.mul_le_mul_left _ hsig_ge
      _ = (89537591143 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) * P := by ring
      _ < (2 * (44954600625 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)) * P :=
          Nat.mul_lt_mul_of_pos_right hd7_def hP_pos
      _ = 2 * 44954600625 * P * Q := by dsimp only [Q]; ring
  have hlt_P : 89537591143 * (P + S2) < 2 * 44954600625 * P :=
    Nat.lt_of_mul_lt_mul_right hlt_QP
  have hS2_lt : 89537591143 * S2 < 371610107 * P := by omega
  have ham : 27 * P ^ 2 ≤ S2 ^ 3 := by
    have h := am_gm_cube (p2 * p3) (p1 * p3) (p1 * p2)
    have hprod : (p2 * p3) * (p1 * p3) * (p1 * p2) = P ^ 2 := by dsimp only [P]; ring
    rw [hprod] at h
    exact h
  have hcube_lt : (89537591143 * S2) ^ 3 < (371610107 * P) ^ 3 :=
    Nat.pow_lt_pow_left hS2_lt (by decide)
  have hfinal : 27 * 89537591143 ^ 3 * P ^ 2 < 371610107 ^ 3 * P * P ^ 2 := by
    calc 27 * 89537591143 ^ 3 * P ^ 2
        = 89537591143 ^ 3 * (27 * P ^ 2) := by ring
      _ ≤ 89537591143 ^ 3 * S2 ^ 3 := Nat.mul_le_mul_left _ ham
      _ = (89537591143 * S2) ^ 3 := by ring
      _ < (371610107 * P) ^ 3 := hcube_lt
      _ = 371610107 ^ 3 * P * P ^ 2 := by ring
  have hcancel : 27 * 89537591143 ^ 3 < 371610107 ^ 3 * P :=
    Nat.lt_of_mul_lt_mul_right hfinal
  have hbound : 371610107 ^ 3 * P < 371610107 ^ 3 * 58000000 :=
    Nat.mul_lt_mul_of_pos_left hP_lt (by decide)
  have hcontra : 371610107 ^ 3 * 58000000 ≤ 27 * 89537591143 ^ 3 := by norm_num
  omega
lemma box : Closes [(3, 2, true), (5, 3, false), (11, 2, false), (257, 1, false)] 259 4 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', b⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', c⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p257', d⟩, xs4, h257, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, hb_lo, _⟩
  rcases h11 with ⟨_, rfl, hc_lo, _⟩
  rcases h257 with ⟨_, rfl, hd_lo, _⟩
  change 3 ≤ b at hb_lo
  change 2 ≤ c at hc_lo
  change 1 ≤ d at hd_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3p⟩, _ | ⟨⟨p4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1_p, hp1_odd, he1_pos,
    hp12, _, hp2_p, hp2_odd, he2_pos,
    hp23, _, hp3_p, hp3_odd, he3p_pos,
    hp34, _, hp4_p, hp4_odd, he4_pos, _⟩
  have hp2_lo : 261 ≤ p2 := by omega
  have hp3_lo : 263 ≤ p3 := by omega
  have hp4_lo : 265 ≤ p4 := by omega
  have hn_eq : n = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ x ∈ n.divisors, x =
      13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 257 d *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc3 : sigmaPE 3 2 = 13 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 b * (sigmaPE 11 c * (sigmaPE 257 d *
          (sigmaPE p1 e1 * (sigmaPE p2 e2 * (sigmaPE p3 e3p * (sigmaPE p4 e4 * 1)))))))
        = sigmaPE 3 2 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 257 d *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4 := by ring
      _ = 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 257 d *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4 := by rw [hc3]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h5p := pow_pos (by decide : 0 < 5) b
    have h11p := pow_pos (by decide : 0 < 11) c
    have h257p := pow_pos (by decide : 0 < 257) d
    have hp1p := pow_pos hp1_p.pos e1
    have hp2p := pow_pos hp2_p.pos e2
    have hp3p := pow_pos hp3_p.pos e3p
    have hp4p := pow_pos hp4_p.pos e4
    positivity
  have hAb_div : 2 * n < ∑ x ∈ n.divisors, x := by
    have hsplit : ∑ x ∈ n.divisors, x = (∑ x ∈ n.properDivisors, x) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ x ∈ n.properDivisors, x := hweird.1
    omega
  have hb_pow : 5 ^ 3 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hb_lo
  have hc_pow : 11 ^ 2 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) hc_lo
  have hd_pow : 257 ≤ 257 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 257) hd_lo
  have hp1_pow : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_p.pos he1_pos
  have hp2_pow : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos
  have hp3_pow : p3 ≤ p3 ^ e3p := by simpa using Nat.pow_le_pow_right hp3_p.pos he3p_pos
  have hp4_pow : p4 ≤ p4 ^ e4 := by simpa using Nat.pow_le_pow_right hp4_p.pos he4_pos
  have htail_ge : 259 * 261 * 263 * 265 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
      (le_trans hp3_lo hp3_pow)) (le_trans hp4_lo hp4_pow)
  have hM0_le : 9 * 5 ^ 3 * 11 ^ 2 * 257 ≤ 9 * 5 ^ b * 11 ^ c * 257 ^ d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hb_pow) hc_pow) hd_pow
  have hp1_lt : p1 < 2313 := by
    by_contra hge
    have h1 : 2313 ≤ p1 := by omega
    have h2 : 2313 ≤ p2 := by omega
    have h3 : 2313 ≤ p3 := by omega
    have h4 : 2313 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * 2313 ^ 4 ≤ n := by
      rw [hn_eq]
      have ht : 2313 ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        calc 2313 ^ 4 = 2313 * 2313 * 2313 * 2313 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans h1 hp1_pow) (le_trans h2 hp2_pow))
                (le_trans h3 hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * 2313 ^ 4
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * 2313 ^ 4 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp2_lt : p2 < 4797 := by
    by_contra hge
    have h2 : 4797 ≤ p2 := by omega
    have h3 : 4797 ≤ p3 := by omega
    have h4 : 4797 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 4797 ^ 3) ≤ n := by
      rw [hn_eq]
      have ht : 259 * 4797 ^ 3 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        calc 259 * 4797 ^ 3 = 259 * 4797 * 4797 * 4797 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans h2 hp2_pow))
                (le_trans h3 hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 4797 ^ 3)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 4797 ^ 3) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp3_lt : p3 < 20564 := by
    by_contra hge
    have h3 : 20564 ≤ p3 := by omega
    have h4 : 20564 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 20564 ^ 2) ≤ n := by
      rw [hn_eq]
      have ht : 259 * 261 * 20564 ^ 2 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        calc 259 * 261 * 20564 ^ 2 = 259 * 261 * 20564 * 20564 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
                (le_trans h3 hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 20564 ^ 2)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 20564 ^ 2) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp4_lt : p4 < 1607810 := by
    by_contra hge
    have h4 : 1607810 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 263 * 1607810) ≤ n := by
      rw [hn_eq]
      have ht : 259 * 261 * 263 * 1607810 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
          (le_trans hp3_lo hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 263 * 1607810)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 263 * 1607810) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hbcd_lt : 9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) < LIMIT := by
    have hle : 9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) ≤ n := by
      rw [hn_eq]
      calc 9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul_left _ htail_ge
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    exact lt_of_le_of_lt hle hn_lt
  have hb_le8 : b ≤ 8 := by
    by_contra hgt
    have h1 : 5 ^ 9 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 9 * 5 ^ 9 * 11 ^ 2 * 257 * (259 * 261 * 263 * 265) ≤
        9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) hc_pow) hd_pow)
    have h3 : LIMIT ≤ 9 * 5 ^ 9 * 11 ^ 2 * 257 * (259 * 261 * 263 * 265) := by norm_num [LIMIT]
    omega
  have hc_le5 : c ≤ 5 := by
    by_contra hgt
    have h1 : 11 ^ 6 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 9 * 5 ^ 3 * 11 ^ 6 * 257 * (259 * 261 * 263 * 265) ≤
        9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hb_pow) h1) hd_pow)
    have h3 : LIMIT ≤ 9 * 5 ^ 3 * 11 ^ 6 * 257 * (259 * 261 * 263 * 265) := by norm_num [LIMIT]
    omega
  have hd_le2 : d ≤ 2 := by
    by_contra hgt
    have h1 : 257 ^ 3 ≤ 257 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 9 * 5 ^ 3 * 11 ^ 2 * 257 ^ 3 * (259 * 261 * 263 * 265) ≤
        9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hb_pow) hc_pow) h1)
    have h3 : LIMIT ≤ 9 * 5 ^ 3 * 11 ^ 2 * 257 ^ 3 * (259 * 261 * 263 * 265) := by norm_num [LIMIT]
    omega
  have hbc_mem : (b, c) ∈ validBC := by
    have hbc_lt : 9 * 5 ^ b * 11 ^ c * 257 * (259 * 261 * 263 * 265) < LIMIT := by
      have h1 : 9 * 5 ^ b * 11 ^ c * 257 * (259 * 261 * 263 * 265) ≤
          9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_pow)
      exact lt_of_le_of_lt h1 hbcd_lt
    have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc_cases with rfl | rfl | rfl | rfl <;>
      (first | decide | (exfalso; norm_num [LIMIT] at hbc_lt))
  have he12_one : e1 = 1 ∨ e2 = 1 := by
    by_contra hne
    have he1_2 : 2 ≤ e1 := by omega
    have he2_2 : 2 ≤ e2 := by omega
    have hp1_sq : 259 ^ 2 ≤ p1 ^ e1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos he1_2)
    have hp2_sq : 261 ^ 2 ≤ p2 ^ e2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos he2_2)
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 ^ 2 * 261 ^ 2 * 263 * 265) ≤ n := by
      rw [hn_eq]
      have ht : 259 ^ 2 * 261 ^ 2 * 263 * 265 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_sq hp2_sq) (le_trans hp3_lo hp3_pow))
          (le_trans hp4_lo hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 ^ 2 * 261 ^ 2 * 263 * 265)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 ^ 2 * 261 ^ 2 * 263 * 265) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hDel_pos : 0 < Δ := by dsimp only [Δ]; omega
  have hDel_even : 2 ∣ Δ := by
    have h2_sig : 2 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_eq]
      rcases he12_one with h1 | h2
      · have h2p : 2 ∣ sigmaPE p1 e1 := by
          rw [h1]
          change 2 ∣ 1 + p1 ^ 1
          rw [pow_one]
          rcases hp1_odd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2p _) _) _) _
      · have h2p : 2 ∣ sigmaPE p2 e2 := by
          rw [h2]
          change 2 ∣ 1 + p2 ^ 1
          rw [pow_one]
          rcases hp2_odd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2p _) _) _
    rcases h2_sig with ⟨k, hk⟩
    exact ⟨k - n, by dsimp only [Δ]; omega⟩
  have hck := List.all_eq_true.mp all_bc_ok (b, c) hbc_mem
  dsimp only [checkBC] at hck
  set L0 := baseBC b c
  set S0 := L0.sum
  set m0 := 9 * 5 ^ b * 11 ^ c with hm0_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hm0_b⟩, hS0_b⟩, hmain_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ x ∈ A0, x = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ x ∈ A0, x ∣ m0 ∧ x < m0 := by
    intro x hx
    have hmem : x ∈ L0 := List.mem_toFinset.mp hx
    have hpair' := List.all_eq_true.mp hall_div x hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_m0 : S0 + m0 = 13 * sigmaPE 5 b * sigmaPE 11 c := of_decide_eq_true hsig_b
  have hm0_ge : 23 ≤ m0 := of_decide_eq_true hm0_b
  have hS0_ge : 133599 ≤ S0 := of_decide_eq_true hS0_b
  set Q := 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4
  set sQ := sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4
  have hn_m0 : n = m0 * Q := by rw [hn_eq]; dsimp only [m0, Q]; ring
  have hsig_m0' : ∑ x ∈ n.divisors, x = (S0 + m0) * sQ := by
    rw [hsig_eq, ← hsig_m0]; dsimp only [sQ]; ring
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    have h0 := pow_pos (by decide : 0 < 257) d
    have h1 := pow_pos hp1_p.pos e1
    have h2 := pow_pos hp2_p.pos e2
    have h3 := pow_pos hp3_p.pos e3p
    have h4 := pow_pos hp4_p.pos e4
    positivity
  have hm0_le_n : m0 ≤ n := by rw [hn_m0]; exact Nat.le_mul_of_pos_right m0 hQ_pos
  have hm0_dvd_n : m0 ∣ n := by rw [hn_m0]; exact dvd_mul_right m0 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hx_dvd hm0_dvd_n, lt_of_lt_of_le hx_lt hm0_le_n⟩
  have hA0_cov_main : ∀ t, 23 ≤ t → t ≤ (∑ x ∈ A0, x) - 23 → ∃ T ⊆ A0, ∑ x ∈ T, x = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 23 := of_decide_eq_true hcond.1
    have hhi : S0 - 23 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hndvd_m0 : ∀ p, p.Prime → 257 ≤ p → ¬ p ∣ m0 := by
    intro p hp hp_ge hd
    rw [hm0_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | h11d
    · rcases hp.dvd_mul.mp h1 with h9 | h5d
      · have := Nat.le_of_dvd (by decide) h9; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5d); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h11d); omega
  have h257_prime : Nat.Prime 257 := by norm_num
  by_cases hDel_big : 23 ≤ Δ
  · 
    have hndvd_A0_257 : ∀ x ∈ A0, ¬ 257 ∣ x :=
      fun x hx h => hndvd_m0 257 h257_prime le_rfl (dvd_trans h (hA0_div x hx).1)
    have hstep0 : 2 * 23 + 257 * 23 ≤ (∑ x ∈ A0, x) + 1 := by
      rw [hA0_sum]; clear * - hS0_ge; omega
    obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by decide) hndvd_A0_257 hstep0 hA0_cov_main d
    have hS1_ge : 133599 * 258 ≤ ∑ x ∈ A1, x := by
      rw [hA1_sum, hA0_sum]
      exact Nat.mul_le_mul hS0_ge (sigmaPE_ge_one_add 257 hd_lo)
    have hndvd_A1_p1 : ∀ x ∈ A1, ¬ p1 ∣ x := by
      intro x hx hdiv
      obtain ⟨y, hy, j, _, rfl⟩ := hA1_el x hx
      rcases hp1_p.dvd_mul.mp hdiv with hyd | h257d
      · exact hndvd_m0 p1 hp1_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
      · have := (Nat.prime_dvd_prime_iff_eq hp1_p h257_prime).mp (hp1_p.dvd_of_dvd_pow h257d); omega
    have hstep1 : 2 * 23 + p1 * 23 ≤ (∑ x ∈ A1, x) + 1 := by
      clear * - hp1_lt hS1_ge; omega
    obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp1_lo; omega) hndvd_A1_p1 hstep1
        (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) e1
    have hS2_ge : 133599 * 258 * 260 ≤ ∑ x ∈ A2, x := by
      rw [hA2_sum]
      have hs : 260 ≤ sigmaPE p1 e1 := le_trans (by omega) (sigmaPE_ge_one_add p1 he1_pos)
      exact Nat.mul_le_mul hS1_ge hs
    have hndvd_A2_p2 : ∀ x ∈ A2, ¬ p2 ∣ x := by
      intro x hx hdiv
      obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el x hx
      rcases hp2_p.dvd_mul.mp hdiv with hzd | hp1d
      · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
        rcases hp2_p.dvd_mul.mp hzd with hyd | h257d
        · exact hndvd_m0 p2 hp2_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p h257_prime).mp (hp2_p.dvd_of_dvd_pow h257d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow hp1d); omega
    have hstep2 : 2 * 23 + p2 * 23 ≤ (∑ x ∈ A2, x) + 1 := by
      clear * - hp2_lt hS2_ge; omega
    obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A2_p2 hstep2
        (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) e2
    have hS3_ge : 133599 * 258 * 260 * 262 ≤ ∑ x ∈ A3, x := by
      rw [hA3_sum]
      have hs : 262 ≤ sigmaPE p2 e2 := le_trans (by omega) (sigmaPE_ge_one_add p2 he2_pos)
      exact Nat.mul_le_mul hS2_ge hs
    have hndvd_A3_p3 : ∀ x ∈ A3, ¬ p3 ∣ x := by
      intro x hx hdiv
      obtain ⟨w, hw, j2, _, rfl⟩ := hA3_el x hx
      rcases hp3_p.dvd_mul.mp hdiv with hwd | hp2d
      · obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el w hw
        rcases hp3_p.dvd_mul.mp hwd with hzd | hp1d
        · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
          rcases hp3_p.dvd_mul.mp hzd with hyd | h257d
          · exact hndvd_m0 p3 hp3_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p h257_prime).mp (hp3_p.dvd_of_dvd_pow h257d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
    have hstep3 : 2 * 23 + p3 * 23 ≤ (∑ x ∈ A3, x) + 1 := by
      clear * - hp3_lt hS3_ge; omega
    obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A3_p3 hstep3
        (fun t ht1 ht2 => hA3_cov t ht1 (by rw [← hA3_sum]; exact ht2)) e3p
    have hS4_ge : 133599 * 258 * 260 * 262 * 264 ≤ ∑ x ∈ A4, x := by
      rw [hA4_sum]
      have hs : 264 ≤ sigmaPE p3 e3p := le_trans (by omega) (sigmaPE_ge_one_add p3 he3p_pos)
      exact Nat.mul_le_mul hS3_ge hs
    have hndvd_A4_p4 : ∀ x ∈ A4, ¬ p4 ∣ x := by
      intro x hx hdiv
      obtain ⟨v, hv, j3, _, rfl⟩ := hA4_el x hx
      rcases hp4_p.dvd_mul.mp hdiv with hvd | hp3d
      · obtain ⟨w, hw, j2, _, rfl⟩ := hA3_el v hv
        rcases hp4_p.dvd_mul.mp hvd with hwd | hp2d
        · obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el w hw
          rcases hp4_p.dvd_mul.mp hwd with hzd | hp1d
          · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
            rcases hp4_p.dvd_mul.mp hzd with hyd | h257d
            · exact hndvd_m0 p4 hp4_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
            · have := (Nat.prime_dvd_prime_iff_eq hp4_p h257_prime).mp (hp4_p.dvd_of_dvd_pow h257d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow hp1d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
    have hstep4 : 2 * 23 + p4 * 23 ≤ (∑ x ∈ A4, x) + 1 := by
      clear * - hp4_lt hS4_ge; omega
    obtain ⟨A5, hA5_el, hA5_sum, hA5_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp4_lo; omega) hndvd_A4_p4 hstep4
        (fun t ht1 ht2 => hA4_cov t ht1 (by rw [← hA4_sum]; exact ht2)) e4
    have hA5_sub_n : A5 ⊆ n.properDivisors := by
      intro x hx
      obtain ⟨v, hv, j4, hj4, rfl⟩ := hA5_el x hx
      obtain ⟨w, hw, j3, hj3, rfl⟩ := hA4_el v hv
      obtain ⟨z, hz, j2, hj2, rfl⟩ := hA3_el w hw
      obtain ⟨u, hu, j1, hj1, rfl⟩ := hA2_el z hz
      obtain ⟨y, hy, j0, hj0, rfl⟩ := hA1_el u hu
      obtain ⟨hy_dvd, hy_lt⟩ := hA0_div y hy
      rw [Nat.mem_properDivisors]
      have hn_exp : n = m0 * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        rw [hn_m0]; dsimp only [Q]; ring
      refine ⟨?_, ?_⟩
      · rw [hn_exp]
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul hy_dvd (Nat.pow_dvd_pow 257 hj0)) (Nat.pow_dvd_pow p1 hj1))
          (Nat.pow_dvd_pow p2 hj2)) (Nat.pow_dvd_pow p3 hj3)) (Nat.pow_dvd_pow p4 hj4)
      · rw [hn_exp]
        have h0 : y * 257 ^ j0 < m0 * 257 ^ d := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right hy_lt (pow_pos (by decide) j0))
          (Nat.mul_le_mul_left m0 (Nat.pow_le_pow_right (by decide) hj0))
        have h1 : y * 257 ^ j0 * p1 ^ j1 < m0 * 257 ^ d * p1 ^ e1 := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h0 (pow_pos hp1_p.pos j1))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1_p.pos hj1))
        have h2 : y * 257 ^ j0 * p1 ^ j1 * p2 ^ j2 < m0 * 257 ^ d * p1 ^ e1 * p2 ^ e2 := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp2_p.pos j2))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hj2))
        have h3 : y * 257 ^ j0 * p1 ^ j1 * p2 ^ j2 * p3 ^ j3 <
            m0 * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp3_p.pos j3))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hj3))
        exact lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp4_p.pos j4))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hj4))
    have hS5_eq : (∑ x ∈ A4, x) * sigmaPE p4 e4 = S0 * sQ := by
      rw [hA4_sum, hA3_sum, hA2_sum, hA1_sum, hA0_sum]; dsimp only [sQ]; ring
    have hsq : sQ < 2 * Q := sigma_tail5_lt_two hp1_lo hp2_lo hp3_lo hp4_lo
    have hkey : m0 * sQ + m0 ≤ 2 * (m0 * Q) := by
      have h := Nat.mul_le_mul_left m0 (show sQ + 1 ≤ 2 * Q from hsq)
      calc m0 * sQ + m0 = m0 * (sQ + 1) := by ring
        _ ≤ m0 * (2 * Q) := h
        _ = 2 * (m0 * Q) := by ring
    have hsplitS : (S0 + m0) * sQ = S0 * sQ + m0 * sQ := by ring
    have hDel_hi : Δ ≤ (∑ x ∈ A4, x) * sigmaPE p4 e4 - 23 := by
      rw [hS5_eq]
      dsimp only [Δ]
      rw [hsig_m0', hsplitS, hn_m0]
      clear * - hkey hm0_ge
      omega
    obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_hi
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hA5_sub_n) hs)
  · 
    by_cases hDel_2_22 : Δ = 2 ∨ Δ = 22
    · 
      have h3_n : 3 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _) _) _
      have hnot3_sig : ¬ (3 ∣ ∑ x ∈ n.divisors, x) := by
        intro h3s
        rcases h3_n with ⟨u, hu⟩
        rcases h3s with ⟨v, hv⟩
        have hEq : Δ + 2 * (3 * u) = 3 * v := by dsimp only [Δ]; omega
        rcases hDel_2_22 with h2 | h22 <;> omega
      have hnot3_5 : sigmaPE 5 b % 3 ≠ 0 := by
        intro h0
        apply hnot3_sig
        rw [hsig_eq]
        have h3_5 : 3 ∣ sigmaPE 5 b := Nat.dvd_of_mod_eq_zero h0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right h3_5 _) _) _) _) _) _) _
      have hnot3_257 : sigmaPE 257 d % 3 ≠ 0 := by
        intro h0
        apply hnot3_sig
        rw [hsig_eq]
        have h3_257 : 3 ∣ sigmaPE 257 d := Nat.dvd_of_mod_eq_zero h0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_257 _) _) _) _) _
      have h422 : b = 4 ∧ c = 2 ∧ d = 2 := by
        have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
        have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
        have hd_cases : d = 1 ∨ d = 2 := by omega
        rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hc_cases with rfl | rfl | rfl | rfl <;>
          rcases hd_cases with rfl | rfl <;>
          first
          | exact ⟨rfl, rfl, rfl⟩
          | exact absurd (by decide : sigmaPE 5 _ % 3 = 0) hnot3_5
          | exact absurd (by decide : sigmaPE 257 _ % 3 = 0) hnot3_257
          | (exfalso; norm_num [LIMIT] at hbcd_lt)
      rcases h422 with ⟨rfl, rfl, rfl⟩
      set l7 : List (ℕ × ℕ) := [(3, 2), (5, 4), (11, 2), (257, 2), (p1, e1), (p2, e2), (p3, e3p)]
      set d7 := (l7.map fun (p, e) => p ^ e).prod
      have hd7_eq : d7 = 9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p := by
        dsimp only [d7, l7]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        ring
      have hd7_pos : 0 < d7 := by
        rw [hd7_eq]
        have h1 := pow_pos hp1_p.pos e1
        have h2 := pow_pos hp2_p.pos e2
        have h3 := pow_pos hp3_p.pos e3p
        positivity
      have hd7_mem : d7 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨⟨p4 ^ e4, by rw [hn_eq, hd7_eq]⟩, ?_⟩
        rw [hn_eq, ← hd7_eq]
        have hp4_gt1 : 1 < p4 ^ e4 := lt_of_lt_of_le (by omega) hp4_pow
        exact lt_mul_of_one_lt_right hd7_pos hp4_gt1
      have hd7_def_prop : d7.Deficient := hPrim d7 hd7_mem
      have hd7_sig_lt : ∑ x ∈ d7.divisors, x < 2 * d7 := by
        have hsplit : ∑ x ∈ d7.divisors, x = (∑ x ∈ d7.properDivisors, x) + d7 := by
          rw [← Nat.insert_self_properDivisors hd7_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
          omega
        have hdef : ∑ x ∈ d7.properDivisors, x < d7 := hd7_def_prop
        omega
      have hl7_primes : ∀ x ∈ l7, x.1.Prime := by
        intro x hx
        exact hprimes x (by
          simp only [l7, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      have hl7_pw : l7.Pairwise (fun x y => x.1 < y.1) := by
        clear * - hp1_lo hp12 hp23
        simp only [l7, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
        repeat' (first | constructor | omega)
      have hd7_sig_eq : ∑ x ∈ d7.divisors, x =
          13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by
        have h := sum_divisors_eq_prod_sigmaPE l7 hl7_primes hl7_pw
        dsimp only [d7]
        rw [h]
        simp only [l7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        have hc3 : sigmaPE 3 2 = 13 := by decide
        calc sigmaPE 3 2 * (sigmaPE 5 4 * (sigmaPE 11 2 * (sigmaPE 257 2 *
              (sigmaPE p1 e1 * (sigmaPE p2 e2 * (sigmaPE p3 e3p * 1))))))
            = sigmaPE 3 2 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
                sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by ring
          _ = 13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
                sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by rw [hc3]
      rw [hd7_sig_eq, hd7_eq] at hd7_sig_lt
      rw [hn_eq] at hn_lt
      exact case_4_2_2_impossible hp1_p.pos (by omega) (by omega) (by omega)
        he1_pos he2_pos he3p_pos he4_pos hn_lt hd7_sig_lt
    · 
      have hDel_mem : Δ ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20] := by
        rcases hDel_even with ⟨k, hk⟩
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hk]; decide)
      have hck_t := List.all_eq_true.mp hsmall_all Δ hDel_mem
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hck_t
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hA0_sub_n) hs)
end Erdos470P257H1
theorem sub_H1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 :=
  Erdos470P257H1.box
end
section
namespace FourAfterTwoSeventyOne
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private def gap (t : ℕ) : Bool := t == 2 || t == 7 || t == 22
private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)
private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones
private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t
private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t
private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t
private lemma skip {l : List ℕ} {d t : ℕ} (ht : Reach l t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, by rw [List.toFinset_cons]; exact hs.trans (Finset.subset_insert _ _), he⟩
private lemma addHead {l : List ℕ} {d t : ℕ} (hd : d ∉ l) (ht : Reach l (t-d))
    (h : d ≤ t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  have hn : d ∉ s := fun hx => hd (List.mem_toFinset.mp (hs hx))
  refine ⟨insert d s, ?_, ?_⟩
  · rw [List.toFinset_cons]
    exact Finset.insert_subset_insert d hs
  · rw [Finset.sum_insert hn, he]; omega
private lemma ofMask {l : List ℕ} (hl : l.Nodup) (t : ℕ) (h : (mask l).testBit t = true) :
    Reach l t := by
  induction l generalizing t with
  | nil =>
    change (2 ^ 0 : ℕ).testBit t = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with hh | ⟨hh, hy⟩
    · exact skip (ih hn t hh)
    · exact addHead hx (ih hn _ hy) hh
private lemma ofOrdered {a b : ℕ} {l : List ℕ} (h : ordered a b l = true) :
    l.Nodup ∧ ∀ x ∈ l, x ∣ a ∧ x < b := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨hn, hh⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl _) (hh x hx).2, hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.2, h.1.1⟩
    · exact ⟨(hh y h').1, lt_trans (hh y h').2 h.1.1⟩
private lemma pay {l : List ℕ} {a n t : ℕ} (h : ordered a a l = true)
    (ha : a ∣ n) (hn : 0 < n) (hr : Reach l t) : Paid n t := by
  obtain ⟨s, hs, he⟩ := hr
  refine ⟨s, ?_, he⟩
  intro x hx
  obtain ⟨hd, hlt⟩ := (ofOrdered h).2 x (List.mem_toFinset.mp (hs hx))
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd ha, lt_of_lt_of_le hlt (Nat.le_of_dvd hn ha)⟩
private lemma ofCentral {l : List ℕ} {t : ℕ} (hn : l.Nodup) (h : central l l.sum = true)
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)
private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]
private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]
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
private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2
private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
      omega
    obtain ⟨u,hu,hs⟩ := base x hx hx'
    have hpay : Paid (a * q^j) y := by
      rcases hy with rfl | hh
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ih y hh hyl
    obtain ⟨v,hv,hs'⟩ := hpay
    obtain ⟨s,hsub,heq⟩ := combine ha hp hna (dvd_mul_right a (q^j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hsub, by rw [heq, hs, hs', ← hxy]⟩
private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h
private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega
private def seed : List ℕ :=
  [45375, 27225, 15125, 12375, 9075, 5445, 4125, 3025, 2475,
   1815, 1375, 1125, 1089, 825, 605, 495, 375, 363,
   275, 225, 165, 125, 121, 99, 75, 55, 45,
   33, 25, 15, 11, 9, 5, 3, 1]
private theorem seedFull : Full 136125 := by
  have h : ordered 136125 136125 seed = true := by decide +kernel
  have hsum : seed.sum = 133599 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))
private theorem seedTiny {n t : ℕ} (hd : 136125 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [45, 33, 25, 15, 11, 9, 5, 3, 1]
  have h : ordered 136125 136125 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x
private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x
private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩
private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩
private lemma padStep {a b q : ℕ} (ha : 136125 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩
private lemma padPow {a b q : ℕ} (ha : 136125 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih
private def Ready (a : ℕ) : Prop := 136125 ∣ a ∧ 0 < a ∧ Full a
private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 136125)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩
private theorem coreFull {u v : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) :
    Ready (3^2*5^u*11^v) := by
  have r0 : Ready 136125 := ⟨dvd_refl _, by decide, seedFull⟩
  have h5 : Pads 1089 5 :=
    ofPadTest (ds := [121,99,33,11,9,3,1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h5 (u-3)
  have h11 : Pads 1125 11 :=
    ofPadTest (ds := [75,45,25,15,9,5,3,1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h11 (v-2)
  have hEq : 3^2*5^u*11^v = 136125*5^(u-3)*11^(v-2) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 2+(v-2) by omega]
    rw [pow_add, pow_add]
    ring
  rw [hEq]
  exact r2
private def value (p q r s u v y i j k l : ℕ) :=
  3^2*5^u*11^v*271^y*p^i*q^j*r^k*s^l
private def total (p q r s u v y i j k l : ℕ) :=
  sigmaPE 3 2*sigmaPE 5 u*sigmaPE 11 v*sigmaPE 271 y*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
set_option maxHeartbeats 600000 in
private lemma limits {p q r s u v y i j k l : ℕ}
    (hp : 273 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y i j k l < total p q r s u v y i j k l) :
    10 * (total p q r s u v y i j k l - 2 * value p q r s u v y i j k l) ≤
      5 * value p q r s u v y i j k l := by
  have hr' : 183666009600 * total p q r s u v y i j k l ≤
      409170196875 * value p q r s u v y i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 5) (a := 4) (by decide) u))
      (sigma_bound (p := 11) (a := 10) (by decide) v))
      (sigma_bound (p := 271) (a := 270) (by decide) y))
      (sigma_bound (p := p) (a := 54) (by omega) i))
      (sigma_bound (p := q) (a := 54) (by omega) j))
      (sigma_bound (p := r) (a := 54) (by omega) k))
      (sigma_bound (p := s) (a := 54) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 25000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 900000000 ≤ a*p^i := le_trans (by decide : 900000000 ≤ 25000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 33000000000 ≤ a*p^i*q^j := le_trans (by decide : 33000000000 ≤ 900000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 1200000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1200000000000 ≤ 33000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 25000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 900000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 33000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 1200000000000*1100000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega
private lemma sigLow (p k d : ℕ) : sigmaPE p k * p^d ≤ sigmaPE p (k+d) := by
  induction k with
  | zero =>
    simp only [zero_add, sigmaPE, one_mul]
    cases d with
    | zero => simp [sigmaPE]
    | succ d => rw [sigmaPE]; omega
  | succ k ih =>
    have he : k+1+d = k+d+1 := by omega
    rw [sigmaPE, Nat.add_mul, ← pow_add, he, sigmaPE]
    exact Nat.add_le_add_right ih _
private lemma amgmFour (x y z t : ℕ) :
    256*(x*y*z*t) ≤ (x+y+z+t)^4 := by
  have pair (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
    rcases le_total a b with h|h
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
  calc
    _ = 16 * (4*(x*y) * (4*(z*t))) := by ring
    _ ≤ 16 * ((x+y)^2 * (z+t)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair x y) (pair z t))
    _ = (4*((x+y)*(z+t)))^2 := by ring
    _ ≤ ((x+y+(z+t))^2)^2 := Nat.pow_le_pow_left (pair (x+y) (z+t)) _
    _ = _ := by ring
private lemma fourBound {A W B p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 440*A < 221*W) (hb : 0 < B)
    (hn : N = A*(p*q*r*s)*B)
    (hs : W*((p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 880^4 < p*q*r*s := by
  let P := p*q*r*s
  let T := p*q*r+p*q*s+p*r*s+q*r*s
  have cover : P+T+1 ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    unfold P T
    ring_nf
    omega
  have infl : W*(P+T) < 2*A*P := by
    by_contra! he
    have h1 : 2*A*P+W ≤ W*((p+1)*(q+1)*(r+1)*(s+1)) := calc
      _ ≤ W*(P+T)+W := Nat.add_le_add_right he _
      _ = W*(P+T+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cover
    have h2 := (Nat.mul_le_mul_right B h1).trans hs
    rw [Nat.add_mul, show 2*A*P*B = 2*N by rw [hn]; unfold P; ring] at h2
    have h3 : W ≤ W*B := Nat.le_mul_of_pos_right _ hb
    omega
  have z := Nat.mul_le_mul_right P ratio.le
  have ht : 220*T < P := by
    suffices W*(220*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(220*T) = 220*(W*T) by ring]
    rw [show 440*A*P = 220*(2*A*P) by ring,
      show 221*W*P = 221*(W*P) by ring] at z
    omega
  have hm : 256*P^3 ≤ T^4 := calc
    _ = 256 * ((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s)) := by unfold P; ring
    _ ≤ T^4 := amgmFour _ _ _ _
  have hh : P^3*880^4 < P^3*P := calc
    _ = 220^4*(256*P^3) := by ring
    _ ≤ 220^4*T^4 := Nat.mul_le_mul_left _ hm
    _ = (220*T)^4 := by ring
    _ < P^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh
private lemma modThree {p : ℕ} (hp : p.Prime) (h : 3 < p) (nd : ¬ 3 ∣ p+1) :
    (p+1)%3 = 2 := by
  have hn : ¬ 3 ∣ p := by
    intro hd
    exact (ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd)
  rw [Nat.dvd_iff_mod_eq_zero] at hn nd
  omega
private lemma splitThree {x y : ℕ} (h : ¬ 3 ∣ x*y) : ¬ 3 ∣ x ∧ ¬ 3 ∣ y :=
  ⟨fun e => h (dvd_mul_of_dvd_left e _), fun e => h (dvd_mul_of_dvd_right e _)⟩
private lemma residue {p q r s w : ℕ} (hw : w%3 = 2)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (h : ¬ 3 ∣ w*(p+1)*(q+1)*(r+1)*(s+1)) :
    (w*(p+1)*(q+1)*(r+1)*(s+1))%3 = 2 := by
  obtain ⟨h1,ds⟩ := splitThree h
  obtain ⟨h2,dr⟩ := splitThree h1
  obtain ⟨h3,dq⟩ := splitThree h2
  have dp := (splitThree h3).2
  rw [Nat.mul_mod, Nat.mul_mod _ (r+1), Nat.mul_mod _ (q+1), Nat.mul_mod w (p+1),
    hw, modThree pp hp dp, modThree pq hq dq, modThree pr hr dr, modThree ps hs ds]
private lemma smallFactors {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ 9) :
    x ≤ 9 ∧ y ≤ 9 :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩
private lemma zeroPower {x d : ℕ} (hx : 9 < x) (h : x^d ≤ 9) : d = 0 := by
  by_contra! he
  have := grows (by omega : 0 < x) (by omega : 1 ≤ d)
  omega
set_option maxHeartbeats 600000 in
private lemma extras {p q r s a b c d e f g : ℕ}
    (hp : 273 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) < 10^21)
    (small : total p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) ≤
      2*value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g)+22) :
    5^a*11^b*271^c*p^d*q^e*r^f*s^g ≤ 9 := by
  let B := 5^a*11^b*271^c*p^d*q^e*r^f*s^g
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) =
      184449375*(p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 367294928*((p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (sigmaPE 3 2))
      (sigLow 5 4 a))
      (sigLow 11 2 b))
      (sigLow 271 1 c))
      (sigLow p 1 d))
      (sigLow q 1 e))
      (sigLow r 1 f))
      (sigLow s 1 g))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fourBound (by decide : 22 < 367294928)
    (by decide : 440*184449375 < 221*367294928) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 184449375 hlarge.le)
  change B ≤ 9
  omega
set_option maxHeartbeats 550000 in
private lemma avoidGap {p q r s u v y i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 273 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y i j k l < 10^21)
    (div : 136125 ∣ value p q r s u v y i j k l)
    (hab : 2 * value p q r s u v y i j k l < total p q r s u v y i j k l) :
    gap (total p q r s u v y i j k l - 2*value p q r s u v y i j k l) = false := by
  have dn : 3 ∣ value p q r s u v y i j k l := dvd_trans (by decide) div
  have del : 11 ∣ value p q r s u v y i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total p q r s u v y i j k l - 2*value p q r s u v y i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have nd : ¬ 3 ∣ total p q r s u v y i j k l := by omega
  have noFive : ¬ 3 ∣ sigmaPE 5 u := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hu4 : 4 ≤ u := by
    by_contra! hx
    apply noFive
    rw [show u = 3 by omega]
    decide
  have hu5 : u ≠ 5 := by
    intro h
    apply noFive
    rw [h]
    decide
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu4
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hx := extras hp hq hr hs bound (by omega)
  obtain ⟨x1,ls⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨x2,lr⟩ := smallFactors (by positivity) (by positivity) x1
  obtain ⟨x3,lq⟩ := smallFactors (by positivity) (by positivity) x2
  obtain ⟨x4,lp⟩ := smallFactors (by positivity) (by positivity) x3
  obtain ⟨x5,lm⟩ := smallFactors (by positivity) (by positivity) x4
  obtain ⟨x6,lb⟩ := smallFactors (by positivity) (by positivity) x5
  have ha : a = 0 := by
    by_contra! ne
    have := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)
    omega
  have hb := zeroPower (by decide) lb
  have hc := zeroPower (by decide) lm
  have hd := zeroPower (by omega) lp
  have he := zeroPower (by omega) lq
  have hf := zeroPower (by omega) lr
  have hg := zeroPower (by omega) ls
  subst a b c d e f g
  have hw : total p q r s 4 2 1 1 1 1 1 =
      367294928*(p+1)*(q+1)*(r+1)*(s+1) := by
    unfold total
    norm_num [sigmaPE]
    ring
  simp only [Nat.add_zero, hw] at absent nd
  simp only [Nat.add_zero] at dn del
  have hdw : 11 ∣ 367294928*(p+1)*(q+1)*(r+1)*(s+1) := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    decide
  have res := residue (by decide : 367294928%3 = 2) pp pq pr ps
    (by omega) (by omega) (by omega) (by omega) nd
  have last {m n : ℕ} (d3 : 3 ∣ n) (d11 : 11 ∣ n) (dm : 11 ∣ m) (r3 : m%3 = 2)
      (h : m-2*n = 2 ∨ m-2*n = 7 ∨ m-2*n = 22) : False := by omega
  exact last dn del hdw res absent
private lemma fixedPrime : Nat.Prime 271 := by norm_num
private lemma noFixed {p u v y : ℕ} (pp : p.Prime) (hp : 273 ≤ p) :
    ¬ p ∣ 3^2*5^u*11^v*271^y :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 2) pp (by decide) (by omega))
      (ndvd_pow (p := 5) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 11) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 271) (e := y) pp fixedPrime (by omega)))
private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (3^2*5^u*11^v*271^y).divisors, d = sigmaPE 3 2*sigmaPE 5 u*sigmaPE 11 v*sigmaPE 271 y := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p271 : Nat.Prime 271 := fixedPrime
  have h5 : ¬ 5 ∣ 3^2 :=
    (ndvd_pow (p := 3) (e := 2) p5 p3 (by decide))
  have h11 : ¬ 11 ∣ 3^2*5^u :=
    (ndvd_mul2 p11 (ndvd_pow (p := 3) (e := 2) p11 p3 (by decide))
      (ndvd_pow (p := 5) (e := u) p11 p5 (by decide)))
  have h271 : ¬ 271 ∣ 3^2*5^u*11^v :=
    (ndvd_mul2 p271 (ndvd_mul2 p271 (ndvd_pow (p := 3) (e := 2) p271 p3 (by decide))
      (ndvd_pow (p := 5) (e := u) p271 p5 (by decide)))
      (ndvd_pow (p := 11) (e := v) p271 p11 (by decide)))
  rw [sig_mul_pow p271 h271,
    sig_mul_pow p11 h11,
    sig_mul_pow p5 h5,
    sum_divisors_prime_pow_eq_sigmaPE p3 2]
set_option maxHeartbeats 650000 in
theorem notWeird {p q r s u v y i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 273 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y i j k l < 10^21)
    (hw : (value p q r s u v y i j k l).Weird) : False := by
  have hnp : ¬ p ∣ 3^2*5^u*11^v*271^y :=
    (noFixed pp (by omega))
  have hnq : ¬ q ∣ 3^2*5^u*11^v*271^y*p^i :=
    (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^2*5^u*11^v*271^y*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^2*5^u*11^v*271^y*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value p q r s u v y i j k l
  let w := total p q r s u v y i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sigBase]
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv
  have hb := Nat.le_of_dvd hpos hbase
  have pm : Nat.Prime 271 := fixedPrime
  have hnm : ¬ 271 ∣ 3^2*5^u*11^v :=
    ndvd_mul2 pm (ndvd_mul2 pm (ndvd_pow pm (by decide) (by decide))
      (ndvd_pow pm (by decide) (by decide))) (ndvd_pow pm (by decide) (by decide))
  have fm := extend hpos pm hnm (by omega) hB y
  have hlower : 25000000 ≤ 3^2*5^u*11^v*271^y :=
    le_trans (by decide : 25000000 ≤ 136125*271) (Nat.mul_le_mul hb (grows pm.pos hy))
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 136125 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pp pq pr ps hp hq hr hs hu hv hy hi hj hk hl bound hd hab)
    · have cap := limits hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))
end FourAfterTwoSeventyOne
theorem sub_H2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,y⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  suffices h : ∀ N : ℕ, N = FourAfterTwoSeventyOne.value p q r s u v y i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FourAfterTwoSeventyOne.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FourAfterTwoSeventyOne.notWeird pp pq pr ps hp hq hr hs
    hu hv hy hi hj hk hl hN hweird
end
section
namespace FourAfterTwoSeventySeven
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private def gap (t : ℕ) : Bool := t == 2 || t == 7 || t == 22
private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)
private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones
private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t
private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t
private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t
private lemma skip {l : List ℕ} {d t : ℕ} (ht : Reach l t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, by rw [List.toFinset_cons]; exact hs.trans (Finset.subset_insert _ _), he⟩
private lemma addHead {l : List ℕ} {d t : ℕ} (hd : d ∉ l) (ht : Reach l (t-d))
    (h : d ≤ t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  have hn : d ∉ s := fun hx => hd (List.mem_toFinset.mp (hs hx))
  refine ⟨insert d s, ?_, ?_⟩
  · rw [List.toFinset_cons]
    exact Finset.insert_subset_insert d hs
  · rw [Finset.sum_insert hn, he]; omega
private lemma ofMask {l : List ℕ} (hl : l.Nodup) (t : ℕ) (h : (mask l).testBit t = true) :
    Reach l t := by
  induction l generalizing t with
  | nil =>
    change (2 ^ 0 : ℕ).testBit t = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with hh | ⟨hh, hy⟩
    · exact skip (ih hn t hh)
    · exact addHead hx (ih hn _ hy) hh
private lemma ofOrdered {a b : ℕ} {l : List ℕ} (h : ordered a b l = true) :
    l.Nodup ∧ ∀ x ∈ l, x ∣ a ∧ x < b := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨hn, hh⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl _) (hh x hx).2, hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.2, h.1.1⟩
    · exact ⟨(hh y h').1, lt_trans (hh y h').2 h.1.1⟩
private lemma pay {l : List ℕ} {a n t : ℕ} (h : ordered a a l = true)
    (ha : a ∣ n) (hn : 0 < n) (hr : Reach l t) : Paid n t := by
  obtain ⟨s, hs, he⟩ := hr
  refine ⟨s, ?_, he⟩
  intro x hx
  obtain ⟨hd, hlt⟩ := (ofOrdered h).2 x (List.mem_toFinset.mp (hs hx))
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd ha, lt_of_lt_of_le hlt (Nat.le_of_dvd hn ha)⟩
private lemma ofCentral {l : List ℕ} {t : ℕ} (hn : l.Nodup) (h : central l l.sum = true)
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)
private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]
private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]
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
private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2
private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
      omega
    obtain ⟨u,hu,hs⟩ := base x hx hx'
    have hpay : Paid (a * q^j) y := by
      rcases hy with rfl | hh
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ih y hh hyl
    obtain ⟨v,hv,hs'⟩ := hpay
    obtain ⟨s,hsub,heq⟩ := combine ha hp hna (dvd_mul_right a (q^j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hsub, by rw [heq, hs, hs', ← hxy]⟩
private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h
private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega
private def seed : List ℕ :=
  [45375, 27225, 15125, 12375, 9075, 5445, 4125, 3025, 2475,
   1815, 1375, 1125, 1089, 825, 605, 495, 375, 363,
   275, 225, 165, 125, 121, 99, 75, 55, 45,
   33, 25, 15, 11, 9, 5, 3, 1]
private theorem seedFull : Full 136125 := by
  have h : ordered 136125 136125 seed = true := by decide +kernel
  have hsum : seed.sum = 133599 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))
private theorem seedTiny {n t : ℕ} (hd : 136125 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [45, 33, 25, 15, 11, 9, 5, 3, 1]
  have h : ordered 136125 136125 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x
private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x
private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩
private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩
private lemma padStep {a b q : ℕ} (ha : 136125 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩
private lemma padPow {a b q : ℕ} (ha : 136125 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih
private def Ready (a : ℕ) : Prop := 136125 ∣ a ∧ 0 < a ∧ Full a
private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 136125)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩
private theorem coreFull {u v : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) :
    Ready (3^2*5^u*11^v) := by
  have r0 : Ready 136125 := ⟨dvd_refl _, by decide, seedFull⟩
  have h5 : Pads 1089 5 :=
    ofPadTest (ds := [121,99,33,11,9,3,1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h5 (u-3)
  have h11 : Pads 1125 11 :=
    ofPadTest (ds := [75,45,25,15,9,5,3,1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h11 (v-2)
  have hEq : 3^2*5^u*11^v = 136125*5^(u-3)*11^(v-2) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 2+(v-2) by omega]
    rw [pow_add, pow_add]
    ring
  rw [hEq]
  exact r2
private def value (p q r s u v y i j k l : ℕ) :=
  3^2*5^u*11^v*277^y*p^i*q^j*r^k*s^l
private def total (p q r s u v y i j k l : ℕ) :=
  sigmaPE 3 2*sigmaPE 5 u*sigmaPE 11 v*sigmaPE 277 y*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
set_option maxHeartbeats 600000 in
private lemma limits {p q r s u v y i j k l : ℕ}
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y i j k l < total p q r s u v y i j k l) :
    10 * (total p q r s u v y i j k l - 2 * value p q r s u v y i j k l) ≤
      5 * value p q r s u v y i j k l := by
  have hr' : 187747476480 * total p q r s u v y i j k l ≤
      418229315625 * value p q r s u v y i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 5) (a := 4) (by decide) u))
      (sigma_bound (p := 11) (a := 10) (by decide) v))
      (sigma_bound (p := 277) (a := 276) (by decide) y))
      (sigma_bound (p := p) (a := 54) (by omega) i))
      (sigma_bound (p := q) (a := 54) (by omega) j))
      (sigma_bound (p := r) (a := 54) (by omega) k))
      (sigma_bound (p := s) (a := 54) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 25000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 900000000 ≤ a*p^i := le_trans (by decide : 900000000 ≤ 25000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 33000000000 ≤ a*p^i*q^j := le_trans (by decide : 33000000000 ≤ 900000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 1200000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1200000000000 ≤ 33000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 25000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 900000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 33000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 1200000000000*1100000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega
private lemma sigLow (p k d : ℕ) : sigmaPE p k * p^d ≤ sigmaPE p (k+d) := by
  induction k with
  | zero =>
    simp only [zero_add, sigmaPE, one_mul]
    cases d with
    | zero => simp [sigmaPE]
    | succ d => rw [sigmaPE]; omega
  | succ k ih =>
    have he : k+1+d = k+d+1 := by omega
    rw [sigmaPE, Nat.add_mul, ← pow_add, he, sigmaPE]
    exact Nat.add_le_add_right ih _
private lemma amgmFour (x y z t : ℕ) :
    256*(x*y*z*t) ≤ (x+y+z+t)^4 := by
  have pair (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
    rcases le_total a b with h|h
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
  calc
    _ = 16 * (4*(x*y) * (4*(z*t))) := by ring
    _ ≤ 16 * ((x+y)^2 * (z+t)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair x y) (pair z t))
    _ = (4*((x+y)*(z+t)))^2 := by ring
    _ ≤ ((x+y+(z+t))^2)^2 := Nat.pow_le_pow_left (pair (x+y) (z+t)) _
    _ = _ := by ring
private lemma fourBound {A W B p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 440*A < 221*W) (hb : 0 < B)
    (hn : N = A*(p*q*r*s)*B)
    (hs : W*((p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 880^4 < p*q*r*s := by
  let P := p*q*r*s
  let T := p*q*r+p*q*s+p*r*s+q*r*s
  have cover : P+T+1 ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    unfold P T
    ring_nf
    omega
  have infl : W*(P+T) < 2*A*P := by
    by_contra! he
    have h1 : 2*A*P+W ≤ W*((p+1)*(q+1)*(r+1)*(s+1)) := calc
      _ ≤ W*(P+T)+W := Nat.add_le_add_right he _
      _ = W*(P+T+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cover
    have h2 := (Nat.mul_le_mul_right B h1).trans hs
    rw [Nat.add_mul, show 2*A*P*B = 2*N by rw [hn]; unfold P; ring] at h2
    have h3 : W ≤ W*B := Nat.le_mul_of_pos_right _ hb
    omega
  have z := Nat.mul_le_mul_right P ratio.le
  have ht : 220*T < P := by
    suffices W*(220*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(220*T) = 220*(W*T) by ring]
    rw [show 440*A*P = 220*(2*A*P) by ring,
      show 221*W*P = 221*(W*P) by ring] at z
    omega
  have hm : 256*P^3 ≤ T^4 := calc
    _ = 256 * ((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s)) := by unfold P; ring
    _ ≤ T^4 := amgmFour _ _ _ _
  have hh : P^3*880^4 < P^3*P := calc
    _ = 220^4*(256*P^3) := by ring
    _ ≤ 220^4*T^4 := Nat.mul_le_mul_left _ hm
    _ = (220*T)^4 := by ring
    _ < P^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh
private lemma modThree {p : ℕ} (hp : p.Prime) (h : 3 < p) (nd : ¬ 3 ∣ p+1) :
    (p+1)%3 = 2 := by
  have hn : ¬ 3 ∣ p := by
    intro hd
    exact (ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd)
  rw [Nat.dvd_iff_mod_eq_zero] at hn nd
  omega
private lemma splitThree {x y : ℕ} (h : ¬ 3 ∣ x*y) : ¬ 3 ∣ x ∧ ¬ 3 ∣ y :=
  ⟨fun e => h (dvd_mul_of_dvd_left e _), fun e => h (dvd_mul_of_dvd_right e _)⟩
private lemma residue {p q r s w : ℕ} (hw : w%3 = 2)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (h : ¬ 3 ∣ w*(p+1)*(q+1)*(r+1)*(s+1)) :
    (w*(p+1)*(q+1)*(r+1)*(s+1))%3 = 2 := by
  obtain ⟨h1,ds⟩ := splitThree h
  obtain ⟨h2,dr⟩ := splitThree h1
  obtain ⟨h3,dq⟩ := splitThree h2
  have dp := (splitThree h3).2
  rw [Nat.mul_mod, Nat.mul_mod _ (r+1), Nat.mul_mod _ (q+1), Nat.mul_mod w (p+1),
    hw, modThree pp hp dp, modThree pq hq dq, modThree pr hr dr, modThree ps hs ds]
private lemma smallFactors {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ 9) :
    x ≤ 9 ∧ y ≤ 9 :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩
private lemma zeroPower {x d : ℕ} (hx : 9 < x) (h : x^d ≤ 9) : d = 0 := by
  by_contra! he
  have := grows (by omega : 0 < x) (by omega : 1 ≤ d)
  omega
set_option maxHeartbeats 600000 in
private lemma extras {p q r s a b c d e f g : ℕ}
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) < 10^21)
    (small : total p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) ≤
      2*value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g)+22) :
    5^a*11^b*277^c*p^d*q^e*r^f*s^g ≤ 9 := by
  let B := 5^a*11^b*277^c*p^d*q^e*r^f*s^g
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) =
      188533125*(p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 375397022*((p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (sigmaPE 3 2))
      (sigLow 5 4 a))
      (sigLow 11 2 b))
      (sigLow 277 1 c))
      (sigLow p 1 d))
      (sigLow q 1 e))
      (sigLow r 1 f))
      (sigLow s 1 g))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fourBound (by decide : 22 < 375397022)
    (by decide : 440*188533125 < 221*375397022) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 188533125 hlarge.le)
  change B ≤ 9
  omega
set_option maxHeartbeats 550000 in
private lemma avoidGap {p q r s u v y i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y i j k l < 10^21)
    (div : 136125 ∣ value p q r s u v y i j k l)
    (hab : 2 * value p q r s u v y i j k l < total p q r s u v y i j k l) :
    gap (total p q r s u v y i j k l - 2*value p q r s u v y i j k l) = false := by
  have dn : 3 ∣ value p q r s u v y i j k l := dvd_trans (by decide) div
  have del : 11 ∣ value p q r s u v y i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total p q r s u v y i j k l - 2*value p q r s u v y i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have nd : ¬ 3 ∣ total p q r s u v y i j k l := by omega
  have noFive : ¬ 3 ∣ sigmaPE 5 u := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hu4 : 4 ≤ u := by
    by_contra! hx
    apply noFive
    rw [show u = 3 by omega]
    decide
  have hu5 : u ≠ 5 := by
    intro h
    apply noFive
    rw [h]
    decide
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu4
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hx := extras hp hq hr hs bound (by omega)
  obtain ⟨x1,ls⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨x2,lr⟩ := smallFactors (by positivity) (by positivity) x1
  obtain ⟨x3,lq⟩ := smallFactors (by positivity) (by positivity) x2
  obtain ⟨x4,lp⟩ := smallFactors (by positivity) (by positivity) x3
  obtain ⟨x5,lm⟩ := smallFactors (by positivity) (by positivity) x4
  obtain ⟨x6,lb⟩ := smallFactors (by positivity) (by positivity) x5
  have ha : a = 0 := by
    by_contra! ne
    have := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)
    omega
  have hb := zeroPower (by decide) lb
  have hc := zeroPower (by decide) lm
  have hd := zeroPower (by omega) lp
  have he := zeroPower (by omega) lq
  have hf := zeroPower (by omega) lr
  have hg := zeroPower (by omega) ls
  subst a b c d e f g
  have hw : total p q r s 4 2 1 1 1 1 1 =
      375397022*(p+1)*(q+1)*(r+1)*(s+1) := by
    unfold total
    norm_num [sigmaPE]
    ring
  simp only [Nat.add_zero, hw] at absent nd
  simp only [Nat.add_zero] at dn del
  have hdw : 11 ∣ 375397022*(p+1)*(q+1)*(r+1)*(s+1) := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    decide
  have res := residue (by decide : 375397022%3 = 2) pp pq pr ps
    (by omega) (by omega) (by omega) (by omega) nd
  have last {m n : ℕ} (d3 : 3 ∣ n) (d11 : 11 ∣ n) (dm : 11 ∣ m) (r3 : m%3 = 2)
      (h : m-2*n = 2 ∨ m-2*n = 7 ∨ m-2*n = 22) : False := by omega
  exact last dn del hdw res absent
private lemma fixedPrime : Nat.Prime 277 := by norm_num
private lemma noFixed {p u v y : ℕ} (pp : p.Prime) (hp : 279 ≤ p) :
    ¬ p ∣ 3^2*5^u*11^v*277^y :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 2) pp (by decide) (by omega))
      (ndvd_pow (p := 5) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 11) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 277) (e := y) pp fixedPrime (by omega)))
private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (3^2*5^u*11^v*277^y).divisors, d = sigmaPE 3 2*sigmaPE 5 u*sigmaPE 11 v*sigmaPE 277 y := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p277 : Nat.Prime 277 := fixedPrime
  have h5 : ¬ 5 ∣ 3^2 :=
    (ndvd_pow (p := 3) (e := 2) p5 p3 (by decide))
  have h11 : ¬ 11 ∣ 3^2*5^u :=
    (ndvd_mul2 p11 (ndvd_pow (p := 3) (e := 2) p11 p3 (by decide))
      (ndvd_pow (p := 5) (e := u) p11 p5 (by decide)))
  have h277 : ¬ 277 ∣ 3^2*5^u*11^v :=
    (ndvd_mul2 p277 (ndvd_mul2 p277 (ndvd_pow (p := 3) (e := 2) p277 p3 (by decide))
      (ndvd_pow (p := 5) (e := u) p277 p5 (by decide)))
      (ndvd_pow (p := 11) (e := v) p277 p11 (by decide)))
  rw [sig_mul_pow p277 h277,
    sig_mul_pow p11 h11,
    sig_mul_pow p5 h5,
    sum_divisors_prime_pow_eq_sigmaPE p3 2]
set_option maxHeartbeats 650000 in
theorem notWeird {p q r s u v y i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y i j k l < 10^21)
    (hw : (value p q r s u v y i j k l).Weird) : False := by
  have hnp : ¬ p ∣ 3^2*5^u*11^v*277^y :=
    (noFixed pp (by omega))
  have hnq : ¬ q ∣ 3^2*5^u*11^v*277^y*p^i :=
    (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^2*5^u*11^v*277^y*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^2*5^u*11^v*277^y*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value p q r s u v y i j k l
  let w := total p q r s u v y i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sigBase]
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv
  have hb := Nat.le_of_dvd hpos hbase
  have pm : Nat.Prime 277 := fixedPrime
  have hnm : ¬ 277 ∣ 3^2*5^u*11^v :=
    ndvd_mul2 pm (ndvd_mul2 pm (ndvd_pow pm (by decide) (by decide))
      (ndvd_pow pm (by decide) (by decide))) (ndvd_pow pm (by decide) (by decide))
  have fm := extend hpos pm hnm (by omega) hB y
  have hlower : 25000000 ≤ 3^2*5^u*11^v*277^y :=
    le_trans (by decide : 25000000 ≤ 136125*277) (Nat.mul_le_mul hb (grows pm.pos hy))
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 136125 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pp pq pr ps hp hq hr hs hu hv hy hi hj hk hl bound hd hab)
    · have cap := limits hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))
end FourAfterTwoSeventySeven
theorem sub_H3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,y⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  suffices h : ∀ N : ℕ, N = FourAfterTwoSeventySeven.value p q r s u v y i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FourAfterTwoSeventySeven.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FourAfterTwoSeventySeven.notWeird pp pq pr ps hp hq hr hs
    hu hv hy hi hj hk hl hN hweird
end
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.main sub_H1 sub_H2 sub_H3

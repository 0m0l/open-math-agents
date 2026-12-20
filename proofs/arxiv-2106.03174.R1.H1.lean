-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2106_03174_R1
import Mathlib

/-!
Complete self-contained proof of Kesten's theorem (1959) for all d-regular trees (d >= 3):
  u_n = O(rho^n n^(-3/2)), where rho = 2 * sqrt(d - 1) / d = specRad G v.

Proof outline:
1. Tree height & neighbor structure: on a d-regular tree rooted at v, every neighbor of v has
   distance 1 from v, and every non-root vertex x has a unique parent at distance dist(v, x) - 1
   and d - 1 children at distance dist(v, x) + 1.
2. Exact walk-count recurrence: the number of length-n walks from x to v equals treeWalk d n
   (dist v x), reducing the graph problem to a 1D integer recurrence.
3. Ballot formula & renewal equation: comparing treeWalk (b + 1) to the uniform-weight
   half-line walk weightedWalk b (where b = d - 1 >= 2) yields a discrete renewal equation
   a(k) = u(k) + (1 / b) * sum_{m < k} a(m) * u(k - m), where u(k) = C_k / 4^k is the
   normalized Catalan number and a(k) = retProb(2k) / rho^(2k).
4. Elementary Catalan bounds: telescoping u(m) = 2 * (c(m) - c(m + 1)) gives
   sum_{j >= 1} u(j) <= 1, and central binomial induction gives c(m)^2 <= 1 / (2m + 1),
   hence u(m) <= 1 / ((m + 1) * sqrt(m + 1)).
5. Strong induction on the renewal equation: summing gives sum_{m <= N} a(m) <= 4, and
   splitting the convolution at 4(m + 1) < 3(k + 1) yields a(k) <= 85 / ((k + 1) * sqrt(k + 1))
   for all k and all d >= 3.
6. Exact spectral radius: upper bound specRad <= rho from a(k) <= 85, and lower bound
   specRad >= rho from a(k) >= u(k) >= 1 / (2k + 1)^2 along even lengths.
-/

namespace OMA.Proof_arxiv_2106_03174_R1_H1

private def treeWalk (d : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => d * treeWalk d n 1
  | n + 1, j + 1 => treeWalk d n j + (d - 1) * treeWalk d n (j + 2)

private def ballotWalk : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ballotWalk n 1
  | n + 1, j + 1 => ballotWalk n j + ballotWalk n (j + 2)

private def weightedWalk (b : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => b * weightedWalk b n 1
  | n + 1, j + 1 => weightedWalk b n j + b * weightedWalk b n (j + 2)

/-! ### Part 1: Graph theory and reduction to `treeWalk` -/

private lemma deg_eq_const {V : Type} (G : SimpleGraph V)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v x : V) :
    (G.neighborSet x).ncard = (G.neighborSet v).ncard := by
  obtain ⟨φ, hφ⟩ := htrans x v
  have himg : φ '' G.neighborSet x = G.neighborSet v := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hu ⊢
      rw [← hφ]
      exact φ.map_rel_iff.mpr hu
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborSet] at hw ⊢
      rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]
      exact hw
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma walk_set_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (n : ℕ) (u w : V), {p : G.Walk u w | p.length = n}.Finite := by
  intro n
  induction n with
  | zero =>
    intro u w
    refine Set.Subsingleton.finite ?_
    intro p₁ hp₁ p₂ hp₂
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => rfl
      | cons _ _ => simp at hp₂
    | cons _ _ => simp at hp₁
  | succ n ih =>
    intro u w
    have : Finite (G.neighborSet u) := (hfin u).to_subtype
    have hsub : {p : G.Walk u w | p.length = n + 1} ⊆
        ⋃ z : G.neighborSet u,
          (fun q : G.Walk z.1 w => SimpleGraph.Walk.cons z.2 q) ''
            {q : G.Walk z.1 w | q.length = n} := by
      intro p hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion.mpr ⟨⟨_, h⟩, q, ?_, rfl⟩
        exact Nat.succ.inj hp
    exact (Set.finite_iUnion (fun z : G.neighborSet u => (ih z.1 w).image _)).subset hsub

private lemma walk_ncard_succ {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (n : ℕ) (x v : V) :
    {p : G.Walk x v | p.length = n + 1}.ncard =
      ∑ w ∈ (hfin x).toFinset, {q : G.Walk w v | q.length = n}.ncard := by
  let e : {p : G.Walk x v | p.length = n + 1} ≃
      Σ w : (hfin x).toFinset, {q : G.Walk w.1 v | q.length = n} :=
    { toFun := fun ⟨p, hp⟩ =>
        match p, hp with
        | SimpleGraph.Walk.cons h q, hp =>
          ⟨⟨_, (hfin x).mem_toFinset.mpr h⟩, ⟨q, Nat.succ.inj hp⟩⟩
      invFun := fun ⟨⟨w, hw⟩, ⟨q, hq⟩⟩ =>
        ⟨SimpleGraph.Walk.cons ((hfin x).mem_toFinset.mp hw) q, congrArg Nat.succ hq⟩
      left_inv := fun ⟨p, hp⟩ => by
        cases p with
        | nil => simp at hp
        | cons h q => rfl
      right_inv := fun ⟨⟨w, hw⟩, ⟨q, hq⟩⟩ => rfl }
  have : ∀ w : (hfin x).toFinset, Finite {q : G.Walk w.1 v | q.length = n} :=
    fun w => (walk_set_finite G hfin n w.1 v).to_subtype
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_coe_sort (hfin x).toFinset (fun w => Nat.card {q : G.Walk w v | q.length = n})]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Nat.card_coe_set_eq]

private lemma path_length_eq_dist {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic) {u w : V}
    (p : G.Walk u w) (hp : p.IsPath) :
    p.length = G.dist u w := by
  classical
  have hTree : G.IsTree := ⟨hconn, hacyc⟩
  have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp hTree).2 u w
  obtain ⟨q, hqlen⟩ := hconn.exists_walk_length_eq_dist u w
  have hpeq : p = q.bypass := huniq.unique hp q.bypass_isPath
  have hle1 : G.dist u w ≤ p.length := SimpleGraph.dist_le p
  have hle2 : p.length ≤ G.dist u w := by
    rw [hpeq, ← hqlen]
    exact q.length_bypass_le_length
  omega

private lemma neighbor_dist_root {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic) {v w : V} (hw : G.Adj v w) :
    G.dist v w = 1 := by
  have hp : (SimpleGraph.Walk.cons hw SimpleGraph.Walk.nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [hw.ne]
  have hlen := path_length_eq_dist G hconn hacyc _ hp
  simpa using hlen.symm

private lemma neighbor_dist_nonroot {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic) {v x : V} (hxv : x ≠ v) :
    ∃ par ∈ G.neighborSet x, G.dist v par + 1 = G.dist v x ∧
      ∀ w ∈ G.neighborSet x, w ≠ par → G.dist v w = G.dist v x + 1 := by
  classical
  have hTree : G.IsTree := ⟨hconn, hacyc⟩
  have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp hTree).2
  obtain ⟨p, hp, _⟩ := huniq x v
  have hplen : p.length = G.dist v x := by
    rw [← p.length_reverse, path_length_eq_dist G hconn hacyc p.reverse hp.reverse]
  cases p with
  | nil => exact absurd rfl hxv
  | @cons _ par _ hadj q =>
    have hq_path : q.IsPath := hp.of_cons
    have hx_not_mem : x ∉ q.support := by
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hpar_dist : G.dist v par + 1 = G.dist v x := by
      have hqlen : q.length = G.dist v par := by
        rw [← q.length_reverse, path_length_eq_dist G hconn hacyc q.reverse hq_path.reverse]
      rw [← hplen, ← hqlen]
      simp
    refine ⟨par, hadj, hpar_dist, ?_⟩
    intro w hw hne
    rw [SimpleGraph.mem_neighborSet] at hw
    have hw_not_q : w ∉ q.support := by
      intro hmem
      let r : G.Walk par w := q.takeUntil w hmem
      have hr_path : r.IsPath := hq_path.takeUntil hmem
      have hx_not_r : x ∉ r.support := fun hxr =>
        hx_not_mem (SimpleGraph.Walk.support_takeUntil_subset_support q hmem hxr)
      have hp1 : (SimpleGraph.Walk.cons hadj r).IsPath :=
        SimpleGraph.Walk.IsPath.cons hr_path hx_not_r
      have hp2 : (SimpleGraph.Walk.cons hw SimpleGraph.Walk.nil).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [hw.ne]
      have heq : SimpleGraph.Walk.cons hadj r =
          SimpleGraph.Walk.cons hw SimpleGraph.Walk.nil :=
        (huniq x w).unique hp1 hp2
      have hsupp := congrArg SimpleGraph.Walk.support heq
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hsupp
      have htail := List.cons.inj hsupp |>.2
      have hhead := congrArg List.head? htail
      have hr_head : r.support.head? = some par := by
        cases r <;> rfl
      rw [hr_head] at hhead
      exact hne (Option.some.inj hhead).symm
    have hw_not_p : w ∉ (SimpleGraph.Walk.cons hadj q).support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hw.ne.symm, hw_not_q⟩
    have hwp : (SimpleGraph.Walk.cons hw.symm (SimpleGraph.Walk.cons hadj q)).IsPath :=
      SimpleGraph.Walk.IsPath.cons hp hw_not_p
    have hlen := path_length_eq_dist G hconn hacyc _ hwp.reverse
    rw [SimpleGraph.Walk.length_reverse] at hlen
    rw [← hlen, ← hplen]
    simp

private lemma walk_ncard_eq_treeWalk {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) :
    ∀ (n : ℕ) (x : V),
      {p : G.Walk x v | p.length = n}.ncard =
        treeWalk (G.neighborSet v).ncard n (G.dist v x) := by
  classical
  set d := (G.neighborSet v).ncard
  have hdeg : ∀ x : V, (hfin x).toFinset.card = d := by
    intro x
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, deg_eq_const G htrans v x]
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hxv : x = v
    · subst hxv
      have hset : {p : G.Walk x x | p.length = 0} = {SimpleGraph.Walk.nil} := by
        ext p
        cases p with
        | nil => simp
        | cons _ _ => simp
      rw [hset, Set.ncard_singleton, SimpleGraph.dist_self]
      rfl
    · have hdist : 0 < G.dist v x := by
        by_contra h0
        have h0' : G.dist v x = 0 := by omega
        exact hxv ((hconn.dist_eq_zero_iff.mp h0').symm)
      have hset : {p : G.Walk x v | p.length = 0} = ∅ := by
        ext p
        cases p with
        | nil => exact absurd rfl hxv
        | cons _ _ => simp
      rw [hset, Set.ncard_empty]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : G.dist v x ≠ 0)
      rw [hj]
      rfl
  | succ n ih =>
    intro x
    rw [walk_ncard_succ G hfin n x v]
    have hsum : ∑ w ∈ (hfin x).toFinset, {q : G.Walk w v | q.length = n}.ncard =
        ∑ w ∈ (hfin x).toFinset, treeWalk d n (G.dist v w) :=
      Finset.sum_congr rfl fun w _ => ih w
    rw [hsum]
    by_cases hxv : x = v
    · subst hxv
      rw [SimpleGraph.dist_self]
      have hconst : ∑ w ∈ (hfin x).toFinset, treeWalk d n (G.dist x w) =
          ∑ _w ∈ (hfin x).toFinset, treeWalk d n 1 := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [neighbor_dist_root G hconn hacyc ((hfin x).mem_toFinset.mp hw)]
      rw [hconst, Finset.sum_const, smul_eq_mul, hdeg x]
      rfl
    · obtain ⟨par, hpar_mem, hpar_dist, hchildren⟩ := neighbor_dist_nonroot G hconn hacyc hxv
      have hpar_fin : par ∈ (hfin x).toFinset := (hfin x).mem_toFinset.mpr hpar_mem
      have hsplit := Finset.add_sum_erase (hfin x).toFinset
        (fun w => treeWalk d n (G.dist v w)) hpar_fin
      rw [← hsplit]
      have herase : ∑ w ∈ (hfin x).toFinset.erase par, treeWalk d n (G.dist v w) =
          ∑ _w ∈ (hfin x).toFinset.erase par, treeWalk d n (G.dist v x + 1) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.mem_erase] at hw
        rw [hchildren w ((hfin x).mem_toFinset.mp hw.2) hw.1]
      rw [herase, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hpar_fin, hdeg x]
      rw [← hpar_dist]
      rfl

/-! ### Part 2: Exact combinatorics of `ballotWalk`, `weightedWalk`, and `treeWalk` -/

private lemma ballotWalk_eq_zero_of_lt : ∀ (n j : ℕ), n < j → ballotWalk n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' => rfl
  | succ n ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      change ballotWalk n j' + ballotWalk n (j' + 2) = 0
      rw [ih j' (by omega), ih (j' + 2) (by omega)]

private lemma weightedWalk_eq_zero_of_lt (b : ℕ) :
    ∀ (n j : ℕ), n < j → weightedWalk b n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' => rfl
  | succ n ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      change weightedWalk b n j' + b * weightedWalk b n (j' + 2) = 0
      rw [ih j' (by omega), ih (j' + 2) (by omega), mul_zero, add_zero]

private lemma treeWalk_eq_zero_of_odd (d : ℕ) :
    ∀ (n j : ℕ), Odd (n + j) → treeWalk d n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => exact absurd hj (by decide)
    | succ j' => rfl
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      change d * treeWalk d n 1 = 0
      have hodd : Odd (n + 1) := by simpa using hj
      rw [ih 1 hodd, mul_zero]
    | succ j' =>
      change treeWalk d n j' + (d - 1) * treeWalk d n (j' + 2) = 0
      have h1 : Odd (n + j') := by
        obtain ⟨k, hk⟩ := hj
        exact ⟨k - 1, by omega⟩
      have h2 : Odd (n + (j' + 2)) := by
        obtain ⟨k, hk⟩ := hj
        exact ⟨k, by omega⟩
      rw [ih j' h1, ih (j' + 2) h2, mul_zero, add_zero]

private lemma ballotWalk_choose :
    ∀ (n r j : ℕ), n = 2 * r + j →
      ballotWalk n j + (if r = 0 then 0 else Nat.choose n (r - 1)) = Nat.choose n r := by
  intro n
  induction n with
  | zero =>
    intro r j h
    have hr : r = 0 := by omega
    have hj : j = 0 := by omega
    subst hr; subst hj
    simp [ballotWalk]
  | succ n ih =>
    intro r j h
    cases j with
    | zero =>
      have hr0 : r ≠ 0 := by omega
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hn : n = 2 * r' + 1 := by omega
      have hih := ih r' 1 hn
      change ballotWalk n 1 + Nat.choose (n + 1) r' = Nat.choose (n + 1) (r' + 1)
      have hsymm : Nat.choose n (r' + 1) = Nat.choose n r' := by
        rw [← Nat.choose_symm (by omega : r' ≤ n)]
        congr 1
        omega
      have hp1 : Nat.choose (n + 1) (r' + 1) = Nat.choose n r' + Nat.choose n (r' + 1) :=
        Nat.choose_succ_succ n r'
      rw [hp1, hsymm]
      cases r' with
      | zero =>
        simp only [ite_true, add_zero] at hih
        rw [hih]
        simp
      | succ r'' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hih
        have hp2 : Nat.choose (n + 1) (r'' + 1) = Nat.choose n r'' + Nat.choose n (r'' + 1) :=
          Nat.choose_succ_succ n r''
        rw [hp2]
        omega
    | succ j' =>
      have hn : n = 2 * r + j' := by omega
      have hih1 := ih r j' hn
      change ballotWalk n j' + ballotWalk n (j' + 2) +
          (if r = 0 then 0 else Nat.choose (n + 1) (r - 1)) =
        Nat.choose (n + 1) r
      cases r with
      | zero =>
        simp only [ite_true, add_zero, Nat.choose_zero_right] at hih1 ⊢
        rw [ballotWalk_eq_zero_of_lt n (j' + 2) (by omega)]
        omega
      | succ r' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hih1 ⊢
        have hih2 := ih r' (j' + 2) (by omega)
        have hp1 : Nat.choose (n + 1) (r' + 1) = Nat.choose n r' + Nat.choose n (r' + 1) :=
          Nat.choose_succ_succ n r'
        rw [hp1]
        cases r' with
        | zero =>
          simp only [ite_true, add_zero, Nat.choose_zero_right] at hih1 hih2 ⊢
          omega
        | succ r'' =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hih2 ⊢
          have hp2 : Nat.choose (n + 1) (r'' + 1) = Nat.choose n r'' + Nat.choose n (r'' + 1) :=
            Nat.choose_succ_succ n r''
          rw [hp2]
          omega

private lemma ballotWalk_even_zero (k : ℕ) :
    (k + 1) * ballotWalk (2 * k) 0 = Nat.choose (2 * k) k := by
  cases k with
  | zero => simp [ballotWalk]
  | succ r =>
    have hbal := ballotWalk_choose (2 * (r + 1)) (r + 1) 0 (by omega)
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hbal
    have hrel : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) =
        Nat.choose (2 * (r + 1)) r * (r + 2) := by
      have h1 := Nat.choose_succ_right_eq (2 * (r + 1)) r
      have hsub : 2 * (r + 1) - r = r + 2 := by omega
      rw [hsub] at h1
      exact h1
    nlinarith

private lemma weightedWalk_eq_pow_mul_ballotWalk (b : ℕ) :
    ∀ (n r j : ℕ), n = 2 * r + j →
      weightedWalk b n j = b ^ r * ballotWalk n j := by
  intro n
  induction n with
  | zero =>
    intro r j h
    have hr : r = 0 := by omega
    have hj : j = 0 := by omega
    subst hr; subst hj
    simp [weightedWalk, ballotWalk]
  | succ n ih =>
    intro r j h
    cases j with
    | zero =>
      have hr0 : r ≠ 0 := by omega
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      change b * weightedWalk b n 1 = b ^ (r' + 1) * ballotWalk n 1
      rw [ih r' 1 (by omega), pow_succ', mul_assoc]
    | succ j' =>
      change weightedWalk b n j' + b * weightedWalk b n (j' + 2) =
        b ^ r * (ballotWalk n j' + ballotWalk n (j' + 2))
      rw [ih r j' (by omega)]
      cases r with
      | zero =>
        rw [weightedWalk_eq_zero_of_lt b n (j' + 2) (by omega),
          ballotWalk_eq_zero_of_lt n (j' + 2) (by omega)]
        simp
      | succ r' =>
        rw [ih r' (j' + 2) (by omega)]
        ring

private lemma weightedWalk_even_zero (b k : ℕ) :
    weightedWalk b (2 * k) 0 = b ^ k * ballotWalk (2 * k) 0 :=
  weightedWalk_eq_pow_mul_ballotWalk b (2 * k) k 0 (by omega)

private lemma treeWalk_renewal (b : ℕ) :
    ∀ (n j : ℕ), treeWalk (b + 1) n j =
      weightedWalk b n j +
        ∑ m ∈ Finset.range n, treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) j := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j <;> simp [treeWalk, weightedWalk]
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      change (b + 1) * treeWalk (b + 1) n 1 =
        b * weightedWalk b n 1 +
          ∑ m ∈ Finset.range (n + 1), treeWalk (b + 1) m 1 * weightedWalk b (n - m) 0
      rw [Finset.sum_range_succ, Nat.sub_self]
      have hw0 : weightedWalk b 0 0 = 1 := rfl
      rw [hw0, mul_one]
      have hsum : ∑ m ∈ Finset.range n, treeWalk (b + 1) m 1 * weightedWalk b (n - m) 0 =
          b * ∑ m ∈ Finset.range n, treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hlt : m < n := Finset.mem_range.mp hm
        have hsub : n - m = (n - 1 - m) + 1 := by omega
        rw [hsub]
        change treeWalk (b + 1) m 1 * (b * weightedWalk b (n - 1 - m) 1) =
          b * (treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) 1)
        ring
      rw [hsum, ih 1]
      ring
    | succ j' =>
      change treeWalk (b + 1) n j' + b * treeWalk (b + 1) n (j' + 2) =
        weightedWalk b n j' + b * weightedWalk b n (j' + 2) +
          ∑ m ∈ Finset.range (n + 1), treeWalk (b + 1) m 1 * weightedWalk b (n - m) (j' + 1)
      rw [Finset.sum_range_succ, Nat.sub_self]
      have hw0 : weightedWalk b 0 (j' + 1) = 0 := rfl
      rw [hw0, mul_zero, add_zero]
      have hsum : ∑ m ∈ Finset.range n, treeWalk (b + 1) m 1 * weightedWalk b (n - m) (j' + 1) =
          (∑ m ∈ Finset.range n, treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) j') +
            b * ∑ m ∈ Finset.range n,
              treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) (j' + 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hlt : m < n := Finset.mem_range.mp hm
        have hsub : n - m = (n - 1 - m) + 1 := by omega
        rw [hsub]
        change treeWalk (b + 1) m 1 *
            (weightedWalk b (n - 1 - m) j' + b * weightedWalk b (n - 1 - m) (j' + 2)) =
          treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) j' +
            b * (treeWalk (b + 1) m 1 * weightedWalk b (n - 1 - m) (j' + 2))
        ring
      rw [hsum, ih j', ih (j' + 2)]
      ring

private lemma sum_range_two_mul (f : ℕ → ℕ) :
    ∀ k : ℕ, ∑ m ∈ Finset.range (2 * k), f m = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

private lemma treeWalk_even_renewal (b : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      b * treeWalk (b + 1) (2 * k) 0 =
        b * weightedWalk b (2 * k) 0 +
          ∑ m ∈ Finset.range k,
            treeWalk (b + 1) (2 * m) 0 * weightedWalk b (2 * (k - m)) 0 := by
  intro k hk
  have hren := treeWalk_renewal b (2 * k) 0
  rw [sum_range_two_mul] at hren
  have heven_zero : ∀ i : ℕ, treeWalk (b + 1) (2 * i) 1 = 0 := fun i =>
    treeWalk_eq_zero_of_odd (b + 1) (2 * i) 1 ⟨i, by omega⟩
  have hsum1 : ∑ i ∈ Finset.range k,
      (treeWalk (b + 1) (2 * i) 1 * weightedWalk b (2 * k - 1 - 2 * i) 0 +
        treeWalk (b + 1) (2 * i + 1) 1 * weightedWalk b (2 * k - 1 - (2 * i + 1)) 0) =
      ∑ i ∈ Finset.range k,
        treeWalk (b + 1) (2 * i + 1) 1 * weightedWalk b (2 * (k - 1 - i)) 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < k := Finset.mem_range.mp hi
    rw [heven_zero i, zero_mul, zero_add]
    congr 2
    omega
  rw [hsum1] at hren
  have hmul : (b + 1) * treeWalk (b + 1) (2 * k) 0 =
      (b + 1) * weightedWalk b (2 * k) 0 +
        ∑ i ∈ Finset.range k,
          treeWalk (b + 1) (2 * (i + 1)) 0 * weightedWalk b (2 * (k - 1 - i)) 0 := by
    conv_lhs => rw [hren]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep : treeWalk (b + 1) (2 * (i + 1)) 0 = (b + 1) * treeWalk (b + 1) (2 * i + 1) 1 := rfl
    rw [hstep, mul_assoc]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one] at hmul
  rw [Finset.sum_range_succ] at hmul
  have hlast : treeWalk (b + 1) (2 * (k' + 1)) 0 * weightedWalk b (2 * (k' + 1 - 1 - k')) 0 =
      treeWalk (b + 1) (2 * (k' + 1)) 0 := by
    have h0 : k' + 1 - 1 - k' = 0 := by omega
    rw [h0]
    simp [weightedWalk]
  rw [hlast] at hmul
  have hcancel : b * treeWalk (b + 1) (2 * (k' + 1)) 0 =
      (b + 1) * weightedWalk b (2 * (k' + 1)) 0 +
        ∑ i ∈ Finset.range k',
          treeWalk (b + 1) (2 * (i + 1)) 0 * weightedWalk b (2 * (k' + 1 - 1 - i)) 0 := by
    linarith
  rw [hcancel]
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_succ']
  have ht0 : treeWalk (b + 1) 0 0 = 1 := rfl
  rw [mul_zero, ht0, one_mul, Nat.sub_zero]
  have hsum_eq : ∑ i ∈ Finset.range k',
      treeWalk (b + 1) (2 * (i + 1)) 0 * weightedWalk b (2 * (k' + 1 - 1 - i)) 0 =
      ∑ i ∈ Finset.range k',
        treeWalk (b + 1) (2 * (i + 1)) 0 * weightedWalk b (2 * (k' + 1 - (i + 1))) 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    omega
  rw [hsum_eq]
  ring

/-! ### Part 3: Central binomial and Catalan bounds -/

private noncomputable def centralRatio (m : ℕ) : ℝ :=
  (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m

private noncomputable def catalanRatio (m : ℕ) : ℝ :=
  (ballotWalk (2 * m) 0 : ℝ) / (4 : ℝ) ^ m

private noncomputable def normRet (b k : ℕ) : ℝ :=
  (treeWalk (b + 1) (2 * k) 0 : ℝ) / ((4 * (b : ℝ)) ^ k)

private lemma centralRatio_nonneg (m : ℕ) : 0 ≤ centralRatio m := by
  unfold centralRatio
  positivity

private lemma catalanRatio_nonneg (m : ℕ) : 0 ≤ catalanRatio m := by
  unfold catalanRatio
  positivity

private lemma normRet_nonneg (b k : ℕ) : 0 ≤ normRet b k := by
  unfold normRet
  positivity

private lemma choose_two_mul_succ (m : ℕ) :
    Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have hsub2 : 2 * m - m = m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac : (2 * (m + 1)).factorial = 2 * (m + 1) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfacm : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hmul : (Nat.choose (2 * (m + 1)) (m + 1) * (m + 1)) * ((m + 1) * m.factorial * m.factorial) =
      (2 * (2 * m + 1) * Nat.choose (2 * m) m) * ((m + 1) * m.factorial * m.factorial) := by
    calc (Nat.choose (2 * (m + 1)) (m + 1) * (m + 1)) * ((m + 1) * m.factorial * m.factorial)
        = Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by
          ring
      _ = Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial := by
          rw [← hfacm]
      _ = (2 * (m + 1)).factorial := h1
      _ = 2 * (m + 1) * (2 * m + 1) * (2 * m).factorial := hfac
      _ = 2 * (m + 1) * (2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by
          rw [← h2]
      _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) * ((m + 1) * m.factorial * m.factorial) := by
          ring
  have hpos : 0 < (m + 1) * m.factorial * m.factorial := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos m)) (Nat.factorial_pos m)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma centralRatio_succ (m : ℕ) :
    centralRatio (m + 1) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * centralRatio m := by
  unfold centralRatio
  have hnat : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m : ℝ) + 1) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast choose_two_mul_succ m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h2m2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  rw [pow_succ]
  field_simp
  nlinarith

private lemma catalanRatio_eq_centralRatio_div (m : ℕ) :
    catalanRatio m = centralRatio m / ((m : ℝ) + 1) := by
  unfold catalanRatio centralRatio
  have hnat : ((m : ℝ) + 1) * (ballotWalk (2 * m) 0 : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast ballotWalk_even_zero m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  field_simp
  linarith

private lemma catalanRatio_eq_two_mul_sub (m : ℕ) :
    catalanRatio m = 2 * (centralRatio m - centralRatio (m + 1)) := by
  rw [catalanRatio_eq_centralRatio_div, centralRatio_succ]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2m2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  field_simp
  ring

private lemma sum_catalanRatio_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, catalanRatio (j + 1) ≤ 1 := by
  have htel : ∑ j ∈ Finset.range N, catalanRatio (j + 1) =
      2 * (centralRatio 1 - centralRatio (N + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, catalanRatio_eq_two_mul_sub (N + 1)]
      ring
  rw [htel]
  have hc1 : centralRatio 1 = 1 / 2 := by
    unfold centralRatio
    norm_num [Nat.choose]
  have hcn : 0 ≤ centralRatio (N + 1) := centralRatio_nonneg (N + 1)
  linarith

private lemma centralRatio_sq_le (m : ℕ) :
    centralRatio m ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero =>
    unfold centralRatio
    norm_num
  | succ m ih =>
    rw [centralRatio_succ, mul_pow]
    have hpos1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have hpos3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
    calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * centralRatio m ^ 2
        ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) := by
          gcongr
      _ = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ^ 2 := by
          field_simp
      _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith

private lemma catalanRatio_le (m : ℕ) :
    catalanRatio m ≤ 1 / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
  rw [catalanRatio_eq_centralRatio_div]
  have hsq : centralRatio m ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    calc centralRatio m ^ 2
        ≤ 1 / (2 * (m : ℝ) + 1) := centralRatio_sq_le m
      _ ≤ 1 / ((m : ℝ) + 1) := by
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hcr : centralRatio m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
    have h1 : Real.sqrt (centralRatio m ^ 2) ≤ Real.sqrt (1 / ((m : ℝ) + 1)) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (centralRatio_nonneg m), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one] at h1
    exact h1
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc centralRatio m / ((m : ℝ) + 1)
      ≤ (1 / Real.sqrt ((m : ℝ) + 1)) / ((m : ℝ) + 1) := by gcongr
    _ = 1 / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
        rw [div_div, mul_comm]

private lemma catalanRatio_ge (m : ℕ) :
    1 / ((2 * (m : ℝ) + 1) ^ 2) ≤ catalanRatio m := by
  have hsum : 4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [h4, ← Nat.sum_range_choose]
    calc ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hmid := Nat.choose_le_middle j (2 * m)
          simpa [Nat.mul_div_right m (by norm_num : 0 < 2)] using hmid
      _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp
  have hsumR : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast hsum
  have hbalR : ((m : ℝ) + 1) * (ballotWalk (2 * m) 0 : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast ballotWalk_even_zero m
  unfold catalanRatio
  have hpos1 : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 := by positivity
  have hpos4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ hpos1 hpos4, one_mul]
  have hle : ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 1 := by linarith
  have hb_nonneg : (0 : ℝ) ≤ (ballotWalk (2 * m) 0 : ℝ) := by positivity
  nlinarith

/-! ### Part 4: Renewal equation and O(n^(-3/2)) bound for `normRet` -/

private lemma normRet_zero (b : ℕ) : normRet b 0 = 1 := by
  simp [normRet, treeWalk]

private lemma normRet_ge_catalanRatio {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    catalanRatio k ≤ normRet b k := by
  have hle : weightedWalk b (2 * k) 0 ≤ treeWalk (b + 1) (2 * k) 0 := by
    rw [treeWalk_renewal]
    exact Nat.le_add_right _ _
  rw [weightedWalk_even_zero] at hle
  have hleR : (b : ℝ) ^ k * (ballotWalk (2 * k) 0 : ℝ) ≤ (treeWalk (b + 1) (2 * k) 0 : ℝ) := by
    exact_mod_cast hle
  unfold catalanRatio normRet
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]

private lemma normRet_renewal {b : ℕ} (hb : 1 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    normRet b k = catalanRatio k +
      (1 / (b : ℝ)) * ∑ m ∈ Finset.range k, normRet b m * catalanRatio (k - m) := by
  have hnat : (b : ℝ) * (treeWalk (b + 1) (2 * k) 0 : ℝ) =
      (b : ℝ) * (weightedWalk b (2 * k) 0 : ℝ) +
        ∑ m ∈ Finset.range k,
          (treeWalk (b + 1) (2 * m) 0 : ℝ) * (weightedWalk b (2 * (k - m)) 0 : ℝ) := by
    exact_mod_cast treeWalk_even_renewal b k hk
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h4b : (0 : ℝ) < (4 * (b : ℝ)) ^ k := by positivity
  unfold normRet catalanRatio
  have hterm : ∀ m ∈ Finset.range k,
      (treeWalk (b + 1) (2 * m) 0 : ℝ) / (4 * (b : ℝ)) ^ m *
        ((ballotWalk (2 * (k - m)) 0 : ℝ) / (4 : ℝ) ^ (k - m)) =
      (treeWalk (b + 1) (2 * m) 0 : ℝ) * (weightedWalk b (2 * (k - m)) 0 : ℝ) /
        (4 * (b : ℝ)) ^ k := by
    intro m hm
    have hlt : m < k := Finset.mem_range.mp hm
    have hw : (weightedWalk b (2 * (k - m)) 0 : ℝ) =
        (b : ℝ) ^ (k - m) * (ballotWalk (2 * (k - m)) 0 : ℝ) := by
      exact_mod_cast weightedWalk_even_zero b (k - m)
    rw [hw]
    have hpow : (4 * (b : ℝ)) ^ k = (4 * (b : ℝ)) ^ m * ((4 : ℝ) ^ (k - m) * (b : ℝ) ^ (k - m)) := by
      rw [← mul_pow, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hpow]
    have h1 : (0 : ℝ) < (4 * (b : ℝ)) ^ m := by positivity
    have h2 : (0 : ℝ) < (4 : ℝ) ^ (k - m) := by positivity
    have h3 : (0 : ℝ) < (b : ℝ) ^ (k - m) := by positivity
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hwk : (weightedWalk b (2 * k) 0 : ℝ) = (b : ℝ) ^ k * (ballotWalk (2 * k) 0 : ℝ) := by
    exact_mod_cast weightedWalk_even_zero b k
  rw [hwk] at hnat
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hbpow : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  field_simp at hnat ⊢
  rw [mul_pow]
  nlinarith

private lemma sum_normRet_le_four {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), normRet b m ≤ 4 := by
  set S := ∑ m ∈ Finset.range (N + 1), normRet b m
  have hS_split : S = normRet b 0 + ∑ k ∈ Finset.range N, normRet b (k + 1) := by
    simp only [S]
    rw [Finset.sum_range_succ']
    ring
  have hS_eq : S = 1 + (∑ k ∈ Finset.range N, catalanRatio (k + 1)) +
      (1 / (b : ℝ)) *
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
          normRet b m * catalanRatio (k + 1 - m) := by
    rw [hS_split, normRet_zero]
    have hcongr : ∑ k ∈ Finset.range N, normRet b (k + 1) =
        ∑ k ∈ Finset.range N,
          (catalanRatio (k + 1) +
            (1 / (b : ℝ)) * ∑ m ∈ Finset.range (k + 1), normRet b m * catalanRatio (k + 1 - m)) :=
      Finset.sum_congr rfl fun k _ => normRet_renewal (by omega) (by omega)
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hdouble : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
      normRet b m * catalanRatio (k + 1 - m) ≤ S := by
    let idx : Finset (Σ _k : ℕ, ℕ) := (Finset.range N).sigma (fun k => Finset.range (k + 1))
    let f : (Σ _k : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
    have hsig : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
        normRet b m * catalanRatio (k + 1 - m) =
        ∑ p ∈ idx, normRet b (f p).1 * catalanRatio ((f p).2 + 1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m hm => ?_
      have hle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : k + 1 - m = k - m + 1 := by omega
      simp [f, hsub]
    have hinj : Set.InjOn f (idx : Set (Σ _k : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, idx, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
      have h3 : p₁.1 = p₂.1 := by omega
      cases p₁; cases p₂
      simp only at h1 h3
      subst h1; subst h3; rfl
    have hsub : idx.image f ⊆ Finset.range (N + 1) ×ˢ Finset.range N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      simp only [idx, Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_product, Finset.mem_range, f]
      omega
    rw [hsig]
    calc ∑ p ∈ idx, normRet b (f p).1 * catalanRatio ((f p).2 + 1)
        = ∑ x ∈ idx.image f, normRet b x.1 * catalanRatio (x.2 + 1) := by
          rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range N, normRet b x.1 * catalanRatio (x.2 + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_
          exact mul_nonneg (normRet_nonneg b x.1) (catalanRatio_nonneg (x.2 + 1))
      _ = S * ∑ j ∈ Finset.range N, catalanRatio (j + 1) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only
          rw [← Finset.mul_sum]
      _ ≤ S * 1 := by
          have hS0 : 0 ≤ S := Finset.sum_nonneg fun m _ => normRet_nonneg b m
          exact mul_le_mul_of_nonneg_left (sum_catalanRatio_le_one N) hS0
      _ = S := mul_one S
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hinv : (1 : ℝ) / (b : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hb2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun m _ => normRet_nonneg b m
  have hcat := sum_catalanRatio_le_one N
  have hstep : S ≤ 1 + 1 + (1 / 2 : ℝ) * S := by
    calc S = 1 + (∑ k ∈ Finset.range N, catalanRatio (k + 1)) +
              (1 / (b : ℝ)) *
                ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
                  normRet b m * catalanRatio (k + 1 - m) := hS_eq
      _ ≤ 1 + 1 + (1 / (b : ℝ)) * S := by
            have h1 : (1 / (b : ℝ)) *
                ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
                  normRet b m * catalanRatio (k + 1 - m) ≤ (1 / (b : ℝ)) * S :=
              mul_le_mul_of_nonneg_left hdouble (by positivity)
            linarith
      _ ≤ 1 + 1 + (1 / 2 : ℝ) * S := by nlinarith
  linarith

private lemma normRet_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, normRet b k ≤ 85 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set φ : ℕ → ℝ := fun m => ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)
    have hφ_pos : ∀ m : ℕ, 0 < φ m := fun m => by
      dsimp only [φ]
      positivity
    cases k with
    | zero =>
      rw [normRet_zero]
      norm_num
    | succ k' =>
      set n := k' + 1
      rw [normRet_renewal (by omega) (by omega : 1 ≤ n)]
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.range n) (fun m => 4 * (m + 1) < 3 * (n + 1))
        (fun m => normRet b m * catalanRatio (n - m))
      rw [← hsplit]
      have hpart1 : ∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
          normRet b m * catalanRatio (n - m) ≤ 32 / φ n := by
        have hterm : ∀ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
            normRet b m * catalanRatio (n - m) ≤ normRet b m * (8 / φ n) := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          have hlin : n + 1 ≤ 4 * (n - m + 1) := by omega
          have hlinR : ((n : ℝ) + 1) ≤ 4 * (((n - m : ℕ) : ℝ) + 1) := by
            exact_mod_cast hlin
          have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (((n - m : ℕ) : ℝ) + 1) := by
            have h1 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (((n - m : ℕ) : ℝ) + 1)) :=
              Real.sqrt_le_sqrt hlinR
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show Real.sqrt 4 = 2 by norm_num] at h1
            exact h1
          have hφ_le : φ n ≤ 8 * φ (n - m) := by
            dsimp only [φ]
            have h0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
            have h0' : 0 ≤ Real.sqrt (((n - m : ℕ) : ℝ) + 1) := Real.sqrt_nonneg _
            have h1 : 0 ≤ ((n - m : ℕ) : ℝ) + 1 := by positivity
            nlinarith
          have hcat : catalanRatio (n - m) ≤ 8 / φ n := by
            calc catalanRatio (n - m)
                ≤ 1 / φ (n - m) := catalanRatio_le (n - m)
              _ ≤ 8 / φ n := by
                  rw [div_le_div_iff₀ (hφ_pos (n - m)) (hφ_pos n)]
                  linarith
          exact mul_le_mul_of_nonneg_left hcat (normRet_nonneg b m)
        calc ∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
              normRet b m * catalanRatio (n - m)
            ≤ ∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
              normRet b m * (8 / φ n) := Finset.sum_le_sum hterm
          _ = (∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
              normRet b m) * (8 / φ n) := by rw [← Finset.sum_mul]
          _ ≤ (∑ m ∈ Finset.range (n + 1), normRet b m) * (8 / φ n) := by
              have hsub : (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)) ⊆
                  Finset.range (n + 1) := by
                intro m hm
                rw [Finset.mem_filter, Finset.mem_range] at hm
                exact Finset.mem_range.mpr (by omega)
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun m _ _ => normRet_nonneg b m)
              exact mul_le_mul_of_nonneg_right hle (by positivity)
          _ ≤ 4 * (8 / φ n) := by
              exact mul_le_mul_of_nonneg_right (sum_normRet_le_four hb n) (by positivity)
          _ = 32 / φ n := by ring
      have hpart2 : ∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
          normRet b m * catalanRatio (n - m) ≤ 136 / φ n := by
        have hterm : ∀ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
            normRet b m * catalanRatio (n - m) ≤ (136 / φ n) * catalanRatio (n - m) := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          have hlin : 3 * (n + 1) ≤ 4 * (m + 1) := by omega
          have hlinR : 3 * ((n : ℝ) + 1) ≤ 4 * ((m : ℝ) + 1) := by exact_mod_cast hlin
          have hsq_le : (5 * φ n) ^ 2 ≤ (8 * φ m) ^ 2 := by
            have h1 : (φ n) ^ 2 = ((n : ℝ) + 1) ^ 3 := by
              dsimp only [φ]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              ring
            have h2 : (φ m) ^ 2 = ((m : ℝ) + 1) ^ 3 := by
              dsimp only [φ]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              ring
            rw [mul_pow (5 : ℝ), mul_pow (8 : ℝ), h1, h2]
            have hcube : (3 * ((n : ℝ) + 1)) ^ 3 ≤ (4 * ((m : ℝ) + 1)) ^ 3 := by
              exact pow_le_pow_left₀ (by positivity) hlinR 3
            have hpos_n : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
            nlinarith
          have h58 : 5 * φ n ≤ 8 * φ m := by
            have h1 := Real.sqrt_le_sqrt hsq_le
            rw [Real.sqrt_sq (by linarith [hφ_pos n]), Real.sqrt_sq (by linarith [hφ_pos m])] at h1
            exact h1
          have ha_le : normRet b m ≤ 136 / φ n := by
            calc normRet b m
                ≤ 85 / φ m := ih m hm.1
              _ ≤ 136 / φ n := by
                  rw [div_le_div_iff₀ (hφ_pos m) (hφ_pos n)]
                  linarith
          exact mul_le_mul_of_nonneg_right ha_le (catalanRatio_nonneg (n - m))
        have hsum_cat : ∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
            catalanRatio (n - m) ≤ 1 := by
          let S2 := (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1)))
          let g : ℕ → ℕ := fun m => n - 1 - m
          have hinj : Set.InjOn g (S2 : Set ℕ) := by
            intro m₁ hm₁ m₂ hm₂ heq
            simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
            dsimp only [g] at heq
            omega
          have hsub : S2.image g ⊆ Finset.range n := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
            simp only [S2, Finset.mem_filter, Finset.mem_range] at hm
            exact Finset.mem_range.mpr (by dsimp only [g]; omega)
          have hrewrite : ∑ m ∈ S2, catalanRatio (n - m) =
              ∑ m ∈ S2, catalanRatio (g m + 1) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [S2, Finset.mem_filter, Finset.mem_range] at hm
            congr 1
            dsimp only [g]
            omega
          calc ∑ m ∈ S2, catalanRatio (n - m)
              = ∑ m ∈ S2, catalanRatio (g m + 1) := hrewrite
            _ = ∑ j ∈ S2.image g, catalanRatio (j + 1) := by
                rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h => hinj hm₁ hm₂ h)]
            _ ≤ ∑ j ∈ Finset.range n, catalanRatio (j + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun j _ _ => catalanRatio_nonneg (j + 1))
            _ ≤ 1 := sum_catalanRatio_le_one n
        calc ∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
              normRet b m * catalanRatio (n - m)
            ≤ ∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
              (136 / φ n) * catalanRatio (n - m) := Finset.sum_le_sum hterm
          _ = (136 / φ n) * ∑ m ∈ (Finset.range n).filter
              (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))), catalanRatio (n - m) := by
              rw [← Finset.mul_sum]
          _ ≤ (136 / φ n) * 1 :=
              mul_le_mul_of_nonneg_left hsum_cat (by positivity)
          _ = 136 / φ n := mul_one _
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hinv : (1 : ℝ) / (b : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hb2
      have hcat_n : catalanRatio n ≤ 1 / φ n := catalanRatio_le n
      have hsum_nonneg : 0 ≤ (∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
            normRet b m * catalanRatio (n - m)) +
          (∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
            normRet b m * catalanRatio (n - m)) := by
        refine add_nonneg (Finset.sum_nonneg fun m _ => ?_) (Finset.sum_nonneg fun m _ => ?_)
        · exact mul_nonneg (normRet_nonneg b m) (catalanRatio_nonneg (n - m))
        · exact mul_nonneg (normRet_nonneg b m) (catalanRatio_nonneg (n - m))
      have hcomb : (1 / (b : ℝ)) *
          ((∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
              normRet b m * catalanRatio (n - m)) +
            (∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
              normRet b m * catalanRatio (n - m))) ≤ 84 / φ n := by
        calc (1 / (b : ℝ)) * _
            ≤ (1 / 2 : ℝ) * (32 / φ n + 136 / φ n) := by
              have hle : (∑ m ∈ (Finset.range n).filter (fun m => 4 * (m + 1) < 3 * (n + 1)),
                  normRet b m * catalanRatio (n - m)) +
                (∑ m ∈ (Finset.range n).filter (fun m => ¬ (4 * (m + 1) < 3 * (n + 1))),
                  normRet b m * catalanRatio (n - m)) ≤ 32 / φ n + 136 / φ n :=
                add_le_add hpart1 hpart2
              calc (1 / (b : ℝ)) * _ ≤ (1 / 2 : ℝ) * _ :=
                    mul_le_mul_of_nonneg_right hinv hsum_nonneg
                _ ≤ (1 / 2 : ℝ) * (32 / φ n + 136 / φ n) :=
                    mul_le_mul_of_nonneg_left hle (by norm_num)
          _ = 84 / φ n := by ring
      calc catalanRatio n + (1 / (b : ℝ)) * _
          ≤ 1 / φ n + 84 / φ n := add_le_add hcat_n hcomb
        _ = 85 / φ n := by ring

/-! ### Part 5: Asymptotic limits and exact spectral radius -/

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log c / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log c / (n : ℝ))) Filter.atTop
      (nhds (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [Real.rpow_def_of_pos hc, mul_one_div]

private lemma tendsto_two_mul_add_one_rpow_inv :
    Filter.Tendsto (fun k : ℕ => ((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (2 * (k : ℝ)))))
      Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ)))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 / ε) ^ 2)
    refine ⟨max K 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hkK : K ≤ k := le_trans (le_max_left K 1) hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hx : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
    have hxpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
    have hnonneg : 0 ≤ Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) :=
      div_nonneg (Real.log_nonneg hx) (by positivity)
    have hlog_le : Real.log (2 * (k : ℝ) + 1) ≤ 2 * Real.sqrt (2 * (k : ℝ) + 1) := by
      have hsqrt_pos : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr hxpos
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_sqrt hxpos.le] at h1
      linarith
    have hsqrt_le : Real.sqrt (2 * (k : ℝ) + 1) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 : 2 * (k : ℝ) + 1 ≤ 4 * (k : ℝ) := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      calc Real.sqrt (2 * (k : ℝ) + 1)
          ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (k : ℝ) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have hfrac : Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 2 / Real.sqrt (k : ℝ) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
        Real.mul_self_sqrt hkpos.le
      have hspos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
      rw [div_le_div_iff₀ (by positivity) hspos]
      nlinarith
    have hlt : 2 / Real.sqrt (k : ℝ) < ε := by
      have hkR : (2 / ε) ^ 2 < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hkK)
      have hsq : 2 / ε < Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / ε)]
        exact Real.sqrt_lt_sqrt (by positivity) hkR
      have hspos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
      rw [div_lt_iff₀ hspos]
      rw [div_lt_iff₀ hε] at hsq
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact lt_of_le_of_lt hfrac hlt
  have hexp : Filter.Tendsto (fun k : ℕ => Real.exp (Real.log (2 * (k : ℝ) + 1) / (2 * (k : ℝ))))
      Filter.atTop (nhds (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hdiv
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hxpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  rw [Real.rpow_def_of_pos hxpos, mul_one_div]

private lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ ((-3 : ℝ) / 2) = (x * Real.sqrt x)⁻¹ := by
  have h1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    norm_num
  rw [h1, show (-3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le]

end OMA.Proof_arxiv_2106_03174_R1_H1

theorem OMA.solution : OMA.R_arxiv_2106_03174_R1.H1 := by
  intro V G hconn hacyc hfin htrans v hd3 _hsumm
  open OMA.Proof_arxiv_2106_03174_R1_H1 in
  set d := (G.neighborSet v).ncard
  set b := d - 1
  have hb2 : 2 ≤ b := by omega
  have hdb : d = b + 1 := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set ρ : ℝ := 2 * Real.sqrt (b : ℝ) / (d : ℝ)
  have hρpos : 0 < ρ := by positivity
  have hρ_even : ∀ k : ℕ, ρ ^ (2 * k) = (4 * (b : ℝ)) ^ k / (d : ℝ) ^ (2 * k) := by
    intro k
    rw [show ρ = 2 * Real.sqrt (b : ℝ) / (d : ℝ) from rfl, div_pow, pow_mul, mul_pow,
      Real.sq_sqrt hbpos.le]
    norm_num
  have hwalk : ∀ n : ℕ, {p : G.Walk v v | p.length = n}.ncard = treeWalk (b + 1) n 0 := by
    intro n
    have h := walk_ncard_eq_treeWalk G hconn hacyc hfin htrans v n v
    rw [SimpleGraph.dist_self] at h
    simpa [d, hdb] using h
  have hret_even : ∀ k : ℕ, OMA.S_arxiv_2106_03174.retProb G v (2 * k) =
      normRet b k * ρ ^ (2 * k) := by
    intro k
    rw [OMA.S_arxiv_2106_03174.retProb, hwalk (2 * k), hρ_even k, normRet,
      show (G.neighborSet v).ncard = d from rfl]
    have h4b : (0 : ℝ) < (4 * (b : ℝ)) ^ k := by positivity
    have hd2k : (0 : ℝ) < (d : ℝ) ^ (2 * k) := by positivity
    field_simp
  have hret_odd : ∀ k : ℕ, OMA.S_arxiv_2106_03174.retProb G v (2 * k + 1) = 0 := by
    intro k
    rw [OMA.S_arxiv_2106_03174.retProb, hwalk (2 * k + 1),
      treeWalk_eq_zero_of_odd (b + 1) (2 * k + 1) 0 ⟨k, by omega⟩]
    simp
  have hret_nonneg : ∀ n : ℕ, 0 ≤ OMA.S_arxiv_2106_03174.retProb G v n := by
    intro n
    unfold OMA.S_arxiv_2106_03174.retProb
    positivity
  have hret_ub : ∀ n : ℕ, OMA.S_arxiv_2106_03174.retProb G v n ≤ 85 * ρ ^ n := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, hret_even k]
      have ha : normRet b k ≤ 85 := by
        calc normRet b k
            ≤ 85 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := normRet_le hb2 k
          _ ≤ 85 / 1 := by
              have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
                have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
                have hs1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
                  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                    _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt hk1
                nlinarith
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
          _ = 85 := by norm_num
      exact mul_le_mul_of_nonneg_right ha (pow_nonneg hρpos.le _)
    · rw [hret_odd k]
      positivity
  set u : ℕ → ℝ := fun n => OMA.S_arxiv_2106_03174.retProb G v n ^ ((1 : ℝ) / (n : ℝ))
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => Real.rpow_nonneg (hret_nonneg n) _
  have hu_ub : ∀ n : ℕ, 1 ≤ n → u n ≤ (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ρ := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_pos : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    calc u n
        ≤ (85 * ρ ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (hret_nonneg n) (hret_ub n) hinv_pos
      _ = (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (ρ ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.mul_rpow (by norm_num) (pow_nonneg hρpos.le n)
      _ = (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ρ := by
          congr 1
          rw [← Real.rpow_natCast ρ n, ← Real.rpow_mul hρpos.le,
            mul_one_div_cancel hnpos.ne', Real.rpow_one]
  have hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨85 * ρ, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 85 := by
      calc (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ))
          ≤ (85 : ℝ) ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            rw [div_le_one (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
            exact_mod_cast hn
        _ = 85 := Real.rpow_one 85
    exact le_trans (hu_ub n hn) (mul_le_mul_of_nonneg_right h1 hρpos.le)
  have hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hu_nonneg
  have hspec_le : OMA.S_arxiv_2106_03174.specRad G v ≤ ρ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have htend : Filter.Tendsto (fun n : ℕ => (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ρ)
        Filter.atTop (nhds ρ) := by
      simpa [one_mul] using (tendsto_const_rpow_inv (by norm_num : (0 : ℝ) < 85)).mul_const ρ
    have hev : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ ρ + ε := by
      have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (85 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ρ < ρ + ε :=
        htend.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev1, Filter.eventually_ge_atTop 1] with n hlt hn
      exact le_trans (hu_ub n hn) hlt.le
    exact Filter.limsup_le_of_le hu_cobdd hev
  have hspec_ge : ρ ≤ OMA.S_arxiv_2106_03174.specRad G v := by
    by_contra hlt
    push Not at hlt
    set ε := (ρ - OMA.S_arxiv_2106_03174.specRad G v) / 2
    have hεdef : ε = (ρ - OMA.S_arxiv_2106_03174.specRad G v) / 2 := rfl
    have hε : 0 < ε := by linarith
    have htend : Filter.Tendsto
        (fun k : ℕ => (((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ 2)⁻¹ * ρ)
        Filter.atTop (nhds ρ) := by
      have h1 := tendsto_two_mul_add_one_rpow_inv
      have h2 := (h1.pow 2).inv₀ (by norm_num)
      simpa using h2.mul_const ρ
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        ρ - ε < (((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ 2)⁻¹ * ρ :=
      htend.eventually (lt_mem_nhds (by linarith))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    have hfreq : ∃ᶠ n : ℕ in Filter.atTop, ρ - ε ≤ u n := by
      rw [Filter.frequently_atTop]
      intro N
      set k := max (max K N) 1
      have hkK : K ≤ k := le_trans (le_max_left K N) (le_max_left _ 1)
      have hkN : N ≤ 2 * k := by
        have h1 : N ≤ k := le_trans (le_max_right K N) (le_max_left _ 1)
        omega
      have hk1 : 1 ≤ k := le_max_right _ 1
      refine ⟨2 * k, hkN, ?_⟩
      have hlb : (1 / ((2 * (k : ℝ) + 1) ^ 2)) * ρ ^ (2 * k) ≤
          OMA.S_arxiv_2106_03174.retProb G v (2 * k) := by
        rw [hret_even k]
        exact mul_le_mul_of_nonneg_right
          (le_trans (catalanRatio_ge k) (normRet_ge_catalanRatio (by omega) k))
          (pow_nonneg hρpos.le _)
      have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hpow_lb : (((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ 2)⁻¹ * ρ ≤ u (2 * k) := by
        have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
        have hrhs : ((1 / ((2 * (k : ℝ) + 1) ^ 2)) * ρ ^ (2 * k)) ^ ((1 : ℝ) / (2 * (k : ℝ))) =
            (((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ 2)⁻¹ * ρ := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg hρpos.le _)]
          congr 1
          · rw [one_div, Real.inv_rpow (by positivity)]
            congr 1
            rw [← Real.rpow_natCast (2 * (k : ℝ) + 1) 2, ← Real.rpow_mul (by positivity),
              mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
          · rw [← Real.rpow_natCast ρ (2 * k), hcast, ← Real.rpow_mul hρpos.le,
              mul_one_div_cancel hkpos.ne', Real.rpow_one]
        rw [← hrhs]
        dsimp only [u]
        rw [hcast]
        exact Real.rpow_le_rpow (by positivity) hlb (by positivity)
      exact le_trans (hK k hkK).le hpow_lb
    have hle := Filter.le_limsup_of_frequently_le hfreq hu_bdd
    change ρ - ε ≤ OMA.S_arxiv_2106_03174.specRad G v at hle
    linarith
  have hspec_eq : OMA.S_arxiv_2106_03174.specRad G v = ρ := le_antisymm hspec_le hspec_ge
  rw [hspec_eq]
  refine Asymptotics.IsBigO.of_bound 255 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrhs_pos : 0 ≤ ρ ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2) := by
    exact mul_nonneg (pow_nonneg hρpos.le n) (Real.rpow_nonneg hnpos.le _)
  rw [Real.norm_of_nonneg (hret_nonneg n), Real.norm_of_nonneg hrhs_pos]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k] at hn hnpos hrhs_pos ⊢
    have hk1 : 1 ≤ k := by omega
    rw [hret_even k, rpow_neg_three_halves hnpos]
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
    rw [hcast]
    have hcmp : (2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)) ≤
        3 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
      have hsq : ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ))) ^ 2 ≤
          (3 * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) ^ 2 := by
        rw [mul_pow (2 * (k : ℝ)), Real.sq_sqrt (by positivity),
          mul_pow (3 : ℝ), mul_pow ((k : ℝ) + 1), Real.sq_sqrt (by positivity)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith [pow_nonneg hk0 2, pow_nonneg hk0 3]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hinv_le : 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) ≤
        3 * ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)))⁻¹ := by
      have hpos1 : 0 < ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by positivity
      have hpos2 : 0 < (2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2, one_mul]
      exact hcmp
    have ha : normRet b k ≤ 255 * ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)))⁻¹ := by
      calc normRet b k
          ≤ 85 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := normRet_le hb2 k
        _ = 85 * (1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) := by ring
        _ ≤ 85 * (3 * ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        _ = 255 * ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)))⁻¹ := by ring
    calc normRet b k * ρ ^ (2 * k)
        ≤ (255 * ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)))⁻¹) * ρ ^ (2 * k) :=
          mul_le_mul_of_nonneg_right ha (pow_nonneg hρpos.le _)
      _ = 255 * (ρ ^ (2 * k) * ((2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)))⁻¹) := by ring
  · rw [hret_odd k]
    positivity

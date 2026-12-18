import OMAReductions.R_oeis_a291056_R1

-- Step oeis-a291056.R1.H1: hypothesis H1 of reduction oeis-a291056.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A077618 k = n

/-!
For each `n ≤ 100` we give a witness triple `(p, k, j)`: `p < k` are consecutive squarefree numbers with
exactly `j` prime factors, and exactly `n` integers in `(p, k]` have `j` prime factors (with multiplicity).
Then `A076734 m = k` holds exactly for those `m`, so `A077618 k = n` (lemma `key`).

Prime factor counts are computed by a checked procedure: trial division by the 34 primes below 149
(applied to the part of `m` built from those primes) leaves a cofactor `c`, checked coprime to `148!`; since every `m` here is below `149 ^ 3` and `1733 ^ 2`,
`c` is `1`, a prime (when `c < 149 ^ 2` or `c` is coprime to `1732!`), or a product of two primes.
All witness data is checked by kernel `decide`.
-/

namespace OMA.A291056H1

open OMA.S_oeis_a291056

/-- The 34 primes below 149. -/
def L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]

/-- Divide `p` out of `n` at most `f` times, pushing each copy of `p` onto `acc`. -/
def dv : ℕ → ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0, _, n, acc => (acc, n)
  | f+1, p, n, acc => if n % p = 0 then dv f p (n / p) (p :: acc) else (acc, n)

/-- Trial division of `s` by the primes in the list, stopping once `s = 1`. -/
def fs : List ℕ → ℕ → List ℕ → List ℕ × ℕ
  | [], s, acc => (acc, s)
  | p :: ps, s, acc => if s = 1 then (acc, 1) else fs ps (dv 22 p s acc).2 (dv 22 p s acc).1

/-- Small prime factors of `n` and a cofactor: the part of `n` built from primes below `140` is
`Nat.gcd n (139! ^ 21)`, which is then factored by `fs`. -/
def sm (n : ℕ) : List ℕ × ℕ :=
  ((fs L (Nat.gcd n (Nat.factorial 139 ^ 21)) []).1,
    (fs L (Nat.gcd n (Nat.factorial 139 ^ 21)) []).2 * (n / Nat.gcd n (Nat.factorial 139 ^ 21)))

/-- The number of prime factors of a cofactor `c` (valid under the hypotheses of `cof`). -/
def wt (c : ℕ) : ℕ :=
  if c = 1 then 0 else if c < 22201 then 1 else if Nat.gcd c (Nat.factorial 1732) = 1 then 1 else 2

/-- Classification of `m` relative to `j`: `1` squarefree with `j` prime factors, `2` non-squarefree with
`j` prime factors, `3` not `j` prime factors, `0` undetermined. -/
def st (j m : ℕ) : ℕ :=
  if Nat.gcd (sm m).2 (Nat.factorial 148) = 1 then
    if (sm m).1.length + wt (sm m).2 = j then
      if (sm m).1.Nodup then (if wt (sm m).2 ≤ 1 ∧ (sm m).2 ∉ (sm m).1 then 1 else 0) else 2
    else 3
  else 0

/-- Count the entries of class `2`; fail if any entry is of class `0` or `1`. -/
def scan (j : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | m :: l => (scan j l).bind fun c => if st j m = 2 then some (c + 1) else if st j m = 3 then some c else none

/-- Check a witness tuple `(p, k, j, n)`. -/
def chk (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1) && decide (t.1 < t.2.1) && decide (t.2.1 < 3003289) && st t.2.2.1 t.1 == 1 &&
    st t.2.2.1 t.2.1 == 1 && scan t.2.2.1 (List.range' (t.1 + 1) (t.2.1 - t.1 - 1)) == some (t.2.2.2 - 1) &&
    decide (0 < t.2.2.2)

theorem L_prime : ∀ p ∈ L, p.Prime := by
  simp only [L, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem dv_spec {p : ℕ} (hp : p.Prime) : ∀ f n (acc : List ℕ), (∀ q ∈ acc, q.Prime) →
    (dv f p n acc).1.prod * (dv f p n acc).2 = acc.prod * n ∧ ∀ q ∈ (dv f p n acc).1, q.Prime := by
  intro f
  induction f with
  | zero => intro n acc h; exact ⟨rfl, h⟩
  | succ f ih =>
    intro n acc h
    simp only [dv]
    split_ifs with hd
    · obtain ⟨h1, h2⟩ := ih (n / p) (p :: acc) (by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        exacts [hp, h q hq])
      refine ⟨?_, h2⟩
      rw [h1, List.prod_cons, mul_comm p, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
    · exact ⟨rfl, h⟩

theorem fs_spec : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ∀ s (acc : List ℕ), (∀ q ∈ acc, q.Prime) →
    (fs ps s acc).1.prod * (fs ps s acc).2 = acc.prod * s ∧ ∀ q ∈ (fs ps s acc).1, q.Prime := by
  intro ps
  induction ps with
  | nil => intro _ s acc h; exact ⟨rfl, h⟩
  | cons p ps ih =>
    intro hl s acc h
    simp only [fs]
    split_ifs with hs
    · subst hs; exact ⟨rfl, h⟩
    · obtain ⟨h1, h2⟩ := dv_spec (hl p (by simp)) 22 s acc h
      obtain ⟨h3, h4⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _ h2
      exact ⟨h3.trans h1, h4⟩

theorem sm_spec (n : ℕ) : (sm n).1.prod * (sm n).2 = n ∧ ∀ q ∈ (sm n).1, q.Prime := by
  obtain ⟨h1, h2⟩ := fs_spec L L_prime (Nat.gcd n (Nat.factorial 139 ^ 21)) [] (by simp)
  refine ⟨?_, h2⟩
  rw [List.prod_nil, one_mul] at h1
  unfold sm
  dsimp only
  rw [← mul_assoc, h1, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem big {c N : ℕ} (h : Nat.gcd c N.factorial = 1) {q : ℕ} (hq : q.Prime) (hqc : q ∣ c) : N < q := by
  by_contra hle
  push Not at hle
  have h1 : q ∣ Nat.gcd c N.factorial := Nat.dvd_gcd hqc ((hq.dvd_factorial).2 hle)
  rw [h] at h1
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1)

theorem prime_of_bound {c N : ℕ} (h0 : 0 < c) (h1 : c ≠ 1) (hb : c < (N + 1) ^ 2)
    (hg : Nat.gcd c N.factorial = 1) : c.Prime := by
  by_contra hnp
  have hs := Nat.minFac_sq_le_self h0 hnp
  have hm := big hg (Nat.minFac_prime h1) (Nat.minFac_dvd c)
  have : (N + 1) ^ 2 ≤ c.minFac ^ 2 := Nat.pow_le_pow_left hm 2
  omega

theorem cof {c : ℕ} (h0 : 0 < c) (hb : c < 3003289) (hg : Nat.gcd c (Nat.factorial 148) = 1) :
    c.primeFactorsList.length = wt c ∧
      (wt c ≤ 1 → c.primeFactorsList = [] ∨ c.primeFactorsList = [c]) := by
  have hle : c.primeFactorsList.length ≤ 2 := by
    have h1 : 149 ^ c.primeFactorsList.length ≤ c.primeFactorsList.prod :=
      List.pow_card_le_prod _ _ (fun q hq =>
        big hg (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
    rw [Nat.prod_primeFactorsList h0.ne'] at h1
    by_contra h3
    push Not at h3
    have : 149 ^ 3 ≤ 149 ^ c.primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) h3
    omega
  unfold wt
  by_cases hc1 : c = 1
  · subst hc1; simp
  · simp only [hc1, if_false]
    by_cases hc2 : c < 22201
    · have hp : c.Prime := prime_of_bound (N := 148) h0 hc1 (by norm_num; omega) hg
      simp [hc2, Nat.primeFactorsList_prime hp]
    · simp only [hc2, if_false]
      by_cases hc3 : Nat.gcd c (Nat.factorial 1732) = 1
      · have hp : c.Prime := prime_of_bound (N := 1732) h0 hc1 (by norm_num; omega) hc3
        simp [hc3, Nat.primeFactorsList_prime hp]
      · simp only [hc3, if_false]
        refine ⟨?_, fun h => absurd h (by norm_num)⟩
        have hnp : ¬ c.Prime := by
          intro hp
          have hq := Nat.minFac_prime hc3
          have hqd := Nat.minFac_dvd (Nat.gcd c (Nat.factorial 1732))
          have hqc := hqd.trans (Nat.gcd_dvd_left _ _)
          have hqf := (hq.dvd_factorial).1 (hqd.trans (Nat.gcd_dvd_right _ _))
          rcases hp.eq_one_or_self_of_dvd _ hqc with h | h
          · exact hq.one_lt.ne' h
          · omega
        have hprod := Nat.prod_primeFactorsList h0.ne'
        have hmem : ∀ q ∈ c.primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
        revert hle hprod hmem
        rcases c.primeFactorsList with _ | ⟨q, _ | ⟨r, t⟩⟩
        · intro _ hprod; simp at hprod; omega
        · intro _ hprod hmem; simp at hprod hmem; exact absurd (hprod ▸ hmem) hnp
        · intro hle _ _; simp at hle ⊢; omega

theorem split {m : ℕ} (hm : m ≠ 0) :
    m.primeFactorsList.Perm ((sm m).1 ++ (sm m).2.primeFactorsList) := by
  obtain ⟨h1, h2⟩ := sm_spec m
  have hF : (sm m).1.prod ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact hm h1.symm
  have hc : (sm m).2 ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact hm h1.symm
  have e := Nat.perm_primeFactorsList_mul hF hc
  rw [h1] at e
  exact e.trans ((Nat.primeFactorsList_unique rfl h2).symm.append_right _)

theorem st_spec {j m : ℕ} (h0 : 0 < m) (hb : m < 3003289) :
    (st j m = 1 → Squarefree m ∧ m.primeFactorsList.length = j) ∧
      (st j m = 2 → m.primeFactorsList.length = j ∧ ¬ Squarefree m) ∧
      (st j m = 3 → m.primeFactorsList.length ≠ j) := by
  have hp := split h0.ne'
  obtain ⟨h1, -⟩ := sm_spec m
  have hc0 : 0 < (sm m).2 := by
    rcases Nat.eq_zero_or_pos (sm m).2 with h | h
    · rw [h, mul_zero] at h1; omega
    · exact h
  have hcle : (sm m).2 ≤ m := Nat.le_of_dvd h0 (Dvd.intro_left _ h1)
  have hlen := hp.length_eq
  rw [List.length_append] at hlen
  rw [Nat.squarefree_iff_nodup_primeFactorsList h0.ne', hp.nodup_iff]
  unfold st
  generalize (sm m).1 = F at *
  generalize (sm m).2 = c at *
  by_cases hg : Nat.gcd c (Nat.factorial 148) = 1
  · obtain ⟨hw, hw1⟩ := cof hc0 (by omega) hg
    simp only [hg, if_true]
    split_ifs with ha hb' hc'
    · refine ⟨fun _ => ⟨?_, by omega⟩, by simp, by simp⟩
      rcases hw1 hc'.1 with h | h
      · rw [h]; simpa using hb'
      · rw [h, List.nodup_append]
        refine ⟨hb', by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        intro hxy; subst hxy; exact hc'.2 hx
    · simp
    · exact ⟨by simp, fun _ => ⟨by omega, fun h => hb' h.of_append_left⟩, by simp⟩
    · exact ⟨by simp, by simp, fun _ => by omega⟩
  · simp [hg]

theorem scan_spec (j : ℕ) : ∀ (l : List ℕ) (c : ℕ), (∀ m ∈ l, 0 < m ∧ m < 3003289) → scan j l = some c →
    (∀ m ∈ l, ¬(Squarefree m ∧ m.primeFactorsList.length = j)) ∧
      (l.filter (fun m => m.primeFactorsList.length = j)).length = c := by
  intro l
  induction l with
  | nil => intro c _ h; simp only [scan, Option.some.injEq] at h; subst h; simp
  | cons m l ih =>
    intro c hl h
    simp only [scan] at h
    obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ih1, ih2⟩ := ih c' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hc'
    obtain ⟨-, s2, s3⟩ := st_spec (j := j) (hl m (by simp)).1 (hl m (by simp)).2
    split_ifs at h with e2 e3
    · obtain ⟨a, b⟩ := s2 e2
      cases h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact fun h => b h.1
        · exact ih1 x hx
      · rw [List.filter_cons_of_pos (by simpa using a)]
        simp [ih2]
    · have := s3 e3
      cases h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact fun h => this h.2
        · exact ih1 x hx
      · rw [List.filter_cons_of_neg (by simpa using this)]
        exact ih2

theorem key {p k j n : ℕ} (hp : 0 < p) (hpk : p < k) (hkb : k < 3003289) (h1 : st j p = 1)
    (h2 : st j k = 1) (h3 : scan j (List.range' (p + 1) (k - p - 1)) = some (n - 1)) (hn : 0 < n) :
    A077618 k = n := by
  obtain ⟨psq, pom⟩ := (st_spec (j := j) hp (by omega)).1 h1
  obtain ⟨ksq, kom⟩ := (st_spec (j := j) (by omega) hkb).1 h2
  have hl : ∀ m ∈ List.range' (p + 1) (k - p - 1), 0 < m ∧ m < 3003289 := by
    intro m hm; rw [List.mem_range'_1] at hm; omega
  obtain ⟨g1, g2⟩ := scan_spec j _ _ hl h3
  have hset : {m : ℕ | 0 < m ∧ A076734 m = k} =
      ↑((List.range' (p + 1) (k - p)).filter (fun m => m.primeFactorsList.length = j)).toFinset := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range'_1,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hm0, hA⟩
      unfold A076734 at hA
      have hne : {s : ℕ | m ≤ s ∧ Squarefree s ∧
          (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}.Nonempty := by
        by_contra hE
        rw [Set.not_nonempty_iff_eq_empty] at hE
        rw [hE, Nat.sInf_empty] at hA
        omega
      have hmem := Nat.sInf_mem hne
      rw [hA] at hmem
      obtain ⟨hmk, -, hko⟩ := hmem
      have hpm : p < m := by
        by_contra hle
        push Not at hle
        have : sInf {s : ℕ | m ≤ s ∧ Squarefree s ∧
            (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length} ≤ p :=
          Nat.sInf_le ⟨hle, psq, by rw [pom, ← kom, hko]⟩
        omega
      exact ⟨⟨by omega, by omega⟩, by rw [← hko, kom]⟩
    · rintro ⟨⟨hpm, hmk⟩, hom⟩
      refine ⟨by omega, ?_⟩
      unfold A076734
      apply le_antisymm
      · exact Nat.sInf_le ⟨by omega, ksq, by rw [kom, hom]⟩
      · apply le_csInf
        · exact ⟨k, by omega, ksq, by rw [kom, hom]⟩
        rintro s ⟨hms, hsq, hso⟩
        by_contra hlt
        push Not at hlt
        exact g1 s (by rw [List.mem_range'_1]; omega) ⟨hsq, by rw [hso, hom]⟩
  unfold A077618
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_range' (s := p + 1) (n := k - p)).filter _)]
  have e1 : k - p = (k - p - 1) + 1 := by omega
  have e2 : p + 1 + 1 * (k - p - 1) = k := by omega
  rw [e1, List.range'_concat, List.filter_append, List.length_append, g2, e2]
  simp [kom]
  omega

theorem chk_spec (t : ℕ × ℕ × ℕ × ℕ) (h : chk t = true) : 1 ≤ t.2.1 ∧ A077618 t.2.1 = t.2.2.2 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨by omega, key h1 h2 h3 h4 h5 h6 h7⟩

/-! Witness tuples `(p, k, j, n)`, split into chunks for kernel checking. -/

def W0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2090082,2090165,5,19), (1944015,1944138,5,22), (375410,375630,5,31), (1584030,1584570,6,52), (96222,96690,5,59), (1621270,1621970,6,67), (2434110,2434926,6,75), (1353534,1354470,6,80), 
  (385770,387030,6,96)]

theorem c0 : W0.all chk = true := by decide +kernel

def W1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (644442,644457,4,8), (1649418,1649459,4,12), (72870,73038,5,27), (371130,371382,5,38), (5610,6006,5,45), (2152605,2153118,6,53), (2564790,2565570,6,65), (4830,5610,5,72), (1259258,1260210,6,82), 
  (1403610,1404858,6,100)]

theorem c1 : W1.all chk = true := by decide +kernel

def W2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2035,2037,3,2), (2420814,2420886,5,17), (1795830,1795962,5,25), (151305,151554,5,34), (1816710,1817130,6,41), (2429790,2430330,6,57), (2276610,2277330,6,66), (1838298,1839110,6,70), 
  (2892210,2893170,6,81), (2456454,2457690,6,99)]

theorem c2 : W2.all chk = true := by decide +kernel

def W3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2873595,2873690,5,20), (22310,22407,4,21), (1513798,1514010,5,32), (1718790,1719354,6,55), (10626,11130,5,60), (1096410,1097070,6,63), (2730,3570,5,71), (1771230,1772430,6,92), (2347086,2348070,6,94)]

theorem c3 : W3.all chk = true := by decide +kernel

def W4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1732071,1732082,4,7), (2275035,2275090,5,14), (163618,163770,5,26), (22610,22890,5,35), (528666,529023,5,46), (2841630,2842266,6,62), (17710,18330,5,64), (1410810,1411662,6,73), 
  (1025430,1026410,6,88), (1481610,1482810,6,97)]

theorem c4 : W4.all chk = true := by decide +kernel

def W5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2,3,1,1), (3355,3358,3,3), (487203,487210,4,6), (637510,637545,4,11), (1691718,1691898,5,30), (376390,376618,5,33), (2310,2730,5,48), (2537682,2538210,6,50), (1118130,1118910,6,68), 
  (2990190,2990946,6,69), (2651082,2652090,6,89), (1458345,1459542,6,98)]

theorem c5 : W5.all chk = true := by decide +kernel

def W6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1895190,1895270,5,18), (764830,764970,5,24), (368830,369070,5,36), (2358510,2358930,6,42), (426426,426930,6,51), (2589202,2589990,6,74), (6630,7410,5,77), (951762,952770,6,83), (257070,258258,6,95)]

theorem c6 : W6.all chk = true := by decide +kernel

def W7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (602,606,3,4), (672423,672429,4,5), (1831655,1831695,4,13), (629790,629958,5,29), (131970,132258,5,39), (78870,79230,5,44), (1474070,1474590,6,47), (818090,818958,6,78), (7854,8610,5,79), 
  (872610,873642,6,85), (2380510,2381610,6,90)]

theorem c7 : W7.all chk = true := by decide +kernel

def W8 : List (ℕ × ℕ × ℕ × ℕ) := [
  (624110,624130,4,9), (1523379,1523438,5,16), (2339942,2340065,5,23), (140658,140970,5,40), (86086,86430,5,43), (1957890,1958502,6,56), (504735,505362,6,58), (1901130,1902054,6,76), 
  (490854,491946,6,91), (2923635,2924670,6,93)]

theorem c8 : W8.all chk = true := by decide +kernel

def W9 : List (ℕ × ℕ × ℕ × ℕ) := [
  (204315,204334,4,10), (1021614,1021670,5,15), (2371215,2371362,5,28), (223905,224130,5,37), (2946342,2946790,6,49), (2910810,2911370,6,54), (1759758,1760430,6,61), (2294490,2295426,6,84), 
  (1534390,1535430,6,86), (1723470,1724514,6,87)]

theorem c9 : W9.all chk = true := by decide +kernel

def W : List (ℕ × ℕ × ℕ × ℕ) := W0 ++ W1 ++ W2 ++ W3 ++ W4 ++ W5 ++ W6 ++ W7 ++ W8 ++ W9

theorem allW' : W.all chk = true := by
  simp only [W, List.all_append, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Bool.and_self]

theorem allW : ∀ t ∈ W, chk t = true := List.all_eq_true.1 allW'

theorem cover : ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ t ∈ W, t.2.2.2 = n := by decide +kernel

end OMA.A291056H1

theorem OMA.solution : OMA.R_oeis_a291056_R1.H1 := by
  intro n hn h1
  obtain ⟨t, ht, rfl⟩ := OMA.A291056H1.cover n hn h1
  obtain ⟨a, b⟩ := OMA.A291056H1.chk_spec t (OMA.A291056H1.allW t ht)
  exact ⟨t.2.1, a, b⟩

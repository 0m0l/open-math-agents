import OMAStatements.S_oeis_a384503
import Mathlib
/-
oeis-a384503
Every hypothesis of the reduction R1 is proved on main: R1.H1 directly, R1.H2 through its own reduction R1.H2.R1.
This file joins the two reductions and the three proofs. In order:
1. reductions/oeis-a384503.R1.lean (@Brean0)
2. proofs/oeis-a384503.R1.H1.lean (@GearoidDC)
3. reductions/oeis-a384503.R1.H2.R1.lean
4. proofs/oeis-a384503.R1.H2.R1.H1.lean (@Valdemar1703)
5. proofs/oeis-a384503.R1.H2.R1.H2.lean (@Valdemar1703)
The text of these parts is unchanged (two CRLF line ends in part 2 became LF). The closing theorem of each proof is renamed, and the main theorems of the two
reductions are applied to them. Sources and credits are the ones given in the parts below.
-/

-- Part 1: the accepted reduction oeis-a384503.R1 on main.
-- Credit: @Brean0
-- OEIS A384503 and conjecture by David James Sycamore.
-- The base project Lean statement credits Sudharsan Rajendiran.
namespace OMA.R_oeis_a384503_R1
open OMA.S_oeis_a384503

/-- Every positive integer occurs as a term exactly once. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- A prime p can first divide a term of the form r*p, for a distinct prime r.
If p itself occurs later, no larger prime occurs strictly between these two terms. -/
def H2 : Prop :=
  ∀ d l u p r : ℕ, d < l → l < u → p.Prime → r.Prime → r ≠ p →
    (∀ x ∈ terms d, ¬p ∣ x) → next (terms d) = r*p → next (terms u) = p →
    (next (terms l)).Prime → next (terms l) ≤ p

lemma next_eq (j i : ℕ) (t : List ℕ) :
    next (j :: i :: t) = sInf ({k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}) := by
  simp [next, List.getD]

lemma candidate_le {j i k : ℕ} {t : List ℕ} (h : k ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}) :
    next (j :: i :: t) ≤ k := by
  rw [next_eq]
  exact csInf_le (OrderBot.bddBelow _) h

lemma chosen_mem {j i : ℕ} {t : List ℕ} (h : ({k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}).Nonempty) :
    next (j :: i :: t) ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  rw [next_eq]
  exact Nat.sInf_mem h

lemma allowed_prime {j i q : ℕ} {t : List ℕ} (hj : 1 < i.gcd j)
    (hq : q.Prime) (fresh : (∀ x ∈ j :: i :: t, ¬q ∣ x)) : q ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  refine ⟨hq.pos, fun h => fresh q h dvd_rfl, Or.inr ⟨hj, ?_⟩⟩
  exact ((hq.coprime_iff_not_dvd.mpr (fresh j (by simp))).symm)

lemma allowed_product {j i r q : ℕ} {t : List ℕ} (hi : 1 < i) (hij : i.gcd j = 1)
    (hr : r.Prime) (hri : r ∣ i) (hq : q.Prime) (fresh : (∀ x ∈ j :: i :: t, ¬q ∣ x)) :
    r*q ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  have hdiv : r ∣ i.gcd (r*q) := Nat.dvd_gcd hri (dvd_mul_right r q)
  refine ⟨Nat.mul_pos hr.pos hq.pos, fun h => fresh _ h (dvd_mul_left q r),
    Or.inl ⟨hij, ?_⟩⟩
  exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv)

/-- In a greedy step with controller greater than one, a fresh prime factor is the least
unseen prime. The sharing branch appends the product with a distinct prime divisor of
the controller. The coprime-to-last branch appends the fresh prime itself. -/
theorem fresh_factor_step {j i p : ℕ} {t : List ℕ} (hi : 1 < i) (hp : p.Prime)
    (hf : (∀ x ∈ j :: i :: t, ¬p ∣ x)) (hd : p ∣ next (j :: i :: t)) :
    (∀ q : ℕ, q.Prime → (∀ x ∈ j :: i :: t, ¬q ∣ x) → p ≤ q) ∧
    (i.gcd j = 1 → ∃ r : ℕ, r.Prime ∧ r ∣ i ∧ r ≠ p ∧ next (j :: i :: t) = r*p) ∧
    (1 < i.gcd j → next (j :: i :: t) = p) := by
  by_cases h : i.gcd j = 1
  · obtain ⟨u, hu, hui⟩ := Nat.exists_prime_and_dvd (show i ≠ 1 by omega)
    have hn := chosen_mem (Set.nonempty_of_mem (allowed_product hi h hu hui hp hf))
    obtain ⟨hpos, _, hbranch⟩ := hn
    have hg : 1 < i.gcd (next (j :: i :: t)) := by
      rcases hbranch with hc | hc
      · exact hc.2
      · omega
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (show i.gcd (next (j :: i :: t)) ≠ 1 by omega)
    have hri := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrn := hrg.trans (Nat.gcd_dvd_right _ _)
    have hrp : r ≠ p := by rintro rfl; exact hf i (by simp) hri
    have hprod := ((Nat.coprime_primes hr hp).mpr hrp).mul_dvd_of_dvd_of_dvd hrn hd
    have he : next (j :: i :: t) = r*p :=
      Nat.le_antisymm (candidate_le (allowed_product hi h hr hri hp hf)) (Nat.le_of_dvd hpos hprod)
    refine ⟨?_, fun _ => ⟨r, hr, hri, hrp, he⟩, fun h' => by omega⟩
    intro q hq hqf
    have hle := candidate_le (allowed_product hi h hr hri hq hqf)
    rw [he] at hle
    exact Nat.le_of_mul_le_mul_left hle hr.pos
  · have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hij : 1 < i.gcd j := by omega
    have hc := allowed_prime hij hp hf
    have hn := chosen_mem (Set.nonempty_of_mem hc)
    have he := Nat.le_antisymm (candidate_le hc) (Nat.le_of_dvd hn.1 hd)
    refine ⟨?_, fun h' => False.elim (h h'), fun _ => he⟩
    intro q hq hqf
    exact he ▸ candidate_le (allowed_prime hij hq hqf)

/-- Every smaller prime has already divided a preceding term at the time of the debut. -/
theorem smaller_prime_previously_divides {j i p q : ℕ} {t : List ℕ} (hi : 1 < i)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (fp : (∀ x ∈ j :: i :: t, ¬p ∣ x)) (dp : p ∣ next (j :: i :: t)) :
    ∃ x ∈ j :: i :: t, q ∣ x := by
  by_contra! hn
  exact (not_le_of_gt hqp) ((fresh_factor_step hi hp fp dp).1 q hq hn)

lemma entry_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

lemma next_valid {j i : ℕ} {t : List ℕ} (hj : 1 < j) (hi : 1 < i) :
    next (j :: i :: t) ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  let m := (j :: i :: t).sum
  apply chosen_mem
  by_cases h : i.gcd j = 1
  · have hm : m < i * (m+1) := by nlinarith
    refine ⟨i*(m+1), by omega, fun hmem => (not_le_of_gt hm) (entry_le_sum hmem),
      Or.inl ⟨h, ?_⟩⟩
    simpa using hi
  · have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hm : m < 1 + (m+1)*j := by nlinarith
    refine ⟨1+(m+1)*j, by omega, fun hmem => (not_le_of_gt hm) (entry_le_sum hmem),
      Or.inr ⟨by omega, ?_⟩⟩
    simp

lemma histories_proper (k : ℕ) :
    ∃ j i t, terms k = j :: i :: t ∧ 1 < j ∧ 1 < i ∧ 1 ∈ terms k := by
  induction k with
  | zero => exact ⟨3, 2, [1], rfl, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨j, i, t, he, hj, hi, hone⟩ := ih
    rw [he] at hone
    have hn := next_valid (t := t) hj hi
    have hne : next (j :: i :: t) ≠ 1 := fun e => hn.2.1 (e ▸ hone)
    have hpos := hn.1
    refine ⟨next (j :: i :: t), j, i::t, by simp [terms, he], by omega, hj, ?_⟩
    apply List.mem_cons_of_mem
    simpa [he] using hone

/-- The primes dividing each actual finite history form an initial segment of the primes. -/
theorem factor_initial_segment (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (hd : ∃ x ∈ terms k, p ∣ x) : ∃ y ∈ terms k, q ∣ y := by
  induction k with
  | zero =>
    obtain ⟨x, hx, hpx⟩ := hd
    have hx' : x = 3 ∨ x = 2 ∨ x = 1 := by simpa [terms] using hx
    have hpl : p ≤ 3 := (Nat.le_of_dvd (by omega) hpx).trans (by omega)
    have hql := hq.two_le
    have hq2 : q = 2 := by omega
    exact ⟨2, by decide, hq2 ▸ dvd_rfl⟩
  | succ k ih =>
    obtain ⟨j, i, t, he, _, hi, _⟩ := histories_proper k
    suffices old : ∃ y ∈ terms k, q ∣ y by
      obtain ⟨y, hy, hyq⟩ := old
      exact ⟨y, List.mem_cons_of_mem _ hy, hyq⟩
    by_cases seen : ∃ x ∈ terms k, p ∣ x
    · exact ih seen
    · obtain ⟨x, hx, hpx⟩ := hd
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [he] at hpx seen ⊢
        push Not at seen
        exact smaller_prime_previously_divides hi hp hq hqp seen hpx
      · exact (seen ⟨x, hx, hpx⟩).elim

lemma history_mem_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) :
    x ∈ terms n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n h ih => exact List.mem_cons_of_mem _ ih

lemma next_unused (k : ℕ) : next (terms k) ∉ terms k := by
  obtain ⟨j, i, t, he, hj, hi, _⟩ := histories_proper k
  rw [he]
  exact (next_valid hj hi).2.1

lemma initial_or_appended {k x : ℕ} (hx : x ∈ terms k) :
    x ∈ terms 0 ∨ ∃ l, l < k ∧ next (terms l) = x := by
  induction k with
  | zero => exact Or.inl hx
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hold
    · exact Or.inr ⟨k, by omega, rfl⟩
    · rcases ih hold with h | ⟨l, hl, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, by omega, he⟩

lemma initial_prime_singleton {p : ℕ} (hp : p.Prime)
    (h : ∃ x ∈ terms 0, p ∣ x) : p ∈ terms 0 := by
  obtain ⟨x, hx, hdiv⟩ := h
  have hu : x = 3 ∨ x = 2 ∨ x = 1 := by simpa [terms] using hx
  have hp3 : p ≤ 3 := (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have hp2 := hp.two_le
  simp [terms]
  omega

lemma composite_debut {k p : ℕ} (hp : p.Prime)
    (seen : ∃ x ∈ terms k, p ∣ x) (absent : p ∉ terms k) :
    ∃ d r, d < k ∧ r.Prime ∧ r ≠ p ∧ (∀ x ∈ terms d, ¬p ∣ x) ∧
      next (terms d) = r*p := by
  induction k with
  | zero => exact (absent (initial_prime_singleton hp seen)).elim
  | succ k ih =>
    by_cases old : ∃ x ∈ terms k, p ∣ x
    · obtain ⟨d, r, hd, hrest⟩ := ih old (fun h => absent (List.mem_cons_of_mem _ h))
      exact ⟨d, r, by omega, hrest⟩
    · have fresh : (∀ x ∈ terms k, ¬p ∣ x) := fun x hx h => old ⟨x, hx, h⟩
      obtain ⟨x, hx, hpx⟩ := seen
      rcases List.mem_cons.mp hx with rfl | hx
      · have hne : next (terms k) ≠ p := fun e => absent (e ▸ List.mem_cons_self)
        obtain ⟨j, i, t, he, _, hi, _⟩ := histories_proper k
        rw [he] at hpx fresh hne
        obtain ⟨_, hshare, hcop⟩ := fresh_factor_step hi hp fresh hpx
        have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
        have h : i.gcd j = 1 := by
          by_contra hn
          exact hne (hcop (by omega))
        obtain ⟨r, hr, _, hdist, hnew⟩ := hshare h
        exact ⟨k, r, by omega, hr, hdist, by simpa [he] using fresh, by simpa [he] using hnew⟩
      · exact (old ⟨x, hx, hpx⟩).elim

lemma ordered_append (obstruction : H2) (k : ℕ)
    (hp : (next (terms k)).Prime) {q : ℕ} (hq : q.Prime) (hmem : q ∈ terms k) :
    q < next (terms k) := by
  let p := next (terms k)
  change q < p
  have unused : p ∉ terms k := next_unused k
  by_contra! hpq
  rcases hpq.lt_or_eq with hlt | he
  · rcases initial_or_appended hmem with hbase | ⟨l, hl, he⟩
    · have e : q = 3 ∨ q = 2 ∨ q = 1 := by simpa [terms] using hbase
      have hp2 : 2 ≤ p := hp.two_le
      have htwo := history_mem_mono (x := 2) (Nat.zero_le k) (by decide)
      have hpval : p = 2 := by omega
      exact unused (hpval ▸ htwo)
    · have hs := factor_initial_segment (k := l + 1) hq hp hlt
          ⟨q, he ▸ List.mem_cons_self, dvd_rfl⟩
      obtain ⟨x, hx, hpx⟩ := hs
      have old : ∃ x ∈ terms l, p ∣ x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [he] at hpx
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpx
          omega
        · exact ⟨x, hx, hpx⟩
      have habsent : p ∉ terms l := fun h => unused (history_mem_mono hl.le h)
      obtain ⟨d, r, hd, hr, hne, hf, hdeb⟩ := composite_debut hp old habsent
      have hle := obstruction d l k p r hd hl hp hr hne hf hdeb rfl (he ▸ hq)
      omega
  · exact unused (he ▸ hmem)

lemma terms_length (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma position_stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+3) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simpa [terms_length] using (show m < n+3 by omega)

lemma append_position (k : ℕ) : a (k+4) = next (terms k) := by
  rw [a, if_neg (by omega), position_stable (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length, List.getD, show k+4-1 = k+3 by omega]
  · simp [terms_length]

lemma prime_pairwise (h : H2) (k : ℕ) :
    (terms k).reverse.Pairwise (fun x y => x.Prime → y.Prime → x < y) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, List.reverse_cons, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxp hyp
    simp only [List.mem_singleton] at hy
    subst y
    exact ordered_append h k hyp hxp (List.mem_reverse.mp hx)

/-- A384503's increasing-prime statement is equivalent to excluding precisely a
larger singleton strictly between a fresh semiprime debut and its later singleton. -/
theorem increasing_primes_iff_delayed :
    (∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n) ↔
    H2 := by
  constructor
  · intro ordered d l u p r _ hlu hp _ _ _ _ hu hl
    have hup : (a (u+4)).Prime := by simpa [append_position, hu] using hp
    have hlp : (a (l+4)).Prime := by simpa [append_position] using hl
    have h := ordered (l+4) (u+4) (by omega) (by omega) hlp hup
    simpa [append_position, hu] using h.le
  · intro h m n hm hmn
    have him : m-1 < (terms n).reverse.length := by simp [terms_length]; omega
    have hin : n-1 < (terms n).reverse.length := by simp [terms_length]; omega
    have pair := List.pairwise_iff_getElem.mp (prime_pairwise h n)
      (m-1) (n-1) him hin (by omega)
    have he : a m = (terms n).reverse[m-1] := by
      rw [a, if_neg (by omega), ← position_stable hmn.le (by omega), List.getD_eq_getElem _ _ him]
    have hn : a n = (terms n).reverse[n-1] := by
      rw [a, if_neg (by omega), List.getD_eq_getElem _ _ hin]
    simpa only [he, hn] using pair

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384503.main := by
  intro permutation delayed
  exact ⟨permutation, increasing_primes_iff_delayed.mpr delayed⟩

end OMA.R_oeis_a384503_R1

-- Part 2: the accepted proof of oeis-a384503.R1.H1 on main.
-- A384503, permutation step. Credit: @GearoidDC
-- Conjecture by David James Sycamore, statement credit Sudharsan Rajendiran.
-- Uses @Brean0's reduction lemmas. The escape argument b_large is adapted
-- from @fundedkaizen, proofs/oeis-a372975.R1.H1.lean (PR #153428).
-- A missing term forces the tail to use only the distance-two rule.
-- A common divisor then gives an unused competitor of controlled size.

namespace OMA.P384503
open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1

noncomputable def b (k : ℕ) := next (terms k)

lemma recent (k : ℕ) : terms (k+2) = b (k+1) :: b k :: terms k := rfl

lemma big (k : ℕ) : 3 < b k := by
  obtain ⟨j,i,t,e,hj,hi,_⟩ := histories_proper k
  have hp : 0 < b k := by
    unfold b
    rw [e]
    exact (next_valid hj hi).1
  have hu : b k ∉ terms 0 := fun h => next_unused k (history_mem_mono (Nat.zero_le k) h)
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hu
  omega

lemma b_inj : Function.Injective b := by
  suffices h : ∀ i j, i < j → b i ≠ b j by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (h i j l e).elim
    · exact l
    · exact (h j i l e.symm).elim
  intro i j h e
  have hi : b i ∈ terms (i+1) := List.mem_cons_self
  exact next_unused j (e ▸ history_mem_mono (show i+1 ≤ j from h) hi : b j ∈ terms j)

lemma b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := Nat.le_of_not_gt hle
  have := hN hmem
  omega

lemma rule (k : ℕ) :
    ((b k).gcd (b (k+1)) = 1 ∧ 1 < (b k).gcd (b (k+2))) ∨
    (1 < (b k).gcd (b (k+1)) ∧ (b (k+1)).gcd (b (k+2)) = 1) :=
  (next_valid (t := terms k) (show 1 < b (k+1) by have := big (k+1); omega)
    (show 1 < b k by have := big k; omega)).2.2

lemma compete (k w : ℕ) (hw : 0 < w) (unused : w ∉ terms (k+2))
    (ok : ((b k).gcd (b (k+1)) = 1 ∧ 1 < (b k).gcd w) ∨
      (1 < (b k).gcd (b (k+1)) ∧ (b (k+1)).gcd w = 1)) : b (k+2) ≤ w :=
  candidate_le (j := b (k+1)) (i := b k) (t := terms k) ⟨hw, unused, ok⟩

lemma occurs (m : ℕ) (hm : 3 < m) : ∃ k, b k = m := by
  classical
  by_contra miss
  have absent (k : ℕ) : m ∉ terms k := by
    intro h
    rcases initial_or_appended h with h0 | ⟨j,_,e⟩
    · simp [terms] at h0
      omega
    · exact miss ⟨j,e⟩
  obtain ⟨N,hN⟩ := b_large m
  have adj (k : ℕ) (hk : N ≤ k) : (b k).gcd (b (k+1)) = 1 := by
    rcases rule k with h|⟨h,h'⟩
    · exact h.1
    have hpos := Nat.gcd_pos_of_pos_right (b (k+1)) (show 0 < m by omega)
    by_cases e : (b (k+1)).gcd m = 1
    · exact ((hN (k+2) (by omega)).not_ge
        (compete k m (by omega) (absent _) (.inr ⟨h,e⟩))).elim
    · exact ((hN (k+3) (by omega)).not_ge
        (compete (k+1) m (by omega) (absent _) (.inl ⟨h',by omega⟩))).elim
  have cop (k : ℕ) (hk : N ≤ k) : (b k).gcd m = 1 := by
    have := Nat.gcd_pos_of_pos_right (b k) (show 0 < m by omega)
    by_contra e
    exact (hN (k+2) (by omega)).not_ge
      (compete k m (by omega) (absent _) (.inl ⟨adj k hk,by omega⟩))
  let W := m * ((terms N).sum + 1)
  have hW : (terms N).sum < W :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega : 0 < m))
  have bound (k d : ℕ) (hk : N ≤ k) (hd : 1 < d) (dvd : d ∣ b k) :
      b (k+2) ≤ d * W := by
    have hw : (terms N).sum < d * W :=
      hW.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have fresh : d * W ∉ terms (k+2) := by
      intro h
      rcases initial_or_appended h with h0 | ⟨j,_,e⟩
      · exact hw.not_ge (entry_le_sum (history_mem_mono (Nat.zero_le N) h0))
      change b j = d * W at e
      by_cases hj : j < N
      · have mem : b j ∈ terms (j+1) := List.mem_cons_self
        exact hw.not_ge (entry_le_sum (e ▸ history_mem_mono (show j+1 ≤ N from hj) mem))
      have div : m ∣ b j := e.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right m _) d
      have eq := cop j (by omega)
      rw [Nat.gcd_eq_right div] at eq
      omega
    apply compete k _ (by omega) fresh
    have hg := Nat.gcd_pos_of_pos_right (b k) (show 0 < d * W by omega)
    exact .inl ⟨adj k hk, hd.trans_le (Nat.le_of_dvd hg (Nat.dvd_gcd dvd (dvd_mul_right d W)))⟩
  obtain ⟨L,hL⟩ := b_large (W*W)
  let S := {x : ℕ | ∃ k, max N L ≤ k ∧ b k = x}
  have hs : S.Nonempty := ⟨_,max N L,le_rfl,rfl⟩
  obtain ⟨k,hk,ek⟩ := (Nat.sInf_mem hs : ∃ k, max N L ≤ k ∧ b k = sInf S)
  let d := (b k).gcd (b (k+2))
  have hd : 1 < d := (rule k).resolve_right (fun h => h.1.ne' (adj k (by omega))) |>.2
  have hdk : d ∣ b k := Nat.gcd_dvd_left _ _
  have hb := bound k d (by omega) hd hdk
  obtain ⟨t,ht⟩ := (show d ∣ b (k+2) from Nat.gcd_dvd_right _ _)
  rw [ht] at hb
  have htW := Nat.le_of_mul_le_mul_left hb (by omega : 0 < d)
  have ht1 : t = 1 := by
    have hpos := big (k+2)
    by_cases hz : t = 0
    · simp [hz] at ht
      omega
    by_contra hn
    have htdiv : t ∣ b (k+2) := by rw [ht]; exact dvd_mul_left _ _
    have hl := bound (k+2) t (by omega) (by omega) htdiv
    exact (hL (k+4) (by omega)).not_ge (hl.trans (Nat.mul_le_mul_right W htW))
  rw [ht1, mul_one] at ht
  have hmin : sInf S ≤ b (k+2) := Nat.sInf_le (show b (k+2) ∈ S from ⟨k+2,by omega,rfl⟩)
  have hdle := Nat.le_of_dvd (show 0 < b k by have := big k; omega) hdk
  have := b_inj (show b k = b (k+2) by omega)
  omega

lemma early (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3) : a n = n := by
  rw [a, if_neg (by omega), position_stable (k := 0) (by omega) (by omega)]
  interval_cases n <;> rfl

lemma later (n : ℕ) (hn : 4 ≤ n) : a n = b (n-4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  rw [append_position, Nat.add_sub_cancel]
  rfl

theorem perm : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    by_cases h : n ≤ 3
    · rwa [early n hn h]
    rw [later n (by omega)]
    have := big (n-4)
    omega
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    by_cases h : i ≤ 3
    · rw [early i hi h] at he
      by_cases h' : j ≤ 3
      · rwa [early j hj h'] at he
      rw [later j (by omega)] at he
      have := big (j-4)
      omega
    rw [later i (by omega)] at he
    by_cases h' : j ≤ 3
    · rw [early j hj h'] at he
      have := big (i-4)
      omega
    rw [later j (by omega)] at he
    have := b_inj he
    omega
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m ≤ 3
    · exact ⟨m,hm,early m hm h⟩
    obtain ⟨k,hk⟩ := occurs m (by omega)
    exact ⟨k+4,show 1 ≤ k+4 by omega,(append_position k).trans hk⟩

end OMA.P384503

theorem OMA.part_R1_H1 : OMA.R_oeis_a384503_R1.H1 := OMA.P384503.perm

-- Part 3: the accepted reduction oeis-a384503.R1.H2.R1 on main.
/-!
Prime order for OEIS A384503. Index d is the first time p appears as a factor,
in the composite r*p. At this step every smaller positive multiple of r has
already occurred. The following term z is controlled by a different old prime s.

If z is coprime to r*p, the next selection from the controller r*p must be p.
If p divides z, then z=s*p, with all smaller multiples of s used. The next
two-back selection from s*p must be p. A larger prime could only be selected
between them, and then all positive integers below p had already occurred
before the first composite. This is H1.

Otherwise the only case permitting delay has r dividing z, p not dividing z,
and r*p < z < s*p. Hence z=r*s*t with r*t < p < s*t and r < s < p.
The immediately following selection is below p in a delayed run. H2 tests
the remaining finite histories in precisely this arithmetic range.
-/

namespace OMA.R_oeis_a384503_R1_H2_R1
open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1

lemma overlap {r a b : ℕ} (hr : r.Prime) (ha : 0 < a) (hra : r ∣ a) (hrb : r ∣ b) :
    1 < a.gcd b := hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd hra hrb))

lemma smaller_used {i j r v : ℕ} {t : List ℕ} (hr : r.Prime) (hi : 0 < i)
    (hc : i.gcd j = 1) (hri : r ∣ i) (hv : 0 < v) (hl : v < next (j::i::t)) (hrv : r ∣ v) :
    v ∈ j::i::t := by
  by_contra hn
  have hle := candidate_le (t := t) (j := j) (i := i)
    ⟨hv, hn, Or.inl ⟨hc,overlap hr hi hri hrv⟩⟩
  omega

lemma control_of_debut {i j r p : ℕ} {t : List ℕ} (hi : 1 < i)
    (hr : r.Prime) (hp : p.Prime) (fresh : ∀ v ∈ j::i::t, ¬ p ∣ v)
    (he : next (j::i::t) = r*p) : i.gcd j = 1 ∧ r ∣ i ∧ j.gcd (r*p) = 1 := by
  have hd : p ∣ next (j::i::t) := he ▸ dvd_mul_left p r
  obtain ⟨_,share,coprime⟩ := fresh_factor_step hi hp fresh hd
  have hcop : i.gcd j=1 := by
    by_contra hc
    have hpos := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hh := coprime (by omega)
    have hlt : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
    omega
  obtain ⟨s,_,hs,_,hse⟩ := share hcop
  have hsr : s=r := Nat.eq_of_mul_eq_mul_right hp.pos (hse.symm.trans he)
  subst s
  have hrij : r.Coprime j := Nat.Coprime.coprime_dvd_left hs hcop
  have hpj : p.Coprime j := hp.coprime_iff_not_dvd.mpr (fresh j (by simp))
  exact ⟨hcop,hs,hrij.symm.mul_right hpj.symm⟩

lemma old_factor_lt {d v p q : ℕ} (hv : v ∈ terms d) (hp : p.Prime) (hq : q.Prime)
    (fresh : ∀ x ∈ terms d, ¬p ∣ x) (hd : q ∣ v) : q < p := by
  rcases lt_trichotomy q p with h|h|h
  · exact h
  · exact (fresh v hv (h ▸ hd)).elim
  · obtain ⟨x,hx,hpx⟩ := factor_initial_segment d hq hp h ⟨v,hv,hd⟩
    exact (fresh x hx hpx).elim

lemma second_control {i j p r : ℕ} {t : List ℕ} (hi : 1 < i) (hj : 1 < j)
    (hp : p.Prime) (hr : r.Prime) (fresh : ∀ v ∈ j::i::t, ¬p ∣ v)
    (he : next (j::i::t) = r*p) :
    let z := next (r*p :: j :: i :: t)
    ∃ s : ℕ, s.Prime ∧ s ∣ j ∧ s ≠ r ∧ s ≠ p ∧ s ∣ z ∧ z ≤ s*p ∧
      (∀ v, 0 < v → v < z → s ∣ v → v ∈ r*p :: j :: i :: t) := by
  dsimp only
  obtain ⟨hij,hri,hcop⟩ := control_of_debut hi hr hp fresh he
  have hprod : 1 < r*p := by have := hr.one_lt; have := hp.one_lt; nlinarith
  let z := next (r*p :: j :: i :: t)
  have hz := next_valid (t := i::t) hprod hj
  have hg : 1 < j.gcd z := by
    rcases hz.2.2 with h | h
    · exact h.2
    · omega
  obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hsj := hd.trans (Nat.gcd_dvd_left _ _)
  have hsz := hd.trans (Nat.gcd_dvd_right _ _)
  have hsr : s ≠ r := by
    rintro rfl
    have := overlap hs (show 0 < i by omega) hri hsj
    omega
  have hsp : s ≠ p := by rintro rfl; exact fresh j (by simp) hsj
  have habsent : s*p ∉ r*p :: j :: i :: t := by
    intro hm
    rcases List.mem_cons.mp hm with heq | hm
    · exact hsr (Nat.eq_of_mul_eq_mul_right hp.pos heq)
    · exact fresh _ hm (dvd_mul_left _ _)
  have hb : z ≤ s*p := candidate_le (t := i::t) (j := r*p) (i := j)
    ⟨Nat.mul_pos hs.pos hp.pos,habsent, Or.inl ⟨hcop,overlap hs (by omega) hsj (dvd_mul_right s p)⟩⟩
  exact ⟨s,hs,hsj,hsr,hsp,hsz,hb,fun _ hv hl hd => smaller_used hs (by omega) hcop hsj hv hl hd⟩

lemma force_at_controller {j p r : ℕ} {t : List ℕ} (hj : 1 < j) (hp : p.Prime) (hr : r.Prime)
    (cop : (r*p).gcd j = 1) (free : p ∉ j::r*p::t)
    (sat : ∀ v, 0 < v → v < r*p → r ∣ v → v ∈ j::r*p::t) :
    next (j :: r*p :: t) = p := by
  let w := next (j :: r*p :: t)
  have hsmall : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
  have hi : 1 < r*p := hp.one_lt.trans hsmall
  have hn := next_valid (t := t) hj hi
  have hw : 0 < w := hn.1
  have bound : w ≤ p := candidate_le (j := j) (i := r*p) (t := t)
    ⟨hp.pos,free,Or.inl ⟨cop,overlap hp (by omega) (dvd_mul_left p r) (dvd_refl _)⟩⟩
  have hg : 1 < (r*p).gcd w := by
    rcases hn.2.2 with h | h
    · exact h.2
    · omega
  obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hsi := hsd.trans (Nat.gcd_dvd_left _ _)
  have hsw := hsd.trans (Nat.gcd_dvd_right _ _)
  rcases hs.dvd_mul.mp hsi with hsr | hsp
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr
    exact (hn.2.1 (sat w hw (by omega) hsw)).elim
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp
    exact le_antisymm bound (Nat.le_of_dvd hw hsw)

lemma crossing_factors {r s p z : ℕ} (hr : r.Prime) (hs : s.Prime) (hsr : s ≠ r)
    (hl : r*p < z) (hu : z ≤ s*p) (hrz : r ∣ z) (hsz : s ∣ z) (hpz : ¬p ∣ z) :
    ∃ t : ℕ, 0 < t ∧ z = r*s*t ∧ r*t < p ∧ p < s*t ∧ r < s := by
  have hd := ((Nat.coprime_primes hr hs).2 hsr.symm).mul_dvd_of_dvd_of_dvd hrz hsz
  obtain ⟨t,ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    have : t=0 := by omega
    simp [this] at ht
    omega
  have hst : p < s*t := Nat.lt_of_mul_lt_mul_left (show r*p < r*(s*t) by rwa [ht, mul_assoc] at hl)
  have hrt : r*t ≤ p := Nat.le_of_mul_le_mul_left
    (show s*(r*t) ≤ s*p by calc s*(r*t) = z := by rw [ht]; ring
                                 _ ≤ _ := hu) hs.pos
  have hne : r*t ≠ p := by
    intro h
    apply hpz
    exact ⟨s,by rw [← h,ht]; ring⟩
  refine ⟨t,htpos,ht,lt_of_le_of_ne hrt hne,hst,?_⟩
  by_contra! hh
  have := Nat.mul_le_mul_right t hh
  omega

lemma covered_before_double {r s p w : ℕ} {L : List ℕ} (hr : r.Prime) (hs : s.Prime)
    (hp : p.Prime) (hval : next (s*p::r*p::L)=w) (hbig : p < w)
    (sat : ∀ v, 0<v → v<s*p → s∣v → v∈r*p::L) :
    ∀ v, 0<v → v<p → v∈L := by
  intro v hv hvp
  have hrp : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
  have hsp : p < s*p := by simpa using Nat.mul_lt_mul_of_pos_right hs.one_lt hp.pos
  by_cases hsv : s∣v
  · rcases List.mem_cons.mp (sat v hv (by omega) hsv) with h | h
    · omega
    · exact h
  by_contra hn
  have hpv : ¬p∣v := fun h => hvp.not_ge (Nat.le_of_dvd hv h)
  have hc : (s*p).Coprime v := (hs.coprime_iff_not_dvd.mpr hsv).mul_left (hp.coprime_iff_not_dvd.mpr hpv)
  have hf : v∉s*p::r*p::L := by
    simp only [List.mem_cons]
    rintro (h|h|h)
    · omega
    · omega
    · exact hn h
  have hh := overlap hp (a := r*p) (b := s*p) (by omega) (dvd_mul_left p r) (dvd_mul_left p s)
  have hle := candidate_le (i := r*p) (j := s*p) (t := L) ⟨hv,hf,Or.inr ⟨hh,hc⟩⟩
  omega

/-- The sole possible intervening prime after two consecutive first multiples of p.
When this happens, every positive integer below p has already occurred. -/
def H1 : Prop := ∀ d p r s : ℕ, p.Prime → r.Prime → s.Prime → r ≠ s → r < p → s < p →
    (∀ x ∈ terms d, ¬p ∣ x) → next (terms d) = r*p → next (terms (d+1)) = s*p →
    (∀ v : ℕ, 0<v → v<p → v∈terms d) → ¬ (next (terms (d+2))).Prime

/-- A delay beyond the second step requires two distinct old primes r < s < p
and an intermediate product with r t < p < s t. All tests use finite history. -/
def H2 : Prop := ∀ d l p r s t : ℕ, d+2<l → p.Prime → r.Prime → s.Prime →
    r<s → s<p → 0<t → r*t<p → p<s*t →
    (∀ x ∈ terms d, ¬p ∣ x) → next (terms d) = r*p →
    next (terms (d+1)) = r*s*t → next (terms (d+2)) < p →
    p∉terms l → (next (terms l)).Prime → next (terms l) ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a384503_R1.H2 := by
  intro doubleCase crossCase d l u p r hdl hlu hp hr _ fresh first last hprime
  obtain ⟨j,i,t,hist,hj,hi,old_one⟩ := histories_proper d
  have old : ∀ v ∈ j::i::t, ¬p ∣ v := hist ▸ fresh
  have initial : next (j::i::t) = r*p := hist ▸ first
  obtain ⟨hc,hri,hjrp⟩ := control_of_debut hi hr hp old initial
  let z := next (terms (d+1))
  let w := next (terms (d+2))
  have hist1 : terms (d+1) = r*p :: terms d := congrArg (fun v => v::terms d) first
  have hist2 : terms (d+2) = z :: r*p :: terms d := congrArg (fun L => z::L) hist1
  have zform : z = next (r*p::j::i::t) := by dsimp only [z]; rw [hist1,hist]
  have wform : w = next (z::r*p::terms d) := congrArg next hist2
  obtain ⟨s,hs,hsj,hsr,hsp,hsz,upper,sats⟩ := second_control hi hj hp hr old initial
  rw [← zform] at hsz upper sats
  have s_lt : s<p := old_factor_lt (v := j) (by rw [hist]; simp) hp hs fresh hsj
  have r_lt : r<p := old_factor_lt (v := i) (by rw [hist]; simp) hp hr fresh hri
  have zp : 1 < z := by
    have hpos := (next_valid (t := i::t) (j := r*p) (i := j) (by have := hr.one_lt; have := hp.one_lt; nlinarith) hj).1
    rw [← zform] at hpos
    exact hs.one_lt.trans_le (Nat.le_of_dvd hpos hsz)
  by_cases first_pos : l=d+1
  · subst l
    change z.Prime at hprime
    change z ≤ p
    exact (Nat.prime_dvd_prime_iff_eq hs hprime).mp hsz ▸ s_lt.le
  have late : d+2 ≤ l := by omega
  have free (k : ℕ) (hk : k ≤ u) : p ∉ terms k := by
    intro h
    exact next_unused u (last ▸ history_mem_mono hk h)
  have w_ne : w ≠ p := by
    intro h
    apply free (d+3) (by omega)
    rw [← h]
    exact List.mem_cons_self
  have rp_gt : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
  have satr (v : ℕ) (hv : 0<v) (hl : v<r*p) (hdv : r∣v) : v∈terms d := by
    rw [hist]
    exact smaller_used hr (by omega) hc hri hv (initial ▸ hl) hdv
  have shared : 1 < (r*p).gcd z := by
    by_contra! h
    have pos := Nat.gcd_pos_of_pos_right (r*p) (show 0<z by omega)
    have eqone : (r*p).gcd z=1 := by omega
    apply w_ne
    rw [wform]
    apply force_at_controller zp hp hr eqone (hist2 ▸ free (d+2) (by omega))
    intro v hv hl hdv
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (satr v hv hl hdv))
  have valid := next_valid (t := terms d) (j := z) (i := r*p) zp (hp.one_lt.trans rp_gt)
  rw [← wform] at valid
  have copZW : z.gcd w=1 := by
    rcases valid.2.2 with h|h
    · omega
    · exact h.2
  have wp : 1<w := by
    have pos := valid.1
    have hne : w≠1 := by
      intro e
      apply valid.2.1
      rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old_one)
    omega
  by_cases pz : p ∣ z
  · have spz := ((Nat.coprime_primes hs hp).2 hsp).mul_dvd_of_dvd_of_dvd hsz pz
    have eqz : z=s*p := Nat.le_antisymm upper (Nat.le_of_dvd (by omega) spz)
    by_cases mid : l=d+2
    · subst l
      change w.Prime at hprime
      by_contra! bad
      change p<w at bad
      have wc : next (s*p::r*p::terms d)=w := eqz ▸ wform.symm
      have sl : ∀ v, 0<v → v<s*p → s∣v → v∈r*p::terms d := by
        rw [hist,←eqz]
        exact sats
      have small := covered_before_double hr hs hp wc bad sl
      exact doubleCase d p r s hp hr hs hsr.symm r_lt s_lt fresh first eqz small hprime
    have hist3 : terms (d+3) = w::z::r*p::terms d := congrArg (fun L => w::L) hist2
    have hist3' : terms (d+3) = w::s*p::r*p::terms d := eqz ▸ hist3
    have pick : next (terms (d+3))=p := by
      rw [hist3']
      apply force_at_controller wp hp hs (eqz ▸ copZW) (hist3' ▸ free (d+3) (by omega))
      intro v hv hl hdv
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      rw [hist]
      exact sats v hv (eqz ▸ hl) hdv
    apply False.elim
    apply free (d+4) (by omega)
    rw [←pick]
    exact List.mem_cons_self
  have hrz : r ∣ z := by
    obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd shared.ne'
    have hqz := hqg.trans (Nat.gcd_dvd_right _ _)
    rcases hq.dvd_mul.mp (hqg.trans (Nat.gcd_dvd_left _ _)) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp h ▸ hqz
    · exact (pz ((Nat.prime_dvd_prime_iff_eq hq hp).mp h ▸ hqz)).elim
  have hhigh : r*p < z := by
    by_contra! hz
    by_cases heq : z = r*p
    · exact next_unused (d+1) (by change z∈terms (d+1); rw [heq,hist1]; exact List.mem_cons_self)
    · exact next_unused (d+1) (history_mem_mono (Nat.le_succ _) (satr z (by omega) (by omega) hrz))
  obtain ⟨v,hv,zeq,rv,vs,rs⟩ := crossing_factors hr hs hsr hhigh upper hrz hsz pz
  have zcop : z.gcd p=1 := (hp.coprime_iff_not_dvd.mpr pz).symm
  have wb : w≤p := wform ▸ candidate_le (j := z) (i := r*p) (t := terms d)
      ⟨hp.pos,hist2 ▸ free (d+2) (by omega),Or.inr ⟨shared,zcop⟩⟩
  by_cases mid : l=d+2
  · subst l
    exact wb
  exact crossCase d l p r s v (by omega) hp hr hs rs s_lt hv rv vs fresh first zeq
    (lt_of_le_of_ne wb w_ne) (free l hlu.le) hprime

end OMA.R_oeis_a384503_R1_H2_R1

-- Part 4: the accepted proof of oeis-a384503.R1.H2.R1.H1 on main.
section

/-!
# Consecutive composite introductions in A384503

Credit @Valdemar1703. We rule out the proposed pair entirely.
A large term is reached from an odd controller. Each small such controller
uses up a distinct odd prime. Cancelling high odd controllers bounds the
number of high even terms. An odd cofactor of either debut would force
too many of these terms. An elementary sieve and a checked greedy prefix
make the contradiction effective.
-/
open Finset
open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1 OMA.R_oeis_a384503_R1_H2_R1

namespace PrimeDebut

private noncomputable def b : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | i+2 => next (terms i)

private lemma twoBack (i : ℕ) :
    ∃ t, terms i = b (i+1) :: b i :: t ∧ 1 < b (i+1) ∧ 1 < b i := by
  obtain ⟨j,x,t,h,hj,hx,_⟩ := histories_proper i
  have he : ∃ t, terms i = b (i+1) :: b i :: t := by
    match i with
    | 0 => exact ⟨[1], rfl⟩
    | 1 => exact ⟨[2,1], rfl⟩
    | i+2 => exact ⟨terms i, rfl⟩
  obtain ⟨u,hu⟩ := he
  rw [hu] at h
  obtain ⟨rfl,rfl,rfl⟩ := by simpa only [List.cons.injEq] using h
  exact ⟨_,hu,hj,hx⟩

private def Fresh (p d : ℕ) : Prop := ∀ x ∈ terms d, ¬p ∣ x

private lemma Fresh.earlier {p d i : ℕ} (h : Fresh p d) (hi : i ≤ d) :
    Fresh p i := fun _ hx => h _ (history_mem_mono hi hx)

/-- Any high selection uses up all smaller multiples of every
prime in its controller. Its controller is odd since 2p remains fresh. -/
private lemma high {p d i : ℕ} (hp : p.Prime) (hf : Fresh p d)
    (hi : i < d) (hh : 2*p < b (i+2)) :
    ¬2 ∣ b i ∧ (b i).gcd (b (i+1)) = 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ b i →
      ∀ v, 0 < v → v ≤ 2*p → q ∣ v → v ∈ terms i := by
  obtain ⟨t,ht,hj,hx⟩ := twoBack i
  have fresh := hf.earlier hi.le
  unfold Fresh at fresh
  rw [ht] at fresh
  change 2*p < next (terms i) at hh
  rw [ht] at hh
  have hc : (b i).gcd (b (i+1)) = 1 := by
    by_contra hn
    have hg := Nat.gcd_pos_of_pos_left (b (i+1)) (by omega : 0 < b i)
    have hjp := (hp.coprime_iff_not_dvd.mpr (fresh (b (i+1)) (by simp))).symm
    have hnp : p ∉ b (i+1)::b i::t := fun h => fresh p h dvd_rfl
    have := candidate_le (i := b i) (j := b (i+1)) (t := t)
      ⟨hp.pos, hnp, Or.inr ⟨by omega,hjp⟩⟩
    omega
  have ha (q : ℕ) (hq : q.Prime) (hd : q ∣ b i) (v : ℕ) (hv : 0 < v)
      (hle : v ≤ 2*p) (hqv : q ∣ v) : v ∈ terms i := by
    rw [ht]
    exact smaller_used hq (by omega) hc hd hv (hle.trans_lt hh) hqv
  refine ⟨fun h => hf.earlier hi.le _ (ha 2 Nat.prime_two h _ (by have := hp.pos; omega)
    le_rfl (dvd_mul_right _ _)) (dvd_mul_left _ _),hc,ha⟩

private def odds (p : ℕ) := (Ioo 2 p).filter Nat.Prime

private lemma firstUnused {p d i j q : ℕ} (hp : p.Prime) (hf : Fresh p d)
    (hi : i < d) (hh : 2*p < b (i+2)) (hij : i < j)
    (hlo : b j ≤ 2*p) (hq : q.Prime) (hqi : q ∣ b i) (hqj : q ∣ b j) :
    False := by
  obtain ⟨_,hc,ha⟩ := high hp hf hi hh
  by_cases e : j = i+1
  · subst j
    have := overlap hq (by have := (twoBack i).choose_spec.2.2; omega) hqi hqj
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
  have := (twoBack (k+2)).choose_spec.2.2
  exact next_unused k (history_mem_mono (by omega : i ≤ k)
    (ha q hq hqi (b (k+2)) (by omega) hlo hqj))

/-- The two parity subsequences are counted together. Each high index
either follows a high odd value in its lane or uses a new small prime. -/
private lemma highCount {p d : ℕ} (hp : p.Prime) (hf : Fresh p d) :
    #(((range d).filter fun i => 2*p < b (i+2)).filter fun i => 2 ∣ b (i+2)) ≤
      #(odds p) := by
  let h := (range d).filter fun i => 2*p < b (i+2)
  let A (i : ℕ) := 2*p < b i
  let B (i : ℕ) := 2 ∣ b (i+2)
  have mem {i} (hi : i ∈ h) : i < d ∧ 2*p < b (i+2) :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have large : #(h.filter A) ≤ #(h.filter (fun i => ¬ B i)) := by
    have lb {i : ℕ} (hi : i ∈ h.filter A) : 2 ≤ i := by
      have hlarge : 2*p < b i := (mem_filter.mp hi).2
      have := hp.two_le
      by_contra hn
      interval_cases i <;> simp [b] at hlarge <;> omega
    apply card_le_card_of_injOn (fun i => i-2)
    · intro i hi
      have i2 := lb hi
      have e : i-2+2 = i := by omega
      obtain ⟨hlt,hh⟩ := mem (mem_filter.mp hi).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show i-2 < d by omega),?_⟩,?_⟩
      · rw [e]
        exact (mem_filter.mp hi).2
      · dsimp [B]
        rw [e]
        exact (high hp hf hlt hh).1
    · intro i hi j hj he
      have := lb hi
      have := lb hj
      change i-2 = j-2 at he
      omega
  have small : #(h.filter (fun i => ¬ A i)) ≤ #(odds p) := by
    have aux {i : ℕ} (hi : i ∈ h.filter (fun i => ¬ A i)) :
        i < d ∧ 2*p < b (i+2) ∧ b i ≤ 2*p ∧ (b i).minFac.Prime := by
      obtain ⟨hi,hlo⟩ := mem_filter.mp hi
      have := (twoBack i).choose_spec.2.2
      exact ⟨(mem hi).1,(mem hi).2,not_lt.mp hlo,Nat.minFac_prime (by omega)⟩
    apply card_le_card_of_injOn (fun i => (b i).minFac)
    · intro i hi
      obtain ⟨hlt,hh,_,hq⟩ := aux hi
      obtain ⟨t,he,_,_⟩ := twoBack i
      have hmem : b i ∈ terms d := history_mem_mono hlt.le (by rw [he]; simp)
      have hd := Nat.minFac_dvd (b i)
      have hne : (b i).minFac ≠ 2 := fun e => (high hp hf hlt hh).1 (e ▸ hd)
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lt_of_le_of_ne hq.two_le hne.symm,
        old_factor_lt hmem hp hq hf hd⟩,hq⟩
    · intro i hi j hj he
      obtain ⟨hit,hih,hil,hip⟩ := aux hi
      obtain ⟨hjt,hjh,hjl,hjp⟩ := aux hj
      change (b i).minFac = (b j).minFac at he
      rcases lt_trichotomy i j with hl|hl|hl
      · exact (firstUnused hp hf hit hih hl hjl hip (Nat.minFac_dvd _)
          (by rw [he]; exact Nat.minFac_dvd _)).elim
      · exact hl
      · exact (firstUnused hp hf hjt hjh hl hil hjp (Nat.minFac_dvd _)
          (by rw [← he]; exact Nat.minFac_dvd _)).elim
  have := card_filter_add_card_filter_not (s := h) A
  have := card_filter_add_card_filter_not (s := h) B
  change #(h.filter B) ≤ _
  omega


private lemma forcedCount {p d t : ℕ} (hp : p.Prime) (hp2 : 3 < p)
    (hf : Fresh p d) (ht : 3 ≤ t)
    (htp : ∀ v, 0 < v → v < t*p → t ∣ v → v ∈ terms d) :
    p-1 ≤ 6 * #(odds p) := by
  let s := Ioc (p/3) ((p-1)/2)
  let h := ((range d).filter fun i => 2*p < b (i+2)).filter fun i => 2 ∣ b (i+2)
  have he : s.image (fun j => t*(2*j)) ⊆ h.image (fun i => b (i+2)) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
    have hl : 2*p < t*(2*j) := by
      have := Nat.mul_le_mul_right (2*j) ht
      omega
    have hlt : t*(2*j) < t*p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hm := htp _ (by omega) hlt (dvd_mul_right t _)
    rcases initial_or_appended hm with hm|⟨i,hi,hx⟩
    · simp [terms] at hm
      omega
    · change b (i+2) = _ at hx
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,?_⟩,hx⟩
      · rwa [hx]
      · rw [hx]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hn := (card_le_card he).trans (card_image_le.trans (highCount hp hf))
  have hi : Function.Injective (fun j : ℕ => t*(2*j)) := by
    intro j k e
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) e)
  rw [card_image_of_injective _ hi] at hn
  unfold s at hn
  rw [Nat.card_Ioc] at hn
  have h3 : ¬3 ∣ p := fun h => hp2.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  omega

private lemma firstCovered {d p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hf : Fresh p d)
    (h : next (terms d) = r*p) : ∀ v, 0 < v → v < r*p → r ∣ v → v ∈ terms d := by
  obtain ⟨j,i,u,he,hj,hi,_⟩ := histories_proper d
  unfold Fresh at hf
  rw [he] at hf h ⊢
  obtain ⟨hc,hd,_⟩ := control_of_debut hi hr hp hf h
  intro v hv hl hdv
  exact smaller_used hr (by omega) hc hd hv (by rwa [h]) hdv

private lemma secondCovered {d p r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≠ s) (hsp : s < p) (hf : Fresh p d)
    (h : next (terms d) = r*p) (h' : next (terms (d+1)) = s*p) :
    ∀ v, 0 < v → v < s*p → s ∣ v → v ∈ terms d := by
  obtain ⟨j,i,u,he,hj,hi,_⟩ := histories_proper d
  unfold Fresh at hf
  rw [terms,h,he] at h'
  rw [he] at hf h ⊢
  obtain ⟨q,hq,_,_,hne,hd,_,hused⟩ := second_control hi hj hp hr hf h
  rw [h'] at hd hused
  have eq : q = s := by
    rcases hq.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hq hs).mp h
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).elim
  subst q
  intro v hv hl hdv
  rcases List.mem_cons.mp (hused v hv hl hdv) with rfl|hm
  · rcases hs.dvd_mul.mp hdv with h|h
    · exact (hrs ((Nat.prime_dvd_prime_iff_eq hs hr).mp h).symm).elim
    · exact (hsp.ne ((Nat.prime_dvd_prime_iff_eq hs hp).mp h)).elim
  · exact hm


section Sieve

/-- Count integers left after removing the multiples of a short list of primes. -/
private def sift : List ℕ → ℕ → ℕ
  | [], n => n
  | q :: qs, n => sift qs n - sift qs (n/q)

private def Good (qs : List ℕ) := qs.Nodup ∧ ∀ q ∈ qs, Nat.Prime q

private lemma Good.tail {q : ℕ} {qs : List ℕ} (h : Good (q::qs)) : Good qs :=
  ⟨(List.nodup_cons.mp h.1).2,fun r hr => h.2 _ (List.mem_cons_of_mem _ hr)⟩

private noncomputable def survivors (qs : List ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun x => ∀ r ∈ qs, ¬r ∣ x)

private lemma survivor {qs : List ℕ} {n x : ℕ} :
    x ∈ survivors qs n ↔ (1 ≤ x ∧ x ≤ n) ∧ ∀ r ∈ qs, ¬r ∣ x := by
  classical
  simp only [survivors,mem_filter,mem_Icc]

private lemma sift_count {qs : List ℕ} (hg : Good qs) (n : ℕ) :
    sift qs n = #(survivors qs n) := by
  classical
  induction qs generalizing n with
  | nil => simp [sift,survivors,Nat.card_Icc]
  | cons q qs ih =>
    have hp := hg.2 q (by simp)
    have hq := hp.pos
    have mul (x : ℕ) (hx : x ∈ survivors qs (n/q)) :
        q*x ∈ survivors qs n ∧ q ∣ q*x := by
      obtain ⟨⟨hx0,hx1⟩,hxl⟩ := survivor.mp hx
      refine ⟨survivor.mpr ⟨⟨Nat.mul_pos hq hx0,?_⟩,?_⟩,dvd_mul_right _ _⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hq).mp hx1
      · intro r hr hd
        have hpr := hg.tail.2 _ hr
        rcases hpr.dvd_mul.mp hd with h|h
        · exact (List.nodup_cons.mp hg.1).1 ((Nat.prime_dvd_prime_iff_eq hpr hp).mp h ▸ hr)
        · exact hxl _ hr h
    have a : (survivors qs (n/q)).image (q*·) = (survivors qs n).filter (q ∣ ·) := by
      ext z
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr (mul x hx)
      · intro h
        obtain ⟨hz,x,rfl⟩ := mem_filter.mp h
        obtain ⟨⟨hx0,hx1⟩,hxl⟩ := survivor.mp hz
        refine mem_image.mpr ⟨x,survivor.mpr ⟨⟨?_,?_⟩,?_⟩,rfl⟩
        · by_contra! hh
          have : x = 0 := by omega
          simp [this] at hx0
        · exact (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])
        · exact fun r hr hd => hxl _ hr (dvd_mul_of_dvd_right hd _)
    have b : survivors (q::qs) n = (survivors qs n).filter (fun x => ¬q ∣ x) := by
      ext x
      simp only [survivor,mem_filter,List.forall_mem_cons]
      tauto
    have ha := congrArg Finset.card a
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h)] at ha
    rw [sift,ih hg.tail,ih hg.tail,ha,b]
    have := card_filter_add_card_filter_not (s := survivors qs n) (q ∣ ·)
    omega

private lemma sift_mono {qs : List ℕ} (hg : Good qs) {n m : ℕ} (h : n ≤ m) :
    sift qs n ≤ sift qs m := by
  rw [sift_count hg,sift_count hg]
  apply card_le_card
  intro x hx
  obtain ⟨⟨a,b⟩,c⟩ := survivor.mp hx
  exact survivor.mpr ⟨⟨a,b.trans h⟩,c⟩


private lemma sift_period {qs : List ℕ} (hg : Good qs) {D : ℕ} (hd : qs.prod ∣ D)
    (n : ℕ) : sift qs (n+D) = sift qs n + sift qs D := by
  induction qs generalizing D n with
  | nil => simp [sift]
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    have hq := (hg.2 q (by simp)).pos
    have dq : q ∣ D := dvd_of_mul_right_dvd hd
    have dd : qs.prod ∣ D/q := by
      obtain ⟨k,rfl⟩ := hd
      rw [mul_assoc,Nat.mul_div_cancel_left _ hq]
      exact dvd_mul_right _ _
    rw [sift,Nat.add_div_of_dvd_left dq,ih hg.tail (dvd_of_mul_left_dvd hd),
      ih hg.tail dd,sift,sift]
    have := sift_mono hg.tail (Nat.div_le_self n q)
    have := sift_mono hg.tail (Nat.div_le_self D q)
    omega

private def wheel : List ℕ := [7,5,3,2]
private def primes : List ℕ := [31,29,23,19,17,13,11,7,5,3,2]

private lemma goodWheel : Good wheel := by unfold Good wheel; decide
private lemma goodPrimes : Good primes := by unfold Good primes; decide

set_option maxHeartbeats 1500000 in
private lemma wheelBounds (n : ℕ) :
    8*n ≤ 35*sift wheel n + 53 ∧ 35*sift wheel n ≤ 8*n + 53 := by
  have check : ∀ r : Fin 210,
      8*r.val ≤ 35*sift wheel r.val + 53 ∧ 35*sift wheel r.val ≤ 8*r.val + 53 := by
    decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 210
    · exact check ⟨n,hn⟩
    have h := ih (n-210) (by omega)
    have hp := sift_period goodWheel (D := 210) (by decide) (n-210)
    rw [Nat.sub_add_cancel (by omega),show sift wheel 210 = 48 by decide] at hp
    omega

private def Bound (qs : List ℕ) (r e : ℚ) : Prop :=
  ∀ n : ℕ, |(sift qs n : ℚ) - r*n| ≤ e

private lemma wheelEstimate : Bound wheel (8/35) (8/5) := by
  intro n
  obtain ⟨a,b⟩ := wheelBounds n
  have ha : 8*(n:ℚ) ≤ 35*sift wheel n + 53 := by exact_mod_cast a
  have hb : 35*(sift wheel n:ℚ) ≤ 8*n + 53 := by exact_mod_cast b
  rw [abs_le]
  constructor <;> linarith

private lemma sift_extend {qs : List ℕ} {r e : ℚ} (h : Bound qs r e) (q : ℕ)
    (hg : Good qs) (hq : 0 < q) (hl : 0 ≤ r) (hu : r ≤ 1/4) :
    Bound (q::qs) (r*(1-1/q)) (2*e+1/4) := by
  intro n
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have h1 : (↑(n/q) : ℚ) ≤ (n:ℚ)/q := by
    rw [le_div_iff₀ hq']
    exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : (n:ℚ)/q ≤ (↑(n/q) : ℚ)+1 := by
    rw [div_le_iff₀ hq']
    have hh := Nat.mod_add_div n q
    have hr := Nat.mod_lt n hq
    have hs : n ≤ (n/q+1)*q := by rw [add_mul,one_mul,mul_comm (n/q) q]; omega
    exact_mod_cast hs
  have ha := abs_le.mp (h n)
  have hb := abs_le.mp (h (n/q))
  rw [sift,Nat.cast_sub (sift_mono hg (Nat.div_le_self n q)),abs_le]
  have hid : r*(1-1/(q:ℚ))*n = r*n - r*((n:ℚ)/q) := by ring
  rw [hid]
  have := mul_le_mul_of_nonneg_left h1 hl
  have := mul_le_mul_of_nonneg_left h2 hl
  constructor <;> linarith


private lemma sieveEstimate (n : ℕ) :
    (sift primes n:ℚ) ≤ 13271040/86822723*(n:ℚ) + 256 := by
  have hg := goodPrimes
  have h1 := sift_extend wheelEstimate 11 hg.tail.tail.tail.tail.tail.tail.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h1
  have h2 := sift_extend h1 13 hg.tail.tail.tail.tail.tail.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h2
  have h3 := sift_extend h2 17 hg.tail.tail.tail.tail.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h3
  have h4 := sift_extend h3 19 hg.tail.tail.tail.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h4
  have h5 := sift_extend h4 23 hg.tail.tail.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h5
  have h6 := sift_extend h5 29 hg.tail.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h6
  have h7 := sift_extend h6 31 hg.tail (by decide)
    (by norm_num) (by norm_num)
  norm_num at h7
  have hb := (le_abs_self _).trans (h7 n)
  change (sift (31::29::23::19::17::13::11::wheel) n:ℚ) ≤ _
  linarith

private lemma odds_bound {p : ℕ} (hp : p.Prime) (hl : 31 < p) :
    #(odds p) ≤ sift primes p + 8 := by
  classical
  let small : Finset ℕ := {31,29,23,19,17,13,11,7,5,3}
  have sub : insert 1 (insert p (odds p)) ⊆ survivors primes p ∪ small := by
    intro x hx
    by_cases h : x = 1
    · subst x
      apply mem_union_left
      refine survivor.mpr ⟨⟨by decide,by omega⟩,?_⟩
      intro q hq h
      exact (goodPrimes.2 _ hq).ne_one (Nat.eq_one_of_dvd_one h)
    have hc : (2 < x ∧ x ≤ p) ∧ x.Prime := by
      rcases (mem_insert.mp ((mem_insert.mp hx).resolve_left h)) with rfl|hx
      · exact ⟨⟨by omega,le_rfl⟩,hp⟩
      · obtain ⟨hx,hp⟩ := mem_filter.mp hx
        obtain ⟨ha,hb⟩ := mem_Ioo.mp hx
        exact ⟨⟨ha,hb.le⟩,hp⟩
    by_cases hs : x ∈ small
    · exact mem_union_right _ hs
    apply mem_union_left
    refine survivor.mpr ⟨⟨by have := hc.1.1; omega,hc.1.2⟩,?_⟩
    intro q hq hd
    have e := (Nat.prime_dvd_prime_iff_eq (goodPrimes.2 _ hq) hc.2).mp hd
    subst q
    have hne := (show 2 ≠ x from hc.1.1.ne).symm
    simp [primes, hne] at hq
    exact hs (by simpa [small] using hq)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have h1 : 1 ∉ insert p (odds p) := by simp [odds,show 1 ≠ p by omega]
  have h2 : p ∉ odds p := by simp [odds]
  rw [card_insert_of_notMem h1,card_insert_of_notMem h2,← sift_count goodPrimes,
      show #small = 10 by decide] at hc
  omega

private lemma sift_large {n : ℕ} (hl : 20000 ≤ n) :
    6 * (sift primes n + 8) < n - 1 := by
  have hn : (20000:ℚ) ≤ n := by exact_mod_cast hl
  have hb : (6:ℚ) * (sift primes n + 8) + 1 < n := by linarith [sieveEstimate n]
  have : 6 * (sift primes n + 8) + 1 < n := by exact_mod_cast hb
  omega


/-- Between two consecutive cutoffs use monotonicity of the sieve count. -/
private def checkCuts : List ℕ → ℕ → Bool
  | [],lo => decide (20000 ≤ lo)
  | hi::tail,lo => decide (6*(sift primes hi + 8) < lo-1) && checkCuts tail (hi+1)

private lemma cuts_sound (l : List ℕ) {lo : ℕ} (h : checkCuts l lo = true)
    (n : ℕ) (hn : lo ≤ n) : 6 * (sift primes n + 8) < n - 1 := by
  induction l generalizing lo with
  | nil =>
    simp [checkCuts] at h
    exact sift_large (h.trans hn)
  | cons hi tail ih =>
    rw [checkCuts,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hh : n ≤ hi
    · have := sift_mono goodPrimes hh
      omega
    · exact ih h.2 (by omega)

set_option maxHeartbeats 4500000 in
private lemma few_primes {p : ℕ} (hp : p.Prime) (hl : 1070 ≤ p) :
    6 * #(odds p) < p-1 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 6 (odds_bound hp (by omega))) ?_
  exact cuts_sound
    [1086,1092,1096,1102,1108,1116,1122,1128,1150,1180,1216,
      1258,1300,1366,1446,1522,1606,1698,1800,1930,2082,2256,
      2440,2670,2896,3168,3468,3792,4152,4546,4986,5470,5988,
      6552,7170,7848,8608,9408,10266,11212,12246,13338,14560,15870,
      17286,18832,20512]
    (by decide +kernel) p hl

end Sieve


section Prefix

/-- The state remembers the two latest terms, the occupied bits, and a
lower bound on the next missing positive integer. -/
private structure State where
  x : ℕ
  j : ℕ
  bits : ℕ
  lo : ℕ
  deriving DecidableEq

private def Compatible (s : State) (y : ℕ) :=
  s.x.gcd s.j = 1 ∧ 1 < s.x.gcd y ∨
  1 < s.x.gcd s.j ∧ s.j.gcd y = 1

private instance decCompat (s : State) (y : ℕ) : Decidable (Compatible s y) := by
  unfold Compatible
  infer_instance

private def allFrom (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && allFrom f start n

private lemma allFrom_sound {f : ℕ → Bool} {a n : ℕ} (h : allFrom f a n = true)
    {x : ℕ} (ha : a ≤ x) (hb : x < a + n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allFrom,Bool.and_eq_true] at h
    rcases (show x ≤ a+n by omega).eq_or_lt with he|hl
    · exact he.symm ▸ h.1
    · exact ih h.2 hl

private def advance (s : State) (y m : ℕ) : State :=
  ⟨s.j,y,s.bits ||| (2^y),m⟩

private def fast (s : State) (y : ℕ) : Bool :=
  decide (y = 2*s.x) && decide (s.x.gcd s.j = 1) && decide s.x.Prime

private def clear (s : State) (y : ℕ) : Bool :=
  fast s y || allFrom (fun w => s.bits.testBit w || !decide (Compatible s w)) s.lo (y-s.lo)

private def step (s : State) (y m : ℕ) : Bool :=
  decide (0 < y) && !s.bits.testBit y && decide (Compatible s y) && clear s y &&
  decide (y < 2*s.lo ∨ y < 3*s.lo ∧ y = 2*s.x) &&
  allFrom (advance s y m).bits.testBit s.lo (m-s.lo)

private structure Valid (s : State) (n : ℕ) : Prop where
  hist : ∃ t, terms n = s.j::s.x::t
  bits : ∀ v, s.bits.testBit v = true ↔ v ∈ terms n
  filled : ∀ v, 0 < v → v < s.lo → v ∈ terms n
  early : ∀ i, i < n → ∀ p r, 0 < p → 2 ≤ r → next (terms i) = r*p → p ∈ terms i

private lemma fastest {s : State} {y w : ℕ} (h : fast s y = true)
    (hc : Compatible s w) (hw : 0 < w) (hl : w < y) : w = s.x := by
  simp only [fast,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hc'⟩,hp⟩ := h
  have hd : s.x ∣ w := by
    by_contra hn
    have := (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one
    unfold Compatible at hc
    omega
  obtain ⟨k,hk⟩ := hd
  have kl : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    simp [hk,this] at hw
  have ku : k < 2 := by
    rw [hk,he,mul_comm 2] at hl
    exact (Nat.mul_lt_mul_left hp.pos).mp hl
  rw [hk,show k = 1 by omega,mul_one]

private lemma noSmaller {s : State} {n y : ℕ} (hs : Valid s n) (h : clear s y = true)
    {w : ℕ} (hw : 0 < w) (hl : w < y) (hc : Compatible s w) : w ∈ terms n := by
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · obtain ⟨t,ht⟩ := hs.hist
    rw [fastest h hc hw hl,ht]
    simp
  by_cases hm : w < s.lo
  · exact hs.filled w hw hm
  have ha := allFrom_sound h (x := w) (by omega) (by omega)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at ha
  exact (hs.bits w).mp (ha.resolve_right (fun e => e hc))


private lemma exact_next {s : State} {n y : ℕ} (hs : Valid s n)
    (hy : 0 < y) (hu : s.bits.testBit y = false) (hc : Compatible s y)
    (h : clear s y = true) : next (terms n) = y := by
  obtain ⟨t,ht⟩ := hs.hist
  obtain ⟨j,x,u,hist,hj,hx,_⟩ := histories_proper n
  rw [ht] at hist
  obtain ⟨hj',hx',rfl⟩ := by simpa only [List.cons.injEq] using hist
  subst j
  subst x
  have hn : y ∉ terms n := fun h => Bool.false_ne_true (hu.symm.trans ((hs.bits _).mpr h))
  rw [ht] at hn ⊢
  apply Nat.le_antisymm (candidate_le ⟨hy,hn,hc⟩)
  by_contra! hlt
  have hv := next_valid (t := t) hj hx
  have hm := noSmaller hs h hv.1 hlt hv.2.2
  rw [ht] at hm
  exact hv.2.1 hm

private lemma step_valid {s : State} {n y m : ℕ} (hs : Valid s n)
    (h : step s y m = true) : Valid (advance s y m) (n+1) := by
  simp only [step,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hy,hu⟩,hc⟩,ha⟩,hd⟩,hfill⟩ := h
  have he := exact_next hs hy hu hc ha
  have hn : terms (n+1) = y :: terms n := by rw [terms,he]
  obtain ⟨t,ht⟩ := hs.hist
  have bits (v : ℕ) : (advance s y m).bits.testBit v = true ↔ v ∈ terms (n+1) := by
    simp only [advance,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,hs.bits,hn,List.mem_cons]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)
  refine ⟨⟨s.x::t,by rw [hn,ht];rfl⟩,bits,?_,?_⟩
  · intro v hv hl
    change v < m at hl
    by_cases hlt : v < s.lo
    · exact history_mem_mono (Nat.le_succ _) (hs.filled _ hv hlt)
    · exact (bits _).mp (allFrom_sound hfill (by omega) (by omega))
  · intro i hi p r hp hr hprod
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hlt
    · rw [he] at hprod
      have h2 := Nat.mul_le_mul_right p hr
      by_cases hl : p < s.lo
      · exact hs.filled p hp hl
      have r2 : r = 2 := by
        by_contra hne
        have := Nat.mul_le_mul_right p (show 3 ≤ r by omega)
        omega
      rw [r2] at hprod
      have hpx : p = s.x := by omega
      rw [ht,hpx]
      simp
    · exact hs.early _ hlt _ _ hp hr hprod

private def start : State := ⟨2,3,14,4⟩

private lemma startValid : Valid start 0 := by
  refine ⟨⟨[1],rfl⟩,?_,?_,?_⟩
  · intro v
    have hh : (14:ℕ) = (2^3 ||| 2^2 ||| 2^1) := by decide
    change (14:ℕ).testBit v = true ↔ v ∈ [3,2,1]
    rw [hh,Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow,
      Nat.testBit_two_pow,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro v hv hl
    change v < 4 at hl
    simp [terms]
    omega
  · intro i hi
    omega


private def Cert : List (ℕ × ℕ) → State → State → Bool
  | [], s, t => decide (s = t)
  | (y,m)::tail, s, t => step s y m && Cert tail (advance s y m) t

private def Reached (t : State) : Prop := ∃ n, Valid t n

private lemma walk {s t : State} (h : Reached s) (l : List (ℕ × ℕ))
    (ok : Cert l s t = true) : Reached t := by
  induction l generalizing s with
  | nil =>
    simp [Cert] at ok
    exact ok ▸ h
  | cons pair tail ih =>
    obtain ⟨y,m⟩ := pair
    rw [Cert,Bool.and_eq_true] at ok
    obtain ⟨n,hs⟩ := h
    exact ih ⟨n+1,step_valid hs ok.1⟩ ok.2

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2200 in
private lemma checkedPrefix : ∃ t, Reached t ∧ t.lo = 1071 := by
  have u0 : Reached start := ⟨0,startValid⟩
  have u1 : Reached ⟨25,35,76825690636286,29⟩ :=
    walk u0
      [(4,5),(6,5),(5,7),(8,7),(10,7),(7,9),(12,9),
       (14,9),(9,11),(16,11),(15,11),(18,11),(11,13),(20,13),
       (22,13),(13,17),(24,17),(26,17),(17,19),(28,19),(34,19),
       (19,21),(30,21),(38,21),(21,23),(32,23),(27,23),(36,23),
       (23,25),(33,25),(46,25),(39,25),(40,25),(42,25),(25,29),
       (35,29)] (by decide +kernel)
  have u2 : Reached ⟨61,72,332388148473916394353419571007848446,67⟩ :=
    walk u1
      [(29,31),(45,31),(58,31),(48,31),(31,37),(44,37),(62,37),
       (37,41),(50,41),(74,41),(41,43),(52,43),(82,43),(43,47),
       (54,47),(86,47),(47,49),(56,49),(94,49),(49,51),(60,51),
       (63,51),(53,51),(51,55),(106,55),(57,55),(64,55),(66,55),
       (59,55),(55,61),(118,61),(65,61),(68,61),(70,61),(61,67),
       (72,67)] (by decide +kernel)
  have u3 : Reached ⟨104,97,383217786791470675916647431988779863292037566444863486,101⟩ :=
    walk u2
      [(122,67),(67,69),(76,69),(134,69),(69,71),(78,71),(71,73),
       (75,73),(142,73),(80,73),(73,77),(84,77),(146,77),(77,79),
       (88,79),(79,81),(90,81),(158,81),(81,83),(92,83),(87,83),
       (96,83),(83,85),(93,85),(166,85),(99,85),(98,85),(102,85),
       (89,85),(85,91),(178,91),(95,91),(100,91),(91,97),(104,97),
       (97,101)] (by decide +kernel)
  have u4 : Reached ⟨154,129,108287473205089726992829311914864110104788128022485305734472916795390,127⟩ :=
    walk u3
      [(108,101),(194,101),(101,103),(110,103),(202,103),(103,105),(112,105),
       (206,105),(105,107),(114,107),(107,109),(111,109),(214,109),(117,109),
       (116,109),(120,109),(109,113),(115,113),(218,113),(125,113),(124,113),
       (130,113),(113,119),(126,119),(226,119),(119,121),(128,121),(133,121),
       (132,121),(140,121),(121,123),(135,123),(143,123),(123,127),(154,127),
       (129,127)] (by decide +kernel)
  have u5 : Reached ⟨163,165,33383454839679670467428047943391002886377287767455594416359749086551841051145178835231610765310,167⟩ :=
    walk u4
      [(136,127),(138,127),(127,131),(141,131),(254,131),(144,131),(131,137),
       (147,137),(262,137),(150,137),(137,139),(145,139),(274,139),(155,139),
       (148,139),(160,139),(139,149),(152,149),(278,149),(149,151),(156,151),
       (298,151),(151,153),(162,153),(302,153),(153,157),(164,157),(159,157),
       (168,157),(157,161),(161,163),(314,163),(175,163),(170,163),(163,165),
       (165,167)] (by decide +kernel)
  have u6 : Reached ⟨386,197,167458536316125892237224668707347286236012089804665338527229382988775379451605750460470273333498081309755264588578814,199⟩ :=
    walk u5
      [(326,167),(171,167),(172,167),(174,167),(167,169),(176,169),(334,169),
       (169,173),(180,173),(182,173),(173,177),(184,177),(346,177),(177,179),
       (186,179),(179,181),(183,181),(358,181),(189,181),(188,181),(192,181),
       (181,185),(190,185),(362,185),(185,187),(196,187),(195,187),(198,187),
       (191,187),(187,193),(382,193),(204,193),(193,197),(200,197),(386,197),
       (197,199)] (by decide +kernel)
  have u7 : Reached ⟨454,245,46699388046823484396531070105183691758621132872716144103836642162805383521077200614707821222961723257004266393111894037158125585687379966,229⟩ :=
    walk u6
      [(208,199),(394,199),(199,201),(210,201),(398,201),(201,203),(212,203),
       (207,203),(216,203),(203,205),(213,205),(217,205),(219,205),(224,205),
       (222,205),(205,209),(220,209),(211,209),(209,215),(422,215),(228,215),
       (215,221),(225,221),(221,223),(230,223),(234,223),(223,227),(231,227),
       (446,227),(237,227),(232,227),(240,227),(227,229),(235,229),(454,229),
       (245,229)] (by decide +kernel)
  have u8 : Reached ⟨265,273,53644325295469595632011903208080139614126231025546276414089048564346290014463278249011891165247253195334189930599175649277609160426580117397733990230654974,263⟩ :=
    walk u7
      [(236,229),(238,229),(229,233),(242,233),(458,233),(233,239),(244,239),
       (466,239),(239,241),(246,241),(478,241),(241,243),(248,243),(482,243),
       (243,247),(250,247),(249,247),(252,247),(247,251),(255,251),(260,251),
       (251,253),(256,253),(502,253),(253,257),(258,257),(264,257),(257,259),
       (261,259),(514,259),(267,259),(266,259),(270,259),(259,263),(265,263),
       (273,263)] (by decide +kernel)
  have u9 : Reached ⟨300,299,253266587796887390157231733895781056432179755062993626521394863066697260598853352176312954060087857439142036320434639438842956027588853195343773267543199698879212042227246170110,297⟩ :=
    walk u8
      [(275,263),(276,263),(280,263),(263,268),(268,269),(526,269),(269,271),
       (272,271),(538,271),(271,277),(282,277),(542,277),(277,279),(284,279),
       (554,279),(279,281),(286,281),(285,281),(288,281),(281,283),(290,283),
       (562,283),(283,287),(292,287),(566,287),(287,289),(294,289),(289,291),
       (291,293),(306,293),(293,295),(296,295),(586,295),(295,297),(300,297),
       (299,297)] (by decide +kernel)
  have u10 : Reached ⟨328,339,71584076241736671116972362741736939862840603218522799650150905168501749539596159957433939311915331682416028946855166441063284722064470307542198161123948687323478199324647687595888858764410878,329⟩ :=
    walk u9
      [(297,301),(312,301),(301,303),(303,304),(308,304),(309,304),(304,305),
       (315,305),(310,305),(307,305),(305,311),(614,311),(320,311),(311,313),
       (316,313),(622,313),(313,317),(318,317),(626,317),(317,319),(322,319),
       (634,319),(319,321),(324,321),(330,321),(323,321),(321,325),(340,325),
       (327,325),(325,328),(333,328),(335,328),(336,328),(345,328),(328,329),
       (339,329)] (by decide +kernel)
  have u11 : Reached ⟨361,372,1379251111696873170642591857416481718841434459508858698867311381825357862585546459238641313316651378470167051571033233592330005449209452034565588164856462360289091236865740423417875884502375291199221133613413573853182,367⟩ :=
    walk u10
      [(332,329),(342,329),(329,331),(338,331),(343,331),(344,331),(350,331),
       (331,337),(348,337),(662,337),(337,341),(352,341),(674,341),(341,347),
       (354,347),(363,347),(347,349),(351,349),(694,349),(357,349),(356,349),
       (360,349),(349,353),(355,353),(698,353),(365,353),(364,353),(370,353),
       (353,359),(366,359),(706,359),(359,361),(368,361),(718,361),(361,367),
       (372,367)] (by decide +kernel)
  have u12 : Reached ⟨406,408,1590168172540190166659144980899889080175504509897825216584032044733639998715539002375362698458393430542663128699368008790434284130986251421361893856917231304039502892197890686460385099810832272522544650594422840578453395392408353505278,395⟩ :=
    walk u11
      [(380,367),(367,369),(374,369),(734,369),(369,371),(376,371),(375,371),
       (378,371),(373,371),(371,377),(746,377),(385,377),(384,377),(390,377),
       (379,377),(377,381),(758,381),(403,381),(388,381),(416,381),(381,383),
       (392,383),(387,383),(396,383),(383,389),(393,389),(766,389),(399,389),
       (400,389),(402,389),(389,391),(404,391),(778,391),(391,395),(406,395),
       (408,395)] (by decide +kernel)
  have u13 : Reached ⟨842,431,31159129211307509530311357081586434176244916225778744097527280403635461884255134402599762465634260791296858672202048186511839564810418107413805465412835592966692222607248802958247363805581835337181210826037110100708114925383656523935596612189159407222782,433⟩ :=
    walk u12
      [(395,397),(405,397),(397,401),(410,401),(794,401),(401,407),(412,407),
       (802,407),(407,409),(414,409),(418,409),(409,411),(420,411),(818,411),
       (411,413),(424,413),(417,413),(426,413),(413,415),(423,415),(427,415),
       (429,415),(434,415),(432,415),(415,419),(428,419),(425,419),(430,419),
       (419,421),(435,421),(838,421),(438,421),(421,431),(436,431),(842,431),
       (431,433)] (by decide +kernel)
  have u14 : Reached ⟨914,474,138491355266080807529757108176525150017263438954721730854227666498708929463970935482287445159042222754147834967034870401899554260716430164482104927128564335043361462345251806918816745029930466552005578269651448546142544451030703260280833777720780853306375447361168194242871294,461⟩ :=
    walk u13
      [(440,433),(862,433),(433,437),(442,437),(866,437),(437,439),(444,439),
       (456,439),(439,441),(441,443),(878,443),(447,443),(448,443),(450,443),
       (443,445),(445,449),(886,449),(455,449),(452,449),(460,449),(449,451),
       (462,451),(898,451),(451,453),(464,453),(473,453),(468,453),(484,453),
       (453,457),(470,457),(459,457),(465,457),(457,461),(471,461),(914,461),
       (474,461)] (by decide +kernel)
  have u15 : Reached ⟨504,499,41034479200362487996993432269912422706720801724792815030892841635950106067429136803022503220620446398817190252376234785638563405946874695030521518509357276659158885939499109342353945427948292211798523379382640436039916909361496254087124225454738666400228428724374654743173721114718104310446555134,501⟩ :=
    walk u14
      [(461,463),(472,463),(922,463),(463,467),(476,467),(926,467),(467,469),
       (480,469),(934,469),(469,475),(486,475),(483,475),(475,477),(477,479),
       (485,479),(489,479),(490,479),(492,479),(479,481),(488,481),(958,481),
       (481,487),(494,487),(487,491),(496,491),(974,491),(491,493),(498,493),
       (982,493),(493,495),(500,495),(510,495),(497,495),(495,499),(504,499),
       (499,501)] (by decide +kernel)
  have u16 : Reached ⟨552,533,801132600356673767780364927669247981307102256896635579040458565280135910373067007798082854821189394010278027399194316535109037710283476992684885390763850947504314573724991119022411332805278776679550920583724376831355050810236103590381652586994734671177639820267937901195707816723466835762922322237585268084603617278,531⟩ :=
    walk u15
      [(501,503),(998,503),(507,503),(506,503),(513,503),(508,503),(516,503),
       (503,505),(512,505),(1006,505),(505,509),(518,509),(515,509),(511,509),
       (520,509),(525,509),(509,517),(519,517),(1018,517),(522,517),(517,521),
       (524,521),(528,521),(521,523),(530,523),(1042,523),(523,527),(532,527),
       (1046,527),(527,529),(534,529),(544,529),(529,531),(536,531),(552,531),
       (533,531)] (by decide +kernel)
  have u17 : Reached ⟨576,575,911761256417038253945142365718184912282869438770002189078583218016337925265959729841791746329843106458422456189577092609894217010367774468542800682053574899276142240744223986521737780505187565784864337266130273989244347317764002814487235544508711981934294761125245783190548962175853644901623537688949428511273338310446625046255882750394366,569⟩ :=
    walk u16
      [(531,535),(546,535),(535,537),(537,539),(540,539),(539,541),(543,541),
       (550,541),(549,541),(545,541),(555,541),(541,547),(558,547),(1082,547),
       (547,548),(548,551),(1094,551),(551,553),(556,553),(570,553),(553,557),
       (560,557),(557,559),(564,559),(1114,559),(559,561),(568,561),(572,561),
       (563,561),(561,565),(1126,565),(567,565),(574,565),(565,569),(576,569),
       (575,569)] (by decide +kernel)
  have u18 : Reached ⟨604,1198,4305671053256028219207673358777085406239961172241991786972125272676531946769247108871881265654388738958972956284400427824005330717084108556251355791040848292426535212427157516742886201453661110016977759014635874922995920652091209031822119275012464070339614349725574529530375465932466842659821383622290216994033786513635730807148698282154578810559983311302688766,601⟩ :=
    walk u17
      [(573,569),(580,569),(579,569),(578,569),(582,569),(569,571),(584,571),
       (1138,571),(571,577),(588,577),(1142,577),(577,581),(590,581),(1154,581),
       (581,583),(592,583),(595,583),(594,583),(585,583),(583,587),(591,587),
       (605,587),(597,587),(600,587),(587,589),(596,589),(1174,589),(589,593),
       (598,593),(608,593),(593,599),(602,599),(1186,599),(599,601),(604,601),
       (1198,601)] (by decide +kernel)
  have u19 : Reached ⟨638,635,5029946613114549081593462783873795429288651211018260108408763715446223666260624500752306432569026807418061883959270716856972984602408293012303647860875811275393593769629700496577139327970654093361453748248315819922367392265475599206245203316818016398160283134566198147004627752485084737279662039201877059940183617335311194268968986425822123388755781310534813812713311961086,629⟩ :=
    walk u18
      [(601,603),(606,603),(1202,603),(603,607),(610,607),(609,607),(612,607),
       (607,611),(615,611),(1214,611),(618,611),(611,613),(616,613),(624,613),
       (613,617),(620,617),(1226,617),(617,619),(628,619),(1234,619),(619,621),
       (630,621),(1238,621),(621,623),(632,623),(627,623),(636,623),(623,625),
       (633,625),(637,625),(639,625),(644,625),(642,625),(625,629),(638,629),
       (635,629)] (by decide +kernel)
  have u20 : Reached ⟨661,676,5723218506043791690313125166970732817616976377002506308808642505284962804144416190436493281327901506162506221954941846920307554515832452100204287295648401172131984570671036428346419332625830762518442903549401774991928982241292435761826491585411774616334018014439641191932420168817319869900847179063414575146521022367067921646490930238267822059410163615511207990622378586610346495377167660877873150,667⟩ :=
    walk u19
      [(640,629),(629,631),(645,631),(646,631),(648,631),(631,641),(650,641),
       (1262,641),(641,643),(652,643),(1282,643),(643,647),(654,647),(1286,647),
       (647,649),(656,649),(1294,649),(649,651),(658,651),(660,651),(653,651),
       (651,655),(1306,655),(657,655),(664,655),(663,655),(666,655),(655,659),
       (668,659),(665,659),(670,659),(659,661),(672,661),(1318,661),(661,667),
       (676,667)] (by decide +kernel)
  have u21 : Reached ⟨697,708,105550582893843551252159671768490747551916772048873815324390245861169107748389523678554973781066186970413148042668460442905517295368594851382308451196664301233987318113681118786144079844739704963466156581586124571580519270525739673029275305109454813428326225358786611841571739607221148898668814179003434531479484686223696333271338372109751520236469818636315652329610326207279144998285669083784707435383303073028898814,701⟩ :=
    walk u20
      [(1322,667),(667,669),(678,669),(690,669),(671,669),(669,673),(682,673),
       (675,673),(680,673),(673,677),(684,677),(1346,677),(677,679),(686,679),
       (1354,679),(679,681),(688,681),(693,681),(692,681),(681,683),(696,683),
       (683,685),(687,685),(1366,685),(699,685),(700,685),(702,685),(685,689),
       (689,691),(695,691),(715,691),(691,697),(704,697),(1382,697),(697,701),
       (708,701)] (by decide +kernel)
  have u22 : Reached ⟨742,748,498448533048403868684015428739228787134910618522909700924531812309642319448931770387818419547591571426908002871698905360125513332489574613921584825324242694684818518024702314916349050763883445368052353333239917633233390945043417807859107322085747672126230904161720096494034507637830553637030217512363834017713536575653468213110595095122836898009427370475739692255936596003051479107907691318814186902492210344658936536679103986423576920062,733⟩ :=
    walk u21
      [(714,701),(701,703),(705,703),(1402,703),(710,703),(703,707),(712,707),
       (722,707),(707,709),(716,709),(721,709),(720,709),(728,709),(709,711),
       (724,711),(1418,711),(711,713),(726,713),(713,717),(717,719),(736,719),
       (723,719),(730,719),(729,719),(725,719),(732,719),(735,719),(719,727),
       (738,727),(1438,727),(727,731),(740,731),(1454,731),(731,733),(742,733),
       (748,733)] (by decide +kernel)
  have u23 : Reached ⟨769,771,147688599153256875457867124320529003003985595803179705776010141914851506746036294460024095583136984218686115223084732256922948836174955142514172135189831414238621171482114261847278519612910679147517051065596120339572278769395577937469141435512428364117939848114538619015135767429635246069632502165178794758393616600313111136547341471424572346096575449496066296106139215554284521793887348331192804889975978293794518909336634743319369214769384659023254066823166,772⟩ :=
    walk u22
      [(733,737),(737,739),(1466,739),(759,739),(744,739),(739,741),(741,743),
       (1478,743),(747,743),(750,743),(743,745),(745,749),(1486,749),(755,749),
       (752,749),(760,749),(749,751),(754,751),(756,751),(751,753),(753,757),
       (1502,757),(762,757),(757,761),(764,761),(1514,761),(761,763),(768,763),
       (1522,763),(763,765),(770,765),(767,765),(765,769),(780,769),(769,771),
       (771,772)] (by decide +kernel)
  have u24 : Reached ⟨1594,799,694725919996231918155481603311092655190040561735659003066579347417644137676245202340498862311266390465146936410623583500105666389077733803766268743371423695156984594485142013219837820044974907570172356443433041257414833755526729244218568037495205046021016342980070743919131404275189277211123008791991857994609551983676497594131029531683338440325776294799396014816737352041729896683338048731923212926179515808011803594010252285914378732680580895486328042854843635376348573246423038,803⟩ :=
    walk u23
      [(1538,772),(774,772),(773,772),(772,775),(1546,775),(775,776),(776,777),
       (785,777),(782,777),(790,777),(777,779),(784,779),(779,781),(786,781),
       (798,781),(781,783),(783,787),(792,787),(787,788),(788,789),(1574,789),
       (789,791),(796,791),(795,791),(800,791),(791,793),(804,793),(805,793),
       (801,793),(810,793),(793,797),(806,797),(797,799),(808,799),(1594,799),
       (799,803)] (by decide +kernel)
  have u25 : Reached ⟨837,846,13619707027304216945377092327415209075809549403584746496403319824314877789017705765391718298908204363333662283118361598622869141769960178378706892825750084178347187792261582247065998648270312345379952780328282581932022531054796939623947091619026079817218121528756121426485335162477004693380832734848979382008840381479384975127424563679976967174602484793181030068251609781397227790222043476556524627611731435218948642099151501802694471816138901141393018958357959974906087068346907953739486926764769278,833⟩ :=
    walk u24
      [(812,803),(816,803),(803,807),(807,809),(814,809),(813,809),(820,809),
       (819,809),(815,809),(822,809),(825,809),(809,811),(828,811),(1618,811),
       (811,817),(824,817),(1622,817),(817,821),(826,821),(836,821),(821,823),
       (830,823),(1642,823),(823,827),(832,827),(1646,827),(827,829),(834,829),
       (1654,829),(829,831),(840,831),(1658,831),(831,833),(844,833),(837,833),
       (846,833)] (by decide +kernel)
  have u26 : Reached ⟨873,880,3798146307129297233729421592264701172015178782903958445520305519604574015013466553137332876832426848877627240919020396395658464066756720664003889836811947596229651400598336561934030765887322562961623748425592834943409905575278216057325158707689527565526418165210110755946832371581867327852223855635197816615051156044777777222444267954711026845461864834541550259692913253212317243504501868849931705465966201913795836483033509978301751137082265429900251110442328322476450851217912301707443381779931245525470072067023962110,865⟩ :=
    walk u25
      [(833,835),(843,835),(847,835),(849,835),(854,835),(852,835),(835,839),
       (848,839),(845,839),(850,839),(839,841),(855,841),(1678,841),(858,841),
       (841,851),(856,851),(870,851),(851,853),(860,853),(874,853),(853,857),
       (864,857),(1706,857),(857,859),(868,859),(1714,859),(859,861),(872,861),
       (1718,861),(861,863),(876,863),(863,865),(867,865),(1726,865),(873,865),
       (880,865)] (by decide +kernel)
  have u27 : Reached ⟨906,928,1069083143342883045498527248164766673079758007066301365858641188833568813402433293502650364077614580421865934428978513000944850936385462819801989145691622285487649294362800923313973119682188636287441507841782400184784330598212863355313502051893962177033748063796085074769687418967632603157257393566680418576934167391957642179908600986956481418910968637402622641247929298180602378211432630881656835828463109610218894498487651311477157033544716533237487047255124898254603808654495381678489634763700317205676706944566586416533127257128958,901⟩ :=
    walk u26
      [(879,865),(865,869),(882,869),(875,869),(869,871),(885,871),(891,871),
       (871,877),(888,877),(884,877),(877,881),(890,881),(1754,881),(881,883),
       (892,883),(1762,883),(883,887),(894,887),(1766,887),(887,889),(896,889),
       (1774,889),(889,893),(900,893),(903,893),(893,895),(897,895),(912,895),
       (895,899),(902,899),(905,899),(904,899),(910,899),(899,901),(906,901),
       (928,901)] (by decide +kernel)
  have u28 : Reached ⟨946,939,20593604025562924455665757462032488418422541916197970779807477653252603941683559248883422604294877776949830853901596301072878328806992373979037352448263158512745069977394256173687083418124737633773314616975178221876285892379967727448421724437648574359617203476487589760705218419407737422527968523798809879435713432195953345653180956187492507168800384061508545447046573108298746172556651020321827810004098404913336340562181413786388780054047801625575822105440763948017606241017733564552539950468056012014000014288000147006176330864283495531521995041155871408126,937⟩ :=
    walk u27
      [(901,907),(908,907),(918,907),(907,909),(909,911),(1814,911),(915,911),
       (916,911),(920,911),(911,913),(924,913),(1822,913),(913,917),(930,917),
       (935,917),(917,919),(925,919),(931,919),(940,919),(938,919),(919,921),
       (932,921),(1838,921),(921,923),(936,923),(929,923),(923,927),(1858,927),
       (949,927),(942,927),(962,927),(927,933),(944,933),(933,937),(946,937),
       (939,937)] (by decide +kernel)
  have u29 : Reached ⟨978,967,5797994212546658183839747866413544723274394769141751195378434912580653609734868195129546499505992539103307211265062963638889599722150710464725042997143116928122657786649372631630073453725488392960556175992766978050619651768581457145938041052917627015324061038451000895087504849487217356148758820816632803976081944762843208102786254798596997027938318978235044474207039373251202352016031965185728113639037095393797408006159876334373772984665912630055302298715049072804344224970146530912192742736679585797274639590221788840873417600160266753344550474416934139355678650763575294,971⟩ :=
    walk u28
      [(948,937),(937,941),(945,941),(1874,941),(950,941),(941,943),(952,943),
       (1882,943),(943,947),(954,947),(966,947),(947,951),(951,953),(1894,953),
       (957,953),(956,953),(960,953),(953,955),(955,959),(1906,959),(965,959),
       (964,959),(970,959),(959,961),(968,961),(973,961),(972,961),(980,961),
       (961,963),(975,963),(992,963),(963,967),(976,967),(969,967),(978,967),
       (967,971)] (by decide +kernel)
  have u30 : Reached ⟨1020,1007,1794392195153039188229167345476393187748412380211519934811147159163514897861966497860611785178566210804196085817442290816390538881741935754717522092431252466871308720996357020198309935055806519647684871589948384565292173871248154887542725712831889607855861823440526443362418070199318523469797150367685787598574502383377705302348920933956235028449329868985291232800467649254556459367401648087808799511383846448512487578320786501635935589192415183946665362838293530696357661832965251933238775025684447949800174588912794709574938033054130835700526861484880006563365309435237011474682454176949889797193726,1005⟩ :=
    walk u29
      [(981,971),(1934,971),(984,971),(971,977),(986,977),(1942,977),(977,979),
       (988,979),(1954,979),(979,983),(990,983),(983,985),(985,987),(1966,987),
       (995,987),(994,987),(1000,987),(987,989),(996,989),(989,991),(993,991),
       (1012,991),(999,991),(1001,991),(1002,991),(1008,991),(991,997),(1004,997),
       (1982,997),(997,1003),(1010,1003),(1994,1003),(1003,1005),(1014,1005),(1020,1005),
       (1007,1005)] (by decide +kernel)
  have u31 : Reached ⟨1054,1039,9001191603550643419430088943685950085519974261282991301196010550887830515357572700061303083396060017908610420968837329145036012061370582074819961348212608097203495222409215409804562063966592363220605769319272412623821789968169933311581023108932178611765914676661509498330076969741318740008149595878835921332318665609488129952307922639040574045411303987928542416818831260606230018216400849914158009881763526228403521302083817250332683922317802909484738828125546235541057750141763441830035614414699484416633952477242689964683809948942790539595504796101450210492439713438308634788102268561668537398927253427738871916291686398,1041⟩ :=
    walk u30
      [(1005,1009),(1026,1009),(1009,1011),(1011,1013),(2018,1013),(1017,1013),(1016,1013),
       (1023,1013),(1022,1013),(1029,1013),(1013,1015),(1015,1019),(2026,1019),(1025,1019),
       (1024,1019),(1030,1019),(1019,1021),(1028,1021),(2038,1021),(1021,1027),(1032,1027),
       (2042,1027),(1027,1031),(1034,1031),(1040,1031),(1031,1033),(1035,1033),(2062,1033),
       (1038,1033),(1033,1036),(1036,1037),(2066,1037),(1037,1039),(1044,1039),(1054,1039),
       (1039,1041)] (by decide +kernel)
  have u32 : Reached ⟨1078,1069,10377667366811242234319884089851889981156004005815050553919538710530443927629925958574074101925703834484492603259107354550559817318308384210349177918361989154417342644265113350422570952846803073750150026201504383005650632660811674299628979169238154905636454921168906623123416293624238611130389891534347748119353570510298473505911919141884091347344582828857060413363682123333418986886857591699458835672792226716674024310887697889853208771881675469308818764607007845649134494370434250789381455164434106072173748202542321592435495072159809044404578520870455390898708415593671654018587080186173584149489985195678212124734940930420175961044549630,1071⟩ :=
    walk u31
      [(1048,1041),(2078,1041),(1041,1043),(1050,1043),(1049,1043),(1043,1045),(2098,1045),
       (1057,1045),(1052,1045),(1064,1045),(1047,1045),(1045,1051),(1053,1051),(1055,1051),
       (1056,1051),(1060,1051),(1051,1058),(1058,1059),(2102,1059),(1059,1061),(1062,1061),
       (1061,1063),(1065,1063),(2122,1063),(1068,1063),(1063,1066),(1066,1067),(2126,1067),
       (1067,1069),(1070,1069),(1078,1069),(1069,1071)] (by decide +kernel)
  exact ⟨_,u32,rfl⟩

/-- The verified prefix excludes every composite debut for the small primes. -/
private lemma smallDebut {p d r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hf : Fresh p d) (he : next (terms d) = r*p) : 1070 ≤ p := by
  obtain ⟨s,⟨n,hs⟩,hm⟩ := checkedPrefix
  by_contra! h
  apply hf p _ dvd_rfl
  rcases lt_or_ge d n with hd|hd
  · exact hs.early _ hd _ _ hp.pos hr.two_le he
  · exact history_mem_mono hd (hs.filled _ hp.pos (by omega))

end Prefix

/-- In fact the only possible first composite multiple of p is 2p. -/
theorem debut_two {p d r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hf : ∀ x ∈ terms d, ¬p ∣ x) (he : next (terms d) = r*p) : r = 2 := by
  have hl := smallDebut hp hr hf he
  by_contra hn
  exact (few_primes hp hl).not_ge (forcedCount hp (by omega) hf
    (by have := hr.two_le; omega : 3 ≤ r) (firstCovered hp hr hf he))

theorem no_double {p d r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≠ s) (hsp : s < p) (hf : ∀ x ∈ terms d, ¬p ∣ x)
    (he : next (terms d) = r*p) (he' : next (terms (d+1)) = s*p) : False := by
  have hl := smallDebut hp hr hf he
  have := debut_two hp hr hf he
  exact (few_primes hp hl).not_ge (forcedCount hp (by omega) hf
    (by have := hs.two_le; omega : 3 ≤ s) (secondCovered hp hr hs hrs hsp hf he he'))

end PrimeDebut

theorem OMA.part_R1_H2_R1_H1 : OMA.R_oeis_a384503_R1_H2_R1.H1 := by
  intro d p r s hp hr hs hrs _ hsp hf he he' _ _
  exact PrimeDebut.no_double hp hr hs hrs hsp hf he he'

end

-- Part 5: the accepted proof of oeis-a384503.R1.H2.R1.H2 on main.
section

/-!
# The three-step lag in A384503

Credit @Valdemar1703. For any prime r, if r*m is chosen before m then
all smaller positive numbers have already appeared, and m appears within
three more steps. Use strong induction on m. The two positions where
the induction bound would be just too weak are the controller and its
coprime neighbor, and neither can hold a delayed multiple.
-/

open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1 OMA.R_oeis_a384503_R1_H2_R1

namespace CofactorLag

private def Filled (m d : ℕ) := ∀ n : ℕ, 0 < n → n < m → n ∈ terms d

private lemma Filled.later {m d e : ℕ} (h : Filled m d) (he : d ≤ e) :
    Filled m e := fun _ h0 hl => history_mem_mono he (h _ h0 hl)

private lemma pick {m d x y : ℕ} {l : List ℕ}
    (ht : terms d = y::x::l) (hy : 1 < y) (hx : 1 < x)
    (hm : 0 < m) (hf : Filled m d)
    (hc : x.gcd y = 1 ∧ 1 < x.gcd m ∨ 1 < x.gcd y ∧ y.gcd m = 1) :
    m ∈ terms (d+1) := by
  by_cases hv : m ∈ terms d
  · exact history_mem_mono (Nat.le_succ _) hv
  have hn := next_unused d
  unfold Filled at hf
  rw [terms,ht]
  rw [ht] at hv hf hn
  have hu := candidate_le (i := x) (j := y) (t := l) ⟨hm,hv,hc⟩
  have hs := (next_valid (t := l) hy hx).1
  rcases hu.eq_or_lt with he|hl
  · exact List.mem_cons.mpr (Or.inl he.symm)
  · exact (hn (hf _ hs hl)).elim

/-- If the missing cofactor has become the least unused positive
integer, one of the next three steps must take it. -/
private lemma close_gap {m r d : ℕ} (hm : 1 < m)
    (he : next (terms d) = r*m) (hf : Filled m d) : m ∈ terms (d+4) := by
  let y := next (terms (d+1))
  let z := next (terms (d+2))
  have h2 : terms (d+2) = y::r*m::terms d := by
    change y :: terms (d+1) = _
    rw [terms,he]
  have h3 : terms (d+3) = z::y::r*m::terms d := congrArg (z :: ·) h2
  obtain ⟨j,x,t,h,hj,hx,h1⟩ := histories_proper (d+2)
  rw [h2] at h
  obtain ⟨rfl,rfl,rfl⟩ := by simpa only [List.cons.injEq] using h
  have hm0 : 0 < m := by omega
  have hxy := Nat.gcd_pos_of_pos_left y (show 0 < r*m by omega)
  have hym := Nat.gcd_pos_of_pos_right y hm0
  by_cases ha : (r*m).gcd y = 1
  · have hdiv : (r*m).gcd m = m := Nat.gcd_eq_right (dvd_mul_left _ _)
    exact history_mem_mono (Nat.le_succ _) (pick h2 hj hx hm0
      (hf.later (by omega)) (Or.inl ⟨ha,by omega⟩))
  by_cases hb : y.gcd m = 1
  · exact history_mem_mono (Nat.le_succ _) (pick h2 hj hx hm0
      (hf.later (by omega)) (Or.inr ⟨by omega,hb⟩))
  have hz : 1 < z ∧ y.gcd z = 1 := by
    have hu := next_valid (t := terms d) hj hx
    rw [← h2] at hu
    change 0 < z ∧ z ∉ terms (d+2) ∧
      (((r*m).gcd y = 1 ∧ 1 < (r*m).gcd z) ∨ (1 < (r*m).gcd y ∧ y.gcd z = 1)) at hu
    refine ⟨?_,(hu.2.2.resolve_left (fun h => ha h.1)).2⟩
    have hn : z ≠ 1 := fun e => hu.2.1 (e.symm ▸ h1)
    omega
  exact pick h3 hz.1 hj hm0 (hf.later (by omega)) (Or.inl ⟨hz.2,by omega⟩)

/-- Selecting r*m while m is still available forces sharing through r.
The controller itself is coprime to m. -/
private lemma control {x y m r : ℕ} {l : List ℕ}
    (hx : 1 < x) (hy : 1 < y) (hr : r.Prime) (hm : 0 < m)
    (hu : m ∉ y::x::l) (he : next (y::x::l) = r*m) :
    x.gcd y = 1 ∧ r ∣ x ∧ x.gcd m = 1 := by
  have hlt : m < next (y::x::l) := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hm
  have invalid (h : x.gcd y = 1 ∧ 1 < x.gcd m ∨ 1 < x.gcd y ∧ y.gcd m = 1) : False :=
    hlt.not_ge (candidate_le ⟨hm,hu,h⟩)
  have hc := (next_valid (t := l) hy hx).2.2
  rw [he] at hc
  rcases hc with ⟨hxy,hshare⟩|⟨hxy,hcop⟩
  · have hxm : x.gcd m = 1 := by
      by_contra hn
      have := Nat.gcd_pos_of_pos_right x hm
      exact invalid (Or.inl ⟨hxy,by omega⟩)
    refine ⟨hxy,?_,hxm⟩
    by_contra hn
    have hc : x.Coprime r := (hr.coprime_iff_not_dvd.mpr hn).symm
    exact hshare.ne' (hc.mul_right (show x.Coprime m from hxm)).gcd_eq_one
  · exact (invalid (Or.inr ⟨hxy,Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop⟩)).elim

private lemma before_two {d k r n x y : ℕ} {l : List ℕ}
    (hh : terms d = y::x::l) (hg : x.gcd y = 1) (hr : r.Prime)
    (hx : 1 < x) (hd : r ∣ x)
    (hn : 1 < n) (hu : n ∉ terms d)
    (hk : k < d) (he : next (terms k) = r*n)
    (hl : n < next (terms d)) : k+2 < d := by
  have hny : y ≠ r*n := by
    intro e
    have := overlap hr (by omega) hd (show r ∣ y by rw [e]; exact dvd_mul_right _ _)
    omega
  have hnx : x ≠ r*n := by
    intro e
    have hc : x.gcd n = n := by rw [e]; exact Nat.gcd_eq_right (dvd_mul_left _ _)
    rw [hh] at hu hl
    have := candidate_le (j := y) (i := x) (t := l)
      ⟨show 0 < n by omega,hu,Or.inl ⟨hg,by omega⟩⟩
    omega
  by_contra! h
  rcases (show d = k+1 ∨ d = k+2 by omega) with rfl|rfl
  · rw [terms,he,List.cons.injEq] at hh
    exact hny hh.1.symm
  · rw [terms,terms,he,List.cons.injEq,List.cons.injEq] at hh
    exact hnx hh.2.1.symm


/-- If r*m occurs before m, all positive integers below m have
already occurred, and m itself appears within the next three steps. -/
theorem lag {r : ℕ} (hr : r.Prime) (m d : ℕ) (hm : 0 < m)
    (hu : m ∉ terms d) (he : next (terms d) = r*m) :
    (∀ n : ℕ, 0 < n → n < m → n ∈ terms d) ∧ m ∈ terms (d+4) := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    obtain ⟨y,x,l,hh,hy,hx,h1⟩ := histories_proper d
    have hm' : 1 < m := by
      have hne : m ≠ 1 := fun e => hu (e.symm ▸ h1)
      omega
    obtain ⟨hg,hd,_⟩ := control hx hy hr hm (hh ▸ hu) (hh ▸ he)
    have full : Filled m d := by
      intro n hn hnm
      by_contra hn'
      have hn1 : 1 < n := by
        have hne : n ≠ 1 := fun e => hn' (e.symm ▸ h1)
        omega
      have hlt : r*n < next (terms d) := by
        rw [he]
        exact Nat.mul_lt_mul_of_pos_left hnm hr.pos
      have hnlt : n < next (terms d) :=
        lt_trans (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hn) hlt
      have hmem : r*n ∈ terms d := by
        rw [hh] at hlt ⊢
        exact smaller_used hr (by omega) hg hd (Nat.mul_pos hr.pos hn) hlt (dvd_mul_right _ _)
      rcases initial_or_appended hmem with hmem|⟨k,hk,hkn⟩
      · have : 4 ≤ r*n := Nat.mul_le_mul hr.two_le hn1
        simp [terms] at hmem
        omega
      have hkd := before_two hh hg hr hx hd hn1 hn' hk hkn hnlt
      have hgap := (ih n hnm k hn
        (fun h => hn' (history_mem_mono hk.le h)) hkn).2
      have hv : n ∈ terms (d+1) := history_mem_mono (by omega : k+4 ≤ d+1) hgap
      rw [terms,List.mem_cons] at hv
      exact hnlt.ne (hv.resolve_right hn')
    exact ⟨full,close_gap hm' he full⟩

end CofactorLag

theorem OMA.part_R1_H2_R1_H2 : OMA.R_oeis_a384503_R1_H2_R1.H2 := by
  intro d l p r s t _ hp hr _ _ _ _ _ _ fresh he _ small _ _
  have full := (CofactorLag.lag hr p d hp.pos (fun h => fresh p h dvd_rfl) he).1
  obtain ⟨j,x,u,h,hj,hx,_⟩ := histories_proper (d+2)
  have hc : 0 < next (terms (d+2)) := by
    rw [h]
    exact (next_valid (t := u) hj hx).1
  exact (next_unused _ (history_mem_mono (by omega : d ≤ d+2) (full _ hc small))).elim

end

-- The main statement.
theorem OMA.solution : type_of% @OMA.S_oeis_a384503.main :=
  OMA.R_oeis_a384503_R1.main OMA.part_R1_H1
    (OMA.R_oeis_a384503_R1_H2_R1.main OMA.part_R1_H2_R1_H1 OMA.part_R1_H2_R1_H2)

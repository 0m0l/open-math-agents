import OMAStatements.S_oeis_a218468
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Bits

/-!
# OEIS A218468

This proves the permutation and fixed-point conjectures for the exact statement
in the registry. For the fixed points, the digit 1 in all numbers from 10^k through
2*10^k-1 forces the greedy choice below 10^k whenever such a choice remains.
An excursion into that upper interval therefore comes from a distinct lower
predecessor. Comparing lower predecessors with the multiples required to exhaust
each surviving set of digits rules out jumping past the upper interval.

A predecessor divisible by one of its own digits accounts for at most one
exception per digit. This sharpens the counting argument enough to treat all
exponents at least five. The smaller cases are certified by replaying the
greedy rule with a verified bitmap and least-multiple pointers.

A written computational proof by James Coholan with Codex assistance was published
on 2026-11-28 in GitHub commit f151a3af531c124e5fd9fe4bed1f2fc57875a1a6.
-/
/-!
# The permutation conjecture in OEIS A218468

Let m be an unused multiple of 2520. Any positive decimal digit divides m, so
the greedy rule cannot move above m while m is unused. Injectivity then forces
m to occur. Arbitrarily large such m have a digit 1 (use 10080 times a power of
10). Immediately after one of them the rule selects the least unused positive
integer. Infinitely many of these opportunities force every positive integer
to occur.
-/

namespace A218468

open OMA.S_oeis_a218468

def Eligible (used : List ℕ) (k : ℕ) : Prop :=
  k + 1 ∉ used ∧ ∃ d ∈ Nat.digits 10 (used.headD 1), 0 < d ∧ d ∣ k + 1

theorem positive_digit {m : ℕ} (hm : 0 < m) :
    ∃ d ∈ Nat.digits 10 m, 0 < d := by
  have hn : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  refine ⟨(Nat.digits 10 m).getLast hn, List.getLast_mem hn, ?_⟩
  exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hm.ne')

theorem all_digits_dvd {m d : ℕ} (hm : 2520 ∣ m) (hd : 0 < d) (hd9 : d < 10) : d ∣ m := by
  have h : d ∣ 2520 := by interval_cases d <;> decide
  exact h.trans hm

theorem eligible_multiple {used : List ℕ} {m : ℕ} (hhead : 0 < used.headD 1)
    (hm : 0 < m) (hmused : m ∉ used) (hdvd : 2520 ∣ m) :
    Eligible used (m - 1) := by
  obtain ⟨d, hd, hdpos⟩ := positive_digit hhead
  have he : m - 1 + 1 = m := by omega
  unfold Eligible
  rw [he]
  exact ⟨hmused, d, hd, hdpos, all_digits_dvd hdvd hdpos (Nat.digits_lt_base (by decide) hd)⟩

theorem history_pos (n : ℕ) : 0 < term n := by
  cases n with
  | zero => decide
  | succ n => change 0 < 1 + sInf _; omega

theorem nonempty_eligible (n : ℕ) : {k : ℕ | Eligible (history n) k}.Nonempty := by
  let m := 2520 * ((history n).sum + 1)
  have hm : (history n).sum < m := by dsimp [m]; omega
  have hnot : m ∉ history n := fun h => hm.not_ge (List.le_sum_of_mem h)
  exact ⟨m - 1, eligible_multiple (history_pos n) (by omega) hnot (dvd_mul_right _ _)⟩

theorem next_eligible (n : ℕ) :
    term (n + 1) ∉ history n ∧
      ∃ d ∈ Nat.digits 10 (term n), 0 < d ∧ d ∣ term (n + 1) := by
  have h := Nat.sInf_mem (nonempty_eligible n)
  change Eligible (history n) (sInf {k : ℕ | Eligible (history n) k}) at h
  change _ ∉ history n ∧ ∃ d ∈ Nat.digits 10 (term n), 0 < d ∧ d ∣ _
  simpa [Eligible, term, history, next, add_comm 1] using h

theorem next_le {n m : ℕ} (hm : 0 < m) (h : Eligible (history n) (m - 1)) :
    term (n + 1) ≤ m := by
  have h' : sInf {k : ℕ | Eligible (history n) k} ≤ m - 1 := Nat.sInf_le h
  change 1 + sInf {k : ℕ | Eligible (history n) k} ≤ m
  omega

theorem mem_history {n m : ℕ} : m ∈ history n ↔ ∃ i ≤ n, term i = m := by
  induction n with
  | zero => simp [history, term, eq_comm]
  | succ n ih =>
    change m ∈ next (history n) :: history n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hin, he⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hin, he⟩
      rcases lt_or_eq_of_le hin with h | h
      · exact Or.inr ⟨i, by omega, he⟩
      · subst i
        exact Or.inl he.symm

theorem injective_term : Function.Injective term := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij h
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact (next_eligible n).1 (mem_history.mpr ⟨i, by omega, h⟩)

theorem every_common_multiple {m : ℕ} (hm : 0 < m) (hd : 2520 ∣ m) :
    ∃ n, term n = m := by
  by_contra! h
  have hbound : Set.range term ⊆ Set.Iic m := by
    rintro a ⟨n,rfl⟩
    cases n with
    | zero => change 1 ≤ m; omega
    | succ n =>
      have hh : m ∉ history n := fun hmem => by
        obtain ⟨i,_,he⟩ := mem_history.mp hmem
        exact h i he
      exact next_le hm (eligible_multiple (history_pos n) hm hh hd)
  exact (Set.infinite_range_of_injective injective_term) ((Set.finite_Iic m).subset hbound)

theorem has_one_marker (n : ℕ) : ∃ k, n < k ∧ 1 ∈ Nat.digits 10 (term k) := by
  let m := 10080 * 10 ^ ((history n).sum + 1)
  have hlarge : (history n).sum < m := by
    have hpow : (history n).sum < 2 ^ (history n).sum := Nat.lt_two_pow_self
    have hle : 2 ^ (history n).sum ≤ 10 ^ ((history n).sum + 1) :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    exact hpow.trans_le (hle.trans (by dsimp [m]; omega))
  have hm : 0 < m := by omega
  obtain ⟨k, hk⟩ := every_common_multiple hm
    (show 2520 ∣ 10080 * 10 ^ _ from (by decide : 2520 ∣ 10080).trans (dvd_mul_right _ _))
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    exact hlarge.not_ge (List.le_sum_of_mem (mem_history.mpr ⟨k,h,hk⟩))
  · rw [hk, show m = 10 ^ ((history n).sum + 1) * 10080 by simp [m, mul_comm]]
    rw [Nat.digits_base_pow_mul (by decide : 1 < 10) (by decide : 0 < 10080)]
    exact List.mem_append_right _ (by decide)

theorem positive_appears {m : ℕ} (hm : 0 < m) : ∃ n, term n = m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hprior : ∃ N, ∀ j : ℕ, 0 < j → j < m → j ∈ history N := by
      let xs := Finset.Ioo 0 m
      have hex : ∀ j ∈ xs, ∃ i, term i = j := by
        intro j hj
        exact ih j (Finset.mem_Ioo.mp hj).2 (Finset.mem_Ioo.mp hj).1
      choose f hf using hex
      let N := xs.attach.sup (fun j => f j.val j.property)
      refine ⟨N, fun j hj hjm => ?_⟩
      have hj' : j ∈ xs := Finset.mem_Ioo.mpr ⟨hj,hjm⟩
      have hle : f j hj' ≤ N := by
        unfold N
        exact Finset.le_sup (f := fun a : {j // j ∈ xs} => f a.val a.property)
          (Finset.mem_attach xs ⟨j, hj'⟩)
      exact mem_history.mpr ⟨f j hj', hle, hf j hj'⟩
    obtain ⟨N,hN⟩ := hprior
    obtain ⟨k,hk,hone⟩ := has_one_marker N
    by_contra! bad
    have hnot : m ∉ history k := fun h => by
      obtain ⟨i,_,he⟩ := mem_history.mp h
      exact bad i he
    have ha : Eligible (history k) (m-1) := by
      have he : m-1+1=m := by omega
      unfold Eligible
      rw [he]
      exact ⟨hnot,1,hone,by decide,one_dvd _⟩
    have hle := next_le hm ha
    have hlt : term (k+1) < m := lt_of_le_of_ne hle (bad _)
    have hm' := hN _ (history_pos _) hlt
    obtain ⟨i, hi, he⟩ := mem_history.mp hm'
    exact (next_eligible k).1 (mem_history.mpr ⟨i, by omega, he⟩)

theorem permutation_conjecture :
    Function.Injective term ∧ ∀ m : ℕ, 0 < m ↔ ∃ n, term n = m :=
  ⟨injective_term, fun _ => ⟨positive_appears, fun ⟨n, hn⟩ => hn ▸ history_pos n⟩⟩

theorem unused_digit_candidate {n m d : ℕ} (hm : 0 < m) (hu : m ∉ history n)
    (hd : d ∈ Nat.digits 10 (term n)) (hd0 : 0 < d) (hdm : d ∣ m) :
    term (n+1) ≤ m := by
  apply next_le hm
  unfold Eligible
  rw [show m - 1 + 1 = m by omega]
  exact ⟨hu, d, hd, hd0, hdm⟩

theorem upper_has_one {k a : ℕ} (hl : 10^k ≤ a) (hu : a < 2 * 10^k) :
    1 ∈ Nat.digits 10 a := by
  have hb : 1 < (10 : ℕ) := by decide
  have he : a = a % 10^k + 10^k * 1 := by
    have hp : 0 < (10:ℕ)^k := by positivity
    have hq : a / 10^k = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hu))
      · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using hl)
    have hd := Nat.div_add_mod a (10^k)
    rw [hq] at hd
    omega
  let b := a % 10^k
  have hlen : (Nat.digits 10 b).length ≤ k :=
    (Nat.digits_length_le_iff hb _).mpr (Nat.mod_lt _ (by positivity))
  have hpad : (Nat.digits 10 b).length + (k - (Nat.digits 10 b).length) = k := by omega
  have hdigits := Nat.digits_append_zeroes_append_digits
    (b := 10) (n := b) (k := k-(Nat.digits 10 b).length) hb (by decide : 0 < (1:ℕ))
  rw [hpad, ← he] at hdigits
  rw [← hdigits]
  exact List.mem_append_right _ (by decide)

def covers (n L : ℕ) : Prop := ∀ a : ℕ, 0 < a → a < L → a ∈ history n

theorem covers_mono {n m L : ℕ} (h : n ≤ m) (hc : covers n L) : covers m L := by
  intro a ha hb
  obtain ⟨i, hi, he⟩ := mem_history.mp (hc a ha hb)
  exact mem_history.mpr ⟨i, hi.trans h, he⟩

theorem covers_exists (L : ℕ) : ∃ n, covers n L := by
  classical
  have hpos (a : Fin L) : ∃ i, a.val ≠ 0 → term i = a.val := by
    by_cases h : a.val = 0
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨i, hi⟩ := positive_appears (Nat.pos_of_ne_zero h)
      exact ⟨i, fun _ => hi⟩
  choose f hf using hpos
  refine ⟨Finset.univ.sup f, fun a ha hL => ?_⟩
  exact mem_history.mpr ⟨f ⟨a,hL⟩, Finset.le_sup (Finset.mem_univ _), hf ⟨a,hL⟩ ha.ne'⟩

theorem least_cover_is_lower {t L : ℕ} (hL : 1 < L)
    (hc : covers t L) (hmin : ∀ n < t, ¬ covers n L) : term t < L := by
  by_cases ht : t = 0
  · subst t
    exact hL
  · obtain ⟨i, rfl⟩ : ∃ i, t = i+1 := ⟨t-1, by omega⟩
    have hh := hmin i (by omega)
    unfold covers at hh
    push Not at hh
    obtain ⟨a, ha, haL, hnew⟩ := hh
    obtain ⟨j,hj,hval⟩ := mem_history.mp (hc a ha haL)
    have hji : j = i+1 := by
      by_contra! h
      exact hnew (mem_history.mpr ⟨j, by omega, hval⟩)
    rw [← hji, hval]
    exact haL

theorem lower_excluded_after_cover {n t L : ℕ} (ht : t < n) (hc : covers t L) :
    L ≤ term n := by
  by_contra! h
  obtain ⟨i, hi, he⟩ := mem_history.mp (hc _ (history_pos _) h)
  exact (show i ≠ n by omega) (injective_term he)

theorem fixed_of_initial_bound {k t : ℕ}
    (hcover : covers t (10^k))
    (hsafe : ∀ i ≤ t+1, term i < 2 * 10^k) :
    term (2 * 10^k - 1) = 2 * 10^k := by
  classical
  let L := (10:ℕ)^k
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨r, hr⟩ := positive_appears (show 0 < 2*L by omega)
  have hrt : t+1 < r := by
    by_contra! h
    have h' := hsafe r h
    omega
  have hb (i : ℕ) (hi : i < r) : term i < 2*L := by
    induction i with
    | zero => exact hsafe 0 (by omega)
    | succ i ih =>
      by_cases ht : i+1 ≤ t+1
      · exact hsafe _ ht
      · have hlow : L ≤ term i := lower_excluded_after_cover (by omega) hcover
        have hm := ih (by omega)
        have h1 : 1 ∈ Nat.digits 10 (term i) := upper_has_one hlow hm
        have hnot : 2*L ∉ history i := by
          intro h
          obtain ⟨j, hj, he⟩ := mem_history.mp h
          exact (show j ≠ r by omega) (injective_term (he.trans hr.symm))
        have hle := unused_digit_candidate (show 0 < 2*L by omega) hnot h1
          (by decide : 0 < (1:ℕ)) (one_dvd _)
        refine lt_of_le_of_ne hle ?_
        intro he
        exact (show i+1 ≠ r by omega) (injective_term (he.trans hr.symm))
  have hprev : L ≤ term (r-1) := lower_excluded_after_cover (by omega) hcover
  have h1 : 1 ∈ Nat.digits 10 (term (r-1)) := upper_has_one hprev (hb _ (by omega))
  have hall : covers (r-1) (2*L) := by
    intro a ha haL
    by_contra h
    have hle := unused_digit_candidate ha h h1 (by decide : 0 < (1:ℕ)) (one_dvd _)
    rw [show r-1+1=r by omega, hr] at hle
    omega
  have hset : (Finset.range r).image term = Finset.Ioo 0 (2*L) := by
    ext a
    rw [Finset.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨history_pos _, hb _ (Finset.mem_range.mp hi)⟩
    · intro ha
      obtain ⟨i, hi, he⟩ := mem_history.mp (hall a ha.1 ha.2)
      exact ⟨i,Finset.mem_range.mpr (by omega),he⟩
  have hcard := congrArg Finset.card hset
  rw [Finset.card_image_of_injective _ injective_term, Finset.card_range, Nat.card_Ioo] at hcard
  rw [show 2*L-1=r by omega]
  exact hr

def paddedDigits (k : ℕ) (allowed : Finset ℕ) : Finset ℕ :=
  (Finset.range (10^k)).filter fun n => ∀ j ∈ Nat.digits 10 n, j ∈ allowed

theorem padded_digits_card (k : ℕ) {D : Finset ℕ} (h0 : 0 ∈ D) :
    (paddedDigits k D).card ≤ D.card ^ k := by
  classical
  induction k with
  | zero =>
    have h : paddedDigits 0 D ⊆ Finset.range 1 := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    simpa using Finset.card_le_card h
  | succ k ih =>
    have hmap : (paddedDigits (k+1) D).card ≤ (D ×ˢ paddedDigits k D).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x % 10, x / 10))
      · intro x hx
        have hx' := Finset.mem_filter.mp (show x ∈ paddedDigits (k+1) D from hx)
        have hdiv : x / 10 < 10^k := by
          apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
          simpa [Nat.pow_succ] using Finset.mem_range.mp hx'.1
        apply Finset.mem_product.mpr
        by_cases hx0 : x = 0
        · subst x
          simp [paddedDigits, h0]
        · rw [Nat.digits_eq_cons_digits_div (by decide) hx0] at hx'
          exact ⟨hx'.2 _ (by simp), Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hdiv, fun d hd => hx'.2 d (List.mem_cons_of_mem _ hd)⟩⟩
      · intro x _ y _ eq
        have hl := congrArg Prod.fst eq
        have hr := congrArg Prod.snd eq
        have hx := Nat.mod_add_div x 10
        have hy := Nat.mod_add_div y 10
        dsimp at hl hr
        omega
    rw [Finset.card_product] at hmap
    rw [pow_succ, mul_comm]
    exact hmap.trans (Nat.mul_le_mul_left _ ih)

noncomputable def upperVisits (q x L : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter fun i => x ≤ term i ∧ term i < 2*L

noncomputable def saturated (q x L : ℕ) : Finset ℕ := (Finset.Icc 2 9).filter fun d =>
  ∀ m ∈ Finset.Ico L x, d ∣ m → m ∈ history (q-1)

theorem upper_visit_count {k q t x : ℕ} (hx : 10^k ≤ x) (hqt : q ≤ t+1)
    (hfirst : ∀ i < q, term i < 2*10^k)
    (hmin : ∀ n < t, ¬ covers n (10^k)) :
    (upperVisits q x (10^k)).card ≤ ((saturated q x (10^k)).card+1)^k := by
  classical
  let L := (10:ℕ)^k
  let S := saturated q x L
  have hmap : (upperVisits q x L).card ≤ (paddedDigits k (insert 0 S)).card := by
    apply Finset.card_le_card_of_injOn (fun i => term (i-1))
    · intro i hi
      obtain ⟨hi, hxval, _⟩ := Finset.mem_filter.mp (show i ∈ upperVisits q x L from hi)
      obtain ⟨hi1, hiq⟩ := Finset.mem_Ico.mp hi
      let j := i-1
      have hji : j+1 = i := by dsimp [j]; omega
      have hjq : j < q := by omega
      have hjt : j < t := by omega
      have hmissing := hmin j hjt
      unfold covers at hmissing
      push Not at hmissing
      obtain ⟨m, hm0, hmL, hmu⟩ := hmissing
      have hno : 1 ∉ Nat.digits 10 (term j) := by
        intro hone
        have hle := unused_digit_candidate hm0 hmu hone
          (by decide : 0 < (1:ℕ)) (one_dvd _)
        rw [hji] at hle
        omega
      have hlow : term j < L := by
        by_contra! hlo
        exact hno (upper_has_one hlo (hfirst _ hjq))
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlow, ?_⟩
      intro d hd
      by_cases hd0 : d = 0
      · simp [hd0]
      have hd0' : 0 < d := Nat.pos_of_ne_zero hd0
      have hd1 : d ≠ 1 := fun he => hno (he ▸ hd)
      have hd10 := Nat.digits_lt_base (by decide : 1 < (10:ℕ)) hd
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      intro u hu hdu
      by_contra hnot
      have hub := Finset.mem_Ico.mp hu
      have huj : u ∉ history j := fun h => by
        obtain ⟨a, haj, hae⟩ := mem_history.mp h
        exact hnot (mem_history.mpr ⟨a, by omega, hae⟩)
      have hle := unused_digit_candidate (show 0 < u by omega) huj hd hd0' hdu
      rw [hji] at hle
      omega
    · intro i hi a ha he
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp
        (show i ∈ upperVisits q x L from hi)).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp
        (show a ∈ upperVisits q x L from ha)).1).1
      have h := injective_term he
      omega
  calc
    (upperVisits q x L).card ≤ (paddedDigits k (insert 0 S)).card := hmap
    _ ≤ (insert 0 S).card ^ k := padded_digits_card k (Finset.mem_insert_self _ _)
    _ ≤ (S.card+1)^k := Nat.pow_le_pow_left (Finset.card_insert_le _ _) _


end A218468

namespace A218468
open OMA.S_oeis_a218468
def residues (period : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range period).filter fun r => ∃ d ∈ S, d ∣ r+1

def minResidues (s : ℕ) : ℕ := [0,280,560,770,980,1200,1440,1656,1944][s]!

def digitSet (S : Finset (Fin 8)) : Finset ℕ := S.image (fun d => d.val+2)

def residueCount (period : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset.filter (·.Nonempty),
    (-1 : ℤ) ^ (T.card+1) * ((period / T.lcm id : ℕ) : ℤ)

theorem residue_count_eq (period : ℕ) (S : Finset ℕ) :
    ((residues period S).card : ℤ) = residueCount period S := by
  classical
  let F (d : ℕ) := (Finset.range period).filter fun r => d ∣ r+1
  have hS : residues period S = S.biUnion F := by
    ext x
    simp only [residues, F, Finset.mem_filter, Finset.mem_biUnion]
    aesop
  rw [hS, Finset.inclusion_exclusion_card_biUnion, residueCount]
  rw [Finset.univ_eq_attach, ← Finset.sum_attach (S.powerset.filter (·.Nonempty))]
  apply Finset.sum_congr rfl
  intro t _
  have ht : t.val.Nonempty := (Finset.mem_filter.mp t.property).2
  have hmeet : t.val.inf' ht F = (Finset.range period).filter fun r => t.val.lcm id ∣ r+1 := by
    ext r
    rw [Finset.mem_inf', Finset.mem_filter, Finset.lcm_dvd_iff]
    constructor
    · intro h
      exact ⟨(Finset.mem_filter.mp (h _ ht.choose_spec)).1,
        fun d hd => (Finset.mem_filter.mp (h d hd)).2⟩
    · intro h d hd
      exact Finset.mem_filter.mpr ⟨h.1,h.2 d hd⟩
  rw [hmeet, Nat.card_multiples]

theorem digitSet_card (S : Finset (Fin 8)) : (digitSet S).card = S.card := by
  unfold digitSet
  rw [Finset.card_image_of_injective]
  intro a b h
  exact Fin.ext (by simpa using h)

theorem residue_lower
    (residue_table : ∀ T : Finset (Fin 8), (minResidues T.card : ℤ) ≤ residueCount 2520 (digitSet T))
    {S : Finset ℕ} (hs : S ⊆ Finset.Icc 2 9) :
    minResidues S.card ≤ (residues 2520 S).card := by
  let T : Finset (Fin 8) := Finset.univ.filter fun i => i.val+2 ∈ S
  have he : digitSet T = S := by
    ext d
    rw [digitSet, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hd
      have h := Finset.mem_Icc.mp (hs hd)
      refine ⟨⟨d-2,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, ?_⟩
      · change d-2+2 ∈ S
        simpa [show d-2+2=d by omega] using hd
      · change d-2+2=d
        omega
  have hc := residue_table T
  rw [← residue_count_eq, ← digitSet_card T, he] at hc
  exact_mod_cast hc

def eligibleInterval (x y : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Ico x y).filter fun a => ∃ d ∈ S, d ∣ a


theorem aligned_blocks {period : ℕ} (hp : 0 < period) {S : Finset ℕ}
    (hs : ∀ d ∈ S, d ∣ period) (x y : ℕ) :
    (residues period S).card * ((y-x)/period - 2) ≤ (eligibleInterval x y S).card := by
  let start := x/period+1
  let n := (y-x)/period-2
  have hpmap : ((residues period S) ×ˢ (Finset.range n)).card ≤ (eligibleInterval x y S).card := by
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ×ℕ => (start+p.2)*period+p.1+1)
    · intro ⟨r,i⟩ hi
      obtain ⟨hr,hi⟩ := Finset.mem_product.mp hi
      obtain ⟨hr, d, hd, hdiv⟩ := Finset.mem_filter.mp hr
      have hrlt := Finset.mem_range.mp hr
      have hilt := Finset.mem_range.mp hi
      have hstart : x < start*period := (Nat.div_lt_iff_lt_mul hp).mp (by simp [start])
      have hn : (i+3)*period ≤ y-x := by
        have h : i+3 ≤ (y-x)/period := by dsimp [n] at hilt; omega
        exact (Nat.le_div_iff_mul_le hp).mp h
      have hbound : start*period ≤ x+period := by
        dsimp [start]
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self x period) _
      have hpos : x < y := by
        by_contra! h
        have he : y-x=0 := by omega
        simp [he,n] at hilt
      have hi : (i+3)*period = i*period+period+period+period := by ring
      have hmul : (start+i)*period = start*period+i*period := by ring
      change (start+i)*period+r+1 ∈ eligibleInterval x y S
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ⟨d,hd,?_⟩⟩
      · omega
      · rw [Nat.add_assoc]
        exact dvd_add (dvd_mul_of_dvd_right (hs _ hd) _) hdiv
    · intro ⟨r,i⟩ hr ⟨v,j⟩ hv eq
      obtain ⟨h1,_⟩ := Finset.mem_product.mp hr
      obtain ⟨h2,_⟩ := Finset.mem_product.mp hv
      have hrp := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hvp := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      change (start+i)*period+r+1 = (start+j)*period+v+1 at eq
      have he : (start+i)*period+r = (start+j)*period+v := Nat.add_right_cancel eq
      have hc : r=v := by
        have h := congrArg (· % period) he
        simpa only [Nat.mul_add_mod', Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hvp] using h
      have hij : i=j := by
        have h := Nat.add_right_cancel (hc ▸ he)
        have h' := Nat.eq_of_mul_eq_mul_right hp h
        omega
      exact Prod.ext hc hij
  simpa only [Finset.card_product, Finset.card_range] using hpmap

theorem block_card {S : Finset ℕ} (hs : S ⊆ Finset.Icc 2 9) (x y : ℕ) :
    (residues 2520 S).card * ((y-x)/2520-2) ≤ (eligibleInterval x y S).card :=
  aligned_blocks (by decide) (fun d hd => A218468.all_digits_dvd (dvd_refl 2520)
    (by have h := (Finset.mem_Icc.mp (hs hd)).1; omega)
    (by have h := (Finset.mem_Icc.mp (hs hd)).2; omega)) x y

theorem saturated_subset {q x y L : ℕ} (hxy : x ≤ y) :
    saturated q y L ⊆ saturated q x L := by
  classical
  intro d hd
  have h := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr ⟨h.1, fun a ha hdvd => ?_⟩
  have ha' := Finset.mem_Ico.mp ha
  exact h.2 a (Finset.mem_Ico.mpr ⟨ha'.1,ha'.2.trans_le hxy⟩) hdvd

theorem full_interval_visits {q x y L : ℕ} (hx : L ≤ x) (hy : y ≤ 2*L)
    {S : Finset ℕ} (hS : S ⊆ saturated q y L) (hL : 1 < L) :
    (eligibleInterval x y S).card ≤ (upperVisits q x L).card := by
  classical
  have hocc (a : ℕ) (ha : a ∈ eligibleInterval x y S) :
      ∃ i ∈ upperVisits q x L, term i = a := by
    obtain ⟨ha',d,hd,hdiv⟩ := Finset.mem_filter.mp ha
    have hab := Finset.mem_Ico.mp ha'
    have hv := (Finset.mem_filter.mp (hS hd)).2 a
      (Finset.mem_Ico.mpr ⟨hx.trans hab.1,hab.2⟩) hdiv
    obtain ⟨i,hi,he⟩ := mem_history.mp hv
    have hi0 : 1 ≤ i := by
      by_contra! h
      have hh : i=0 := by omega
      subst i
      change 1 = a at he
      omega
    have hq : 0 < q := by omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi0,by omega⟩,?_⟩,he⟩
    simpa [he] using And.intro hab.1 (hab.2.trans_le hy)
  choose f hf using hocc
  apply Finset.card_le_card_of_injective
    (f := fun a : eligibleInterval x y S => ⟨f a.val a.property,(hf a.val a.property).1⟩)
  intro a b h
  apply Subtype.ext
  exact ((hf a.val a.property).2.symm.trans
    (congrArg (fun i => term i.val) h)).trans (hf b.val b.property).2

end A218468

namespace A218468

open OMA.S_oeis_a218468

theorem eligibleInterval_eq (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) (S : Finset ℕ) :
    ((eligibleInterval x y S).card : ℤ) =
      residueCount (y-1) S - residueCount (x-1) S := by
  classical
  let f : ℕ ↪ ℕ := ⟨(·+1), fun _ _ h => Nat.add_right_cancel h⟩
  have hsub : residues (x-1) S ⊆ residues (y-1) S := by
    intro a h
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp h
    have hr := Finset.mem_range.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd⟩
  have he : eligibleInterval x y S =
      (residues (y-1) S \ residues (x-1) S).map f := by
    ext a
    rw [Finset.mem_map, eligibleInterval, Finset.mem_filter, Finset.mem_Ico]
    change (_ ∧ ∃ d ∈ S, d ∣ a) ↔ ∃ r, _ ∧ r+1=a
    simp only [Finset.mem_sdiff, residues, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hax,hay⟩,ha⟩
      refine ⟨a-1, ⟨⟨by omega,?_⟩,?_⟩,by omega⟩
      · simpa only [show a-1+1=a by omega] using ha
      · intro h
        omega
    · rintro ⟨r,⟨⟨hy,hd⟩,hx'⟩,rfl⟩
      have hr : ¬ r < x-1 := fun hr => hx' ⟨hr,hd⟩
      exact ⟨⟨by omega,by omega⟩,hd⟩
  rw [he, Finset.card_map, Finset.card_sdiff_of_subset hsub,
    ← residue_count_eq, ← residue_count_eq, Int.natCast_sub (Finset.card_le_card hsub)]

def DigitClosed (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 2 9 ∧ ∀ e ∈ Finset.Icc 2 9, ∀ d ∈ S, d ∣ e → e ∈ S

theorem saturated_closed (q x L : ℕ) : DigitClosed (saturated q x L) := by
  classical
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro e he d hd hde
  apply Finset.mem_filter.mpr
  exact ⟨he, fun m hm hem => (Finset.mem_filter.mp hd).2 m hm (hde.trans hem)⟩

theorem step_excludes {q x y L s : ℕ} (hL : 1 < L) (hx : L ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2*L) (hxs : (saturated q x L).card ≤ s)
    (hcap : ((saturated q x L).card = s) →
      (upperVisits q x L).card < (eligibleInterval x y (saturated q x L)).card) :
    (saturated q y L).card < s := by
  classical
  by_contra! hys
  have hs := saturated_subset (q:=q) (L:=L) hxy
  have he := Finset.eq_of_subset_of_card_le hs (hxs.trans hys)
  have hcard : (saturated q x L).card = s := Nat.le_antisymm hxs (he ▸ hys)
  have hl : (eligibleInterval x y (saturated q x L)).card ≤ (upperVisits q x L).card :=
    full_interval_visits hx hy (fun _ hx => he ▸ hx) hL
  exact (Nat.not_lt_of_ge hl) (hcap hcard)

theorem eliminate_saturation (L q : ℕ) (hL : 1 < L) (edge : ℕ → ℕ)
    (he : ∀ s, 1 ≤ s → s ≤ 8 → L ≤ edge s ∧ edge s ≤ edge (s-1) ∧ edge (s-1) ≤ 2*L)
    (stage : ∀ s, 1 ≤ s → s ≤ 8 → (saturated q (edge s) L).card = s →
      (upperVisits q (edge s) L).card <
        (eligibleInterval (edge s) (edge (s-1)) (saturated q (edge s) L)).card) :
    saturated q (2*L) L = ∅ := by
  classical
  have hs (s : ℕ) (h : s ≤ 8) : (saturated q (edge s) L).card ≤ s := by
    refine Nat.decreasingInduction (n := 8) (motive := fun z _ =>
      (saturated q (edge z) L).card ≤ z) ?_ ?_ h
    · intro z hz ih
      have h := he (z+1) (by omega) hz
      rw [Nat.add_sub_cancel] at h
      have hstage := stage (z+1) (by omega) hz
      rw [Nat.add_sub_cancel] at hstage
      exact Nat.le_of_lt_succ (step_excludes hL h.1 h.2.1 h.2.2 ih hstage)
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by decide)
  have hzero : saturated q (edge 0) L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs 0 (by omega)))
  apply Finset.subset_empty.mp
  rw [← hzero]
  exact saturated_subset (he 1 (by omega) (by omega)).2.2

theorem fixed_from_stages (k : ℕ) (hL : 1 < (10:ℕ)^k)
    (exclude : ∀ q t, q ≤ t+1 → (∀ i < q, term i < 2 * 10^k) →
      (∀ n < t, ¬ covers n (10^k)) → saturated q (2*10^k) (10^k) = ∅) :
    term (2*10^k-1) = 2*10^k := by
  classical
  let L := (10:ℕ)^k
  let t := Nat.find (covers_exists L)
  have ht : covers t L := Nat.find_spec (covers_exists L)
  have hmin (i : ℕ) (hi : i < t) : ¬ covers i L := Nat.find_min (covers_exists L) hi
  have hbound : ∀ i ≤ t+1, term i < 2*L := by
    intro i hi
    by_contra! hab
    have hex : ∃ j, 2*L ≤ term j := ⟨i,hab⟩
    let q := Nat.find hex
    have hq : 2*L ≤ term q := Nat.find_spec hex
    have hqt : q ≤ t+1 := (Nat.find_min' hex hab).trans hi
    have hfirst (i : ℕ) (hi : i < q) : term i < 2*L :=
      Nat.lt_of_not_ge (Nat.find_min hex hi)
    have hq0 : 0 < q := by
      by_contra! hh
      have he : q=0 := by omega
      rw [he] at hq
      change 2*L ≤ 1 at hq
      change 1 < L at hL
      omega
    let j := q-1
    have hj : j+1 = q := by dsimp [j]; omega
    have hlow : term j < L := by
      rcases lt_or_eq_of_le (show j ≤ t by omega) with hl | hl
      · by_contra! hup
        have hd := upper_has_one hup (hfirst j (by omega))
        have hmiss := hmin j hl
        unfold covers at hmiss
        push Not at hmiss
        obtain ⟨a,ha,hal,hau⟩ := hmiss
        have hle := unused_digit_candidate ha hau hd (by decide : 0 < (1:ℕ)) (one_dvd _)
        rw [hj] at hle
        omega
      · rw [hl]
        exact least_cover_is_lower hL ht hmin
    have hs := exclude q t hqt hfirst hmin
    have hw (d : ℕ) (hd : d ∈ Finset.Icc 2 9) :
        ∃ a ∈ Finset.Ico L (2*L), d ∣ a ∧ a ∉ history j := by
      have hnot : d ∉ saturated q (2*L) L := by
        change d ∉ saturated q (2*10^k) (10^k)
        rw [hs]
        simp
      unfold saturated at hnot
      simp only [Finset.mem_filter, hd, true_and] at hnot
      push Not at hnot
      exact hnot
    obtain ⟨d,hd,hd0⟩ := positive_digit (history_pos j)
    have hdl := Nat.digits_lt_base (by decide : 1 < (10:ℕ)) hd
    have hex : ∃ a ∈ Finset.Ico L (2*L), d ∣ a ∧ a ∉ history j := by
      by_cases he : d = 1
      · subst d
        obtain ⟨a,ha,_,hau⟩ := hw 2 (by decide)
        exact ⟨a,ha,one_dvd _,hau⟩
      · exact hw d (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨a,ha,hda,hau⟩ := hex
    have hal := Finset.mem_Ico.mp ha
    have hle := unused_digit_candidate (show 0 < a by omega) hau hd hd0 hda
    rw [hj] at hle
    omega
  exact fixed_of_initial_bound ht hbound

end A218468

namespace A218468

open OMA.S_oeis_a218468

def selfDivides (a : ℕ) : Prop :=
  ∃ d ∈ Nat.digits 10 a, 0 < d ∧ d ∣ a

noncomputable def cleanDigits (k : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (paddedDigits k (insert 0 S)).filter (fun a => ¬ selfDivides a)

theorem upper_predecessor {k q t x i : ℕ}
    (hx : 10^k ≤ x) (hqt : q ≤ t+1)
    (hfirst : ∀ i < q, term i < 2*10^k)
    (hmin : ∀ n < t, ¬ covers n (10^k))
    (hi : i ∈ upperVisits q x (10^k)) :
    term (i-1) ∈ paddedDigits k (insert 0 (saturated q x (10^k))) := by
  classical
  let L := (10:ℕ)^k
  obtain ⟨hi, hxval, _⟩ := Finset.mem_filter.mp (show i ∈ upperVisits q x L from hi)
  obtain ⟨hi1, hiq⟩ := Finset.mem_Ico.mp hi
  let j := i-1
  have hji : j+1 = i := by dsimp [j]; omega
  have hjq : j < q := by omega
  have hjt : j < t := by omega
  have hmissing := hmin j hjt
  unfold covers at hmissing
  push Not at hmissing
  obtain ⟨m, hm0, hmL, hmu⟩ := hmissing
  have hno : 1 ∉ Nat.digits 10 (term j) := by
    intro hone
    have hle := unused_digit_candidate hm0 hmu hone
      (by decide : 0 < (1:ℕ)) (one_dvd _)
    rw [hji] at hle
    omega
  have hlow : term j < L := by
    by_contra! hlo
    exact hno (upper_has_one hlo (hfirst _ hjq))
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlow, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · simp [hd0]
  have hd0' : 0 < d := Nat.pos_of_ne_zero hd0
  have hd1 : d ≠ 1 := fun he => hno (he ▸ hd)
  have hd10 := Nat.digits_lt_base (by decide : 1 < (10:ℕ)) hd
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
  intro u hu hdu
  by_contra hnot
  have hub := Finset.mem_Ico.mp hu
  have huj : u ∉ history j := fun h => by
    obtain ⟨a, haj, hae⟩ := mem_history.mp h
    exact hnot (mem_history.mpr ⟨a, by omega, hae⟩)
  have hle := unused_digit_candidate (show 0 < u by omega) huj hd hd0' hdu
  rw [hji] at hle
  omega

theorem upper_visits_clean_bound {k q t x : ℕ}
    (hx : 10^k ≤ x) (hqt : q ≤ t+1)
    (hfirst : ∀ i < q, term i < 2*10^k)
    (hmin : ∀ n < t, ¬ covers n (10^k)) :
    (upperVisits q x (10^k)).card ≤
      (cleanDigits k (saturated q x (10^k))).card + (saturated q x (10^k)).card := by
  classical
  let L := (10:ℕ)^k
  let S := saturated q x L
  let U := upperVisits q x L
  let Used (i : ℕ) : Prop := selfDivides (term (i-1))
  have hp : ∀ i ∈ U, term (i-1) ∈ paddedDigits k (insert 0 S) :=
    fun _ h => upper_predecessor hx hqt hfirst hmin h
  have hu (i : ℕ) (hi : i ∈ U) : 1 ≤ i ∧ x ≤ term i := by
    have h := Finset.mem_filter.mp (show i ∈ upperVisits q x L from hi)
    exact ⟨(Finset.mem_Ico.mp h.1).1,h.2.1⟩
  have hU : (U.filter (fun i => ¬ Used i)).card ≤ (cleanDigits k S).card := by
    apply Finset.card_le_card_of_injOn (fun i => term (i-1))
    · intro i hi
      obtain ⟨hi, hn⟩ := Finset.mem_filter.mp (show i ∈ U.filter (fun i => ¬ Used i) from hi)
      change term (i-1) ∈ cleanDigits k S
      unfold cleanDigits
      exact Finset.mem_filter.mpr ⟨hp _ hi, hn⟩
    · intro i hi j hj he
      have hi0 := (hu i (Finset.mem_filter.mp (show i ∈ U.filter (fun p => ¬ Used p) from hi)).1).1
      have hj0 := (hu j (Finset.mem_filter.mp (show j ∈ U.filter (fun p => ¬ Used p) from hj)).1).1
      have he' := injective_term he
      omega
  let V := U.filter Used
  have hd (i : V) : ∃ d ∈ S, d ∈ Nat.digits 10 (term (i.val-1)) ∧ 0 < d ∧ d ∣ term (i.val-1) := by
    obtain ⟨d,hd,hdp,hdd⟩ := (Finset.mem_filter.mp i.property).2
    have hm := (Finset.mem_filter.mp (hp _ (Finset.mem_filter.mp i.property).1)).2 d hd
    exact ⟨d,(Finset.mem_insert.mp hm).resolve_left (by omega),hd,hdp,hdd⟩
  choose d hds hdd using hd
  have separated (i j : V) (hij : i.val<j.val) : d i ≠ d j := by
    intro h
    have hi := hu i.val (Finset.mem_filter.mp i.property).1
    have hj := hu j.val (Finset.mem_filter.mp j.property).1
    have hjp := Finset.mem_range.mp
      (Finset.mem_filter.mp (hp _ (Finset.mem_filter.mp j.property).1)).1
    have hn : term (j.val-1) ∉ history (i.val-1) := by
      intro hm
      obtain ⟨e,he,ht⟩ := mem_history.mp hm
      have := injective_term ht
      omega
    obtain ⟨hdig,hd0,_⟩ := hdd i
    have hdvd := (hdd j).2.2
    rw [← h] at hdvd
    have hs := unused_digit_candidate (history_pos _) hn hdig hd0 hdvd
    rw [show i.val-1+1=i.val by omega] at hs
    exact (not_le_of_gt (hjp.trans_le hx)) (hi.2.trans hs)
  have hV : V.card ≤ S.card := by
    apply Finset.card_le_card_of_injective (f := fun i : V => (⟨d i,hds i⟩ : S))
    intro i j he
    have he' := congrArg Subtype.val he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (separated i j h he').elim
    · exact Subtype.ext h
    · exact (separated j i h he'.symm).elim
  have hsplit := Finset.card_filter_add_card_filter_not (s:=U) Used
  change V.card + (U.filter (fun i => ¬ Used i)).card = U.card at hsplit
  change U.card ≤ (cleanDigits k S).card + S.card
  omega

end A218468

namespace A218468

def suffixDigits (S : Finset ℕ) (shift : ℕ) (oddOnly : Bool) : Finset ℕ :=
  (paddedDigits 3 (insert 0 S)).filter fun v =>
    (oddOnly → v%2=1) ∧ ∀ d ∈ Nat.digits 10 v, d ≠ 0 → d ≠ 7 → ¬ d ∣ (1000*shift+v)

theorem splits_digits (u v : ℕ) (hv : v < 1000) :
    (∀ d ∈ Nat.digits 10 u, d ∈ Nat.digits 10 (v+1000*u)) ∧
      ∀ d ∈ Nat.digits 10 v, d ∈ Nat.digits 10 (v+1000*u) := by
  by_cases hu : u=0
  · subst u
    simp
  have hl : (Nat.digits 10 v).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide) _).mpr hv
  have he := Nat.digits_append_zeroes_append_digits
    (b:=10) (n:=v) (m:=u) (k:=3-(Nat.digits 10 v).length)
      (by decide) (Nat.pos_of_ne_zero hu)
  have ht : (Nat.digits 10 v).length + (3-(Nat.digits 10 v).length) = 3 := by omega
  rw [ht] at he
  change _ = Nat.digits 10 (v+1000*u) at he
  rw [← he]
  exact ⟨fun _ h => List.mem_append_right _ h,
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)⟩

theorem clean_split {k a : ℕ} {S : Finset ℕ} (ha : a ∈ cleanDigits (k+3) S) :
    a/1000 ∈ paddedDigits k (insert 0 S) ∧
      a%1000 ∈ suffixDigits S (a/1000%9) (decide (2 ∈ Nat.digits 10 (a/1000))) := by
  classical
  let u := a/1000
  let v := a%1000
  have hd : v+1000*u = a := Nat.mod_add_div _ _
  have hv : v<1000 := Nat.mod_lt _ (by decide)
  have hdig := splits_digits u v hv
  rw [hd] at hdig
  obtain ⟨hm, hnd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hl, hdigit⟩ := Finset.mem_filter.mp hm
  have hu : u<10^k := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr
    simpa [pow_add] using Finset.mem_range.mp hl
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, fun d h => hdigit d (hdig.1 d h)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hv, fun d h => hdigit d (hdig.2 d h)⟩, ?_⟩⟩
  constructor
  · intro htwo
    have hd2 := hdig.1 2 (of_decide_eq_true htwo)
    have hn : ¬ 2 ∣ a := fun h => hnd ⟨2,hd2,by decide,h⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  · intro d hdv hd0 hd7 h
    have hpos := Nat.pos_of_ne_zero hd0
    have hd10 := Nat.digits_lt_base (by decide : 1 < (10:ℕ)) hdv
    have h9K : d ∣ 9000 := by interval_cases d <;> first | contradiction | decide
    have hmul : d ∣ 9000*(u/9) := dvd_mul_of_dvd_left h9K _
    have he : a = (1000*(u%9)+v) + 9000*(u/9) := by
      have h9 := Nat.mod_add_div u 9
      omega
    exact hnd ⟨d,hdig.2 d hdv,hpos, he ▸ dvd_add h hmul⟩

theorem cleanDigits_le_suffix_sum (k : ℕ) (S : Finset ℕ) :
    (cleanDigits (k+3) S).card ≤
      ∑ u ∈ paddedDigits k (insert 0 S),
        (suffixDigits S (u%9) (decide (2 ∈ Nat.digits 10 u))).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun a => (⟨a/1000,a%1000⟩ : Σ _ : ℕ, ℕ))
  · intro a ha
    exact Finset.mem_sigma.mpr (clean_split ha)
  · intro a ha b hb h
    have hd : a/1000 = b/1000 := congrArg Sigma.fst h
    have hm : a%1000 = b%1000 := by
      let snd (p : Σ _ : ℕ, ℕ) := p.2
      exact congrArg snd h
    have h₁ := Nat.mod_add_div a 1000
    have h₂ := Nat.mod_add_div b 1000
    omega

theorem cleanDigits_le_suffix_card (k : ℕ) (S : Finset ℕ) (M : ℕ)
    (hM : ∀ r < 9, (suffixDigits S r false).card ≤ M) :
    (cleanDigits (k+3) S).card ≤ (S.card+1)^k*M := by
  classical
  have hm (a : ℕ) : (suffixDigits S (a%9) (decide (2 ∈ Nat.digits 10 a))).card ≤ M := by
    have h : suffixDigits S (a%9) (decide (2 ∈ Nat.digits 10 a)) ⊆ suffixDigits S (a%9) false := by
      intro v hv
      obtain ⟨hv,_,hd⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv,by simp,hd⟩
    exact (Finset.card_le_card h).trans (hM _ (Nat.mod_lt _ (by decide)))
  calc
    (cleanDigits (k+3) S).card ≤ ∑ u ∈ paddedDigits k (insert 0 S),
      (suffixDigits S (u%9) (decide (2 ∈ Nat.digits 10 u))).card := cleanDigits_le_suffix_sum k S
    _ ≤ ∑ _u ∈ paddedDigits k (insert 0 S), M := Finset.sum_le_sum (fun i _ => hm i)
    _ = (paddedDigits k (insert 0 S)).card*M := by simp
    _ ≤ ((insert 0 S).card)^k*M := Nat.mul_le_mul_right _ (padded_digits_card _ (Finset.mem_insert_self ..))
    _ ≤ (S.card+1)^k*M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_insert_le _ _) _)

end A218468

namespace A218468

def suffixAllowed (S : Finset ℕ) (shift : ℕ) (oddOnly : Bool) (v : ℕ) : Prop :=
  (∀ d ∈ Nat.digits 10 v, d ∈ insert 0 S) ∧
  (oddOnly → v%2=1) ∧ ∀ d ∈ Nat.digits 10 v, d ≠ 0 → d ≠ 7 → ¬ d ∣ (1000*shift+v)

instance suffixAllowedDec (S : Finset ℕ) (shift : ℕ) (oddOnly : Bool) (v : ℕ) :
    Decidable (suffixAllowed S shift oddOnly v) := inferInstanceAs
  (Decidable ((∀ d ∈ Nat.digits 10 v, d ∈ insert 0 S) ∧
  (oddOnly → v%2=1) ∧ ∀ d ∈ Nat.digits 10 v, d ≠ 0 → d ≠ 7 → ¬ d ∣ (1000*shift+v)))

def suffixCount (B : ℕ) (S : Finset ℕ) (shift : ℕ) (oddOnly : Bool) : Nat :=
  (List.range B).countP (fun v => decide (suffixAllowed S shift oddOnly v))

theorem suffixCount_eq (S : Finset ℕ) (shift : ℕ) (oddOnly : Bool) :
    (suffixDigits S shift oddOnly).card = suffixCount 1000 S shift oddOnly := by
  have he : suffixDigits S shift oddOnly = ((List.range 1000).toFinset).filter (suffixAllowed S shift oddOnly) := by
    ext v
    simp only [suffixDigits,paddedDigits,suffixAllowed,Finset.mem_filter,List.mem_toFinset,
      Finset.mem_range,List.mem_range]
    aesop
  rw [he, List.Nodup.card_eq_countP (List.nodup_range)]
  rfl

end A218468

namespace A218468

open OMA.S_oeis_a218468

instance digitClosedDec (S : Finset ℕ) : Decidable (DigitClosed S) := inferInstanceAs
  (Decidable (S ⊆ Finset.Icc 2 9 ∧ ∀ e ∈ Finset.Icc 2 9, ∀ d ∈ S, d ∣ e → e ∈ S))

theorem as_digitSet {S : Finset ℕ} (hs : S ⊆ Finset.Icc 2 9) :
    ∃ T : Finset (Fin 8), digitSet T = S := by
  let T : Finset (Fin 8) := Finset.univ.filter fun i => i.val+2 ∈ S
  refine ⟨T,?_⟩
  ext d
  rw [digitSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro hd
    have h := Finset.mem_Icc.mp (hs hd)
    refine ⟨⟨d-2,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, ?_⟩
    · change d-2+2 ∈ S
      simpa [show d-2+2=d by omega] using hd
    · change d-2+2=d
      omega

theorem suffix_odd_subset (S : Finset ℕ) (r : ℕ) (b : Bool) :
    suffixDigits S r b ⊆ suffixDigits S r false := by
  intro v hv
  obtain ⟨hv,_,hd⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hv,by simp,hd⟩

def lookupCounts (normal odd : List ℕ) (r : ℕ) (b : Bool) : ℕ :=
  (if b then odd else normal)[r]!

def prefixBound (S : Finset ℕ) (normal odd : List ℕ) (useOdd : Bool) : ℕ :=
  ∑ a ∈ paddedDigits 2 (insert 0 S),
    lookupCounts normal odd (a%9) (useOdd && decide (2 ∈ Nat.digits 10 a))

theorem prefixBound_spec (S : Finset ℕ) (normal odd : List ℕ) (useOdd : Bool)
    (hc : ∀ r < 9, ∀ b : Bool, useOdd = true ∨ b = false →
      suffixCount 1000 S r b ≤ lookupCounts normal odd r b) :
    (cleanDigits 5 S).card ≤ prefixBound S normal odd useOdd := by
  classical
  apply (cleanDigits_le_suffix_sum 2 S).trans
  unfold prefixBound
  apply Finset.sum_le_sum
  intro a _
  by_cases hb : useOdd = true
  · simp only [hb, Bool.true_and]
    rw [suffixCount_eq]
    exact hc _ (Nat.mod_lt _ (by decide)) _ (Or.inl hb)
  · have he : useOdd = false := by cases useOdd <;> simp_all
    simp only [he, Bool.false_and]
    apply (Finset.card_le_card (suffix_odd_subset _ _ _)).trans
    rw [suffixCount_eq]
    exact hc _ (Nat.mod_lt _ (by decide)) false (Or.inr rfl)

def edgeFive (s : ℕ) : ℕ :=
  [199100,198750,197550,194100,188100,177200,158750,131250,100000][s]!

def fiveCapacity (S : Finset ℕ) : ℤ :=
  residueCount (edgeFive (S.card-1)-1) S - residueCount (edgeFive S.card-1) S

def FitsFive (S : Finset ℕ) : Prop :=
  (((S.card+1)^5 : ℕ) : ℤ) < fiveCapacity S ∨
    (((cleanDigits 5 S).card+S.card : ℕ) : ℤ) < fiveCapacity S

theorem fiveP {S : Finset ℕ} (normal odd : List ℕ) (useOdd : Bool)
    (hb : ∀ r < 9, ∀ b : Bool, useOdd=true ∨ b=false →
      suffixCount 1000 S r b ≤ lookupCounts normal odd r b := by
        intro r hr b; interval_cases r <;> cases b <;> decide +kernel)
    (hcap : ((prefixBound S normal odd useOdd + S.card : ℕ) : ℤ) < fiveCapacity S := by decide +kernel) :
    FitsFive S := by
  apply Or.inr
  apply lt_of_le_of_lt _ hcap
  exact Int.ofNat_le.mpr (Nat.add_le_add_right (prefixBound_spec S normal odd useOdd hb) _)

def highBound (s j : ℕ) : ℕ :=
  if 7 ≤ s then (s+1)^(j+3) * (if s=8 then 336 else 292) + s else (s+1)^(j+6)

def midEdge (s : ℕ) : ℕ := [1963,1955,1944,1923,1877,1773,1561,1326,1000][s]!

def midWidth (s : ℕ) : ℕ := midEdge (s-1)-midEdge s

theorem highBound_step (s j : ℕ) (hs : s ≤ 8) :
    highBound s (j+1) ≤ 10 * highBound s j := by
  have hl : s+1 ≤ 10 := by omega
  unfold highBound
  by_cases h : 7 ≤ s
  · simp only [h, if_true]
    rw [show j+1+3=j+3+1 by omega, pow_succ]
    have he : (s+1)^(j+3)*(s+1) ≤ (s+1)^(j+3)*10 :=
      Nat.mul_le_mul_left _ hl
    have hh := Nat.mul_le_mul_right (if s=8 then 336 else 292) he
    calc
      _ ≤ (s+1)^(j+3)*10*(if s=8 then 336 else 292)+s := Nat.add_le_add_right hh s
      _ ≤ 10*((s+1)^(j+3)*(if s=8 then 336 else 292)+s) := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
        rw [Nat.mul_comm ((s+1)^(j+3)) 10]
        omega
  · simp only [h, if_false]
    rw [show j+1+6=j+6+1 by omega, pow_succ, Nat.mul_comm 10]
    exact Nat.mul_le_mul_left _ hl

theorem highRoom (s j : ℕ) (hs : 1 ≤ s) (hs8 : s ≤ 8) :
    highBound s j < minResidues s * (midWidth s * 10^(j+3) / 2520 - 2) := by
  induction j with
  | zero => interval_cases s <;> decide
  | succ j ih =>
    let a := midWidth s*10^(j+3)
    have ha : 10*(a/2520-2) ≤ 10*a/2520-2 := by omega
    have hmul := Nat.mul_le_mul_left (minResidues s) ha
    calc
      highBound s (j+1) ≤ 10*highBound s j := highBound_step _ _ hs8
      _ < 10*(minResidues s*(a/2520-2)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ minResidues s*(10*a/2520-2) := by simpa only [mul_left_comm 10] using hmul
      _ = minResidues s*(midWidth s*10^(j+1+3)/2520-2) := by
        rw [show j+1+3=j+3+1 by omega, pow_succ]
        simp [a, mul_comm, mul_left_comm]

theorem fiveFixed
    (hall : ∀ S : Finset ℕ, DigitClosed S → S.Nonempty → FitsFive S) :
    term (2*10^5-1) = 2*10^5 := by
  apply fixed_from_stages 5 (by decide)
  intro q t hqt hfirst hmin
  apply eliminate_saturation (10^5) q (by decide) edgeFive
  · intro s hs h8
    interval_cases s <;> decide
  · intro s hs h8 hsc
    let S := saturated q (edgeFive s) (10^5)
    have hc : S.card=s := hsc
    have hL : 10^5 ≤ edgeFive s := by interval_cases s <;> decide
    have hx : 0 < edgeFive s := by omega
    have hxy : edgeFive s ≤ edgeFive (s-1) := by interval_cases s <;> decide
    have hcap := eligibleInterval_eq (edgeFive s) (edgeFive (s-1)) hx hxy S
    have hpos : fiveCapacity S = (eligibleInterval (edgeFive s) (edgeFive (s-1)) S).card := by
      simpa [fiveCapacity,hc] using hcap.symm
    have hd := hall S (saturated_closed ..) (Finset.card_pos.mp (hc.symm ▸ hs))
    unfold FitsFive at hd
    rw [hpos] at hd
    rcases hd with h | h
    · exact (upper_visit_count hL hqt hfirst hmin).trans_lt (Int.ofNat_lt.mp h)
    · exact (upper_visits_clean_bound hL hqt hfirst hmin).trans_lt (Int.ofNat_lt.mp h)

set_option maxHeartbeats 2000000 in
theorem sixUp
    (resTable : ∀ T : Finset (Fin 8), (minResidues T.card : ℤ) ≤ residueCount 2520 (digitSet T))
    (suffixMax : ∀ S : Finset ℕ, DigitClosed S → 7 ≤ S.card →
       ∀ r < 9, (suffixDigits S r false).card ≤ if S.card=8 then 336 else 292)
    (j : ℕ) : term (2*10^(j+6)-1) = 2*10^(j+6) := by
  let L := (10:ℕ)^(j+6)
  let B := (10:ℕ)^(j+3)
  have hc : L=1000*B := by
    dsimp [L,B]
    rw [show j+6=j+3+3 by omega,pow_add]
    norm_num [mul_comm]
  have hb : 0 < B := by dsimp [B]; positivity
  have hL : 1 < L := by omega
  apply fixed_from_stages (j+6) hL
  intro q t hqt hfirst hmin
  let edge (s : ℕ) := midEdge s * B
  have hEdges (s : ℕ) (hs : 1 ≤ s) (h8 : s ≤ 8) :
      1000 ≤ midEdge s ∧ midEdge s ≤ midEdge (s-1) ∧ midEdge (s-1) ≤ 2000 := by
    interval_cases s <;> decide
  apply eliminate_saturation L q hL edge
  · intro s hs h8
    have he := hEdges s hs h8
    have := Nat.mul_le_mul_right B he.1
    have := Nat.mul_le_mul_right B he.2.1
    have := Nat.mul_le_mul_right B he.2.2
    dsimp [edge]
    omega
  · intro s hs h8 hcard
    have hx : L ≤ edge s := by
      rw [hc]
      exact Nat.mul_le_mul_right B (hEdges s hs h8).1
    let S := saturated q (edge s) L
    have hcS : S.card=s := hcard
    have hd : DigitClosed S := saturated_closed ..
    have hquant : (upperVisits q (edge s) L).card ≤ highBound s j := by
      by_cases h : 7 ≤ s
      · have hm : (cleanDigits (j+6) S).card ≤
            (S.card+1)^(j+3)*(if S.card=8 then 336 else 292) := by
          rw [show j+6=j+3+3 by omega]
          exact cleanDigits_le_suffix_card (j+3) S _ (suffixMax S hd (by simpa [hcS]))
        have hn := upper_visits_clean_bound hx hqt hfirst hmin
        change (upperVisits q (edge s) L).card ≤ (cleanDigits (j+6) S).card+S.card at hn
        unfold highBound
        rw [if_pos h]
        rw [hcS] at hm hn
        exact hn.trans (Nat.add_le_add_right hm _)
      · have hn := upper_visit_count hx hqt hfirst hmin
        change (upperVisits q (edge s) L).card ≤ (S.card+1)^(j+6) at hn
        rw [hcS] at hn
        unfold highBound
        rw [if_neg h]
        exact hn
    have hblocks : edge (s-1)-edge s = midWidth s*B := by
      dsimp [edge,midWidth]
      rw [Nat.sub_mul]
    have hlower : minResidues s * (midWidth s*B/2520-2) ≤
        (eligibleInterval (edge s) (edge (s-1)) S).card := by
      have hl := residue_lower resTable hd.1
      rw [hcS] at hl
      have hb := block_card hd.1 (edge s) (edge (s-1))
      rw [hblocks] at hb
      exact (Nat.mul_le_mul_right _ hl).trans hb
    exact hquant.trans_lt ((highRoom s j hs h8).trans_le hlower)

end A218468

namespace A218468

def flags (a b c d e f g h : Bool) : Finset (Fin 8) :=
  ((if a then ([(0 : Fin 8)]) else []) ++ (if b then ([(1 : Fin 8)]) else []) ++
   (if c then ([(2 : Fin 8)]) else []) ++ (if d then ([(3 : Fin 8)]) else []) ++
   (if e then ([(4 : Fin 8)]) else []) ++ (if f then ([(5 : Fin 8)]) else []) ++
   (if g then ([(6 : Fin 8)]) else []) ++ (if h then ([(7 : Fin 8)]) else [])).toFinset

theorem flags_cover (S : Finset (Fin 8)) :
    flags (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))
      (decide (4 ∈ S)) (decide (5 ∈ S)) (decide (6 ∈ S)) (decide (7 ∈ S)) = S := by
  ext x
  fin_cases x <;> simp [flags]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem residue_flags (a b c d e f g h : Bool) :
    (minResidues (flags a b c d e f g h).card : ℤ) ≤
      residueCount 2520 (digitSet (flags a b c d e f g h)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    decide +kernel

theorem residue_table_verified (S : Finset (Fin 8)) :
    (minResidues S.card : ℤ) ≤ residueCount 2520 (digitSet S) := by
  rw [← flags_cover S]
  exact residue_flags _ _ _ _ _ _ _ _

end A218468

/- The suffix tables below count admissible three-digit suffixes.
Every row is checked by kernel reduction. The exceptional predecessor bound
allows the fixed-point proof to use these counts for all exponents at least five. -/
namespace A218468

theorem fiveL {S : Finset ℕ}
    (h : (((S.card+1)^5 : ℕ) : ℤ) < fiveCapacity S := by decide +kernel) : FitsFive S := Or.inl h

def FitsSix (S : Finset ℕ) : Prop :=
  7 ≤ S.card → ∀ r < 9, (suffixDigits S r false).card ≤ if S.card=8 then 336 else 292

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem flags_bounds (a b c d e f g h : Bool) :
    let S := digitSet (flags a b c d e f g h)
    DigitClosed S → S.Nonempty → FitsFive S ∧ FitsSix S := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    dsimp only <;> intro hc hn <;>
    first | exact absurd hc (by decide) | exact absurd hn (by decide) | refine ⟨?_, ?_⟩
  all_goals try (intro h7; first | exact absurd h7 (by decide) |
    (intro r hr; rw [suffixCount_eq]; interval_cases r <;> decide +kernel))
  exacts [fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveP [88, 93, 90, 85, 97, 98, 94, 102, 102] [] false,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveL,
    fiveP [77, 75, 72, 78, 77, 80, 80, 84, 83] [] false,
    fiveL,
    fiveL,
    fiveL,
    fiveP [56, 53, 69, 59, 56, 68, 62, 60, 71] [] false,
    fiveL,
    fiveP [68, 84, 73, 71, 77, 78, 70, 82, 81] [] false,
    fiveP [66, 66, 67, 66, 66, 67, 66, 66, 67] [] false,
    fiveP [128, 129, 129, 125, 129, 133, 130, 136, 140] [] false,
    fiveL,
    fiveL,
    fiveL,
    fiveP [82, 78, 77, 83, 86, 82, 85, 83, 89] [] false,
    fiveL,
    fiveP [53, 55, 65, 56, 64, 61, 55, 66, 66] [] false,
    fiveP [65, 66, 65, 65, 66, 65, 65, 66, 65] [] false,
    fiveP [133, 135, 131, 130, 141, 132, 135, 140, 141] [] false,
    fiveL,
    fiveP [45, 45, 53, 56, 52, 45, 52, 56, 55] [] false,
    fiveP [56, 56, 56, 56, 56, 56, 56, 56, 56] [] false,
    fiveP [118, 118, 117, 123, 122, 118, 121, 123, 128] [] false,
    fiveP [32, 31, 34, 32, 31, 34, 32, 31, 34] [] false,
    fiveP [83, 85, 98, 90, 90, 90, 89, 94, 98] [] false,
    fiveP [97, 98, 98, 97, 98, 98, 97, 98, 98] [] false,
    fiveP [182, 186, 185, 183, 188, 182, 184, 189, 194] [] false,
    fiveL,
    fiveP [54, 74, 104, 57, 81, 107, 60, 83, 107] [] false,
    fiveP [67, 121, 87, 70, 118, 92, 73, 121, 96] [] false,
    fiveP [135, 160, 156, 132, 164, 164, 141, 169, 168] [] false,
    fiveP [33, 73, 89, 36, 69, 89, 39, 71, 88] [] false,
    fiveP [96, 98, 138, 99, 101, 137, 102, 105, 140] [] false,
    fiveP [105, 147, 129, 108, 140, 134, 107, 145, 137] [] false,
    fiveP [192, 205, 211, 189, 205, 215, 194, 212, 222] [] false,
    fiveP [95, 116, 128, 98, 125, 124, 97, 127, 129] [] false,
    fiveP [205, 223, 209, 202, 229, 210, 207, 228, 219] [] false,
    fiveP [142, 155, 177, 149, 160, 169, 148, 164, 177] [] false,
    fiveP [271, 287, 283, 272, 289, 280, 273, 290, 292] [] false,
    fiveP [15, 16, 18, 15, 16, 18, 15, 16, 18] [] false,
    fiveP [64, 64, 76, 65, 75, 71, 66, 73, 75] [] false,
    fiveP [76, 77, 76, 76, 77, 76, 76, 77, 76] [] false,
    fiveP [155, 159, 157, 154, 167, 157, 161, 162, 165] [] false,
    fiveP [32, 31, 34, 32, 31, 34, 32, 31, 34] [] false,
    fiveP [96, 96, 109, 101, 103, 102, 102, 103, 109] [] false,
    fiveP [110, 111, 111, 110, 111, 111, 110, 111, 111] [] false,
    fiveP [208, 214, 213, 211, 218, 211, 214, 215, 222] [] false,
    fiveP [119, 130, 151, 120, 141, 146, 121, 139, 150] [] false,
    fiveP [240, 256, 251, 239, 264, 251, 246, 259, 259] [] false,
    fiveP [170, 173, 200, 175, 180, 193, 176, 180, 200] [] false,
    fiveP [312, 326, 327, 315, 330, 325, 318, 327, 336] [192, 198, 197, 192, 196, 196, 195, 195, 202] true]

theorem table_bounds (S : Finset ℕ) (hc : DigitClosed S) (hne : S.Nonempty) :
    FitsFive S ∧ FitsSix S := by
  obtain ⟨T,hT⟩ := as_digitSet hc.1
  have ht := flags_cover T
  rw [← hT, ← ht] at hc hne ⊢
  exact flags_bounds _ _ _ _ _ _ _ _ hc hne

end A218468

namespace A218468Simulation

structure State where
  term : Nat
  used : Nat
  pointers : List Nat
deriving DecidableEq

def initial : State := ⟨1, 2, List.range 10⟩

def advance (used : Nat) (digit : Nat) : Nat → Nat → Nat
  | 0, head => head
  | fuel+1, head => if used.testBit head then advance used digit fuel (head+digit) else head

def visit (s : State) (fuel cap : Nat) : State :=
  let (value, pointers) := (Nat.digits 10 s.term).foldl
      (fun (best, ps) d =>
        if d = 0 then (best, ps)
        else
          let a := advance s.used d fuel (ps[d]?.getD d)
          (min best a, ps.set d a)) (cap, s.pointers)
  ⟨value, s.used ||| 2^value, pointers⟩

def run : Nat → State
  | 0 => initial
  | n+1 => visit (run n) (n+2) (9*(n+2)+1)


end A218468Simulation
namespace A218468Simulation

open OMA.S_oeis_a218468

def Good (n d p : Nat) : Prop :=
  0 < p ∧ d ∣ p ∧ ∀ m, 0 < m → d ∣ m → m < p → m ∈ history n

def PointersGood (n : Nat) (ps : List Nat) : Prop :=
  ps.length = 10 ∧ ∀ d, 0 < d → d < 10 → Good n d (ps[d]?.getD d)

def Encodes (n used : Nat) : Prop := ∀ m, used.testBit m = true ↔ m ∈ history n

theorem history_length (n : Nat) : (history n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (next (history n) :: history n).length = n+1+1
      simp [ih]

theorem small_unused_multiple (n d : Nat) (hd : 0 < d) :
    ∃ a, 0 < a ∧ d ∣ a ∧ a ∉ history n ∧ a ≤ d*(n+2) := by
  classical
  by_contra! h
  have hc : (Finset.Icc 1 (n+2)).card ≤ (history n).toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i => d*i)
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have hpos : 0 < d*i := Nat.mul_pos hd (by omega)
      apply List.mem_toFinset.mpr
      by_contra hnot
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left d hi2)) (h _ hpos (dvd_mul_right _ _) hnot)
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hd he
  have hcard := List.toFinset_card_le (history n)
  rw [history_length] at hcard
  rw [Nat.card_Icc] at hc
  omega

theorem bump_good {n d p : Nat} (hg : Good n d p) (hp : p ∈ history n) :
    Good n d (p+d) := by
  refine ⟨Nat.lt_of_lt_of_le hg.1 (Nat.le_add_right _ _), dvd_add hg.2.1 (dvd_refl _), ?_⟩
  intro m hm hd hmp
  by_cases hlt : m < p
  · exact hg.2.2 m hm hd hlt
  have hme : m = p := by
    by_contra hne
    have hpos : 0 < m-p := by omega
    have hsmall := Nat.le_of_dvd hpos (Nat.dvd_sub hd hg.2.1)
    omega
  rwa [hme]

theorem advance_correct {n used d : Nat} (he : Encodes n used) :
    ∀ fuel p, Good n d p →
      (∃ m, p ≤ m ∧ m ≤ p+d*fuel ∧ d ∣ m ∧ m ∉ history n) →
      Good n d (advance used d fuel p) ∧ advance used d fuel p ∉ history n := by
  intro fuel
  induction fuel with
  | zero =>
      intro p hg ⟨m,hpm,hmp,_,hnot⟩
      have hme : m=p := by simp at hmp; omega
      subst m
      exact ⟨hg,hnot⟩
  | succ fuel ih =>
      intro p hg ⟨m,hpm,hmp,hd,hnot⟩
      by_cases hp : used.testBit p = true
      · have hp' := (he p).mp hp
        have hpos : 0 < m-p := by
          by_contra! h
          have hme : m=p := by omega
          exact hnot (hme ▸ hp')
        have hsmall := Nat.le_of_dvd hpos (Nat.dvd_sub hd hg.2.1)
        have hm : p+d ≤ m := by omega
        have hb : m ≤ p+d+d*fuel := by rw [Nat.mul_succ] at hmp; omega
        simpa only [advance, hp, if_true] using ih _ (bump_good hg hp') ⟨m,hm,hb,hd,hnot⟩
      · simp only [advance, hp]
        exact ⟨hg,fun h => hp ((he p).mpr h)⟩

theorem digit_choice {n used d p : Nat} (he : Encodes n used) (hd : 0 < d) (hg : Good n d p) :
    Good n d (advance used d (n+2) p) ∧ advance used d (n+2) p ∉ history n ∧
      advance used d (n+2) p ≤ d*(n+2) := by
  obtain ⟨m,hm0,hmd,hmnot,hmle⟩ := small_unused_multiple n d hd
  have hpm : p ≤ m := by
    by_contra! h
    exact hmnot (hg.2.2 m hm0 hmd h)
  obtain ⟨hg',hnot⟩ := advance_correct he (n+2) p hg ⟨m,hpm,by omega,hmd,hmnot⟩
  refine ⟨hg',hnot,?_⟩
  by_contra! h
  exact hmnot (hg'.2.2 m hm0 hmd (hmle.trans_lt h))

theorem pointers_set {n : Nat} {ps : List Nat} {d a : Nat}
    (hp : PointersGood n ps) (_hd : 0 < d) (h10 : d < 10) (hg : Good n d a) :
    PointersGood n (ps.set d a) := by
  refine ⟨by simpa using hp.1, ?_⟩
  intro e he he10
  by_cases h : d=e
  · subst e
    rw [List.getElem?_set_self (by rw [hp.1]; exact h10)]
    simpa using hg
  · rw [List.getElem?_set_ne h]
    exact hp.2 e he he10

def FoldOK (n : Nat) (ds : List Nat) (w : Nat × List Nat) : Prop :=
  PointersGood n w.2 ∧
    (w.1 = 9*(n+2)+1 ∨
      (0 < w.1 ∧ w.1 ∉ history n ∧ ∃ d ∈ ds, 0 < d ∧ d ∣ w.1)) ∧
    ∀ d ∈ ds, 0 < d → ∀ m, 0 < m → m ∉ history n → d ∣ m → w.1 ≤ m

def consume (used n : Nat) (w : Nat × List Nat) (d : Nat) : Nat × List Nat :=
  if d = 0 then w else
    let a := advance used d (n+2) (w.2[d]?.getD d)
    (min w.1 a, w.2.set d a)

theorem consume_ok {n used d : Nat} {old : List Nat} {w : Nat × List Nat}
    (he : Encodes n used) (h10 : d < 10) (hw : FoldOK n old w) :
    FoldOK n (d :: old) (consume used n w d) := by
  rcases hw with ⟨hp,hval,hmin⟩
  by_cases hd0 : d=0
  · subst d
    simp only [consume]
    refine ⟨hp, hval.imp_right (fun ⟨h1,h2,e,hem,he0,hed⟩ =>
      ⟨h1,h2,e,List.mem_cons_of_mem _ hem,he0,hed⟩), ?_⟩
    intro e he he0 m hm hmu hem
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · exact hmin e he he0 m hm hmu hem
  let a := advance used d (n+2) (w.2[d]?.getD d)
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨ha,hanot,hab⟩ := digit_choice he hd (hp.2 d hd h10)
  have hcap : a < 9*(n+2)+1 := by
    have hb := Nat.mul_le_mul_right (n+2) (show d ≤ 9 by omega)
    omega
  change FoldOK n (d :: old)
    (if d = 0 then w else (min w.1 a, w.2.set d a))
  rw [if_neg hd0]
  refine ⟨pointers_set hp hd h10 ha, ?_, ?_⟩
  · change min w.1 a = _ ∨
      (0 < min w.1 a ∧ min w.1 a ∉ history n ∧ ∃ e ∈ d::old, 0 < e ∧ e ∣ min w.1 a)
    by_cases h : a ≤ w.1
    · rw [min_eq_right h]
      exact Or.inr ⟨ha.1,hanot,d,List.mem_cons_self,hd,ha.2.1⟩
    · have hl : w.1 ≤ a := by omega
      rw [min_eq_left hl]
      rcases hval with hc | ⟨h0,hnot,e,hem,he0,hed⟩
      · omega
      · exact Or.inr ⟨h0,hnot,e,List.mem_cons_of_mem _ hem,he0,hed⟩
  · intro e he' he0 m hm hmu hem
    change min w.1 a ≤ m
    rcases List.mem_cons.mp he' with rfl | he'
    · apply (min_le_right _ _).trans
      by_contra! h
      exact hmu (ha.2.2 m hm hem h)
    · exact (min_le_left _ _).trans (hmin e he' he0 m hm hmu hem)

theorem fold_ok {n used : Nat} {ds done : List Nat} {w : Nat × List Nat}
    (he : Encodes n used) (hd : ∀ d ∈ ds, d < 10) (hw : FoldOK n done w) :
    FoldOK n (ds.reverse ++ done) (ds.foldl (consume used n) w) := by
  induction ds generalizing done w with
  | nil => simpa using hw
  | cons d ds ih =>
      have hh := ih (done := d::done) (w := consume used n w d)
        (fun e hem => hd e (List.mem_cons_of_mem _ hem))
        (consume_ok he (hd d List.mem_cons_self) hw)
      simpa [List.reverse_cons, List.append_assoc] using hh

theorem run_correct (n : Nat) :
    (run n).term = term n ∧ Encodes n (run n).used ∧ PointersGood n (run n).pointers := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_, ?_⟩
      · intro m
        change (2 : Nat).testBit m = true ↔ m ∈ [1]
        change ((2:Nat)^1).testBit m = true ↔ _
        rw [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
        exact eq_comm
      · refine ⟨by decide, ?_⟩
        intro d hd h10
        have e : ((List.range 10)[d]?.getD d) = d := by
          rw [List.getElem?_eq_getElem (by simpa)]
          simp
        change Good 0 d ((List.range 10)[d]?.getD d)
        rw [e]
        refine ⟨hd,dvd_refl _, fun m hm hdm hlt => ?_⟩
        exact False.elim ((Nat.not_le_of_gt hlt) (Nat.le_of_dvd hm hdm))
  | succ n ih =>
      rcases ih with ⟨ht,he,hp⟩
      let s := run n
      let cap := 9*(n+2)+1
      let ds := Nat.digits 10 (term n)
      let w := ds.foldl (consume s.used n) (cap,s.pointers)
      have hw : FoldOK n (ds.reverse ++ []) w :=
        fold_ok he (fun d hd => Nat.digits_lt_base (by decide : 1 < (10:Nat)) hd)
          ⟨hp,Or.inl rfl,by simp⟩
      have hdChoice := (A218468.next_eligible n).2
      obtain ⟨d,hd,hd0,hdiv⟩ := hdChoice
      obtain ⟨a,ha0,had,hau,hal⟩ := small_unused_multiple n d hd0
      have hd10 := Nat.digits_lt_base (by decide : 1 < (10:Nat)) hd
      have hac : a < cap := by
        have hb := Nat.mul_le_mul_right (n+2) (show d ≤ 9 by omega)
        dsimp [cap]
        omega
      have haw := hw.2.2 d (by simpa [ds] using hd) hd0 a ha0 hau had
      have hval : 0 < w.1 ∧ w.1 ∉ history n ∧ ∃ d ∈ ds, 0 < d ∧ d ∣ w.1 := by
        rcases hw.2.1 with h | h
        · dsimp [cap] at hac
          omega
        · simpa using h
      have hmin := hw.2.2 d (by simpa [ds] using hd) hd0 (term (n+1))
        (A218468.history_pos _) (A218468.next_eligible n).1 hdiv
      obtain ⟨e, he',he0,hed⟩ := hval.2.2
      have hmin' := A218468.unused_digit_candidate hval.1 hval.2.1 he' he0 hed
      have hvaleq := le_antisymm hmin hmin'
      have hstep : run (n+1) = ⟨w.1, s.used ||| 2^w.1, w.2⟩ := by
        change visit s (n+2) cap = _
        have hterm : s.term = term n := ht
        simp only [visit,hterm]
        rfl
      rw [hstep]
      refine ⟨hvaleq,?_,?_⟩
      · intro m
        change (s.used ||| 2^w.1).testBit m = true ↔ m ∈ history (n+1)
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, he, decide_eq_true_eq, hvaleq]
        change _ ↔ m ∈ term (n+1) :: history n
        simp [List.mem_cons, or_comm, eq_comm]
      · refine ⟨hw.1.1,?_⟩
        intro d hd h10
        obtain ⟨hc,hdiv,hgood⟩ := hw.1.2 d hd h10
        refine ⟨hc,hdiv,fun m h0 h1 h2 => ?_⟩
        exact List.mem_cons_of_mem _ (hgood m h0 h1 h2)

end A218468Simulation

namespace A218468Simulation

def exp2Loop : Nat → Nat → Nat
  | 0, n => 2^n
  | fuel+1, n =>
      if n=0 then 1
      else let a := exp2Loop fuel (n/2)
           a*a*(1+n%2)

theorem exp2Loop_eq (fuel n : Nat) : exp2Loop fuel n = 2^n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
      by_cases hn : n=0
      · simp [hn, exp2Loop]
      · rw [exp2Loop, if_neg hn, ih]
        have he : n = n/2 + n/2 + n%2 := by
          have h := Nat.div_add_mod n 2
          omega
        conv_rhs => rw [he, pow_add, pow_add]
        cases Nat.mod_two_eq_zero_or_one n with
        | inl h => simp [h]
        | inr h => simp [h]
def exp2 (n : Nat) : Nat := exp2Loop 30 n

theorem exp2_eq (n : Nat) : exp2 n = 2^n := exp2Loop_eq _ _

theorem add_unset {x i : Nat} (h : x.testBit i = false) :
    x+2^i = x ||| 2^i := by
  let p := (2:Nat)^i
  let b := x%p
  let u := (x/p)/2
  have hp : 0 < p := Nat.two_pow_pos _
  have hbit : (x/p)%2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
    change ¬ x / p % 2 = 1 at h
    omega
  have hu : x/p = 2*u := by
    have h := Nat.div_add_mod (x/p) 2
    dsimp [u]
    omega
  have hb : b < p := Nat.mod_lt _ hp
  have hpp : (2:Nat)^(i+1) = 2*p := by simp [p,pow_succ,Nat.mul_comm]
  have hx : x = 2^(i+1)*u+b := by
    have h := Nat.div_add_mod x p
    change p*(x/p)+b=x at h
    rw [hu] at h
    rw [hpp, ← h]
    ring
  have hb' : b+p < (2:Nat)^(i+1) := by rw [hpp]; omega
  have hb'' : b < (2:Nat)^(i+1) := by rw [hpp]; omega
  calc
    x+2^i = 2^(i+1)*u+(b+p) := by rw [hx,add_assoc]
    _ = (2^(i+1)*u) ||| (b+p) := Nat.two_pow_add_eq_or_of_lt hb' _
    _ = (2^(i+1)*u) ||| (b ||| p) := by
      have h := Nat.two_pow_add_eq_or_of_lt (i:=i) hb 1
      simp only [Nat.mul_one] at h
      have h' : b+p=b|||p := by
        rw [add_comm, Nat.or_comm]
        exact h
      rw [h']
    _ = x ||| 2^i := by
      rw [← Nat.or_assoc, ← Nat.two_pow_add_eq_or_of_lt hb'' u, ← hx]

def fastAdvance (used : Nat) (digit : Nat) : Nat → Nat → Nat
  | 0, head => head
  | fuel+1, head =>
      if used / exp2 head % 2 == 1 then fastAdvance used digit fuel (head+digit) else head

theorem fastAdvance_eq (used digit fuel head : Nat) :
    fastAdvance used digit fuel head = advance used digit fuel head := by
  induction fuel generalizing head with
  | zero => rfl
  | succ fuel ih =>
      rw [fastAdvance,advance,exp2_eq, Nat.testBit_eq_decide_div_mod_eq]
      simp only [beq_iff_eq, ih, decide_eq_true_eq]

def fastVisit (s : State) (fuel cap : Nat) : State :=
  let (value, pointers) := (Nat.digits 10 s.term).foldl
      (fun (best, ps) d =>
        if d = 0 then (best, ps)
        else
          let a := fastAdvance s.used d fuel (ps[d]?.getD d)
          (min best a, ps.set d a)) (cap, s.pointers)
  ⟨value, s.used + exp2 value, pointers⟩

def fastRun : Nat → State
  | 0 => initial
  | n+1 => fastVisit (fastRun n) (n+2) (9*(n+2)+1)

theorem fastRun_eq (n : Nat) : fastRun n = run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [fastRun, ih]
      change fastVisit (run n) _ _ = visit (run n) _ _
      let s := run n
      let w := (Nat.digits 10 s.term).foldl (consume s.used n) (9*(n+2)+1,s.pointers)
      simp only [fastVisit,fastAdvance_eq,exp2_eq,visit]
      change State.mk w.1 (s.used+2^w.1) w.2 = State.mk w.1 (s.used|||2^w.1) w.2
      have hw : (run (n+1)).term = w.1 := rfl
      have hval : w.1 = OMA.S_oeis_a218468.term (n+1) := hw.symm.trans (run_correct (n+1)).1
      have hbit : s.used.testBit w.1 = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [hval] at hb
        exact (A218468.next_eligible n).1 ((run_correct n).2.1 _ |>.mp hb)
      rw [add_unset hbit]

end A218468Simulation

namespace A218468

open OMA.S_oeis_a218468
open A218468Simulation

theorem fixed_of_bitmap {k r b : ℕ} (hr : 0 < r) (he : (fastRun r).used = b)
    (hterm : 10^k ≤ (fastRun r).term)
    (hmax : b < 2^(2*10^k))
    (hbits : b % 2^(10^k) = 2^(10^k)-2) :
    term (2*10^k-1) = 2*10^k := by
  let L := (10:ℕ)^k
  have henc : Encodes r b := by
    rw [← he, fastRun_eq]
    exact (run_correct r).2.1
  have hb (m : ℕ) (hm : 0 < m) (hmL : m < L) : b.testBit m = true := by
    have he' := congrArg (fun n => n.testBit m) hbits
    rw [Nat.testBit_mod_two_pow] at he'
    change (decide (m < L) && b.testBit m) = (2^L-2).testBit m at he'
    simp only [hmL, decide_true, Bool.true_and] at he'
    obtain ⟨j,hj⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
    obtain ⟨l,hl⟩ : ∃ l, L=l+1 := ⟨L-1,by omega⟩
    rw [he', hj, hl, Nat.testBit_add_one]
    have hpow : 0 < (2:ℕ)^l := Nat.two_pow_pos _
    have hdiv : ((2:ℕ)^(l+1)-2)/2 = 2^l-1 := by
      rw [pow_succ]
      omega
    rw [hdiv,Nat.testBit_two_pow_sub_one]
    simp [show j<l by omega]
  have hterm' : L ≤ term r := by
    rw [fastRun_eq, (run_correct r).1] at hterm
    exact hterm
  have hcov : covers (r-1) L := by
    intro m hm hmL
    have hm' := (henc m).mp (hb m hm hmL)
    obtain ⟨i,hi,hmi⟩ := mem_history.mp hm'
    have hi' : i < r := by
      by_contra! h
      have he : i=r := by omega
      subst i
      omega
    exact mem_history.mpr ⟨i,by omega,hmi⟩
  have hs : ∀ i ≤ r-1+1, term i < 2*L := by
    intro i hi
    by_contra! hn
    have hmem : term i ∈ history r := mem_history.mpr ⟨i,by omega,rfl⟩
    have hm := (henc _).mpr hmem
    rw [Nat.testBit_lt_two_pow (hmax.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn))] at hm
    contradiction
  exact fixed_of_initial_bound hcov hs

end A218468

/- Explicit checkpoints for the finite replay. Their transition equations
are checked by kernel reduction, and fastRun_eq connects the replay to term.
The proof for exponent four stops once the lower interval has been covered. -/
namespace A218468Simulation

def jump (count : Nat) : Nat → State → State :=
  match count with
  | 0 => fun _ s => s
  | m + 1 => fun index s => jump m (index+1) (fastVisit s (index+2) (9*(index+2)+1))

theorem run_jump (count index : Nat) :
    jump count index (fastRun index) = fastRun (index+count) := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
    change jump count (index+1) (fastRun (index+1)) = _
    rw [ih]
    congr 1
    omega

theorem step {i : Nat} {s t : State} (n : Nat) (h : fastRun i = s)
    (e : jump n i s = t := by decide +kernel) : fastRun (i+n) = t := by
  rw [← run_jump, h, e]

def reached1 : fastRun 1 = ⟨2, 0x6, [0, 2, 2, 3, 4, 5, 6, 7, 8, 9]⟩ := step 1 (i := 0) rfl
theorem observed1 : (fastRun 1).term = 2 := by rw [reached1]

def reached19 : fastRun 19 = ⟨20, 0x1ffffe, [0, 20, 10, 15, 20, 20, 12, 21, 24, 27]⟩ := step 18 reached1
theorem observed19 : (fastRun 19).term = 20 := by rw [reached19]

def reached170 : fastRun 170 = ⟨171, 2^172-2, [0, 171, 164, 165, 168, 170, 174, 175, 176, 171]⟩ := step 151 reached19

def reached199 : fastRun 199 = ⟨200, 0x2*2^200-2, [0, 200, 194, 195, 196, 200, 198, 203, 200, 207]⟩ := step 29 reached170
theorem observed199 : (fastRun 199).term = 200 := by rw [reached199]

def reached340 : fastRun 340 = ⟨356, 0x3dd75df7f75d77f7de*2^288-2, [0, 283, 356, 360, 356, 360, 354, 329, 352, 360]⟩ := step 141 reached199

def reached510 : fastRun 510 = ⟨526, 0x1975dfdf77d77d7df75df6*2^448-2, [0, 443, 526, 534, 532, 530, 534, 525, 536, 531]⟩ := step 170 reached340

def reached680 : fastRun 680 = ⟨706, 0x230ddf55f5f7dd77d7dd75ff5ff5d77d7dd77df5f8*2^560-2, [0, 559, 706, 687, 716, 730, 726, 728, 728, 729]⟩ := step 170 reached510

def reached850 : fastRun 850 = ⟨908, 0x4031915f359f5f75d7fd7fd75df5f75df7d7dd7ddf7f75d77f7ddf5df6*2^688-2, [0, 683, 874, 885, 908, 890, 906, 903, 904, 927]⟩ := step 170 reached680

def reached1020 : fastRun 1020 = ⟨1052, 0x111b5937d3dd77df5f75f77dfe*2^952-2, [0, 949, 1018, 1047, 1052, 1030, 1050, 1050, 1056, 1053]⟩ := step 170 reached850

def reached1190 : fastRun 1190 = ⟨1191, 2^1192-2, [0, 1191, 1184, 1185, 1188, 1190, 1188, 1190, 1192, 1197]⟩ := step 170 reached1020

def reached1360 : fastRun 1360 = ⟨1361, 0x4*2^1360-2, [0, 1361, 1354, 1362, 1356, 1360, 1362, 1358, 1360, 1368]⟩ := step 170 reached1190

def reached1530 : fastRun 1530 = ⟨1531, 2^1532-2, [0, 1531, 1530, 1533, 1528, 1535, 1530, 1533, 1536, 1530]⟩ := step 170 reached1360

def reached1700 : fastRun 1700 = ⟨1701, 0x4*2^1700-2, [0, 1701, 1694, 1695, 1696, 1700, 1704, 1701, 1704, 1701]⟩ := step 170 reached1530

def reached1870 : fastRun 1870 = ⟨1871, 2^1872-2, [0, 1871, 1864, 1866, 1868, 1870, 1872, 1876, 1872, 1872]⟩ := step 170 reached1700

def reached1999 : fastRun 1999 = ⟨2000, 0x2*2^2000-2, [0, 2000, 1994, 1995, 1996, 2000, 1998, 2002, 2000, 2007]⟩ := step 129 reached1870
theorem observed1999 : (fastRun 1999).term = 2000 := by rw [reached1999]

def reached2040 : fastRun 2040 = ⟨2035, 0x5557dd8*2^2024-2, [0, 2023, 2052, 2040, 2052, 2035, 2052, 2044, 2056, 2025]⟩ := step 41 reached1999

def reached2210 : fastRun 2210 = ⟨2214, 0x56*2^2208-2, [0, 2207, 2214, 2205, 2208, 2215, 2208, 2219, 2216, 2205]⟩ := step 170 reached2040

def reached2380 : fastRun 2380 = ⟨2406, 0x5575df5df5f7dd77d7dd75ff8*2^2308-2, [0, 2309, 2406, 2400, 2408, 2390, 2400, 2401, 2400, 2403]⟩ := step 170 reached2210

def reached2550 : fastRun 2550 = ⟨2586, 0x755d7755d5f75d7fd7fd75df5f75df7d8*2^2456-2, [0, 2453, 2586, 2547, 2588, 2590, 2580, 2583, 2592, 2574]⟩ := step 170 reached2380

def reached2720 : fastRun 2720 = ⟨2758, 0x5dd75ff5ff5d77d7dd77df5f75f77dfdd75dfdf78*2^2596-2, [0, 2593, 2758, 2754, 2756, 2760, 2760, 2758, 2752, 2754]⟩ := step 170 reached2550

def reached2890 : fastRun 2890 = ⟨2934, 0x5d75df5f75df7d7dd7ddf7f75d77f7ddf5df5f7dd77d7e*2^2752-2, [0, 2749, 2934, 2934, 2932, 2930, 2928, 2933, 2936, 2934]⟩ := step 170 reached2720

def reached3060 : fastRun 3060 = ⟨2893, 0x1577df5f75f77dfdd75dfdf77d77d7df75df5f75d7fd7fd75df5f76*2^2896-2, [0, 2893, 3114, 3111, 3100, 3110, 3114, 3115, 3112, 3114]⟩ := step 170 reached2890

def reached3230 : fastRun 3230 = ⟨3234, 0x5d8*2^3224-2, [0, 3223, 3234, 3234, 3228, 3230, 3228, 3220, 3232, 3222]⟩ := step 170 reached3060

def reached3400 : fastRun 3400 = ⟨3410, 0x135f75df5f75d7fd7fd8*2^3344-2, [0, 3343, 3410, 3423, 3424, 3410, 3420, 3423, 3416, 3420]⟩ := step 170 reached3230

def reached3570 : fastRun 3570 = ⟨3609, 0x2496dd35ff5ff5d77d7dd77df5f75f77dfde*2^3468-2, [0, 3467, 3578, 3609, 3596, 3600, 3612, 3598, 3600, 3600]⟩ := step 170 reached3400

def reached3740 : fastRun 3740 = ⟨3786, 0x593fd75df5f75df7d7dd7ddf7f75d77f7ddf5df5f7dd77e*2^3600-2, [0, 3599, 3758, 3786, 3788, 3780, 3786, 3787, 3792, 3780]⟩ := step 170 reached3570

def reached3910 : fastRun 3910 = ⟨3960, 0x12dd37df5f75f77dfdd75dfdf77d77d7df75df5f75d7fd7fd76*2^3760-2, [0, 3757, 3938, 3960, 3952, 3960, 3948, 3955, 3960, 3960]⟩ := step 170 reached3740

def reached4080 : fastRun 4080 = ⟨4125, 0x3d937b75d77f7ddf5df5f7dd77d7dd75ff5ff5d77d7de*2^3948-2, [0, 3947, 4106, 4125, 4128, 4110, 4122, 4130, 4128, 4131]⟩ := step 170 reached3910

def reached4250 : fastRun 4250 = ⟨4264, 0x155d575df6*2^4228-2, [0, 4223, 4264, 4245, 4264, 4260, 4266, 4235, 4264, 4248]⟩ := step 170 reached4080

def reached4420 : fastRun 4420 = ⟨4434, 0x5d75ff5ff5d77e*2^4380-2, [0, 4379, 4434, 4434, 4436, 4430, 4428, 4438, 4432, 4437]⟩ := step 170 reached4250

def reached4590 : fastRun 4590 = ⟨4594, 0x113dd759f5f75df7d7dd7ddf7f75d78*2^4504-2, [0, 4499, 4594, 4620, 4628, 4625, 4626, 4613, 4624, 4626]⟩ := step 170 reached4420

def reached4760 : fastRun 4760 = ⟨4773, 0x11113d5379f5f75f77dfdd75dfdf77d77d7df75df5f76*2^4636-2, [0, 4633, 4778, 4773, 4816, 4800, 4806, 4802, 4816, 4806]⟩ := step 170 reached4590

def reached4930 : fastRun 4930 = ⟨4996, 0x195713d53ddd7f75d77f7ddf5df5f7dd77d7dd75ff5ff5d77d7dd77df5f75f8*2^4748-2, [0, 4747, 4958, 4947, 4996, 5000, 4998, 4991, 5000, 5004]⟩ := step 170 reached4760

def reached5100 : fastRun 5100 = ⟨5139, 0xd3db3797793df75df5f75d7fd7fd75df5f8*2^5000-2, [0, 4999, 5098, 5139, 5140, 5135, 5142, 5138, 5144, 5139]⟩ := step 170 reached4930

def reached5270 : fastRun 5270 = ⟨5286, 0x755dd757d5ff6*2^5236-2, [0, 5233, 5286, 5247, 5288, 5290, 5280, 5285, 5288, 5238]⟩ := step 170 reached5100

def reached5440 : fastRun 5440 = ⟨5446, 0x5711dd75df5f75df7d7dd7ddf8*2^5368-2, [0, 5363, 5438, 5454, 5472, 5475, 5472, 5446, 5472, 5445]⟩ := step 170 reached5270

def reached5610 : fastRun 5610 = ⟨5634, 0x4d77df5f75f77dfdd75dfdf78*2^5536-2, [0, 5533, 5630, 5634, 5628, 5635, 5634, 5628, 5632, 5625]⟩ := step 170 reached5440

def reached5780 : fastRun 5780 = ⟨5820, 0x13dd3ddf7f75d77f7ddf5df5f7dd77d7dd75ff5ff6*2^5656-2, [0, 5653, 5798, 5820, 5816, 5820, 5820, 5824, 5824, 5823]⟩ := step 170 reached5610

def reached5950 : fastRun 5950 = ⟨5777, 0x14698dd35dfdf77d77d7df75df5f75d7fd7fd75df5f75df7d7dd7ddf7f78*2^5776-2, [0, 5777, 5986, 5991, 5996, 6015, 6018, 6013, 6000, 6021]⟩ := step 170 reached5780

def reached6120 : fastRun 6120 = ⟨6150, 0x5d3d97797dd35ff5ff5d77d7de*2^6048-2, [0, 6047, 6098, 6150, 6152, 6145, 6150, 6153, 6152, 6147]⟩ := step 170 reached5950

def reached6290 : fastRun 6290 = ⟨6304, 0x125d77d75df5f75df7e*2^6240-2, [0, 6239, 6304, 6315, 6296, 6295, 6318, 6307, 6304, 6318]⟩ := step 170 reached6120

def reached6460 : fastRun 6460 = ⟨6379, 0x15711dd37df5f75f77dfdd75dfdf8*2^6380-2, [0, 6379, 6458, 6459, 6496, 6490, 6498, 6482, 6496, 6471]⟩ := step 170 reached6290

def reached6630 : fastRun 6630 = ⟨6668, 0x95713dd3ddf7f75d77f7ddf5df5f7dd77d7dd75ff8*2^6508-2, [0, 6509, 6638, 6657, 6668, 6680, 6678, 6664, 6656, 6669]⟩ := step 170 reached6460

def reached6800 : fastRun 6800 = ⟨6843, 0x9b5d75dfdf77d77d7df75df5f75d7fd7fd75df5f76*2^6676-2, [0, 6673, 6834, 6843, 6836, 6830, 6846, 6839, 6848, 6840]⟩ := step 170 reached6630

def reached6970 : fastRun 6970 = ⟨7017, 0x115375df5df5f7dd77d7dd75ff5ff5d77d7dd77df5f75f77dfdd75dfdf77d8*2^6788-2, [0, 6787, 7022, 7017, 7028, 7010, 7032, 7035, 7032, 7029]⟩ := step 170 reached6800

def reached7140 : fastRun 7140 = ⟨7168, 0x1934d2d93fd759b5f78*2^7096-2, [0, 7097, 7114, 7167, 7148, 7145, 7170, 7168, 7160, 7173]⟩ := step 170 reached6970

def reached7310 : fastRun 7310 = ⟨7318, 0x7dd77df6*2^7288-2, [0, 7283, 7318, 7320, 7312, 7320, 7320, 7322, 7320, 7317]⟩ := step 170 reached7140

def reached7480 : fastRun 7480 = ⟨7397, 0xc793dd3d9f7f75d77f7ddf5df5f8*2^7400-2, [0, 7397, 7474, 7506, 7508, 7515, 7512, 7518, 7512, 7506]⟩ := step 170 reached7310

def reached7650 : fastRun 7650 = ⟨7677, 0x3561bdd75dfdf77d77d7df75df5f75d7fd7fd75df8*2^7528-2, [0, 7529, 7678, 7671, 7680, 7690, 7698, 7700, 7696, 7677]⟩ := step 170 reached7480

def reached7820 : fastRun 7820 = ⟨7875, 0x91533d5f5df5f7dd77d7dd75ff5ff5d77d7dd77df5f75f77dfe*2^7672-2, [0, 7669, 7846, 7851, 7876, 7865, 7878, 7875, 7880, 7857]⟩ := step 170 reached7650

def reached7990 : fastRun 7990 = ⟨8048, 0x11135f75df5f75d7fd7fd75df5f75df7d7dd7ddf7f75d77f7ddf5df6*2^7828-2, [0, 7823, 8036, 8040, 8048, 8035, 8040, 8043, 8048, 8028]⟩ := step 170 reached7820

def reached8160 : fastRun 8160 = ⟨8153, 0x14d3*2^8156-2, [0, 8153, 8138, 8169, 8156, 8165, 8172, 8169, 8176, 8172]⟩ := step 170 reached7990

def reached8330 : fastRun 8330 = ⟨8344, 0x1935d7ddf7f78*2^8296-2, [0, 8297, 8334, 8346, 8344, 8330, 8340, 8344, 8344, 8334]⟩ := step 170 reached8160

def reached8500 : fastRun 8500 = ⟨8437, 0x95dd75dfdf77d77d7df76*2^8440-2, [0, 8437, 8518, 8517, 8524, 8525, 8526, 8519, 8528, 8532]⟩ := step 170 reached8330

def reached8670 : fastRun 8670 = ⟨8563, 0x915b1d5b5df5f7dd77d7dd75ff5ff5d77d7dd8*2^8564-2, [0, 8563, 8686, 8679, 8708, 8705, 8718, 8722, 8720, 8721]⟩ := step 170 reached8500

def reached8840 : fastRun 8840 = ⟨8897, 0x2715691d775df5f75d7fd7fd75df5f75df7d7dd7ddf7f75d77f7ddf6*2^8680-2, [0, 8677, 8866, 8859, 8880, 8890, 8904, 8897, 8904, 8910]⟩ := step 170 reached8670

def reached9010 : fastRun 9010 = ⟨9057, 0x10693dd75ff5ff5d77d7dd77df5f75f77dfdd75dfdf77d77d7df75df5f76*2^8836-2, [0, 8833, 9058, 9057, 9056, 9070, 9072, 9058, 9056, 9081]⟩ := step 170 reached8840

def reached9180 : fastRun 9180 = ⟨9181, 0x4*2^9180-2, [0, 9181, 9174, 9174, 9176, 9180, 9180, 9184, 9184, 9189]⟩ := step 170 reached9010

def reached9350 : fastRun 9350 = ⟨9370, 0x1669bdd75dfdf77d77d8*2^9296-2, [0, 9293, 9356, 9375, 9356, 9370, 9378, 9373, 9352, 9378]⟩ := step 170 reached9180

def reached9520 : fastRun 9520 = ⟨9549, 0x3313ddf5df5f7dd77d7dd75ff6*2^9448-2, [0, 9439, 9536, 9540, 9552, 9550, 9540, 9541, 9552, 9549]⟩ := step 170 reached9350

def reached9690 : fastRun 9690 = ⟨9729, 0x2697df75df5f75d7fd7fd75df5f75df7d7dd7e*2^9580-2, [0, 9577, 9718, 9729, 9716, 9730, 9732, 9730, 9728, 9729]⟩ := step 170 reached9520

def reached9860 : fastRun 9860 = ⟨9924, 0x114137155d75ff5ff5d77d7dd77df5f75f77dfdd75dfdf77d77d7df76*2^9700-2, [0, 9697, 9886, 9879, 9908, 9890, 9924, 9919, 9928, 9927]⟩ := step 170 reached9690

def reached10030 : fastRun 10030 = ⟨9979, 0x14b359f797dd7ddf7f8*2^9980-2, [0, 9979, 10022, 10047, 10048, 10055, 10050, 10052, 10048, 10053]⟩ := step 170 reached9860

def snapshot10100 : State := ⟨10101, 0x4*2^10100-2, [0, 10101, 10094, 10095, 10096, 10100, 10098, 10101, 10104, 10107]⟩
def reached10100 : fastRun 10100 = snapshot10100 := step 70 reached10030

end A218468Simulation


namespace A218468

open A218468Simulation
open OMA.S_oeis_a218468

theorem all_small_fixed (k : ℕ) (hk : k < 5) :
    term (2*10^k-1) = 2*10^k := by
  interval_cases k
  · exact (run_correct 1).1.symm.trans ((congrArg State.term (fastRun_eq 1)).symm.trans observed1)
  · exact (run_correct 19).1.symm.trans ((congrArg State.term (fastRun_eq 19)).symm.trans observed19)
  · exact (run_correct 199).1.symm.trans ((congrArg State.term (fastRun_eq 199)).symm.trans observed199)
  · exact (run_correct 1999).1.symm.trans ((congrArg State.term (fastRun_eq 1999)).symm.trans observed1999)
  · have hm : snapshot10100.used < exp2 (2*10^4) := by decide +kernel
    have hl : snapshot10100.used % exp2 (10^4) = exp2 (10^4)-2 := by decide +kernel
    rw [exp2_eq] at hm hl
    exact fixed_of_bitmap (r:=10100) (b:=snapshot10100.used) (by decide)
      (congrArg State.used reached10100) (by rw [reached10100]; decide) hm hl

end A218468

theorem OMA.solution : type_of% @OMA.S_oeis_a218468.main := by
  refine ⟨A218468.permutation_conjecture, ?_⟩
  intro k
  by_cases h : k < 5
  · exact A218468.all_small_fixed k h
  by_cases h5 : k = 5
  · subst k
    exact A218468.fiveFixed (fun S hc hn => (A218468.table_bounds S hc hn).1)
  obtain ⟨j, hj⟩ : ∃ j, k = j+6 := ⟨k-6,by omega⟩
  subst k
  exact A218468.sixUp A218468.residue_table_verified
    (fun S hc h7 => (A218468.table_bounds S hc (Finset.card_pos.mp (by omega))).2 h7) j

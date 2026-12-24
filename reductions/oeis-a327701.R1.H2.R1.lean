import OMAReductions.R_oeis_a327701_R1

-- Reduction oeis-a327701.R1.H2.R1 of step oeis-a327701.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a327701_R1_H2_R1

/-!
A phase is the upcoming index minus the rank of the current value,
modulo the number of nonprimes from 1 through n-1. Composite inputs
preserve phase, including the wrap from n-1 to 1. Prime inputs act by
a deterministic partial transition on phases. The absorbing state
none denotes a visit to the required window.

The two open inputs are a finite covering problem about ranks and a
bounded word version of the consecutive prime residue conjecture.
The rank covering is proved here for periods having at most two
distinct prime divisors. In general the word length bound is L²
because each of L initial states needs at most L additional letters.
-/

open Finset OMA.S_oeis_a327701

lemma absorb {A B : Type} {f : Option A → B → Option A}
    (h : ∀ u, f none u = none) (w : List B) : w.foldl f none = none := by
  induction w with
  | nil => rfl
  | cons u w ih => simp only [List.foldl_cons, h, ih]

/-- Extend the word for a finite set by disposing of one more possible
initial state. The suffix preserves all earlier successes. -/
lemma eliminate {L : ℕ} [NeZero L]
    (f : Option (ZMod L) → ZMod L → Option (ZMod L))
    (h : ∀ u, f none u = none)
    (oneState : ∀ t : ZMod L, ∃ w : List (ZMod L),
      (∀ u ∈ w, IsUnit u) ∧ w.length ≤ L ∧ w.foldl f (some t) = none)
    (s : Finset (ZMod L)) :
    ∃ w : List (ZMod L), (∀ u ∈ w, IsUnit u) ∧ w.length ≤ s.card * L ∧
      ∀ t ∈ s, w.foldl f (some t) = none := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert t s ht ih =>
    obtain ⟨w, hw, hlen, hall⟩ := ih
    obtain ⟨v, hv, hvlen, hend⟩ : ∃ v : List (ZMod L), (∀ u ∈ v, IsUnit u) ∧
        v.length ≤ L ∧ v.foldl f (w.foldl f (some t)) = none := by
      cases w.foldl f (some t) with
      | none => exact ⟨[], by simp⟩
      | some y => exact oneState y
    refine ⟨w ++ v, ?_, ?_, ?_⟩
    · intro u hu
      exact (List.mem_append.mp hu).elim (hw u) (hv u)
    · rw [List.length_append, card_insert_of_notMem ht, add_mul, one_mul]
      omega
    · intro x hx
      rw [List.foldl_append]
      rcases mem_insert.mp hx with rfl | hx
      · exact hend
      rw [hall x hx, absorb h]

lemma forcing_word {L : ℕ} [NeZero L]
    (f : Option (ZMod L) → ZMod L → Option (ZMod L))
    (h : ∀ u, f none u = none)
    (kill : f (some 1) 1 = none)
    (move : ∀ t : ZMod L, t ≠ 1 → ∃ u, IsUnit u ∧ f (some t) u = some (t+1)) :
    ∃ w : List (ZMod L), (∀ u ∈ w, IsUnit u) ∧ w.length ≤ L^2 ∧
      ∀ t, w.foldl f (some t) = none := by
  have aux (k : ℕ) (t : ZMod L) (he : t + k = 1) :
      ∃ w : List (ZMod L), (∀ u ∈ w, IsUnit u) ∧ w.length ≤ k+1 ∧
        w.foldl f (some t) = none := by
    induction k generalizing t with
    | zero =>
      simp only [Nat.cast_zero, add_zero] at he
      exact ⟨[1], by simp [he, kill]⟩
    | succ k ih =>
      by_cases ht : t = 1
      · exact ⟨[1], by simp [ht, kill]⟩
      obtain ⟨u, hu, hf⟩ := move t ht
      obtain ⟨w, hw, hl, hend⟩ := ih (t+1) (by
        rw [Nat.cast_succ] at he
        exact (show t+1+k = t+(k+1 : ZMod L) by abel).trans he)
      refine ⟨u :: w, ?_, by simpa using hl, by simp [hf, hend]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hu
      exact hw a ha
  have oneState (t : ZMod L) : ∃ w : List (ZMod L),
      (∀ u ∈ w, IsUnit u) ∧ w.length ≤ L ∧ w.foldl f (some t) = none := by
    obtain ⟨w, hw, hl, hend⟩ := aux (1-t).val t (by rw [ZMod.natCast_zmod_val]; abel)
    exact ⟨w, hw, hl.trans (ZMod.val_lt _), hend⟩
  simpa [ZMod.card, sq] using eliminate f h oneState univ


/-- Read a block of prime indices in order, dropping the composite
inputs because they preserve phase. -/
lemma read_block {L : ℕ} (T : ℕ → ZMod L)
    (f : Option (ZMod L) → ZMod L → Option (ZMod L))
    (stay : ∀ j : ℕ, ¬(j+2).Prime → T (j+1) = T j)
    (step : ∀ j : ℕ, 3 ≤ j → (j+2).Prime →
      f (some (T j)) (↑(j+2 : ℕ)) = some (T (j+1)))
    (a l : ℕ) (ha : 3 ≤ a) :
    ((((List.range' a l).filter fun j => decide (j+2).Prime).map
      fun j => (↑(j+2 : ℕ) : ZMod L)).foldl f (some (T a))) = some (T (a+l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range'_concat, one_mul, List.filter_append, List.map_append,
      List.foldl_append, ih, ← Nat.add_assoc]
    by_cases hp : (a+l+2).Prime
    · simpa [hp] using step (a+l) (by omega) hp
    · simp [hp, stay (a+l) hp]

lemma rank_pos {x : ℕ} (hx : 0 < x) :
    0 < ((Icc 1 x).filter fun i => ¬ i.Prime).card := by
  apply card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hx⟩, Nat.not_prime_one⟩⟩

lemma rank_mono {x y : ℕ} (h : x ≤ y) :
    ((Icc 1 x).filter fun i => ¬ i.Prime).card ≤
      ((Icc 1 y).filter fun i => ¬ i.Prime).card := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_Icc] at *
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

lemma rank_lt {x y : ℕ} (h : x < y) (hy : ¬ y.Prime) :
    ((Icc 1 x).filter fun i => ¬ i.Prime).card <
      ((Icc 1 y).filter fun i => ¬ i.Prime).card := by
  apply card_lt_card
  constructor
  · intro i hi
    simp only [mem_filter, mem_Icc] at *
    exact ⟨⟨hi.1.1, hi.1.2.trans h.le⟩, hi.2⟩
  · intro hs
    have := hs (show y ∈ (Icc 1 y).filter (fun i => ¬ i.Prime) from
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, hy⟩)
    exact h.not_ge (mem_Icc.mp (mem_filter.mp this).1).2

lemma cast_injective {L x y : ℕ} (hx : 0 < x) (hxl : x ≤ L)
    (hy : 0 < y) (hyl : y ≤ L) (he : (x : ZMod L) = y) : x = y := by
  have hm : ((x-1 : ℕ) : ZMod L) = ↑(y-1 : ℕ) := by
    rw [Nat.cast_sub hx, Nat.cast_sub hy, he]
  have := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm).eq_of_lt_of_lt
    (by omega) (by omega)
  omega


lemma rev_small {n x : ℕ} (hx : 0 < x) (h : x < n) : rev n x = x := by
  simp [rev, Nat.digits_of_lt n x (by omega) h]

lemma rev_base {n : ℕ} (h : 1 < n) : rev n n = 1 := by
  have hd : Nat.digits n n = [0,1] := by
    simpa [Nat.digits_of_lt n 1 (by decide) h] using
      Nat.digits_add n h 0 1 (by omega) (Or.inr (by decide))
  simp [rev, hd, Nat.ofDigits_cons]

lemma composite_step {n x : ℕ} (hn : 2 < n) (hnp : ¬n.Prime)
    (hpred : ¬(n-1).Prime) (hx : 0 < x) (hxn : x < n) :
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let y := rev n (nextCompo x)
    0 < y ∧ y < n ∧ ¬y.Prime ∧
      (↑(R y) : ZMod (R (n-1))) = ↑(R x) + 1 := by
  intro R y
  let c := nextCompo x
  let S := {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ x < k}
  have hs : c ∈ S := Nat.sInf_mem ⟨n, by exact ⟨by omega, hnp, hxn⟩⟩
  obtain ⟨hpos, hc, hgt⟩ : 1 < c ∧ ¬c.Prime ∧ x < c := hs
  have hle : c ≤ n := Nat.sInf_le (s := S) ⟨by omega, hnp, hxn⟩
  have he : (Icc 1 c).filter (fun i => ¬ i.Prime) =
      insert c ((Icc 1 x).filter fun i => ¬ i.Prime) := by
    ext i
    simp only [mem_filter, mem_insert, mem_Icc]
    constructor
    · rintro ⟨⟨hi, hci⟩, hnp'⟩
      by_cases hh : i ≤ x
      · exact Or.inr ⟨⟨hi, hh⟩, hnp'⟩
      exact Or.inl (le_antisymm hci (Nat.sInf_le (s := S) ⟨by omega, hnp', by omega⟩))
    · rintro (rfl | ⟨⟨hi, hi'⟩, hi''⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hc⟩
      exact ⟨⟨hi, by omega⟩, hi''⟩
  have hr : R c = R x + 1 := by
    unfold R
    rw [he, card_insert_of_notMem (by simp [hgt.not_ge])]
  have ey : y = rev n c := rfl
  rw [ey]
  rcases hle.eq_or_lt with h | h
  · have hxe : x = n-1 := by
      by_contra hh
      have hle' : c ≤ n-1 := Nat.sInf_le (s := S) ⟨by omega, hpred, by omega⟩
      omega
    rw [h, rev_base (by omega), hxe]
    have h1 : R 1 = 1 := by decide
    exact ⟨by decide, by omega, Nat.not_prime_one, by rw [h1, Nat.cast_one,
      ZMod.natCast_self, zero_add]⟩
  rw [rev_small (by omega) h]
  exact ⟨by omega, h, hc, by rw [hr, Nat.cast_add, Nat.cast_one]⟩


lemma prime_step {n x : ℕ} (hw : ∃ p : ℕ, p.Prime ∧ p < n ∧ x < p) :
    let y := rev n (nextPrime x)
    0 < y ∧ y < n ∧ y.Prime ∧ y = nextPrime x := by
  obtain ⟨p, hp, hn, hx⟩ := hw
  let S := {q : ℕ | q.Prime ∧ x < q}
  have h : nextPrime x ∈ S := Nat.sInf_mem ⟨p, hp, hx⟩
  have lt : nextPrime x < n := lt_of_le_of_lt (Nat.sInf_le (s := S) ⟨hp, hx⟩) hn
  have pos : 0 < nextPrime x := h.1.pos
  dsimp only
  rw [rev_small pos lt]
  exact ⟨pos, lt, h.1, rfl⟩

lemma next_rank {x : ℕ} (hp : (x+1).Prime) :
    ((Icc 1 (nextPrime x)).filter fun i => ¬ i.Prime).card =
      ((Icc 1 x).filter fun i => ¬ i.Prime).card := by
  let S := {q : ℕ | q.Prime ∧ x < q}
  have h : nextPrime x ∈ S := Nat.sInf_mem ⟨x+1, hp, by omega⟩
  have le : nextPrime x ≤ x+1 := Nat.sInf_le (s := S) ⟨hp, by omega⟩
  have gt := h.2
  rw [show nextPrime x = x+1 by omega]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc]
  by_cases e : i = x+1
  · simp [e, hp]
  rw [show i ≤ x+1 ↔ i ≤ x by omega]


/-- Positive nonprime values below n are uniquely recoverable from
their rank modulo the period. -/
lemma rank_decoder (n : ℕ) :
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let L := R (n-1)
    ∃ g : ZMod L → ℕ, ∀ x : ℕ, 0 < x → x < n → ¬ x.Prime → g ↑(R x) = x := by
  classical
  intro R L
  let P := fun (r : ZMod L) (x : ℕ) => 0 < x ∧ x < n ∧ ¬ x.Prime ∧ (↑(R x) : ZMod L) = r
  let g := fun r => if h : ∃ x, P r x then h.choose else 0
  refine ⟨g, ?_⟩
  intro x hx hxn hxp
  have h : ∃ y, P ↑(R x) y := ⟨x, hx, hxn, hxp, rfl⟩
  have hg : P ↑(R x) (g ↑(R x)) := by
    unfold g
    rw [dif_pos h]
    exact h.choose_spec
  generalize g ↑(R x) = y at hg ⊢
  obtain ⟨hy, hyn, hyp, hr⟩ := hg
  have he : R y = R x := cast_injective (rank_pos hy) (rank_mono (by omega : y ≤ n-1))
    (rank_pos hx) (rank_mono (by omega : x ≤ n-1)) hr
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact ((rank_lt hlt hxp).ne he).elim
  · exact heq
  exact ((rank_lt hgt hyp).ne he.symm).elim

/-- If the window is never reached at prime inputs, all values stay
below the base, and each prime input after 3 sees a nonprime. -/
lemma confined {n : ℕ} (hn : 2 < n) (hnp : ¬n.Prime) (hpred : ¬(n-1).Prime)
    (miss : ∀ j : ℕ, (j+2).Prime → ∃ p : ℕ, p.Prime ∧ p < n ∧ b n j < p) :
    ∀ j : ℕ, 0 < b n j ∧ b n j < n ∧ (3 ≤ j → (j+2).Prime → ¬(b n j).Prime) := by
  intro j
  induction j with
  | zero => change 0 < 1 ∧ 1 < n ∧ _; exact ⟨by omega, by omega, by omega⟩
  | succ j ih =>
    rw [b]
    by_cases hp : (j+2).Prime
    · rw [if_pos hp]
      have a := prime_step (miss j hp)
      refine ⟨a.1, a.2.1, ?_⟩
      intro hj hprime
      have h1 := hp.eq_two_or_odd
      have h2 := hprime.eq_two_or_odd
      omega
    rw [if_neg hp]
    have a := composite_step hn hnp hpred ih.1 ih.2.1
    exact ⟨a.1, a.2.1, fun _ _ => a.2.2.1⟩


/-- Three consecutive bad residues force at least three distinct
prime divisors, unless the two outer residues are even. In that case
the fourth test at offset 6 supplies a third prime. -/
lemma few_factors_cover {L : ℕ} [NeZero L] (hL : L.primeFactors.card ≤ 2)
    (t : ZMod L) :
    IsUnit (t + ↑(1:ℕ)) ∨ IsUnit (t + ↑(2:ℕ)) ∨ IsUnit (t + ↑(3:ℕ)) ∨
      (2 ∣ L ∧ IsUnit (t + ↑(6:ℕ))) := by
  have bad (a : ℕ) (ha : ¬IsUnit (t + ↑a)) :
      ∃ p ∈ L.primeFactors, p ∣ t.val+a := by
    have hg : (t.val+a).gcd L ≠ 1 := by
      intro h
      apply ha
      have hh := (ZMod.isUnit_iff_coprime (t.val+a) L).mpr h
      rwa [Nat.cast_add, ZMod.natCast_zmod_val] at hh
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
    exact ⟨p, hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_right _ _)) (NeZero.ne L),
      hd.trans (Nat.gcd_dvd_left _ _)⟩
  by_cases h1 : IsUnit (t + ↑(1:ℕ))
  · exact .inl h1
  by_cases h2 : IsUnit (t + ↑(2:ℕ))
  · exact .inr (.inl h2)
  by_cases h3 : IsUnit (t + ↑(3:ℕ))
  · exact .inr (.inr (.inl h3))
  obtain ⟨a, ha, da⟩ := bad 1 h1
  obtain ⟨b, hb, db⟩ := bad 2 h2
  obtain ⟨c, hc, dc⟩ := bad 3 h3
  have pa := Nat.prime_of_mem_primeFactors ha
  have pb := Nat.prime_of_mem_primeFactors hb
  have hab : a ≠ b := by
    rintro rfl
    exact pa.not_dvd_one (by simpa using Nat.dvd_sub db da)
  have cases2 (d : ℕ) (hd : d ∈ L.primeFactors) : d = a ∨ d = b := by
    by_contra! h
    have sub : ({d,a,b} : Finset ℕ) ⊆ L.primeFactors := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    have hi := card_le_card sub
    rw [card_insert_of_notMem (by simp [h.1, h.2]), card_pair hab] at hi
    omega
  rcases cases2 c hc with e | e
  · subst c
    have ha2 : a = 2 := by
      have hd : a ∣ 2 := by simpa using Nat.dvd_sub dc da
      exact ((Nat.prime_two.dvd_iff_eq pa.ne_one).mp hd).symm
    subst a
    refine Or.inr (Or.inr (Or.inr ⟨Nat.dvd_of_mem_primeFactors ha, ?_⟩))
    by_contra h6
    obtain ⟨d, hd, dd⟩ := bad 6 h6
    rcases cases2 d hd with e | e
    · subst d
      omega
    subst d
    have hd4 : b ∣ 2^2 := by simpa using Nat.dvd_sub dd db
    exact hab ((Nat.prime_two.dvd_iff_eq pb.ne_one).mp (pb.dvd_of_dvd_pow hd4))
  subst c
  exact (pb.not_dvd_one (by simpa using Nat.dvd_sub dc db)).elim

lemma few_factors_rank_cover {n : ℕ} (hn : 2 < n) (hev : Even n) (hpred : ¬(n-1).Prime) :
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let L := R (n-1)
    L.primeFactors.card ≤ 2 →
    ∀ t : ZMod L, ∃ x : ℕ, 0 < x ∧ x+1 < n ∧ ¬ x.Prime ∧
      (x+1).Prime ∧ IsUnit (t + ↑(R x)) := by
  intro R L hc t
  have h10 : 10 ≤ n := by
    by_contra! h
    interval_cases n <;> first | exact hpred (by decide) | exact (by decide : ¬Even _) hev
  let : NeZero L := ⟨(rank_pos (by omega : 0 < n-1)).ne'⟩
  rcases few_factors_cover hc t with h | h | h | ⟨he, h⟩
  · exact ⟨1, by decide, by omega, by decide, by decide, by rw [show R 1 = 1 by decide]; exact h⟩
  · exact ⟨4, by decide, by omega, by decide, by decide, by rw [show R 4 = 2 by decide]; exact h⟩
  · exact ⟨6, by decide, by omega, by decide, by decide, by rw [show R 6 = 3 by decide]; exact h⟩
  have h12 : 12 ≤ n := by
    by_contra! h'
    have eq : n = 10 := by obtain ⟨a, ha⟩ := hev; omega
    have heq : L = 5 := by unfold L; rw [eq]; decide
    rw [heq] at he
    omega
  exact ⟨10, by decide, by omega, by decide, by decide, by rw [show R 10 = 6 by decide]; exact h⟩

/-- Finite covering input. A nonprime immediately before a prime
allows a unit input that advances phase by exactly one. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ¬(n-1).Prime →
    let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
    let L := R (n-1)
    3 ≤ L.primeFactors.card →
    ∀ t : ZMod L, t ≠ 1 → ∃ x : ℕ, 0 < x ∧ x+1 < n ∧ ¬ x.Prime ∧
      (x+1).Prime ∧ IsUnit (t + ↑(R x))

/-- Analytic input. Only one occurrence of each bounded word is
requested, with no asymptotic or density assertion. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∀ w : List (ZMod L), (∀ u ∈ w, IsUnit u) → w.length ≤ L^2 →
    ∃ a l : ℕ, 3 ≤ a ∧
      (((List.range' a l).filter fun j => decide (j+2).Prime).map
        fun j => (↑(j+2 : ℕ) : ZMod L)) = w

theorem main : H1 → H2 → OMA.R_oeis_a327701_R1.H2 := by
  intro cover patterns n hn hnp hev hpred
  by_contra hfail
  have miss : ∀ j : ℕ, (j+2).Prime → ∃ p : ℕ, p.Prime ∧ p < n ∧ b n j < p := by
    intro j hj
    by_contra! h
    exact hfail ⟨j, hj, h⟩
  have bound := confined hn hnp hpred miss
  let R := fun z : ℕ => ((Icc 1 z).filter fun i => ¬ i.Prime).card
  let L := R (n-1)
  have hL : 0 < L := rank_pos (by omega : 0 < n-1)
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨g, hg⟩ := rank_decoder n
  let T := fun j : ℕ => (↑(j+2 : ℕ) : ZMod L) - ↑(R (b n j))
  let f : Option (ZMod L) → ZMod L → Option (ZMod L) :=
    fun state u => state.bind fun t =>
      if t = 1 ∧ u = 1 then none else some (u+1-↑(R (nextPrime (g (u-t)))))
  have move : ∀ t : ZMod L, t ≠ 1 → ∃ u, IsUnit u ∧ f (some t) u = some (t+1) := by
    intro t ht
    have cov : ∃ x : ℕ, 0 < x ∧ x+1 < n ∧ ¬ x.Prime ∧
        (x+1).Prime ∧ IsUnit (t + ↑(R x)) := by
      by_cases h : 3 ≤ L.primeFactors.card
      · exact cover n hn hev hpred h t ht
      exact few_factors_rank_cover hn hev hpred (by omega : L.primeFactors.card ≤ 2) t
    obtain ⟨x, hx, hxn, hxp, hp, hu⟩ := cov
    refine ⟨t + ↑(R x), hu, ?_⟩
    have hr : R (nextPrime x) = R x := next_rank hp
    have hgx : g ↑(R x) = x := hg x hx (by omega) hxp
    simp only [f, Option.bind_some, ht, false_and, if_false, add_sub_cancel_left,
      hgx, hr, Option.some.injEq]
    abel
  have stay (j : ℕ) (hj : ¬(j+2).Prime) : T (j+1) = T j := by
    have hs : (↑(R (b n (j+1))) : ZMod L) = ↑(R (b n j)) + 1 := by
      rw [b, if_neg hj]
      exact (composite_step hn hnp hpred (bound j).1 (bound j).2.1).2.2.2
    unfold T
    rw [hs, show j+1+2 = j+2+1 by omega, Nat.cast_succ]
    abel
  have step (j : ℕ) (hj : 3 ≤ j) (hp : (j+2).Prime) :
      f (some (T j)) (↑(j+2 : ℕ)) = some (T (j+1)) := by
    have hex : g (↑(j+2 : ℕ) - T j) = b n j := by
      unfold T
      rw [sub_sub_cancel]
      exact hg _ (bound j).1 (bound j).2.1 ((bound j).2.2 hj hp)
    have hne : ¬(T j = 1 ∧ (↑(j+2 : ℕ) : ZMod L) = 1) := by
      rintro ⟨ht, hu⟩
      have h0 : (↑(j+2 : ℕ) : ZMod L) - T j = ↑(R (n-1)) := by
        rw [ht, hu, sub_self]
        exact (ZMod.natCast_self L).symm
      rw [h0, hg (n-1) (by omega) (by omega) hpred] at hex
      obtain ⟨p, _, hpn, hgt⟩ := miss j hp
      omega
    have hy : b n (j+1) = nextPrime (b n j) := by
      rw [b, if_pos hp]
      exact (prime_step (miss j hp)).2.2.2
    simp only [f, Option.bind_some, if_neg hne, hex]
    unfold T
    rw [hy, show j+1+2 = j+2+1 by omega]
    simp only [Nat.cast_add, Nat.cast_one]
  obtain ⟨w, hw, hl, hall⟩ := forcing_word f (fun _ => rfl) (by simp [f]) move
  obtain ⟨a, l, ha, he⟩ := patterns L hL w hw hl
  have ha' := read_block T f stay step a l ha
  rw [he, hall] at ha'
  contradiction

end OMA.R_oeis_a327701_R1_H2_R1

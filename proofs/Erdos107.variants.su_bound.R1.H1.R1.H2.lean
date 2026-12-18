import OMAReductions.R_Erdos107_variants_su_bound_R1_H1_R1

-- Step Erdos107.variants.su_bound.R1.H1.R1.H2: hypothesis H2 of reduction Erdos107.variants.su_bound.R1.H1.R1
-- Credit: @<handle>
-- H2 := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, Even n →     ∀ S : Finset (ℝ × ℝ), Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) →       (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 →         (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →       ∀ (up : Bool) (a : Fin (k + 1) → ℝ × ℝ), (∀ i, a i ∈ S) →         StrictMono (fun i => (a i).1) →         (∀ i j l, i < j → j < l → 0 < (if up then (1 : ℝ) else -1) *           (((a j).1 - (a i).1) * ((a l).2 - (a j).2) - ((a j).2 - (a i).2) * ((a l).1 - (a j).1))) →         (∀ i : Fin k, ∃ T ⊆ S, (2 : ℝ) ^ ((1 + ε) * n) < T.card ∧ ∀ p ∈ T,           (a ⟨i, by omega⟩).1 < p.1 ∧ p.1 < (a ⟨i.val + 1, by omega⟩).1 ∧           ∀ j l : Fin (k + 1), j < l →             let t := fun x y z : ℝ × ℝ => 0 < (if up then (1 : ℝ) else -1) *               ((y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1))             if l.val ≤ i.val then t (a j) (a l) p             else if i.val < j.val then t p (a j) (a l) else t (a j) p (a l)) →         ∃ Y ⊆ S, Y.card = n ∧           ∀ p ∈ Y, ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u * p.1 + v * p.2 < u * q.1 + v * q.2

namespace OMA.SukRegions

open Finset Filter

-- Pocket lemmas from the companion Suk reduction by @mucoucah.
private abbrev Point := ℝ × ℝ

private def q0 (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def q3 (Y : Finset Point) : Prop :=
  ∀ p ∈ Y, ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u * p.1 + v * p.2 < u * q.1 + v * q.2

private def q10 (X : Finset Point) : Prop :=
  Set.InjOn Prod.fst (X : Set Point) ∧
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 → q0 a b c ≠ 0

private theorem q9 (a b c : Point) : q0 a b c = q0 b c a := by
  unfold q0
  ring

private theorem q13 (a b c : Point) : q0 a b c = -q0 b a c := by
  unfold q0
  ring

private theorem q45 (p q a b r : Point) :
    q0 p a b * q0 p q r =
      q0 p r b * q0 p q a + q0 p a r * q0 p q b := by
  unfold q0
  ring

/-- A secant with both anchors to its right also has every point in their angular sector to
its right. -/
private theorem q60 {p q a b r : Point}
    (hab : 0 < q0 p a b) (har : 0 < q0 p a r) (hrb : 0 < q0 p r b)
    (hqa : q0 p q a < 0) (hqb : q0 p q b < 0) :
    q0 p q r < 0 := by
  refine lt_of_not_ge fun h => ?_
  have hnonneg := mul_nonneg hab.le h
  rw [q45] at hnonneg
  apply (not_lt_of_ge hnonneg)
  exact add_neg (mul_neg_of_pos_of_neg hrb hqa) (mul_neg_of_pos_of_neg har hqb)

/-- A secant with opposite anchor signs is consistently oriented toward a point on the
corresponding side of both anchor rays. -/
private theorem q44 {p q a b r : Point}
    (hab : 0 < q0 p a b) (har : q0 p a r < 0) (hrb : 0 < q0 p r b)
    (hqa : q0 p q a < 0) (hqb : 0 < q0 p q b) :
    q0 p q r < 0 := by
  refine lt_of_not_ge fun h => ?_
  have hnonneg := mul_nonneg hab.le h
  rw [q45] at hnonneg
  apply (not_lt_of_ge hnonneg)
  exact add_neg (mul_neg_of_pos_of_neg hrb hqa) (mul_neg_of_neg_of_pos har hqb)

private theorem q41 {p q a b r : Point}
    (hab : 0 < q0 p a b) (har : 0 < q0 p a r) (hrb : q0 p r b < 0)
    (hqa : q0 p q a < 0) (hqb : 0 < q0 p q b) :
    0 < q0 p q r := by
  apply (mul_pos_iff_of_pos_left hab).mp
  rw [q45]
  exact add_pos (mul_pos_of_neg_of_neg hrb hqa) (mul_pos har hqb)

private theorem q75 {X Y : Finset Point} (hYX : Y ⊆ X) (hX : q3 X) :
    q3 Y := by
  intro p hp
  obtain ⟨u, v, huv⟩ := hX p (hYX hp)
  exact ⟨u, v, fun q hq hne => huv q (hYX hq) hne⟩

private theorem q17 {X Y : Finset Point} {n : ℕ}
    (hYX : Y ⊆ X) (hY : q3 Y) (hn : n ≤ Y.card) :
    ∃ Z ⊆ X, Z.card = n ∧ q3 Z := by
  obtain ⟨Z, hZY, hZ⟩ := Finset.exists_subset_card_eq hn
  exact ⟨Z, hZY.trans hYX, hZ, q75 hZY hY⟩

/-- If no consecutive directed pair attains the target, the first summand must
grow by the full surplus at every step. -/
private theorem q61 {a b : ℕ → ℕ} {n d k : ℕ}
    (hlarge : ∀ i ≤ k, n + d ≤ a i + b i)
    (hsmall : ∀ i < k, a i + b (i + 1) < n) :
    a 0 + k * (d + 1) ≤ a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => hlarge i (by omega)) (fun i hi => hsmall i (by omega))
    have hstep := hlarge (k + 1) le_rfl
    have hpair := hsmall k (by omega)
    rw [Nat.succ_mul]
    omega

private theorem q24 (a b c : Point) : q0 a b c = -q0 c b a := by
  unfold q0
  ring

private theorem q15 (a b c : Point) : q0 a b c = -q0 a c b := by
  unfold q0
  ring

private noncomputable def q30 {ι : Type*} [LinearOrder ι] (origin u : ι) :
    Bool ×ₗ ι :=
  toLex (decide (u < origin), u)

private theorem q59 {ι : Type*} [LinearOrder ι]
    {X : Finset Point} {key : Point → ι}
    (h : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, key a < key b → key b < key c →
      q0 a b c < 0)
    {p q r : Point} (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X)
    (hpq : key q ≠ key p)
    (hqr : q30 (key p) (key q) < q30 (key p) (key r)) :
    q0 p q r < 0 := by
  unfold q30 at hqr
  rw [Prod.Lex.toLex_lt_toLex] at hqr
  by_cases hq' : key q < key p <;> by_cases hr' : key r < key p
  · have he : key q < key r := by simpa [hq', hr'] using hqr
    rw [q9]
    exact h q hq r hr p hp he hr'
  · simp [hq', hr'] at hqr
    exact ((by decide : ¬ (true : Bool) < false) hqr).elim
  · have hpq' := lt_of_le_of_ne (le_of_not_gt hq') hpq.symm
    rw [← q9 r p q]
    exact h r hr p hp q hq hr' hpq'
  · have hpq' := lt_of_le_of_ne (le_of_not_gt hq') hpq.symm
    have he : key q < key r := by simpa [hq', hr'] using hqr
    exact h p hp q hq r hr hpq' he

private theorem q57 {ι : Type*} [LinearOrder ι] (origin : ι) :
    Function.Injective (q30 origin) := by
  intro u v huv
  exact congrArg (fun z => (ofLex z).2) huv

private theorem q85 {p r : Point} (hne : p ≠ r) :
    (r.1 - p.1) * p.1 + (r.2 - p.2) * p.2 <
      (r.1 - p.1) * r.1 + (r.2 - p.2) * r.2 := by
  rcases not_and_or.mp (fun h : p.1 = r.1 ∧ p.2 = r.2 => hne (Prod.ext h.1 h.2)) with h | h
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h) : r.1 - p.1 ≠ 0),
      sq_nonneg (r.2 - p.2)]
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h) : r.2 - p.2 ≠ 0),
      sq_nonneg (r.1 - p.1)]

/-- A cyclic order in which every triple turns clockwise gives strict support at every point. -/
private theorem q22 {ι : Type*} [LinearOrder ι]
    {X : Finset Point} {key : Point → ι} (hinj : Set.InjOn key (X : Set Point))
    (h : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, key a < key b → key b < key c →
      q0 a b c < 0) : q3 X := by
  classical
  intro p hp
  let T := X.erase p
  by_cases hT : T.Nonempty
  · let key' := fun q => q30 (key p) (key q)
    obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image T key' hT
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T key' hT
    have hne (q : Point) (hq : q ∈ T) : key q ≠ key p :=
      fun e => (mem_erase.mp hq).1 (hinj (mem_erase.mp hq).2 hp e)
    have hinj' : Set.InjOn key' (T : Set Point) :=
      fun a ha b hb e => hinj (mem_erase.mp ha).2 (mem_erase.mp hb).2
        (q57 (key p) e)
    have hrot {a b : Point} (ha : a ∈ T) (hb : b ∈ T) (hab : key' a < key' b) :
        q0 p a b < 0 :=
      q59 h hp (mem_erase.mp ha).2 (mem_erase.mp hb).2
        (hne a ha) hab
    by_cases hrs : r = s
    · refine ⟨r.1 - p.1, r.2 - p.2, fun q hq hqp => ?_⟩
      have hqT : q ∈ T := mem_erase.mpr ⟨hqp, hq⟩
      have hqr : q = r := hinj' hqT hr (le_antisymm (hrs ▸ hmax q hqT) (hmin q hqT))
      subst q
      exact q85 (mem_erase.mp hr).1.symm
    · refine ⟨r.2 - s.2, s.1 - r.1, fun q hq hqp => ?_⟩
      have hqT : q ∈ T := mem_erase.mpr ⟨hqp, hq⟩
      have hl : q0 p r q ≤ 0 := by
        by_cases hqr : r = q
        · subst q
          simp [q0]
        exact (hrot hr hqT ((hmin q hqT).lt_of_ne (fun e => hqr (hinj' hr hqT e)))).le
      have hu : 0 ≤ q0 p s q := by
        by_cases hqs : q = s
        · subst q
          simp [q0]
        rw [q15]
        exact neg_nonneg.mpr
          (hrot hqT hs ((hmax q hqT).lt_of_ne (fun e => hqs (hinj' hqT hs e)))).le
      have hstrict : q0 p r q < q0 p s q := by
        by_cases hqr : r = q
        · rw [q15 p s q]
          have hpos := hrot hqT hs
            ((hmax q hqT).lt_of_ne (fun e => hrs (hqr.trans (hinj' hqT hs e))))
          subst q
          rw [show q0 p r r = 0 by simp [q0]]
          exact neg_pos.mpr hpos
        exact (hrot hr hqT ((hmin q hqT).lt_of_ne (fun e => hqr (hinj' hr hqT e)))).trans_le hu
      unfold q0 at hstrict
      linarith only [hstrict]
  · exact ⟨0, 0, fun q hq hqp => (hT ⟨q, mem_erase.mpr ⟨hqp, hq⟩⟩).elim⟩

private def q5 (a b : Point) : ℝ :=
  (b.1 - a.1)^2 + (b.2 - a.2)^2

private def q11 (a b p : Point) : ℝ :=
  (b.1 - a.1) * (p.1 - a.1) + (b.2 - a.2) * (p.2 - a.2)

private noncomputable def q1 (a b p : Point) : Point :=
  (q11 a b p / q0 a b p, (q5 a b - q11 a b p) / q0 a b p)

private theorem q19 {a b : Point} (h : a ≠ b) : 0 < q5 a b := by
  unfold q5
  rcases not_and_or.mp (fun e : a.1 = b.1 ∧ a.2 = b.2 => h (Prod.ext e.1 e.2)) with e | e
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e))) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e)))

private theorem q27 {a b p q : Point} (hab : a ≠ b)
    (hp : 0 < q0 a b p) (hq : 0 < q0 a b q) :
    (q1 a b p).1 < (q1 a b q).1 ↔ q0 p q a < 0 := by
  change q11 a b p / q0 a b p < q11 a b q / q0 a b q ↔ _
  rw [div_lt_div_iff₀ hp hq, ← sub_neg]
  have he : q11 a b p * q0 a b q - q11 a b q * q0 a b p =
      q5 a b * q0 p q a := by
    unfold q11 q5 q0
    ring
  rw [he]
  constructor
  · intro hn
    exact lt_of_not_ge fun hn' => (not_lt_of_ge (mul_nonneg (q19 hab).le hn')) hn
  · exact mul_neg_of_pos_of_neg (q19 hab)

private theorem q20 {a b p q : Point} (hab : a ≠ b)
    (hp : 0 < q0 a b p) (hq : 0 < q0 a b q) :
    (q1 a b p).2 < (q1 a b q).2 ↔ 0 < q0 p q b := by
  change (q5 a b - q11 a b p) / q0 a b p <
    (q5 a b - q11 a b q) / q0 a b q ↔ _
  rw [div_lt_div_iff₀ hp hq, ← sub_pos]
  have he : (q5 a b - q11 a b q) * q0 a b p -
      (q5 a b - q11 a b p) * q0 a b q =
      q5 a b * q0 p q b := by
    unfold q11 q5 q0
    ring
  rw [he, mul_pos_iff_of_pos_left (q19 hab)]

private theorem q25 {a b p q r : Point}
    (hp : 0 < q0 a b p) (hq : 0 < q0 a b q) (hr : 0 < q0 a b r) :
    (q0 a b p * q0 a b q * q0 a b r) *
        q0 (q1 a b p) (q1 a b q) (q1 a b r) =
      -(q5 a b)^2 * q0 p q r := by
  simp only [q1, q0] at *
  unfold q5 q11
  field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr]
  ring

section CupsCaps
open scoped Classical

private def turn (up : Bool) (a b c : Point) : Prop :=
  if up then 0 < q0 a b c else q0 a b c < 0

private def q23 (up : Bool) : List Point → Prop
  | a :: b :: c :: l => turn up a b c ∧ q23 up (b :: c :: l)
  | _ => True

private def q74 (up : Bool) (X : Finset Point) (l : List Point) : Prop :=
  (∀ p ∈ l, p ∈ X) ∧ l.Pairwise (fun p q => p.1 < q.1) ∧ q23 up l

private def q33 (up : Bool) (X : Finset Point) (k : ℕ) : Prop :=
  ∃ l, q74 up X l ∧ l.length = k

private theorem q49 {up : Bool} {X Y : Finset Point} {l : List Point}
    (hl : q74 up X l) (hXY : X ⊆ Y) : q74 up Y l :=
  ⟨fun p hp => hXY (hl.1 p hp), hl.2⟩

private theorem q78 {up : Bool} {a b c : Point} (l : List Point)
    (hl : q23 up (l ++ [a, b])) (hc : turn up a b c) :
    q23 up (l ++ [a, b, c]) := by
  induction l with
  | nil => simpa [q23] using hc
  | cons x l ih =>
    cases l with
    | nil =>
      have h := (show turn up x a b ∧ q23 up [a, b] from hl).1
      exact ⟨h, ih (by trivial)⟩
    | cons y l =>
      cases l with
      | nil =>
        exact ⟨(show turn up x y a ∧ q23 up [y, a, b] from hl).1,
          ih (show q23 up [y, a, b] from hl.2)⟩
      | cons z l =>
        exact ⟨(show turn up x y z ∧ q23 up ((y :: z :: l) ++ [a, b]) from hl).1,
          ih (show q23 up ((y :: z :: l) ++ [a, b]) from hl.2)⟩

private theorem q79 {up : Bool} {X : Finset Point} {a b c : Point} {l : List Point}
    (hl : q74 up X (l ++ [a, b])) (hc : c ∈ X) (hbc : b.1 < c.1) (ht : turn up a b c) :
    q74 up X (l ++ [a, b, c]) := by
  rw [show l ++ [a, b, c] = (l ++ [a, b]) ++ [c] by simp]
  refine ⟨?_, List.pairwise_append.2 ⟨hl.2.1, by simp, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hl.1 p hp
    · simpa using (List.mem_singleton.1 hp ▸ hc)
  · intro p hp q hq
    have hqc := List.mem_singleton.1 hq
    subst q
    rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp] at hp
    rcases List.mem_append.1 hp with hp | hp
    · have hsort := hl.2.1
      rw [show l ++ [a,b] = (l ++ [a]) ++ [b] by simp] at hsort
      exact ((List.pairwise_append.1 hsort).2.2 _ hp _ (by simp)).trans hbc
    · simpa [List.mem_singleton.1 hp] using hbc
  · simpa using q78 l hl.2.2 ht

private theorem q66 {l : List Point} (h : 2 ≤ l.length) :
    ∃ pre a b, l = pre ++ [a, b] := by
  have hrevlen : 2 ≤ l.reverse.length := by simpa using h
  cases hr : l.reverse with
  | nil => simp [hr] at hrevlen
  | cons b r =>
    cases r with
    | nil => simp [hr] at hrevlen
    | cons a pre =>
      exact ⟨pre.reverse, a, b, by
        simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hr⟩

private def q83 (s : ℕ) (X : Finset Point) (p : Point) : Prop :=
  ∃ pre a, q74 true X (pre ++ [a, p]) ∧ pre.length = s

private theorem q46 (s : ℕ) (X : Finset Point) :
    ¬ q33 true {p ∈ X | ¬ q83 s X p} (s + 2) := by
  rintro ⟨l, hl, hlen⟩
  obtain ⟨pre, a, p, rfl⟩ := q66 (by omega : 2 ≤ l.length)
  have hp := Finset.mem_filter.1 (hl.1 p (by simp))
  have hpre : pre.length = s := by simpa using hlen
  exact hp.2 ⟨pre, a, q49 hl (Finset.filter_subset _ _), hpre⟩

private theorem q47 (s t : ℕ) (X : Finset Point)
    (hgen : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a.1 < b.1 → b.1 < c.1 → q0 a b c ≠ 0)
    (hc : ¬ q33 true X (s + 3)) (hd : ¬ q33 false X (t + 3)) :
    ¬ q33 false {p ∈ X | q83 s X p} (t + 2) := by
  rintro ⟨l, hl, hlen⟩
  cases l with
  | nil => simp at hlen
  | cons p l =>
    cases l with
    | nil => simp at hlen
    | cons q tail =>
      obtain ⟨hp, pre, a, hcup, hpre⟩ := Finset.mem_filter.1 (hl.1 p (by simp))
      have hq := (Finset.mem_filter.1 (hl.1 q (by simp))).1
      have ha := hcup.1 a (by simp)
      have hap : a.1 < p.1 :=
        (List.pairwise_cons.1 (List.pairwise_append.1 hcup.2.1).2.1).1 p (by simp)
      have hpq : p.1 < q.1 := (List.pairwise_cons.1 hl.2.1).1 q (by simp)
      by_cases hturn : 0 < q0 a p q
      · apply hc
        exact ⟨pre ++ [a, p, q],
          q79 hcup hq hpq (by simpa [turn] using hturn), by simp [hpre]⟩
      · apply hd
        have hneg : q0 a p q < 0 :=
          lt_of_le_of_ne (le_of_not_gt hturn) (hgen a ha p hp q hq hap hpq)
        have hlX := q49 hl (Finset.filter_subset _ _)
        refine ⟨a :: p :: q :: tail,
          ⟨?_, List.pairwise_cons.2 ⟨?_, hlX.2.1⟩, ?_⟩, ?_⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ha
          · exact hlX.1 b hb
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hap
          · exact hap.trans ((List.pairwise_cons.1 hlX.2.1).1 _ hb)
        · change turn false a p q ∧ q23 false (p :: q :: tail)
          exact ⟨by simpa [turn] using hneg, hlX.2.2⟩
        · simp only [List.length_cons] at hlen ⊢
          omega

private theorem q73 {X : Finset Point}
    (hx : Set.InjOn Prod.fst (X : Set Point)) (hX : 1 < X.card) (up : Bool) :
    q33 up X 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hX
  have hne : a.1 ≠ b.1 := fun he => hab (hx ha hb he)
  have hseq {a b : Point} (ha : a ∈ X) (hb : b ∈ X) (hab : a.1 < b.1) :
      q33 up X 2 := by
    refine ⟨[a, b], ⟨?_, ?_, trivial⟩, rfl⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact hb
    · simp [hab]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hseq ha hb h
  · exact hseq hb ha h

private theorem q71 (s t : ℕ) (X : Finset Point)
    (hx : Set.InjOn Prod.fst (X : Set Point))
    (hgen : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a.1 < b.1 → b.1 < c.1 → q0 a b c ≠ 0)
    (hc : ¬ q33 true X (s + 2)) (hd : ¬ q33 false X (t + 2)) :
    X.card ≤ (s + t).choose s := by
  induction s generalizing t X with
  | zero =>
    simpa using (le_of_not_gt fun h => hc (q73 hx h true))
  | succ s ih =>
    induction t generalizing X with
    | zero =>
      simpa using (le_of_not_gt fun h => hd (q73 hx h false))
    | succ t jt =>
      let T := X.filter (q83 s X)
      let U := X.filter (fun p => ¬ q83 s X p)
      have hTX : T ⊆ X := Finset.filter_subset _ _
      have hUX : U ⊆ X := Finset.filter_subset _ _
      have hT : T.card ≤ (s + 1 + t).choose (s + 1) := by
        apply jt T (hx.mono hTX)
        · exact fun a ha b hb c hc hab hbc => hgen a (hTX ha) b (hTX hb) c (hTX hc) hab hbc
        · rintro ⟨l, hl, hlen⟩
          exact hc ⟨l, q49 hl hTX, hlen⟩
        · exact q47 s t X hgen hc hd
      have hU : U.card ≤ (s + (t + 1)).choose s := by
        apply ih (t + 1) U (hx.mono hUX)
        · exact fun a ha b hb c hc hab hbc => hgen a (hUX ha) b (hUX hb) c (hUX hc) hab hbc
        · exact q46 s X
        · rintro ⟨l, hl, hlen⟩
          exact hd ⟨l, q49 hl hUX, hlen⟩
      have hpart : T.card + U.card = X.card :=
        Finset.card_filter_add_card_filter_not (q83 s X)
      have hchoose :
          ((s + 1) + (t + 1)).choose (s + 1) =
            (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show (s + 1) + (t + 1) = (s + (t + 1)) + 1 by omega,
          Nat.choose_succ_succ', show s + (t + 1) = s + 1 + t by omega]
      rw [hchoose, ← hpart]
      exact (Nat.add_le_add hT hU).trans_eq (Nat.add_comm _ _)

private def q7 (up : Bool) (a b c : Point) : ℝ :=
  (if up then 1 else -1) * q0 a b c

private theorem q51 (up : Bool) (a b c : Point) :
    turn up a b c ↔ 0 < q7 up a b c := by
  cases up <;> simp [turn, q7]

private theorem q76 {up : Bool} {a b c d : Point}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h₁ : turn up a b c) (h₂ : turn up b c d) :
    turn up a b d ∧ turn up a c d := by
  rw [q51] at h₁ h₂
  simp only [q51]
  have hleft :
      (c.1 - b.1) * q7 up a b d =
        (d.1 - b.1) * q7 up a b c + (b.1 - a.1) * q7 up b c d := by
    unfold q7 q0
    ring
  have hright :
      (c.1 - b.1) * q7 up a c d =
        (c.1 - a.1) * q7 up b c d + (d.1 - c.1) * q7 up a b c := by
    unfold q7 q0
    ring
  constructor
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hleft]
    exact add_pos (mul_pos (sub_pos.mpr (hbc.trans hcd)) h₁) (mul_pos (sub_pos.mpr hab) h₂)
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hright]
    exact add_pos (mul_pos (sub_pos.mpr (hab.trans hbc)) h₂) (mul_pos (sub_pos.mpr hcd) h₁)

private theorem q84 {up : Bool} {a : Point} {l : List Point}
    (h : q23 up (a :: l)) : q23 up l := by
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
  · trivial
  · trivial
  · exact h.2

private theorem q29 {a b : Point} {l : List Point}
    (h : (a :: b :: l).Pairwise (fun p q => p.1 < q.1)) : a.1 < b.1 :=
  (List.pairwise_cons.1 h).1 b (by simp)

private theorem q77 {up : Bool} {p : Point} {l : List Point} (pre : List Point)
    (hs : (pre ++ p :: l).Pairwise (fun a b => a.1 < b.1))
    (ht : q23 up (pre ++ p :: l)) : q23 up (pre ++ l) := by
  induction pre with
  | nil => exact q84 ht
  | cons a pre ih =>
    cases pre with
    | nil =>
      rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
      · trivial
      · trivial
      · have hs' : (a :: p :: b :: c :: l).Pairwise (fun u v => u.1 < v.1) := hs
        have ht' : q23 up (a :: p :: b :: c :: l) := ht
        have hp := q76 (q29 hs') (q29 hs'.tail)
          (q29 hs'.tail.tail) ht'.1 ht'.2.1
        exact ⟨hp.2, ht'.2.2⟩
    | cons b pre =>
      cases pre with
      | nil =>
        cases l with
        | nil => trivial
        | cons c l =>
          have hs' : (a :: b :: p :: c :: l).Pairwise (fun u v => u.1 < v.1) := hs
          have ht' : q23 up (a :: b :: p :: c :: l) := ht
          have hp := q76 (q29 hs') (q29 hs'.tail)
            (q29 hs'.tail.tail) ht'.1 ht'.2.1
          exact ⟨hp.1, ih hs'.tail ht'.2⟩
      | cons c pre =>
        have ht' : q23 up (a :: b :: c :: (pre ++ p :: l)) := ht
        exact ⟨ht'.1, ih hs.tail ht'.2⟩

private theorem q56 {up : Bool} {l₁ l₂ : List Point} (h : List.Sublist l₁ l₂)
    (pre : List Point) (hs : (pre ++ l₂).Pairwise (fun a b => a.1 < b.1))
    (ht : q23 up (pre ++ l₂)) : q23 up (pre ++ l₁) := by
  induction h generalizing pre with
  | slnil => exact ht
  | cons a h ih =>
    apply ih pre
    · apply List.Pairwise.sublist _ hs
      exact (List.Sublist.refl _).append (List.Sublist.cons _ (List.Sublist.refl _))
    · exact q77 pre hs ht
  | cons_cons a h ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a]) (by simpa only [List.append_assoc, List.singleton_append] using hs)
        (by simpa only [List.append_assoc, List.singleton_append] using ht)

private theorem q80 {up : Bool} {X : Finset Point} {l : List Point}
    (h : q74 up X l) {a b c : Point} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) : turn up a b c := by
  let r : Point → Point → Prop := fun a b => a.1 < b.1
  let : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have htri : [a, b, c].Pairwise r := by simp [r, hab, hbc, hab.trans hbc]
  have hsub : [a, b, c] ⊆ l := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hsublist : List.Sublist [a, b, c] l :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset htri.nodup hsub) htri h.2.1
  have hh := q56 hsublist [] h.2.1 h.2.2
  exact hh.1

/-- Asymmetric cups and caps: more than C(s+t,s) points in general position contain an
(s+2)-cup or a (t+2)-cap. -/
private theorem q70 (s t : ℕ) (X : Finset (ℝ × ℝ)) (hX : q10 X)
    (hcard : (s + t).choose s < X.card) :
    (∃ Y ⊆ X, Y.card = s + 2 ∧ Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 → 0 < q0 a b c) ∨
    (∃ Y ⊆ X, Y.card = t + 2 ∧ Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 → q0 a b c < 0) := by
  have key : ∀ (up : Bool) (k : ℕ), q33 up X k →
      ∃ Y ⊆ X, Y.card = k ∧ Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 → turn up a b c := by
    rintro up k ⟨l, hl, hlen⟩
    have hnodup : l.Nodup := by
      apply hl.2.1.imp
      intro a b hab he
      subst b
      exact (lt_irrefl _) hab
    have hsub : l.toFinset ⊆ X := fun p hp => hl.1 p (List.mem_toFinset.1 hp)
    refine ⟨l.toFinset, hsub, (List.toFinset_card_of_nodup hnodup).trans hlen,
      hX.1.mono (Finset.coe_subset.mpr hsub), ?_⟩
    intro a ha b hb c hc hab hbc
    exact q80 hl (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb)
      (List.mem_toFinset.1 hc) hab hbc
  by_contra hcon
  rw [not_or] at hcon
  have h1 : ¬ q33 true X (s + 2) := fun h => hcon.1 (by
    obtain ⟨Y, hYX, hYc, hYi, hYt⟩ := key true _ h
    exact ⟨Y, hYX, hYc, hYi, fun a ha b hb c hc hab hbc => by
      simpa [turn] using hYt a ha b hb c hc hab hbc⟩)
  have h2 : ¬ q33 false X (t + 2) := fun h => hcon.2 (by
    obtain ⟨Y, hYX, hYc, hYi, hYt⟩ := key false _ h
    exact ⟨Y, hYX, hYc, hYi, fun a ha b hb c hc hab hbc => by
      simpa [turn] using hYt a ha b hb c hc hab hbc⟩)
  exact absurd (q71 s t X hX.1 hX.2 h1 h2) (not_le.mpr hcard)

end CupsCaps

private theorem q16 {X : Finset Point} (hX : q10 X)
    {a b c : Point} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : q0 a b c ≠ 0 := by
  intro he
  have hcab := (q9 c a b).trans he
  have hbca := (q9 a b c).symm.trans he
  have hbac : q0 b a c = 0 := by rw [q13 b a c, he, neg_zero]
  have hacb : q0 a c b = 0 := by rw [q15 a c b, he, neg_zero]
  have hcba : q0 c b a = 0 := by rw [q24 c b a, he, neg_zero]
  have habx : a.1 ≠ b.1 := fun e => hab (hX.1 ha hb e)
  have hbcx : b.1 ≠ c.1 := fun e => hbc (hX.1 hb hc e)
  have hacx : a.1 ≠ c.1 := fun e => hac (hX.1 ha hc e)
  rcases lt_or_gt_of_ne habx with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hbcx with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hacx with h₃ | h₃
  all_goals first
    | exact hX.2 a ha b hb c hc h₁ h₂ he
    | exact hX.2 a ha c hc b hb h₃ h₂ hacb
    | exact hX.2 b hb a ha c hc h₁ h₃ hbac
    | exact hX.2 b hb c hc a ha h₂ h₃ hbca
    | exact hX.2 c hc a ha b hb h₃ h₁ hcab
    | exact hX.2 c hc b hb a ha h₂ h₁ hcba

private theorem q28 {a b : Point} {X : Finset Point} (hab : a ≠ b)
    (hpos : ∀ p ∈ X, 0 < q0 a b p)
    (ha : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → q0 p q a ≠ 0) :
    Set.InjOn (fun p => (q1 a b p).1) (X : Set Point) := by
  intro p hp q hq he
  by_contra hne
  rcases lt_or_gt_of_ne (ha p hp q hq hne) with h | h
  · exact (ne_of_lt ((q27 hab (hpos p hp) (hpos q hq)).2 h)) he
  · rw [q13 p q a] at h
    exact (ne_of_lt ((q27 hab (hpos q hq) (hpos p hp)).2 (neg_pos.mp h))) he.symm

private theorem q43 {a b p q : Point} (hab : a ≠ b)
    (hp : 0 < q0 a b p) (hq : 0 < q0 a b q) (h : q0 p q b ≠ 0) :
    (q1 a b p).2 ≠ (q1 a b q).2 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [q13 p q b] at h
    exact (ne_of_lt ((q20 hab hq hp).2 (neg_lt_zero.mp h))).symm
  · exact ne_of_lt ((q20 hab hp hq).2 h)

private theorem q38 {a b : Point} {X : Finset Point}
    (hab : a ≠ b) (hpos : ∀ p ∈ X, 0 < q0 a b p)
    (ha : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → q0 p q a ≠ 0)
    (hX : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ q → q ≠ r → p ≠ r → q0 p q r ≠ 0) :
    q10 (X.image (q1 a b)) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.mp hq
    exact congrArg _ (q28 hab hpos ha hp₀ hq₀ he)
  · intro p hp q hq r hr hpq hqr he
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.mp hq
    obtain ⟨r₀, hr₀, rfl⟩ := mem_image.mp hr
    have hn := hX p₀ hp₀ q₀ hq₀ r₀ hr₀
      (fun e => hpq.ne (congrArg (fun p => (q1 a b p).1) e))
      (fun e => hqr.ne (congrArg (fun p => (q1 a b p).1) e))
      (fun e => (hpq.trans hqr).ne (congrArg (fun p => (q1 a b p).1) e))
    have he' := q25 (hpos p₀ hp₀) (hpos q₀ hq₀) (hpos r₀ hr₀)
    rw [he, mul_zero] at he'
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (q19 hab).ne')) hn) he'.symm

private theorem q58 {a b p q r : Point} (hab : a ≠ b)
    (hp : 0 < q0 a b p) (hq : 0 < q0 a b q) (hr : 0 < q0 a b r) :
    (0 < q0 (q1 a b p) (q1 a b q) (q1 a b r) ↔ q0 p q r < 0) ∧
    (q0 (q1 a b p) (q1 a b q) (q1 a b r) < 0 ↔ 0 < q0 p q r) := by
  have he := q25 hp hq hr
  have hd : 0 < q0 a b p * q0 a b q * q0 a b r := by positivity
  have hm : 0 < (q5 a b)^2 := pow_pos (q19 hab) _
  constructor
  · rw [← mul_pos_iff_of_pos_left hd, he, neg_mul, neg_pos, mul_comm]
    constructor
    · intro hn
      exact lt_of_not_ge fun hn' => (not_lt_of_ge (mul_nonneg hn' hm.le)) hn
    · exact fun h => mul_neg_of_neg_of_pos h hm
  · have fac (x y : ℝ) (hx : 0 < x) : x * y < 0 ↔ y < 0 := by
      exact ⟨fun h => lt_of_not_ge fun h' => (not_lt_of_ge (mul_nonneg hx.le h')) h,
        mul_neg_of_pos_of_neg hx⟩
    rw [← fac _ _ hd, he, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hm]

private theorem orient_angular_interval {a p u v r : Point}
    (huv : q0 a u v < 0) (hup : q0 a u p < 0) (hpv : q0 a p v < 0) :
    (q0 a u r < 0 → q0 a v r < 0 → q0 a p r < 0) ∧
    (0 < q0 a u r → 0 < q0 a v r → 0 < q0 a p r) := by
  have he : q0 a u v * q0 a p r =
      q0 a p v * q0 a u r + q0 a u p * q0 a v r := by
    unfold q0
    ring
  constructor
  · intro hur hvr
    have h := add_pos (mul_pos_of_neg_of_neg hpv hur) (mul_pos_of_neg_of_neg hup hvr)
    rw [← he] at h
    exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg huv.le hh)) h
  · intro hur hvr
    have h := add_neg (mul_neg_of_neg_of_pos hpv hur) (mul_neg_of_neg_of_pos hup hvr)
    rw [← he] at h
    exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos huv.le hh)) h

private theorem q64 {α : Type*} (S : Finset α) (R : α → α → Prop)
    (hir : ∀ x, ¬ R x x) (ht : ∀ {x y z}, R x y → R y z → R x z)
    {a b : ℕ} (ha : 0 < a) (hsize : a * b < S.card) :
    (∃ C ⊆ S, a ≤ C.card ∧ IsChain R (C : Set α)) ∨
      ∃ A ⊆ S, b < A.card ∧ IsAntichain R (A : Set α) := by
  classical
  by_cases hc : ∃ C ⊆ S, a ≤ C.card ∧ IsChain R (C : Set α)
  · exact Or.inl hc
  right
  let below (p : α) := S.powerset.filter fun (C : Finset α) =>
    IsChain R (C : Set α) ∧ ∀ q ∈ C, R q p
  let rank (p : α) := (below p).sup Finset.card
  have extend {C : Finset α} {p : α} (hC : C ∈ below p) (hp : p ∈ S) :
      insert p C ⊆ S ∧ IsChain R ((insert p C : Finset α) : Set α) ∧
        (insert p C).card = C.card + 1 := by
    obtain ⟨hCS, hchain, hrel⟩ := mem_filter.mp hC
    have hpn : p ∉ C := fun h => hir p (hrel p h)
    refine ⟨insert_subset hp (mem_powerset.mp hCS), ?_, card_insert_of_notMem hpn⟩
    rw [coe_insert]
    exact hchain.insert (fun q hq _ => Or.inr (hrel q hq))
  have hlt p (hp : p ∈ S) : rank p < a := by
    change (below p).sup Finset.card < a
    apply (Finset.sup_lt_iff ha).mpr
    intro C hC
    obtain ⟨hsub, hchain, hcard⟩ := extend hC hp
    have hbound : ¬ a ≤ (insert p C).card := fun hle =>
      hc ⟨insert p C, hsub, hle, hchain⟩
    omega
  have hrank {p q} (hp : p ∈ S) (hpq : R p q) : rank p < rank q := by
    have hne : (below p).Nonempty := ⟨∅, by simp [below]⟩
    obtain ⟨C, hC, he⟩ := Finset.exists_mem_eq_sup (below p) hne Finset.card
    obtain ⟨hsub, hchain, hcard⟩ := extend hC hp
    have hm : insert p C ∈ below q := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hsub, hchain, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hpq
      · exact ht ((mem_filter.mp hC).2.2 x hx) hpq
    have hbnd : (insert p C).card ≤ rank q := Finset.le_sup hm
    change rank p = C.card at he
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := Finset.range a) (f := rank)
    (fun p hp => mem_range.mpr (hlt p hp)) (by simpa using hsize)
  refine ⟨S.filter (fun p => rank p = j), filter_subset _ _, hj, ?_⟩
  intro p hp q hq _ hpq
  obtain ⟨hpS, hpj⟩ := mem_filter.mp hp
  obtain ⟨_, hqj⟩ := mem_filter.mp hq
  exact (hrank hpS hpq).ne (hpj.trans hqj.symm)

private theorem q18 {X : Finset Point}
    {tag : Point → ℕ} {key : Point → ℝ}
    (hinj : Set.InjOn (fun p => toLex (tag p, key p)) (X : Set Point))
    (hone : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, tag a = tag b → tag b = tag c →
      key a < key b → key b < key c → q0 a b c < 0)
    (htwo : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, tag a = tag b → tag a ≠ tag c →
      key a < key b → q0 a b c < 0)
    (hthree : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, tag a < tag b → tag b < tag c →
      q0 a b c < 0) :
    q3 X := by
  refine q22 hinj (fun a ha b hb c hc hab hbc => ?_)
  obtain ⟨hab, hkab⟩ := Prod.Lex.toLex_lt_toLex'.mp hab
  obtain ⟨hbc, hkbc⟩ := Prod.Lex.toLex_lt_toLex'.mp hbc
  rcases hab.eq_or_lt with hab | hab <;> rcases hbc.eq_or_lt with hbc | hbc
  · exact hone a ha b hb c hc hab hbc (hkab hab) (hkbc hbc)
  · exact htwo a ha b hb c hc hab ((hab.le.trans_lt hbc).ne) (hkab hab)
  · rw [q9]
    exact htwo b hb c hc a ha hbc hab.ne' (hkbc hbc)
  · exact hthree a ha b hb c hc hab hbc

private theorem q35 {B C : Finset Point} (hdisj : Disjoint B C)
    {keyB keyC : Point → ℝ}
    (hBi : Set.InjOn keyB (B : Set Point)) (hCi : Set.InjOn keyC (C : Set Point))
    (hB : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, keyB p < keyB q → keyB q < keyB r →
      q0 p q r < 0)
    (hC : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, keyC p < keyC q → keyC q < keyC r →
      q0 p q r < 0)
    (hBC : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ C, keyB p < keyB q → q0 p q r < 0)
    (hCB : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ B, keyC p < keyC q → q0 p q r < 0) :
    q3 (B ∪ C) := by
  classical
  let tag (p : Point) : ℕ := if p ∈ B then 0 else 1
  let key (p : Point) : ℝ := if p ∈ B then keyB p else keyC p
  have hzero {p : Point} (hp : p ∈ B) : tag p = 0 ∧ key p = keyB p := by simp [tag, key, hp]
  have hone {p : Point} (hp : p ∈ C) : tag p = 1 ∧ key p = keyC p := by
    have hnot : p ∉ B := fun h => Finset.disjoint_left.mp hdisj h hp
    simp [tag, key, hnot]
  have hcase (p : Point) (hp : p ∈ B ∪ C) :
      (p ∈ B ∧ tag p = 0 ∧ key p = keyB p) ∨
      (p ∈ C ∧ tag p = 1 ∧ key p = keyC p) := by
    rcases mem_union.mp hp with hp | hp
    · exact Or.inl ⟨hp, hzero hp⟩
    · exact Or.inr ⟨hp, hone hp⟩
  refine q18 (tag := tag) (key := key) ?_ ?_ ?_ ?_
  · intro p hp q hq he
    have he' := congrArg ofLex he
    have ht : tag p = tag q := congrArg Prod.fst he'
    have hk : key p = key q := congrArg Prod.snd he'
    rcases hcase p hp with ⟨hp, htp, hkp⟩ | ⟨hp, htp, hkp⟩ <;>
      rcases hcase q hq with ⟨hq, htq, hkq⟩ | ⟨hq, htq, hkq⟩ <;>
      rw [htp, htq] at ht <;> try contradiction
    · exact hBi hp hq (by simpa [hkp, hkq] using hk)
    · exact hCi hp hq (by simpa [hkp, hkq] using hk)
  · intro a ha b hb c hc hab hbc hka hkb
    rcases hcase a ha with ⟨ha, hta, hxa⟩ | ⟨ha, hta, hxa⟩ <;>
      rcases hcase b hb with ⟨hb, htb, hxb⟩ | ⟨hb, htb, hxb⟩ <;>
      rcases hcase c hc with ⟨hc, htc, hxc⟩ | ⟨hc, htc, hxc⟩ <;>
      rw [hta, htb] at hab <;> rw [htb, htc] at hbc <;> try contradiction
    · exact hB a ha b hb c hc (by simpa [hxa, hxb] using hka) (by simpa [hxb, hxc] using hkb)
    · exact hC a ha b hb c hc (by simpa [hxa, hxb] using hka) (by simpa [hxb, hxc] using hkb)
  · intro a ha b hb c hc hab hac hk
    rcases hcase a ha with ⟨ha, hta, hxa⟩ | ⟨ha, hta, hxa⟩ <;>
      rcases hcase b hb with ⟨hb, htb, hxb⟩ | ⟨hb, htb, hxb⟩ <;>
      rcases hcase c hc with ⟨hc, htc, hxc⟩ | ⟨hc, htc, hxc⟩ <;>
      rw [hta, htb] at hab <;> rw [hta, htc] at hac <;> try contradiction
    · exact hBC a ha b hb c hc (by simpa [hxa, hxb] using hk)
    · exact hCB a ha b hb c hc (by simpa [hxa, hxb] using hk)
  · intro a ha b hb c hc hab hbc
    rcases hcase a ha with ⟨_, hta, _⟩ | ⟨_, hta, _⟩ <;>
      rcases hcase b hb with ⟨_, htb, _⟩ | ⟨_, htb, _⟩ <;>
      rcases hcase c hc with ⟨_, htc, _⟩ | ⟨_, htc, _⟩ <;>
      rw [hta, htb] at hab <;> rw [htb, htc] at hbc <;> omega

private structure q14 (a b : Point) (B : Finset Point) : Prop where
  distinct : a ≠ b
  side : ∀ p ∈ B, 0 < q0 a b p
  first : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → q0 p q a ≠ 0
  second : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → q0 p q b ≠ 0
  triples : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, p ≠ q → q ≠ r → p ≠ r → q0 p q r ≠ 0

private theorem q14.mono {a b : Point} {B C : Finset Point}
    (hB : q14 a b B) (hCB : C ⊆ B) : q14 a b C :=
  ⟨hB.distinct, fun p hp => hB.side p (hCB hp),
    fun p hp q hq => hB.first p (hCB hp) q (hCB hq),
    fun p hp q hq => hB.second p (hCB hp) q (hCB hq),
    fun p hp q hq r hr => hB.triples p (hCB hp) q (hCB hq) r (hCB hr)⟩

private theorem q65 {a b : Point} {B X : Finset Point}
    (hX : q10 X) (hBX : B ⊆ X) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hside : ∀ p ∈ B, 0 < q0 a b p) : q14 a b B := by
  have hne {p : Point} (hp : p ∈ B) : p ≠ a ∧ p ≠ b := by
    constructor <;> rintro rfl <;> have ht := hside _ hp <;> unfold q0 at ht <;> nlinarith only [ht]
  exact ⟨hab, hside,
    fun p hp q hq hpq => q16 hX (hBX hp) (hBX hq) ha hpq
      (hne hq).1 (hne hp).1,
    fun p hp q hq hpq => q16 hX (hBX hp) (hBX hq) hb hpq
      (hne hq).2 (hne hp).2,
    fun p hp q hq r hr => q16 hX (hBX hp) (hBX hq) (hBX hr)⟩

private noncomputable def q2 (a b p : Point) : ℝ :=
  (q1 a b p).1

private theorem q14.inj {a b : Point} {B : Finset Point} (h : q14 a b B) :
    Set.InjOn (q2 a b) (B : Set Point) :=
  q28 h.distinct h.side h.first

private def q4 (a b : Point) (up : Bool) (B : Finset Point) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, q2 a b p < q2 a b q →
    q2 a b q < q2 a b r → turn up p q r

private def q12 (a b : Point) (B : Finset Point) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, q2 a b p < q2 a b q →
    (q1 a b p).2 < (q1 a b q).2

private def q8 (a b : Point) (B : Finset Point) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, q2 a b p < q2 a b q →
    (q1 a b q).2 < (q1 a b p).2

private theorem q40 {a b : Point} {B : Finset Point} {h w : ℕ}
    (hB : q14 a b B) (hh : 0 < h) (hcard : h * w < B.card) :
    (∃ C ⊆ B, h ≤ C.card ∧ q12 a b C) ∨
      ∃ C ⊆ B, w < C.card ∧ q8 a b C := by
  let R (p q : Point) := q2 a b p < q2 a b q ∧
    (q1 a b p).2 < (q1 a b q).2
  obtain hchain | hanti := q64 B R
    (fun p h => (lt_irrefl _) h.1)
    (fun hpq hqr => ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩) hh hcard
  · obtain ⟨C, hCB, hc, hC⟩ := hchain
    refine Or.inl ⟨C, hCB, hc, fun p hp q hq hpq => ?_⟩
    rcases hC hp hq (fun e => hpq.ne (congrArg (q2 a b) e)) with hr | hr
    · exact hr.2
    · exact (hpq.not_gt hr.1).elim
  · obtain ⟨C, hCB, hc, hC⟩ := hanti
    refine Or.inr ⟨C, hCB, hc, fun p hp q hq hpq => ?_⟩
    have hne : p ≠ q := fun e => hpq.ne (congrArg (q2 a b) e)
    have hp' := hCB hp
    have hq' := hCB hq
    rcases lt_or_gt_of_ne (q43 hB.distinct (hB.side p hp')
      (hB.side q hq') (hB.second p hp' q hq' hne)) with hr | hr
    · exact (hC hp hq hne ⟨hpq, hr⟩).elim
    · exact hr

private theorem q62 {a b : Point} {B : Finset Point} {up : Bool}
    (hB : q14 a b B) (hturn : q4 a b up B) : q3 B := by
  cases up
  · exact q22 hB.inj hturn
  · refine q22 (key := fun p => -q2 a b p)
      (fun p hp q hq h => hB.inj hp hq (neg_injective h)) ?_
    intro p hp q hq r hr hpq hqr
    rw [q24 p q r, neg_lt_zero]
    exact hturn r hr q hq p hp (neg_lt_neg_iff.mp hqr) (neg_lt_neg_iff.mp hpq)

private theorem q39 {a b : Point} {B : Finset Point}
    (hB : q14 a b B) (s t : ℕ) (hcard : (s + t).choose s < B.card) :
    (∃ C ⊆ B, C.card = s + 2 ∧ q4 a b false C) ∨
      (∃ C ⊆ B, C.card = t + 2 ∧ q4 a b true C) := by
  classical
  let f := q1 a b
  have hfi : Set.InjOn f (B : Set Point) :=
    fun _ hp _ hq h => hB.inj hp hq (congrArg Prod.fst h)
  have hg : q10 (B.image f) :=
    q38 hB.distinct hB.side hB.first hB.triples
  have hcard' : (s + t).choose s < (B.image f).card := by
    rwa [Finset.card_image_of_injOn hfi]
  have liftImage {D : Finset Point} (hD : D ⊆ B.image f) :
      ∃ C ⊆ B, C.card = D.card ∧ ∀ p ∈ C, f p ∈ D := by
    let C := B.filter fun p => f p ∈ D
    have hC : C ⊆ B := filter_subset _ _
    have he : C.image f = D := by
      ext z
      constructor
      · intro hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hp).2
      · intro hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (hD hz)
        exact mem_image_of_mem f (mem_filter.mpr ⟨hp, hz⟩)
    exact ⟨C, hC, by rw [← he, Finset.card_image_of_injOn (hfi.mono hC)],
      fun p hp => (mem_filter.mp hp).2⟩
  rcases q70 s t _ hg hcard' with
    ⟨D, hD, hd, _, hturn⟩ | ⟨D, hD, hd, _, hturn⟩
  · obtain ⟨C, hC, hc, him⟩ := liftImage hD
    refine Or.inl ⟨C, hC, hc.trans hd, fun p hp q hq r hr hpq hqr => ?_⟩
    exact (q58 hB.distinct (hB.side p (hC hp)) (hB.side q (hC hq))
      (hB.side r (hC hr))).1.mp (hturn _ (him p hp) _ (him q hq) _ (him r hr) hpq hqr)
  · obtain ⟨C, hC, hc, him⟩ := liftImage hD
    refine Or.inr ⟨C, hC, hc.trans hd, fun p hp q hq r hr hpq hqr => ?_⟩
    exact (q58 hB.distinct (hB.side p (hC hp)) (hB.side q (hC hq))
      (hB.side r (hC hr))).2.mp (hturn _ (him p hp) _ (him q hq) _ (him r hr) hpq hqr)

private theorem q53 {a b : Point} {B : Finset Point} {m : ℕ}
    (hB : q14 a b B) (hcard : 2 ^ m < B.card) :
    ∃ C ⊆ B, ∃ D ⊆ B, q4 a b true C ∧ q4 a b false D ∧
      m < C.card + D.card := by
  classical
  have largest (up : Bool) :
      ∃ C ⊆ B, q4 a b up C ∧
        ∀ Y ⊆ B, q4 a b up Y → Y.card ≤ C.card := by
    let F := B.powerset.filter (q4 a b up)
    have hF : F.Nonempty := ⟨∅, by simp [F, q4]⟩
    obtain ⟨C, hC, hc⟩ := Finset.exists_max_image F Finset.card hF
    exact ⟨C, mem_powerset.mp (mem_filter.mp hC).1, (mem_filter.mp hC).2,
      fun Y hY hy => hc Y (mem_filter.mpr ⟨mem_powerset.mpr hY, hy⟩)⟩
  obtain ⟨C, hC, hc, hmaxC⟩ := largest true
  obtain ⟨D, hD, hd, hmaxD⟩ := largest false
  refine ⟨C, hC, D, hD, hc, hd, lt_of_not_ge fun h => ?_⟩
  let s := D.card - 1
  let t := C.card - 1
  have hst : s + t ≤ m := by dsimp [s, t]; omega
  have hchoose := (Nat.choose_le_two_pow (s + t) s).trans
    (Nat.pow_le_pow_right (by decide) hst)
  rcases q39 hB s t (hchoose.trans_lt hcard) with
    ⟨Y, hY, hy, hturn⟩ | ⟨Y, hY, hy, hturn⟩
  · have hbound := hmaxD Y hY hturn
    dsimp [s] at hy
    omega
  · have hbound := hmaxC Y hY hturn
    dsimp [t] at hy
    omega

private theorem q21 {a b p q : Point} {B : Finset Point}
    (hB : q14 a b B) (hp : p ∈ B) (hq : q ∈ B)
    (h : q2 a b p < q2 a b q) : q0 p q a < 0 :=
  (q27 hB.distinct (hB.side p hp) (hB.side q hq)).mp h

private theorem q26 {a b p q : Point} {B : Finset Point}
    (hB : q14 a b B) (hmono : q12 a b B) (hp : p ∈ B) (hq : q ∈ B)
    (h : q2 a b p < q2 a b q) : 0 < q0 p q b :=
  (q20 hB.distinct (hB.side p hp) (hB.side q hq)).mp (hmono p hp q hq h)

private theorem q54 {a b p q : Point} {B : Finset Point}
    (hB : q14 a b B) (hanti : q8 a b B) (hp : p ∈ B) (hq : q ∈ B)
    (h : q2 a b p < q2 a b q) : q0 p q b < 0 := by
  rw [q13 p q b, neg_lt_zero]
  exact (q20 hB.distinct (hB.side q hq) (hB.side p hp)).mp (hanti p hp q hq h)

/-- A positive-turn chain in a pocket and a negative-turn chain in its clockwise successor
join to form a convex set. The anchor pairs span the adjacent pockets. -/
private theorem q36 {a b c d : Point} {B C : Finset Point}
    (hB : q14 a b B) (hC : q14 c d C) (hdisj : Disjoint B C)
    (hmB : q12 a b B) (hmC : q12 c d C)
    (htB : q4 a b true B) (htC : q4 c d false C)
    (hBC : ∀ p ∈ B, ∀ r ∈ C, 0 < q0 p a r ∧ q0 p r b < 0)
    (hCB : ∀ p ∈ C, ∀ r ∈ B, q0 p c r < 0 ∧ 0 < q0 p r d) :
    q3 (B ∪ C) := by
  refine q35 (keyB := fun p => -q2 a b p)
    (keyC := q2 c d) hdisj (fun p hp q hq he => hB.inj hp hq (neg_injective he))
    hC.inj ?_ htC ?_ ?_
  · intro p hp q hq r hr hpq hqr
    rw [q24 p q r, neg_lt_zero]
    exact htB r hr q hq p hp (neg_lt_neg_iff.mp hqr) (neg_lt_neg_iff.mp hpq)
  · intro p hp q hq r hr hpq
    have hqp := neg_lt_neg_iff.mp hpq
    obtain ⟨h₁, h₂⟩ := hBC q hq r hr
    rw [q13 p q r, neg_lt_zero]
    apply q41 (a := a) (b := b) (by rw [q9 q a b]; exact hB.side q hq) h₁ h₂
    · exact q21 hB hq hp hqp
    · exact q26 hB hmB hq hp hqp
  · intro p hp q hq r hr hpq
    obtain ⟨h₁, h₂⟩ := hCB p hp r hr
    apply q44 (a := c) (b := d) (by rw [q9 p c d]; exact hC.side p hp) h₁ h₂
    · exact q21 hC hp hq hpq
    · exact q26 hC hmC hp hq hpq

/-- Outward-facing caps from separated pockets can be joined in their pocket order. -/
private theorem q34 (s : Finset ℕ) (B : ℕ → Finset Point)
    (a b : ℕ → Point)
    (hpocket : ∀ i ∈ s, q14 (a i) (b i) (B i))
    (hanti : ∀ i ∈ s, q8 (a i) (b i) (B i))
    (hturn : ∀ i ∈ s, q4 (a i) (b i) false (B i))
    (hsec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ p ∈ B i, ∀ r ∈ B j, 0 < q0 p (a i) r ∧ 0 < q0 p r (b i))
    (hthree : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
      ∀ p ∈ B i, ∀ q ∈ B j, ∀ r ∈ B k, q0 p q r < 0) :
    q3 (s.biUnion B) := by
  classical
  have hc (p : Point) (hp : p ∈ s.biUnion B) : ∃ i ∈ s, p ∈ B i := mem_biUnion.mp hp
  let tag (p : Point) := if hp : p ∈ s.biUnion B then (hc p hp).choose else 0
  let key (p : Point) := q2 (a (tag p)) (b (tag p)) p
  have htag {p : Point} (hp : p ∈ s.biUnion B) : tag p ∈ s ∧ p ∈ B (tag p) := by
    simpa only [tag, dif_pos hp] using (hc p hp).choose_spec
  refine q18 (tag := tag) (key := key) ?_ ?_ ?_ ?_
  · intro p hp q hq he
    have ht : tag p = tag q := congrArg (fun w => (ofLex w).1) he
    have hk : key p = key q := congrArg (fun w => (ofLex w).2) he
    exact (hpocket _ (htag hp).1).inj (htag hp).2 (ht ▸ (htag hq).2)
      (by simpa only [key, ← ht] using hk)
  · intro p hp q hq r hr he₁ he₂ hpq hqr
    have her : tag p = tag r := he₁.trans he₂
    apply hturn _ (htag hp).1 p (htag hp).2 q (he₁ ▸ (htag hq).2)
      r (her ▸ (htag hr).2)
    · simpa only [key, ← he₁] using hpq
    · simpa only [key, ← he₁, ← her] using hqr
  · intro p hp q hq r hr he hne hk
    have hh := hpocket _ (htag hp).1
    have hq' : q ∈ B (tag p) := he ▸ (htag hq).2
    have hk' : q2 (a (tag p)) (b (tag p)) p < q2 (a (tag p)) (b (tag p)) q := by
      simpa only [key, ← he] using hk
    obtain ⟨h₁, h₂⟩ := hsec _ (htag hp).1 _ (htag hr).1 hne p (htag hp).2 r (htag hr).2
    apply q60 (by rw [q9 p (a (tag p)) (b (tag p))]; exact hh.side p (htag hp).2) h₁ h₂
    · exact q21 hh (htag hp).2 hq' hk'
    · exact q54 hh (hanti _ (htag hp).1) (htag hp).2 hq' hk'
  · intro p hp q hq r hr hpq hqr
    exact hthree _ (htag hp).1 _ (htag hq).1 _ (htag hr).1 hpq hqr
      p (htag hp).2 q (htag hq).2 r (htag hr).2

private theorem q55 {X : Finset Point} {k d n : ℕ}
    (a b : ℕ → Point) (B : ℕ → Finset Point)
    (hsub : ∀ i ≤ k, B i ⊆ X)
    (hpocket : ∀ i ≤ k, q14 (a i) (b i) (B i))
    (hmono : ∀ i ≤ k, q12 (a i) (b i) (B i))
    (hlarge : ∀ i ≤ k, 2 ^ (n + d) < (B i).card)
    (hdisj : ∀ i < k, Disjoint (B i) (B (i + 1)))
    (hforward : ∀ i < k, ∀ p ∈ B i, ∀ r ∈ B (i + 1),
      0 < q0 p (a i) r ∧ q0 p r (b i) < 0)
    (hback : ∀ i < k, ∀ p ∈ B (i + 1), ∀ r ∈ B i,
      q0 p (a (i + 1)) r < 0 ∧ 0 < q0 p r (b (i + 1)))
    (hlen : n ≤ k * (d + 1)) :
    ∃ Y ⊆ X, Y.card = n ∧ q3 Y := by
  classical
  by_contra hn
  have hchoices (i : ℕ) :
      ∃ C D : Finset Point, i ≤ k →
        C ⊆ B i ∧ D ⊆ B i ∧ q4 (a i) (b i) true C ∧
          q4 (a i) (b i) false D ∧ n + d ≤ C.card + D.card := by
    by_cases hi : i ≤ k
    · obtain ⟨C, hC, D, hD, hc, hd, hsum⟩ :=
        q53 (hpocket i hi) (hlarge i hi)
      exact ⟨C, D, fun _ => ⟨hC, hD, hc, hd, hsum.le⟩⟩
    · exact ⟨∅, ∅, fun h => (hi h).elim⟩
  choose C D hCD using hchoices
  have hcsmall (i : ℕ) (hi : i ≤ k) : (C i).card < n := by
    obtain ⟨hC, _, hc, _, _⟩ := hCD i hi
    exact lt_of_not_ge fun h => hn
      (q17 (hC.trans (hsub i hi)) (q62 ((hpocket i hi).mono hC) hc) h)
  have hpairs (i : ℕ) (hi : i < k) : (C i).card + (D (i + 1)).card < n := by
    have hi' : i + 1 ≤ k := by omega
    obtain ⟨hC, _, hc, _, _⟩ := hCD i hi.le
    obtain ⟨_, hD, _, hd, _⟩ := hCD (i + 1) hi'
    have hsep : Disjoint (C i) (D (i + 1)) := (hdisj i hi).mono hC hD
    have hconv := q36
      ((hpocket i hi.le).mono hC) ((hpocket (i + 1) hi').mono hD) hsep
      (fun p hp q hq => hmono i hi.le p (hC hp) q (hC hq))
      (fun p hp q hq => hmono (i + 1) hi' p (hD hp) q (hD hq)) hc hd
      (fun p hp r hr => hforward i hi p (hC hp) r (hD hr))
      (fun p hp r hr => hback i hi p (hD hp) r (hC hr))
    have hsub' : C i ∪ D (i + 1) ⊆ X := union_subset (hC.trans (hsub i hi.le))
      (hD.trans (hsub (i + 1) hi'))
    refine lt_of_not_ge fun h => hn (q17 hsub' hconv ?_)
    rwa [Finset.card_union_of_disjoint hsep]
  have hgrow := q61 (a := fun i => (C i).card) (b := fun i => (D i).card)
    (fun i hi => (hCD i hi).2.2.2.2) hpairs
  have hsmall := hcsmall k le_rfl
  omega

private theorem q37 {X B : Finset Point} {a b : Point} {s n : ℕ}
    (hBX : B ⊆ X) (hB : q14 a b B) (hanti : q8 a b B)
    (hcard : (s + n).choose s < B.card) :
    (∃ C ⊆ B, C.card = s + 2 ∧ q4 a b false C ∧ q8 a b C) ∨
      ∃ Y ⊆ X, Y.card = n ∧ q3 Y := by
  rcases q39 hB s n hcard with ⟨C, hC, hc, ht⟩ | ⟨C, hC, hc, ht⟩
  · exact Or.inl ⟨C, hC, hc, ht, fun p hp q hq => hanti p (hC hp) q (hC hq)⟩
  · exact Or.inr (q17 (hC.trans hBX) (q62 (hB.mono hC) ht) (by omega))

private theorem q32 {X : Finset Point} {n : ℕ}
    (s : Finset ℕ) (B : ℕ → Finset Point) (a b : ℕ → Point)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hsub : ∀ i ∈ s, B i ⊆ X)
    (hpocket : ∀ i ∈ s, q14 (a i) (b i) (B i))
    (hanti : ∀ i ∈ s, q8 (a i) (b i) (B i))
    (hturn : ∀ i ∈ s, q4 (a i) (b i) false (B i))
    (hsec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ p ∈ B i, ∀ r ∈ B j, 0 < q0 p (a i) r ∧ 0 < q0 p r (b i))
    (hthree : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
      ∀ p ∈ B i, ∀ q ∈ B j, ∀ r ∈ B k, q0 p q r < 0)
    (hcard : n ≤ ∑ i ∈ s, (B i).card) :
    ∃ Y ⊆ X, Y.card = n ∧ q3 Y := by
  classical
  refine q17 (Y := s.biUnion B) ?_
    (q34 s B a b hpocket hanti hturn hsec hthree) ?_
  · intro p hp
    obtain ⟨i, hi, hip⟩ := mem_biUnion.mp hp
    exact hsub i hi hip
  · rwa [Finset.card_biUnion (fun i hi j hj h => hdisj i hi j hj h)]

/-- Evaluate the binomial sum at an auxiliary positive weight to bound one coefficient. -/
private theorem q42 (s n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((s + n).choose s : ℝ) * x ^ s ≤ (1 + x) ^ (s + n) := by
  rw [add_comm (1 : ℝ) x, add_pow]
  have h := Finset.single_le_sum
    (f := fun j => x ^ j * (1 : ℝ) ^ (s + n - j) * ((s + n).choose j : ℝ))
    (fun j _ => by positivity) (Finset.mem_range.mpr (show s < s + n + 1 by omega))
  simpa [mul_comm] using h

private theorem q52 {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ ∀ n : ℕ,
      ((n / T + n).choose (n / T) : ℝ) ≤ (2 : ℝ) ^ (δ * n) := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hbase : (0 : ℝ) < 2 := by norm_num
  let x := min ((2 : ℝ) ^ (δ / 4) - 1) 1
  have hx : 0 < x := lt_min (sub_pos.mpr (Real.one_lt_rpow base (by linarith))) zero_lt_one
  have hupper : 1 + x ≤ (2 : ℝ) ^ (δ / 4) := by
    have h := min_le_left ((2 : ℝ) ^ (δ / 4) - 1) 1
    dsimp [x]
    linarith only [h]
  let y := Real.logb 2 x⁻¹
  obtain ⟨T, hT⟩ := exists_nat_gt (max (y / (δ / 2)) 1)
  have hTpos : 0 < T := by
    have h : (1 : ℝ) < T := (le_max_right _ _).trans_lt hT
    exact_mod_cast (zero_lt_one.trans h)
  have hy : y ≤ (δ / 2) * (T : ℝ) := by
    have h : y / (δ / 2) < (T : ℝ) := (le_max_left _ _).trans_lt hT
    linarith only [(div_lt_iff₀ (show 0 < δ / 2 by linarith)).mp h]
  refine ⟨T, hTpos, fun n => ?_⟩
  let s := n / T
  change ((s + n).choose s : ℝ) ≤ _
  have hs : s ≤ n := Nat.div_le_self _ _
  have hsmul : (s : ℝ) * (T : ℝ) ≤ n := by
    exact_mod_cast (Nat.div_mul_le_self n T)
  have hterm₁ : (1 + x) ^ (s + n) ≤ (2 : ℝ) ^ ((δ / 2) * n) := by
    calc
      (1 + x) ^ (s + n) ≤ ((2 : ℝ) ^ (δ / 4)) ^ (s + n) :=
        pow_le_pow_left₀ (by positivity) hupper _
      _ = (2 : ℝ) ^ ((δ / 4) * (↑(s + n) : ℝ)) :=
        (Real.rpow_mul_natCast hbase.le _ _).symm
      _ ≤ (2 : ℝ) ^ ((δ / 2) * n) := by
        apply Real.rpow_le_rpow_of_exponent_le base.le
        have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hs' hδ.le]
  have hterm₂ : (x⁻¹) ^ s ≤ (2 : ℝ) ^ ((δ / 2) * n) := by
    have hxy : (2 : ℝ) ^ y = x⁻¹ :=
      Real.rpow_logb hbase base.ne' (inv_pos.mpr hx)
    rw [← hxy, ← Real.rpow_mul_natCast hbase.le]
    apply Real.rpow_le_rpow_of_exponent_le base.le
    calc
      y * (s : ℝ) ≤ (δ / 2 * (T : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg s)
      _ = δ / 2 * ((s : ℝ) * (T : ℝ)) := by ring
      _ ≤ δ / 2 * n := mul_le_mul_of_nonneg_left hsmul (by linarith)
  have hw := q42 s n hx.le
  calc
    ((s + n).choose s : ℝ) = (((s + n).choose s : ℝ) * x ^ s) * (x⁻¹) ^ s := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx.ne', one_pow, mul_one]
    _ ≤ (1 + x) ^ (s + n) * (x⁻¹) ^ s :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ (2 : ℝ) ^ ((δ / 2) * n) * (2 : ℝ) ^ ((δ / 2) * n) :=
      mul_le_mul hterm₁ hterm₂ (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (δ * n) := by rw [← Real.rpow_add hbase]; congr 1; ring

private structure q67 (X : Finset Point) (k : ℕ) where
  left : ℕ → Point
  right : ℕ → Point
  part : ℕ → Finset Point
  subset : ∀ i < k, part i ⊆ X
  pocket : ∀ i < k, q14 (left i) (right i) (part i)
  disjoint : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (part i) (part j)
  following : ∀ i, i + 1 < k → ∀ p ∈ part i, ∀ r ∈ part (i + 1),
    0 < q0 p (left i) r ∧ q0 p r (right i) < 0
  preceding : ∀ i, i + 1 < k → ∀ p ∈ part (i + 1), ∀ r ∈ part i,
    q0 p (left (i + 1)) r < 0 ∧ 0 < q0 p r (right (i + 1))
  sector : ∀ i < k, ∀ j < k, (i + 1 < j ∨ j + 1 < i) →
    ∀ p ∈ part i, ∀ r ∈ part j, 0 < q0 p (left i) r ∧ 0 < q0 p r (right i)
  clockwise : ∀ i j l, i < j → j < l → l < k →
    ∀ p ∈ part i, ∀ q ∈ part j, ∀ r ∈ part l, q0 p q r < 0

private theorem q68 {X : Finset Point} {L k : ℕ}
    (hX : q10 X) {S : ℕ → Finset Point}
    (hS : (∀ i < 2 * k + 6, S i ⊆ X ∧ L < (S i).card) ∧
      (∀ i < 2 * k + 6, ∀ j < 2 * k + 6, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i j l, i < j → j < l → l < 2 * k + 6 →
        ∀ p ∈ S i, ∀ q ∈ S j, ∀ r ∈ S l, q0 p q r < 0) :
    ∃ P : q67 X k, ∀ i < k, L < (P.part i).card := by
  obtain ⟨hsub, hdis, hcw⟩ := hS
  have hne : ∀ n, ∃ g : Point, n < 2 * k + 6 → g ∈ S n := by
    intro n
    by_cases hn : n < 2 * k + 6
    · obtain ⟨g, hg⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le L) (hsub n hn).2)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨(0, 0), fun h => (hn h).elim⟩
  choose g hg using hne
  have cw : ∀ {i j l : ℕ} {p q r : Point}, p ∈ S i → q ∈ S j → r ∈ S l →
      i < j → j < l → l < 2 * k + 6 → q0 p q r < 0 :=
    fun hp hq hr hij hjl hl => hcw _ _ _ hij hjl hl _ hp _ hq _ hr
  refine ⟨⟨fun i => g (2 * i + 1), fun i => g (2 * i + 7), fun i => S (2 * i + 4),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    exact (hsub _ (by omega)).1
  · intro i hi
    have hl := hg (2 * i + 1) (by omega)
    have hr := hg (2 * i + 7) (by omega)
    have hside : ∀ p ∈ S (2 * i + 4), 0 < q0 (g (2 * i + 1)) (g (2 * i + 7)) p := by
      intro p hp
      have h := cw hl hp hr (by omega) (by omega) (by omega)
      rw [q15]
      linarith
    have hab : g (2 * i + 1) ≠ g (2 * i + 7) := by
      intro he
      obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (lt_of_le_of_lt (Nat.zero_le L) (hsub (2 * i + 4) (by omega)).2)
      have h := hside p hp
      rw [he, q0] at h
      ring_nf at h
      exact lt_irrefl _ h
    exact q65 hX (hsub _ (by omega)).1 ((hsub _ (by omega)).1 hl)
      ((hsub _ (by omega)).1 hr) hab hside
  · intro i hi j hj hij
    exact hdis _ (by omega) _ (by omega) (by omega)
  · intro i hi p hp r hr
    have hl := hg (2 * i + 1) (by omega)
    have hR := hg (2 * i + 7) (by omega)
    constructor
    · have h := cw hl hp hr (by omega) (by omega) (by omega)
      rw [q13]
      linarith
    · exact cw hp hr hR (by omega) (by omega) (by omega)
  · intro i hi p hp r hr
    have hl := hg (2 * (i + 1) + 1) (by omega)
    have hR := hg (2 * (i + 1) + 7) (by omega)
    constructor
    · rw [q9]
      exact cw hl hr hp (by omega) (by omega) (by omega)
    · have h := cw hr hp hR (by omega) (by omega) (by omega)
      rw [q13]
      linarith
  · intro i hi j hj hij p hp r hr
    have hl := hg (2 * i + 1) (by omega)
    have hR := hg (2 * i + 7) (by omega)
    rcases hij with hij | hij
    · constructor
      · have h := cw hl hp hr (by omega) (by omega) (by omega)
        rw [q13]
        linarith
      · have h := cw hp hR hr (by omega) (by omega) (by omega)
        rw [q15]
        linarith
    · constructor
      · have h := cw hr hl hp (by omega) (by omega) (by omega)
        rw [q24]
        linarith
      · have h := cw hr hp hR (by omega) (by omega) (by omega)
        rw [q13]
        linarith
  · intro i j l hij hjl hl p hp q hq r hr
    exact cw hp hq hr (by omega) (by omega) (by omega)
  · intro i hi
    exact (hsub _ (by omega)).2

/-- A block of consecutive chain pockets forces a join. In the other case, choose an
outward cap from each block, leaving one unused pocket between blocks. -/
private theorem q50 {X : Finset Point} {T R s n d : ℕ}
    (P : q67 X (T * (R + 2))) (hr : n ≤ R * (d + 1))
    (ht : n ≤ T * (s + 2))
    (hbig : ∀ i < T * (R + 2), (2 ^ (n + d) + 1) * (s + n).choose s < (P.part i).card) :
    ∃ Y ⊆ X, Y.card = n ∧ q3 Y := by
  classical
  by_contra hn
  let M (i : ℕ) := ∃ B ⊆ P.part i, 2 ^ (n + d) < B.card ∧ q12 (P.left i) (P.right i) B
  let A (i : ℕ) := ∃ B ⊆ P.part i, B.card = s + 2 ∧
    q4 (P.left i) (P.right i) false B ∧ q8 (P.left i) (P.right i) B
  let base (j : ℕ) := j * (R + 2)
  have hidx {j i : ℕ} (hj : j < T) (hi : i ≤ R) : base j + i < T * (R + 2) := by
    have h := Nat.mul_le_mul_right (R + 2) (show j + 1 ≤ T by omega)
    rw [Nat.add_mul, one_mul] at h
    change j * (R + 2) + i < _
    omega
  have hlocal (i : ℕ) (hi : i < T * (R + 2)) : M i ∨ A i := by
    rcases q40 (P.pocket i hi) (Nat.succ_pos (2 ^ (n + d)))
      (hbig i hi) with h | ⟨B, hB, hc, hm⟩
    · obtain ⟨B, hB, hc, hm⟩ := h
      exact Or.inl ⟨B, hB, by omega, hm⟩
    · rcases q37 (hB.trans (P.subset i hi)) ((P.pocket i hi).mono hB) hm hc
        with ⟨C, hC, hcc, hct, hca⟩ | h
      · exact Or.inr ⟨C, hC.trans hB, hcc, hct, hca⟩
      · exact (hn h).elim
  have runImpossible (j : ℕ) (hj : j < T) : ¬ ∀ i ≤ R, M (base j + i) := by
    intro hall
    have hx (i : ℕ) : ∃ B : Finset Point, i ≤ R →
        B ⊆ P.part (base j + i) ∧ 2 ^ (n + d) < B.card ∧
          q12 (P.left (base j + i)) (P.right (base j + i)) B := by
      by_cases hi : i ≤ R
      · obtain ⟨B, hB, hc, hm⟩ := hall i hi
        exact ⟨B, fun _ => ⟨hB, hc, hm⟩⟩
      · exact ⟨∅, fun h => (hi h).elim⟩
    choose B hB using hx
    apply hn
    refine q55 (fun i => P.left (base j + i)) (fun i => P.right (base j + i))
      B (fun i hi => (hB i hi).1.trans (P.subset _ (hidx hj hi)))
      (fun i hi => (P.pocket _ (hidx hj hi)).mono (hB i hi).1)
      (fun i hi => (hB i hi).2.2) (fun i hi => (hB i hi).2.1) ?_ ?_ ?_ hr
    · intro i hi
      exact (P.disjoint _ (hidx hj hi.le) _ (hidx hj (show i + 1 ≤ R by omega))
        (by omega)).mono (hB i hi.le).1 (hB (i + 1) (by omega)).1
    · intro i hi p hp r hr'
      exact P.following (base j + i) (by simpa only [Nat.add_assoc] using hidx hj (show i + 1 ≤ R by omega)) p ((hB i hi.le).1 hp)
        r ((hB (i + 1) (by omega)).1 hr')
    · intro i hi p hp r hr'
      exact P.preceding (base j + i) (by simpa only [Nat.add_assoc] using hidx hj (show i + 1 ≤ R by omega)) p ((hB (i + 1) (by omega)).1 hp)
        r ((hB i hi.le).1 hr')
  have hchoose (j : ℕ) : ∃ i : ℕ, ∃ B : Finset Point, j < T →
      i ≤ R ∧ B ⊆ P.part (base j + i) ∧ B.card = s + 2 ∧
        q4 (P.left (base j + i)) (P.right (base j + i)) false B ∧
        q8 (P.left (base j + i)) (P.right (base j + i)) B := by
    by_cases hj : j < T
    · obtain ⟨i, hi, hni⟩ := not_forall.mp (runImpossible j hj) |>.imp fun _ h => Classical.not_imp.mp h
      rcases hlocal _ (hidx hj hi) with hm | ⟨B, hB, hc, ht, ha⟩
      · exact (hni hm).elim
      · exact ⟨i, B, fun _ => ⟨hi, hB, hc, ht, ha⟩⟩
    · exact ⟨0, ∅, fun h => (hj h).elim⟩
  choose offset B hB using hchoose
  let f (i : ℕ) := base i + offset i
  have hf {i : ℕ} (hi : i < T) : f i < T * (R + 2) := hidx hi (hB i hi).1
  have hsep {i j : ℕ} (hi : i < T) (hij : i < j) : f i + 1 < f j := by
    have h := Nat.mul_le_mul_right (R + 2) (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at h
    have hi' := (hB i hi).1
    dsimp [f, base]
    omega
  apply hn
  refine q32 (range T) B (fun i => P.left (f i))
    (fun i => P.right (f i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj hne
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h' : f i ≠ f j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (lt_of_le_of_lt (Nat.le_succ _) (hsep hi' h)).ne
      · exact (lt_of_le_of_lt (Nat.le_succ _) (hsep hj' h)).ne'
    exact (P.disjoint _ (hf hi') _ (hf hj') h').mono (hB i hi').2.1 (hB j hj').2.1
  · intro i hi
    have hi' := mem_range.mp hi
    exact (hB i hi').2.1.trans (P.subset _ (hf hi'))
  · intro i hi
    have hi' := mem_range.mp hi
    exact (P.pocket _ (hf hi')).mono (hB i hi').2.1
  · exact fun i hi => (hB i (mem_range.mp hi)).2.2.2.2
  · exact fun i hi => (hB i (mem_range.mp hi)).2.2.2.1
  · intro i hi j hj hne p hp r hr'
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h : f i + 1 < f j ∨ f j + 1 < f i :=
      (lt_or_gt_of_ne hne).imp (hsep hi') (hsep hj')
    exact P.sector _ (hf hi') _ (hf hj') h p ((hB i hi').2.1 hp) r ((hB j hj').2.1 hr')
  · intro i hi j hj l hl hij hjl p hp q hq r hr'
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hl' := mem_range.mp hl
    exact P.clockwise _ _ _ (lt_of_le_of_lt (Nat.le_succ _) (hsep hi' hij))
      (lt_of_le_of_lt (Nat.le_succ _) (hsep hj' hjl)) (hf hl')
      p ((hB i hi').2.1 hp) q ((hB j hj').2.1 hq) r ((hB l hl').2.1 hr')
  · calc
      n ≤ T * (s + 2) := ht
      _ = ∑ i ∈ range T, (s + 2) := by simp
      _ = ∑ i ∈ range T, (B i).card :=
        Finset.sum_congr rfl fun i hi => (hB i (mem_range.mp hi)).2.2.1.symm

private def sign (up : Bool) : ℝ := if up then 1 else -1

private def q6 (up : Bool) (a b c : Point) : ℝ := sign up * q0 a b c

private def flip (up : Bool) (p : Point) : Point := (p.1, -(sign up) * p.2)

private theorem q69 (up : Bool) (p : Point) : flip up (flip up p) = p := by
  cases up <;> ext <;> simp [flip, sign]

private theorem q31 (up : Bool) : Function.Injective (flip up) :=
  Function.LeftInverse.injective (q69 up)

private theorem q82 (up : Bool) (a b c : Point) :
    q0 (flip up a) (flip up b) (flip up c) = -q6 up a b c := by
  unfold q6 q0 flip
  dsimp only
  ring

private theorem q63 {up : Bool} {a b p q r : Point}
    (hab : a.1 < b.1) (hpq : p.1 < q.1) (hqr : q.1 < r.1)
    (hp : 0 < q6 up p a b) (hq : 0 < q6 up a q b)
    (hr : 0 < q6 up a b r) : 0 < q6 up p q r := by
  have hid : (b.1 - a.1) * q6 up p q r =
      (r.1 - q.1) * q6 up p a b + (r.1 - p.1) * q6 up a q b +
        (q.1 - p.1) * q6 up a b r := by
    unfold q6 q0
    ring
  apply (mul_pos_iff_of_pos_left (sub_pos.mpr hab)).mp
  rw [hid]
  exact add_pos (add_pos (mul_pos (sub_pos.mpr hqr) hp)
    (mul_pos (sub_pos.mpr (hpq.trans hqr)) hq)) (mul_pos (sub_pos.mpr hpq) hr)

private theorem q72 {up : Bool} {X Y : Finset Point} {n : ℕ}
    (hYX : Y ⊆ X.image (flip up)) (hcard : Y.card = n)
    (hY : q3 Y) : ∃ Z ⊆ X, Z.card = n ∧ q3 Z := by
  classical
  refine ⟨Y.image (flip up), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, hzp⟩ := mem_image.mp (hYX hp')
    have he : flip up p' = z := by rw [← hzp, q69]
    rwa [he]
  · rwa [card_image_of_injective _ (q31 up)]
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨u, v, huv⟩ := hY p' hp'
    refine ⟨u, v * -(sign up), fun q hq hqp => ?_⟩
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    have h := huv q' hq' (fun he => hqp (congrArg (flip up) he))
    have he (r : Point) : u * (flip up r).1 + (v * -(sign up)) * (flip up r).2 =
        u * r.1 + v * r.2 := by
      rw [mul_assoc]
      change u * (flip up (flip up r)).1 + v * (flip up (flip up r)).2 = _
      simp only [q69]
    simpa only [he] using h

private theorem q48 (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (X : Finset Point) (F : ℕ → Finset Point),
        q10 X →
        (∀ i < k, F i ⊆ X ∧ (2 : ℝ) ^ ((1 + ε) * n) < (F i).card) →
        (∀ i < k, ∀ j < k, i ≠ j → Disjoint (F i) (F j)) →
        (∀ i j l, i < j → j < l → l < k →
          ∀ p ∈ F i, ∀ q ∈ F j, ∀ r ∈ F l, q0 p q r < 0) →
        ∃ Y ⊆ X, Y.card = n ∧ q3 Y := by
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨T, hT, hbin⟩ := q52 hη
  obtain ⟨R, hR⟩ := exists_nat_ge (1 / η)
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / η)
  refine ⟨2 * (T * (R + 2)) + 6, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop K] with n hn
  intro X F hX hlarge hdis hcw
  let d := ⌊η * (n : ℝ)⌋₊
  let s := n / T
  let L := (2 ^ (n + d) + 1) * (s + n).choose s
  have hηn : 0 ≤ η * (n : ℝ) := by positivity
  have hd : (d : ℝ) ≤ η * n := Nat.floor_le hηn
  have hd' : η * (n : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : n ≤ R * (d + 1) := by
    have hR' : 1 ≤ (R : ℝ) * η := (div_le_iff₀ hη).mp hR
    have h₁ := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h₂ := mul_le_mul_of_nonneg_left hd'.le (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    have h₃ : (n : ℝ) ≤ (R : ℝ) * ((d : ℝ) + 1) := by nlinarith only [h₁, h₂]
    exact_mod_cast h₃
  have ht : n ≤ T * (s + 2) := by
    have hn' := Nat.mod_add_div n T
    have hm := Nat.mod_lt n hT
    rw [Nat.mul_add]
    change n ≤ T * (n / T) + T * 2
    omega
  have hb : (1 : ℝ) ≤ 2 := by norm_num
  have hpow (m : ℕ) : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  have hfirst : ((2 ^ (n + d) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + η) * n + 1) := by
    have h₁ : 2 ^ (n + d) + 1 ≤ (2 : ℕ) ^ (n + d + 1) := by
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ (n + d) := by positivity
      omega
    have hh : ((2 ^ (n + d) + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + d + 1) : ℕ) : ℝ) := by
      exact_mod_cast h₁
    refine hh.trans ?_
    rw [hpow]
    apply Real.rpow_le_rpow_of_exponent_le hb
    push_cast
    nlinarith only [hd]
  have hL : (L : ℝ) ≤ (2 : ℝ) ^ ((1 + 2 * η) * n + 1) := by
    dsimp only [L]
    rw [Nat.cast_mul]
    calc
      _ ≤ (2 : ℝ) ^ ((1 + η) * n + 1) * (2 : ℝ) ^ (η * n) :=
        mul_le_mul hfirst (hbin n) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hone := (div_le_iff₀ hη).mp (hK.trans hn')
  have hL' : (L : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * n) := by
    refine hL.trans (Real.rpow_le_rpow_of_exponent_le hb ?_)
    have hεeq : ε = 4 * η := by dsimp [η]; ring
    rw [hεeq]
    nlinarith only [hone, hηn]
  have hF : ∀ i < 2 * (T * (R + 2)) + 6, F i ⊆ X ∧ L < (F i).card := by
    intro i hi
    refine ⟨(hlarge i hi).1, ?_⟩
    exact_mod_cast hL'.trans_lt (hlarge i hi).2
  obtain ⟨P, hP⟩ := q68 hX (S := F) ⟨hF, hdis, hcw⟩
  exact q50 P hr ht hP

private theorem q81 : OMA.R_Erdos107_variants_su_bound_R1_H1_R1.H2 := by
  classical
  intro ε hε _
  obtain ⟨k, hk, hev⟩ := q48 ε hε
  refine ⟨k, hk, ?_⟩
  filter_upwards [hev] with n hn
  intro _ X hinj hgen up a _ hmono _ hgap
  choose T hTX hTbig hTgeom using hgap
  let F (i : ℕ) : Finset Point := if hi : i < k then (T ⟨i, hi⟩).image (flip up) else ∅
  have hF (i : ℕ) (hi : i < k) : F i = (T ⟨i, hi⟩).image (flip up) := dif_pos hi
  have hsep {i j : Fin k} (hij : i < j) {p q : Point} (hp : p ∈ T i) (hq : q ∈ T j) :
      p.1 < q.1 := by
    have ha : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) ≤ ⟨j.val, by omega⟩ :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega)
    exact (hTgeom i p hp).2.1.trans_le ((hmono.monotone ha).trans (hTgeom j q hq).1.le)
  have hturn (i : Fin k) {p : Point} (hp : p ∈ T i) (j l : Fin (k + 1)) (hjl : j < l) :
      if l.val ≤ i.val then 0 < q6 up (a j) (a l) p
      else if i.val < j.val then 0 < q6 up p (a j) (a l)
      else 0 < q6 up (a j) p (a l) :=
    (hTgeom i p hp).2.2 j l hjl
  have htrans (i j l : Fin k) (hij : i < j) (hjl : j < l)
      {p q r : Point} (hp : p ∈ T i) (hq : q ∈ T j) (hr : r ∈ T l) :
      0 < q6 up p q r := by
    let A : Fin (k + 1) := ⟨j.val, by omega⟩
    let B : Fin (k + 1) := ⟨j.val + 1, by omega⟩
    have hab : A < B := Fin.lt_def.mpr (by dsimp [A, B]; omega)
    have hij' := Fin.lt_def.mp hij
    have hjl' := Fin.lt_def.mp hjl
    refine q63 (hmono hab) (hsep hij hp hq) (hsep hjl hq hr) ?_ ?_ ?_
    · simpa only [if_neg (show ¬ B.val ≤ i.val by dsimp [B]; omega),
        if_pos (show i.val < A.val by exact hij')] using hturn i hp A B hab
    · simpa only [if_neg (show ¬ B.val ≤ j.val by dsimp [B]; omega),
        if_neg (show ¬ j.val < A.val by exact lt_irrefl _)] using hturn j hq A B hab
    · simpa only [if_pos (show B.val ≤ l.val by dsimp [B]; omega)] using hturn l hr A B hab
  have hgen' : q10 (X.image (flip up)) := by
    constructor
    · intro p hp q hq he
      obtain ⟨p', hp', rfl⟩ := mem_image.mp (show p ∈ X.image (flip up) from hp)
      obtain ⟨q', hq', rfl⟩ := mem_image.mp (show q ∈ X.image (flip up) from hq)
      exact congrArg (flip up) (hinj hp' hq' he)
    · intro p hp q hq r hr hpq hqr
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      obtain ⟨r', hr', rfl⟩ := mem_image.mp hr
      rw [q82, neg_ne_zero, q6]
      exact mul_ne_zero (by cases up <;> simp [sign]) (hgen p' hp' q' hq' r' hr' hpq hqr)
  have hFbig : ∀ i < k, F i ⊆ X.image (flip up) ∧
      (2 : ℝ) ^ ((1 + ε) * n) < (F i).card := by
    intro i hi
    rw [hF i hi, card_image_of_injective _ (q31 up)]
    exact ⟨image_subset_image (hTX ⟨i, hi⟩), hTbig ⟨i, hi⟩⟩
  have hFdis : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (F i) (F j) := by
    intro i hi j hj hij
    rw [hF i hi, hF j hj, disjoint_left]
    intro p hp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', he⟩ := mem_image.mp hq
    have he' := q31 up he
    rcases lt_or_gt_of_ne hij with hh | hh
    · have h := hsep (Fin.mk_lt_mk.mpr hh) hp' hq'
      exact h.ne (congrArg Prod.fst he'.symm)
    · have h := hsep (Fin.mk_lt_mk.mpr hh) hq' hp'
      exact h.ne (congrArg Prod.fst he')
  have hFcw : ∀ i j l, i < j → j < l → l < k →
      ∀ p ∈ F i, ∀ q ∈ F j, ∀ r ∈ F l, q0 p q r < 0 := by
    intro i j l hij hjl hl p hp q hq r hr
    rw [hF i (by omega)] at hp
    rw [hF j (by omega)] at hq
    rw [hF l hl] at hr
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    obtain ⟨r', hr', rfl⟩ := mem_image.mp hr
    rw [q82, neg_lt_zero]
    exact htrans _ _ _ (Fin.mk_lt_mk.mpr hij) (Fin.mk_lt_mk.mpr hjl) hp' hq' hr'

  obtain ⟨Y, hYsub, hYcard, hY⟩ := hn (X.image (flip up)) F hgen' hFbig hFdis hFcw
  exact q72 hYsub hYcard hY

end OMA.SukRegions

theorem OMA.solution : OMA.R_Erdos107_variants_su_bound_R1_H1_R1.H2 := by
  exact OMA.SukRegions.q81


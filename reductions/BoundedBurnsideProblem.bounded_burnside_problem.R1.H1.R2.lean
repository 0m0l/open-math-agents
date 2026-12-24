import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
B(2,667) is infinite: a split by the length of the relator roots.

Let N r be the normal closure of the powers x ^ 667 with x of reduced length at most r. The claim
at stage r is: the reduced word of every nontrivial element of N r contains a cube u u u, u nonempty.

* H1 is the claim for r = 100. This is classical small cancellation. Two different cyclic periodic
  words with primitive periods x, y share no factor of length |x| + |y|, and
  |x| + 99 < 667 |x| / 6, so the relators satisfy C'(1/6). Greendlinger's lemma then puts more than
  half of some x ^ 667 inside the word, hence a cube.
* H2 passes from stage r to stage r + 1 for r at least 100. This is the iterated part of the
  Novikov-Adian theorem and it carries the depth of the problem. It is true because every reduced
  cube-free word is its own canonical form in B(2,667): Atkarskaya, Rips, Tent, The Burnside problem
  for odd exponents, https://arxiv.org/pdf/2303.15997, Theorem 8.1 and Remark 8.8.

The glue proves the rest: the full normal closure is the directed union of the N r; if two positive
cube-free words agree in the quotient, cancelling the common prefix leaves a reduced word
(negative part)(positive part), whose cubes lie in one part; and the prefixes of the Thue-Morse word
are positive cube-free words of every length.
-/

namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2

/-- Classical small cancellation range: relator roots of length at most 100. -/
def H1 : Prop :=
  ∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ 100 ∧ y = x ^ 667},
    g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t

/-- Iterated range: the cube property passes from relator roots of length at most r to relator
roots of length at most r + 1, for r at least 100. -/
def H2 : Prop :=
  ∀ r : ℕ, 100 ≤ r →
    (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t) →
    (∀ g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
        ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r + 1 ∧ y = x ^ 667},
      g ≠ 1 → ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t)

/-- The Thue-Morse sequence exists: parity of the binary digit sum. -/
theorem exists_tm : ∃ t : ℕ → Bool, (∀ j, t (2 * j) = t j) ∧ ∀ j, t (2 * j + 1) = !t j := by
  refine ⟨fun n => (Nat.digits 2 n).sum.bodd, ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · have h : Nat.digits 2 (2 * j) = 0 :: Nat.digits 2 j := by
        rw [Nat.digits_def' (by norm_num) (by omega)]
        congr 1
        · omega
        · congr 1
          omega
      simp [h]
  · intro j
    have h : Nat.digits 2 (2 * j + 1) = 1 :: Nat.digits 2 j := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      congr 1
      · omega
      · congr 1
        omega
    show (Nat.digits 2 (2 * j + 1)).sum.bodd = !(Nat.digits 2 j).sum.bodd
    rw [h, List.sum_cons, Nat.bodd_add]
    simp

/-- Consecutive positions `2 j` and `2 j + 1` carry different letters. -/
theorem tm_pair {t : ℕ → Bool} (he : ∀ j, t (2 * j) = t j) (ho : ∀ j, t (2 * j + 1) = !t j) (m : ℕ) (hm : m % 2 = 0) : t m ≠ t (m + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
  rw [he, ho]
  cases t j <;> simp

theorem bool_trans {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem no_cube {t : ℕ → Bool} (he : ∀ j, t (2 * j) = t j) (ho : ∀ j, t (2 * j + 1) = !t j) :
    ∀ p : ℕ, 0 < p → ∀ i : ℕ, ¬ ∀ k < 2 * p, t (i + k) = t (i + k + p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp i hc
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- even period: halve
      have hq0 : 0 < q := by omega
      apply ih q (by omega) hq0 ((i + 1) / 2)
      intro k hk
      rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨a, ha⟩
      · have h1 := hc (2 * k) (by omega)
        have e1 : i + 2 * k = 2 * ((i + 1) / 2 + k) := by omega
        have e2 : i + 2 * k + p = 2 * ((i + 1) / 2 + k + q) := by omega
        rw [e2, e1, he, he] at h1
        exact h1
      · have h1 := hc (2 * k + 1) (by omega)
        have e1 : i + (2 * k + 1) = 2 * ((i + 1) / 2 + k) := by omega
        have e2 : i + (2 * k + 1) + p = 2 * ((i + 1) / 2 + k + q) := by omega
        rw [e2, e1, he, he] at h1
        exact h1
    · rcases Nat.eq_zero_or_pos q with rfl | hq1
      · -- period 1
        have h0 := hc 0 (by omega)
        have h1 := hc 1 (by omega)
        rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact tm_pair he ho i (by omega) (by simpa [hq] using h0)
        · exact tm_pair he ho (i + 1) (by omega) (by simpa [hq, add_assoc] using h1)
      · -- odd period at least 3: alternation, then a cube of period 2
        have halt : ∀ m, i + p ≤ m → m + 2 ≤ i + 3 * p → t m ≠ t (m + 1) := by
          intro m hm1 hm2
          rcases Nat.even_or_odd m with ⟨c, hc'⟩ | ⟨c, hc'⟩
          · exact tm_pair he ho m (by omega)
          · have hA := hc (m - p - i) (by omega)
            have hB := hc (m - p - i + 1) (by omega)
            have e1 : i + (m - p - i) = m - p := by omega
            have e2 : i + (m - p - i) + p = m := by omega
            have e3 : i + (m - p - i + 1) = m - p + 1 := by omega
            have e4 : i + (m - p - i + 1) + p = m + 1 := by omega
            rw [e2, e1] at hA
            rw [e4, e3] at hB
            rw [← hA, ← hB]
            exact tm_pair he ho (m - p) (by omega)
        apply ih 2 (by omega) (by norm_num) (i + p)
        intro k hk
        have h1 := halt (i + p + k) (by omega) (by omega)
        have h2 := halt (i + p + k + 1) (by omega) (by omega)
        exact bool_trans h1 h2

theorem exists_cubefree : ∀ n : ℕ, ∃ w : List (Fin 2), w.length = n ∧
    ∀ (l u r : List (Fin 2)), u ≠ [] → w ≠ l ++ u ++ u ++ u ++ r := by
  intro n
  obtain ⟨t, he, ho⟩ := exists_tm
  have word_get : ∀ j, j < n → ((List.range n).map (fun j => if t j then (1 : Fin 2) else 0))[j]? =
      some (if t j then (1 : Fin 2) else 0) := by
    intro j hj
    simp [hj]
  have letter_inj : ∀ a b : Bool, (if a then (1 : Fin 2) else 0) = (if b then (1 : Fin 2) else 0) →
      a = b := by decide
  refine ⟨(List.range n).map (fun j => if t j then (1 : Fin 2) else 0), by simp, ?_⟩
  intro l u r hu heq
  set i := l.length with hi
  set p := u.length with hp
  have hp0 : 0 < p := List.length_pos_iff.mpr hu
  have hlen : n = i + 3 * p + r.length := by
    have := congrArg List.length heq
    simp at this
    omega
  -- positions inside the three copies of `u`
  have g1 : ∀ k < p, (l ++ u ++ u ++ u ++ r)[i + k]? = u[k]? := by
    intro k hk
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    congr 1
    omega
  have g2 : ∀ k < p, (l ++ u ++ u ++ u ++ r)[i + p + k]? = u[k]? := by
    intro k hk
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    congr 1
    simp
    omega
  have g3 : ∀ k < p, (l ++ u ++ u ++ u ++ r)[i + 2 * p + k]? = u[k]? := by
    intro k hk
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 1
    simp
    omega
  apply no_cube he ho p hp0 i
  intro k hk
  have hshift : (l ++ u ++ u ++ u ++ r)[i + k]? = (l ++ u ++ u ++ u ++ r)[i + k + p]? := by
    rcases lt_or_ge k p with hkp | hkp
    · rw [g1 k hkp, show i + k + p = i + p + k by omega, g2 k hkp]
    · rw [show i + k + p = i + 2 * p + (k - p) by omega, g3 (k - p) (by omega),
        show i + k = i + p + (k - p) by omega, g2 (k - p) (by omega)]
  rw [← heq, word_get _ (by omega), word_get _ (by omega)] at hshift
  exact letter_inj _ _ (Option.some_injective _ hshift)

theorem stage_mono {N : ℕ → Subgroup (FreeGroup (Fin 2))}
    (hN : ∀ r, N r = Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667}) :
    Monotone N := by
  intro r s hrs
  rw [hN r, hN s]
  apply Subgroup.normalClosure_mono
  rintro y ⟨x, hx, hy⟩
  exact ⟨x, hx.trans hrs, hy⟩

/-- Every element of the full normal closure appears at a finite stage. -/
theorem mem_stage {N : ℕ → Subgroup (FreeGroup (Fin 2))}
    (hN : ∀ r, N r = Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667})
    {g : FreeGroup (Fin 2)}
    (hg : g ∈ Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), y = x ^ 667}) : ∃ r, g ∈ N r := by
  have hdir : Directed (· ≤ ·) N := (stage_mono hN).directed_le
  have hnorm : (⨆ r, N r).Normal := by
    constructor
    intro a ha c
    obtain ⟨r, hr⟩ := (Subgroup.mem_iSup_of_directed hdir).1 ha
    have hn : (N r).Normal := by
      rw [hN r]
      exact Subgroup.normalClosure_normal
    exact (Subgroup.mem_iSup_of_directed hdir).2 ⟨r, hn.conj_mem a hr c⟩
  have hle : Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), y = x ^ 667} ≤ ⨆ r, N r := by
    apply Subgroup.normalClosure_le_normal
    rintro y ⟨x, hy⟩
    exact (Subgroup.mem_iSup_of_directed hdir).2
      ⟨x.toWord.length, by
        rw [hN]
        exact Subgroup.subset_normalClosure ⟨x, le_rfl, hy⟩⟩
  exact (Subgroup.mem_iSup_of_directed hdir).1 (hle hg)

theorem mk_pos (a : List (Fin 2)) : FreeGroup.mk (a.map (fun x => (x, true))) = (a.map FreeGroup.of).prod := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, FreeGroup.of, FreeGroup.mul_mk]
    rfl

theorem mk_neg (a : List (Fin 2)) : FreeGroup.mk ((a.map (fun x => (x, false))).reverse) = (a.map FreeGroup.of).prod⁻¹ := by
  rw [← mk_pos, FreeGroup.inv_mk]
  congr 1
  simp [FreeGroup.invRev, Function.comp_def]

theorem filter_pos (a : List (Fin 2)) : (a.map (fun x => (x, true))).filter (fun p => p.2) = a.map (fun x => (x, true)) := by
  rw [List.filter_eq_self]
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨x, _, rfl⟩ := hp
  rfl

theorem filter_neg (a : List (Fin 2)) : ((a.map (fun x => (x, false))).reverse).filter (fun p => p.2) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_reverse, List.mem_map] at hp
  obtain ⟨x, _, rfl⟩ := hp
  simp

theorem filter_pos' (a : List (Fin 2)) : (a.map (fun x => (x, true))).filter (fun p => !p.2) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨x, _, rfl⟩ := hp
  simp

theorem filter_neg' (a : List (Fin 2)) : ((a.map (fun x => (x, false))).reverse).filter (fun p => !p.2) = (a.map (fun x => (x, false))).reverse := by
  rw [List.filter_eq_self]
  intro p hp
  simp only [List.mem_reverse, List.mem_map] at hp
  obtain ⟨x, _, rfl⟩ := hp
  rfl

theorem pairwise_mem {R : Fin 2 × Bool → Fin 2 × Bool → Prop} {L : List (Fin 2 × Bool)}
    (h : ∀ p ∈ L, ∀ q ∈ L, R p q) : L.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj _
  exact h _ (List.getElem_mem hi) _ (List.getElem_mem hj)

/-- In a word (negative part)(positive part) no positive letter precedes a negative letter. -/
theorem sorted_neg_pos (a b : List (Fin 2)) :
    ((a.map (fun x => (x, false))).reverse ++ b.map (fun x => (x, true))).Pairwise (fun p q => p.2 = true → q.2 = true) := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · apply pairwise_mem
    intro p hp q _ h
    simp only [List.mem_reverse, List.mem_map] at hp
    obtain ⟨x, _, rfl⟩ := hp
    simp at h
  · apply pairwise_mem
    intro p _ q hq _
    simp only [List.mem_map] at hq
    obtain ⟨x, _, rfl⟩ := hq
    rfl
  · intro p _ q hq _
    simp only [List.mem_map] at hq
    obtain ⟨x, _, rfl⟩ := hq
    rfl

/-- A cube in (negative part)(positive part) lies in one part. -/
theorem no_cube_neg_pos {a b : List (Fin 2)} (ha : (∀ l u r : List (Fin 2), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r)) (hb : (∀ l u r : List (Fin 2), u ≠ [] → b ≠ l ++ u ++ u ++ u ++ r))
    (l u t : List (Fin 2 × Bool)) (hu : u ≠ []) : (a.map (fun x => (x, false))).reverse ++ b.map (fun x => (x, true)) ≠ l ++ u ++ u ++ u ++ t := by
  intro h
  have hs := sorted_neg_pos a b
  rw [h] at hs
  have huu : ∀ p ∈ u, ∀ q ∈ u, p.2 = true → q.2 = true := by
    intro p hp q hq
    have h1 := (List.pairwise_append.1 hs).1
    have h2 := (List.pairwise_append.1 h1).2.2
    exact h2 p (by simp [hp]) q hq
  by_cases hex : ∃ p ∈ u, p.2 = true
  · obtain ⟨p, hp, hpt⟩ := hex
    have hall : u.filter (fun p => p.2) = u :=
      List.filter_eq_self.2 (fun q hq => huu p hp q hq hpt)
    have hf := congrArg (List.filter (fun p : Fin 2 × Bool => p.2)) h
    simp only [List.filter_append, filter_neg, filter_pos, hall, List.nil_append] at hf
    have hg := congrArg (List.map Prod.fst) hf
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id'] at hg
    exact hb _ _ _ (by simpa using hu) hg
  · have hall : u.filter (fun p => !p.2) = u := by
      apply List.filter_eq_self.2
      intro q hq
      by_contra hc
      exact hex ⟨q, hq, by simpa using hc⟩
    have hf := congrArg (List.filter (fun p : Fin 2 × Bool => !p.2)) h
    simp only [List.filter_append, filter_neg', filter_pos', hall, List.append_nil] at hf
    have hg := congrArg (fun z => (List.map Prod.fst z).reverse) hf
    simp only [List.map_append, List.reverse_append, List.map_reverse, List.reverse_reverse,
      List.map_map, Function.comp_def, List.map_id'] at hg
    refine ha (List.map Prod.fst (t.filter (fun p => !p.2))).reverse (List.map Prod.fst u).reverse
      (List.map Prod.fst (l.filter (fun p => !p.2))).reverse (by simpa using hu) (hg.trans ?_)
    simp only [List.append_assoc]

/-- If two positive words do not start with the same letter, (inverse)(positive) is reduced. -/
theorem reduced_neg_pos (a b : List (Fin 2))
    (h : ∀ x ∈ a.head?, ∀ y ∈ b.head?, x ≠ y) : FreeGroup.IsReduced ((a.map (fun x => (x, false))).reverse ++ b.map (fun x => (x, true))) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_append]
  refine ⟨?_, ?_, ?_⟩
  · apply List.Pairwise.isChain
    apply pairwise_mem
    intro p hp q hq _
    simp only [List.mem_reverse, List.mem_map] at hp hq
    obtain ⟨x, _, rfl⟩ := hp
    obtain ⟨y, _, rfl⟩ := hq
    rfl
  · apply List.Pairwise.isChain
    apply pairwise_mem
    intro p hp q hq _
    simp only [List.mem_map] at hp hq
    obtain ⟨x, _, rfl⟩ := hp
    obtain ⟨y, _, rfl⟩ := hq
    rfl
  · intro p hp q hq hpq
    exfalso
    cases a with
    | nil => simp at hp
    | cons x a =>
      cases b with
      | nil => simp at hq
      | cons y b =>
        simp at hp
        simp at hq
        subst hp
        subst hq
        exact h x (by simp) y (by simp) hpq

theorem tail_free {x : Fin 2} {a : List (Fin 2)} (h : (∀ l u r : List (Fin 2), u ≠ [] → (x :: a) ≠ l ++ u ++ u ++ u ++ r)) : (∀ l u r : List (Fin 2), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) := by
  intro l u r hu he
  exact h (x :: l) u r hu (by simp [he])

/-- Positive cube-free words separate as soon as nontrivial elements of K contain cubes. -/
theorem separate {K : Subgroup (FreeGroup (Fin 2))}
    (hK : ∀ g ∈ K, g ≠ 1 →
      ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t) :
    ∀ a b : List (Fin 2), (∀ l u r : List (Fin 2), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) → (∀ l u r : List (Fin 2), u ≠ [] → b ≠ l ++ u ++ u ++ u ++ r) →
      (a.map FreeGroup.of).prod⁻¹ * (b.map FreeGroup.of).prod ∈ K → a = b := by
  have key : ∀ a b : List (Fin 2), (∀ l u r : List (Fin 2), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) → (∀ l u r : List (Fin 2), u ≠ [] → b ≠ l ++ u ++ u ++ u ++ r) →
      (∀ x ∈ a.head?, ∀ y ∈ b.head?, x ≠ y) →
      (a.map FreeGroup.of).prod⁻¹ * (b.map FreeGroup.of).prod ∈ K → a = b := by
    intro a b ha hb hh hm
    rw [← mk_neg, ← mk_pos, FreeGroup.mul_mk] at hm
    have hw : (FreeGroup.mk ((a.map (fun x => (x, false))).reverse ++ b.map (fun x => (x, true)))).toWord = (a.map (fun x => (x, false))).reverse ++ b.map (fun x => (x, true)) := by
      rw [FreeGroup.toWord_mk, (reduced_neg_pos a b hh).reduce_eq]
    by_cases h1 : FreeGroup.mk ((a.map (fun x => (x, false))).reverse ++ b.map (fun x => (x, true))) = 1
    · rw [h1, FreeGroup.toWord_one] at hw
      have h2 := List.append_eq_nil_iff.1 hw.symm
      have ha0 : a = [] := by simpa using h2.1
      have hb0 : b = [] := by simpa using h2.2
      rw [ha0, hb0]
    · obtain ⟨l, u, t, hu, he⟩ := hK _ hm h1
      exact absurd (hw.symm.trans he) (no_cube_neg_pos ha hb l u t hu)
  intro a
  induction a with
  | nil =>
    intro b ha hb hm
    exact key [] b ha hb (by simp) hm
  | cons x a ih =>
    intro b ha hb hm
    cases b with
    | nil => exact key _ _ ha hb (by simp) hm
    | cons y b =>
      by_cases hxy : x = y
      · subst hxy
        have h3 : ((x :: a).map FreeGroup.of).prod⁻¹ * ((x :: b).map FreeGroup.of).prod =
            (a.map FreeGroup.of).prod⁻¹ * (b.map FreeGroup.of).prod := by
          simp only [List.map_cons, List.prod_cons]
          group
        rw [h3] at hm
        rw [ih b (tail_free ha) (tail_free hb) hm]
      · exact key _ _ ha hb (by simpa using hxy) hm

theorem main : H1 → H2 → OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1.H1 := by
  intro h1 h2
  obtain ⟨N, hN⟩ : ∃ N : ℕ → Subgroup (FreeGroup (Fin 2)), ∀ r, N r =
      Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), x.toWord.length ≤ r ∧ y = x ^ 667} := ⟨_, fun _ => rfl⟩
  have hstage : ∀ r, 100 ≤ r → ∀ g ∈ N r, g ≠ 1 →
      ∃ l u t : List (Fin 2 × Bool), u ≠ [] ∧ g.toWord = l ++ u ++ u ++ u ++ t := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      rw [hN 100]
      exact h1
    | succ r hr ih =>
      rw [hN r] at ih
      rw [hN (r + 1)]
      exact h2 r hr ih
  choose w hlen hfree using exists_cubefree
  unfold OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1.H1
  refine Infinite.of_injective (fun n : ℕ => QuotientGroup.mk (s := Subgroup.normalClosure
    {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 667})
    ((w n).map FreeGroup.of).prod) ?_
  intro i j hij
  obtain ⟨r, hr⟩ := mem_stage hN (QuotientGroup.eq.1 hij)
  have hr' := stage_mono hN (le_max_left r 100) hr
  have hw : w i = w j :=
    separate (hstage (max r 100) (le_max_right r 100)) (w i) (w j) (hfree i) (hfree j) hr'
  exact (hlen i).symm.trans ((congrArg List.length hw).trans (hlen j))

end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2

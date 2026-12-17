import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1

-- Proof of arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @zepedroc

open scoped BigOperators
open OMA.S_arxiv_2609_27836

namespace KUpNest

-- These definitions agree definitionally with the ones in the reduction.
private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private def shallowEdge (s x : ℝ) (L : ℕ) : ℝ :=
  (x - 1) ^ 2 * x ^ 2 * geomLinear (s * x ^ 2) L +
    ((L : ℝ) + 1) * x ^ 2 * (s * x ^ 2) ^ L

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

-- Reaching the top exhausts the rise budget. Every fall follows the peak.
private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private lemma occupation_eq_sum {m n : ℕ} (v : Fin n → Fin m) (i : Fin m) :
    occupation v i = ∑ k : Fin n, if v k = i then 1 else 0 := by
  rw [occupation, ← Finset.sum_filter, Finset.card_eq_sum_ones]

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def clippedPower (x : ℝ) (L k : ℕ) : ℝ :=
  if k = 0 ∨ L + 1 < k then 0 else x ^ k

private lemma countTest_two (a : ℝ) (L : ℕ) (k : Counts 2) :
    countTest 0 a L k = clippedPower (deepest a) L (k 1) := by
  have he : (∃ i : Fin 1, L + 1 < k i.succ) ↔ L + 1 < k 1 := by
    constructor
    · rintro ⟨i, hi⟩
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h, show (0 : Fin 1).succ = (1 : Fin 2) by decide] using hi
    · exact fun h => ⟨0, by rwa [show (0 : Fin 1).succ = (1 : Fin 2) by decide]⟩
  simp [countTest, clippedPower, he, show Fin.last 1 = (1 : Fin 2) from rfl]

private noncomputable def lowEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then rootedTerm (r + 1) a L w else 0

private abbrev WindowPath := OMA.S_arxiv_2609_27836.Path

-- A walk records the states after its initial state, with its endpoint in the index.
private inductive Walk (R : ℕ → ℕ → Prop) : ℕ → List ℕ → ℕ → Prop
  | nil (i : ℕ) : Walk R i [] i
  | cons {i j k : ℕ} {l : List ℕ} : R i j → Walk R j l k → Walk R i (j :: l) k

private def Asc (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i + 1

private def Desc (i j : ℕ) : Prop := j ≤ i ∧ i ≤ j + 1

private lemma asc_bounds {i e : ℕ} {l : List ℕ} (h : Walk Asc i l e) :
    i ≤ e ∧ ∀ x ∈ l, i ≤ x ∧ x ≤ e := by
  induction h with
  | nil => simp
  | @cons i j e l hs _ ih =>
    have hij := hs.1
    refine ⟨hij.trans ih.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hij, ih.1⟩
    · exact ⟨hij.trans (ih.2 _ hx).1, (ih.2 _ hx).2⟩

private lemma desc_bounds {i e : ℕ} {l : List ℕ} (h : Walk Desc i l e) :
    e ≤ i ∧ ∀ x ∈ l, e ≤ x ∧ x ≤ i := by
  induction h with
  | nil => simp
  | @cons i j e l hs _ ih =>
    have hji := hs.1
    refine ⟨ih.1.trans hji, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ih.1, hji⟩
    · exact ⟨(ih.2 _ hx).1, (ih.2 _ hx).2.trans hji⟩

private lemma asc_strip {i e : ℕ} {l : List ℕ} (h : Walk Asc i l e) (he : i < e) :
    ∃ (k : ℕ) (t : List ℕ), l = List.replicate k i ++ (i + 1) :: t ∧
      Walk Asc (i + 1) t e := by
  induction h with
  | nil => omega
  | @cons i j e l hs ht ih =>
    obtain ⟨hij, hji⟩ := hs
    by_cases hj : j = i
    · subst j
      obtain ⟨k, t, rfl, hw⟩ := ih he
      exact ⟨k + 1, t, rfl, hw⟩
    · have hje : j = i + 1 := by omega
      subst j
      exact ⟨0, l, rfl, ht⟩

private lemma desc_strip {i e : ℕ} {l : List ℕ} (h : Walk Desc i l e) (he : e < i) :
    ∃ (t : List ℕ) (k : ℕ), l = t ++ List.replicate (k + 1) e ∧
      Walk Desc i t (e + 1) := by
  induction h with
  | nil => omega
  | @cons i j e l hs ht ih =>
    obtain ⟨hji, hij⟩ := hs
    have hge := (desc_bounds ht).1
    by_cases hj : j = e
    · subst j
      have hi : i = e + 1 := by omega
      subst i
      have hl : l = List.replicate l.length e :=
        List.eq_replicate_length.mpr (fun x hx =>
          le_antisymm ((desc_bounds ht).2 x hx).2 ((desc_bounds ht).2 x hx).1)
      exact ⟨[], l.length, congrArg (List.cons e) hl, .nil _⟩
    · obtain ⟨t, k, rfl, hw⟩ := ih (by omega)
      exact ⟨j :: t, k, rfl, .cons ⟨hji, hij⟩ hw⟩

private lemma walk_ofFn {R : ℕ → ℕ → Prop} {n : ℕ} (v : Fin (n + 1) → ℕ)
    (h : ∀ i : Fin n, R (v i.castSucc) (v i.succ)) :
    Walk R (v 0) (List.ofFn fun i : Fin n => v i.succ) (v (Fin.last n)) := by
  induction n with
  | zero => simpa using Walk.nil (R := R) (v 0)
  | succ n ih =>
    rw [List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => v i.succ) fun i => by
      simpa only [Fin.succ_castSucc] using h i.succ)

-- The first index counts holds across the two blocks. The second allocates them to the ascent.
private abbrev Split (L : ℕ) := Σ k : Fin L, Fin (k.val + 1)

-- Closed excursions end in their lowest positive state and reserve one transition to return.
-- Open excursions may stop higher and allow one extra visit at their endpoint.
private abbrev Closed (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 1)
  | r + 1 => Split L × Closed L r

private abbrev Open (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 2)
  | r + 1 => (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r)

private instance closedFintype (L r : ℕ) : Fintype (Closed L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 1)); infer_instance
  | succ r ih => change Fintype (Split L × Closed L r); infer_instance

private instance openFintype (L r : ℕ) : Fintype (Open L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 2)); infer_instance
  | succ r ih =>
    change Fintype ((Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r))
    infer_instance

private def wrap {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) : List ℕ :=
  List.replicate (k.2.val + 1) b ++ l ++ List.replicate (k.1.val - k.2.val + 1) b

private def closedWord {L : ℕ} : (r h : ℕ) → Closed L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, c => wrap (h + 1) c.1 (closedWord r (h + 1) c.2)

private def openWord {L : ℕ} : (r h : ℕ) → Open L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, Sum.inl c => wrap (h + 1) c.1 (closedWord r (h + 1) c.2)
  | r + 1, h, Sum.inr c =>
    List.replicate (c.1.val + 1) (h + 1) ++ openWord r (h + 1) c.2

private lemma wrap_count {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) (i : ℕ) :
    (wrap b k l).count i = l.count i + if b = i then k.1.val + 2 else 0 := by
  have hk := k.2.isLt
  simp only [wrap, List.count_append, List.count_replicate, beq_iff_eq]
  split <;> omega

private lemma wrap_length {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) :
    (wrap b k l).length = l.length + k.1.val + 2 := by
  have hk := k.2.isLt
  simp only [wrap, List.length_append, List.length_replicate]
  omega

private lemma wrap_end {L : ℕ} (b : ℕ) (k : Split L) (l : List ℕ) (i : ℕ) :
    (wrap b k l).getLastD i = b := by
  simp [wrap, List.getLast?_append, List.getLast?_replicate, List.append_assoc]

-- Removing both bottom blocks leaves an excursion that ends one state higher.
private lemma peel_closed {b top B : ℕ} {u v : List ℕ}
    (hu : Walk Asc b u top) (hv : Walk Desc top v b) (ht : b < top)
    (hc : (b :: (u ++ v)).count b ≤ B + 1) :
    ∃ (k : Split B) (p q : List ℕ),
      b :: (u ++ v) = wrap b k ((b + 1) :: (p ++ q)) ∧
      Walk Asc (b + 1) p top ∧ Walk Desc top q (b + 1) := by
  obtain ⟨i, p, rfl, hp⟩ := asc_strip hu ht
  obtain ⟨q, j, rfl, hq⟩ := desc_strip hv ht
  let l := (b + 1) :: (p ++ q)
  have he : b :: ((List.replicate i b ++ (b + 1) :: p) ++
      (q ++ List.replicate (j + 1) b)) =
      List.replicate (i + 1) b ++ l ++ List.replicate (j + 1) b := by
    simp [l, List.replicate_succ, List.append_assoc]
  have hcount : i + j + 2 ≤ B + 1 := by
    rw [he] at hc
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, if_true] at hc
    omega
  let k : Split B := ⟨⟨i + j, by omega⟩, ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i j)⟩⟩
  refine ⟨k, p, q, ?_, hp, hq⟩
  rw [he]
  have hj : k.1.val - k.2.val = j := by dsimp [k]; omega
  rw [wrap, hj]

private lemma equal_height {b : ℕ} {u v : List ℕ}
    (hu : Walk Asc b u b) (hv : Walk Desc b v b) :
    b :: (u ++ v) = List.replicate ((u ++ v).length + 1) b := by
  apply List.eq_replicate_length.mpr
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · rfl
  · rcases List.mem_append.mp hi with hi | hi
    · exact le_antisymm ((asc_bounds hu).2 i hi).2 ((asc_bounds hu).2 i hi).1
    · exact le_antisymm ((desc_bounds hv).2 i hi).2 ((desc_bounds hv).2 i hi).1

private lemma closed_of_walk {L r h : ℕ} {u v : List ℕ}
    (hu : Walk Asc (h + 1) u (h + r + 1)) (hv : Walk Desc (h + r + 1) v (h + 1))
    (hc : ∀ i, h < i → ((h + 1) :: (u ++ v)).count i ≤ L + 1) :
    ∃ c : Closed L r, closedWord r h c = (h + 1) :: (u ++ v) := by
  induction r generalizing h u v with
  | zero =>
    simp only [Nat.add_zero] at hu hv
    have he := equal_height hu hv
    have hk := hc (h + 1) (by omega)
    rw [he] at hk
    simp only [List.count_replicate_self] at hk
    exact ⟨⟨(u ++ v).length, by omega⟩, he.symm⟩
  | succ r ih =>
    obtain ⟨k, p, q, he, hp, hq⟩ := peel_closed hu hv (by omega) (hc (h + 1) (by omega))
    have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
    rw [ht] at hp hq
    obtain ⟨c, hc'⟩ := ih hp hq (by
      intro i hi
      have hb := hc i (by omega)
      rw [he, wrap_count] at hb
      omega)
    refine ⟨(k, c), ?_⟩
    change wrap (h + 1) k (closedWord r (h + 1) c) = _
    rw [hc', he]

private lemma open_of_walk {L r h e : ℕ} {u v : List ℕ}
    (hu : Walk Asc (h + 1) u (h + r + 1)) (hv : Walk Desc (h + r + 1) v e)
    (he : h < e)
    (hc : ∀ i, h < i → ((h + 1) :: (u ++ v)).count i ≤ L + 1 + (if i = e then 1 else 0)) :
    ∃ c : Open L r, openWord r h c = (h + 1) :: (u ++ v) := by
  induction r generalizing h e u v with
  | zero =>
    simp only [Nat.add_zero] at hu hv
    have h' : e = h + 1 := by have := (desc_bounds hv).1; omega
    subst e
    have hw := equal_height hu hv
    have hk := hc (h + 1) (by omega)
    rw [hw] at hk
    simp only [List.count_replicate_self, if_true] at hk
    exact ⟨⟨(u ++ v).length, by omega⟩, hw.symm⟩
  | succ r ih =>
    by_cases hie : e = h + 1
    · subst e
      have hc₁ := hc (h + 1) (by omega)
      simp only [if_true] at hc₁
      obtain ⟨k, p, q, hw, hp, hq⟩ := peel_closed hu hv (by omega) hc₁
      have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
      rw [ht] at hp hq
      obtain ⟨c, hword⟩ := closed_of_walk hp hq (L := L) (by
        intro i hi
        have hb := hc i (by omega)
        rw [hw, wrap_count, if_neg (by omega : h + 1 ≠ i),
          if_neg (by omega : i ≠ h + 1), add_zero, add_zero] at hb
        exact hb)
      refine ⟨Sum.inl (k, c), ?_⟩
      change wrap (h + 1) k (closedWord r (h + 1) c) = _
      rw [hword, hw]
    · obtain ⟨k, p, rfl, hp⟩ := asc_strip hu (by omega)
      have ht : h + (r + 1) + 1 = (h + 1) + r + 1 := by omega
      rw [ht] at hp hv
      let l := (h + 1 + 1) :: (p ++ v)
      have hw : (h + 1) :: ((List.replicate k (h + 1) ++ (h + 1 + 1) :: p) ++ v) =
          List.replicate (k + 1) (h + 1) ++ l := by
        simp [l, List.replicate_succ, List.append_assoc]
      have hk : k < L + 1 := by
        have hb := hc (h + 1) (by omega)
        rw [hw, List.count_append, List.count_replicate_self, if_neg (Ne.symm hie)] at hb
        omega
      obtain ⟨c, hword⟩ := ih hp hv (by omega) (by
        intro i hi
        have hb := hc i (by omega)
        rw [hw, List.count_append] at hb
        change l.count i ≤ _
        omega)
      refine ⟨Sum.inr (⟨k, hk⟩, c), ?_⟩
      change List.replicate (k + 1) (h + 1) ++ openWord r (h + 1) c = _
      rw [hword, hw]

private lemma closed_mem {L r h : ℕ} (c : Closed L r) {i : ℕ}
    (hi : i ∈ closedWord r h c) : h < i ∧ i ≤ h + r + 1 := by
  induction r generalizing h with
  | zero =>
    have he := (List.mem_replicate.mp hi).2
    omega
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWord, wrap, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · have he := (List.mem_replicate.mp hi).2
      omega
    · have hh := ih c.2 hi
      omega
    · have he := (List.mem_replicate.mp hi).2
      omega

private lemma open_mem {L r h : ℕ} (c : Open L r) {i : ℕ}
    (hi : i ∈ openWord r h c) : h < i ∧ i ≤ h + r + 1 := by
  induction r generalizing h with
  | zero =>
    have he := (List.mem_replicate.mp hi).2
    omega
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWord, wrap, List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · have he := (List.mem_replicate.mp hi).2
        omega
      · have hh := closed_mem c.2 hi
        omega
      · have he := (List.mem_replicate.mp hi).2
        omega
    | inr c =>
      rw [openWord, List.mem_append] at hi
      rcases hi with hi | hi
      · have he := (List.mem_replicate.mp hi).2
        omega
      · have hh := ih c.2 hi
        omega

private lemma closed_length {L r h : ℕ} (c : Closed L r) :
    (closedWord r h c).length ≤ (r + 1) * (L + 1) := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 1)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 1)).isLt
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWord, wrap_length]
    rw [Nat.add_mul, one_mul]
    have := c.1.1.isLt
    have := ih (h := h + 1) c.2
    omega

private lemma open_length {L r h : ℕ} (c : Open L r) :
    (openWord r h c).length ≤ (r + 1) * (L + 1) + 1 := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 2)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 2)).isLt
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWord, wrap_length]
      rw [Nat.add_mul, one_mul]
      have := c.1.1.isLt
      have := closed_length (h := h + 1) c.2
      omega
    | inr c =>
      simp only [openWord, List.length_append, List.length_replicate]
      rw [Nat.add_mul, one_mul]
      have := c.1.isLt
      have := ih (h := h + 1) c.2
      omega

private lemma closed_ne_nil {L r h : ℕ} (c : Closed L r) : closedWord r h c ≠ [] := by
  cases r <;> simp [closedWord, wrap, List.replicate_succ]

private lemma open_ne_nil {L r h : ℕ} (c : Open L r) : openWord r h c ≠ [] := by
  cases r with
  | zero => simp [openWord, List.replicate_succ]
  | succ r =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c <;> simp [openWord, wrap, List.replicate_succ]

private lemma getLastD_mem {l : List ℕ} (h : l ≠ []) (i : ℕ) : l.getLastD i ∈ l := by
  simp [List.getLast?_eq_some_getLast h]

private lemma last_append {l t : List ℕ} (ht : t ≠ []) (i : ℕ) :
    (l ++ t).getLastD i = t.getLastD i := by
  simp [List.getLast?_append, List.getLast?_eq_some_getLast ht]

private lemma leading_replicate (b u v : ℕ) {l : List ℕ}
    (hne : l ≠ []) (hl : b ∉ l) :
    (List.replicate u b ++ l ++ List.replicate v b).takeWhile (· == b) = List.replicate u b := by
  have ht : l.takeWhile (· == b) = [] :=
    List.takeWhile_eq_nil_iff.mpr (fun _ he => hl (beq_iff_eq.mp he ▸ List.getElem_mem _))
  rw [List.append_assoc, List.takeWhile_append, List.takeWhile_replicate, if_pos (by simp)]
  have hz : 0 ≠ l.length := fun he => hne (List.length_eq_zero_iff.mp he.symm)
  simp only [List.takeWhile_append, ht, List.length_nil, if_neg hz, List.append_nil]

private lemma padding_inj {b u u' v v' : ℕ} {l l' : List ℕ}
    (hn : l ≠ []) (hn' : l' ≠ []) (hl : b ∉ l) (hl' : b ∉ l')
    (he : List.replicate u b ++ l ++ List.replicate v b =
        List.replicate u' b ++ l' ++ List.replicate v' b) :
    u = u' ∧ v = v' ∧ l = l' := by
  have hp := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) he
  simp only [leading_replicate b _ _ hn hl, leading_replicate b _ _ hn' hl',
    List.length_replicate] at hp
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_replicate, ← List.append_assoc] at hr
  have hnr : l.reverse ≠ [] := by simpa using hn
  have hnr' : l'.reverse ≠ [] := by simpa using hn'
  have hlr : b ∉ l.reverse := by simpa using hl
  have hlr' : b ∉ l'.reverse := by simpa using hl'
  have hq := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) hr
  simp only [leading_replicate b _ _ hnr hlr, leading_replicate b _ _ hnr' hlr',
    List.length_replicate] at hq
  subst u'
  subst v'
  exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_right he)⟩

private lemma wrap_inj {L b : ℕ} {u v : Split L} {l t : List ℕ}
    (hl : l ≠ []) (ht : t ≠ []) (hbl : b ∉ l) (hbt : b ∉ t)
    (he : wrap b u l = wrap b v t) : u = v ∧ l = t := by
  obtain ⟨h₁, h₂, h₃⟩ := padding_inj hl ht hbl hbt he
  have hu := u.2.isLt
  have hv := v.2.isLt
  obtain ⟨u, j⟩ := u
  obtain ⟨v, k⟩ := v
  dsimp at h₁ h₂ hu hv
  have h : u = v := Fin.ext (by omega)
  subst v
  exact ⟨congrArg (Sigma.mk u) (Fin.ext (by omega) : j = k), h₃⟩

private lemma closed_inj {L r h : ℕ} : Function.Injective (closedWord (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have hlen := congrArg List.length hc
    simp only [closedWord, List.length_replicate] at hlen
    omega
  | succ r ih =>
    intro c c' hc
    change Split L × Closed L r at c c'
    obtain ⟨hk, hw⟩ := wrap_inj (closed_ne_nil c.2) (closed_ne_nil c'.2)
      (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (closed_mem c'.2 hi).1) hc
    exact Prod.ext hk (ih hw)

private lemma open_inj {L r h : ℕ} : Function.Injective (openWord (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have hlen := congrArg List.length hc
    simp only [openWord, List.length_replicate] at hlen
    omega
  | succ r ih =>
    intro c c' hc
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c c'
    have h₁ (x : Split (L + 1) × Closed L r) :
        (openWord (r + 1) h (Sum.inl x)).getLastD 0 = h + 1 := wrap_end _ _ _ _
    have h₂ (x : Fin (L + 1) × Open L r) :
        h + 1 < (openWord (r + 1) h (Sum.inr x)).getLastD 0 := by
      rw [openWord, last_append (open_ne_nil x.2)]
      exact (open_mem x.2 (getLastD_mem (open_ne_nil x.2) 0)).1
    cases c with
    | inl c =>
      cases c' with
      | inl c' =>
        obtain ⟨hk, hw⟩ := wrap_inj (closed_ne_nil c.2) (closed_ne_nil c'.2)
          (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (closed_mem c'.2 hi).1) hc
        exact congrArg Sum.inl (Prod.ext hk (closed_inj hw))
      | inr c' =>
        have ht := (h₁ c).symm.trans (congrArg (fun l : List ℕ => l.getLastD 0) hc)
        exact False.elim (Nat.lt_irrefl _ (ht.symm ▸ h₂ c'))
    | inr c =>
      cases c' with
      | inl c' =>
        have ht := (congrArg (fun l : List ℕ => l.getLastD 0) hc).trans (h₁ c')
        exact False.elim (Nat.lt_irrefl _ (ht ▸ h₂ c))
      | inr c' =>
        have hw : (List.replicate (c.1.val + 1) (h + 1) ++ openWord r (h + 1) c.2) ++ [] =
            (List.replicate (c'.1.val + 1) (h + 1) ++ openWord r (h + 1) c'.2) ++ [] := by
          simpa only [List.append_nil, openWord] using hc
        obtain ⟨hk, _, hl⟩ := padding_inj (v := 0) (v' := 0) (open_ne_nil c.2) (open_ne_nil c'.2)
          (fun hi => Nat.lt_irrefl _ (open_mem c.2 hi).1) (fun hi => Nat.lt_irrefl _ (open_mem c'.2 hi).1) hw
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (ih hl))

private def pathWord {d n : ℕ} (w : WindowPath (d + 1) n) : List ℕ :=
  List.ofFn (fun i => (w i).val)

private def padded {L r : ℕ} (n : ℕ) (c : Open L r) : List ℕ :=
  List.replicate (n + 1 - (openWord r 0 c).length) 0 ++ openWord r 0 c

private lemma padded_length {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    (padded n c).length = n + 1 := by
  have := open_length (h := 0) c
  simp only [padded, List.length_append, List.length_replicate]
  omega

private def openPath {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    WindowPath (r + 2) n := fun i =>
  have hi : i.val < (padded n c).length := by simpa only [padded_length hn c] using i.isLt
  ⟨(padded n c)[i.val], by
    have hm := List.getElem_mem (l := padded n c) hi
    rcases List.mem_append.mp hm with hm | hm
    · have he := (List.mem_replicate.mp hm).2
      omega
    · have he := (open_mem c hm).2
      omega⟩

private lemma openPath_word {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    pathWord (openPath hn c) = padded n c := by
  apply List.ext_getElem
  · simp [pathWord, padded_length hn c]
  · intro i _ _
    simp only [pathWord, List.getElem_ofFn]
    rfl

private lemma pathWord_inj {d n : ℕ} : Function.Injective (pathWord (d := d) (n := n)) := by
  intro u v he
  funext i
  apply Fin.ext
  have h := List.getElem_of_eq he (i := i.val) (by simpa [pathWord] using i.isLt)
  simpa only [pathWord, List.getElem_ofFn] using h

private lemma openPath_inj {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) :
    Function.Injective (openPath hn) := by
  intro c c' h
  have he := congrArg pathWord h
  simp only [openPath_word, padded] at he
  have he' : (List.replicate (n + 1 - (openWord r 0 c).length) 0 ++ openWord r 0 c) ++ [] =
      (List.replicate (n + 1 - (openWord r 0 c').length) 0 ++ openWord r 0 c') ++ [] := by
    simpa only [List.append_nil] using he
  obtain ⟨_, _, hword⟩ := padding_inj (v := 0) (v' := 0) (open_ne_nil c) (open_ne_nil c')
    (fun hi => Nat.lt_irrefl _ (open_mem c hi).1) (fun hi => Nat.lt_irrefl _ (open_mem c' hi).1) he'
  exact open_inj hword

private lemma count_ofFn_nat {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (List.ofFn f).count j = ∑ i, if f i = j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [beq_iff_eq, add_comm]

private lemma word_right {d n : ℕ} (w : WindowPath (d + 1) n)
    (h₀ : w 0 = 0) (i : Fin (d + 1)) (hi : 0 < i.val) :
    (pathWord w).count i.val = rightCounts w i := by
  rw [pathWord, List.ofFn_succ, List.count_cons, h₀, count_ofFn_nat, rightCounts,
    occupation_eq_sum]
  have hne : 0 ≠ i.val := by omega
  simp only [beq_iff_eq, Fin.val_zero, if_neg hne, add_zero, Fin.ext_iff]

private lemma word_left {d n : ℕ} (w : WindowPath (d + 1) n) (i : Fin (d + 1)) :
    (pathWord w).count i.val = leftCounts w i + if (w (Fin.last n)).val = i.val then 1 else 0 := by
  rw [pathWord, List.ofFn_succ', List.concat_eq_append, List.count_append, List.count_cons,
    count_ofFn_nat, leftCounts, occupation_eq_sum]
  simp only [List.count_nil, beq_iff_eq, zero_add, Fin.ext_iff]

private lemma path_last {d n : ℕ} (w : WindowPath (d + 1) n) :
    (pathWord w).getLastD 0 = (w (Fin.last n)).val := by
  rw [pathWord, List.ofFn_succ', List.concat_eq_append, List.getLastD_concat]

private lemma cutoff {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (hk : countTest r a L k ≠ 0) (i : Fin (r + 1)) : k i.succ ≤ L + 1 := by
  by_contra hb
  exact hk (if_pos (Or.inr ⟨i, by omega⟩))

private lemma support_count {r L n : ℕ} {a : ℝ} (w : WindowPath (r + 2) n)
    (h₀ : w 0 = 0) (hd : testDiff r a L w ≠ 0) (i : Fin (r + 1)) :
    (pathWord w).count i.succ.val ≤ L + 1 +
      (if i.succ.val = (w (Fin.last n)).val then 1 else 0) := by
  by_cases hl : countTest r a L (leftCounts w) = 0
  · have hr : countTest r a L (rightCounts w) ≠ 0 := by
      intro he
      exact hd (by simp [testDiff, hl, he])
    rw [word_right w h₀ _ (by simp)]
    have hb := cutoff hr i
    omega
  · rw [word_left]
    have hb := cutoff hl i
    by_cases h : (w (Fin.last n)).val = i.succ.val
    · simp [h, Nat.add_le_add_right hb]
    · simpa only [if_neg h, if_neg (Ne.symm h), add_zero] using hb

-- The peak splits the path into two walks. Strip the initial block of zeros.
private lemma mountain_word {r n : ℕ} (w : WindowPath (r + 2) n) (hw : admissible w)
    (hg : degree w = r + 1) (h₀ : w 0 = 0)
    (j : Fin (n + 1)) (hj : w j = Fin.last (r + 1)) :
    ∃ (z : ℕ) (u v : List ℕ),
      pathWord w = List.replicate (z + 1) 0 ++ (1 :: (u ++ v)) ∧
      Walk Asc 1 u (r + 1) ∧ Walk Desc (r + 1) v (w (Fin.last n)).val := by
  obtain ⟨hup, hdown⟩ := leading_mountain w hw hg hj
  let f (i : Fin (j.val + 1)) := (w ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩).val
  let g (i : Fin (n - j.val + 1)) :=
    (w ⟨j.val + i.val, by have := i.isLt; have := j.isLt; omega⟩).val
  let u := List.ofFn (fun i : Fin j.val => f i.succ)
  let v := List.ofFn (fun i : Fin (n - j.val) => g i.succ)
  have he₀ : f 0 = 0 := congrArg Fin.val h₀
  have hef : f (Fin.last j.val) = r + 1 := congrArg Fin.val hj
  have heg : g 0 = r + 1 := by simpa [g] using congrArg Fin.val hj
  have heₙ : g (Fin.last (n - j.val)) = (w (Fin.last n)).val := by
    dsimp [g]
    congr 2
    exact Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
  have hua : Walk Asc 0 u (r + 1) := by
    rw [← he₀, ← hef]
    apply walk_ofFn
    intro i
    let k : Fin n := ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩
    exact ⟨hup (show k.castSucc ≤ j by change i.val ≤ j.val; omega)
      (show k.succ ≤ j by change i.val + 1 ≤ j.val; omega)
      (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega), (hw k).1⟩
  have hva : Walk Desc (r + 1) v (w (Fin.last n)).val := by
    rw [← heg, ← heₙ]
    apply walk_ofFn
    intro i
    let k : Fin n := ⟨j.val + i.val, by have := i.isLt; have := j.isLt; omega⟩
    exact ⟨hdown (show j ≤ k.castSucc by change j.val ≤ j.val + i.val; omega)
      (show j ≤ k.succ by change j.val ≤ j.val + i.val + 1; omega)
      (show k.castSucc ≤ k.succ by change k.val ≤ k.val + 1; omega), (hw k).2⟩
  have hword : pathWord w = 0 :: (u ++ v) := by
    rw [pathWord, List.ofFn_succ, h₀]
    congr 1
    apply List.ext_getElem
    · simp [u, v]
      have := j.isLt
      omega
    · intro i hi _
      rw [List.getElem_ofFn]
      by_cases h : i < u.length
      · rw [List.getElem_append_left h]
        simp only [u, f, List.getElem_ofFn]
        rfl
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        simp only [v, g, List.getElem_ofFn, u, List.length_ofFn]
        congr 2
        apply Fin.ext
        have hle : j.val ≤ i := by simpa [u] using Nat.le_of_not_gt h
        simp only [Fin.val_succ]
        omega
  obtain ⟨z, p, hh, hp⟩ := asc_strip hua (by omega)
  refine ⟨z, p, v, ?_, hp, hva⟩
  rw [hword, hh]
  simp [List.replicate_succ, List.append_assoc]

private lemma rooted_support {L r n : ℕ} {a : ℝ} (hn : (r + 1) * (L + 1) < n)
    (w : WindowPath (r + 2) n) (hr : rootedTerm r a L w ≠ 0) :
    ∃ c : Open L r, openPath hn c = w := by
  have hend : w 0 = 0 ∧ w (Fin.last n) ≠ 0 := by
    by_contra h
    exact hr (if_neg h)
  have hc : coefficient r a L w ≠ 0 := by simpa [rootedTerm, hend] using hr
  have hg : degree w = r + 1 := by
    by_contra h
    exact hc (if_neg h)
  have hw : admissible w := by
    by_contra h
    exact hc (by simp [coefficient, hg, residual_prod_eq_zero w h])
  have hd : testDiff r a L w ≠ 0 := by
    intro h
    exact hc (by simp [coefficient, h])
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hd
  obtain ⟨z, u, v, hword, hu, hv⟩ := mountain_word w hw hg hend.1 j hj
  have he : 0 < (w (Fin.last n)).val := by
    by_contra h
    exact hend.2 (Fin.ext (by change (w (Fin.last n)).val = 0; omega))
  have hu' : Walk Asc (0 + 1) u (0 + r + 1) := by simpa only [zero_add] using hu
  have hv' : Walk Desc (0 + r + 1) v (w (Fin.last n)).val := by simpa only [zero_add] using hv
  obtain ⟨c, hshape⟩ := open_of_walk (L := L) hu' hv' he (by
    intro i hi
    by_cases hib : i < r + 2
    · let k : Fin (r + 1) := ⟨i - 1, by omega⟩
      have hk : k.succ.val = i := by dsimp [k]; omega
      have hb := support_count w hend.1 hd k
      rw [hk, hword, List.count_append] at hb
      exact (Nat.le_add_left _ _).trans hb
    · have hnot : i ∉ 1 :: (u ++ v) := by
        intro hm
        have hp : i ∈ pathWord w := hword ▸ List.mem_append_right _ hm
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp hp
        have := (w k).isLt
        omega
      simp [List.count_eq_zero.mpr hnot])
  refine ⟨c, pathWord_inj ?_⟩
  rw [openPath_word, padded, hshape, hword]
  have hlen := congrArg List.length hword
  simp only [pathWord, List.length_ofFn, List.length_append, List.length_replicate] at hlen
  rw [show n + 1 - (1 :: (u ++ v)).length = z + 1 by omega]

-- Every nonzero summand has a unique word. Its length determines the zero padding.
private lemma sum_openPath {L r n : ℕ} {a : ℝ} (hn : (r + 1) * (L + 1) < n)
    (p : WindowPath (r + 2) n → Prop) [DecidablePred p] :
    (∑ w, if p w then rootedTerm r a L w else 0) =
      ∑ c, if p (openPath hn c) then rootedTerm r a L (openPath hn c) else 0 := by
  classical
  let S := (Finset.univ : Finset (Open L r)).image (openPath hn)
  calc
    _ = ∑ w ∈ S, if p w then rootedTerm r a L w else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      by_cases h : rootedTerm r a L w = 0
      · simp [h]
      · obtain ⟨c, hc⟩ := rooted_support hn w h
        exact (hw (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)).elim
    _ = _ := Finset.sum_image (openPath_inj hn).injOn

private def edgeRun {M : Type} [Monoid M] (f : ℕ → ℕ → M) : ℕ → List ℕ → M
  | _, [] => 1
  | i, j :: l => f i j * edgeRun f j l

private lemma edgeRun_append_at {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (i j : ℕ) (l t : List ℕ) :
    edgeRun f i (l ++ j :: t) = edgeRun f i (l ++ [j]) * edgeRun f j t := by
  induction l generalizing i with
  | nil => simp [edgeRun]
  | cons k l ih => simp [edgeRun, ih, mul_assoc]

private lemma edgeRun_repeat {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (j : ℕ) (k : ℕ) (l : List ℕ) :
    edgeRun f j (List.replicate k j ++ l) = f j j ^ k * edgeRun f j l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, edgeRun, ih, pow_succ', mul_assoc]

private lemma edgeRun_ofFn {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    {n : ℕ} (v : Fin (n + 1) → ℕ) :
    edgeRun f (v 0) (List.ofFn fun i : Fin n => v i.succ) =
      ∏ i : Fin n, f (v i.castSucc) (v i.succ) := by
  induction n with
  | zero => simp [edgeRun]
  | succ n ih =>
    rw [List.ofFn_succ, edgeRun, Fin.prod_univ_succ]
    rw [ih (fun i => v i.succ)]
    simp only [Fin.succ_castSucc]
    rfl

private lemma run_wrap {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U S : M)
    {h L : ℕ} (hu : f h (h + 1) = U) (hs : f (h + 1) (h + 1) = S)
    (k : Split L) (l t : List ℕ) :
    edgeRun f h (wrap (h + 1) k l ++ t) =
      (U * S ^ k.1.val) * edgeRun f (h + 1) (l ++ [h + 1]) * edgeRun f (h + 1) t := by
  simp only [wrap, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [edgeRun, edgeRun_repeat, edgeRun_append_at, edgeRun_repeat, hu, hs]
  have hk : k.2.val + (k.1.val - k.2.val) = k.1.val := by have := k.2.isLt; omega
  have hh : S ^ k.2.val * S ^ (k.1.val - k.2.val) = S ^ k.1.val := by rw [← pow_add, hk]
  rw [← hh]
  ac_rfl

private def closedWeight {M : Type} [CommMonoid M] {L : ℕ} (U D S : M) :
    (r : ℕ) → Closed L r → M
  | 0, k => U * D * S ^ k.val
  | r + 1, c => U * D * S ^ c.1.1.val * closedWeight U D S r c.2

private def openWeight {M : Type} [CommMonoid M] {L : ℕ} (U D S : M) :
    (r : ℕ) → Open L r → M
  | 0, k => U * S ^ k.val
  | r + 1, Sum.inl c => U * S ^ c.1.1.val * closedWeight U D S r c.2
  | r + 1, Sum.inr c => U * S ^ c.1.val * openWeight U D S r c.2

private lemma run_closed {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Closed L r) :
    edgeRun f h (closedWord r h c ++ [h]) = closedWeight U D S r c := by
  induction r generalizing h with
  | zero =>
    simp [closedWord, closedWeight, List.replicate_succ, edgeRun, edgeRun_repeat,
      hu, hd, hs, mul_comm, mul_assoc]
  | succ r ih =>
    change Split L × Closed L r at c
    change edgeRun f h (wrap (h + 1) c.1 (closedWord r (h + 1) c.2) ++ [h]) = _
    rw [run_wrap f U S (hu h) (hs h), ih]
    simp only [closedWeight, edgeRun, hd, mul_one]
    ac_rfl

private lemma run_open {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Open L r) :
    edgeRun f h (openWord r h c) = openWeight U D S r c := by
  induction r generalizing h with
  | zero =>
    simp only [openWord, openWeight, List.replicate_succ, edgeRun, hu]
    rw [← List.append_nil (List.replicate _ _), edgeRun_repeat, hs, edgeRun, mul_one]
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      rw [openWord, ← List.append_nil (wrap _ _ _), run_wrap f U S (hu h) (hs h),
        run_closed f U D S hu hd hs]
      simp [edgeRun, openWeight]
    | inr c =>
      simp only [openWord, openWeight, List.replicate_succ, List.cons_append, edgeRun, hu]
      rw [edgeRun_repeat, hs, ih]
      rw [mul_assoc]

private def residualNat (a : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 ∨ i = j + 1 then a else if i = j then 1 - (if 0 < i then a else 0) else 0

private lemma residual_nat {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    residual a 0 i j = residualNat a i.val j.val := by
  simp only [residual, residualNat, Fin.ext_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, ite_self, sub_zero]

private lemma openPath_run {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r)
    {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M) (h₀ : f 0 0 = 1)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) :
    (∏ i : Fin n, f (openPath hn c i.castSucc).val (openPath hn c i.succ).val) =
      openWeight U D S r c := by
  have hp : 0 < n + 1 - (openWord r 0 c).length := by
    have := open_length (h := 0) c
    omega
  have he := openPath_word hn c
  rw [pathWord, List.ofFn_succ, padded, show n + 1 - (openWord r 0 c).length =
    (n - (openWord r 0 c).length) + 1 by omega, List.replicate_succ, List.cons_append] at he
  obtain ⟨hl, ht⟩ := List.cons.inj he
  rw [← edgeRun_ofFn f (fun i => (openPath hn c i).val), hl, ht, edgeRun_repeat, h₀,
    one_pow, one_mul, run_open f U D S hu hd hs]

private lemma openPath_start {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    openPath hn c 0 = 0 := by
  have he := openPath_word hn c
  have hp : n + 1 - (openWord r 0 c).length = (n - (openWord r 0 c).length) + 1 := by
    have := open_length (h := 0) c
    omega
  rw [pathWord, List.ofFn_succ, padded, hp, List.replicate_succ, List.cons_append] at he
  exact Fin.ext (List.cons.inj he).1

private lemma openPath_end {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    (openPath hn c (Fin.last n)).val = (openWord r 0 c).getLastD 0 := by
  rw [← path_last, openPath_word, padded, last_append (open_ne_nil c)]

private lemma closed_rises {L r : ℕ} (c : Closed L r) :
    closedWeight (Multiplicative.ofAdd (1 : ℕ)) 1 1 r c = Multiplicative.ofAdd (r + 1) := by
  induction r with
  | zero => simp [closedWeight]
  | succ r ih =>
    change Split L × Closed L r at c
    simp only [closedWeight, mul_one, one_pow, ih]
    change Multiplicative.ofAdd (1 + (r + 1)) = _
    rw [Nat.add_comm 1]

private lemma open_rises {L r : ℕ} (c : Open L r) :
    openWeight (Multiplicative.ofAdd (1 : ℕ)) 1 1 r c = Multiplicative.ofAdd (r + 1) := by
  induction r with
  | zero => simp [openWeight]
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c <;> simp only [openWeight, one_pow, mul_one, closed_rises, ih] <;>
      change Multiplicative.ofAdd (1 + (r + 1)) = _ <;> rw [Nat.add_comm 1]

private lemma openPath_degree {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) :
    degree (openPath hn c) = r + 1 := by
  let f (i j : ℕ) : Multiplicative ℕ := Multiplicative.ofAdd (if i < j then 1 else 0)
  have he := (openPath_run hn c f (Multiplicative.ofAdd 1) 1 1 rfl
    (by intro i; simp [f]) (by intro i; simp [f])
    (by intro i; simp [f])).trans (open_rises c)
  have hs (s : Finset (Fin n)) :
      (∏ i ∈ s, f (openPath hn c i.castSucc).val (openPath hn c i.succ).val) =
        Multiplicative.ofAdd (∑ i ∈ s, rise (openPath hn c i.castSucc) (openPath hn c i.succ)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]; rfl
  rw [hs] at he
  rw [degree, openPath_start, Fin.val_zero, zero_add]
  exact congrArg Multiplicative.toAdd he

private lemma openPath_residual {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    (∏ i : Fin n, residual a 0 (openPath hn c i.castSucc) (openPath hn c i.succ)) =
      openWeight a a (1 - a) r c := by
  simp_rw [residual_nat]
  apply openPath_run
  · simp [residualNat]
  · intro i
    simp [residualNat]
  · intro i
    simp [residualNat, show i ≠ i + 1 + 1 by omega]
  · intro i
    simp [residualNat]

private noncomputable def profileTest (r : ℕ) (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) : ℝ :=
  countTest r a L (fun i => C (h + i.val))

private lemma countTest_congr {r L : ℕ} {a : ℝ} {k k' : Counts (r + 2)}
    (he : ∀ i : Fin (r + 1), k i.succ = k' i.succ) :
    countTest r a L k = countTest r a L k' := by
  have ht := he (Fin.last r)
  rw [Fin.succ_last] at ht
  have hp (i : Fin r) : k i.succ.castSucc = k' i.succ.castSucc := by
    simpa only [Fin.succ_castSucc] using he i.castSucc
  simp only [countTest, ht, he, hp]

private lemma profile_congr {r L h : ℕ} {a : ℝ} {C C' : ℕ → ℕ}
    (he : ∀ i, h < i → C i = C' i) : profileTest r a L h C = profileTest r a L h C' := by
  apply countTest_congr
  intro i
  exact he _ (by simp)

private noncomputable def shallowPower (x : ℝ) (L k : ℕ) : ℝ :=
  if L + 1 < k then 0 else x ^ k

private lemma profile_base (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) :
    profileTest 0 a L h C = clippedPower (deepest a) L (C (h + 1)) := by
  rw [profileTest, countTest_two]
  rfl

-- At a shallow state the cutoff and weight factor from the higher-state test.
private lemma profile_step (r : ℕ) (a : ℝ) (L h : ℕ) (C : ℕ → ℕ) :
    profileTest (r + 1) a L h C =
      shallowPower (shallow a (upperBound r)) L (C (h + 1)) * profileTest r a L (h + 1) C := by
  have hidx (i : Fin r) : r - (i.val + 1) = r - 1 - i.val := by omega
  have hsum (i : ℕ) : h + (i + 1 + 1) = h + 1 + (i + 1) := by omega
  simp only [profileTest, countTest, Fin.exists_fin_succ (n := r + 1),
    Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, zero_add,
    Nat.add_sub_cancel, Nat.sub_zero, hsum, hidx, shallowPower]
  by_cases hb : L + 1 < C (h + 1)
  · simp [hb]
  by_cases hhi : C (h + 1 + (r + 1)) = 0 ∨
      ∃ i : Fin (r + 1), L + 1 < C (h + 1 + (i.val + 1))
  · simp only [hb, if_false, false_or, if_pos hhi, mul_zero] at *
  · simp only [hb, if_false, false_or, if_neg hhi]
    ring

private noncomputable def closedTest {L : ℕ} (a : ℝ) : (r : ℕ) → Closed L r → ℝ
  | 0, k => deepest a ^ (k.val + 1)
  | r + 1, c => shallow a (upperBound r) ^ (c.1.1.val + 2) * closedTest a r c.2

private lemma closed_profile {L r h : ℕ} (a : ℝ) (c : Closed L r) :
    profileTest r a L h (closedWord r h c).count = closedTest a r c := by
  induction r generalizing h with
  | zero =>
    have hk := (c : Fin (L + 1)).isLt
    have hcut : ¬ L + 1 < (c : Fin (L + 1)).val + 1 := by omega
    rw [profile_base]
    simp [closedWord, closedTest, clippedPower, hcut]
  | succ r ih =>
    change Split L × Closed L r at c
    let l := closedWord r (h + 1) c.2
    have hne : l.count (h + 1) = 0 := List.count_eq_zero.mpr
      (fun hi => Nat.lt_irrefl _ (closed_mem c.2 hi).1)
    have hk := c.1.1.isLt
    have hcut : ¬ L + 1 < c.1.1.val + 2 := by omega
    change profileTest (r + 1) a L h (wrap (h + 1) c.1 l).count = _
    rw [profile_step, wrap_count, if_pos rfl]
    have he : profileTest r a L (h + 1) (wrap (h + 1) c.1 l).count =
        profileTest r a L (h + 1) l.count := by
      apply profile_congr
      intro i hi
      rw [wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero]
    rw [he, ih]
    simp [closedTest, shallowPower, l, hne, hcut]

private def countBefore (l : List ℕ) (i : ℕ) : ℕ :=
  l.count i - if i = l.getLastD 0 then 1 else 0

private noncomputable def wordDiff (r : ℕ) (a : ℝ) (L h : ℕ) (l : List ℕ) : ℝ :=
  profileTest r a L h (countBefore l) - profileTest r a L h l.count

private lemma openPath_diff {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    testDiff r a L (openPath hn c) = wordDiff r a L 0 (openWord r 0 c) := by
  unfold testDiff wordDiff profileTest
  congr 1
  · apply countTest_congr
    intro i
    have hw := word_left (openPath hn c) i.succ
    simp only [openPath_word, padded, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (by simp : 0 ≠ i.succ.val), zero_add, openPath_end] at hw
    simp only [zero_add, countBefore]
    by_cases h : i.succ.val = (openWord r 0 c).getLastD 0
    · simp only [if_pos h] at ⊢
      simp only [if_pos h.symm] at hw
      omega
    · simp only [if_neg h, Nat.sub_zero] at ⊢
      simp only [if_neg (Ne.symm h), add_zero] at hw
      exact hw.symm
  · apply countTest_congr
    intro i
    have hw := word_right _ (openPath_start hn c) i.succ (by simp)
    simp only [openPath_word, padded, List.count_append, List.count_replicate, beq_iff_eq,
      if_neg (by simp : 0 ≠ i.succ.val), zero_add] at hw
    simpa only [zero_add] using hw.symm

private lemma wordDiff_base {L h : ℕ} (a : ℝ) (k : Open L 0) :
    wordDiff 0 a L h (openWord 0 h k) =
      clippedPower (deepest a) L k.val - clippedPower (deepest a) L (k.val + 1) := by
  simp [wordDiff, profile_base, openWord, countBefore, List.getLast?_replicate]

private lemma wordDiff_wrap {L r h : ℕ} (a : ℝ) (k : Split (L + 1)) (c : Closed L r) :
    wordDiff (r + 1) a L h (wrap (h + 1) k (closedWord r (h + 1) c)) =
      (shallowPower (shallow a (upperBound r)) L (k.1.val + 1) -
        shallowPower (shallow a (upperBound r)) L (k.1.val + 2)) * closedTest a r c := by
  let l := closedWord r (h + 1) c
  have hn : l.count (h + 1) = 0 :=
    List.count_eq_zero.mpr (fun hi => Nat.lt_irrefl _ (closed_mem c hi).1)
  have hc : (wrap (h + 1) k l).count (h + 1) = k.1.val + 2 := by
    rw [wrap_count, if_pos rfl, hn, zero_add]
  have hb : countBefore (wrap (h + 1) k l) (h + 1) = k.1.val + 1 := by
    rw [countBefore, wrap_end, hc, if_pos rfl]
    omega
  have hr : profileTest r a L (h + 1) (wrap (h + 1) k l).count =
      profileTest r a L (h + 1) l.count := by
    apply profile_congr
    intro i hi
    rw [wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero]
  have hl : profileTest r a L (h + 1) (countBefore (wrap (h + 1) k l)) =
      profileTest r a L (h + 1) l.count := by
    apply profile_congr
    intro i hi
    rw [countBefore, wrap_end, wrap_count, if_neg (by omega : h + 1 ≠ i), add_zero,
      if_neg (by omega : i ≠ h + 1), Nat.sub_zero]
  change wordDiff (r + 1) a L h (wrap (h + 1) k l) = _
  rw [wordDiff, profile_step, profile_step, hb, hc, hl, hr, closed_profile]
  ring

private lemma wordDiff_prepend {L r h : ℕ} (a : ℝ) (k : Fin (L + 1)) (c : Open L r) :
    wordDiff (r + 1) a L h (List.replicate (k.val + 1) (h + 1) ++ openWord r (h + 1) c) =
      shallow a (upperBound r) ^ (k.val + 1) * wordDiff r a L (h + 1) (openWord r (h + 1) c) := by
  let l := openWord r (h + 1) c
  let t := List.replicate (k.val + 1) (h + 1) ++ l
  have hn : l.count (h + 1) = 0 :=
    List.count_eq_zero.mpr (fun hi => Nat.lt_irrefl _ (open_mem c hi).1)
  have he : t.getLastD 0 = l.getLastD 0 := last_append (open_ne_nil c) 0
  have hh : h + 1 < l.getLastD 0 := (open_mem c (getLastD_mem (open_ne_nil c) 0)).1
  have hc : t.count (h + 1) = k.val + 1 := by
    simp [t, hn, List.count_append]
  have hb : countBefore t (h + 1) = k.val + 1 := by
    rw [countBefore, he, hc, if_neg (by omega : h + 1 ≠ l.getLastD 0), Nat.sub_zero]
  have hr (i : ℕ) (hi : h + 1 < i) : t.count i = l.count i := by
    simp [t, List.count_append, List.count_replicate, show h + 1 ≠ i by omega]
  have hl (i : ℕ) (hi : h + 1 < i) : countBefore t i = countBefore l i := by
    simp only [countBefore, he, hr i hi]
  have hcut : ¬ L + 1 < k.val + 1 := by have := k.isLt; omega
  change wordDiff (r + 1) a L h t = _
  rw [wordDiff, profile_step, profile_step, hb, hc, profile_congr hl, profile_congr hr]
  simp only [shallowPower, if_neg hcut, wordDiff]
  ring

private noncomputable def closedTerm {L : ℕ} (a : ℝ) (r : ℕ) (c : Closed L r) : ℝ :=
  closedWeight a a (1 - a) r c * closedTest a r c ^ 2

private noncomputable def singleTerm (s x : ℝ) (k : ℕ) : ℝ := s ^ k * (x ^ (k + 1)) ^ 2

private noncomputable def doubleTerm (s x : ℝ) (k : ℕ) : ℝ := s ^ k * (x ^ (k + 2)) ^ 2

private noncomputable def endTerm (s x : ℝ) (L k : ℕ) : ℝ :=
  s ^ k * (shallowPower x L (k + 1) - shallowPower x L (k + 2)) ^ 2

-- The recursion follows the two possible placements of the endpoint.
private noncomputable def shapeEnergy {L : ℕ} (a : ℝ) : (r : ℕ) → Open L r → ℝ
  | 0, k => a * (1 - a) ^ k.val *
      (clippedPower (deepest a) L k.val - clippedPower (deepest a) L (k.val + 1)) ^ 2
  | r + 1, Sum.inl c =>
    a * endTerm (1 - a) (shallow a (upperBound r)) L c.1.1.val * closedTerm a r c.2
  | r + 1, Sum.inr c =>
    a * singleTerm (1 - a) (shallow a (upperBound r)) c.1.val * shapeEnergy a r c.2

private lemma shapeEnergy_eq {L r h : ℕ} (a : ℝ) (c : Open L r) :
    openWeight a a (1 - a) r c * wordDiff r a L h (openWord r h c) ^ 2 =
      shapeEnergy a r c := by
  induction r generalizing h with
  | zero => rw [wordDiff_base]; rfl
  | succ r ih =>
    change (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r) at c
    cases c with
    | inl c =>
      simp only [openWeight, openWord, wordDiff_wrap, shapeEnergy, endTerm, closedTerm, mul_pow]
      ring
    | inr c =>
      simp only [openWeight, openWord, wordDiff_prepend, shapeEnergy, singleTerm, mul_pow]
      rw [← ih (h := h + 1) c.2]
      ring

private lemma openPath_term {L r n : ℕ} (hn : (r + 1) * (L + 1) < n) (c : Open L r) (a : ℝ) :
    rootedTerm r a L (openPath hn c) = shapeEnergy a r c := by
  have he : openPath hn c (Fin.last n) ≠ 0 := by
    intro hz
    have hh := (open_mem (h := 0) c (getLastD_mem (open_ne_nil c) 0)).1
    rw [← openPath_end hn c, hz, Fin.val_zero] at hh
    exact (Nat.lt_irrefl 0 hh)
  rw [rootedTerm, if_pos ⟨openPath_start hn c, he⟩, coefficient, if_pos (openPath_degree hn c),
    openPath_residual, openPath_diff, shapeEnergy_eq]

private lemma split_sum (K : ℕ) (f : ℕ → ℝ) :
    (∑ k : Split K, f k.1.val) = ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * f k := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) * f k) K

private lemma power_term (s x : ℝ) (k v : ℕ) :
    s ^ k * (x ^ (k + v)) ^ 2 = x ^ (2 * v) * (s * x ^ 2) ^ k := by
  rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [Nat.mul_comm k 2, Nat.mul_comm v 2]
  ring

private lemma single_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Fin (L + 1), singleTerm s x k.val) = oneBlock s x L := by
  simp only [singleTerm, power_term, Nat.mul_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
    oneBlock, geom]

private lemma double_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Split L, doubleTerm s x k.1.val) = twoBlocks s x L := by
  rw [split_sum, twoBlocks, geomLinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [doubleTerm, power_term]
  change ((k : ℝ) + 1) * (x ^ 4 * (s * x ^ 2) ^ k) = _
  ring

private lemma end_sum (s x : ℝ) (L : ℕ) :
    (∑ k : Split (L + 1), endTerm s x L k.1.val) = shallowEdge s x L := by
  simp only [split_sum, Finset.sum_range_succ _ L]
  have hmid (k : ℕ) (hk : k ∈ Finset.range L) :
      ((k : ℝ) + 1) * endTerm s x L k =
        ((x - 1) ^ 2 * x ^ 2) * (((k : ℝ) + 1) * (s * x ^ 2) ^ k) := by
    have hk' := Finset.mem_range.mp hk
    have h₁ : ¬ L + 1 < k + 1 := by omega
    have h₂ : ¬ L + 1 < k + 2 := by omega
    rw [endTerm, shallowPower, shallowPower, if_neg h₁, if_neg h₂]
    rw [show x ^ (k + 1) - x ^ (k + 2) = x ^ (k + 1) * (1 - x) by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ x (k + 1)]; ring]
    rw [mul_pow, ← mul_assoc (s ^ k), power_term]
    simp only [Nat.mul_one]
    ring
  have hlast : endTerm s x L L = x ^ 2 * (s * x ^ 2) ^ L := by
    simp only [endTerm, shallowPower, lt_irrefl, if_false,
      show L + 1 < L + 2 by omega, if_true, sub_zero, power_term, Nat.mul_one]
  rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum, hlast, shallowEdge, geomLinear]
  ring

private lemma closedTerm_sum (a : ℝ) (L r : ℕ) :
    (∑ c : Closed L r, closedTerm a r c) = excursionMass a L r := by
  induction r with
  | zero =>
    change (∑ k : Fin (L + 1), closedTerm a 0 k) = _
    have ht (k : Fin (L + 1)) : closedTerm a 0 k =
        a ^ 2 * singleTerm (1 - a) (deepest a) k.val := by
      simp only [closedTerm, closedWeight, closedTest, singleTerm]
      ring
    simp_rw [ht, ← Finset.mul_sum, single_sum, excursionMass]
  | succ r ih =>
    change (∑ c : Split L × Closed L r, closedTerm a (r + 1) c) = _
    have ht (c : Split L × Closed L r) : closedTerm a (r + 1) c =
        (a ^ 2 * doubleTerm (1 - a) (shallow a (upperBound r)) c.1.1.val) *
          closedTerm a r c.2 := by
      simp only [closedTerm, closedWeight, closedTest, doubleTerm, mul_pow]
      ring
    simp_rw [ht, Fintype.sum_prod_type, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, ← Finset.mul_sum, double_sum, excursionMass]

private lemma low_end {L r n : ℕ} (hn : ((r + 1) + 1) * (L + 1) < n)
    (c : Split (L + 1) × Closed L r) :
    openPath hn (Sum.inl c) (Fin.last n) = 1 := by
  apply Fin.ext
  rw [openPath_end]
  exact wrap_end _ _ _ _

private lemma high_end {L r n : ℕ} (hn : ((r + 1) + 1) * (L + 1) < n)
    (c : Fin (L + 1) × Open L r) :
    openPath hn (Sum.inr c) (Fin.last n) ≠ 1 := by
  have hh : 1 < (openPath hn (Sum.inr c) (Fin.last n)).val := by
    rw [openPath_end, openWord, last_append (open_ne_nil c.2)]
    exact (open_mem c.2 (getLastD_mem (open_ne_nil c.2) 0)).1
  intro hz
  rw [hz] at hh
  exact Nat.lt_irrefl 1 hh

private lemma low_energy_count (r : ℕ) (a : ℝ) (L n : ℕ)
    (hn : (r + 2) * (L + 1) < n) :
    lowEndEnergy r a L n =
      a * shallowEdge (1 - a) (shallow a (upperBound r)) L * excursionMass a L r := by
  unfold lowEndEnergy
  rw [sum_openPath hn]
  change (∑ c : (Split (L + 1) × Closed L r) ⊕ (Fin (L + 1) × Open L r), _) = _
  simp only [Fintype.sum_sum_type, low_end, high_end, if_true, if_false, Finset.sum_const_zero,
    add_zero, openPath_term, shapeEnergy]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, closedTerm_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, end_sum]

theorem h1 : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1
  intro r a L n _ _ hn
  change lowEndEnergy r a L n = _
  -- Expose the linear geometric sums in the two remaining comparisons.
  convert (low_energy_count r a L n hn) using 3
  · let x := shallow a (upperBound r)
    let q := (1 - a) * x ^ 2
    unfold shallowEdge geomLinear
    change (x - 1) ^ 2 * x ^ 2 * (∑ k ∈ Finset.range L, _) + _ * x ^ 2 * q ^ L = _
    rfl
  · clear hn
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [excursionMass]
      change a ^ 2 * _ * _ = _
      rw [ih]
      unfold twoBlocks geomLinear
      let x := shallow a (upperBound r)
      let q := (1 - a) * x ^ 2
      change a ^ 2 * (x ^ 4 * (∑ k ∈ Finset.range L, _)) * excursionMass a L r = _
      rfl

end KUpNest

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1 := KUpNest.h1

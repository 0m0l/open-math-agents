import OMAReductions.R_oeis_a073008_R1
import Mathlib

/-!
# Planar Beardwood-Halton-Hammersley theorem for expected Euclidean TSP tour length

Proves `OMA.R_oeis_a073008_R1.H1`: there exists `β : ℝ` such that
`expectedLength n / Real.sqrt (n + 1 : ℝ) → β` as `n → ∞`.

Proof outline:
1. Elementary Euclidean TSP bounds via list tours: monotonicity under vertex deletion,
   tour merging, the strip heuristic `optCycle k q ≤ 4 * √k + 4`, and lexicographic
   `m × m` grid stitching with connector overhead `≤ 5 * m + 2`.
2. Measure-theoretic decomposition of the product uniform measure on `[0, 1]^2` across
   all `m × m` cell assignments `α : Fin N → Fin (m * m)`, yielding the subadditive
   expectation inequality `f N ≤ (1 / m) * ∑ c, avg_α (f (count α c)) + (5 * m + 2)`.
3. Elementary variance calculation for `count α c` on `Fin N → Fin (m * m)` and two
   applications of Cauchy-Schwarz, giving for `r ≥ 1` and `N ≥ 9 * r ^ 3`:
   `f N / √N ≤ f r / √r + 8 / √(√r) + 14 / √r`.
4. Monotone-tail-infimum limit argument establishing convergence of `f (n + 1) / √(n + 1)`.
-/

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace OMA.P_oeis_a073008_R1_H1

open OMA.S_oeis_a073008

/-! ## Section 1: Euclidean distance and optimal cycle basics -/

private noncomputable def dist2 (a b : Point) : ℝ :=
  Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

private lemma dist2_nonneg (a b : Point) : 0 ≤ dist2 a b :=
  Real.sqrt_nonneg _

private lemma dist2_self (a : Point) : dist2 a a = 0 := by
  simp [dist2]

private lemma dist2_symm (a b : Point) : dist2 a b = dist2 b a := by
  unfold dist2
  congr 1
  ring

private lemma dist2_triangle (a b c : Point) : dist2 a c ≤ dist2 a b + dist2 b c := by
  unfold dist2
  set u1 := a.1 - b.1
  set u2 := a.2 - b.2
  set v1 := b.1 - c.1
  set v2 := b.2 - c.2
  have h1 : a.1 - c.1 = u1 + v1 := by ring
  have h2 : a.2 - c.2 = u2 + v2 := by ring
  rw [h1, h2]
  have hcs : u1 * v1 + u2 * v2 ≤ Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2) := by
    by_cases hneg : u1 * v1 + u2 * v2 ≤ 0
    · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · push Not at hneg
      have hsq : (u1 * v1 + u2 * v2) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
        nlinarith [sq_nonneg (u1 * v2 - u2 * v1)]
      have hmul : Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2) =
          Real.sqrt ((u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2)) :=
        (Real.sqrt_mul (by positivity : 0 ≤ u1 ^ 2 + u2 ^ 2) (v1 ^ 2 + v2 ^ 2)).symm
      rw [hmul, Real.le_sqrt hneg.le (by positivity)]
      exact hsq
  have hrhs_nn : 0 ≤ Real.sqrt (u1 ^ 2 + u2 ^ 2) + Real.sqrt (v1 ^ 2 + v2 ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hu : Real.sqrt (u1 ^ 2 + u2 ^ 2) ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt (by positivity)
  have hv : Real.sqrt (v1 ^ 2 + v2 ^ 2) ^ 2 = v1 ^ 2 + v2 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma dist2_le_l1 (a b : Point) : dist2 a b ≤ |a.1 - b.1| + |a.2 - b.2| := by
  unfold dist2
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  have h1 : |a.1 - b.1| ^ 2 = (a.1 - b.1) ^ 2 := sq_abs _
  have h2 : |a.2 - b.2| ^ 2 = (a.2 - b.2) ^ 2 := sq_abs _
  nlinarith [mul_nonneg (abs_nonneg (a.1 - b.1)) (abs_nonneg (a.2 - b.2))]

private def unitSquare : Set Point :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma dist2_le_sqrt2 {a b : Point} (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) :
    dist2 a b ≤ Real.sqrt 2 := by
  unfold dist2
  apply Real.sqrt_le_sqrt
  have h1 : (a.1 - b.1) ^ 2 ≤ 1 := by
    have : -1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 1 := by
      rcases ha with ⟨⟨ha1, ha2⟩, _⟩
      rcases hb with ⟨⟨hb1, hb2⟩, _⟩
      constructor <;> linarith
    nlinarith
  have h2 : (a.2 - b.2) ^ 2 ≤ 1 := by
    have : -1 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 1 := by
      rcases ha with ⟨_, ⟨ha1, ha2⟩⟩
      rcases hb with ⟨_, ⟨hb1, hb2⟩⟩
      constructor <;> linarith
    nlinarith
  linarith

private lemma dist2_le_two {a b : Point} (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) :
    dist2 a b ≤ 2 := by
  refine (dist2_le_sqrt2 ha hb).trans ?_
  rw [Real.sqrt_le_iff]
  norm_num

private lemma dist2_affine (x0 y0 r : ℝ) (hr : 0 ≤ r) (a b : Point) :
    dist2 (x0 + r * a.1, y0 + r * a.2) (x0 + r * b.1, y0 + r * b.2) = r * dist2 a b := by
  unfold dist2
  have h : (x0 + r * a.1 - (x0 + r * b.1)) ^ 2 + (y0 + r * a.2 - (y0 + r * b.2)) ^ 2 =
      r ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private lemma continuous_dist2 : Continuous (fun q : Point × Point => dist2 q.1 q.2) := by
  unfold dist2
  fun_prop

private lemma tourLength_eq_sum_dist2 {n : ℕ} (p : Fin (n + 1) → Point)
    (order : Equiv.Perm (Fin (n + 1))) :
    tourLength p order = ∑ i : Fin (n + 1), dist2 (p (order i)) (p (order (i + 1))) := rfl

private lemma tourLength_nonneg {n : ℕ} (p : Fin (n + 1) → Point)
    (order : Equiv.Perm (Fin (n + 1))) : 0 ≤ tourLength p order :=
  Finset.sum_nonneg fun _ _ => dist2_nonneg _ _

private lemma continuous_tourLength {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) :
    Continuous (fun p : Fin (n + 1) → Point => tourLength p order) := by
  unfold tourLength
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous (fun p : Fin (n + 1) → Point => p (order i)) := continuous_apply _
  have h2 : Continuous (fun p : Fin (n + 1) → Point => p (order (i + 1))) := continuous_apply _
  exact continuous_dist2.comp (h1.prodMk h2)

private noncomputable def optCycle : (k : ℕ) → (Fin k → Point) → ℝ
  | 0, _ => 0
  | n + 1, p => ⨅ order : Equiv.Perm (Fin (n + 1)), tourLength p order

private lemma optCycle_nonneg (k : ℕ) (p : Fin k → Point) : 0 ≤ optCycle k p := by
  cases k with
  | zero => exact le_rfl
  | succ n => exact Real.iInf_nonneg fun order => tourLength_nonneg p order

private lemma optCycle_zero (p : Fin 0 → Point) : optCycle 0 p = 0 := rfl

private lemma optCycle_one (p : Fin 1 → Point) : optCycle 1 p = 0 := by
  change (⨅ order : Equiv.Perm (Fin 1), tourLength p order) = 0
  have h0 : ∀ order : Equiv.Perm (Fin 1), tourLength p order = 0 := by
    intro order
    rw [tourLength_eq_sum_dist2]
    simp [dist2_self]
  simp [h0]

private lemma optCycle_le_tourLength {n : ℕ} (p : Fin (n + 1) → Point)
    (order : Equiv.Perm (Fin (n + 1))) :
    optCycle (n + 1) p ≤ tourLength p order :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) order

private lemma exists_optCycle_eq {n : ℕ} (p : Fin (n + 1) → Point) :
    ∃ order : Equiv.Perm (Fin (n + 1)), optCycle (n + 1) p = tourLength p order := by
  obtain ⟨order, _, hmin⟩ := Finset.univ.exists_min_image (fun σ => tourLength p σ)
    Finset.univ_nonempty
  refine ⟨order, le_antisymm (optCycle_le_tourLength p order) ?_⟩
  exact le_ciInf fun σ => hmin σ (Finset.mem_univ σ)

private lemma optCycle_eq_finset_inf' {n : ℕ} (p : Fin (n + 1) → Point) :
    optCycle (n + 1) p =
      (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).inf' Finset.univ_nonempty
        (fun order => tourLength p order) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun order _ => optCycle_le_tourLength p order
  · refine le_ciInf fun order => Finset.inf'_le _ (Finset.mem_univ order)

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => s.inf' hs (fun b => f b x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun b => f b x)) =
          (fun x => min (f a x) (t.inf' ht (fun b => f b x))) := by
        funext x
        exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb => hf b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun x => (insert a (∅ : Finset β)).inf' hs (fun b => f b x)) = f a := by
        funext x
        exact @Finset.inf'_singleton ℝ β _ (fun b => f b x) a
      rw [heq]
      exact hf a (Finset.mem_singleton_self a)

private lemma continuous_optCycle (k : ℕ) : Continuous (optCycle k) := by
  cases k with
  | zero => exact continuous_const
  | succ n =>
    have heq : optCycle (n + 1) =
        fun p => (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).inf' Finset.univ_nonempty
          (fun order => tourLength p order) := by
      funext p
      exact optCycle_eq_finset_inf' p
    rw [heq]
    exact continuous_finset_inf' _ _ _ fun order _ => continuous_tourLength order

private lemma optCycle_comp_equiv {k : ℕ} (p : Fin k → Point) (e : Fin k ≃ Fin k) :
    optCycle k (p ∘ e) = optCycle k p := by
  cases k with
  | zero => rfl
  | succ n =>
    apply le_antisymm
    · obtain ⟨order, hord⟩ := exists_optCycle_eq p
      rw [hord]
      have hlen : tourLength (p ∘ e) (order.trans e.symm) = tourLength p order := by
        simp [tourLength_eq_sum_dist2]
      rw [← hlen]
      exact optCycle_le_tourLength (p ∘ e) (order.trans e.symm)
    · obtain ⟨order, hord⟩ := exists_optCycle_eq (p ∘ e)
      rw [hord]
      have hlen : tourLength p (order.trans e) = tourLength (p ∘ e) order := by
        simp [tourLength_eq_sum_dist2]
      rw [← hlen]
      exact optCycle_le_tourLength p (order.trans e)

private lemma optCycle_affine {k : ℕ} (x0 y0 r : ℝ) (hr : 0 ≤ r) (p : Fin k → Point) :
    optCycle k (fun i => (x0 + r * (p i).1, y0 + r * (p i).2)) = r * optCycle k p := by
  cases k with
  | zero => simp [optCycle]
  | succ n =>
    let q : Fin (n + 1) → Point := fun i => (x0 + r * (p i).1, y0 + r * (p i).2)
    have htour : ∀ order : Equiv.Perm (Fin (n + 1)), tourLength q order = r * tourLength p order := by
      intro order
      simp only [tourLength_eq_sum_dist2, q, dist2_affine x0 y0 r hr, Finset.mul_sum]
    apply le_antisymm
    · obtain ⟨order, hord⟩ := exists_optCycle_eq p
      rw [hord, ← htour order]
      exact optCycle_le_tourLength q order
    · obtain ⟨order, hord⟩ := exists_optCycle_eq q
      rw [hord, htour order]
      exact mul_le_mul_of_nonneg_left (optCycle_le_tourLength p order) hr

/-! ## Section 2: List tours (`pathLen` and `cycleLen`), monotonicity, and merging -/

private noncomputable def pathLen : List Point → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => dist2 a b + pathLen (b :: rest)

private noncomputable def cycleLen : List Point → ℝ
  | [] => 0
  | a :: bs => pathLen (a :: bs) + dist2 ((a :: bs).getLast (List.cons_ne_nil a bs)) a

private lemma pathLen_nonneg : ∀ L : List Point, 0 ≤ pathLen L
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => add_nonneg (dist2_nonneg a b) (pathLen_nonneg (b :: rest))

private lemma cycleLen_nonneg : ∀ L : List Point, 0 ≤ cycleLen L
  | [] => le_rfl
  | a :: bs => add_nonneg (pathLen_nonneg (a :: bs)) (dist2_nonneg _ a)

private lemma pathLen_le_cycleLen : ∀ L : List Point, pathLen L ≤ cycleLen L
  | [] => le_rfl
  | a :: _bs => le_add_of_nonneg_right (dist2_nonneg _ a)

private lemma cycleLen_eq_pathLen_add : ∀ (L : List Point) (hL : L ≠ []),
    cycleLen L = pathLen L + dist2 (L.getLast hL) (L.head hL)
  | [], hL => absurd rfl hL
  | _a :: _bs, _ => rfl

private lemma pathLen_append : ∀ (L1 L2 : List Point) (h1 : L1 ≠ []) (h2 : L2 ≠ []),
    pathLen (L1 ++ L2) = pathLen L1 + dist2 (L1.getLast h1) (L2.head h2) + pathLen L2
  | [], _, h1, _ => absurd rfl h1
  | [a], b :: bs, _, _ => by simp [pathLen]
  | a :: b :: rest, L2, _, h2 => by
    have hbr : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := pathLen_append (b :: rest) L2 hbr h2
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) =
        (b :: rest).getLast hbr := by
      simp [List.getLast_cons hbr]
    rw [List.cons_append] at ih
    simp only [List.cons_append, pathLen, hlast]
    linarith

private lemma pathLen_ofFn {n : ℕ} (f : Fin (n + 1) → Point) :
    pathLen (List.ofFn f) = ∑ i : Fin n, dist2 (f i.castSucc) (f i.succ) := by
  induction n with
  | zero =>
    simp [List.ofFn_succ, pathLen]
  | succ m ih =>
    have h1 : List.ofFn f = f 0 :: List.ofFn (fun i : Fin (m + 1) => f i.succ) := List.ofFn_succ
    have h2 : List.ofFn (fun i : Fin (m + 1) => f i.succ) =
        f 1 :: List.ofFn (fun i : Fin m => f i.succ.succ) := List.ofFn_succ
    rw [h1]
    conv_lhs => rw [h2]
    simp only [pathLen, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    rw [← h2]
    congr 1
    exact ih (fun i => f i.succ)

private lemma cycleLen_ofFn_eq_tourLength {n : ℕ} (p : Fin (n + 1) → Point)
    (order : Equiv.Perm (Fin (n + 1))) :
    cycleLen (List.ofFn fun i : Fin (n + 1) => p (order i)) = tourLength p order := by
  let f : Fin (n + 1) → Point := fun i => p (order i)
  have hne : List.ofFn f ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  have hhead : (List.ofFn f).head hne = f 0 := by
    rw [List.head_eq_getElem_zero]; simp
  have hlast : (List.ofFn f).getLast hne = f (Fin.last n) := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    rfl
  rw [cycleLen_eq_pathLen_add _ hne, hlast, hhead, pathLen_ofFn, tourLength_eq_sum_dist2,
    Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hstep : i.castSucc + 1 = i.succ := by
      ext
      simp
    simp [f, hstep]
  · have hwrap : Fin.last n + 1 = (0 : Fin (n + 1)) := by
      ext
      simp [Fin.val_add, Fin.last]
    simp [f, hwrap]

private lemma optCycle_le_cycleLen_of_nodup {n : ℕ} (p : Fin (n + 1) → Point)
    (L : List (Fin (n + 1))) (hnd : L.Nodup) (hlen : L.length = n + 1) :
    optCycle (n + 1) p ≤ cycleLen (L.map p) := by
  let fn : Fin (n + 1) → Fin (n + 1) := fun i => L[i.val]'(by omega)
  have hinj : Function.Injective fn := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext this
  let order : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)
  have hmap : L.map p = List.ofFn (fun i : Fin (n + 1) => p (order i)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn, order, Equiv.ofBijective_apply, fn]
  rw [hmap, cycleLen_ofFn_eq_tourLength]
  exact optCycle_le_tourLength p order

private lemma cycleLen_drop_one (L1 : List Point) (x : Point) (L2 : List Point) :
    cycleLen (L1 ++ L2) ≤ cycleLen (L1 ++ x :: L2) := by
  cases L1 with
  | nil =>
    cases L2 with
    | nil => simp [cycleLen, pathLen, dist2_self]
    | cons a bs =>
      have hab : a :: bs ≠ [] := List.cons_ne_nil a bs
      have hlast : (x :: a :: bs).getLast (List.cons_ne_nil x (a :: bs)) =
          (a :: bs).getLast hab := by
        simp [List.getLast_cons hab]
      simp only [List.nil_append, cycleLen, pathLen, hlast]
      linarith [dist2_triangle ((a :: bs).getLast hab) x a]
  | cons a bs =>
    cases L2 with
    | nil =>
      have hab : a :: bs ≠ [] := List.cons_ne_nil a bs
      have hlast : (a :: (bs ++ [x])).getLast (List.cons_ne_nil a (bs ++ [x])) = x := by
        simp
      have hp := pathLen_append (a :: bs) [x] hab (List.cons_ne_nil x [])
      rw [List.cons_append] at hp
      simp only [pathLen, List.head_cons, add_zero] at hp
      simp only [List.append_nil, List.cons_append, cycleLen, hlast, hp]
      linarith [dist2_triangle ((a :: bs).getLast hab) x a]
    | cons c ds =>
      have hab : a :: bs ≠ [] := List.cons_ne_nil a bs
      have hcd : c :: ds ≠ [] := List.cons_ne_nil c ds
      have hxcd : x :: c :: ds ≠ [] := List.cons_ne_nil x (c :: ds)
      have hp1 : pathLen (a :: (bs ++ c :: ds)) =
          pathLen (a :: bs) + dist2 ((a :: bs).getLast hab) c + pathLen (c :: ds) := by
        simpa [List.cons_append] using pathLen_append (a :: bs) (c :: ds) hab hcd
      have hp2 : pathLen (a :: (bs ++ x :: c :: ds)) =
          pathLen (a :: bs) + dist2 ((a :: bs).getLast hab) x + (dist2 x c + pathLen (c :: ds)) := by
        simpa [List.cons_append, pathLen] using pathLen_append (a :: bs) (x :: c :: ds) hab hxcd
      have hlast1 : (a :: (bs ++ c :: ds)).getLast (List.cons_ne_nil a _) = (c :: ds).getLast hcd := by
        simp
      have hlast2 : (a :: (bs ++ x :: c :: ds)).getLast (List.cons_ne_nil a _) = (c :: ds).getLast hcd := by
        simp
      simp only [List.cons_append, cycleLen, hlast1, hlast2, hp1, hp2]
      linarith [dist2_triangle ((a :: bs).getLast hab) x c]

private lemma cycleLen_sublist_prefix_le :
    ∀ {A B : List Point}, A.Sublist B → ∀ L0 : List Point, cycleLen (L0 ++ A) ≤ cycleLen (L0 ++ B)
  | _, _, List.Sublist.slnil, _ => le_rfl
  | _, _, List.Sublist.cons x h, L0 =>
    (cycleLen_sublist_prefix_le h L0).trans (cycleLen_drop_one L0 x _)
  | _, _, List.Sublist.cons_cons x h, L0 => by
    simpa [List.append_assoc] using cycleLen_sublist_prefix_le h (L0 ++ [x])

private lemma cycleLen_sublist_le {A B : List Point} (h : A.Sublist B) :
    cycleLen A ≤ cycleLen B := by
  simpa using cycleLen_sublist_prefix_le h []

private lemma optCycle_mono_emb {m k : ℕ} (p : Fin k → Point) (ι : Fin m ↪ Fin k) :
    optCycle m (p ∘ ι) ≤ optCycle k p := by
  classical
  cases m with
  | zero => exact optCycle_nonneg k p
  | succ m' =>
    have hk : 1 ≤ k := by
      have : 0 < k := (ι 0).pos
      omega
    cases k with
    | zero => omega
    | succ k' =>
      obtain ⟨order, hord⟩ := exists_optCycle_eq p
      rw [hord, ← cycleLen_ofFn_eq_tourLength p order]
      let L : List (Fin (k' + 1)) := List.ofFn order
      have hL_nd : L.Nodup := by
        rw [List.nodup_ofFn]
        exact order.injective
      let img : Finset (Fin (k' + 1)) := Finset.univ.image ι
      let Lf : List (Fin (k' + 1)) := L.filter (fun x => decide (x ∈ img))
      have hsub : Lf.Sublist L := List.filter_sublist
      have hLf_nd : Lf.Nodup := hL_nd.filter _
      have hLf_mem : ∀ x, x ∈ Lf ↔ x ∈ img := by
        intro x
        simp only [Lf, L, List.mem_filter, List.mem_ofFn, decide_eq_true_eq, and_iff_right_iff_imp]
        intro _
        exact ⟨order.symm x, by simp⟩
      have hLf_len : Lf.length = m' + 1 := by
        have h1 : Lf.toFinset.card = Lf.length := List.toFinset_card_of_nodup hLf_nd
        have h2 : Lf.toFinset = img := by
          ext x
          simp [hLf_mem]
        have h3 : img.card = m' + 1 := by
          rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
        rw [← h1, h2, h3]
      -- Pull Lf back to List (Fin (m' + 1)) along ι
      let pre : Fin (k' + 1) → Fin (m' + 1) := fun x =>
        if hx : x ∈ img then Classical.choose (Finset.mem_image.mp hx) else 0
      have hpre_eq : ∀ x ∈ Lf, ι (pre x) = x := by
        intro x hx
        have hxi : x ∈ img := (hLf_mem x).mp hx
        simp only [pre, dif_pos hxi]
        exact (Classical.choose_spec (Finset.mem_image.mp hxi)).2
      let Lm : List (Fin (m' + 1)) := Lf.map pre
      have hLm_len : Lm.length = m' + 1 := by simp [Lm, hLf_len]
      have hLm_nd : Lm.Nodup := by
        rw [List.nodup_map_iff_inj_on hLf_nd]
        intro x hx y hy hxy
        rw [← hpre_eq x hx, ← hpre_eq y hy, hxy]
      have hmap_eq : Lm.map (p ∘ ι) = Lf.map p := by
        simp only [Lm, List.map_map]
        refine List.map_congr_left fun x hx => ?_
        simp [Function.comp, hpre_eq x hx]
      have hL_map : L.map p = List.ofFn (fun i : Fin (k' + 1) => p (order i)) := by
        simp only [L, List.map_ofFn]
        rfl
      calc optCycle (m' + 1) (p ∘ ι)
          ≤ cycleLen (Lm.map (p ∘ ι)) := optCycle_le_cycleLen_of_nodup (p ∘ ι) Lm hLm_nd hLm_len
        _ = cycleLen (Lf.map p) := by rw [hmap_eq]
        _ ≤ cycleLen (L.map p) := cycleLen_sublist_le (hsub.map p)
        _ = cycleLen (List.ofFn fun i : Fin (k' + 1) => p (order i)) := by rw [hL_map]

private lemma cycleLen_append_le {L1 L2 : List Point}
    (h1 : ∀ x ∈ L1, x ∈ unitSquare) (h2 : ∀ x ∈ L2, x ∈ unitSquare) :
    cycleLen (L1 ++ L2) ≤ cycleLen L1 + cycleLen L2 + 2 * Real.sqrt 2 := by
  cases L1 with
  | nil =>
    simp only [List.nil_append, cycleLen, zero_add]
    linarith [Real.sqrt_nonneg 2]
  | cons a bs =>
    cases L2 with
    | nil =>
      simp only [List.append_nil, cycleLen, add_zero]
      linarith [Real.sqrt_nonneg 2]
    | cons c ds =>
      have hab : a :: bs ≠ [] := List.cons_ne_nil a bs
      have hcd : c :: ds ≠ [] := List.cons_ne_nil c ds
      have hp : pathLen (a :: (bs ++ c :: ds)) =
          pathLen (a :: bs) + dist2 ((a :: bs).getLast hab) c + pathLen (c :: ds) := by
        simpa [List.cons_append] using pathLen_append (a :: bs) (c :: ds) hab hcd
      have hlast : (a :: (bs ++ c :: ds)).getLast (List.cons_ne_nil a _) = (c :: ds).getLast hcd := by
        simp
      have hd1 : dist2 ((a :: bs).getLast hab) c ≤ Real.sqrt 2 :=
        dist2_le_sqrt2 (h1 _ (List.getLast_mem hab)) (h2 c List.mem_cons_self)
      have hd2 : dist2 ((c :: ds).getLast hcd) a ≤ Real.sqrt 2 :=
        dist2_le_sqrt2 (h2 _ (List.getLast_mem hcd)) (h1 a List.mem_cons_self)
      have hnn1 : 0 ≤ dist2 ((a :: bs).getLast hab) a := dist2_nonneg _ _
      have hnn2 : 0 ≤ dist2 ((c :: ds).getLast hcd) c := dist2_nonneg _ _
      simp only [List.cons_append, cycleLen, hlast, hp]
      linarith

private lemma optCycle_add_le {a b : ℕ} (p : Fin (a + b) → Point)
    (hp : ∀ i, p i ∈ unitSquare) :
    optCycle (a + b) p ≤
      optCycle a (p ∘ Fin.castAdd b) + optCycle b (p ∘ Fin.natAdd a) + 2 * Real.sqrt 2 := by
  cases a with
  | zero =>
    simp only [optCycle_zero, zero_add]
    have hzero : optCycle (0 + b) p = optCycle b (p ∘ Fin.natAdd 0) := by
      have h1 : ∀ (k : ℕ) (hk : k = b) (q : Fin k → Point),
          optCycle k q = optCycle b (fun i => q (i.cast hk.symm)) := by
        intro k hk q; subst hk; rfl
      rw [h1 (0 + b) (Nat.zero_add b) p]
      congr 1; funext i; congr 1; ext; simp
    rw [hzero]
    linarith [Real.sqrt_nonneg 2]
  | succ a' =>
    cases b with
    | zero =>
      simp only [Nat.add_zero, optCycle_zero, add_zero]
      have heq : p ∘ Fin.castAdd 0 = p := by funext i; rfl
      rw [heq]
      linarith [Real.sqrt_nonneg 2]
    | succ b' =>
      obtain ⟨σ1, hσ1⟩ := exists_optCycle_eq (p ∘ Fin.castAdd (b' + 1))
      obtain ⟨σ2, hσ2⟩ := exists_optCycle_eq (p ∘ Fin.natAdd (a' + 1))
      let L1 : List (Fin (a' + 1 + (b' + 1))) :=
        (List.ofFn σ1).map (Fin.castAdd (b' + 1))
      let L2 : List (Fin (a' + 1 + (b' + 1))) :=
        (List.ofFn σ2).map (Fin.natAdd (a' + 1))
      have hL1_nd : L1.Nodup :=
        (List.nodup_ofFn.mpr σ1.injective).map (Fin.castAdd_injective _ _)
      have hL2_nd : L2.Nodup :=
        (List.nodup_ofFn.mpr σ2.injective).map (Fin.natAdd_injective _ _)
      have hdisj : L1.Disjoint L2 := by
        intro x hx1 hx2
        rw [List.mem_map] at hx1 hx2
        rcases hx1 with ⟨i, _, rfl⟩
        rcases hx2 with ⟨j, _, hj⟩
        have hval := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      have hnd : (L1 ++ L2).Nodup :=
        List.nodup_append.mpr ⟨hL1_nd, hL2_nd, fun x hx1 y hx2 hxy => hdisj hx1 (hxy ▸ hx2)⟩
      have hlen : (L1 ++ L2).length = a' + 1 + (b' + 1) := by
        simp [L1, L2]; omega
      have hmap1 : L1.map p = List.ofFn (fun i : Fin (a' + 1) => (p ∘ Fin.castAdd (b' + 1)) (σ1 i)) := by
        simp only [L1, List.map_ofFn]; rfl
      have hmap2 : L2.map p = List.ofFn (fun i : Fin (b' + 1) => (p ∘ Fin.natAdd (a' + 1)) (σ2 i)) := by
        simp only [L2, List.map_ofFn]; rfl
      have hmem1 : ∀ x ∈ L1.map p, x ∈ unitSquare := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hp i
      have hmem2 : ∀ x ∈ L2.map p, x ∈ unitSquare := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hp i
      have hopt : optCycle (a' + 1 + (b' + 1)) p ≤ cycleLen ((L1 ++ L2).map p) := by
        have hnn : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
        -- cast via Equiv to match succ form
        have heq_idx : a' + 1 + (b' + 1) = (a' + 1 + b') + 1 := rfl
        exact optCycle_le_cycleLen_of_nodup p (L1 ++ L2) hnd hlen
      calc optCycle (a' + 1 + (b' + 1)) p
          ≤ cycleLen (L1.map p ++ L2.map p) := by simpa [List.map_append] using hopt
        _ ≤ cycleLen (L1.map p) + cycleLen (L2.map p) + 2 * Real.sqrt 2 :=
            cycleLen_append_le hmem1 hmem2
        _ = tourLength (p ∘ Fin.castAdd (b' + 1)) σ1 +
            tourLength (p ∘ Fin.natAdd (a' + 1)) σ2 + 2 * Real.sqrt 2 := by
            rw [hmap1, hmap2, cycleLen_ofFn_eq_tourLength, cycleLen_ofFn_eq_tourLength]
        _ = optCycle (a' + 1) (p ∘ Fin.castAdd (b' + 1)) +
            optCycle (b' + 1) (p ∘ Fin.natAdd (a' + 1)) + 2 * Real.sqrt 2 := by
            rw [hσ1, hσ2]

/-! ## Section 3: Strip heuristic and lexicographic grid stitching -/

private noncomputable def stripIdx (s : ℕ) (pt : Point) : ℕ :=
  min (s - 1) ⌊(s : ℝ) * pt.2⌋₊

private lemma stripIdx_lt {s : ℕ} (hs : 1 ≤ s) (pt : Point) : stripIdx s pt < s := by
  unfold stripIdx
  have : min (s - 1) ⌊(s : ℝ) * pt.2⌋₊ ≤ s - 1 := min_le_left _ _
  omega

private lemma strip_y_diff_le {s : ℕ} (hs : 1 ≤ s) {a b : Point}
    (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) (heq : stripIdx s a = stripIdx s b) :
    |a.2 - b.2| ≤ 1 / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hbound : ∀ pt : Point, pt ∈ unitSquare →
      (stripIdx s pt : ℝ) ≤ (s : ℝ) * pt.2 ∧ (s : ℝ) * pt.2 ≤ (stripIdx s pt : ℝ) + 1 := by
    intro pt hpt
    have hy0 : 0 ≤ pt.2 := hpt.2.1
    have hy1 : pt.2 ≤ 1 := hpt.2.2
    have hmul_nn : 0 ≤ (s : ℝ) * pt.2 := mul_nonneg hs_pos.le hy0
    have hmul_le : (s : ℝ) * pt.2 ≤ (s : ℝ) := by nlinarith
    unfold stripIdx
    by_cases hlt : ⌊(s : ℝ) * pt.2⌋₊ ≤ s - 1
    · rw [min_eq_right hlt]
      exact ⟨Nat.floor_le hmul_nn, (Nat.lt_floor_add_one _).le⟩
    · have hge : s - 1 ≤ ⌊(s : ℝ) * pt.2⌋₊ := by omega
      rw [min_eq_left hge]
      have h1 : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) * pt.2 := by
        have hfl := Nat.floor_le hmul_nn
        have : ((s - 1 : ℕ) : ℝ) ≤ (⌊(s : ℝ) * pt.2⌋₊ : ℝ) := by exact_mod_cast hge
        linarith
      have h2 : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        have : (s - 1 : ℕ) + 1 = s := by omega
        exact_mod_cast this
      exact ⟨h1, by linarith⟩
  obtain ⟨ha1, ha2⟩ := hbound a ha
  obtain ⟨hb1, hb2⟩ := hbound b hb
  rw [heq] at ha1 ha2
  rw [abs_le]
  have hdiff1 : -1 ≤ (s : ℝ) * (a.2 - b.2) := by linarith
  have hdiff2 : (s : ℝ) * (a.2 - b.2) ≤ 1 := by linarith
  constructor
  · rw [← neg_div, div_le_iff₀ hs_pos]; linarith
  · rw [le_div_iff₀ hs_pos]; linarith

private noncomputable def stripLe (s : ℕ) (a b : Point) : Prop :=
  stripIdx s a < stripIdx s b ∨ (stripIdx s a = stripIdx s b ∧ a.1 ≤ b.1)

private lemma stripLe_trans (s : ℕ) : IsTrans Point (stripLe s) := ⟨by
  intro a b c h1 h2
  rcases h1 with h1 | ⟨h1e, h1x⟩
  · rcases h2 with h2 | ⟨h2e, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2e ▸ h1)
  · rcases h2 with h2 | ⟨h2e, h2x⟩
    · exact Or.inl (h1e.symm ▸ h2)
    · exact Or.inr ⟨h1e.trans h2e, h1x.trans h2x⟩⟩

private lemma stripLe_total (s : ℕ) : Std.Total (stripLe s) := ⟨by
  intro a b
  rcases lt_trichotomy (stripIdx s a) (stripIdx s b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a.1 b.1 with hx | hx
    · exact Or.inl (Or.inr ⟨heq, hx⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hx⟩)
  · exact Or.inr (Or.inl hgt)⟩

private lemma strip_step_bound {s : ℕ} (hs : 1 ≤ s) {a b : Point}
    (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) (hle : stripLe s a b) :
    dist2 a b ≤ (b.1 - a.1) + 3 * ((stripIdx s b : ℝ) - (stripIdx s a : ℝ)) + 1 / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rcases hle with hlt | ⟨heq, hx⟩
  · have hnat : stripIdx s a + 1 ≤ stripIdx s b := hlt
    have hdiff : (1 : ℝ) ≤ (stripIdx s b : ℝ) - (stripIdx s a : ℝ) := by
      have : (stripIdx s a : ℝ) + 1 ≤ (stripIdx s b : ℝ) := by exact_mod_cast hnat
      linarith
    have hx_ge : -1 ≤ b.1 - a.1 := by linarith [ha.1.2, hb.1.1]
    have hd : dist2 a b ≤ 2 := dist2_le_two ha hb
    have hinv : 0 ≤ 1 / (s : ℝ) := div_nonneg zero_le_one hs_pos.le
    linarith
  · rw [heq, sub_self, mul_zero, add_zero]
    have hd1 : dist2 a b ≤ |a.1 - b.1| + |a.2 - b.2| := dist2_le_l1 a b
    have habsx : |a.1 - b.1| = b.1 - a.1 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have habsy : |a.2 - b.2| ≤ 1 / (s : ℝ) := strip_y_diff_le hs ha hb heq
    linarith

private lemma pathLen_strip_sorted {s : ℕ} (hs : 1 ≤ s) :
    ∀ (L : List Point) (hL : L ≠ []),
      (∀ x ∈ L, x ∈ unitSquare) →
      L.Pairwise (stripLe s) →
      pathLen L ≤
        ((L.getLast hL).1 - (L.head hL).1) +
        3 * ((stripIdx s (L.getLast hL) : ℝ) - (stripIdx s (L.head hL) : ℝ)) +
        ((L.length - 1 : ℕ) : ℝ) / (s : ℝ)
  | [], hL, _, _ => absurd rfl hL
  | [a], _, _, _ => by simp [pathLen]
  | a :: b :: rest, _, hmem, hpw => by
    have hbr : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hpw_cons := List.pairwise_cons.mp hpw
    have hab : stripLe s a b := hpw_cons.1 b List.mem_cons_self
    have ih := pathLen_strip_sorted hs (b :: rest) hbr
      (fun x hx => hmem x (List.mem_cons_of_mem a hx)) hpw_cons.2
    have hstep := strip_step_bound hs (hmem a List.mem_cons_self)
      (hmem b (List.mem_cons_of_mem a List.mem_cons_self)) hab
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) =
        (b :: rest).getLast hbr := by simp [List.getLast_cons hbr]
    have hlen : (((a :: b :: rest).length - 1 : ℕ) : ℝ) / (s : ℝ) =
        1 / (s : ℝ) + (((b :: rest).length - 1 : ℕ) : ℝ) / (s : ℝ) := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      push_cast
      ring
    simp only [List.head_cons] at ih
    simp only [pathLen, List.head_cons, hlast]
    rw [hlen]
    linarith

private lemma optCycle_le_strip {k : ℕ} (p : Fin k → Point) (hp : ∀ i, p i ∈ unitSquare) :
    optCycle k p ≤ 4 * Real.sqrt (k : ℝ) + 4 := by
  classical
  cases k with
  | zero =>
    simp [optCycle]
  | succ n =>
    let k := n + 1
    let s := Nat.sqrt k
    have hs1 : 1 ≤ s := by
      have : 1 ≤ Nat.sqrt (n + 1) := Nat.sqrt_pos.mpr (by omega)
      exact this
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    let rel : Fin k → Fin k → Prop := fun i j => stripLe s (p i) (p j)
    have htrans : IsTrans (Fin k) rel := ⟨fun a b c h1 h2 => (stripLe_trans s).trans _ _ _ h1 h2⟩
    have htot : Std.Total rel := ⟨fun a b => (stripLe_total s).total (p a) (p b)⟩
    let L : List (Fin k) := (List.finRange k).mergeSort (fun i j => decide (rel i j))
    have hperm : L.Perm (List.finRange k) := List.mergeSort_perm _ _
    have hnd : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange k)
    have hlen : L.length = k := hperm.length_eq.trans (List.length_finRange)
    have hpw : L.Pairwise rel := List.pairwise_mergeSort' rel (List.finRange k)
    have hmap_pw : (L.map p).Pairwise (stripLe s) := List.pairwise_map.mpr hpw
    have hne : L.map p ≠ [] := by
      intro hempty
      have := congrArg List.length hempty
      simp [hlen, k] at this
    have hmem : ∀ x ∈ L.map p, x ∈ unitSquare := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact hp i
    have hpath := pathLen_strip_sorted hs1 (L.map p) hne hmem hmap_pw
    have hcyc : cycleLen (L.map p) =
        pathLen (L.map p) + dist2 ((L.map p).getLast hne) ((L.map p).head hne) :=
      cycleLen_eq_pathLen_add (L.map p) hne
    have hwrap : dist2 ((L.map p).getLast hne) ((L.map p).head hne) ≤ 2 :=
      dist2_le_two (hmem _ (List.getLast_mem hne)) (hmem _ (List.head_mem hne))
    have hx_le : ((L.map p).getLast hne).1 - ((L.map p).head hne).1 ≤ 1 := by
      have h1 := (hmem _ (List.getLast_mem hne)).1.2
      have h2 := (hmem _ (List.head_mem hne)).1.1
      linarith
    have hstrip_le : (stripIdx s ((L.map p).getLast hne) : ℝ) -
        (stripIdx s ((L.map p).head hne) : ℝ) ≤ (s : ℝ) - 1 := by
      have h1 : stripIdx s ((L.map p).getLast hne) ≤ s - 1 := by
        have := stripIdx_lt hs1 ((L.map p).getLast hne); omega
      have h1R : (stripIdx s ((L.map p).getLast hne) : ℝ) ≤ (s : ℝ) - 1 := by
        have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub hs1]; simp
        exact_mod_cast (by linarith [show (stripIdx s ((L.map p).getLast hne) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) by exact_mod_cast h1])
      have h2R : (0 : ℝ) ≤ (stripIdx s ((L.map p).head hne) : ℝ) := Nat.cast_nonneg _
      linarith
    have hlen_le : (((L.map p).length - 1 : ℕ) : ℝ) / (s : ℝ) ≤ (k : ℝ) / (s : ℝ) := by
      apply div_le_div_of_nonneg_right _ hs_pos.le
      simp only [List.length_map, hlen]
      exact_mod_cast Nat.sub_le k 1
    have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg k)]
      have : s * s ≤ k := Nat.sqrt_le k
      have hR : (s : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      nlinarith
    have hk_div_s : (k : ℝ) / (s : ℝ) ≤ (s : ℝ) + 2 := by
      rw [div_le_iff₀ hs_pos]
      have hlt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
      have hnat : k ≤ (s + 2) * s := by nlinarith
      exact_mod_cast hnat
    have hopt : optCycle k p ≤ cycleLen (L.map p) :=
      optCycle_le_cycleLen_of_nodup p L hnd hlen
    linarith

/-! ### Grid cells and lexicographic grid stitching -/

private def gridCell (m : ℕ) (c : Fin (m * m)) : Set Point :=
  Set.Ico (((c.val % m : ℕ) : ℝ) / (m : ℝ)) ((((c.val % m) + 1 : ℕ) : ℝ) / (m : ℝ)) ×ˢ
  Set.Ico (((c.val / m : ℕ) : ℝ) / (m : ℝ)) ((((c.val / m) + 1 : ℕ) : ℝ) / (m : ℝ))

private lemma gridCell_subset_unitSquare {m : ℕ} (hm : 1 ≤ m) (c : Fin (m * m)) :
    gridCell m c ⊆ unitSquare := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  intro pt hpt
  have hcol : c.val % m + 1 ≤ m := Nat.mod_lt c.val (by omega)
  have hrow : c.val / m + 1 ≤ m := by
    have : c.val / m < m := Nat.div_lt_of_lt_mul c.isLt
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hpt.1.1
  · exact le_trans hpt.1.2.le ((div_le_one hm_pos).mpr (by exact_mod_cast hcol))
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hpt.2.1
  · exact le_trans hpt.2.2.le ((div_le_one hm_pos).mpr (by exact_mod_cast hrow))

private lemma grid_step_bound {m : ℕ} (hm : 1 ≤ m) {c1 c2 : Fin (m * m)} (hlt : c1.val < c2.val)
    {a b : Point} (ha : a ∈ gridCell m c1) (hb : b ∈ gridCell m c2) :
    dist2 a b ≤
      (((c2.val : ℝ) - (c1.val : ℝ)) / (m : ℝ) + 2 / (m : ℝ)) +
      2 * (((c2.val / m : ℕ) : ℝ) - ((c1.val / m : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrow_le : c1.val / m ≤ c2.val / m := Nat.div_le_div_right hlt.le
  by_cases hrow_eq : c1.val / m = c2.val / m
  · rw [hrow_eq, sub_self, mul_zero, add_zero]
    have hcol_lt : c1.val % m < c2.val % m := by
      have h1 := Nat.div_add_mod c1.val m
      have h2 := Nat.div_add_mod c2.val m
      rw [hrow_eq] at h1
      omega
    have hcol_diff : ((c2.val % m : ℕ) : ℝ) - ((c1.val % m : ℕ) : ℝ) = (c2.val : ℝ) - (c1.val : ℝ) := by
      have h1 := Nat.div_add_mod c1.val m
      have h2 := Nat.div_add_mod c2.val m
      rw [hrow_eq] at h1
      have hnat : c2.val - c1.val = c2.val % m - c1.val % m := by omega
      have hR1 : (c2.val : ℝ) - (c1.val : ℝ) = ((c2.val - c1.val : ℕ) : ℝ) :=
        (Nat.cast_sub hlt.le).symm
      have hR2 : ((c2.val % m : ℕ) : ℝ) - ((c1.val % m : ℕ) : ℝ) = ((c2.val % m - c1.val % m : ℕ) : ℝ) :=
        (Nat.cast_sub hcol_lt.le).symm
      rw [hR1, hR2, hnat]
    have hx_le : a.1 ≤ b.1 := by
      have h1 : (((c1.val % m) + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((c2.val % m : ℕ) : ℝ) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le
        exact_mod_cast hcol_lt
      linarith [ha.1.2, hb.1.1]
    have hx_abs : |a.1 - b.1| ≤ ((c2.val : ℝ) - (c1.val : ℝ)) / (m : ℝ) + 1 / (m : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have h1 : b.1 ≤ (((c2.val % m) + 1 : ℕ) : ℝ) / (m : ℝ) := hb.1.2.le
      have h2 : ((c1.val % m : ℕ) : ℝ) / (m : ℝ) ≤ a.1 := ha.1.1
      have h3 : (((c2.val % m) + 1 : ℕ) : ℝ) / (m : ℝ) - ((c1.val % m : ℕ) : ℝ) / (m : ℝ) =
          (((c2.val % m : ℕ) : ℝ) - ((c1.val % m : ℕ) : ℝ)) / (m : ℝ) + 1 / (m : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [← hcol_diff]
      linarith
    have hy_abs : |a.2 - b.2| ≤ 1 / (m : ℝ) := by
      have h1 := ha.2.1
      have h2 := ha.2.2
      have h3 := hb.2.1
      have h4 := hb.2.2
      rw [hrow_eq] at h1 h2
      have hspan : (((c2.val / m) + 1 : ℕ) : ℝ) / (m : ℝ) - ((c2.val / m : ℕ) : ℝ) / (m : ℝ) =
          1 / (m : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; ring
      rw [abs_le]
      constructor <;> linarith
    have hd := dist2_le_l1 a b
    have htwo : 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
    linarith
  · have hrow_lt : c1.val / m < c2.val / m := by omega
    have hrow_ge : (1 : ℝ) ≤ ((c2.val / m : ℕ) : ℝ) - ((c1.val / m : ℕ) : ℝ) := by
      have : c1.val / m + 1 ≤ c2.val / m := hrow_lt
      have : ((c1.val / m : ℕ) : ℝ) + 1 ≤ ((c2.val / m : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hd : dist2 a b ≤ 2 :=
      dist2_le_two (gridCell_subset_unitSquare hm c1 ha) (gridCell_subset_unitSquare hm c2 hb)
    have hnn1 : 0 ≤ ((c2.val : ℝ) - (c1.val : ℝ)) / (m : ℝ) := by
      apply div_nonneg _ hm_pos.le
      have : (c1.val : ℝ) ≤ (c2.val : ℝ) := by exact_mod_cast hlt.le
      linarith
    have hnn2 : 0 ≤ 2 / (m : ℝ) := div_nonneg (by norm_num) hm_pos.le
    linarith

private lemma pathLen_concat_grid {m : ℕ} (hm : 1 ≤ m) :
    ∀ (blocks : List (Fin (m * m) × List Point)) (hne : blocks ≠ []),
      (∀ b ∈ blocks, b.2 ≠ []) →
      (∀ b ∈ blocks, ∀ x ∈ b.2, x ∈ gridCell m b.1) →
      blocks.Pairwise (fun b1 b2 => b1.1.val < b2.1.val) →
      pathLen (blocks.flatMap Prod.snd) ≤
        (blocks.map (fun b => pathLen b.2)).sum +
        ((((blocks.getLast hne).1.val : ℝ) - ((blocks.head hne).1.val : ℝ)) / (m : ℝ) +
          ((blocks.length - 1 : ℕ) : ℝ) * (2 / (m : ℝ))) +
        2 * ((((blocks.getLast hne).1.val / m : ℕ) : ℝ) - (((blocks.head hne).1.val / m : ℕ) : ℝ))
  | [], hne, _, _, _ => absurd rfl hne
  | [b], _, _, _, _ => by simp
  | b1 :: b2 :: rest, _, hnonempty, hmem, hpw => by
    have hrest_ne : b2 :: rest ≠ [] := List.cons_ne_nil b2 rest
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt : b1.1.val < b2.1.val := hpw_cons.1 b2 List.mem_cons_self
    have hb1_ne : b1.2 ≠ [] := hnonempty b1 List.mem_cons_self
    have hb2_ne : b2.2 ≠ [] := hnonempty b2 (List.mem_cons_of_mem b1 List.mem_cons_self)
    have htail_ne : (b2 :: rest).flatMap Prod.snd ≠ [] := by
      simp only [List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil hb2_ne _
    have hhead_tail : ((b2 :: rest).flatMap Prod.snd).head htail_ne = b2.2.head hb2_ne := by
      simp only [List.flatMap_cons]
      exact List.head_append_of_ne_nil hb2_ne
    have hp := pathLen_append b1.2 ((b2 :: rest).flatMap Prod.snd) hb1_ne htail_ne
    rw [hhead_tail] at hp
    have ih := pathLen_concat_grid hm (b2 :: rest) hrest_ne
      (fun b hb => hnonempty b (List.mem_cons_of_mem b1 hb))
      (fun b hb => hmem b (List.mem_cons_of_mem b1 hb))
      hpw_cons.2
    have hstep := grid_step_bound hm hlt
      (hmem b1 List.mem_cons_self _ (List.getLast_mem hb1_ne))
      (hmem b2 (List.mem_cons_of_mem b1 List.mem_cons_self) _ (List.head_mem hb2_ne))
    have hlast : (b1 :: b2 :: rest).getLast (List.cons_ne_nil b1 (b2 :: rest)) =
        (b2 :: rest).getLast hrest_ne := by simp [List.getLast_cons hrest_ne]
    have hlen : (((b1 :: b2 :: rest).length - 1 : ℕ) : ℝ) * (2 / (m : ℝ)) =
        2 / (m : ℝ) + (((b2 :: rest).length - 1 : ℕ) : ℝ) * (2 / (m : ℝ)) := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      push_cast
      ring
    have hsplit : (((b2 :: rest).getLast hrest_ne).1.val : ℝ) - (b1.1.val : ℝ) =
        (((b2 :: rest).getLast hrest_ne).1.val : ℝ) - (b2.1.val : ℝ) +
        ((b2.1.val : ℝ) - (b1.1.val : ℝ)) := by ring
    have hdiv_split : ((((b2 :: rest).getLast hrest_ne).1.val : ℝ) - (b1.1.val : ℝ)) / (m : ℝ) =
        ((((b2 :: rest).getLast hrest_ne).1.val : ℝ) - (b2.1.val : ℝ)) / (m : ℝ) +
        ((b2.1.val : ℝ) - (b1.1.val : ℝ)) / (m : ℝ) := by
      rw [hsplit, add_div]
    simp only [List.head_cons, List.flatMap_cons, List.map_cons, List.sum_cons] at hp ih ⊢
    simp only [hlast]
    rw [hlen, hdiv_split]
    linarith

private lemma exists_optCycle_list (k : ℕ) (q : Fin k → Point) :
    ∃ L : List (Fin k), L.Nodup ∧ L.length = k ∧ cycleLen (L.map q) = optCycle k q := by
  cases k with
  | zero => exact ⟨[], List.nodup_nil, rfl, rfl⟩
  | succ n =>
    obtain ⟨σ, hσ⟩ := exists_optCycle_eq q
    refine ⟨List.ofFn σ, List.nodup_ofFn.mpr σ.injective, List.length_ofFn, ?_⟩
    have hmap : (List.ofFn σ).map q = List.ofFn (fun i : Fin (n + 1) => q (σ i)) := by
      simp only [List.map_ofFn]; rfl
    rw [hmap, cycleLen_ofFn_eq_tourLength, hσ]

private noncomputable def cellCount {N M : ℕ} (α : Fin N → Fin M) (c : Fin M) : ℕ :=
  (Finset.univ.filter (fun u : Fin N => α u = c)).card

private noncomputable def cellEquiv {N M : ℕ} (α : Fin N → Fin M) (c : Fin M) :
    Fin (cellCount α c) ≃ {u : Fin N // α u = c} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    rfl)).symm

private lemma optCycle_le_grid_stitch {N m : ℕ} (hm : 1 ≤ m)
    (α : Fin N → Fin (m * m)) (p : Fin N → Point)
    (hp : ∀ u : Fin N, p u ∈ gridCell m (α u)) :
    optCycle N p ≤
      (∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val)) +
      (5 * (m : ℝ) + 2) := by
  classical
  cases N with
  | zero =>
    simp only [optCycle_zero]
    have h1 : 0 ≤ ∑ c : Fin (m * m),
        optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) :=
      Finset.sum_nonneg fun c _ => optCycle_nonneg _ _
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  | succ n =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    -- For each cell c, build a list of indices in cell c whose map p is an optimal cycle
    let rawList : ∀ c : Fin (m * m), List (Fin (cellCount α c)) := fun c =>
      Classical.choose (exists_optCycle_list (cellCount α c) (fun i => p (cellEquiv α c i).val))
    have hraw_spec : ∀ c, (rawList c).Nodup ∧ (rawList c).length = cellCount α c ∧
        cycleLen ((rawList c).map (fun i => p (cellEquiv α c i).val)) =
          optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) :=
      fun c => Classical.choose_spec
        (exists_optCycle_list (cellCount α c) (fun i => p (cellEquiv α c i).val))
    let cellList : Fin (m * m) → List (Fin (n + 1)) := fun c =>
      (rawList c).map (fun i => (cellEquiv α c i).val)
    have hcell_nodup : ∀ c, (cellList c).Nodup := by
      intro c
      refine (hraw_spec c).1.map ?_
      intro i j hij
      exact (cellEquiv α c).injective (Subtype.ext hij)
    have hcell_mem : ∀ c u, u ∈ cellList c ↔ α u = c := by
      intro c u
      constructor
      · intro hu
        rw [List.mem_map] at hu
        rcases hu with ⟨i, _, rfl⟩
        exact (cellEquiv α c i).property
      · intro hα
        have hall : ∀ i : Fin (cellCount α c), i ∈ rawList c := by
          have h1 : (rawList c).toFinset.card = cellCount α c := by
            rw [List.toFinset_card_of_nodup (hraw_spec c).1, (hraw_spec c).2.1]
          have h2 : (rawList c).toFinset = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using h1)
          intro i
          rw [← List.mem_toFinset, h2]
          exact Finset.mem_univ i
        rw [List.mem_map]
        exact ⟨(cellEquiv α c).symm ⟨u, hα⟩, hall _, by simp⟩
    have hcell_cyc : ∀ c, cycleLen ((cellList c).map p) =
        optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) := by
      intro c
      have hmap : (cellList c).map p = (rawList c).map (fun i => p (cellEquiv α c i).val) := by
        simp [cellList, List.map_map, Function.comp]
      rw [hmap]
      exact (hraw_spec c).2.2
    -- Collect nonempty cells in strictly increasing order of Fin (m * m)
    let cells : List (Fin (m * m)) := (List.finRange (m * m)).filter (fun c => decide (cellList c ≠ []))
    have hcells_pw : cells.Pairwise (fun c1 c2 => c1.val < c2.val) := by
      have hpw0 : (List.finRange (m * m)).Pairwise (fun c1 c2 : Fin (m * m) => c1.val < c2.val) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [hij]
      exact hpw0.filter _
    have hcells_nd : cells.Nodup := (List.nodup_finRange _).filter _
    let L : List (Fin (n + 1)) := cells.flatMap cellList
    have hL_nd : L.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c _ => hcell_nodup c, ?_⟩
      refine hcells_nd.imp_of_mem fun {c1} {c2} _ _ hne u hu1 hu2 => ?_
      have h1 := (hcell_mem c1 u).mp hu1
      have h2 := (hcell_mem c2 u).mp hu2
      exact hne (h1.symm.trans h2)
    have hL_mem_all : ∀ u : Fin (n + 1), u ∈ L := by
      intro u
      rw [List.mem_flatMap]
      refine ⟨α u, ?_, (hcell_mem (α u) u).mpr rfl⟩
      rw [List.mem_filter]
      refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
      intro hempty
      have := (hcell_mem (α u) u).mpr rfl
      rw [hempty] at this
      exact List.not_mem_nil this
    have hL_len : L.length = n + 1 := by
      have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nd
      have h2 : L.toFinset = Finset.univ := by
        ext u; simp [hL_mem_all u]
      rw [← h1, h2, Finset.card_univ, Fintype.card_fin]
    have hopt : optCycle (n + 1) p ≤ cycleLen (L.map p) :=
      optCycle_le_cycleLen_of_nodup p L hL_nd hL_len
    let blocks : List (Fin (m * m) × List Point) := cells.map (fun c => (c, (cellList c).map p))
    have hblocks_ne : blocks ≠ [] := by
      intro hempty
      have hcells_empty : cells = [] := List.map_eq_nil_iff.mp hempty
      have h0 := hL_mem_all 0
      simp [L, hcells_empty] at h0
    have hblocks_flat : blocks.flatMap Prod.snd = L.map p := by
      simp [blocks, L, List.flatMap_map, List.map_flatMap]
    have hblocks_nonempty : ∀ b ∈ blocks, b.2 ≠ [] := by
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨c, hc, rfl⟩
      have hne : cellList c ≠ [] := of_decide_eq_true (List.mem_filter.mp hc).2
      simpa using hne
    have hblocks_mem : ∀ b ∈ blocks, ∀ x ∈ b.2, x ∈ gridCell m b.1 := by
      intro b hb x hx
      rw [List.mem_map] at hb
      rcases hb with ⟨c, _, rfl⟩
      dsimp only at hx ⊢
      rw [List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩
      have hα : α u = c := (hcell_mem c u).mp hu
      rw [← hα]
      exact hp u
    have hblocks_pw : blocks.Pairwise (fun b1 b2 => b1.1.val < b2.1.val) := by
      rw [List.pairwise_map]
      exact hcells_pw
    have hpath := pathLen_concat_grid hm blocks hblocks_ne hblocks_nonempty hblocks_mem hblocks_pw
    rw [hblocks_flat] at hpath
    have hLp_ne : L.map p ≠ [] := by
      intro hempty
      have := congrArg List.length hempty
      simp [hL_len] at this
    have hcyc : cycleLen (L.map p) =
        pathLen (L.map p) + dist2 ((L.map p).getLast hLp_ne) ((L.map p).head hLp_ne) :=
      cycleLen_eq_pathLen_add (L.map p) hLp_ne
    have hwrap : dist2 ((L.map p).getLast hLp_ne) ((L.map p).head hLp_ne) ≤ 2 := by
      have hmem_sq : ∀ x ∈ L.map p, x ∈ unitSquare := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨u, _, rfl⟩
        exact gridCell_subset_unitSquare hm (α u) (hp u)
      exact dist2_le_two (hmem_sq _ (List.getLast_mem hLp_ne)) (hmem_sq _ (List.head_mem hLp_ne))
    have hsum_le : (blocks.map (fun b => pathLen b.2)).sum ≤
        ∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) := by
      have h1 : (blocks.map (fun b => pathLen b.2)).sum ≤
          (cells.map (fun c => optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val))).sum := by
        simp only [blocks, List.map_map]
        have : ∀ l : List (Fin (m * m)),
            (l.map (fun c => pathLen ((cellList c).map p))).sum ≤
            (l.map (fun c => optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val))).sum := by
          intro l
          induction l with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons]
            have hle := (pathLen_le_cycleLen ((cellList c).map p)).trans_eq (hcell_cyc c)
            linarith
        exact this cells
      have h2 : (cells.map (fun c => optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val))).sum =
          ∑ c ∈ cells.toFinset, optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) := by
        rw [List.sum_toFinset _ hcells_nd]
      have h3 : ∑ c ∈ cells.toFinset, optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) ≤
          ∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) :=
        Finset.sum_le_univ_sum_of_nonneg fun c => optCycle_nonneg _ _
      linarith
    have hidx_le : ((((blocks.getLast hblocks_ne).1.val : ℝ) - ((blocks.head hblocks_ne).1.val : ℝ)) / (m : ℝ)) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      have hlt : (blocks.getLast hblocks_ne).1.val < m * m := (blocks.getLast hblocks_ne).1.isLt
      have h1 : ((blocks.getLast hblocks_ne).1.val : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hlt.le
      have h2 : (0 : ℝ) ≤ ((blocks.head hblocks_ne).1.val : ℝ) := Nat.cast_nonneg _
      linarith
    have hlen_le : ((blocks.length - 1 : ℕ) : ℝ) * (2 / (m : ℝ)) ≤ 2 * (m : ℝ) := by
      have hblen : blocks.length ≤ m * m := by
        have h1 : blocks.length = cells.length := List.length_map _
        have h2 : cells.length ≤ (List.finRange (m * m)).length := List.length_filter_le _ _
        simp only [List.length_finRange] at h2
        omega
      have h1 : ((blocks.length - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        have : blocks.length - 1 ≤ m * m := by omega
        exact_mod_cast this
      calc ((blocks.length - 1 : ℕ) : ℝ) * (2 / (m : ℝ))
          ≤ ((m : ℝ) * (m : ℝ)) * (2 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg (by norm_num) hm_pos.le)
        _ = 2 * (m : ℝ) := by field_simp [hm_pos.ne']
    have hrow_le : 2 * ((((blocks.getLast hblocks_ne).1.val / m : ℕ) : ℝ) -
        (((blocks.head hblocks_ne).1.val / m : ℕ) : ℝ)) ≤ 2 * (m : ℝ) := by
      have hdiv : (blocks.getLast hblocks_ne).1.val / m < m :=
        Nat.div_lt_of_lt_mul (blocks.getLast hblocks_ne).1.isLt
      have h1 : (((blocks.getLast hblocks_ne).1.val / m : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hdiv.le
      have h2 : (0 : ℝ) ≤ (((blocks.head hblocks_ne).1.val / m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    linarith

/-! ## Section 4: Measure-theoretic decomposition on `[0, 1]^2` -/

private noncomputable def muSq : Measure Point :=
  (volume : Measure Point).restrict unitSquare

private lemma muSq_univ : muSq Set.univ = 1 := by
  simp only [muSq, Measure.restrict_apply_univ, unitSquare, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc]
  norm_num

private instance : IsProbabilityMeasure muSq := ⟨muSq_univ⟩

private noncomputable def lawPi (k : ℕ) : Measure (Fin k → Point) :=
  Measure.pi (fun _ : Fin k => muSq)

private instance (k : ℕ) : IsProbabilityMeasure (lawPi k) :=
  Measure.pi.instIsProbabilityMeasure _

private noncomputable def expLen (k : ℕ) : ℝ :=
  ∫ p, optCycle k p ∂(lawPi k)

private lemma expLen_succ_eq (n : ℕ) : expLen (n + 1) = expectedLength n := rfl

private lemma optCycle_integrable (k : ℕ) : Integrable (optCycle k) (lawPi k) := by
  have hcont : Continuous (optCycle k) := continuous_optCycle k
  have hbound : ∀ᵐ p ∂(lawPi k), ‖optCycle k p‖ ≤ 4 * Real.sqrt (k : ℝ) + 4 := by
    have hall : ∀ᵐ p ∂(lawPi k), p ∈ Set.univ.pi (fun _ : Fin k => unitSquare) := by
      rw [ae_iff]
      have hcompl : (Set.univ.pi (fun _ : Fin k => unitSquare))ᶜ =
          ⋃ i : Fin k, {p : Fin k → Point | p i ∉ unitSquare} := by
        ext p; simp
      rw [show {p : Fin k → Point | p ∉ Set.univ.pi fun _ : Fin k => unitSquare} =
        (Set.univ.pi fun _ : Fin k => unitSquare)ᶜ from rfl, hcompl]
      refine measure_iUnion_null fun i => ?_
      have hset : {p : Fin k → Point | p i ∉ unitSquare} =
          Set.univ.pi (Function.update (fun _ : Fin k => (Set.univ : Set Point)) i unitSquareᶜ) := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
        constructor
        · intro hi j
          by_cases hj : j = i
          · subst hj; simpa using hi
          · simp [Function.update_of_ne hj]
        · intro h
          have := h i
          simpa using this
      rw [hset, lawPi, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hms : MeasurableSet (unitSquareᶜ) := (measurableSet_Icc.prod measurableSet_Icc).compl
      simp [muSq, Measure.restrict_apply hms]
    filter_upwards [hall] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (optCycle_nonneg k p)]
    exact optCycle_le_strip p fun i => hp i (Set.mem_univ i)
  exact Integrable.of_bound hcont.aestronglyMeasurable (4 * Real.sqrt (k : ℝ) + 4) hbound

private lemma expLen_nonneg (k : ℕ) : 0 ≤ expLen k :=
  integral_nonneg fun p => optCycle_nonneg k p

private lemma expLen_le_strip (k : ℕ) : expLen k ≤ 4 * Real.sqrt (k : ℝ) + 4 := by
  have hall : ∀ᵐ p ∂(lawPi k), optCycle k p ≤ 4 * Real.sqrt (k : ℝ) + 4 := by
    have hsq : ∀ᵐ p ∂(lawPi k), ∀ i : Fin k, p i ∈ unitSquare := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      have hset : {p : Fin k → Point | ¬ p i ∈ unitSquare} =
          Set.univ.pi (Function.update (fun _ : Fin k => (Set.univ : Set Point)) i unitSquareᶜ) := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
        constructor
        · intro hi j
          by_cases hj : j = i
          · subst hj; simpa using hi
          · simp [Function.update_of_ne hj]
        · intro h
          simpa using h i
      rw [hset, lawPi, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hms : MeasurableSet (unitSquareᶜ) := (measurableSet_Icc.prod measurableSet_Icc).compl
      simp [muSq, Measure.restrict_apply hms]
    filter_upwards [hsq] with p hp
    exact optCycle_le_strip p hp
  calc expLen k = ∫ p, optCycle k p ∂(lawPi k) := rfl
    _ ≤ ∫ _p, (4 * Real.sqrt (k : ℝ) + 4) ∂(lawPi k) :=
      integral_mono_ae (optCycle_integrable k) (integrable_const _) hall
    _ = 4 * Real.sqrt (k : ℝ) + 4 := by simp [measureReal_def]

private lemma expLen_mono {k r : ℕ} (hkr : k ≤ r) : expLen k ≤ expLen r := by
  let ι : Fin k ↪ Fin r := Fin.castLEEmb hkr
  let proj : (Fin r → Point) → (Fin k → Point) := fun p i => p (ι i)
  -- Split Fin r into {i // i.val < k} and {i // ¬ i.val < k}
  let P : Fin r → Prop := fun i => i.val < k
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin r => muSq) P
  let e1 : Fin k ≃ {i : Fin r // P i} :=
    { toFun := fun i => ⟨ι i, i.isLt⟩
      invFun := fun i => ⟨i.1.val, i.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun i => by ext; rfl }
  have hmp2 := measurePreserving_piCongrLeft (fun _ : {i : Fin r // P i} => muSq) e1
  have hle_ae : ∀ p : Fin r → Point, optCycle k (proj p) ≤ optCycle r p :=
    fun p => optCycle_mono_emb p ι
  have hint_proj : Integrable (fun p : Fin r → Point => optCycle k (proj p)) (lawPi r) := by
    have hcont : Continuous (fun p : Fin r → Point => optCycle k (proj p)) :=
      (continuous_optCycle k).comp (continuous_pi fun i => continuous_apply (ι i))
    have hbd : ∀ᵐ p ∂(lawPi r), ‖optCycle k (proj p)‖ ≤ 4 * Real.sqrt (r : ℝ) + 4 := by
      have hsq : ∀ᵐ p ∂(lawPi r), ∀ i : Fin r, p i ∈ unitSquare := by
        rw [ae_all_iff]
        intro i
        rw [ae_iff]
        have hset : {p : Fin r → Point | ¬ p i ∈ unitSquare} =
            Set.univ.pi (Function.update (fun _ : Fin r => (Set.univ : Set Point)) i unitSquareᶜ) := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
          constructor
          · intro hi j
            by_cases hj : j = i
            · subst hj; simpa using hi
            · simp [Function.update_of_ne hj]
          · intro h; simpa using h i
        rw [hset, lawPi, Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hms : MeasurableSet (unitSquareᶜ) := (measurableSet_Icc.prod measurableSet_Icc).compl
        simp [muSq, Measure.restrict_apply hms]
      filter_upwards [hsq] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (optCycle_nonneg k _)]
      exact (optCycle_mono_emb p ι).trans (optCycle_le_strip p hp)
    exact Integrable.of_bound hcont.aestronglyMeasurable _ hbd
  have hproj_eq : ∫ p, optCycle k (proj p) ∂(lawPi r) = expLen k := by
    let g : (({i : Fin r // P i} → Point) × ({i : Fin r // ¬ P i} → Point)) → ℝ :=
      fun z => optCycle k (fun i => z.1 (e1 i))
    have hcomp : (fun p => optCycle k (proj p)) = fun p => g (MeasurableEquiv.piEquivPiSubtypeProd _ P p) := by
      funext p; rfl
    rw [hcomp]
    unfold lawPi
    rw [hmp1.integral_comp' g]
    have hg_int : Integrable g ((Measure.pi fun _ : {i : Fin r // P i} => muSq).prod
        (Measure.pi fun _ : {i : Fin r // ¬ P i} => muSq)) := by
      have hcomp_int : Integrable (g ∘ MeasurableEquiv.piEquivPiSubtypeProd _ P)
          (Measure.pi fun _ : Fin r => muSq) := by
        have hfeq : (g ∘ MeasurableEquiv.piEquivPiSubtypeProd _ P) = (fun p => optCycle k (proj p)) :=
          hcomp.symm
        rw [hfeq]
        exact hint_proj
      exact (hmp1.integrable_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd _ P).measurableEmbedding).mp hcomp_int
    rw [integral_prod g hg_int]
    simp only [g, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hcomp2 : (fun x : {i : Fin r // P i} → Point => optCycle k (fun i => x (e1 i))) =
        fun x => optCycle k (MeasurableEquiv.piCongrLeft (fun _ => Point) e1.symm x) := by
      funext x; rfl
    have hmp2' := measurePreserving_piCongrLeft (fun _ : Fin k => muSq) e1.symm
    rw [hcomp2]
    exact hmp2'.integral_comp' (optCycle k)
  calc expLen k = ∫ p, optCycle k (proj p) ∂(lawPi r) := hproj_eq.symm
    _ ≤ ∫ p, optCycle r p ∂(lawPi r) := integral_mono hint_proj (optCycle_integrable r) hle_ae
    _ = expLen r := rfl

private lemma expLen_add_le (a b : ℕ) :
    expLen (a + b) ≤ expLen a + expLen b + 2 * Real.sqrt 2 := by
  let P : Fin (a + b) → Prop := fun i => i.val < a
  let e1 : Fin a ≃ {i : Fin (a + b) // P i} :=
    { toFun := fun i => ⟨Fin.castAdd b i, i.isLt⟩
      invFun := fun i => ⟨i.1.val, i.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun i => by ext; rfl }
  let e2 : Fin b ≃ {i : Fin (a + b) // ¬ P i} :=
    { toFun := fun i => ⟨Fin.natAdd a i, by simp [P]⟩
      invFun := fun i => ⟨i.1.val - a, by have := i.1.isLt; have := i.2; dsimp [P] at this; omega⟩
      left_inv := fun i => by ext; simp [Fin.val_natAdd]
      right_inv := fun i => by
        ext; dsimp [P] at *; have := i.2; change a + (i.1.val - a) = i.1.val; omega }
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (a + b) => muSq) P
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin a => muSq) e1.symm
  have hmp2 := measurePreserving_piCongrLeft (fun _ : Fin b => muSq) e2.symm
  have hsq : ∀ᵐ p ∂(lawPi (a + b)), ∀ i : Fin (a + b), p i ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hset : {p : Fin (a + b) → Point | ¬ p i ∈ unitSquare} =
        Set.univ.pi (Function.update (fun _ : Fin (a + b) => (Set.univ : Set Point)) i unitSquareᶜ) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
      constructor
      · intro hi j
        by_cases hj : j = i
        · subst hj; simpa using hi
        · simp [Function.update_of_ne hj]
      · intro h; simpa using h i
    rw [hset, lawPi, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hms : MeasurableSet (unitSquareᶜ) := (measurableSet_Icc.prod measurableSet_Icc).compl
    simp [muSq, Measure.restrict_apply hms]
  have hle_ae : ∀ᵐ p ∂(lawPi (a + b)),
      optCycle (a + b) p ≤
        optCycle a (p ∘ Fin.castAdd b) + optCycle b (p ∘ Fin.natAdd a) + 2 * Real.sqrt 2 := by
    filter_upwards [hsq] with p hp
    exact optCycle_add_le p hp
  have hint1 : Integrable (fun p : Fin (a + b) → Point => optCycle a (p ∘ Fin.castAdd b)) (lawPi (a + b)) := by
    have hcont : Continuous (fun p : Fin (a + b) → Point => optCycle a (p ∘ Fin.castAdd b)) :=
      (continuous_optCycle a).comp (continuous_pi fun i => continuous_apply (Fin.castAdd b i))
    have hbd : ∀ᵐ p ∂(lawPi (a + b)), ‖optCycle a (p ∘ Fin.castAdd b)‖ ≤ 4 * Real.sqrt (a : ℝ) + 4 := by
      filter_upwards [hsq] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (optCycle_nonneg a _)]
      exact optCycle_le_strip _ fun i => hp (Fin.castAdd b i)
    exact Integrable.of_bound hcont.aestronglyMeasurable _ hbd
  have hint2 : Integrable (fun p : Fin (a + b) → Point => optCycle b (p ∘ Fin.natAdd a)) (lawPi (a + b)) := by
    have hcont : Continuous (fun p : Fin (a + b) → Point => optCycle b (p ∘ Fin.natAdd a)) :=
      (continuous_optCycle b).comp (continuous_pi fun i => continuous_apply (Fin.natAdd a i))
    have hbd : ∀ᵐ p ∂(lawPi (a + b)), ‖optCycle b (p ∘ Fin.natAdd a)‖ ≤ 4 * Real.sqrt (b : ℝ) + 4 := by
      filter_upwards [hsq] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (optCycle_nonneg b _)]
      exact optCycle_le_strip _ fun i => hp (Fin.natAdd a i)
    exact Integrable.of_bound hcont.aestronglyMeasurable _ hbd
  have heq1 : ∫ p, optCycle a (p ∘ Fin.castAdd b) ∂(lawPi (a + b)) = expLen a := by
    let g : (({i : Fin (a + b) // P i} → Point) × ({i : Fin (a + b) // ¬ P i} → Point)) → ℝ :=
      fun z => optCycle a (fun i => z.1 (e1 i))
    have hcomp : (fun p => optCycle a (p ∘ Fin.castAdd b)) =
        fun p => g (MeasurableEquiv.piEquivPiSubtypeProd _ P p) := by funext p; rfl
    rw [hcomp]
    unfold lawPi
    rw [hmp.integral_comp' g]
    have hg_int : Integrable g ((Measure.pi fun _ : {i : Fin (a + b) // P i} => muSq).prod
        (Measure.pi fun _ : {i : Fin (a + b) // ¬ P i} => muSq)) := by
      have hcomp_int : Integrable (g ∘ MeasurableEquiv.piEquivPiSubtypeProd _ P)
          (Measure.pi fun _ : Fin (a + b) => muSq) := by
        have hfeq : (g ∘ MeasurableEquiv.piEquivPiSubtypeProd _ P) =
            (fun p => optCycle a (p ∘ Fin.castAdd b)) := hcomp.symm
        rw [hfeq]
        exact hint1
      exact (hmp.integrable_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd _ P).measurableEmbedding).mp hcomp_int
    rw [integral_prod g hg_int]
    simp only [g, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hcomp1 : (fun x : {i : Fin (a + b) // P i} → Point => optCycle a (fun i => x (e1 i))) =
        fun x => optCycle a (MeasurableEquiv.piCongrLeft (fun _ => Point) e1.symm x) := by
      funext x; rfl
    rw [hcomp1]
    exact hmp1.integral_comp' (optCycle a)
  have heq2 : ∫ p, optCycle b (p ∘ Fin.natAdd a) ∂(lawPi (a + b)) = expLen b := by
    let g : (({i : Fin (a + b) // P i} → Point) × ({i : Fin (a + b) // ¬ P i} → Point)) → ℝ :=
      fun z => optCycle b (fun i => z.2 (e2 i))
    have hcomp : (fun p => optCycle b (p ∘ Fin.natAdd a)) =
        fun p => g (MeasurableEquiv.piEquivPiSubtypeProd _ P p) := by funext p; rfl
    rw [hcomp]
    unfold lawPi
    rw [hmp.integral_comp' g]
    have hg_int : Integrable g ((Measure.pi fun _ : {i : Fin (a + b) // P i} => muSq).prod
        (Measure.pi fun _ : {i : Fin (a + b) // ¬ P i} => muSq)) := by
      have hcomp_int : Integrable (g ∘ MeasurableEquiv.piEquivPiSubtypeProd _ P)
          (Measure.pi fun _ : Fin (a + b) => muSq) := by
        have hfeq : (g ∘ MeasurableEquiv.piEquivPiSubtypeProd _ P) =
            (fun p => optCycle b (p ∘ Fin.natAdd a)) := hcomp.symm
        rw [hfeq]
        exact hint2
      exact (hmp.integrable_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd _ P).measurableEmbedding).mp hcomp_int
    rw [integral_prod g hg_int]
    simp only [g]
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hcomp2 : (fun y : {i : Fin (a + b) // ¬ P i} → Point => optCycle b (fun i => y (e2 i))) =
        fun y => optCycle b (MeasurableEquiv.piCongrLeft (fun _ => Point) e2.symm y) := by
      funext y; congr 1; funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hcomp2]
    exact hmp2.integral_comp' (optCycle b)
  have hint12 : Integrable (fun p : Fin (a + b) → Point =>
      optCycle a (p ∘ Fin.castAdd b) + optCycle b (p ∘ Fin.natAdd a)) (lawPi (a + b)) :=
    hint1.add hint2
  calc expLen (a + b)
      = ∫ p, optCycle (a + b) p ∂(lawPi (a + b)) := rfl
    _ ≤ ∫ p, (optCycle a (p ∘ Fin.castAdd b) + optCycle b (p ∘ Fin.natAdd a) + 2 * Real.sqrt 2)
        ∂(lawPi (a + b)) :=
      integral_mono_ae (optCycle_integrable (a + b)) (hint12.add (integrable_const _)) hle_ae
    _ = (∫ p, optCycle a (p ∘ Fin.castAdd b) ∂(lawPi (a + b))) +
        (∫ p, optCycle b (p ∘ Fin.natAdd a) ∂(lawPi (a + b))) +
        (∫ _p, (2 * Real.sqrt 2 : ℝ) ∂(lawPi (a + b))) := by
      rw [integral_add hint12 (integrable_const _), integral_add hint1 hint2]
    _ = expLen a + expLen b + 2 * Real.sqrt 2 := by
      rw [heq1, heq2, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma expLen_diff_le (k r : ℕ) :
    expLen k ≤ expLen r + 4 * Real.sqrt |(k : ℝ) - (r : ℝ)| + 7 := by
  by_cases hkr : k ≤ r
  · have hmono := expLen_mono hkr
    have hnn : 0 ≤ Real.sqrt |(k : ℝ) - (r : ℝ)| := Real.sqrt_nonneg _
    linarith
  · push Not at hkr
    have hadd : r + (k - r) = k := by omega
    have h1 := expLen_add_le r (k - r)
    rw [hadd] at h1
    have h2 := expLen_le_strip (k - r)
    have habs : ((k - r : ℕ) : ℝ) = |(k : ℝ) - (r : ℝ)| := by
      rw [Nat.cast_sub hkr.le, abs_of_nonneg]
      have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr.le
      linarith
    have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      have : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith
    rw [habs] at h2
    linarith

/-! ### Affine scaling of `muSq` on grid cells -/

private noncomputable def cellMap (m : ℕ) (c : Fin (m * m)) (pt : Point) : Point :=
  (((c.val % m : ℕ) : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * pt.1,
   ((c.val / m : ℕ) : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * pt.2)

private lemma continuous_cellMap (m : ℕ) (c : Fin (m * m)) : Continuous (cellMap m c) := by
  unfold cellMap
  fun_prop

private lemma measurable_cellMap (m : ℕ) (c : Fin (m * m)) : Measurable (cellMap m c) :=
  (continuous_cellMap m c).measurable

private lemma vol_Ico_eq_map_Icc {m a : ℕ} (hm : 1 ≤ m) :
    (volume : Measure ℝ).restrict (Set.Ico ((a : ℝ) / (m : ℝ)) (((a + 1 : ℕ) : ℝ) / (m : ℝ))) =
      ENNReal.ofReal ((m : ℝ)⁻¹) •
        Measure.map (fun x : ℝ => (a : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * x)
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinv_ne : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero hm_pos.ne'
  let φ : ℝ → ℝ := fun x => (a : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * x
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_vol : Measure.map φ (volume : Measure ℝ) = ENNReal.ofReal (m : ℝ) • (volume : Measure ℝ) := by
    have hcomp : φ = (fun y => (a : ℝ) / (m : ℝ) + y) ∘ (fun x => (m : ℝ)⁻¹ * x) := rfl
    have hm1 : Measurable (fun y : ℝ => (a : ℝ) / (m : ℝ) + y) := by fun_prop
    have hm2 : Measurable (fun x : ℝ => (m : ℝ)⁻¹ * x) := by fun_prop
    rw [hcomp, ← Measure.map_map hm1 hm2]
    rw [Real.map_volume_mul_left hinv_ne, inv_inv, abs_of_pos hm_pos]
    rw [Measure.map_smul, (measurePreserving_add_left (volume : Measure ℝ) ((a : ℝ) / (m : ℝ))).map_eq]
  have hpre : φ ⁻¹' Set.Ico ((a : ℝ) / (m : ℝ)) (((a + 1 : ℕ) : ℝ) / (m : ℝ)) = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, φ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have : 0 ≤ (m : ℝ)⁻¹ * x := by linarith
        exact nonneg_of_mul_nonneg_right this (inv_pos.mpr hm_pos)
      · have hdiff : (((a + 1 : ℕ) : ℝ) / (m : ℝ)) - ((a : ℝ) / (m : ℝ)) = (m : ℝ)⁻¹ := by
          push_cast; ring
        have hlt : (m : ℝ)⁻¹ * x < (m : ℝ)⁻¹ * 1 := by linarith
        exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hm_pos)).mp hlt
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · linarith [mul_nonneg (inv_pos.mpr hm_pos).le h1]
      · have hdiff : (((a + 1 : ℕ) : ℝ) / (m : ℝ)) - ((a : ℝ) / (m : ℝ)) = (m : ℝ)⁻¹ := by
          push_cast; ring
        have hlt : (m : ℝ)⁻¹ * x < (m : ℝ)⁻¹ * 1 := (mul_lt_mul_iff_right₀ (inv_pos.mpr hm_pos)).mpr h2
        linarith
  have hres := congrArg (fun ν : Measure ℝ => ν.restrict (Set.Ico ((a : ℝ) / (m : ℝ)) (((a + 1 : ℕ) : ℝ) / (m : ℝ)))) hmap_vol
  rw [Measure.restrict_map hφ_meas measurableSet_Ico, hpre, Measure.restrict_smul] at hres
  have hico_icc : (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  rw [hico_icc] at hres
  have hmul : ENNReal.ofReal (m : ℝ)⁻¹ * ENNReal.ofReal (m : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
  calc (volume : Measure ℝ).restrict (Set.Ico ((a : ℝ) / (m : ℝ)) (((a + 1 : ℕ) : ℝ) / (m : ℝ)))
      = (1 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Set.Ico ((a : ℝ) / (m : ℝ)) (((a + 1 : ℕ) : ℝ) / (m : ℝ))) := by simp
    _ = (ENNReal.ofReal (m : ℝ)⁻¹ * ENNReal.ofReal (m : ℝ)) • _ := by rw [hmul]
    _ = ENNReal.ofReal (m : ℝ)⁻¹ • (ENNReal.ofReal (m : ℝ) • _) := by rw [mul_smul]
    _ = ENNReal.ofReal (m : ℝ)⁻¹ • Measure.map φ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [← hres]

private lemma muSq_restrict_gridCell {m : ℕ} (hm : 1 ≤ m) (c : Fin (m * m)) :
    muSq.restrict (gridCell m c) =
      ENNReal.ofReal ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) • Measure.map (cellMap m c) muSq := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub : gridCell m c ⊆ unitSquare := gridCell_subset_unitSquare hm c
  have hres : muSq.restrict (gridCell m c) = (volume : Measure Point).restrict (gridCell m c) := by
    unfold muSq
    rw [Measure.restrict_restrict_of_subset hsub]
  rw [hres]
  let φ1 : ℝ → ℝ := fun x => ((c.val % m : ℕ) : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * x
  let φ2 : ℝ → ℝ := fun y => ((c.val / m : ℕ) : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ * y
  have h1 := vol_Ico_eq_map_Icc (m := m) (a := c.val % m) hm
  have h2 := vol_Ico_eq_map_Icc (m := m) (a := c.val / m) hm
  have hprod : (volume : Measure Point).restrict (gridCell m c) =
      ((volume : Measure ℝ).restrict (Set.Ico (((c.val % m : ℕ) : ℝ) / (m : ℝ)) ((((c.val % m) + 1 : ℕ) : ℝ) / (m : ℝ)))).prod
      ((volume : Measure ℝ).restrict (Set.Ico (((c.val / m : ℕ) : ℝ) / (m : ℝ)) ((((c.val / m) + 1 : ℕ) : ℝ) / (m : ℝ)))) := by
    rw [gridCell, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hprod, h1, h2]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
  have hmap_prod :
      (Measure.map φ1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).prod
      (Measure.map φ2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) =
      Measure.map (Prod.map φ1 φ2)
        (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
         ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  rw [hmap_prod]
  have hmu : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = muSq := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  rw [hmu]
  rfl

private lemma muSq_gridCell (m : ℕ) (hm : 1 ≤ m) (c : Fin (m * m)) :
    muSq (gridCell m c) = ENNReal.ofReal ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
  have h := congrArg (fun ν : Measure Point => ν Set.univ) (muSq_restrict_gridCell hm c)
  simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h
  have hmap : Measure.map (cellMap m c) muSq Set.univ = 1 := by
    rw [Measure.map_apply (measurable_cellMap m c) MeasurableSet.univ, Set.preimage_univ, muSq_univ]
  rw [hmap, mul_one] at h
  exact h

private lemma gridCell_disjoint {m : ℕ} (hm : 1 ≤ m) :
    Pairwise (Function.onFun Disjoint (gridCell m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  intro c1 c2 hne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro pt h1 h2
  apply hne
  ext
  have hmod : c1.val % m = c2.val % m := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : (((c1.val % m) + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((c2.val % m : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm_pos.le
      linarith [h1.1.2, h2.1.1]
    · have : (((c2.val % m) + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((c1.val % m : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hm_pos.le
      linarith [h2.1.2, h1.1.1]
  have hdiv : c1.val / m = c2.val / m := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : (((c1.val / m) + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((c2.val / m : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm_pos.le
      linarith [h1.2.2, h2.2.1]
    · have : (((c2.val / m) + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((c1.val / m : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hm_pos.le
      linarith [h2.2.2, h1.2.1]
  have e1 := Nat.div_add_mod c1.val m
  have e2 := Nat.div_add_mod c2.val m
  rw [hdiv, hmod] at e1
  omega

private lemma gridCell_union_eq {m : ℕ} (hm : 1 ≤ m) :
    (⋃ c : Fin (m * m), gridCell m c) = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ico, gridCell]
  constructor
  · rintro ⟨c, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hcol : c.val % m + 1 ≤ m := Nat.mod_lt c.val (by omega)
    have hrow : c.val / m + 1 ≤ m := by
      have : c.val / m < m := Nat.div_lt_of_lt_mul c.isLt
      omega
    refine ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hx1,
        lt_of_lt_of_le hx2 ((div_le_one hm_pos).mpr (by exact_mod_cast hcol))⟩,
      ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hy1,
        lt_of_lt_of_le hy2 ((div_le_one hm_pos).mpr (by exact_mod_cast hrow))⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    let j := ⌊(m : ℝ) * x⌋₊
    let i := ⌊(m : ℝ) * y⌋₊
    have hj_lt : j < m := by
      rw [Nat.floor_lt (mul_nonneg hm_pos.le hx1)]
      nlinarith
    have hi_lt : i < m := by
      rw [Nat.floor_lt (mul_nonneg hm_pos.le hy1)]
      nlinarith
    have hij_lt : i * m + j < m * m := by nlinarith
    let c : Fin (m * m) := ⟨i * m + j, hij_lt⟩
    have hc_mod : c.val % m = j := by
      change (i * m + j) % m = j
      rw [Nat.mul_add_mod_of_lt hj_lt]
    have hc_div : c.val / m = i := by
      change (i * m + j) / m = i
      rw [Nat.mul_comm i m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj_lt, add_zero]
    refine ⟨c, ?_, ?_⟩
    · rw [hc_mod]
      refine ⟨(div_le_iff₀ hm_pos).mpr ?_, (lt_div_iff₀ hm_pos).mpr ?_⟩
      · have := Nat.floor_le (mul_nonneg hm_pos.le hx1); linarith
      · have := Nat.lt_floor_add_one ((m : ℝ) * x); push_cast; linarith
    · rw [hc_div]
      refine ⟨(div_le_iff₀ hm_pos).mpr ?_, (lt_div_iff₀ hm_pos).mpr ?_⟩
      · have := Nat.floor_le (mul_nonneg hm_pos.le hy1); linarith
      · have := Nat.lt_floor_add_one ((m : ℝ) * y); push_cast; linarith

private lemma muSq_Ico_sq_eq_one :
    muSq (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1 := by
  have hsub : Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 ⊆ unitSquare :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
  rw [muSq, Measure.restrict_apply (measurableSet_Ico.prod measurableSet_Ico),
    Set.inter_eq_left.mpr hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  norm_num

private lemma measure_pi_smul_const {k : ℕ} (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (ν : Measure Point) [IsFiniteMeasure ν] :
    Measure.pi (fun _ : Fin k => a • ν) = (a ^ k) • Measure.pi (fun _ : Fin k => ν) := by
  have : IsFiniteMeasure (a • ν) :=
    ⟨by simp [ENNReal.mul_lt_top ha.lt_top (measure_lt_top ν _)]⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private def assignBox {N m : ℕ} (α : Fin N → Fin (m * m)) : Set (Fin N → Point) :=
  Set.univ.pi (fun u => gridCell m (α u))

private lemma assignBox_measurable {N m : ℕ} (α : Fin N → Fin (m * m)) :
    MeasurableSet (assignBox α) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico.prod measurableSet_Ico

private lemma assignBox_disjoint {N m : ℕ} (hm : 1 ≤ m) :
    Pairwise (Function.onFun Disjoint (assignBox (N := N) (m := m))) := by
  intro α1 α2 hne
  have hex : ∃ u : Fin N, α1 u ≠ α2 u := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨u, hu⟩
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact Set.disjoint_left.mp (gridCell_disjoint hm hu) (hp1 u (Set.mem_univ u)) (hp2 u (Set.mem_univ u))

private lemma assignBox_biUnion_ae_univ {N m : ℕ} (hm : 1 ≤ m) :
    (⋃ α ∈ (Finset.univ : Finset (Fin N → Fin (m * m))), assignBox α) =ᵐ[lawPi N] Set.univ := by
  have hunion : (⋃ α ∈ (Finset.univ : Finset (Fin N → Fin (m * m))), assignBox α) =
      Set.univ.pi (fun _ : Fin N => Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    ext p
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, assignBox, Set.mem_univ_pi]
    constructor
    · rintro ⟨α, hα⟩ u
      rw [← gridCell_union_eq hm]
      exact Set.mem_iUnion.mpr ⟨α u, hα u⟩
    · intro hp
      have hch : ∀ u, ∃ c : Fin (m * m), p u ∈ gridCell m c := fun u =>
        Set.mem_iUnion.mp (by rw [gridCell_union_eq hm]; exact hp u)
      exact ⟨fun u => Classical.choose (hch u), fun u => Classical.choose_spec (hch u)⟩
  rw [hunion]
  have hmeas : lawPi N (Set.univ.pi (fun _ : Fin N => Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) = 1 := by
    rw [lawPi, Measure.pi_pi]
    simp [muSq_Ico_sq_eq_one]
  rw [MeasureTheory.ae_eq_univ]
  rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Ico.prod measurableSet_Ico) (measure_ne_top _ _)]
  rw [measure_univ, hmeas, tsub_self]

private lemma integral_assignBox_subtour {N m : ℕ} (hm : 1 ≤ m)
    (α : Fin N → Fin (m * m)) (c : Fin (m * m)) :
    (∫ p in assignBox α, optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) ∂(lawPi N)) =
      (((m : ℝ) ^ 2)⁻¹) ^ N * (m : ℝ)⁻¹ * expLen (cellCount α c) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinv2_nn : 0 ≤ (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := mul_nonneg (inv_nonneg.mpr hm_pos.le) (inv_nonneg.mpr hm_pos.le)
  have hres : (lawPi N).restrict (assignBox α) =
      Measure.pi (fun u : Fin N => muSq.restrict (gridCell m (α u))) := by
    unfold lawPi assignBox
    exact Measure.restrict_pi_pi (fun _ : Fin N => muSq) (fun u => gridCell m (α u))
  rw [hres]
  let P : Fin N → Prop := fun u => α u = c
  let ν : Fin N → Measure Point := fun u => muSq.restrict (gridCell m (α u))
  haveI : ∀ u : Fin N, IsFiniteMeasure (ν u) := fun u =>
    ⟨by
      simp only [ν, Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top muSq Set.univ)⟩
  have hmp_split := measurePreserving_piEquivPiSubtypeProd ν P
  let e : Fin (cellCount α c) ≃ {u : Fin N // P u} := cellEquiv α c
  let g : (({u : Fin N // P u} → Point) × ({u : Fin N // ¬ P u} → Point)) → ℝ :=
    fun z => optCycle (cellCount α c) (fun i => z.1 (e i))
  have hcomp : (fun p : Fin N → Point => optCycle (cellCount α c) (fun i => p (e i).val)) =
      fun p => g (MeasurableEquiv.piEquivPiSubtypeProd _ P p) := by funext p; rfl
  rw [hcomp, hmp_split.integral_comp' g]
  have hint_g : Integrable g ((Measure.pi fun u : {u : Fin N // P u} => ν u.val).prod
      (Measure.pi fun u : {u : Fin N // ¬ P u} => ν u.val)) := by
    have hcont : Continuous g :=
      (continuous_optCycle _).comp (continuous_pi fun i => (continuous_apply (e i)).comp continuous_fst)
    have hfin : IsFiniteMeasure ((Measure.pi fun u : {u : Fin N // P u} => ν u.val).prod
        (Measure.pi fun u : {u : Fin N // ¬ P u} => ν u.val)) := inferInstance
    have hbd : ∀ᵐ z ∂((Measure.pi fun u : {u : Fin N // P u} => ν u.val).prod
        (Measure.pi fun u : {u : Fin N // ¬ P u} => ν u.val)),
        ‖g z‖ ≤ 4 * Real.sqrt (cellCount α c : ℝ) + 4 := by
      have h1 : ∀ᵐ x ∂(Measure.pi fun u : {u : Fin N // P u} => ν u.val),
          ∀ u : {u : Fin N // P u}, x u ∈ unitSquare := by
        rw [ae_all_iff]
        intro u
        rw [ae_iff]
        have hset : {x : {u : Fin N // P u} → Point | ¬ x u ∈ unitSquare} =
            Set.univ.pi (Function.update (fun _ => (Set.univ : Set Point)) u unitSquareᶜ) := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
          constructor
          · intro hu v
            by_cases hv : v = u
            · subst hv; simpa using hu
            · simp [Function.update_of_ne hv]
          · intro h; simpa using h u
        rw [hset, Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        have hms : MeasurableSet (unitSquareᶜ) := (measurableSet_Icc.prod measurableSet_Icc).compl
        simp only [Function.update_self, ν, Measure.restrict_apply hms]
        have hdisj : unitSquareᶜ ∩ gridCell m (α u.val) = ∅ := by
          ext pt; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hnot hmem; exact hnot (gridCell_subset_unitSquare hm (α u.val) hmem)
        rw [hdisj, measure_empty]
      have hprod_ae : ∀ᵐ z ∂((Measure.pi fun u : {u : Fin N // P u} => ν u.val).prod
          (Measure.pi fun u : {u : Fin N // ¬ P u} => ν u.val)),
          ∀ u : {u : Fin N // P u}, z.1 u ∈ unitSquare :=
        Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [hprod_ae] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (optCycle_nonneg _ _)]
      exact optCycle_le_strip _ fun i => hz (e i)
    exact Integrable.of_bound hcont.aestronglyMeasurable _ hbd
  rw [integral_prod g hint_g]
  simp only [g, integral_const, smul_eq_mul]
  -- Evaluate measure of the complement factor
  have hcompl_meas : (Measure.pi fun u : {u : Fin N // ¬ P u} => ν u.val).real Set.univ =
      (((m : ℝ) ^ 2)⁻¹) ^ (N - cellCount α c) := by
    have huniv : (Set.univ : Set ({u : Fin N // ¬ P u} → Point)) = Set.univ.pi (fun _ => Set.univ) := by
      ext; simp
    rw [measureReal_def, huniv, Measure.pi_pi]
    have heach : ∀ u : {u : Fin N // ¬ P u}, ν u.val Set.univ = ENNReal.ofReal ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
      intro u
      simp only [ν, Measure.restrict_apply_univ]
      exact muSq_gridCell m hm (α u.val)
    simp only [heach, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card {u : Fin N // ¬ P u} = N - cellCount α c := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype]
      rfl
    rw [hcard, ENNReal.toReal_pow, ENNReal.toReal_ofReal hinv2_nn]
    congr 1
    ring
  rw [hcompl_meas, integral_const_mul]
  -- Reindex the P-factor along e : Fin (cellCount α c) ≃ {u // P u}
  have hν_eq : (fun u : {u : Fin N // P u} => ν u.val) =
      fun _ => muSq.restrict (gridCell m c) := by
    funext u
    have hu : α u.val = c := u.property
    simp only [ν, hu]
  rw [hν_eq]
  have hmp_reidx := measurePreserving_piCongrLeft (fun _ : Fin (cellCount α c) => muSq.restrict (gridCell m c)) e.symm
  have hreidx : (fun x : {u : Fin N // P u} → Point => optCycle (cellCount α c) (fun i => x (e i))) =
      fun x => optCycle (cellCount α c) (MeasurableEquiv.piCongrLeft (fun _ => Point) e.symm x) := by
    funext x; congr 1; funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [hreidx, hmp_reidx.integral_comp' (optCycle (cellCount α c))]
  -- Push forward along cellMap m c
  have hcell_eq := muSq_restrict_gridCell hm c
  have hpi_eq : Measure.pi (fun _ : Fin (cellCount α c) => muSq.restrict (gridCell m c)) =
      (ENNReal.ofReal ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) ^ cellCount α c) •
        Measure.map (fun q : Fin (cellCount α c) → Point => fun i => cellMap m c (q i))
          (lawPi (cellCount α c)) := by
    simp_rw [hcell_eq]
    have hfin_map : IsFiniteMeasure (Measure.map (cellMap m c) muSq) :=
      ⟨by rw [Measure.map_apply (measurable_cellMap m c) MeasurableSet.univ, Set.preimage_univ, muSq_univ]; exact ENNReal.one_lt_top⟩
    rw [measure_pi_smul_const _ ENNReal.ofReal_ne_top]
    congr 1
    exact (Measure.pi_map_pi (fun _ => (measurable_cellMap m c).aemeasurable)).symm
  rw [hpi_eq, integral_smul_measure, smul_eq_mul]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hinv2_nn]
  have hmap_int :
      ∫ y, optCycle (cellCount α c) y ∂Measure.map (fun q i => cellMap m c (q i)) (lawPi (cellCount α c)) =
      ∫ q, optCycle (cellCount α c) (fun i => cellMap m c (q i)) ∂(lawPi (cellCount α c)) := by
    refine integral_map ?_ (continuous_optCycle _).aestronglyMeasurable
    exact (continuous_pi fun i => (continuous_cellMap m c).comp (continuous_apply i)).measurable.aemeasurable
  rw [hmap_int]
  have hscale : (fun q : Fin (cellCount α c) → Point => optCycle (cellCount α c) (fun i => cellMap m c (q i))) =
      fun q => (m : ℝ)⁻¹ * optCycle (cellCount α c) q := by
    funext q
    exact optCycle_affine _ _ (m : ℝ)⁻¹ (inv_nonneg.mpr hm_pos.le) q
  rw [hscale, integral_const_mul]
  have hk_le : cellCount α c ≤ N := by
    calc cellCount α c ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := by simp
  have hpow : (((m : ℝ) ^ 2)⁻¹) ^ (N - cellCount α c) * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) ^ cellCount α c =
      (((m : ℝ) ^ 2)⁻¹) ^ N := by
    have hsq : (m : ℝ)⁻¹ * (m : ℝ)⁻¹ = ((m : ℝ) ^ 2)⁻¹ := by ring
    rw [hsq, ← pow_add, Nat.sub_add_cancel hk_le]
  calc (((m : ℝ) ^ 2)⁻¹) ^ (N - cellCount α c) *
        (((m : ℝ)⁻¹ * (m : ℝ)⁻¹) ^ cellCount α c * ((m : ℝ)⁻¹ * expLen (cellCount α c)))
      = ((((m : ℝ) ^ 2)⁻¹) ^ (N - cellCount α c) * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) ^ cellCount α c) *
        (m : ℝ)⁻¹ * expLen (cellCount α c) := by ring
    _ = (((m : ℝ) ^ 2)⁻¹) ^ N * (m : ℝ)⁻¹ * expLen (cellCount α c) := by rw [hpow]

private lemma expLen_subadd_grid (N m : ℕ) (hm : 1 ≤ m) :
    expLen N ≤
      (m : ℝ)⁻¹ * ∑ c : Fin (m * m),
        ((((m : ℝ) ^ 2)⁻¹) ^ N * ∑ α : Fin N → Fin (m * m), expLen (cellCount α c)) +
      (5 * (m : ℝ) + 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsplit : expLen N = ∑ α : Fin N → Fin (m * m), ∫ p in assignBox α, optCycle N p ∂(lawPi N) := by
    have h1 : expLen N = ∫ p in (Set.univ : Set (Fin N → Point)), optCycle N p ∂(lawPi N) := by
      simp [expLen]
    rw [h1, ← setIntegral_congr_set (assignBox_biUnion_ae_univ hm)]
    exact integral_biUnion_finset Finset.univ
      (fun α _ => assignBox_measurable α)
      (fun α1 _ α2 _ hne => assignBox_disjoint hm hne)
      (fun α _ => (optCycle_integrable N).integrableOn)
  have hbox_le : ∀ α : Fin N → Fin (m * m),
      (∫ p in assignBox α, optCycle N p ∂(lawPi N)) ≤
        (∑ c : Fin (m * m), (((m : ℝ) ^ 2)⁻¹) ^ N * (m : ℝ)⁻¹ * expLen (cellCount α c)) +
        (lawPi N).real (assignBox α) * (5 * (m : ℝ) + 2) := by
    intro α
    have hsub_int : ∀ c : Fin (m * m),
        IntegrableOn (fun p : Fin N → Point => optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val))
          (assignBox α) (lawPi N) := by
      intro c
      have hcont : Continuous (fun p : Fin N → Point => optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val)) :=
        (continuous_optCycle _).comp (continuous_pi fun i => continuous_apply (cellEquiv α c i).val)
      have hbd : ∀ᵐ p ∂((lawPi N).restrict (assignBox α)),
          ‖optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val)‖ ≤
          4 * Real.sqrt (cellCount α c : ℝ) + 4 := by
        filter_upwards [ae_restrict_mem (assignBox_measurable α)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (optCycle_nonneg _ _)]
        exact optCycle_le_strip _ fun i => gridCell_subset_unitSquare hm _ (hp _ (Set.mem_univ _))
      exact Integrable.of_bound hcont.aestronglyMeasurable _ hbd
    have hae : ∀ᵐ p ∂((lawPi N).restrict (assignBox α)),
        optCycle N p ≤
          (∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val)) +
          (5 * (m : ℝ) + 2) := by
      filter_upwards [ae_restrict_mem (assignBox_measurable α)] with p hp
      exact optCycle_le_grid_stitch hm α p fun u => hp u (Set.mem_univ u)
    have hrhs_int : IntegrableOn
        (fun p : Fin N → Point =>
          (∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val)) +
          (5 * (m : ℝ) + 2))
        (assignBox α) (lawPi N) :=
      (integrable_finsetSum Finset.univ fun c _ => hsub_int c).add (integrable_const _)
    calc ∫ p in assignBox α, optCycle N p ∂(lawPi N)
        ≤ ∫ p in assignBox α,
            ((∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val)) +
              (5 * (m : ℝ) + 2)) ∂(lawPi N) :=
          integral_mono_ae (optCycle_integrable N).integrableOn hrhs_int hae
      _ = (∫ p in assignBox α,
            ∑ c : Fin (m * m), optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) ∂(lawPi N)) +
          (∫ _p in assignBox α, (5 * (m : ℝ) + 2) ∂(lawPi N)) :=
          integral_add (integrable_finsetSum Finset.univ fun c _ => hsub_int c) (integrable_const _)
      _ = (∑ c : Fin (m * m), ∫ p in assignBox α,
            optCycle (cellCount α c) (fun i => p (cellEquiv α c i).val) ∂(lawPi N)) +
          (lawPi N).real (assignBox α) * (5 * (m : ℝ) + 2) := by
          rw [integral_finsetSum Finset.univ fun c _ => hsub_int c]
          simp [integral_const, measureReal_def]
      _ = (∑ c : Fin (m * m), (((m : ℝ) ^ 2)⁻¹) ^ N * (m : ℝ)⁻¹ * expLen (cellCount α c)) +
          (lawPi N).real (assignBox α) * (5 * (m : ℝ) + 2) := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => integral_assignBox_subtour hm α c
  have hsum_meas : (∑ α : Fin N → Fin (m * m), (lawPi N).real (assignBox α)) = 1 := by
    have h1 : (∑ α : Fin N → Fin (m * m), (lawPi N).real (assignBox α)) =
        ∫ _p in (⋃ α ∈ (Finset.univ : Finset (Fin N → Fin (m * m))), assignBox α), (1 : ℝ) ∂(lawPi N) := by
      rw [integral_biUnion_finset Finset.univ
        (fun α _ => assignBox_measurable α)
        (fun α1 _ α2 _ hne => assignBox_disjoint hm hne)
        (fun α _ => (integrable_const (1 : ℝ)).integrableOn)]
      simp [integral_const, measureReal_def]
    rw [h1, setIntegral_congr_set (assignBox_biUnion_ae_univ hm)]
    simp [measureReal_def]
  calc expLen N
      = ∑ α : Fin N → Fin (m * m), ∫ p in assignBox α, optCycle N p ∂(lawPi N) := hsplit
    _ ≤ ∑ α : Fin N → Fin (m * m),
          ((∑ c : Fin (m * m), (((m : ℝ) ^ 2)⁻¹) ^ N * (m : ℝ)⁻¹ * expLen (cellCount α c)) +
            (lawPi N).real (assignBox α) * (5 * (m : ℝ) + 2)) :=
        Finset.sum_le_sum fun α _ => hbox_le α
    _ = (∑ α : Fin N → Fin (m * m),
          ∑ c : Fin (m * m), (((m : ℝ) ^ 2)⁻¹) ^ N * (m : ℝ)⁻¹ * expLen (cellCount α c)) +
        (∑ α : Fin N → Fin (m * m), (lawPi N).real (assignBox α)) * (5 * (m : ℝ) + 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (m : ℝ)⁻¹ * ∑ c : Fin (m * m),
          ((((m : ℝ) ^ 2)⁻¹) ^ N * ∑ α : Fin N → Fin (m * m), expLen (cellCount α c)) +
        (5 * (m : ℝ) + 2) := by
        rw [hsum_meas, one_mul, Finset.sum_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring

/-! ## Section 5: Uniform average moments on `Fin N → Fin M` and rate bound -/

private noncomputable def unifAvg {N M : ℕ} (g : (Fin N → Fin M) → ℝ) : ℝ :=
  (((M : ℝ) ^ N)⁻¹) * ∑ α : Fin N → Fin M, g α

private lemma unifAvg_const {N M : ℕ} (hM : 1 ≤ M) (a : ℝ) :
    unifAvg (N := N) (M := M) (fun _ => a) = a := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  unfold unifAvg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  field_simp [hM_ne]

private lemma unifAvg_add {N M : ℕ} (g1 g2 : (Fin N → Fin M) → ℝ) :
    unifAvg (fun α => g1 α + g2 α) = unifAvg g1 + unifAvg g2 := by
  unfold unifAvg
  rw [Finset.sum_add_distrib, mul_add]

private lemma unifAvg_mul_const {N M : ℕ} (a : ℝ) (g : (Fin N → Fin M) → ℝ) :
    unifAvg (fun α => a * g α) = a * unifAvg g := by
  unfold unifAvg
  rw [← Finset.mul_sum]
  ring

private lemma unifAvg_mono {N M : ℕ} {g1 g2 : (Fin N → Fin M) → ℝ}
    (h : ∀ α, g1 α ≤ g2 α) : unifAvg g1 ≤ unifAvg g2 := by
  unfold unifAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => h α) (by positivity)

private lemma unifAvg_coord {N M : ℕ} (hM : 1 ≤ M) (u : Fin N) (h : Fin M → ℝ) :
    unifAvg (fun α : Fin N → Fin M => h (α u)) = (M : ℝ)⁻¹ * ∑ a : Fin M, h a := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  let e : (Fin N → Fin M) ≃ Fin M × ({v : Fin N // v ≠ u} → Fin M) :=
    { toFun := fun α => (α u, fun v => α v.val)
      invFun := fun p v => if hv : v = u then p.1 else p.2 ⟨v, hv⟩
      left_inv := fun α => by
        funext v; by_cases hv : v = u <;> simp [hv]
      right_inv := fun ⟨a, f⟩ => by
        ext
        · simp
        · rename_i v; simp [v.property] }
  have hsum : ∑ α : Fin N → Fin M, h (α u) =
      (∑ a : Fin M, h a) * (M : ℝ) ^ (N - 1) := by
    rw [Fintype.sum_equiv e (fun α => h (α u)) (fun p => h p.1) (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have hcard : Fintype.card {v : Fin N // v ≠ u} = N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hcard, ← Finset.mul_sum, Nat.cast_pow]
    ring
  unfold unifAvg
  rw [hsum]
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 u)
  have hpow : (M : ℝ) ^ N = (M : ℝ) * (M : ℝ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  rw [hpow]
  field_simp [hM_ne]

private lemma unifAvg_two_coords {N M : ℕ} (hM : 1 ≤ M) {u v : Fin N} (huv : u ≠ v)
    (h1 h2 : Fin M → ℝ) :
    unifAvg (fun α : Fin N → Fin M => h1 (α u) * h2 (α v)) =
      ((M : ℝ)⁻¹ * ∑ a : Fin M, h1 a) * ((M : ℝ)⁻¹ * ∑ b : Fin M, h2 b) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  let e : (Fin N → Fin M) ≃ (Fin M × Fin M) × ({w : Fin N // w ≠ u ∧ w ≠ v} → Fin M) :=
    { toFun := fun α => ((α u, α v), fun w => α w.val)
      invFun := fun p w =>
        if hwu : w = u then p.1.1
        else if hwv : w = v then p.1.2
        else p.2 ⟨w, hwu, hwv⟩
      left_inv := fun α => by
        funext w
        by_cases hwu : w = u
        · simp [hwu]
        · by_cases hwv : w = v
          · subst hwv; simp [hwu]
          · simp [hwu, hwv]
      right_inv := fun ⟨⟨a, b⟩, f⟩ => by
        ext
        · simp
        · simp [huv.symm]
        · rename_i w; simp [w.property.1, w.property.2] }
  have hcard : Fintype.card {w : Fin N // w ≠ u ∧ w ≠ v} = N - 2 := by
    have h1 : Fintype.card {w : Fin N // w ≠ u ∧ w ≠ v} =
        ((Finset.univ.erase u).erase v).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext w
      simp [and_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  have hN2 : 2 ≤ N := by
    have hcard_fin : 2 ≤ Fintype.card (Fin N) := by
      have : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair huv
      exact this ▸ Finset.card_le_univ _
    simpa using hcard_fin
  have hsum : ∑ α : Fin N → Fin M, h1 (α u) * h2 (α v) =
      (∑ a : Fin M, h1 a) * (∑ b : Fin M, h2 b) * (M : ℝ) ^ (N - 2) := by
    rw [Fintype.sum_equiv e (fun α => h1 (α u) * h2 (α v)) (fun p => h1 p.1.1 * h2 p.1.2) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      hcard, Nat.cast_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  unfold unifAvg
  rw [hsum]
  have hpow : (M : ℝ) ^ N = (M : ℝ) * (M : ℝ) * (M : ℝ) ^ (N - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN2, pow_add, pow_two]
    ring
  rw [hpow]
  field_simp [hM_ne]

private lemma unifAvg_cellCount {N M : ℕ} (hM : 1 ≤ M) (c : Fin M) :
    unifAvg (fun α : Fin N → Fin M => (cellCount α c : ℝ)) = (N : ℝ) / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hrew : (fun α : Fin N → Fin M => (cellCount α c : ℝ)) =
      fun α => ∑ u : Fin N, if α u = c then (1 : ℝ) else 0 := by
    funext α
    simp [cellCount, Finset.sum_boole]
  rw [hrew]
  unfold unifAvg
  rw [Finset.sum_comm, Finset.mul_sum]
  have heach : ∀ u : Fin N,
      ((M : ℝ) ^ N)⁻¹ * ∑ α : Fin N → Fin M, (if α u = c then (1 : ℝ) else 0) = (M : ℝ)⁻¹ := by
    intro u
    have := unifAvg_coord (N := N) (M := M) hM u (fun a => if a = c then (1 : ℝ) else 0)
    simp only [unifAvg, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at this
    exact this
  simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

private lemma unifAvg_cellCount_var_le {N M : ℕ} (hM : 1 ≤ M) (c : Fin M) :
    unifAvg (fun α : Fin N → Fin M => ((cellCount α c : ℝ) - (N : ℝ) / (M : ℝ)) ^ 2) ≤
      (N : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let g : Fin M → ℝ := fun a => (if a = c then (1 : ℝ) else 0) - (M : ℝ)⁻¹
  have hg_sum : ∑ a : Fin M, g a = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
    ring
  have hg_sq_sum : (M : ℝ)⁻¹ * ∑ a : Fin M, (g a) ^ 2 ≤ (M : ℝ)⁻¹ := by
    have hexp : ∑ a : Fin M, (g a) ^ 2 = 1 - (M : ℝ)⁻¹ := by
      have h1 : ∀ a : Fin M, (g a) ^ 2 =
          (if a = c then (1 : ℝ) else 0) - 2 * (M : ℝ)⁻¹ * (if a = c then (1 : ℝ) else 0) +
          ((M : ℝ)⁻¹) ^ 2 := by
        intro a; by_cases ha : a = c <;> (simp [g, ha]; try ring)
      simp_rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
      ring
    rw [hexp]
    have hnn : 0 ≤ ((M : ℝ)⁻¹) ^ 2 := sq_nonneg _
    nlinarith [inv_pos.mpr hM_pos]
  have hrew : ∀ α : Fin N → Fin M,
      ((cellCount α c : ℝ) - (N : ℝ) / (M : ℝ)) ^ 2 =
        ∑ u : Fin N, ∑ v : Fin N, g (α u) * g (α v) := by
    intro α
    have hdiff : (cellCount α c : ℝ) - (N : ℝ) / (M : ℝ) = ∑ u : Fin N, g (α u) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, cellCount, Finset.sum_boole, div_eq_mul_inv]
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  simp_rw [hrew]
  unfold unifAvg
  rw [Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ u : Fin N,
      ((M : ℝ) ^ N)⁻¹ * ∑ α : Fin N → Fin M, ∑ v : Fin N, g (α u) * g (α v) ≤ (M : ℝ)⁻¹ := by
    intro u
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ v : Fin N,
        ((M : ℝ) ^ N)⁻¹ * ∑ α : Fin N → Fin M, g (α u) * g (α v) =
          if v = u then (M : ℝ)⁻¹ * ∑ a : Fin M, (g a) ^ 2 else 0 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        simp only [ite_true]
        have hsq := unifAvg_coord (N := N) (M := M) hM v (fun a => (g a) ^ 2)
        simpa only [unifAvg, sq] using hsq
      · simp only [hvu, ite_false]
        have hcross := unifAvg_two_coords (N := N) (M := M) hM (Ne.symm hvu) g g
        simp only [unifAvg, hg_sum, mul_zero] at hcross
        exact hcross
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg_sq_sum
  calc ∑ u : Fin N, ((M : ℝ) ^ N)⁻¹ * ∑ α : Fin N → Fin M, ∑ v : Fin N, g (α u) * g (α v)
      ≤ ∑ _u : Fin N, (M : ℝ)⁻¹ := Finset.sum_le_sum fun u _ => hinner u
    _ = (N : ℝ) / (M : ℝ) := by simp [div_eq_mul_inv]

private lemma unifAvg_sq_shift_le {N M : ℕ} (hM : 1 ≤ M) (c : Fin M) (r : ℝ) :
    unifAvg (fun α : Fin N → Fin M => ((cellCount α c : ℝ) - r) ^ 2) ≤
      (N : ℝ) / (M : ℝ) + ((N : ℝ) / (M : ℝ) - r) ^ 2 := by
  let μ : ℝ := (N : ℝ) / (M : ℝ)
  have hrew : (fun α : Fin N → Fin M => ((cellCount α c : ℝ) - r) ^ 2) =
      fun α => ((cellCount α c : ℝ) - μ) ^ 2 + 2 * (μ - r) * ((cellCount α c : ℝ) - μ) + (μ - r) ^ 2 := by
    funext α; ring
  rw [hrew, unifAvg_add, unifAvg_add, unifAvg_const hM, unifAvg_mul_const]
  have hzero : unifAvg (fun α : Fin N → Fin M => (cellCount α c : ℝ) - μ) = 0 := by
    have hsub : (fun α : Fin N → Fin M => (cellCount α c : ℝ) - μ) =
        fun α => (cellCount α c : ℝ) + (-μ) := by funext α; ring
    rw [hsub, unifAvg_add, unifAvg_cellCount hM c, unifAvg_const hM]
    dsimp [μ]; ring
  rw [hzero, mul_zero, add_zero]
  linarith [unifAvg_cellCount_var_le (N := N) (M := M) hM c]

private lemma unifAvg_sq_le_unifAvg_sq {N M : ℕ} (hM : 1 ≤ M) (g : (Fin N → Fin M) → ℝ) :
    (unifAvg g) ^ 2 ≤ unifAvg (fun α => (g α) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpow_pos : (0 : ℝ) < (M : ℝ) ^ N := pow_pos hM_pos N
  unfold unifAvg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Fin M))
    (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at hcs
  rw [mul_pow]
  have hinv_sq : (((M : ℝ) ^ N)⁻¹) ^ 2 * ((M : ℝ) ^ N) = ((M : ℝ) ^ N)⁻¹ := by
    field_simp [hpow_pos.ne']
  calc (((M : ℝ) ^ N)⁻¹) ^ 2 * (∑ α : Fin N → Fin M, g α) ^ 2
      ≤ (((M : ℝ) ^ N)⁻¹) ^ 2 * ((M : ℝ) ^ N * ∑ α : Fin N → Fin M, (g α) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (((M : ℝ) ^ N)⁻¹ ^ 2 * (M : ℝ) ^ N) * ∑ α : Fin N → Fin M, (g α) ^ 2 := by ring
    _ = ((M : ℝ) ^ N)⁻¹ * ∑ α : Fin N → Fin M, (g α) ^ 2 := by rw [hinv_sq]

private lemma unifAvg_sqrt_abs_le {N M : ℕ} (hM : 1 ≤ M) (c : Fin M) (r : ℝ) :
    unifAvg (fun α : Fin N → Fin M => Real.sqrt |(cellCount α c : ℝ) - r|) ≤
      Real.sqrt (Real.sqrt ((N : ℝ) / (M : ℝ) + ((N : ℝ) / (M : ℝ) - r) ^ 2)) := by
  have h1 : (unifAvg (fun α : Fin N → Fin M => Real.sqrt |(cellCount α c : ℝ) - r|)) ^ 2 ≤
      unifAvg (fun α : Fin N → Fin M => |(cellCount α c : ℝ) - r|) := by
    have hcs := unifAvg_sq_le_unifAvg_sq hM (fun α : Fin N → Fin M => Real.sqrt |(cellCount α c : ℝ) - r|)
    simpa [Real.sq_sqrt (abs_nonneg _)] using hcs
  have h2 : (unifAvg (fun α : Fin N → Fin M => |(cellCount α c : ℝ) - r|)) ^ 2 ≤
      (N : ℝ) / (M : ℝ) + ((N : ℝ) / (M : ℝ) - r) ^ 2 := by
    have hcs := unifAvg_sq_le_unifAvg_sq hM (fun α : Fin N → Fin M => |(cellCount α c : ℝ) - r|)
    simp only [sq_abs] at hcs
    exact hcs.trans (unifAvg_sq_shift_le hM c r)
  have h2_nn : 0 ≤ unifAvg (fun α : Fin N → Fin M => |(cellCount α c : ℝ) - r|) := by
    unfold unifAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h1_nn : 0 ≤ unifAvg (fun α : Fin N → Fin M => Real.sqrt |(cellCount α c : ℝ) - r|) := by
    unfold unifAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have h3 : unifAvg (fun α : Fin N → Fin M => |(cellCount α c : ℝ) - r|) ≤
      Real.sqrt ((N : ℝ) / (M : ℝ) + ((N : ℝ) / (M : ℝ) - r) ^ 2) :=
    (Real.le_sqrt h2_nn (by positivity)).mpr h2
  exact (Real.le_sqrt h1_nn (Real.sqrt_nonneg _)).mpr (h1.trans h3)

private lemma master_rate_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 9 * r ^ 3 ≤ N) :
    expLen N / Real.sqrt (N : ℝ) ≤
      expLen r / Real.sqrt (r : ℝ) + 8 / Real.sqrt (Real.sqrt (r : ℝ)) + 14 / Real.sqrt (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hN_pos_nat : 1 ≤ N := by
    have : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  set m : ℕ := Nat.sqrt (N / r)
  have hm_ge_3r : 3 * r ≤ m := by
    rw [Nat.le_sqrt]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]
    nlinarith
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hM1 : 1 ≤ m * m := by nlinarith
  have hm_sq_r_le : m * m * r ≤ N := by
    have h1 : m * m ≤ N / r := Nat.sqrt_le (N / r)
    exact (Nat.mul_le_mul_right r h1).trans (Nat.div_mul_le_self N r)
  have hN_lt : N < (m + 1) * (m + 1) * r := by
    have h1 : N / r < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (N / r)
    have h2 : N < (N / r + 1) * r := by
      have := Nat.lt_div_mul_add (by omega : 0 < r) (a := N)
      linarith
    have h3 : N / r + 1 ≤ (m + 1) * (m + 1) := h1
    nlinarith
  -- Bound m / √N ≤ 1 / √r
  have hm_div_sqrtN : (m : ℝ) / Real.sqrt (N : ℝ) ≤ 1 / Real.sqrt (r : ℝ) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_pos.mpr hr_pos), one_mul]
    rw [Real.le_sqrt (mul_nonneg hm_pos.le (Real.sqrt_nonneg _)) hN_pos.le, mul_pow,
      Real.sq_sqrt hr_pos.le]
    have : ((m * m * r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_sq_r_le
    push_cast at this
    nlinarith
  -- Bound μ = N / m^2 and (μ - r)^2
  let μ : ℝ := (N : ℝ) / ((m * m : ℕ) : ℝ)
  have hμ_ge : (r : ℝ) ≤ μ := by
    dsimp [μ]
    rw [le_div_iff₀ (by positivity)]
    have : ((m * m * r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_sq_r_le
    push_cast at this ⊢
    nlinarith
  have hμ_diff : μ - (r : ℝ) ≤ 1 := by
    dsimp [μ]
    have h1 : (N : ℝ) ≤ (((m + 1) * (m + 1) * r : ℕ) : ℝ) := by exact_mod_cast hN_lt.le
    have h2 : (3 * (r : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hm_ge_3r
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h3 : (N : ℝ) - (r : ℝ) * ((m : ℝ) ^ 2) ≤ (2 * (m : ℝ) + 1) * (r : ℝ) := by
      push_cast at h1; nlinarith
    have h4 : (2 * (m : ℝ) + 1) * (r : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hvar_bd : μ + (μ - (r : ℝ)) ^ 2 ≤ 3 * (r : ℝ) := by
    have hnn : 0 ≤ μ - (r : ℝ) := by linarith
    have hsq : (μ - (r : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  -- Apply expLen_subadd_grid
  have hsub := expLen_subadd_grid N m hm1
  have hcell_bd : ∀ c : Fin (m * m),
      (((m : ℝ) ^ 2)⁻¹) ^ N * ∑ α : Fin N → Fin (m * m), expLen (cellCount α c) ≤
        expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 7 := by
    intro c
    have heq_avg : (((m : ℝ) ^ 2)⁻¹) ^ N * ∑ α : Fin N → Fin (m * m), expLen (cellCount α c) =
        unifAvg (fun α : Fin N → Fin (m * m) => expLen (cellCount α c)) := by
      unfold unifAvg
      congr 1
      rw [Nat.cast_mul, ← sq, inv_pow]
    rw [heq_avg]
    calc unifAvg (fun α : Fin N → Fin (m * m) => expLen (cellCount α c))
        ≤ unifAvg (fun α : Fin N → Fin (m * m) =>
            expLen r + 4 * Real.sqrt |(cellCount α c : ℝ) - (r : ℝ)| + 7) :=
          unifAvg_mono fun α => expLen_diff_le (cellCount α c) r
      _ = expLen r + 4 * unifAvg (fun α : Fin N → Fin (m * m) =>
            Real.sqrt |(cellCount α c : ℝ) - (r : ℝ)|) + 7 := by
          rw [unifAvg_add, unifAvg_add, unifAvg_const hM1, unifAvg_const hM1, unifAvg_mul_const]
      _ ≤ expLen r + 4 * Real.sqrt (Real.sqrt (μ + (μ - (r : ℝ)) ^ 2)) + 7 := by
          have := unifAvg_sqrt_abs_le (N := N) (M := m * m) hM1 c (r : ℝ)
          linarith
      _ ≤ expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 7 := by
          have := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hvar_bd)
          linarith
  have hsum_bd :
      (m : ℝ)⁻¹ * ∑ c : Fin (m * m),
        ((((m : ℝ) ^ 2)⁻¹) ^ N * ∑ α : Fin N → Fin (m * m), expLen (cellCount α c)) ≤
      (m : ℝ) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 7) := by
    calc (m : ℝ)⁻¹ * ∑ c : Fin (m * m),
          ((((m : ℝ) ^ 2)⁻¹) ^ N * ∑ α : Fin N → Fin (m * m), expLen (cellCount α c))
        ≤ (m : ℝ)⁻¹ * ∑ _c : Fin (m * m), (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 7) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell_bd c) (inv_nonneg.mpr hm_pos.le)
      _ = (m : ℝ) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 7) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
          field_simp [hm_pos.ne']
  have hmain : expLen N ≤
      (m : ℝ) * expLen r + 4 * (m : ℝ) * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14 * (m : ℝ) := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hdiv : expLen N / Real.sqrt (N : ℝ) ≤
      ((m : ℝ) / Real.sqrt (N : ℝ)) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14) := by
    rw [div_le_iff₀ hsqrtN_pos]
    have : ((m : ℝ) / Real.sqrt (N : ℝ)) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14) *
        Real.sqrt (N : ℝ) =
        (m : ℝ) * expLen r + 4 * (m : ℝ) * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14 * (m : ℝ) := by
      field_simp [hsqrtN_pos.ne']
    linarith
  have hterm_nn : 0 ≤ expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14 := by
    have := expLen_nonneg r
    have := Real.sqrt_nonneg (Real.sqrt (3 * (r : ℝ)))
    linarith
  have hdiv2 :
      ((m : ℝ) / Real.sqrt (N : ℝ)) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14) ≤
      (1 / Real.sqrt (r : ℝ)) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14) :=
    mul_le_mul_of_nonneg_right hm_div_sqrtN hterm_nn
  have h4th : 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) / Real.sqrt (r : ℝ) ≤
      8 / Real.sqrt (Real.sqrt (r : ℝ)) := by
    have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    have hssr_pos : 0 < Real.sqrt (Real.sqrt (r : ℝ)) := Real.sqrt_pos.mpr hsr_pos
    rw [div_le_div_iff₀ hsr_pos hssr_pos]
    have hmul : Real.sqrt (Real.sqrt (3 * (r : ℝ))) * Real.sqrt (Real.sqrt (r : ℝ)) =
        Real.sqrt (Real.sqrt 3) * Real.sqrt (r : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_mul (Real.sqrt_nonneg 3),
        mul_assoc, Real.mul_self_sqrt hsr_pos.le]
    have hs3 : Real.sqrt (Real.sqrt 3) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [Real.sqrt_le_iff]
      norm_num
    nlinarith [hsr_pos]
  calc expLen N / Real.sqrt (N : ℝ)
      ≤ (1 / Real.sqrt (r : ℝ)) * (expLen r + 4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) + 14) :=
        hdiv.trans hdiv2
    _ = expLen r / Real.sqrt (r : ℝ) +
        4 * Real.sqrt (Real.sqrt (3 * (r : ℝ))) / Real.sqrt (r : ℝ) +
        14 / Real.sqrt (r : ℝ) := by ring
    _ ≤ expLen r / Real.sqrt (r : ℝ) + 8 / Real.sqrt (Real.sqrt (r : ℝ)) + 14 / Real.sqrt (r : ℝ) := by
        linarith

/-! ## Section 6: Convergence of `expLen (n + 1) / Real.sqrt (n + 1)` -/

private lemma exists_limit_expLen :
    ∃ β : ℝ, Tendsto (fun k : ℕ => expLen k / Real.sqrt (k : ℝ)) atTop (𝓝 β) := by
  let a : ℕ → ℝ := fun k => expLen k / Real.sqrt (k : ℝ)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => div_nonneg (expLen_nonneg k) (Real.sqrt_nonneg _)
  have ha_le : ∀ k, 1 ≤ k → a k ≤ 8 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt zero_le_one hk_pos.le]; exact_mod_cast hk
    have hst := expLen_le_strip k
    dsimp [a]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hk_pos)]
    have hk_le : 4 ≤ 4 * Real.sqrt (k : ℝ) := by linarith
    linarith
  let tailInf : ℕ → ℝ := fun M => sInf (a '' Set.Ici (M + 1))
  have htail_bddBelow : ∀ M, BddBelow (a '' Set.Ici (M + 1)) := by
    intro M; refine ⟨0, ?_⟩; rintro _ ⟨k, _, rfl⟩; exact ha_nn k
  have htail_nonempty : ∀ M, (a '' Set.Ici (M + 1)).Nonempty :=
    fun M => ⟨a (M + 1), M + 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have htail_le8 : ∀ M, tailInf M ≤ 8 := by
    intro M
    exact (csInf_le (htail_bddBelow M) ⟨M + 1, Set.mem_Ici.mpr le_rfl, rfl⟩).trans (ha_le (M + 1) (by omega))
  have htail_mono : Monotone tailInf := by
    intro M1 M2 hM
    refine csInf_le_csInf (htail_bddBelow M1) (htail_nonempty M2) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, le_trans (Nat.add_le_add_right hM 1) hk, rfl⟩
  let β : ℝ := sSup (Set.range tailInf)
  have hrange_bddAbove : BddAbove (Set.range tailInf) := by
    refine ⟨8, ?_⟩; rintro _ ⟨M, rfl⟩; exact htail_le8 M
  have hrange_ne : (Set.range tailInf).Nonempty := ⟨tailInf 0, 0, rfl⟩
  refine ⟨β, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  -- Lower bound: eventually β - ε < a N
  have hlt_sup : β - ε / 2 < β := by linarith
  obtain ⟨y, ⟨M0, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hrange_ne hlt_sup
  have hlower : ∀ N, M0 + 1 ≤ N → β - ε / 2 < a N := by
    intro N hN
    have hle : tailInf M0 ≤ a N := csInf_le (htail_bddBelow M0) ⟨N, hN, rfl⟩
    linarith
  -- Upper bound: pick large R and r ≥ R with a r < β + ε / 2
  obtain ⟨K, hK⟩ := exists_nat_gt (44 / ε)
  let R : ℕ := max 1 (K ^ 4)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have htailR_le : tailInf R ≤ β := le_csSup hrange_bddAbove ⟨R, rfl⟩
  have hlt_inf : tailInf R < β + ε / 2 := by linarith
  obtain ⟨x, ⟨r, hrR, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt (htail_nonempty R) hlt_inf
  have hrR' : R + 1 ≤ r := Set.mem_Ici.mp hrR
  have hr1 : 1 ≤ r := by omega
  have hr_ge_K4 : (K : ℝ) ^ 4 ≤ (r : ℝ) := by
    have : K ^ 4 ≤ r := (le_max_right 1 _).trans (by omega : R ≤ r)
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_trans (div_pos (by norm_num) hε) hK
  have hssr_ge : (K : ℝ) ≤ Real.sqrt (Real.sqrt (r : ℝ)) := by
    have hsr : (K : ℝ) ^ 2 ≤ Real.sqrt (r : ℝ) := by
      rw [Real.le_sqrt (sq_nonneg _) (Nat.cast_nonneg r)]
      nlinarith
    rw [Real.le_sqrt hK_pos.le (Real.sqrt_nonneg _)]
    exact hsr
  have hsr_ge : (K : ℝ) ≤ Real.sqrt (r : ℝ) := by
    have hsr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg r)]; exact_mod_cast hr1
    have hssr_le_sr : Real.sqrt (Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    linarith
  have herr_lt : 8 / Real.sqrt (Real.sqrt (r : ℝ)) + 14 / Real.sqrt (r : ℝ) < ε / 2 := by
    have h1 : 8 / Real.sqrt (Real.sqrt (r : ℝ)) ≤ 8 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_pos hssr_ge
    have h2 : 14 / Real.sqrt (r : ℝ) ≤ 14 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_pos hsr_ge
    have h3 : 22 / (K : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hK_pos]
      have hK' : 44 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      linarith
    have hsum : 8 / (K : ℝ) + 14 / (K : ℝ) = 22 / (K : ℝ) := by ring
    linarith
  refine ⟨max (M0 + 1) (9 * r ^ 3), fun N hN => ?_⟩
  have hN1 : M0 + 1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 9 * r ^ 3 ≤ N := (le_max_right _ _).trans hN
  have hlow := hlower N hN1
  have hup := (master_rate_bound hr1 hN2).trans_lt
    (by linarith : a r + 8 / Real.sqrt (Real.sqrt (r : ℝ)) + 14 / Real.sqrt (r : ℝ) < β + ε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.P_oeis_a073008_R1_H1

theorem OMA.solution : OMA.R_oeis_a073008_R1.H1 := by
  obtain ⟨β, hβ⟩ := OMA.P_oeis_a073008_R1_H1.exists_limit_expLen
  refine ⟨β, ?_⟩
  have hshift := hβ.comp (Filter.tendsto_add_atTop_nat 1)
  have hfun : (fun n : ℕ => OMA.S_oeis_a073008.expectedLength n / Real.sqrt (n + 1 : ℝ)) =
      (fun k : ℕ => OMA.P_oeis_a073008_R1_H1.expLen k / Real.sqrt (k : ℝ)) ∘ (fun n => n + 1) := by
    funext n
    simp [Function.comp, OMA.P_oeis_a073008_R1_H1.expLen_succ_eq]
  rw [hfun]
  exact hshift

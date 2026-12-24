import OMAReductions.R_mo_444983_R1_H3_R1
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Credit: @WahajAB.

Reduce to four scalar content statements. Only moments through twice
the smaller Durfee rank are tested. At each index the lower moments are
assumed matched. The first odd power can choose the orientation. For a
later odd power, the only proposed ambiguity lies on a specific linear
condition on the two consecutive odd moments.

The deduction uses integer diagonal lengths rather than representation
theory. Along either half-axis both diagonal lengths can only decrease.
Moving outward from a positive difference to a negative one uses at
least two units of the first length. This bounds the number of sign changes even
if the other shape is arbitrarily large. The proof below implements
polynomial separation by removing one sign change at a time.
-/
namespace OMA.R_mo_444983_R1_H3_R1_H2_R1

open Finset

/-- Weights need only increase on opposite nonzero signs. Multiplying
by the variable minus the first opposite site drops the budget by one. -/
private lemma sign_drop (S : Finset ℤ) (w : ℤ → ℕ) (N : ℕ) (a : ℤ → ℤ)
    (bd : ∀ i, w i ≤ N)
    (flip : ∀ i ∈ S, ∀ j ∈ S, i < j → a i ≠ 0 → a j ≠ 0 →
      ¬(0 < a i ↔ 0 < a j) → w i < w j)
    (mom : ∀ k : ℕ, k ≤ N → ∑ i ∈ S, a i * i^k = 0) :
    ∀ i ∈ S, a i = 0 := by
  induction N using Nat.strong_induction_on generalizing a w with
  | h N ih =>
    by_contra! bad
    let S₀ := S.filter fun i => a i ≠ 0
    have h₀ : S₀.Nonempty := by simpa [S₀, Finset.Nonempty] using bad
    let x := S₀.min' h₀
    have mx : x ∈ S₀ := min'_mem _ _
    obtain ⟨sx,nx⟩ := mem_filter.mp mx
    have sum0 : ∑ i ∈ S, a i = 0 := by simpa using mom 0 (Nat.zero_le _)
    let T := S₀.filter fun i => ¬(0 < a x ↔ 0 < a i)
    have ht : T.Nonempty := by
      by_contra hn
      have hs : ∀ i ∈ S, a i ≠ 0 → (0 < a x ↔ 0 < a i) := by
        intro i hi ni
        by_contra hn'
        exact hn ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi,ni⟩,hn'⟩⟩
      rcases lt_or_gt_of_ne nx with h|h
      · have hp : ∀ i ∈ S, a i ≤ 0 := by
          intro i hi
          by_contra! hp
          exact (hs i hi hp.ne').mpr hp |>.not_ge h.le
        exact nx ((sum_eq_zero_iff_of_nonpos hp).mp sum0 x sx)
      · have hp : ∀ i ∈ S, 0 ≤ a i := by
          intro i hi
          by_contra! hp
          exact ((hs i hi hp.ne).mp h).not_ge hp.le
        exact nx ((sum_eq_zero_iff_of_nonneg hp).mp sum0 x sx)
    let y := T.min' ht
    have my : y ∈ T := min'_mem _ _
    obtain ⟨my',hy⟩ := mem_filter.mp my
    obtain ⟨sy,ny⟩ := mem_filter.mp my'
    have xy : x < y := lt_of_le_of_ne (min'_le _ _ my') (by
      intro e
      exact hy (by rw [e]))
    have wxy := flip x sx y sy xy nx ny hy
    have first : ∀ i ∈ S, i < y → a i ≠ 0 → (0 < a x ↔ 0 < a i) := by
      intro i hi lt ni
      by_contra e
      exact lt.not_ge (min'_le T i (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,ni⟩,e⟩))
    let b := fun i => a i * (i - y)
    have drop : ∀ i ∈ S, ∀ j ∈ S, i < j → b i ≠ 0 → b j ≠ 0 →
        ¬(0 < b i ↔ 0 < b j) → w i - 1 < w j - 1 := by
      intro i si j sj ij bi bj opp
      have ni : a i ≠ 0 := left_ne_zero_of_mul bi
      have nj : a j ≠ 0 := left_ne_zero_of_mul bj
      have iy : i ≠ y := sub_ne_zero.mp (right_ne_zero_of_mul bi)
      have jy : j ≠ y := sub_ne_zero.mp (right_ne_zero_of_mul bj)
      unfold b at opp
      rw [mul_pos_iff, mul_pos_iff] at opp
      rcases lt_or_gt_of_ne jy with jlt|jgt
      · have ei := first i si (ij.trans jlt) ni
        have ej := first j sj jlt nj
        omega
      rcases lt_or_gt_of_ne iy with ilt|igt
      · have ei := first i si ilt ni
        have hj := flip y sy j sj jgt ny nj (by omega)
        have hj' := flip i si y sy ilt ni ny (by omega)
        omega
      · have hi : 0 < w i := by
          by_cases e : 0 < a x ↔ 0 < a i
          · have h := flip y sy i si igt ny ni (by omega)
            omega
          · have h := flip x sx i si (xy.trans igt) nx ni e
            omega
        have h := flip i si j sj ij ni nj (by omega)
        omega
    have ltN : N - 1 < N := by have := bd y; omega
    apply (mul_ne_zero nx (sub_ne_zero.mpr xy.ne))
    refine ih (N - 1) ltN (fun i => w i - 1) b
      (fun i => Nat.sub_le_sub_right (bd i) 1) drop ?_ x sx
    intro k hk
    calc
      ∑ i ∈ S, b i * i ^ k = ∑ i ∈ S, (a i * i^(k+1) - y * (a i * i^k)) := by
        refine sum_congr rfl fun i _ => ?_
        unfold b
        ring
      _ = 0 := by
        rw [sum_sub_distrib, ← mul_sum, mom (k+1) (by omega), mom k (by omega)]
        ring

private lemma diag_mono (D : YoungDiagram) {x y : ℤ}
    (h : (0 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ 0)) :
    (D.cells.filter fun p => (p.2 : ℤ) - p.1 = y).card ≤
    (D.cells.filter fun p => (p.2 : ℤ) - p.1 = x).card := by
  refine card_le_card_of_injOn
    (fun p : ℕ × ℕ => (p.1 - (x-y).toNat, p.2 - (y-x).toNat)) ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨D.up_left_mem (Nat.sub_le ..) (Nat.sub_le ..) m, by dsimp at e ⊢; omega⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have ep := (mem_filter.mp hp).2
    have eq := (mem_filter.mp hq).2
    simp only [Prod.mk.injEq] at he ⊢
    dsimp at ep eq
    omega

private lemma diag_le (D E : YoungDiagram)
    (h : ∀ x : ℤ,
      (D.cells.filter fun p => (p.2 : ℤ) - p.1 = x).card =
      (E.cells.filter fun p => (p.2 : ℤ) - p.1 = x).card) : D ≤ E := by
  rintro ⟨i,j⟩ hi
  by_contra he
  let x := (j : ℤ) - i
  let A := D.cells.filter fun p => (p.2 : ℤ) - p.1 = x
  let B := E.cells.filter fun p => (p.2 : ℤ) - p.1 = x
  have sub : B ⊆ A := by
    rintro ⟨k,l⟩ hkl
    obtain ⟨m,e⟩ := mem_filter.mp hkl
    have t : ¬(i ≤ k ∧ j ≤ l) := fun u => he (E.up_left_mem u.1 u.2 m)
    dsimp [x] at e
    exact mem_filter.mpr ⟨D.up_left_mem (by omega) (by omega) hi, e⟩
  have eq : B = A := eq_of_subset_of_card_le sub (h x).le
  have hm : (i,j) ∈ A := mem_filter.mpr ⟨hi,rfl⟩
  rw [← eq] at hm
  exact he (mem_filter.mp hm).1

private lemma diag_eval (D : YoungDiagram) (S : Finset ℤ)
    (cover : ∀ p ∈ D.cells, (p.2 : ℤ) - p.1 ∈ S) (k : ℕ) :
    ∑ z ∈ S, ((D.cells.filter fun p => (p.2 : ℤ) - p.1 = z).card : ℤ) * z^k =
    ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^k := by
  simpa only [sum_const, nsmul_eq_mul] using
    sum_fiberwise_of_maps_to' (g := fun p : ℕ × ℕ => (p.2 : ℤ) - p.1) cover (fun z => z^k)

/-- All signed content moments through twice the rank of D determine D even
against E of unrestricted rank. -/
lemma moment_determines (D E : YoungDiagram)
    (mom : ∀ k : ℕ, k ≤ 2 * (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card →
      ∑ p ∈ D.cells, ((p.2 : ℤ)-p.1)^k = ∑ p ∈ E.cells, ((p.2 : ℤ)-p.1)^k) :
    E = D := by
  let c (p : ℕ × ℕ) := (p.2 : ℤ) - p.1
  let C (F : YoungDiagram) (x : ℤ) := (F.cells.filter fun p => c p = x).card
  let d := C D 0
  let S := D.cells.image c ∪ E.cells.image c
  let a (x : ℤ) := (C D x : ℤ) - C E x
  let v (x : ℤ) := C D x - (if C E x < C D x then 1 else 0)
  let w (x : ℤ) := if x ≤ 0 then v x else 2*d - v x
  have small (x : ℤ) : C D x ≤ d := diag_mono D (x := 0) (y := x) (by omega)
  have bdw (x : ℤ) : w x ≤ 2*d := by
    have smx := small x
    unfold w v
    split_ifs <;> omega
  have flip : ∀ x ∈ S, ∀ y ∈ S, x < y → a x ≠ 0 → a y ≠ 0 →
      ¬(0 < a x ↔ 0 < a y) → w x < w y := by
    intro x _ y _ lt nx ny opp
    unfold a at nx ny opp
    by_cases hy : y ≤ 0
    · have m : C D x ≤ C D y := diag_mono D (x := y) (y := x) (by omega)
      have l : C E x ≤ C E y := diag_mono E (x := y) (y := x) (by omega)
      simp only [w, if_pos hy, if_pos (show x ≤ 0 by omega), v]
      split_ifs <;> omega
    by_cases hx : x ≤ 0
    · have smx := small x
      have smy := small y
      simp only [w, if_pos hx, if_neg hy, v]
      split_ifs <;> omega
    · have m : C D y ≤ C D x := diag_mono D (x := x) (y := y) (by omega)
      have l : C E y ≤ C E x := diag_mono E (x := x) (y := y) (by omega)
      have smx := small x
      have smy := small y
      simp only [w, if_neg hx, if_neg hy, v]
      split_ifs <;> omega
  have eq : ∀ x ∈ S, a x = 0 := by
    refine sign_drop S w (2*d) a bdw flip ?_
    intro k hk
    have cD : ∀ p ∈ D.cells, c p ∈ S :=
      fun p h => mem_union.mpr (Or.inl (mem_image_of_mem c h))
    have cE : ∀ p ∈ E.cells, c p ∈ S :=
      fun p h => mem_union.mpr (Or.inr (mem_image_of_mem c h))
    simp only [a, C, c, sub_mul, sum_sub_distrib]
    rw [diag_eval D S cD k, diag_eval E S cE k, mom k hk, sub_self]
  have same : ∀ x, C D x = C E x := by
    intro x
    by_cases h : x ∈ S
    · have hx := eq x h
      unfold a at hx
      omega
    · have empty (F : YoungDiagram) (hf : F.cells.image c ⊆ S) : C F x = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨m,e⟩ := mem_filter.mp hp
        exact h (hf (mem_image.mpr ⟨p,m,e⟩))
      rw [empty D subset_union_left, empty E subset_union_right]
  exact le_antisymm (diag_le E D fun x => (same x).symm) (diag_le D E same)

private lemma transpose_moment (D : YoungDiagram) (k : ℕ) :
    ∑ p ∈ D.transpose.cells, ((p.2 : ℤ)-p.1)^k =
      (-1 : ℤ)^k * ∑ p ∈ D.cells, ((p.2 : ℤ)-p.1)^k := by
  simp only [YoungDiagram.transpose, Equiv.finsetCongr_apply, Finset.sum_map, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change ((p.1 : ℤ)-p.2)^k = (-1 : ℤ)^k * ((p.2 : ℤ)-p.1)^k
  rw [← mul_pow]
  congr 1
  ring

private lemma orient (N : ℕ) (A B : ℕ → ℤ)
    (ev : ∀ u : ℤ, u = 1 ∨ u = -1 → ∀ k ≤ N,
      (∀ i < k, A i = u^i * B i) → Even k → A k = u^k * B k)
    (sq : ∀ u : ℤ, u = 1 ∨ u = -1 → ∀ k ≤ N,
      (∀ i < k, A i = u^i * B i) → Odd k → (∀ i < k, Odd i → A i = 0) →
        A k ^ 2 = (u^k * B k) ^ 2)
    (later : ∀ u : ℤ, u = 1 ∨ u = -1 → ∀ k ≤ N,
      (∀ i < k, A i = u^i * B i) → Odd k → ∀ j < k, Odd j → A j ≠ 0 →
      (∀ i < j, Odd i → A i = 0) → A k = u^k * B k) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ k ≤ N, A k = u^k * B k := by
  have go : ∀ m ≤ N+1, ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ k < m, A k = u^k * B k := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨1, Or.inl rfl, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      have kn : k ≤ N := by omega
      obtain ⟨u,hu,h⟩ := ih (by omega)
      by_cases e : A k = u^k * B k
      · refine ⟨u, hu, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
        · exact h i l
        · exact e
      rcases Nat.even_or_odd k with he|ho
      · exact (e (ev u hu k kn h he)).elim
      have base : ∀ i < k, Odd i → A i = 0 := by
        by_contra! bad
        let S := (range k).filter (fun i => Odd i ∧ A i ≠ 0)
        have sn : S.Nonempty := by
          obtain ⟨i,l,hi,hne⟩ := bad
          exact ⟨i, mem_filter.mpr ⟨mem_range.mpr l,hi,hne⟩⟩
        let j := S.min' sn
        have mj : j ∈ S := min'_mem _ _
        obtain ⟨l,o,nz⟩ := mem_filter.mp mj
        refine e (later u hu k kn h ho j (mem_range.mp l) o nz ?_)
        intro i hi oi
        by_contra ne
        exact hi.not_ge (min'_le S i (mem_filter.mpr
          ⟨mem_range.mpr (hi.trans (mem_range.mp l)),oi,ne⟩))
      have e' := (sq_eq_sq_iff_eq_or_eq_neg.mp (sq u hu k kn h ho base)).resolve_left e
      refine ⟨-u, by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
      · rcases Nat.even_or_odd i with ei|oi
        · rw [ei.neg_pow, h i l]
        · rw [oi.neg_pow, neg_mul, ← h i l, base i l oi, neg_zero]
      · rw [ho.neg_pow, neg_mul, e']
  obtain ⟨u,hu,h⟩ := go (N+1) le_rfl
  exact ⟨u,hu,fun k hk => h k (Nat.lt_succ_of_le hk)⟩

private lemma oriented_recover (D E : YoungDiagram) (u : ℤ) (hu : u = 1 ∨ u = -1) :
    let d (F : YoungDiagram) := (F.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
    let C (F : YoungDiagram) (k : ℕ) := ∑ p ∈ F.cells, ((p.2 : ℤ)-p.1)^k
    (∀ k ≤ 2 * d D, C D k = u ^ k * C E k) → E = D ∨ E = D.transpose := by
  intro d C h
  rcases hu with rfl|rfl
  · left
    apply moment_determines
    intro k hk
    simpa only [one_pow, one_mul] using h k hk
  · right
    apply YoungDiagram.transpose_eq_iff_eq_transpose.mp
    apply moment_determines
    intro k hk
    rw [transpose_moment]
    exact h k hk

/-- The next even content power is determined by the preceding powers. -/
def H1 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card+1}.ncard
  let C (D : YoungDiagram) (i : ℕ) := ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^i
  let d (D : YoungDiagram) := (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  ∀ n (D E : YoungDiagram), D.cells.card = n → E.cells.card = n →
    (∀ i ≤ n, g D i = g E i) → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∀ k : ℕ, k ≤ 2 * min (d D) (d E) →
    (∀ i < k, C D i = s^i * C E i) → Even k → C D k = s^k * C E k

/-- At the onset of an odd power, recover the square before fixing orientation. -/
def H2 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card+1}.ncard
  let C (D : YoungDiagram) (i : ℕ) := ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^i
  let d (D : YoungDiagram) := (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  ∀ n (D E : YoungDiagram), D.cells.card = n → E.cells.card = n →
    (∀ i ≤ n, g D i = g E i) → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∀ k : ℕ, k ≤ 2 * min (d D) (d E) →
    (∀ i < k, C D i = s^i * C E i) → Odd k →
    (∀ i < k, Odd i → C D i = 0) → C D k ^ 2 = (s^k * C E k) ^ 2

/-- Locate the only possible disagreement after fixing orientation. -/
def H3 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card+1}.ncard
  let C (D : YoungDiagram) (i : ℕ) := ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^i
  let d (D : YoungDiagram) := (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  ∀ n (D E : YoungDiagram), D.cells.card = n → E.cells.card = n →
    (∀ i ≤ n, g D i = g E i) → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∀ k : ℕ, k ≤ 2 * min (d D) (d E) →
    (∀ i < k, C D i = s^i * C E i) → Odd k →
    ∀ j < k, Odd j → C D j ≠ 0 → (∀ i < j, Odd i → C D i = 0) →
    C D k ≠ s^k * C E k → k = j+2 ∧
    12 * (C D (j+2) + s^(j+2) * C E (j+2)) =
      ((j:ℤ)+1) * (24*n + 60*((j:ℤ)+1)^2 + 144*((j:ℤ)+1) -
        ((j:ℤ)+3) * ((j:ℤ)+2)^2) * C D j

/-- Rule out the distinct alternative only on the exceptional hyperplane. -/
def H4 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card+1}.ncard
  let C (D : YoungDiagram) (i : ℕ) := ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^i
  let d (D : YoungDiagram) := (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  ∀ n (D E : YoungDiagram), D.cells.card = n → E.cells.card = n →
    (∀ i ≤ n, g D i = g E i) → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∀ j : ℕ, j+2 ≤ 2 * min (d D) (d E) →
    (∀ i < j+2, C D i = s^i * C E i) → Odd j → C D j ≠ 0 →
    (∀ i < j, Odd i → C D i = 0) →
    12 * (C D (j+2) + s^(j+2) * C E (j+2)) =
      ((j:ℤ)+1) * (24*n + 60*((j:ℤ)+1)^2 + 144*((j:ℤ)+1) -
        ((j:ℤ)+3) * ((j:ℤ)+2)^2) * C D j →
    C D (j+2) = s^(j+2) * C E (j+2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_444983_R1_H3_R1.H2 := by
  intro he hs hb hx n D E hD hE _ _ _ _ _ h
  let C (F : YoungDiagram) (i : ℕ) := ∑ p ∈ F.cells, ((p.2 : ℤ) - p.1)^i
  let d (F : YoungDiagram) := (F.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  have later : ∀ u : ℤ, u = 1 ∨ u = -1 → ∀ k ≤ 2 * min (d D) (d E),
      (∀ i < k, C D i = u^i * C E i) → Odd k → ∀ j < k, Odd j → C D j ≠ 0 →
      (∀ i < j, Odd i → C D i = 0) → C D k = u^k * C E k := by
    intro u hu k kn hh ko j jk jo nz zeros
    by_contra ne
    obtain ⟨rfl,alt⟩ := hb n D E hD hE h u hu k kn hh ko j jk jo nz zeros ne
    exact ne (hx n D E hD hE h u hu j kn hh jo nz zeros alt)
  obtain ⟨u,hu,eq⟩ := orient (2 * min (d D) (d E)) (C D) (C E)
    (he n D E hD hE h) (hs n D E hD hE h) later
  rcases le_total (d D) (d E) with l|l
  · rw [min_eq_left l] at eq
    exact oriented_recover D E u hu eq
  · rw [min_eq_right l] at eq
    have h' : ∀ k ≤ 2 * d E, C E k = u ^ k * C D k := by
      intro k hk
      have uu : u*u = 1 := by rcases hu with rfl|rfl <;> decide
      rw [eq k hk, ← mul_assoc, ← mul_pow, uu, one_pow, one_mul]
    rcases oriented_recover E D u hu h' with e|e
    · exact Or.inl e.symm
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp e.symm)

end OMA.R_mo_444983_R1_H3_R1_H2_R1

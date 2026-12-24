import OMAStatements.S_mo_194842
import Mathlib

/-!
# Exact coordinatewise bounds for the three LIS lengths

The product bound was suggested by the asker in MO 194842, comment 640789.
The rank argument is due to Beame and Huynh-Ngoc (see also Beame, Blais and
Huynh-Ngoc, arXiv:0904.1615, Appendix B). For the stronger problem of prescribing
all three lengths exactly, see Anton Trygub, EJOI 2022, Problem F, editorial.

Here the upper bounds can be attained simultaneously in the sense of `caps`,
even forbidding any two positions in increasing order for both permutations.
The signed lexicographic orders generalize the cubic construction of zarnab222-dev
(PR 95121), whose subsequence bound and final contradiction we adapt below.
-/

namespace OMA.S_mo_194842
open Finset Equiv

variable {n : ℕ}

private theorem labels (p : Perm (Fin n)) :
    ∃ r : Fin n → Fin (lis p), ∀ x y, x < y → p x < p y → r x < r y := by
  classical
  let D (x : Fin n) := (univ : Finset (Finset (Fin n))).filter fun S : Finset (Fin n) =>
    StrictMonoOn p (S : Set _) ∧ ∀ z ∈ S, z < x ∧ p z < p x
  let r x := (D x).sup card
  have step (x) : r x < lis p ∧ ∀ y, x < y → p x < p y → r x < r y := by
    obtain ⟨S,hS,he⟩ := exists_mem_eq_sup (D x) ⟨∅, by simp [D, StrictMonoOn]⟩ card
    obtain ⟨hm,hlt⟩ := (mem_filter.mp hS).2
    have hs : StrictMonoOn p (↑(insert x S : Finset _) : Set _) := by
      rw [coe_insert, strictMonoOn_insert_iff_of_forall_le (fun i hi => (hlt i hi).1.le)]
      exact ⟨fun i hi _ => (hlt i hi).2, hm⟩
    have hr : r x < (insert x S).card := by
      rw [card_insert_of_notMem (fun h => (hlt x h).1.false), show r x = S.card from he]
      omega
    refine ⟨hr.trans_le (le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,hs⟩)), ?_⟩
    intro y hy hp
    apply hr.trans_le
    apply le_sup (f := card)
    refine mem_filter.mpr ⟨mem_univ _,hs,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hy,hp⟩
    · exact ⟨(hlt _ hz).1.trans hy,(hlt _ hz).2.trans hp⟩
  exact ⟨fun x => ⟨r x, (step x).1⟩, fun x => (step x).2⟩

theorem product_bound (π σ : Perm (Fin n)) :
    n ≤ lis π * lis σ * lis (σ * π⁻¹) := by
  obtain ⟨a,A⟩ := labels π
  obtain ⟨b,B⟩ := labels σ
  obtain ⟨c,C⟩ := labels (σ * π⁻¹)
  let L x := ((a x, b x), c (π x))
  have step (x y) (h : x < y) : L x ≠ L y := by
    intro he
    simp only [L, Prod.mk.injEq] at he
    rcases lt_or_gt_of_ne (π.injective.ne h.ne) with hp | hp
    · exact (A x y h hp).ne he.1.1
    rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hs | hs
    · exact (B x y h hs).ne he.1.2
    exact (C _ _ hp (by simpa using hs)).ne he.2.symm
  have hi : Function.Injective L := by
    intro x y h
    exact le_antisymm (le_of_not_gt fun g => step _ _ g h.symm) (le_of_not_gt fun g => step _ _ g h)
  simpa using Fintype.card_le_of_injective L hi

private theorem rankOrder {α : Type} [LinearOrder α] (f : Fin n → α) (hf : Function.Injective f) :
    ∃ p : Perm (Fin n), ∀ i j, p i < p j ↔ f i < f j := by
  classical
  let e := Equiv.ofInjective f hf
  let r := (Fintype.orderIsoFinOfCardEq (Set.range f)
    (k := n) (by rw [← Fintype.card_congr e, Fintype.card_fin])).symm
  exact ⟨e.trans r.toEquiv, fun _ _ => r.lt_iff_lt⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-194842.lean#L139-L153 (via LTS Wiki)
private theorem cap {m : ℕ} (p q : Perm (Fin n)) (z : Fin n → Fin m)
    (hz : ∀ i j, p i < p j → q i < q j → z i ≠ z j) : lis (q * p⁻¹) ≤ m := by
  unfold lis
  apply Finset.sup_le
  intro S hS
  have hm := (mem_filter.mp hS).2
  have h : Set.InjOn (fun x => z (p⁻¹ x)) ↑S := by
    intro x hx y hy he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hz _ _ (by simpa using h) (hm hx hy h) he
    · exact hz _ _ (by simpa using h) (hm hy hx h) he.symm
  exact (card_le_card_of_injOn _ (fun _ _ => mem_univ _) h).trans_eq (by simp)

/-- Exact feasibility of the three upper bounds, even when there is no common
increasing pair. In particular, this also gives ordinary feasibility by
`product_bound` and forgetting the last conjunct. -/
theorem caps {a b c : ℕ} :
    (∃ π σ : Perm (Fin n), lis π ≤ a ∧ lis σ ≤ b ∧ lis (σ * π⁻¹) ≤ c ∧
      ∀ i j, i < j → π i < π j → σ j < σ i) ↔ n ≤ a * b * c := by
  constructor
  · rintro ⟨π,σ,h,k,l,_⟩
    exact (product_bound π σ).trans (Nat.mul_le_mul (Nat.mul_le_mul h k) l)
  intro h
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin a × Fin b × Fin c) (by simpa [mul_assoc] using h)
  let x i := (w i).1
  let y i := (w i).2.1
  let z i := (w i).2.2
  have hi (i j) (e : x i = x j ∧ y i = y j ∧ z i = z j) : i = j :=
    w.injective (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  obtain ⟨p,P⟩ := rankOrder (fun i => toLex (x i, toLex (y i, (z i).rev))) (by
    intro i j he; apply hi; simpa using he)
  obtain ⟨q,Q⟩ := rankOrder (fun i => toLex (x i, toLex ((y i).rev, z i))) (by
    intro i j he; apply hi; simpa using he)
  obtain ⟨r,R⟩ := rankOrder (fun i => toLex ((x i).rev, toLex (y i, z i))) (by
    intro i j he; apply hi; simpa using he)
  simp only [Prod.Lex.toLex_lt_toLex, Fin.rev_lt_rev, Fin.rev_inj] at P Q R
  refine ⟨q * p⁻¹, r * p⁻¹, cap p q x ?_, cap p r y ?_, ?_, ?_⟩
  · intro i j; rw [P,Q]; omega
  · intro i j; rw [P,R]; omega
  · rw [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right]
    apply cap q r z
    intro i j; rw [Q,R]; omega
  · intro i j
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨j,rfl⟩ := p.surjective j
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, P, Q, R]
    omega

end OMA.S_mo_194842

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-194842.lean#L196-L217 (via LTS Wiki)
open OMA.S_mo_194842 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194842.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (9 / c ^ 2)
  obtain ⟨π,σ,hπ,hσ,hτ,_⟩ := (caps (a := m) (b := m) (c := m)).mpr (le_refl _)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h3 : c * Real.sqrt ((m * m * m : ℕ) : ℝ) ≤ 3 * m := by
    apply (h _ π σ).trans
    exact_mod_cast (show lis π + lis σ + lis (σ * π⁻¹) ≤ 3 * m by omega)
  have h4 : 9 < (m : ℝ) * c ^ 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).mp hm
  have h5 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h5
  push_cast at h5
  nlinarith [mul_pos (mul_pos hm0 hm0) (sub_pos.mpr h4)]

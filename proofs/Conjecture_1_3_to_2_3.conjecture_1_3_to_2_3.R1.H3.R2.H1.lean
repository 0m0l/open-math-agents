import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R2

/-!
# Quantitative balance by reinserting one minimal element

The height-two theorem is classical. See Trotter et al.,
*Balance Theorems for Height-2 Posets*, https://trotter.math.gatech.edu/papers/82.pdf.
Here it follows from a quantitative bound for an arbitrary family of
minimal elements of a finite poset of any height, and its order dual.

In an extension let g(x) be the last position allowed after removing x
and keeping all other elements in their given order. For two minimal
points x,y the imbalance is exactly the mean of
(g(y) - g(x)) / (1 + max(g(x),g(y))). To see this, slide the point with
the larger gap through its legal positions, then average the two ranks
separately. The mean of 1/g(x) equals the chance that x comes first.

A one-sided quadratic estimate and a packing argument give
`quantitative_probability`. Among m minimal points in any n-element
poset, m ≥ 2, some two have absolute imbalance at most
((n-1)/(n+1) + (n-1)(n-m)/(11n))/(m-1).
The sharper version `quantitative` also uses an upper bound on g.

The reduction and its hypotheses are by danwahl, PR #64391.
-/

namespace OMA.OrderBias

open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P]

/-- A linear extension, with positions numbered from one. -/
structure Run (P : Type) [Fintype P] [PartialOrder P] where
  f : P → ℕ
  lo : ∀ x, 1 ≤ f x
  hi : ∀ x, f x ≤ Fintype.card P
  inc : StrictMono f
  inj : Function.Injective f

lemma Run.same {σ τ : Run P} (h : ∀ x, σ.f x = τ.f x) : σ = τ := by
  cases σ
  cases τ
  congr 1
  exact funext h

instance : Fintype (Run P) :=
  Fintype.ofInjective (fun (σ : Run P) x =>
    (⟨σ.f x - 1, by have := σ.hi x; have := σ.lo x; omega⟩ : Fin (Fintype.card P))) (by
      intro σ τ h
      apply Run.same
      intro x
      have e := congrArg Fin.val (congrFun h x)
      dsimp at e
      have := σ.lo x
      have := τ.lo x
      omega)

def freeBefore (σ : Run P) (x : P) (k : ℕ) : Prop :=
  k ≤ Fintype.card P ∧ ∀ u, x < u → k < σ.f u

def gap (σ : Run P) (x : P) : ℕ :=
  (Finset.range (Fintype.card P + 1) |>.filter (freeBefore σ x)).sup id

lemma gap_iff (σ : Run P) (x : P) (k : ℕ) : k ≤ gap σ x ↔ freeBefore σ x k := by
  constructor
  · intro h
    refine ⟨h.trans (Finset.sup_le ?_), ?_⟩
    · exact fun i hi => (Finset.mem_filter.mp hi).2.1
    intro u hu
    have hp := σ.lo u
    have hv : gap σ x ≤ σ.f u - 1 := by
      apply Finset.sup_le
      intro i hi
      exact Nat.le_sub_one_of_lt ((Finset.mem_filter.mp hi).2.2 u hu)
    omega
  · intro h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1),h⟩)

lemma gap_ok (σ : Run P) (x : P) : freeBefore σ x (gap σ x) :=
  (gap_iff σ x _).mp le_rfl

lemma slot (σ : Run P) (x : P) : σ.f x ≤ gap σ x :=
  (gap_iff σ x _).mpr ⟨σ.hi _,fun _ h => σ.inc h⟩

lemma gap_pos (σ : Run P) (x : P) : 1 ≤ gap σ x := (σ.lo x).trans (slot σ x)

def permit (x : P) := ∀ y, ¬ y < x

def shift (k j r : ℕ) := if r = k then j else
  if r < k then (if j ≤ r then r + 1 else r)
  else (if r ≤ j then r - 1 else r)

lemma shift_self (k j : ℕ) : shift k j k = j := by simp [shift]

lemma shift_back (k j r : ℕ) : shift j k (shift k j r) = r := by
  unfold shift
  split_ifs <;> omega

lemma shift_inc {k j r s : ℕ} (hne : r ≠ k) (hse : s ≠ k) (h : r < s) :
    shift k j r < shift k j s := by
  unfold shift
  split_ifs <;> omega

lemma shift_fixed {k j r : ℕ} (hkr : k < r) (hjr : j < r) : shift k j r = r := by
  unfold shift
  split_ifs <;> omega

def move (σ : Run P) {x : P} (hx : permit x) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (gap σ x)) : Run P where
  f y := shift (σ.f x) j (σ.f y)
  lo y := by
    have := (Finset.mem_Icc.mp hj).1
    have := σ.lo x
    have := σ.lo y
    unfold shift
    split_ifs <;> omega
  hi y := by
    have := (Finset.mem_Icc.mp hj).2.trans (gap_ok σ x).1
    have := σ.hi x
    have := σ.hi y
    unfold shift
    split_ifs <;> omega
  inc := by
    intro u v huv
    have hv : v ≠ x := by rintro rfl; exact hx _ huv
    by_cases he : u = x
    · subst u
      have hb := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 ((gap_ok σ x).2 _ huv)
      dsimp only
      rw [shift_self, shift_fixed (σ.inc huv) hb]
      exact hb
    · exact shift_inc (σ.inj.ne he) (σ.inj.ne hv) (σ.inc huv)
  inj := by
    intro u v h
    apply σ.inj
    simpa only [shift_back] using congrArg (shift j (σ.f x)) h

lemma gap_move {σ : Run P} {x : P} (hx : permit x) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (gap σ x)) (y : P) (hy : gap σ x ≤ gap σ y) :
    gap (move σ hx hj) y = gap σ y := by
  have h (u : P) (hu : y < u) : (move σ hx hj).f u = σ.f u :=
    shift_fixed (lt_of_le_of_lt ((slot σ x).trans hy) ((gap_ok σ y).2 _ hu))
      (lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans hy) ((gap_ok σ y).2 _ hu))
  apply le_antisymm
  · apply (gap_iff σ y _).mpr
    have hv := gap_ok (move σ hx hj) y
    exact ⟨hv.1, fun u hu => (hv.2 u hu).trans_eq (h u hu)⟩
  · apply (gap_iff (move σ hx hj) y _).mpr
    exact ⟨(gap_ok σ y).1, fun u hu => ((gap_ok σ y).2 u hu).trans_eq (h u hu).symm⟩

lemma move_reverse {σ : Run P} {x : P} (hx : permit x) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (gap σ x)) : σ.f x ∈ Finset.Icc 1 (gap (move σ hx hj) x) := by
  rw [gap_move hx hj _ le_rfl]
  exact Finset.mem_Icc.mpr ⟨σ.lo x, slot σ x⟩

lemma move_move {σ : Run P} {x : P} (hx : permit x) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (gap σ x)) :
    move (move σ hx hj) hx (move_reverse hx hj) = σ := by
  apply Run.same
  intro y
  simp [move, shift_self, shift_back]

lemma gap_cases {σ : Run P} {x : P} (hx : permit x) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (gap σ x)) (y : P) :
    gap σ x ≤ gap σ y ∧ gap (move σ hx hj) y = gap σ y ∨
    gap σ y < gap σ x ∧ gap (move σ hx hj) y < gap σ x := by
  rcases le_or_gt (gap σ x) (gap σ y) with h|h
  · exact Or.inl ⟨h,gap_move hx hj _ h⟩
  right
  refine ⟨h,?_⟩
  by_contra! e
  have f := gap_move hx (move_reverse hx hj) y
    ((gap_move hx hj x le_rfl).le.trans e)
  rw [move_move] at f
  omega

/-- The matrix of allowable one-letter reinsertions is symmetric. -/
lemma orbit_zero {x : P} (hx : permit x) (F : Run P → ℚ) (a : Run P → ℕ → ℚ)
    (ha : ∀ σ j, ∀ hj : j ∈ Icc 1 (gap σ x), F (move σ hx hj) = a σ j)
    (hs : ∀ σ, ∑ j ∈ Icc 1 (gap σ x), a σ j = 0) : ∑ σ, F σ = 0 := by
  let S : Finset (Σ _ : Run P, ℕ) := univ.sigma fun σ => Icc 1 (gap σ x)
  let i : ∀ p ∈ S, Σ _ : Run P, ℕ := fun p hp =>
    ⟨move p.1 hx (mem_sigma.mp hp).2, p.1.f x⟩
  have hi (p) (hp : p ∈ S) : i p hp ∈ S :=
    mem_sigma.mpr ⟨mem_univ _, move_reverse hx (mem_sigma.mp hp).2⟩
  have hinv (p) (hp : p ∈ S) : i (i p hp) (hi p hp) = p := by
    obtain ⟨σ,j⟩ := p
    let hj := (mem_sigma.mp hp).2
    change (⟨move (move σ hx hj) hx (move_reverse hx hj), shift (σ.f x) j (σ.f x)⟩ :
      Σ _ : Run P, ℕ) = ⟨σ,j⟩
    rw [move_move, shift_self]
  symm
  calc
    0 = ∑ p ∈ S, a p.1 p.2 / gap p.1 x := by
      rw [show S = univ.sigma (fun (σ : Run P) => Icc 1 (gap σ x)) from rfl, sum_sigma]
      simp_rw [← sum_div, hs, zero_div, sum_const_zero]
    _ = ∑ p ∈ S, F p.1 / gap p.1 x := by
      refine sum_bij' i i hi hi hinv hinv ?_
      intro p hp
      dsimp only [i]
      rw [ha, gap_move hx _ x le_rfl]
    _ = ∑ σ, F σ := by
      unfold S
      rw [sum_sigma]
      apply sum_congr rfl
      intro σ _
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have h : 0 < (gap σ x : ℚ) := by exact_mod_cast gap_pos σ x
      field_simp

lemma slot_sum (g : ℕ) : ∑ j ∈ Icc 1 g, (2:ℚ)*j = g*((g:ℚ)+1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hh : Icc 1 (g+1) = insert (g+1) (Icc 1 g) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hh, sum_insert (by simp), ih]
    push_cast
    ring

lemma ind_sum {g k : ℕ} (h : k ≤ g) :
    (∑ j ∈ Icc 1 g, if j ≤ k then (1:ℚ) else 0) = k := by
  rw [← sum_filter, show (Icc 1 g).filter (· ≤ k) = Icc 1 k by
    ext j
    simp only [mem_Icc, mem_filter]
    omega]
  simp

lemma drift_sum {g k : ℕ} (h : k ≤ g) :
    ∑ j ∈ Icc 1 g, ((g:ℚ)*2*(if j ≤ k then (1:ℚ) else 0) - (g+1:ℚ) - 2*k + 2*j) /
      ((g:ℚ)+1) = 0 := by
  rw [← sum_div, sum_add_distrib, slot_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ind_sum h]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [show (g:ℚ) * 2 * k - g*(g+1:ℚ) - g*(2*(k:ℚ)) + g*(g+1) = 0 by ring, zero_div]

def bias (x y : P) (σ : Run P) : ℚ := if σ.f x < σ.f y then 1 else -1

def drift (x y : P) (σ : Run P) : ℚ :=
  bias x y σ - 2*((σ.f y:ℚ)-σ.f x)/((↑(max (gap σ x) (gap σ y)):ℚ)+1)

def excise (k r : ℕ) := if r < k then r else r-1

lemma move_drift {x y : P} (hx : permit x) (hne : x ≠ y) (σ : Run P)
    (h : gap σ y ≤ gap σ x) (j : ℕ) (hj : j ∈ Icc 1 (gap σ x)) :
    drift x y (move σ hx hj) =
    ((gap σ x:ℚ)*2*(if j ≤ excise (σ.f x) (σ.f y) then (1:ℚ) else 0) -
      ((gap σ x:ℚ)+1) - 2*excise (σ.f x) (σ.f y) + 2*j) / ((gap σ x:ℚ)+1) := by
  have hg : gap (move σ hx hj) y ≤ gap σ x := by
    rcases gap_cases hx hj y with ⟨_,e⟩|⟨_,e⟩ <;> omega
  have hv : (move σ hx hj).f y = shift (σ.f x) j (σ.f y) := rfl
  have hu : (move σ hx hj).f x = j := shift_self _ _
  rw [drift, bias, hu, hv, gap_move hx hj x le_rfl, max_eq_left hg]
  have hi := σ.inj.ne hne
  by_cases he : j ≤ excise (σ.f x) (σ.f y)
  · have hr : shift (σ.f x) j (σ.f y) = excise (σ.f x) (σ.f y) + 1 := by
      simp only [excise, shift] at he ⊢
      split_ifs at he ⊢ <;> omega
    rw [hr, if_pos (by omega), if_pos he, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have hr : shift (σ.f x) j (σ.f y) = excise (σ.f x) (σ.f y) := by
      simp only [excise, shift] at he ⊢
      split_ifs at he ⊢ <;> omega
    rw [hr, if_neg (by omega), if_neg he]
    field_simp
    ring

lemma drift_half {x y : P} (hx : permit x) (hne : x ≠ y) (strict : Bool) :
    ∑ σ : Run P, (if gap σ y < gap σ x ∨ (strict = false ∧ gap σ y = gap σ x)
      then drift x y σ else (0:ℚ)) = 0 := by
  apply orbit_zero hx _
    (fun σ j => if gap σ y < gap σ x ∨ (strict = false ∧ gap σ y = gap σ x)
      then ((gap σ x:ℚ)*2*(if j ≤ excise (σ.f x) (σ.f y) then (1:ℚ) else 0) -
        ((gap σ x:ℚ)+1) - 2*excise (σ.f x) (σ.f y) + 2*j) / ((gap σ x:ℚ)+1)
      else 0)
  · intro σ j hj
    rw [gap_move hx hj x le_rfl]
    have hh : (gap (move σ hx hj) y < gap σ x ∨ (strict = false ∧
        gap (move σ hx hj) y = gap σ x)) ↔
        (gap σ y < gap σ x ∨ (strict = false ∧ gap σ y = gap σ x)) := by
      rcases gap_cases hx hj y with ⟨_,e⟩|⟨_,e⟩
      · rw [e]
      · exact iff_of_true (.inl e) (.inl (by omega))
    rw [if_congr hh rfl rfl]
    by_cases h : gap σ y < gap σ x ∨ (strict = false ∧ gap σ y = gap σ x)
    · rw [if_pos h, if_pos h]
      exact move_drift hx hne σ (by rcases h with h|h <;> omega) j hj
    · rw [if_neg h, if_neg h]
  · intro σ
    by_cases h : gap σ y < gap σ x ∨ (strict = false ∧ gap σ y = gap σ x)
    · simp only [if_pos h]
      apply drift_sum
      have := slot σ y
      unfold excise
      rcases h with h|h <;> split_ifs <;> omega
    · simp [h]

lemma drift_zero {x y : P} (hx : permit x) (hy : permit y) (hne : x ≠ y) :
    ∑ σ : Run P, drift x y σ = 0 := by
  have h₁ := drift_half hx hne false
  have h₂ := drift_half hy hne.symm true
  simp only [true_and, Bool.true_eq_false, false_and, or_false, ← le_iff_lt_or_eq] at h₁ h₂
  have dh := congrArg₂ (fun a b : ℚ => a - b) h₁ h₂
  rw [sub_self] at dh
  rw [← dh, ← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  rcases le_or_gt (gap σ y) (gap σ x) with h|h
  · rw [if_pos h, if_neg (not_lt.mpr h), sub_zero]
  · rw [if_neg (not_le.mpr h), if_pos h, drift, drift, bias, bias, max_comm]
    have he := σ.inj.ne hne
    rcases lt_or_gt_of_ne he with k|k
    · rw [if_pos k, if_neg k.not_gt]
      ring
    · rw [if_neg k.not_gt, if_pos k]
      ring

lemma rank_zero {x : P} (hx : permit x) (y : P) :
    ∑ σ : Run P, (2*(σ.f x:ℚ) - ((gap σ x:ℚ)+1))/((↑(max (gap σ x) (gap σ y)):ℚ)+1)
      = 0 := by
  apply orbit_zero hx _ (fun σ j => (2*(j:ℚ) - ((gap σ x:ℚ)+1)) /
    ((↑(max (gap σ x) (gap σ y)):ℚ)+1))
  · intro σ j hj
    rw [gap_move hx hj x le_rfl, show (move σ hx hj).f x = j from shift_self _ _]
    rcases gap_cases hx hj y with ⟨_,e⟩|⟨h,e⟩
    · rw [e]
    · rw [max_eq_left e.le, max_eq_left h.le]
  · intro σ
    rw [← sum_div, sum_sub_distrib, slot_sum]
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sub_self, zero_div]

/-- The pair insertion identity. No comparability, degree or height
conditions are imposed away from the two chosen minimal points. -/
theorem insertion_identity {x y : P} (hx : permit x) (hy : permit y) (hne : x ≠ y) :
    (∑ σ : Run P, bias x y σ) =
    ∑ σ : Run P, ((gap σ y:ℚ) - gap σ x) / ((↑(max (gap σ x) (gap σ y)):ℚ)+1) := by
  have h := drift_zero hx hy hne
  have h₁ := rank_zero hx y
  have h₂ := rank_zero hy x
  rw [← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = (∑ σ : Run P, drift x y σ) +
        (∑ σ : Run P, (2*(σ.f y:ℚ) - ((gap σ y:ℚ)+1))/((↑(max (gap σ y) (gap σ x)):ℚ)+1)) -
        (∑ σ : Run P, (2*(σ.f x:ℚ) - ((gap σ x:ℚ)+1))/((↑(max (gap σ x) (gap σ y)):ℚ)+1)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro σ _
      rw [drift, max_comm (gap σ y)]
      ring
    _ = 0 := by rw [h, h₁, h₂]; ring

lemma start_cost {x : P} (hx : permit x) :
    ∑ σ : Run P, (1:ℚ)/gap σ x = ∑ σ : Run P, if σ.f x = 1 then (1:ℚ) else 0 := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  apply orbit_zero hx _ fun σ j => 1/(gap σ x:ℚ) - (if j = 1 then 1 else 0)
  · intro σ j hj
    rw [gap_move hx hj x le_rfl, show (move σ hx hj).f x = j from shift_self _ _]
  · intro σ
    have h := gap_pos σ x
    have hh : 0 < (gap σ x : ℚ) := by exact_mod_cast h
    rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_Icc.mpr ⟨le_rfl,h⟩)]
    simp [nsmul_eq_mul, hh.ne']

lemma start_budget (M : Finset P) (hm : ∀ x ∈ M, permit x) :
    (∑ x ∈ M, ∑ σ : Run P, (1:ℚ)/gap σ x) ≤ Fintype.card (Run P) := by
  calc
    _ = ∑ x ∈ M, ∑ σ : Run P, if σ.f x = 1 then (1:ℚ) else 0 :=
      sum_congr rfl fun x hx => start_cost (hm _ hx)
    _ = ∑ σ : Run P, ∑ x ∈ M, if σ.f x = 1 then (1:ℚ) else 0 := sum_comm
    _ ≤ ∑ _ : Run P, (1:ℚ) := by
      apply sum_le_sum
      intro σ _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have h : (M.filter fun x => σ.f x = 1).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        exact σ.inj (Eq.trans (mem_filter.mp hx).2 (Eq.symm (mem_filter.mp hy).2))
      exact_mod_cast h
    _ = _ := by simp

/-- Algebraic form of the charge estimate. -/
lemma charge_poly (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    11 * v * u ≤ (1+u+v)*(1+u)*(u+v) := by
  by_cases h : u ≤ 1/10
  · nlinarith [mul_nonneg hu (sq_nonneg v),mul_nonneg hv (sq_nonneg u),
      mul_nonneg hu (sq_nonneg u), mul_nonneg hv (show 0 ≤ 1-8*u by linarith)]
  have hp : 0 ≤ (u-3/5)^2 * (44*u-16/5) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hq := sq_nonneg (2*(1+u)*v + 2*u^2-8*u+1)
  apply le_of_mul_le_mul_left _ (show 0 < 4*(1+u) by linarith)
  linarith only [hp,hq,hu]

lemma charge_alg (s t : ℚ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : t ≤ s) :
    1 - t/s ≤ 1/t - 1/s + (s-1)/11 := by
  have h := charge_poly (t-1) (s-t) (by linarith) (by linarith)
  have hp : 0 < s := by linarith
  have hq : 0 < t := by linarith
  field_simp
  linarith only [h]

lemma charge_main (n a b : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hna : a ≤ n) (hnb : b ≤ n) :
    (b-a)/(max a b+1) ≤ (b+1)/(n+1) - (a+1)/(n+1) + (n-a)/(11*(a+1)) := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hn : 0 < n := by linarith
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    have hi : 1 ≤ (n+1)/(a+1) := (one_le_div (by positivity)).mpr (by linarith)
    have hj : 1 ≤ (n+1)/(b+1) := (one_le_div (by positivity)).mpr (by linarith)
    have hk : (n+1)/(b+1) ≤ (n+1)/(a+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    convert charge_alg _ _ hi hj hk using 1 <;> field_simp <;> ring
  · rw [max_eq_left h]
    refine le_add_of_le_of_nonneg ?_ (div_nonneg (sub_nonneg.mpr hna) (by positivity))
    rw [← sub_div]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hna)]

lemma charge_nat (n a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hna : a ≤ n) (hnb : b ≤ n) :
    ((b:ℚ)-a)/(↑(max a b)+1) ≤ ((b:ℚ)+1)/(n+1) - ((a:ℚ)+1)/(n+1) +
      ((n:ℚ)-1)/(11*n)*((n:ℚ)*(1/a)-1) := by
  have hp : 0 < (a:ℚ) := by exact_mod_cast ha
  have hn : 0 < (n:ℚ) := by exact_mod_cast ha.trans hna
  rw [Nat.cast_max]
  apply le_trans (charge_main n a b (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hna) (by exact_mod_cast hnb))
  apply add_le_add_right
  rcases hna.eq_or_lt with h|h
  · subst a
    apply le_of_eq
    field_simp
    ring
  · have hl : (a:ℚ)+1 ≤ n := by exact_mod_cast h
    field_simp
    nlinarith [mul_nonneg (show (0:ℚ) ≤ n-a by linarith) (show (0:ℚ) ≤ n-a-1 by linarith)]

/-- Each pair requires separation after charging one endpoint. Remove an
expensive point if available. Otherwise start at the smallest potential. -/
lemma packing {α : Type} (F C : α → ℚ) (d U : ℚ) (M : Finset α)
    (hM : M.Nonempty)
    (hF : ∀ x ∈ M, F x ≤ U)
    (hC : ∀ x ∈ M, 0 ≤ C x)
    (h : ∀ x ∈ M, ∀ y ∈ M, x ≠ y →
      d < F y - F x + C x ∨ d < F x - F y + C y) :
    ∃ x ∈ M, (M.card-1:ℚ)*d ≤ U - F x + ∑ y ∈ M, C y ∧
      (1 < M.card → (M.card-1:ℚ)*d < U - F x + ∑ y ∈ M, C y) := by
  by_cases hc : 1 < M.card
  · obtain ⟨x, hx, hx'⟩ : ∃ x ∈ M, d < C x ∨
        ∀ y ∈ M, x ≠ y → d < F y - F x + C x := by
      by_cases he : ∃ x ∈ M, d < C x
      · obtain ⟨x,hx,hx'⟩ := he
        exact ⟨x,hx,Or.inl hx'⟩
      have hlow (y : α) (hy : y ∈ M) : C y ≤ d := not_lt.mp fun h => he ⟨y,hy,h⟩
      obtain ⟨x,hx,hm⟩ := exists_min_image M F hM
      refine ⟨x,hx,Or.inr ?_⟩
      intro y hy hxy
      exact (h x hx y hy hxy).resolve_right (by linarith [hm y hy,hlow y hy])
    have hm : (M.erase x).Nonempty := by
      rw [← card_pos, card_erase_of_mem hx]
      omega
    have h1 := erase_subset x M
    obtain ⟨z,hz,hz',_⟩ := packing F C d U (M.erase x) hm
      (fun w hw => hF _ (h1 hw)) (fun w hw => hC _ (h1 hw))
      (fun w hw u hu => h _ (h1 hw) _ (h1 hu))
    have er := card_erase_add_one hx
    have erq : ((M.erase x).card:ℚ)+1 = M.card := by exact_mod_cast er
    have es := add_sum_erase M C hx
    have t : (M.card-1:ℚ)*d = ((M.erase x).card-1:ℚ)*d + d := by rw [← erq]; ring
    rcases hx' with hbig|hsmall
    · have p : (M.card-1:ℚ)*d < U - F z + ∑ y ∈ M, C y := by linarith
      exact ⟨z,h1 hz,p.le,fun _ => p⟩
    have hstep := hsmall z (h1 hz) (mem_erase.mp hz).1.symm
    have p : (M.card-1:ℚ)*d < U - F x + ∑ y ∈ M, C y := by linarith
    exact ⟨x,hx,p.le,fun _ => p⟩
  · obtain ⟨x,hx⟩ := hM
    have he : M.card = 1 := by have := card_pos.mpr (show M.Nonempty from ⟨x,hx⟩); omega
    refine ⟨x,hx,?_,fun h => (hc h).elim⟩
    rw [he,Nat.cast_one,sub_self,zero_mul]
    exact add_nonneg (sub_nonneg.mpr (hF _ hx)) (sum_nonneg hC)
termination_by M.card
decreasing_by exact card_erase_lt_of_mem hx

def potential (x : P) : ℚ := ∑ σ : Run P, ((gap σ x:ℚ)+1)/(Fintype.card P+1)

def charge (x : P) : ℚ :=
  ∑ σ : Run P, ((Fintype.card P:ℚ)-1)/(11*Fintype.card P) *
    ((Fintype.card P:ℚ)*(1/gap σ x)-1)

lemma directional {x y : P} (hx : permit x) (hy : permit y) (hne : x ≠ y) :
    (∑ σ : Run P, bias x y σ) ≤ potential y - potential x + charge x := by
  rw [insertion_identity hx hy hne, potential, potential, charge, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_le_sum fun σ _ => charge_nat _ _ _ (gap_pos σ x) (gap_pos σ y)
    (gap_ok σ x).1 (gap_ok σ y).1

lemma charge_pos (x : P) : 0 ≤ charge x := by
  apply sum_nonneg
  intro σ _
  have h : 1 ≤ (gap σ x:ℚ) := by exact_mod_cast gap_pos σ x
  have h' : (gap σ x:ℚ) ≤ Fintype.card P := by exact_mod_cast (gap_ok σ x).1
  refine mul_nonneg (div_nonneg (by linarith) (by positivity)) ?_
  rw [← mul_div_assoc, mul_one]
  exact sub_nonneg.mpr ((one_le_div (by linarith)).mpr h')

lemma total_charge (M : Finset P) (hm : ∀ x ∈ M, permit x) (hM : M.Nonempty) :
    (∑ x ∈ M, charge x) ≤
      ((Fintype.card P:ℚ)-1)/(11*Fintype.card P) *
      ((Fintype.card P:ℚ)-M.card) * Fintype.card (Run P) := by
  have hpos : 1 ≤ (Fintype.card P:ℚ) := by
    exact_mod_cast (card_pos.mpr hM).trans_le (card_le_univ M)
  have hb := start_budget M hm
  simp only [charge, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by positivity))
  rw [sub_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

lemma potential_lo (x : P) :
    (Fintype.card (Run P):ℚ) * (2/(Fintype.card P+1)) ≤ potential x := by
  have h : ∀ σ : Run P, (2:ℚ) / (Fintype.card P+1) ≤ ((gap σ x:ℚ)+1)/(Fintype.card P+1) := by
    intro σ
    have hp : 1 ≤ (gap σ x:ℚ) := by exact_mod_cast gap_pos σ x
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simpa only [potential, sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun σ _ => h σ)

lemma potential_hi (x : P) (t : ℚ) (ht : ∀ σ : Run P, (gap σ x:ℚ) ≤ t) :
    potential x ≤ (Fintype.card (Run P):ℚ) * ((t+1)/(Fintype.card P+1)) := by
  have h : ∀ σ : Run P, ((gap σ x:ℚ)+1)/(Fintype.card P+1) ≤ (t+1)/(Fintype.card P+1) :=
    fun σ => div_le_div_of_nonneg_right (by linarith [ht σ]) (by positivity)
  simpa only [potential, sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun σ _ => h σ)

/-- A quantitative imbalance estimate for any set of at least two minimal points.
Take t = n in general, or t = n - 1 if each has a strict successor. -/
theorem quantitative (M : Finset P) (hm : ∀ x ∈ M, permit x) (hM : 2 ≤ M.card)
    (t d : ℚ) (ht : ∀ x ∈ M, ∀ σ : Run P, (gap σ x:ℚ) ≤ t)
    (hd : (t-1)/(Fintype.card P+1) + ((Fintype.card P:ℚ)-1)/(11*Fintype.card P) *
      ((Fintype.card P:ℚ)-M.card) ≤ ((M.card:ℚ)-1)*d) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ (∑ σ : Run P, bias x y σ) ≤ d * Fintype.card (Run P)
      ∧ (∑ σ : Run P, bias y x σ) ≤ d * Fintype.card (Run P) := by
  by_contra! h
  have hM' : M.Nonempty := card_pos.mp (by omega)
  have h₁ (x) (hx : x ∈ M) (y) (hy : y ∈ M) (hne : x ≠ y) :
      d * Fintype.card (Run P) < potential y - potential x + charge x ∨
      d * Fintype.card (Run P) < potential x - potential y + charge y := by
    rcases lt_or_ge (d * Fintype.card (Run P)) (∑ σ : Run P, bias x y σ) with h'|h'
    · exact Or.inl (h'.trans_le (directional (hm _ hx) (hm _ hy) hne))
    · exact Or.inr ((h x hx y hy hne h').trans_le (directional (hm _ hy) (hm _ hx) hne.symm))
  obtain ⟨x,hx,_,hs⟩ := packing potential charge _ _ M hM'
    (fun x hx => potential_hi x t (ht x hx)) (fun x _ => charge_pos x) h₁
  have hc := hs (by omega)
  have hh := mul_le_mul_of_nonneg_right hd
    (show (0:ℚ) ≤ Fintype.card (Run P) by positivity)
  rw [show (t-1)/(Fintype.card P+1) = (t+1)/(Fintype.card P+1) - 2/(Fintype.card P+1)
    by rw [← sub_div]; ring] at hh
  linarith only [hh,hc,total_charge M hm hM',potential_lo x]

lemma enough_big (n m : ℚ) (hn : 9 ≤ n) (hm : n ≤ 2*m) :
    (n-1)/(n+1) + (n-1)/(11*n)*(n-m) ≤ (m-1)*(1/3) := by
  have hp : 0 < n := by linarith
  have hi : (n-1)/(11*n)*(n-m) ≤ (n-1)/(11*n)*(n/2) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by positivity))
  have he : (n-1)/(11*n)*(n/2) = (n-1)/22 := by field_simp; ring
  rw [he] at hi
  have hk : (n-1)/(n+1) + (n-1)/22 ≤ (n/2-1)*(1/3) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ n-9 by linarith) (show 0 ≤ 8*n-5 by linarith)]
  linarith

lemma largest_layer (M : Finset P) (hm : ∀ x ∈ M, permit x)
    (hn : 8 ≤ Fintype.card P) (hM : Fintype.card P ≤ 2*M.card)
    (hnone : Fintype.card P = 2*M.card → ∀ x ∈ M, ∃ y : P, x < y) :
    ∃ x y : P, x ≠ y ∧ (∑ σ : Run P, bias x y σ) ≤ (1/3:ℚ) * Fintype.card (Run P)
      ∧ (∑ σ : Run P, bias y x σ) ≤ (1/3:ℚ) * Fintype.card (Run P) := by
  have hmin : 2 ≤ M.card := by omega
  let t : ℚ := if Fintype.card P = 8 ∧ M.card = 4 then 7 else Fintype.card P
  have ht (x) (hx : x ∈ M) (σ : Run P) : (gap σ x:ℚ) ≤ t := by
    unfold t
    split_ifs with h
    · obtain ⟨y,hy⟩ := hnone (by omega) x hx
      have he := (gap_ok σ x).2 y hy
      have hi := σ.hi y
      exact_mod_cast (show gap σ x ≤ 7 by omega)
    · exact_mod_cast (gap_ok σ x).1
  have hd : (t-1)/(Fintype.card P+1) + ((Fintype.card P:ℚ)-1)/(11*Fintype.card P) *
      ((Fintype.card P:ℚ)-M.card) ≤ ((M.card:ℚ)-1)*(1/3) := by
    unfold t
    by_cases h : Fintype.card P = 8
    · rw [h]
      by_cases he : M.card = 4
      · rw [he]; norm_num
      · have h5 : 5 ≤ (M.card:ℚ) := by exact_mod_cast (show 5 ≤ M.card by omega)
        simp only [he, and_false, if_false]
        norm_num
        linarith
    · rw [if_neg (by simp [h])]
      exact enough_big _ _ (by exact_mod_cast (show 9 ≤ Fintype.card P by omega))
        (by exact_mod_cast hM)
  obtain ⟨x,_,y,_,h⟩ := quantitative M hm hmin t (1/3) ht hd
  exact ⟨x,y,h⟩

def flipRun (σ : Run P) : Run Pᵒᵈ where
  f x := Fintype.card P + 1 - σ.f (OrderDual.ofDual x)
  lo x := by have := σ.hi (OrderDual.ofDual x); omega
  hi x := by
    have := σ.lo (OrderDual.ofDual x)
    change Fintype.card P + 1 - σ.f (OrderDual.ofDual x) ≤ Fintype.card P
    omega
  inc := by
    intro x y h
    have h₁ := σ.inc (show OrderDual.ofDual y < OrderDual.ofDual x from h)
    have h₂ := σ.hi (OrderDual.ofDual x)
    dsimp only
    omega
  inj := by
    intro x y he
    dsimp only at he
    have hi := σ.hi (OrderDual.ofDual x)
    have hj := σ.hi (OrderDual.ofDual y)
    exact σ.inj (show σ.f (OrderDual.ofDual x) = σ.f (OrderDual.ofDual y) by omega)

lemma flip_twice (σ : Run P) : flipRun (flipRun σ) = σ := by
  apply Run.same
  intro x
  change Fintype.card P + 1 - (Fintype.card P + 1 - σ.f x) = σ.f x
  have := σ.hi x
  omega

def revRuns : Run P ≃ Run Pᵒᵈ :=
  ⟨flipRun,flipRun,flip_twice,flip_twice⟩

lemma rev_sum (x y : P) :
    (∑ σ : Run P, bias x y σ) =
      ∑ σ : Run Pᵒᵈ, bias (OrderDual.toDual y) (OrderDual.toDual x) σ := by
  apply Fintype.sum_equiv revRuns
  intro σ
  have hx := σ.hi x
  have hy := σ.hi y
  unfold bias
  apply if_congr _ rfl rfl
  change σ.f x < σ.f y ↔ Fintype.card P+1-σ.f y < Fintype.card P+1-σ.f x
  omega

lemma layer_counts (hn : 8 ≤ Fintype.card P) (ht : ∀ a b c : P, ¬ (a < b ∧ b < c)) :
    ∃ x y : P, x ≠ y ∧ (∑ σ : Run P, bias x y σ) ≤ (1/3:ℚ) * Fintype.card (Run P)
      ∧ (∑ σ : Run P, bias y x σ) ≤ (1/3:ℚ) * Fintype.card (Run P) := by
  let A := univ.filter (permit : P → Prop)
  let B := univ.filter (fun x : P => ∀ y, ¬ x < y)
  have hA (x) : x ∈ A ↔ ∀ y, ¬ y < x := by simp [A, permit]
  have hB (x) : x ∈ B ↔ ∀ y, ¬ x < y := by simp [B]
  have hcov : A ∪ B = univ := by
    ext x
    simp only [mem_union, hA, hB, mem_univ, iff_true]
    by_cases h : ∀ y, ¬ y < x
    · exact Or.inl h
    push Not at h
    obtain ⟨y,hy⟩ := h
    exact Or.inr fun z hz => ht y x z ⟨hy,hz⟩
  have he := card_union_add_card_inter A B
  rw [hcov,card_univ] at he
  have hpos (x : P) (hx : x ∈ A) (hy : x ∈ B) : 0 < (A ∩ B).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  rcases le_total B.card A.card with h|h
  · apply largest_layer A (fun _ h => (hA _).mp h) hn (by omega)
    intro h' x hx
    by_contra! hm
    have := hpos x hx ((hB x).mpr hm)
    omega
  · let C : Finset Pᵒᵈ := B
    have hm : ∀ x ∈ C, permit x := by
      intro x hx y
      exact (hB (OrderDual.ofDual x)).mp hx (OrderDual.ofDual y)
    have hf : Fintype.card Pᵒᵈ = 2*C.card →
        ∀ x ∈ C, ∃ y : Pᵒᵈ, x < y := by
      intro h' x hx
      by_contra! hm
      have := hpos (OrderDual.ofDual x)
        ((hA _).mpr (fun y => hm (OrderDual.toDual y))) hx
      change Fintype.card P = 2*B.card at h'
      omega
    have hg : Fintype.card Pᵒᵈ ≤ 2*C.card := by
      change Fintype.card P ≤ 2*B.card
      omega
    obtain ⟨x,y,hxy,u,v⟩ := largest_layer C hm hn hg hf
    refine ⟨OrderDual.ofDual y,OrderDual.ofDual x,hxy.symm,?_⟩
    rw [rev_sum, rev_sum (OrderDual.ofDual x), Fintype.card_congr (revRuns (P:=P))]
    exact ⟨u,v⟩

lemma runs_exist (P : Type) [Fintype P] [PartialOrder P] : Nonempty (Run P) := by
  let : Fintype (LinearExtension P) := inferInstanceAs (Fintype P)
  let e : LinearExtension P ≃o Fin (Fintype.card P) :=
    (monoEquivOfFin (LinearExtension P) rfl).symm
  have h : Function.Injective (toLinearExtension : P → LinearExtension P) := fun _ _ h => h
  have hi := e.injective.comp h
  refine ⟨⟨fun x => (e (toLinearExtension x) : ℕ) + 1, fun _ => Nat.succ_pos _,
    fun x => (e (toLinearExtension x)).isLt, ?_, ?_⟩⟩
  · intro x y hxy
    have hy : toLinearExtension x < toLinearExtension y :=
      lt_of_le_of_ne (toLinearExtension.monotone hxy.le) (h.ne hxy.ne)
    exact Nat.succ_lt_succ (e.strictMono hy)
  · intro x y eq
    exact hi (Fin.ext (Nat.succ.inj eq))

def hom (σ : Run P) : P →o ℕ := ⟨σ.f,σ.inc.monotone⟩

lemma hom_inj : Function.Injective (hom (P := P)) := by
  intro σ τ h
  apply Run.same
  intro x
  exact DFunLike.congr_fun h x

lemma hom_iff (a : P →o ℕ) : (∃ σ, hom σ = a) ↔
    Set.range a = Set.Icc 1 (Nat.card P) := by
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨σ,rfl⟩
    have hs : Set.range (hom σ) ⊆ Set.Icc 1 (Fintype.card P) :=
      by rintro _ ⟨x,rfl⟩; exact ⟨σ.lo _,σ.hi _⟩
    refine Set.eq_of_subset_of_ncard_le hs ?_
    rw [Set.ncard_range_of_injective (show Function.Injective (hom σ) from σ.inj)]
    rw [← Finset.coe_Icc, Set.ncard_coe_finset]
    simp
  · intro h
    have hpos (x : P) : 1 ≤ a x ∧ a x ≤ Fintype.card P :=
      show a x ∈ Set.Icc 1 (Fintype.card P) from h ▸ Set.mem_range_self x
    have hi : Function.Injective a := by
      have himg : univ.image a = Icc 1 (Fintype.card P) := by
        ext k
        have := Set.ext_iff.mp h k
        simpa using this
      apply Set.injOn_univ.mp
      rw [← coe_univ]
      apply card_image_iff.mp
      rw [himg]
      simp
    exact ⟨⟨a,fun x => (hpos x).1,fun x => (hpos x).2,
      fun _ _ hab => lt_of_le_of_ne (a.monotone hab.le) (hi.ne hab.ne),hi⟩,rfl⟩

lemma probability_bound (E : Set (P →o ℕ))
    (he : ∀ a, a ∈ E ↔ Set.range a = Set.Icc 1 (Nat.card P))
    (d : ℚ) (x y : P) (hne : x ≠ y)
    (h₁ : (∑ σ : Run P, bias x y σ) ≤ d * Fintype.card (Run P))
    (h₂ : (∑ σ : Run P, bias y x σ) ≤ d * Fintype.card (Run P)) :
    ({a ∈ E | a x < a y}.ncard / E.ncard : ℚ) ∈ Set.Icc ((1-d)/2) ((1+d)/2) := by
  let T : Finset (Run P) := univ.filter (fun σ => σ.f x < σ.f y)
  have hcard : E.ncard = Fintype.card (Run P) := by
    have h : E = hom '' (Set.univ : Set (Run P)) := by
      ext a
      rw [he, ← hom_iff]
      simp
    rw [h, Set.ncard_image_of_injective _ hom_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcount : {a ∈ E | a x < a y}.ncard = T.card := by
    have h : {a ∈ E | a x < a y} = hom '' (T : Set (Run P)) := by
      ext a
      rw [Set.mem_ofPred_eq, he, ← hom_iff]
      constructor
      · rintro ⟨⟨σ,rfl⟩,hσ⟩
        exact ⟨σ,mem_filter.mpr ⟨mem_univ _,hσ⟩,rfl⟩
      · rintro ⟨σ,hσ,rfl⟩
        exact ⟨⟨σ,rfl⟩,(mem_filter.mp hσ).2⟩
    rw [h, Set.ncard_image_of_injective _ hom_inj, Set.ncard_coe_finset]
  have neg : (∑ σ : Run P, bias y x σ) = - ∑ σ : Run P, bias x y σ := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro σ _
    have := σ.inj.ne hne
    unfold bias
    split_ifs <;> norm_num <;> omega
  have heq : (∑ σ : Run P, bias x y σ) = 2*(T.card:ℚ) - Fintype.card (Run P) := by
    have h' (σ : Run P) : bias x y σ =
        2 * (if σ.f x < σ.f y then (1:ℚ) else 0) - 1 := by
      unfold bias
      split_ifs <;> norm_num
    simp_rw [h']
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp [T]
  have : Nonempty (Run P) := runs_exist P
  have hp : (0:ℚ) < Fintype.card (Run P) := by exact_mod_cast Fintype.card_pos
  rw [hcount,hcard,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

/-- General estimate in terms of the extension counts from the question.
There is no height assumption. -/
theorem quantitative_probability (E : Set (P →o ℕ))
    (he : ∀ a, a ∈ E ↔ Set.range a = Set.Icc 1 (Nat.card P))
    (M : Finset P) (hm : ∀ x ∈ M, ∀ y, ¬ y < x) (hM : 2 ≤ M.card)
    (d : ℚ) (hd : ((Fintype.card P:ℚ)-1)/(Fintype.card P+1) +
      ((Fintype.card P:ℚ)-1)/(11*Fintype.card P) * ((Fintype.card P:ℚ)-M.card)
      ≤ ((M.card:ℚ)-1)*d) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧
      ({a ∈ E | a x < a y}.ncard / E.ncard : ℚ) ∈ Set.Icc ((1-d)/2) ((1+d)/2) := by
  obtain ⟨x,hx,y,hy,hxy,u,v⟩ := quantitative M hm hM (Fintype.card P) d
    (fun x _ σ => by exact_mod_cast (gap_ok σ x).1) hd
  exact ⟨x,hx,y,hy,hxy,probability_bound E he d x y hxy u v⟩

/-- For a poset of height at most two and size at least eight the larger
extreme layer satisfies the quantitative balance criterion. -/
theorem height_two (hn : 8 ≤ Fintype.card P) (ht : ∀ a b c : P, ¬ (a < b ∧ b < c))
    (E : Set (P →o ℕ)) (he : ∀ a, a ∈ E ↔ Set.range a = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({a ∈ E | a x < a y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  obtain ⟨x,y,hxy,u,v⟩ := layer_counts hn ht
  refine ⟨x,y,?_⟩
  have h := probability_bound E he (1/3) x y hxy u v
  rw [show ((1:ℚ)-1/3)/2 = 1/3 by norm_num, show ((1:ℚ)+1/3)/2 = 2/3 by norm_num] at h
  exact h

end
end OMA.OrderBias

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R2.H1 := by
  intro P hfin hpo _ _ _ hn _ _ _ _ ht E he
  let : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hn
  exact OMA.OrderBias.height_two hn ht E he

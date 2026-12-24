import OMAReductions.R_mo_444983_R1_H3_R1_H2_R1

/-!
Credit: @WahajAB.

Recover the first odd content moment from the deletion profile.

We count deletions with falling-factorial minors. Polarization of the
comparison with the transposed pair cancels the linear terms. Only
a double hook calculation remains, recovering the square of the first
nonzero odd content moment.
-/

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

/-- The empty shape padded to l+1 rows. -/
def ground (l : ℕ) (i : Fin (l+1)) : ℕ := l - i.val

def wt (b : Fin (l+1) → ℕ) : ℕ := ∑ i, b i

lemma wt_set (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (v : ℕ) :
    wt (Function.update b i v) + b i = wt b + v := by
  unfold wt
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ b (mem_univ i),
    Function.update_self]
  have e : ∑ j ∈ univ.erase i, Function.update b i v j =
      ∑ j ∈ univ.erase i, b j :=
    sum_congr rfl fun _ h => Function.update_of_ne (mem_erase.mp h).1 _ _
  rw [e]
  omega

lemma ground_anti (l : ℕ) : StrictAnti (ground l) := by
  intro i j h
  unfold ground
  omega

lemma anti_gap {b : Fin (l+1) → ℕ} (hb : StrictAnti b)
    {i j} (ij : i ≤ j) : b j + j.val ≤ b i + i.val := by
  have mon : Antitone (fun r => b r + r.val) := by
    rw [Fin.antitone_iff_succ_le]
    intro r
    have h := hb (show r.castSucc < r.succ from Fin.castSucc_lt_succ)
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  exact mon ij

lemma ground_le {b : Fin (l+1) → ℕ} (hb : StrictAnti b)
    (i : Fin (l+1)) : ground l i ≤ b i := by
  have h := anti_gap hb (Fin.le_last i)
  simp only [Fin.val_last] at h
  unfold ground
  omega

lemma ground_of_le {b : Fin (l+1) → ℕ} (hb : StrictAnti b)
    (hw : wt b ≤ wt (ground l)) : b = ground l := by
  funext i
  by_contra bad
  have h : wt (ground l) < wt b :=
    sum_lt_sum (fun i _ => ground_le hb i)
      ⟨i, mem_univ i, lt_of_le_of_ne (ground_le hb i) (Ne.symm bad)⟩
  exact h.not_ge hw

/-- An injection on l+1 nonnegative integers cannot beat 0,...,l. -/
lemma low_injective {b : Fin (l+1) → ℕ} (hb : Function.Injective b)
    (hw : wt b ≤ wt (ground l)) :
    wt b = wt (ground l) ∧ ∀ i, b i ≤ l := by
  let S := univ.image b
  have sc : S.card = l+1 := by
    unfold S
    rw [card_image_of_injective _ hb, card_univ, Fintype.card_fin]
  let t : Fin (l+1) → ℕ := fun i => S.orderEmbOfFin sc (Fin.rev i)
  have st : StrictAnti t := fun _ _ h =>
    (S.orderEmbOfFin sc).strictMono (Fin.rev_lt_rev.mpr h)
  have ti : univ.image t = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact orderEmbOfFin_mem _ _ _
    · rw [sc, card_image_of_injective _ st.injective, card_univ, Fintype.card_fin]
  have tw : wt t = wt b := by
    have h := congrArg (fun T : Finset ℕ => ∑ x ∈ T, x) ti
    change (∑ x ∈ univ.image t, x) = ∑ x ∈ univ.image b, x at h
    rw [sum_image st.injective.injOn, sum_image hb.injOn] at h
    exact h
  have tg := ground_of_le st (tw.trans_le hw)
  refine ⟨tw.symm.trans (congrArg wt tg), fun i => ?_⟩
  have h : b i ∈ S := mem_image_of_mem b (mem_univ i)
  rw [← ti, tg] at h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  rw [← e]
  exact Nat.sub_le ..

/-- The strict occupied levels of weight m above the ground. -/
noncomputable def states (l m : ℕ) : Finset (Fin (l+1) → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (l+1) => range (wt (ground l)+m+1))).filter
    (fun b => StrictAnti b ∧ wt b = wt (ground l) + m)

lemma mem_states (b : Fin (l+1) → ℕ) :
    b ∈ states l m ↔ StrictAnti b ∧ wt b = wt (ground l) + m := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),h⟩
  have e : b i ≤ wt b := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma wt_permutation {b : Fin (l+1) → ℕ} (hb : Function.Injective b)
    (lo : ∀ i, b i ≤ l) : wt b = wt (ground l) := by
  have full (a : Fin (l+1) → ℕ) (inj : Function.Injective a)
      (ha : ∀ i, a i ≤ l) : univ.image a = range (l+1) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (ha j))
    · rw [card_range, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hg := (ground_anti l).injective
  have e := (full _ hb lo).trans (full _ hg (fun _ => Nat.sub_le ..)).symm
  have h := congrArg (fun T : Finset ℕ => ∑ x ∈ T, x) e
  rw [sum_image hb.injOn, sum_image hg.injOn] at h
  exact h

lemma hit_high {b : Fin (l+1) → ℕ} (hb : Function.Injective b)
    (sum : wt (ground l) < wt b) : ∃ i, l < b i := by
  by_contra! le
  exact sum.ne (wt_permutation hb le).symm

lemma states_top {b : Fin (l+1) → ℕ} (hb : b ∈ states l m)
    (hm : 0 < m) : l < b 0 := by
  obtain ⟨st,hw⟩ := (mem_states b).mp hb
  obtain ⟨i,hi⟩ := hit_high st.injective (by omega)
  exact hi.trans_le (st.antitone (Fin.zero_le i))

/-- Move the jth ground slot to the first position. -/
def rotate (l j : ℕ) (i : Fin (l+1)) : ℕ :=
  if i = 0 then l - j else if i.val ≤ j then l - i.val + 1 else l - i.val

def hook (l m j : ℕ) : Fin (l+1) → ℕ :=
  Function.update (rotate l j) 0 (l - j + m)

def lower (m : ℕ) (b : Fin (l+1) → ℕ) : Fin (l+1) → ℕ :=
  Function.update b 0 (b 0 - m)

lemma hook_top (l m j : ℕ) : hook l m j 0 = l - j + m := by
  simp [hook]

lemma lower_hook (l m j : ℕ) : lower m (hook l m j) = rotate l j := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [lower, hook_top, rotate]
  · simp only [lower, hook, Function.update_of_ne h]

lemma rotate_zero (l : ℕ) : rotate l 0 = ground l := by
  funext i
  unfold rotate ground
  have z : (0 : Fin (l+1)).val = 0 := rfl
  split_ifs <;> omega

lemma rotate_next (j : ℕ) (hj : j < l) :
    rotate l (j+1) = rotate l j ∘ Equiv.swap 0 (⟨j+1, by omega⟩ : Fin (l+1)) := by
  funext i
  simp only [Function.comp_apply, Equiv.swap_apply_def, rotate]
  have z : (0 : Fin (l+1)).val = 0 := rfl
  have v : (⟨j+1,by omega⟩ : Fin (l+1)).val = j+1 := rfl
  split_ifs <;> omega

lemma rotate_principle (j : ℕ) (hj : j ≤ l) :
    wt (rotate l j) = wt (ground l) ∧ Function.Injective (rotate l j) := by
  induction j with
  | zero =>
      rw [rotate_zero]
      exact ⟨rfl, (ground_anti l).injective⟩
  | succ j ih =>
      obtain ⟨w,i⟩ := ih (by omega)
      rw [rotate_next j hj]
      exact ⟨(Equiv.sum_comp (Equiv.swap 0 (⟨j+1, by omega⟩ : Fin (l+1)))
        (rotate l j)).trans w, i.comp (Equiv.injective _)⟩

lemma hook_mem {j : ℕ} (hj : j < m) (hml : m ≤ l+1) :
    hook l m j ∈ states l m := by
  rw [mem_states]
  constructor
  · intro i k h
    simp only [hook, Function.update_apply, rotate]
    have z : (0 : Fin (l+1)).val = 0 := rfl
    split_ifs <;> omega
  · have w := wt_set (rotate l j) 0 (l-j+m)
    rw [(rotate_principle j (by omega : j ≤ l)).1, show rotate l j 0 = l-j by simp [rotate]] at w
    unfold hook
    omega

/-- In a strict list at height m, lowering the first row by m leaves
distinct labels only in the hook case. -/
theorem sparse_hook {b : Fin (l+1) → ℕ} (hb : b ∈ states l m)
    (hm : 0 < m) (hml : m ≤ l+1) (inj : Function.Injective (lower m b)) :
    ∃ j ∈ range m, b = hook l m j := by
  have top := states_top hb hm
  obtain ⟨st,hw⟩ := (mem_states b).mp hb
  have lw : wt (lower m b) = wt (ground l) := by
    have e := wt_set b 0 (b 0 - m)
    unfold lower
    omega
  have low := (low_injective inj lw.le).2 0
  simp only [lower, Function.update_self] at low
  let j := l - (b 0 - m)
  have jl : j ≤ l := Nat.sub_le ..
  have jm : j < m := by unfold j; omega
  have topj : b 0 = l-j+m := by unfold j; omega
  refine ⟨j,mem_range.mpr jm,?_⟩
  have hle (i : Fin (l+1)) : hook l m j i ≤ b i := by
    by_cases iz : i = 0
    · subst i; rw [hook_top, topj]
    simp only [hook, Function.update_of_ne iz, rotate, if_neg iz]
    split
    · next hij =>
      let k : Fin (l+1) := ⟨j,by omega⟩
      have kv : k.val = j := rfl
      have kn : k ≠ 0 := by
        have z : (0 : Fin (l+1)).val = 0 := rfl
        omega
      have e := (inj.ne kn)
      simp only [lower, Function.update_of_ne kn, Function.update_self] at e
      have g := ground_le st k
      unfold ground at g
      have h := anti_gap st (show i ≤ k by omega)
      omega
    · exact ground_le st i
  have w := ((mem_states _).mp (hook_mem jm hml)).2
  funext i
  by_contra bad
  have t : wt (hook l m j) < wt b :=
    sum_lt_sum (fun r _ => hle r) ⟨i, mem_univ i, lt_of_le_of_ne (hle i) (Ne.symm bad)⟩
  omega

/-- An arbitrary rational matrix whose rows are indexed by occupied labels. -/
def alt (K : ℕ → Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) : ℚ :=
  (Matrix.of fun i j => K (b i) j).det

lemma alt_zero {b : Fin (l+1) → ℕ} (bad : ¬ Function.Injective b)
    (K : ℕ → Fin (l+1) → ℚ) : alt K b = 0 := by
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,e,h⟩ := bad
  apply Matrix.det_zero_of_row_eq h
  funext r
  simp [e]

lemma rotate_alt_succ (K : ℕ → Fin (l+1) → ℚ) (j : ℕ) (hj : j < l) :
    alt K (rotate l (j+1)) = -alt K (rotate l j) := by
  let x : Fin (l+1) := ⟨j+1,by omega⟩
  have xn : 0 ≠ x := by intro e; have v := congrArg Fin.val e; change 0 = j+1 at v; omega
  rw [rotate_next j hj]
  have h := Matrix.det_permute (Equiv.swap 0 x)
    (Matrix.of fun i r => K (rotate l j i) r)
  rw [Equiv.Perm.sign_swap xn] at h
  simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] using! h

lemma alt_odd_sum (K : ℕ → Fin (l+1) → ℚ) (d : ℕ) (h : 2*d+1 ≤ l+1) :
    (∑ j ∈ range (2*d+1), alt K (rotate l j)) = alt K (ground l) := by
  induction d with
  | zero => simp [rotate_zero]
  | succ d ih =>
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega, sum_range_succ, sum_range_succ,
      ih (by omega), rotate_alt_succ K (2*d+1) (by omega)]
    ring

/-- The ordered hooks have alternating determinant signs, hence sum
to one ground determinant at odd height. No rank assumption on K. -/
theorem hook_sum (K : ℕ → Fin (l+1) → ℚ) (hm : Odd m) (hml : m ≤ l+1) :
    (∑ b ∈ states l m, alt K (lower m b)) = alt K (ground l) := by
  classical
  have mp : 0 < m := by obtain ⟨d,e⟩ := hm; omega
  let S := (states l m).filter fun b => Function.Injective (lower m b)
  have small : (∑ b ∈ S, alt K (lower m b)) = ∑ b ∈ states l m, alt K (lower m b) := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    exact alt_zero (fun h => hn (mem_filter.mpr ⟨hb,h⟩)) K
  have transfer : (∑ j ∈ range m, alt K (rotate l j)) = ∑ b ∈ S, alt K (lower m b) := by
    apply sum_bij (fun j _ => hook l m j)
    · intro j hj
      have jm := mem_range.mp hj
      refine mem_filter.mpr ⟨hook_mem jm hml, ?_⟩
      rw [lower_hook]
      exact (rotate_principle j (by omega : j ≤ l)).2
    · intro i hi j hj e
      have h := congrFun e 0
      rw [hook_top, hook_top] at h
      simp only [mem_range] at hi hj
      omega
    · intro b hb
      obtain ⟨hx,hy⟩ := mem_filter.mp hb
      obtain ⟨j,jm,e⟩ := sparse_hook hx mp hml hy
      exact ⟨j,jm,e.symm⟩
    · intro j _
      rw [lower_hook]
  rw [← small, ← transfer]
  obtain ⟨d,rfl⟩ := hm
  exact alt_odd_sum K d hml

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

/-- 1/(x-k)!, with value zero on negative differences. -/
def hit (x k : ℕ) : ℚ := if k ≤ x then (Nat.factorial (x-k) : ℚ)⁻¹ else 0

lemma hit_shift (x k : ℕ) :
    ((x : ℚ) - k) * hit x k = if x = 0 then 0 else hit (x-1) k := by
  rcases lt_trichotomy x k with h|rfl|h
  · simp [hit, not_le_of_gt h, show ¬ k ≤ x - 1 by omega]
  · by_cases hx : x = 0
    · simp [hx]
    · simp [hit, hx, show ¬ x ≤ x - 1 by omega]
  · have hx : x ≠ 0 := by omega
    rw [if_neg hx, hit, if_pos h.le, hit, if_pos (by omega : k ≤ x-1),
      show x-k = (x-1-k)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [← Nat.cast_sub h.le, show x-k = (x-1-k)+1 by omega]
    have hn : (((x-1-k+1 : ℕ) : ℚ)) ≠ 0 := by exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [_root_.mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hn, mul_one]

lemma hit_raise (x k : ℕ) : hit x (k+1) = ((x : ℚ) - k) * hit x k := by
  rw [hit_shift]
  by_cases h : x = 0
  · simp [h,hit]
  · rw [if_neg h]
    unfold hit
    simp only [show x - (k+1) = x-1-k by omega, show k+1 ≤ x ↔ k ≤ x-1 by omega]

def minor (x b : Fin (l+1) → ℕ) : ℚ := alt (fun k i => hit (x i) k) b

def dec (x : Fin (l+1) → ℕ) (i : Fin (l+1)) := Function.update x i (x i - 1)

lemma prod_step (x b : Fin (l+1) → ℕ) (σ : Equiv.Perm (Fin (l+1))) :
    ((wt x : ℚ) - wt b) * ∏ i, hit (x i) (b (σ i)) =
    ∑ i, if x i = 0 then 0 else ∏ j, hit (dec x i j) (b (σ j)) := by
  have w : (wt x : ℚ) - wt b = ∑ i, ((x i : ℚ) - b (σ i)) := by
    rw [sum_sub_distrib]
    unfold wt
    rw [Nat.cast_sum, Nat.cast_sum]
    exact congrArg ((∑ i, (x i : ℚ)) - ·) (Equiv.sum_comp σ (fun i => (b i : ℚ))).symm
  rw [w, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (fun j => hit (x j) (b (σ j))) (mem_univ i),
    ← mul_assoc, hit_shift]
  split
  · exact zero_mul _
  · rw [← mul_prod_erase univ (fun j => hit (dec x i j) (b (σ j))) (mem_univ i)]
    unfold dec
    rw [Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Discrete Euler identity, before restricting to legal removals. -/
theorem minor_step (x b : Fin (l+1) → ℕ) :
    ((wt x : ℚ) - wt b) * minor x b =
    ∑ i, if x i = 0 then 0 else minor (dec x i) b := by
  unfold minor alt
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [mul_sum]
  trans ∑ σ : Equiv.Perm (Fin (l+1)), ∑ i,
    ((Equiv.Perm.sign σ : ℤ) : ℚ) *
    (if x i = 0 then 0 else ∏ j, hit (dec x i j) (b (σ j)))
  · refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum, ← prod_step]
    ring
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x i = 0 <;> simp [hi]

lemma terminal_match {x b : Fin (l+1) → ℕ} (sx : StrictAnti x)
    (sb : StrictAnti b) (hw : wt x ≤ wt b) (σ : Equiv.Perm (Fin (l+1)))
    (h : (∏ i, hit (x i) (b (σ i))) ≠ 0) : x = b ∧ σ = 1 := by
  have le (i) : b (σ i) ≤ x i := by
    by_contra e
    exact h (prod_eq_zero (mem_univ i) (by simp [hit,e]))
  have eq (i) : b (σ i) = x i := by
    by_contra ne
    have hs : ∑ j, b (σ j) < ∑ j, x j :=
      sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,lt_of_le_of_ne (le i) ne⟩
    rw [Equiv.sum_comp] at hs
    exact hs.not_ge hw
  have xb : x = b := by
    apply (sx.range_inj sb).mp
    rw [show x = b ∘ σ by funext i; exact (eq i).symm, Set.range_comp, σ.surjective.range_eq, Set.image_univ]
  refine ⟨xb, ?_⟩
  apply Equiv.ext
  intro i
  exact sb.injective ((eq i).trans (congrFun xb i))

theorem terminal_value {x b : Fin (l+1) → ℕ} (sx : StrictAnti x)
    (sb : StrictAnti b) (hw : wt x ≤ wt b) :
    minor x b = if x = b then 1 else 0 := by
  unfold minor alt
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  by_cases e : x = b
  · subst b
    rw [if_pos rfl, sum_eq_single (1 : Equiv.Perm (Fin (l+1)))]
    · simp [hit]
    · intro σ _ ne
      exact mul_eq_zero_of_right _ (by
        by_contra hn
        exact ne (terminal_match sx sb hw σ hn).2)
    · simp
  · rw [if_neg e]
    refine sum_eq_zero fun σ _ => ?_
    exact mul_eq_zero_of_right _ (by
      by_contra hn
      exact e (terminal_match sx sb hw σ hn).1)

end YoungAlternant

/- Chain recurrences and removable rows, from our rank-two argument. -/
namespace YoungAlternant
open Finset YoungDiagram

def betaCorners (μ : YoungDiagram) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun i => μ.rowLen (i+1) < μ.rowLen i)

theorem betaCorners_mem {μ : YoungDiagram} {l i : ℕ} :
    i ∈ betaCorners μ l ↔ i < l ∧ μ.rowLen (i+1) < μ.rowLen i := by
  simp [betaCorners]

def betaCells (rowLen : ℕ → ℕ) (l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range l).sigma (fun i => range (rowLen i))

def betaContent (c : Σ _ : ℕ, ℕ) : ℚ := (c.2 : ℚ) - c.1

def betaCellPair : (Σ _ : ℕ, ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c => (c.1,c.2), by rintro ⟨i,j⟩ ⟨a,b⟩ h; simpa using h⟩

def boxContent (c : ℕ × ℕ) : ℚ := (c.2 : ℚ) - c.1

def boxPow (μ : YoungDiagram) (k : ℕ) : ℚ := ∑ c ∈ μ.cells, (boxContent c)^k

theorem betaCells_map (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0) :
    (betaCells μ.rowLen l).map betaCellPair = μ.cells := by
  ext ⟨i,j⟩
  simp only [mem_map,YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    change (a,b)=(i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (mem_sigma.mp hm).2 |> mem_range.mp
  · intro hj
    have hi : i < l := by
      by_contra! h
      have hs := μ.rowLen_anti l i h
      omega
    exact ⟨⟨i,j⟩, mem_sigma.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩

theorem betaCells_sum (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0)
    (f : ℚ → ℚ) :
    (∑ c ∈ betaCells μ.rowLen l, f (betaContent c)) = ∑ c ∈ μ.cells, f (boxContent c) := by
  rw [← betaCells_map μ l hl, sum_map]
  rfl

theorem betaCornerCell_mem {μ : YoungDiagram} {i : ℕ}
    (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (i, μ.rowLen i - 1) ∈ μ := by
  rw [mem_iff_lt_rowLen]
  omega

theorem betaCornerCell_maximal {μ : YoungDiagram} {i : ℕ}
    (hc : μ.rowLen (i+1) < μ.rowLen i) {c : ℕ × ℕ}
    (h : (i, μ.rowLen i - 1) ≤ c) (hm : c ∈ μ) : c = (i, μ.rowLen i - 1) := by
  obtain ⟨k,j⟩ := c
  have hi : i ≤ k := h.1
  have hj : μ.rowLen i - 1 ≤ j := h.2
  have hjk := mem_iff_lt_rowLen.mp hm
  have hk : k = i := by
    by_contra hh
    have hle := μ.rowLen_anti (i+1) k (by omega)
    omega
  subst k
  exact Prod.ext rfl (by change j = μ.rowLen i - 1; omega)

/-- The predecessor obtained by decrementing the last cell of a legal row. -/
def betaPred (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    YoungDiagram where
  cells := μ.cells.erase (i, μ.rowLen i - 1)
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.mem_coe, Finset.mem_erase] at hb ⊢
    refine ⟨?_, μ.isLowerSet hab hb.2⟩
    intro he
    rw [he] at hab
    exact hb.1 (betaCornerCell_maximal hc hab hb.2)

theorem betaPred_rowLen (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).rowLen = Function.update μ.rowLen i (μ.rowLen i - 1) := by
  funext k
  have H (j : ℕ) : j < (betaPred μ i hc).rowLen k ↔
      j < Function.update μ.rowLen i (μ.rowLen i - 1) k := by
    rw [← mem_iff_lt_rowLen]
    change (k,j) ∈ μ.cells.erase (i, μ.rowLen i - 1) ↔ _
    rw [mem_erase, YoungDiagram.mem_cells, mem_iff_lt_rowLen]
    by_cases h : k = i
    · subst k
      simp only [Function.update_self, ne_eq, Prod.mk.injEq, true_and]
      omega
    · simp [h]
  apply Nat.le_antisymm
  · by_contra! h
    exact (lt_irrefl _) ((H _).mp h)
  · by_contra! h
    exact (lt_irrefl _) ((H _).mpr h)

theorem betaPred_size (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).cells.card + 1 = μ.cells.card := by
  have hm : (i, μ.rowLen i - 1) ∈ μ.cells := betaCornerCell_mem hc
  change (μ.cells.erase _).card + 1 = _
  exact Finset.card_erase_add_one hm

theorem betaPred_padding (μ : YoungDiagram) {l i : ℕ} (hl : μ.rowLen l = 0)
    (hi : i < l) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).rowLen l = 0 := by
  rw [betaPred_rowLen, Function.update_of_ne hi.ne', hl]

theorem betaPred_of_erase {μ ν : YoungDiagram} {i j : ℕ}
    (hm : (i,j) ∈ μ) (he : ν.cells = μ.cells.erase (i,j)) :
    μ.rowLen (i+1) < μ.rowLen i ∧ j = μ.rowLen i - 1 := by
  have hmj := mem_iff_lt_rowLen.mp hm
  have ha : (i,j) ∉ ν := by
    change (i,j) ∉ ν.cells
    rw [he]
    exact Finset.notMem_erase _ _
  have hx (k m : ℕ) (hik : i ≤ k) (hjm : j ≤ m) (hne : (k,m) ≠ (i,j)) :
      ¬ m < μ.rowLen k := by
    intro h
    have hb : (k,m) ∈ ν.cells := by
      rw [he, mem_erase]
      exact ⟨hne, mem_iff_lt_rowLen.mpr h⟩
    exact ha (ν.up_left_mem hik hjm hb)
  have h1 := hx (i+1) j (Nat.le_succ _) le_rfl
    (fun e => (Nat.succ_ne_self i) (congrArg Prod.fst e))
  have h2 := hx i (j+1) le_rfl (Nat.le_succ _)
    (fun e => (Nat.succ_ne_self j) (congrArg Prod.snd e))
  omega

/-- This subtype agrees definitionally with the earlier ErasesOne relation. -/
abbrev BetaPredecessors (μ : YoungDiagram) :=
  {ν : YoungDiagram // ∃ i j : ℕ, (i,j) ∈ μ ∧ ν.cells = μ.cells.erase (i,j)}

def betaCornerToPred (μ : YoungDiagram) (l : ℕ) (i : ↥(betaCorners μ l)) :
    BetaPredecessors μ :=
  ⟨betaPred μ i.1 (betaCorners_mem.mp i.2).2, i.1, μ.rowLen i.1 - 1,
    betaCornerCell_mem (betaCorners_mem.mp i.2).2, rfl⟩

theorem betaCornerToPred_bijective (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    Function.Bijective (betaCornerToPred μ l) := by
  constructor
  · intro a b he
    apply Subtype.ext
    by_contra hne
    have ha := (betaCorners_mem.mp a.2).2
    have hb := (betaCorners_mem.mp b.2).2
    have hr := congrArg (fun v : BetaPredecessors μ => v.1.rowLen a.1) he
    change (betaPred μ a.1 ha).rowLen a.1 = (betaPred μ b.1 hb).rowLen a.1 at hr
    rw [betaPred_rowLen, betaPred_rowLen, Function.update_self,
        Function.update_of_ne hne] at hr
    omega
  · rintro ⟨ν,i,j,hm,he⟩
    obtain ⟨hc,hj⟩ := betaPred_of_erase hm he
    have hi : i < l := by
      by_contra! hn
      have hle := μ.rowLen_anti l i hn
      omega
    refine ⟨⟨i,betaCorners_mem.mpr ⟨hi,hc⟩⟩, ?_⟩
    apply Subtype.ext
    change betaPred μ i hc = ν
    ext c
    change c ∈ μ.cells.erase (i, μ.rowLen i - 1) ↔ c ∈ ν.cells
    rw [he, hj]

noncomputable def betaPredEquiv (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    ↥(betaCorners μ l) ≃ BetaPredecessors μ :=
  Equiv.ofBijective _ (betaCornerToPred_bijective μ hl)

def publishedDeletions (sh : YoungDiagram) (k : ℕ) : Set (Fin (k+1) → YoungDiagram) :=
  {p | p 0=sh ∧ ∀ i : Fin k,
    p i.succ≤p i.castSucc ∧ (p i.castSucc).cells.card=(p i.succ).cells.card+1}

theorem betaErases_iff_card_step (mu nu : YoungDiagram) :
    (∃ i j : ℕ, (i,j) ∈ mu ∧ nu.cells = mu.cells.erase (i,j)) ↔ nu ≤ mu ∧ mu.cells.card = nu.cells.card+1 := by
  classical
  constructor
  · rintro ⟨i,j,hm,he⟩
    have hm' : (i,j) ∈ mu.cells := hm
    constructor
    · apply cells_subset_iff.mp
      rw [he]
      exact Finset.erase_subset _ _
    · rw [he,Finset.card_erase_of_mem hm']
      have hh := Finset.card_pos.mpr ⟨_,hm'⟩
      omega
  · rintro ⟨hle,hc⟩
    have hs := cells_subset_iff.mpr hle
    have one : (mu.cells \ nu.cells).card=1 := by
      rw [Finset.card_sdiff_of_subset hs,hc]
      omega
    obtain ⟨⟨i,j⟩,he⟩ := Finset.card_eq_one.mp one
    have mem : (i,j)∈mu.cells \ nu.cells := by rw [he]; simp
    refine ⟨i,j,(Finset.mem_sdiff.mp mem).1,?_⟩
    ext z
    rw [Finset.mem_erase]
    refine ⟨fun hz=>⟨?_,hs hz⟩, ?_⟩
    · rintro rfl
      exact (Finset.mem_sdiff.mp mem).2 hz
    · rintro ⟨hn,hm⟩
      by_contra hw
      have hd : z∈mu.cells \ nu.cells := Finset.mem_sdiff.mpr ⟨hm,hw⟩
      rw [he] at hd
      exact hn (Finset.mem_singleton.mp hd)

def betaDown (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : μ.rowLen (i+1) < μ.rowLen i then betaPred μ i h else μ

theorem betaDown_eq {μ : YoungDiagram} {i : ℕ} (hc : μ.rowLen (i+1) < μ.rowLen i) :
    betaDown μ i = betaPred μ i hc := dif_pos hc

theorem betaDown_size {μ : YoungDiagram} {l i : ℕ} (hi : i ∈ betaCorners μ l) :
    (betaDown μ i).cells.card + 1 = μ.cells.card := by
  rw [betaDown_eq (betaCorners_mem.mp hi).2]
  exact betaPred_size _ _ _

theorem betaDown_step {μ : YoungDiagram} {l i : ℕ} (hi : i ∈ betaCorners μ l) :
    betaDown μ i ≤ μ ∧ μ.cells.card = (betaDown μ i).cells.card + 1 := by
  rw [betaDown_eq (betaCorners_mem.mp hi).2, ← betaErases_iff_card_step]
  exact ⟨i, μ.rowLen i - 1, betaCornerCell_mem (betaCorners_mem.mp hi).2, rfl⟩

theorem betaDown_eq_pred (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0)
    (i : ↥(betaCorners μ l)) :
    betaDown μ i.1 = (betaPredEquiv μ hl i).1 :=
  betaDown_eq (betaCorners_mem.mp i.2).2

def betaConsDeletion (μ : YoungDiagram) (l k : ℕ) :
    (Σ i : ↥(betaCorners μ l), publishedDeletions (betaDown μ i.1) k) →
      publishedDeletions μ (k+1) := fun q =>
  ⟨Fin.cons (α := fun _ => YoungDiagram) μ q.2.1, Fin.cons_zero _ _, by
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,q.2.2.1]
      exact betaDown_step q.1.2
    | succ j =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact q.2.2.2 j⟩

theorem betaConsDeletion_bijective (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) (k : ℕ) :
    Function.Bijective (betaConsDeletion μ l k) := by
  constructor
  · rintro ⟨a,p⟩ ⟨b,q⟩ he
    have hpq : p.val = q.val := by
      funext j
      have h := congrArg (fun t : publishedDeletions μ (k+1) => t.1 j.succ) he
      simpa only [betaConsDeletion,Fin.cons_succ] using h
    have hab : a = b := by
      apply (betaPredEquiv μ hl).injective
      apply Subtype.ext
      rw [← betaDown_eq_pred, ← betaDown_eq_pred, ← p.2.1, ← q.2.1, hpq]
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hpq)
  · intro p
    have hstep := p.2.2 0
    rw [Fin.castSucc_zero,p.2.1,← betaErases_iff_card_step] at hstep
    obtain ⟨a,ha⟩ := (betaPredEquiv μ hl).surjective ⟨_,hstep⟩
    have hzero : p.1 (0 : Fin (k+1)).succ = betaDown μ a.1 := by
      rw [betaDown_eq_pred μ hl a,ha]
    let q : publishedDeletions (betaDown μ a.1) k :=
      ⟨fun j => p.1 j.succ,hzero,fun j => p.2.2 j.succ⟩
    refine ⟨⟨a,q⟩,?_⟩
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero =>
      simpa only [betaConsDeletion,Fin.cons_zero] using p.2.1.symm
    | succ j =>
      simp only [betaConsDeletion,Fin.cons_succ,q]

noncomputable def betaDeletionEquiv (μ : YoungDiagram) {l : ℕ}
    (hl : μ.rowLen l = 0) (k : ℕ) :
    publishedDeletions μ (k+1) ≃
      Σ i : ↥(betaCorners μ l), publishedDeletions (betaDown μ i.1) k :=
  (Equiv.ofBijective _ (betaConsDeletion_bijective μ hl k)).symm

theorem young_card_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card := by
  unfold YoungDiagram.transpose
  simp

theorem young_boxPow_transpose (μ : YoungDiagram) (k : ℕ) :
    boxPow μ.transpose k = (-1:ℚ)^k * boxPow μ k := by
  unfold boxPow YoungDiagram.transpose
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply]
  have h (c : ℕ × ℕ) : boxContent ((Equiv.prodComm ℕ ℕ) c) = (-1:ℚ)*boxContent c := by
    rcases c with ⟨i,j⟩
    simp [boxContent,Equiv.prodComm_apply]
  simp_rw [h, mul_pow, Finset.mul_sum]

theorem transpose_published_mem (μ : YoungDiagram) (k : ℕ) (p : Fin (k+1) → YoungDiagram) :
    (fun i => (p i).transpose) ∈ publishedDeletions μ.transpose k ↔
     p ∈ publishedDeletions μ k := by
  change ((p 0).transpose = μ.transpose ∧ ∀ i : Fin k,
    (p i.succ).transpose ≤ (p i.castSucc).transpose ∧
      (p i.castSucc).transpose.cells.card=(p i.succ).transpose.cells.card+1) ↔ _
  simp only [YoungDiagram.transpose_eq_iff,YoungDiagram.transpose_le_iff,
    young_card_transpose,publishedDeletions,Set.mem_ofPred_eq]

noncomputable def published_transpose_equiv (μ : YoungDiagram) (k : ℕ) :
    publishedDeletions μ k ≃ publishedDeletions μ.transpose k where
  toFun p := ⟨fun i => (p.1 i).transpose,(transpose_published_mem _ _ _).mpr p.2⟩
  invFun p := ⟨fun i => (p.1 i).transpose,by
    simpa only [YoungDiagram.transpose_transpose] using
      (transpose_published_mem μ.transpose k p.1).mpr p.2⟩
  left_inv p := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)
  right_inv p := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)

theorem publishedDeletions_transpose (μ : YoungDiagram) (k : ℕ) :
    (publishedDeletions μ.transpose k).ncard = (publishedDeletions μ k).ncard :=
  (Nat.card_congr (published_transpose_equiv μ k)).symm

theorem betaPadding_col (μ : YoungDiagram) : μ.rowLen (μ.colLen 0) = 0 := by
  by_contra h
  have hm : (μ.colLen 0, 0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact lt_irrefl _ (mem_iff_lt_colLen.mp hm)

theorem betaPadding_card (μ : YoungDiagram) : μ.rowLen μ.cells.card = 0 := by
  have h : μ.colLen 0 ≤ μ.cells.card := by
    rw [μ.colLen_eq_card]
    exact card_le_card (filter_subset _ _)
  exact Nat.eq_zero_of_le_zero ((μ.rowLen_anti _ _ h).trans (betaPadding_col μ).le)

/-- Exactly the unrestricted finite chain count in the triangular transform. -/
noncomputable def betaCount (μ : YoungDiagram) (k : ℕ) : ℚ :=
  (publishedDeletions μ k).ncard

abbrev betaDeletion_unique (μ : YoungDiagram) : Unique (publishedDeletions μ 0) where
  default := ⟨fun _ => μ, rfl, fun i => Fin.elim0 i⟩
  uniq p := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact p.2.1

theorem betaDeletion_finite (μ : YoungDiagram) (k : ℕ) : Finite (publishedDeletions μ k) := by
  induction k generalizing μ with
  | zero =>
    let _ := betaDeletion_unique μ
    infer_instance
  | succ k ih =>
    let _ (i : ↥(betaCorners μ (μ.colLen 0))) :
        Finite (publishedDeletions (betaDown μ i.1) k) := ih _
    exact Finite.of_equiv _ (betaDeletionEquiv μ (betaPadding_col μ) k).symm

theorem betaCount_zero (μ : YoungDiagram) : betaCount μ 0 = 1 := by
  let _ := betaDeletion_unique μ
  change (Nat.card (publishedDeletions μ 0) : ℚ) = 1
  rw [Nat.card_unique, Nat.cast_one]

theorem betaCount_step (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) (k : ℕ) :
    betaCount μ (k+1) = ∑ i ∈ betaCorners μ l, betaCount (betaDown μ i) k := by
  let _ (i : ↥(betaCorners μ l)) : Finite (publishedDeletions (betaDown μ i.1) k) :=
    betaDeletion_finite _ _
  change (Nat.card (publishedDeletions μ (k+1)) : ℚ) = _
  rw [Nat.card_congr (betaDeletionEquiv μ hl k), Nat.card_sigma, Nat.cast_sum]
  exact sum_coe_sort (betaCorners μ l) (fun i => betaCount (betaDown μ i) k)

theorem betaCount_positive (μ : YoungDiagram) (k : ℕ) (hk : μ.cells.card = k) :
    0 < betaCount μ k := by
  induction k generalizing μ with
  | zero => rw [betaCount_zero]; exact zero_lt_one
  | succ k ih =>
    have cp : 0 < μ.colLen 0 := by
      obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp (by omega : 0 < μ.cells.card)
      exact mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) h)
    let i := μ.colLen 0 - 1
    have h : i < μ.colLen 0 := by unfold i; omega
    have hi : i ∈ betaCorners μ (μ.colLen 0) := by
      rw [betaCorners_mem]
      refine ⟨h,?_⟩
      rw [show i+1 = μ.colLen 0 by unfold i; omega, betaPadding_col]
      exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
    rw [betaCount_step μ (betaPadding_col μ)]
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    exact ⟨i,hi,ih _ (by have := betaDown_size hi; omega)⟩

variable {l m : ℕ}

def nodes (D : YoungDiagram) (l : ℕ) (i : Fin (l+1)) : ℕ :=
  D.rowLen i + ground l i

lemma nodes_strict (D : YoungDiagram) (l : ℕ) : StrictAnti (nodes D l) := by
  intro i j h
  unfold nodes
  exact Nat.add_lt_add_of_le_of_lt (D.rowLen_anti i j h.le) (ground_anti l h)

lemma nodes_wt (D : YoungDiagram) (h : D.rowLen (l+1) = 0) :
    wt (nodes D l) = wt (ground l) + D.cells.card := by
  have e := congrArg Finset.card (betaCells_map D _ h)
  simp only [betaCells, card_map, card_sigma, card_range] at e
  unfold wt nodes
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range D.rowLen, e, add_comm]

lemma nodes_down (D : YoungDiagram) (i : Fin (l+1))
    (h : D.rowLen (i.val+1) < D.rowLen i) :
    nodes (betaDown D i) l = dec (nodes D l) i := by
  funext j
  unfold dec nodes
  rw [betaDown_eq h, betaPred_rowLen]
  by_cases e : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
    omega
  · rw [Function.update_of_ne e, Function.update_of_ne (show j.val ≠ i.val from e ∘ Fin.ext)]

theorem minor_corners (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (b : Fin (l+1) → ℕ) :
    ((wt (nodes D l) : ℚ) - wt b) * minor (nodes D l) b =
    ∑ i ∈ betaCorners D (l+1), minor (nodes (betaDown D i) l) b := by
  rw [minor_step, betaCorners, sum_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : D.rowLen (i.val+1) < D.rowLen i
  · have hpos : nodes D l i ≠ 0 := by unfold nodes; omega
    rw [if_pos h, if_neg hpos, nodes_down D i h]
  rw [if_neg h]
  split
  · rfl
  · next hn =>
    have same : D.rowLen (i.val+1) = D.rowLen i :=
      le_antisymm (D.rowLen_anti _ _ (Nat.le_succ _)) (not_lt.mp h)
    have il : i.val < l := by
      by_contra ni
      rw [show i.val + 1 = l+1 by omega, hl] at same
      unfold nodes ground at hn
      omega
    let j : Fin (l+1) := ⟨i.val+1,by omega⟩
    have jv : j.val = i.val+1 := rfl
    have ne : j ≠ i := by omega
    have e : dec (nodes D l) i j = dec (nodes D l) i i := by
      unfold dec nodes ground
      rw [Function.update_of_ne ne, Function.update_self, jv, same]
      omega
    apply Matrix.det_zero_of_column_eq ne
    intro k
    simp [e]

noncomputable def total (D : YoungDiagram) (l m : ℕ) : ℚ :=
  ∑ b ∈ states l m, minor (nodes D l) b

lemma total_terminal (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hm : D.cells.card = m) : total D l m = 1 := by
  have sc : nodes D l ∈ states l m :=
    (mem_states _).mpr ⟨nodes_strict _ _, by rw [nodes_wt D hl, hm]⟩
  unfold total
  rw [sum_eq_single_of_mem _ sc]
  · rw [terminal_value (nodes_strict _ _) (nodes_strict _ _) le_rfl, if_pos rfl]
  · intro b hb hn
    obtain ⟨st,eq⟩ := (mem_states _).mp hb
    rw [terminal_value (nodes_strict _ _) st (by rw [eq,nodes_wt D hl,hm]), if_neg (Ne.symm hn)]

lemma total_too_high (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hm : D.cells.card < m) : total D l m = 0 := by
  refine sum_eq_zero fun b hb => ?_
  obtain ⟨st,eq⟩ := (mem_states _).mp hb
  have w : wt (nodes D l) < wt b := by rw [nodes_wt D hl,eq]; omega
  rw [terminal_value (nodes_strict _ _) st w.le, if_neg (ne_of_apply_ne wt w.ne)]

lemma total_step (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (r : ℕ)
    (hm : D.cells.card = m + r) :
    (r : ℚ) * total D l m = ∑ i ∈ betaCorners D (l+1), total (betaDown D i) l m := by
  unfold total
  rw [mul_sum, sum_comm (s := betaCorners D (l+1))]
  refine sum_congr rfl fun b hb => ?_
  have eq := ((mem_states _).mp hb).2
  rw [← minor_corners D hl, nodes_wt D hl, hm, eq]
  push_cast
  ring

/-- The factorial-scaled determinant sum counts the published chains.
This has no dependence on a normalized dimension or a hook-length formula. -/
theorem chain_total (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (r : ℕ)
    (hm : D.cells.card = m + r) :
    betaCount D r = (Nat.factorial r : ℚ) * total D l m := by
  induction r generalizing D with
  | zero =>
    simpa only [betaCount_zero, Nat.factorial_zero, Nat.cast_one, one_mul] using
      (total_terminal D hl (m:=m) hm).symm
  | succ r ih =>
    rw [betaCount_step D hl, Nat.factorial_succ, Nat.cast_mul, mul_comm ((r+1:ℕ) : ℚ),
      mul_assoc, total_step D hl _ hm, mul_sum]
    refine sum_congr rfl fun i hi => ih _ ?_ ?_
    · have co := betaCorners_mem.mp hi
      rw [betaDown_eq co.2]
      exact betaPred_padding D hl co.1 co.2
    · have e := betaDown_size hi
      omega

theorem ground_total (D : YoungDiagram) (l : ℕ) :
    total D l 0 = minor (nodes D l) (ground l) := by
  unfold total
  rw [sum_eq_single_of_mem (ground l) ((mem_states _).mpr ⟨ground_anti _,rfl⟩)]
  intro b hb hn
  obtain ⟨st,w⟩ := (mem_states _).mp hb
  exact (hn (ground_of_le st w.le)).elim

theorem ground_pos (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) :
    0 < minor (nodes D l) (ground l) := by
  have p := betaCount_positive D _ rfl
  rw [chain_total D hl D.cells.card (m := 0) (zero_add _).symm, ground_total] at p
  exact pos_of_mul_pos_right p (Nat.cast_nonneg _)

theorem total_of_profile (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r) (m : ℕ) :
    total D l m = total E l m := by
  by_cases hm : D.cells.card < m
  · rw [total_too_high D hl hm, total_too_high E hl' (hn ▸ hm)]
  let r := D.cells.card - m
  have size : D.cells.card = m + r := by unfold r; omega
  have e := g r (by omega)
  rw [chain_total D hl r size, chain_total E hl' r (hn.symm.trans size)] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) e

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

def ps (x : Fin (l+1) → ℕ) (k : ℕ) : ℚ := ∑ i, (x i : ℚ)^k

def inc (l k : ℕ) (t : ℚ) : ℚ := (t+(l+1:ℚ))^k - (t+l)^k

lemma node_ps (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (k : ℕ) :
    ps (nodes D l) k = ps (ground l) k + ∑ c ∈ D.cells, inc l k (boxContent c) := by
  rw [← betaCells_sum D _ hl]
  unfold betaCells ps
  rw [sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ range (D.rowLen i), inc l k (betaContent ⟨i,j⟩)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold nodes
  generalize D.rowLen i.val = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    unfold inc betaContent ground
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (show i.val ≤ l by omega)]
    rw [show (n:ℚ) - i.val + (l+1:ℚ) = n + 1 + (l - (i.val:ℚ)) by ring,
      show (n:ℚ) - i.val + l = n + (l - (i.val:ℚ)) by ring]
    ring

lemma shift_pow (D : YoungDiagram) (t : ℚ) (k : ℕ) :
    ∑ c ∈ D.cells, (boxContent c+t)^k =
      ∑ i ∈ range (k+1), boxPow D i * t^(k-i) * k.choose i := by
  simp_rw [add_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold boxPow
  rw [sum_mul, sum_mul]

def lowerSum (D : YoungDiagram) (l k : ℕ) : ℚ :=
  ∑ i ∈ range k,
    boxPow D i * (((l:ℚ)+1)^(k+1-i) - (l:ℚ)^(k+1-i)) * (k+1).choose i

lemma triangular (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (k : ℕ) :
    ps (nodes D l) (k+1) =
      ps (ground l) (k+1) + lowerSum D l k + ((k:ℚ)+1) * boxPow D k := by
  rw [node_ps D hl]
  unfold inc lowerSum
  rw [sum_sub_distrib, shift_pow, shift_pow, ← sum_sub_distrib,
    sum_range_succ, sum_range_succ]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left, pow_zero,
    pow_one, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  simp_rw [← sub_mul, ← mul_sub]
  ring

lemma lower_eq (D E : YoungDiagram) (l k : ℕ)
    (h : ∀ i < k, boxPow D i = boxPow E i) : lowerSum D l k = lowerSum E l k := by
  refine sum_congr rfl fun i hi => ?_
  rw [h i (mem_range.mp hi)]

lemma powers_match (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0) (k : ℕ)
    (h : ∀ i < k, boxPow D i = boxPow E i) :
    ∀ j < k+1, ps (nodes D l) j = ps (nodes E l) j := by
  intro j hj
  cases j with
  | zero => simp [ps]
  | succ j =>
    rw [triangular D hl, triangular E hl', lower_eq D E l j (fun i hi => h i (by omega)),
      h j (by omega)]

lemma content_of_power (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0) (k : ℕ)
    (h : ∀ i < k, boxPow D i = boxPow E i)
    (e : ps (nodes D l) (k+1) = ps (nodes E l) (k+1)) : boxPow D k = boxPow E k := by
  rw [triangular D hl, triangular E hl', lower_eq D E l k h] at e
  exact mul_left_cancel₀ (by positivity : (k:ℚ)+1 ≠ 0) (add_left_cancel e)

end YoungAlternant

namespace YoungAlternant

open Finset

variable {l m : ℕ}

def roots (x : Fin (l+1) → ℕ) : Multiset ℚ := univ.val.map fun i => (x i : ℚ)

def elem (x : Fin (l+1) → ℕ) (k : ℕ) : ℚ := (roots x).esymm k

lemma elem_zero (x : Fin (l+1) → ℕ) : elem x 0 = 1 := by
  unfold elem roots
  rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (R := ℚ) (σ := Fin (l+1)) 0 (fun i => (x i : ℚ)), MvPolynomial.esymm_zero, map_one]

lemma newton (x : Fin (l+1) → ℕ) (k : ℕ) (hk : 0 < k) :
    ps x k = (-1 : ℚ)^(k+1) * k * elem x k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : ℚ)^a.1 * elem x a.1 * ps x a.2 := by
  have h := congrArg (MvPolynomial.aeval (R := ℚ) (fun i => (x i : ℚ)))
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin (l+1)) ℚ k hk)
  simp only [map_sub, map_mul, map_neg, map_pow, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  exact h

lemma next_iff {x y : Fin (l+1) → ℕ} {k : ℕ} (hk : 0 < k)
    (h : ∀ j < k, ps x j = ps y j) (he : ∀ j < k, elem x j = elem y j) :
    ps x k = ps y k ↔ elem x k = elem y k := by
  have lower :
      (∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : ℚ)^a.1 * elem x a.1 * ps x a.2) =
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : ℚ)^a.1 * elem y a.1 * ps y a.2 := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨e, t⟩ := mem_filter.mp ha
    rw [HasAntidiagonal.mem_antidiagonal] at e
    rw [Set.mem_Ioo] at t
    rw [he _ t.2, h _ (by omega : a.2 < k)]
  rw [newton x k hk, newton y k hk, lower, sub_left_inj]
  exact mul_right_inj' (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr hk.ne'))

lemma elem_match {x y : Fin (l+1) → ℕ} (h : ∀ j < m, ps x j = ps y j) :
    ∀ j < m, elem x j = elem y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases z : j = 0
    · subst j; rw [elem_zero,elem_zero]
    exact (next_iff (Nat.pos_of_ne_zero z) (fun i hi => h i (hi.trans hj))
      (fun i hi => ih i hi (hi.trans hj))).mp (h j hj)

def stepCoeff (x : Fin (l+1) → ℕ) (i : ℕ) : ℚ := (-1 : ℚ)^i * elem x (i+1)

open Polynomial in
lemma root_zero (x : Fin (l+1) → ℕ) (j : Fin (l+1)) :
    (∑ i ∈ range (l+1+1), (-1:ℚ)^i *
      (elem x i * (x j:ℚ)^(l+1-i))) = 0 := by
  have hj : (x j:ℚ) ∈ YoungAlternant.roots x :=
    Multiset.mem_map.mpr ⟨j,mem_val.mpr (mem_univ _),rfl⟩
  have v : eval (x j:ℚ) (((YoungAlternant.roots x).map fun t => X - C t).prod) = 0 := by
    obtain ⟨s,e⟩ := Multiset.exists_cons_of_mem hj
    rw [e]
    simp
  rw [Multiset.prod_X_sub_X_eq_sum_esymm] at v
  have card : Multiset.card (YoungAlternant.roots x) = l+1 := by
    simp [YoungAlternant.roots]
  simp only [card, eval_finsetSum, eval_mul, eval_pow, eval_neg,
    eval_one, eval_C, eval_X] at v
  exact v

lemma node_rec (x : Fin (l+1) → ℕ) (j : Fin (l+1)) (t : ℕ) (ht : l < t) :
    (x j : ℚ)^t = ∑ i ∈ range (l+1), stepCoeff x i * (x j : ℚ)^(t-(i+1)) := by
  have e := root_zero x j
  rw [sum_range_succ', pow_zero, elem_zero, one_mul, one_mul, Nat.sub_zero] at e
  have rel : (x j:ℚ)^(l+1) =
      ∑ i ∈ range (l+1), stepCoeff x i * (x j:ℚ)^(l+1-(i+1)) := by
    rw [eq_neg_of_add_eq_zero_right e, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold stepCoeff
    rw [pow_succ]
    ring
  calc
    (x j:ℚ)^t = (x j:ℚ)^(l+1) * (x j:ℚ)^(t-(l+1)) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    _ = _ := by
      rw [rel, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [mul_assoc, ← pow_add, show l+1-(i+1)+(t-(l+1))=t-(i+1) by omega]

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

def rowDet (M : Matrix (Fin (l+1)) (Fin (l+1)) ℚ) (i : Fin (l+1)) :
    (Fin (l+1) → ℚ) →ₗ[ℚ] ℚ where
  toFun v := (M.updateRow i v).det
  map_add' u v := Matrix.det_updateRow_add M i u v
  map_smul' a v := Matrix.det_updateRow_smul M i a v

def col (x : Fin (l+1) → ℕ) (b r : ℕ) (j : Fin (l+1)) : ℚ :=
  (x j : ℚ)^r * hit (x j) b

def jet (x b r : Fin (l+1) → ℕ) : ℚ :=
  (Matrix.of fun i j => col x (b i) (r i) j).det

def powerDet (x b : Fin (l+1) → ℕ) : ℚ := alt (col x 0) b

lemma power_jet (x r : Fin (l+1) → ℕ) :
    jet x 0 r = powerDet x r := rfl

lemma minor_jet (x b : Fin (l+1) → ℕ) :
    jet x b 0 = minor x b := by
  simp [jet,minor,alt,col]

lemma jet_set (x b r : Fin (l+1) → ℕ) (i : Fin (l+1)) (a d : ℕ) :
    jet x (Function.update b i a) (Function.update r i d) =
    rowDet (Matrix.of fun t j => col x (b t) (r t) j) i (col x a d) := by
  change _ = (Matrix.updateRow (Matrix.of fun t j => col x (b t) (r t) j) i (col x a d)).det
  apply congrArg Matrix.det
  ext p q
  by_cases e : p = i
  · subst p; simp
  · simp [e]

lemma jet_next (x b r : Fin (l+1) → ℕ) (i : Fin (l+1)) (a d : ℕ) :
    jet x (Function.update b i (a+1)) (Function.update r i d) =
      jet x (Function.update b i a) (Function.update r i (d+1)) -
      (a:ℚ) * jet x (Function.update b i a) (Function.update r i d) := by
  have w : col x (a+1) d = col x a (d+1) - (a:ℚ) • col x a d := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col, hit_raise, pow_succ]
    ring
  rw [jet_set, jet_set, jet_set, w, map_sub, map_smul, smul_eq_mul]

lemma jet_predecessor (x b r : Fin (l+1) → ℕ) (i : Fin (l+1)) (h : 0 < b i) :
    jet x b r = jet x (dec b i) (Function.update r i (r i+1)) -
      ((b i-1:ℕ) : ℚ) * jet x (dec b i) r := by
  have e := jet_next x b r i (b i - 1) (r i)
  rw [Nat.sub_add_cancel h, Function.update_eq_self, Function.update_eq_self] at e
  exact e

lemma wt_add (b r : Fin (l+1) → ℕ) : wt (b+r) = wt b + wt r := by
  simp [wt,sum_add_distrib]

lemma wt_dec (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (h : 0 < b i) :
    wt (dec b i) + 1 = wt b := by
  have e := wt_set b i (b i - 1)
  unfold dec
  omega

/-- Switching from monomials to falling factorials only changes lower rows. -/
theorem jets_convert (x y : Fin (l+1) → ℕ) (u : ℚ) (N : ℕ)
    (sm : ∀ z, wt z < N → powerDet x z - u * powerDet y z = 0)
    (b r : Fin (l+1) → ℕ) (size : wt b + wt r ≤ N) :
    jet x b r - u * jet y b r =
      powerDet x (b+r) - u * powerDet y (b+r) := by
  generalize e : wt b = n
  induction n using Nat.strong_induction_on generalizing b r with
  | h n ih =>
    by_cases bz : b = 0
    · subst b
      rw [zero_add, power_jet, power_jet]
    obtain ⟨i,hi⟩ : ∃ i, 0 < b i := by
      by_contra! hn
      exact bz (funext fun i => Nat.eq_zero_of_le_zero (hn i))
    let r' := Function.update r i (r i+1)
    have w := wt_dec b i hi
    have w' : wt r' = wt r + 1 := by
      have := wt_set r i (r i+1)
      unfold r'
      omega
    have sum : dec b i + r' = b+r := by
      funext j
      by_cases h : j = i
      · subst j
        simp only [Pi.add_apply, dec, r', Function.update_self]
        omega
      · simp [dec,r',h]
    have a := ih (wt (dec b i)) (by omega) (dec b i) r' (by omega) rfl
    have c := ih (wt (dec b i)) (by omega) (dec b i) r (by omega) rfl
    rw [sum] at a
    rw [sm _ (by rw [wt_add]; omega)] at c
    rw [jet_predecessor x b r i hi, jet_predecessor y b r i hi]
    change (jet x (dec b i) r' - _) - u * (jet y (dec b i) r' - _) = _
    linear_combination a - ((b i - 1:ℕ) : ℚ) * c

lemma power_too_low (x b : Fin (l+1) → ℕ) (h : wt b < wt (ground l)) :
    powerDet x b = 0 := by
  apply alt_zero
  intro inj
  exact h.ne (low_injective inj h.le).1

lemma ground_power (x : Fin (l+1) → ℕ) :
    powerDet x (ground l) = minor x (ground l) := by
  have e := jets_convert x x 0 (wt (ground l))
    (fun z h => by rw [power_too_low x z h]; ring) (ground l) 0
    (by simp [wt])
  simpa only [minor_jet,zero_mul,sub_zero,add_zero] using e.symm

lemma power_base_eq {x y b : Fin (l+1) → ℕ}
    (base : powerDet x (ground l) = powerDet y (ground l))
    (hw : wt b ≤ wt (ground l)) :
    powerDet x b = powerDet y b := by
  by_cases hb : Function.Injective b
  · have low := (low_injective hb hw).2
    let f : Fin (l+1) → Fin (l+1) := fun i => ⟨l-b i,by omega⟩
    have fe (i) : ground l (f i) = b i := by
      have := low i
      unfold ground f
      dsimp
      omega
    have inj : Function.Injective f := fun i j h => hb (by rw [← fe i, h, fe])
    let σ := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨inj,rfl⟩)
    have p (v : Fin (l+1) → ℕ) :
        powerDet v b = ((Equiv.Perm.sign σ : ℤ) : ℚ) * powerDet v (ground l) := by
      have e : b = ground l ∘ σ := funext fun i => (fe i).symm
      rw [e]
      exact Matrix.det_permute σ (Matrix.of fun i j => col v 0 (ground l i) j)
    rw [p, p, base]
  · exact (alt_zero hb (col x 0)).trans (alt_zero hb (col y 0)).symm

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l : ℕ}

def downAt (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (j : ℕ) :=
  Function.update b i (b i - (j+1))

lemma down_weight {b : Fin (l+1) → ℕ} {i : Fin (l+1)} {j : ℕ}
    (hi : l < b i) (hj : j ≤ l) :
    wt (downAt b i j) + (j+1) = wt b := by
  have e := wt_set b i (b i-(j+1))
  unfold downAt
  omega

lemma power_split (x b : Fin (l+1) → ℕ) (i : Fin (l+1)) (hi : l < b i) :
    powerDet x b = ∑ j ∈ range (l+1), stepCoeff x j * powerDet x (downAt b i j) := by
  let M := Matrix.of fun a r => col x 0 (b a) r
  let R := rowDet M i
  have entry (d : ℕ) : R (col x 0 d) = powerDet x (Function.update b i d) := by
    have h := jet_set x 0 b i 0 d
    rw [show (Function.update (0 : Fin (l+1) → ℕ) i 0) = 0 from
      Function.update_eq_self i 0, power_jet] at h
    exact h.symm
  have c : col x 0 (b i) = ∑ j ∈ range (l+1), stepCoeff x j • col x 0 (b i - (j+1)) := by
    funext r
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, col]
    rw [node_rec x r _ hi, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc .. 
  calc
    powerDet x b = R (col x 0 (b i)) := by rw [entry, Function.update_eq_self]
    _ = _ := by
      rw [c, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, entry]
      rfl

lemma power_prefix {x y : Fin (l+1) → ℕ} {m : ℕ}
    (base : powerDet x (ground l) = powerDet y (ground l))
    (es : ∀ j < m, elem x j = elem y j)
    (b : Fin (l+1) → ℕ) (size : wt b < wt (ground l)+m) :
    powerDet x b = powerDet y b := by
  generalize en : wt b = n
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases low : wt b ≤ wt (ground l)
    · exact power_base_eq base low
    by_cases inj : Function.Injective b
    · obtain ⟨i,hi⟩ := hit_high inj (not_le.mp low)
      rw [power_split x b i hi, power_split y b i hi]
      refine sum_congr rfl fun j hj => ?_
      have w := down_weight hi (Nat.le_of_lt_succ (mem_range.mp hj))
      by_cases small : j+1 < m
      · have eq : stepCoeff x j = stepCoeff y j := by unfold stepCoeff; rw [es _ small]
        rw [eq, ih (wt (downAt b i j)) (by omega) (downAt b i j) (by omega) rfl]
      · rw [power_too_low x _ (by omega), power_too_low y _ (by omega), mul_zero, mul_zero]
    · exact (alt_zero inj (col x 0)).trans (alt_zero inj (col y 0)).symm

end YoungAlternant

namespace YoungAlternant
open Finset

def diagonalSum (D : YoungDiagram) (k : ℕ) : ℤ :=
  ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^k

lemma diagonal_cast (D : YoungDiagram) (k : ℕ) :
    (diagonalSum D k : ℚ) = boxPow D k := by
  unfold diagonalSum boxPow boxContent
  push_cast
  rfl

lemma diagonal_transpose (D : YoungDiagram) (k : ℕ) :
    diagonalSum D.transpose k = (-1 : ℤ)^k * diagonalSum D k := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, diagonal_cast, diagonal_cast,
    young_boxPow_transpose]

end YoungAlternant

namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

lemma alt_even_sum (K : ℕ → Fin (l+1) → ℚ) (d : ℕ) (h : d+d ≤ l+1) :
    (∑ j ∈ range (d+d), alt K (rotate l j)) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d+1+(d+1) = d+d+1+1 by omega, sum_range_succ, sum_range_succ,
      ih (by omega), rotate_alt_succ K (d+d) (by omega)]
    ring

theorem hook_sum_even (K : ℕ → Fin (l+1) → ℚ) (mp : 0 < m) (hm : Even m) (hml : m ≤ l+1) :
    (∑ b ∈ states l m, alt K (lower m b)) = 0 := by
  classical
  let S := (states l m).filter fun b => Function.Injective (lower m b)
  have small : (∑ b ∈ S, alt K (lower m b)) = ∑ b ∈ states l m, alt K (lower m b) := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    exact alt_zero (fun h => hn (mem_filter.mpr ⟨hb,h⟩)) K
  have transfer : (∑ j ∈ range m, alt K (rotate l j)) = ∑ b ∈ S, alt K (lower m b) := by
    apply sum_bij (fun j _ => hook l m j)
    · intro j hj
      have jm := mem_range.mp hj
      refine mem_filter.mpr ⟨hook_mem jm hml, ?_⟩
      rw [lower_hook]
      exact (rotate_principle j (by omega : j ≤ l)).2
    · intro i hi j hj e
      have h := congrFun e 0
      rw [hook_top, hook_top] at h
      simp only [mem_range] at hi hj
      omega
    · intro b hb
      obtain ⟨hx,hy⟩ := mem_filter.mp hb
      obtain ⟨j,jm,e⟩ := sparse_hook hx mp hml hy
      exact ⟨j,jm,e.symm⟩
    · intro j _
      rw [lower_hook]
  rw [← small, ← transfer]
  obtain ⟨d,rfl⟩ := hm
  exact alt_even_sum K d hml

end YoungAlternant

namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

/-- Move a selected entry at index r to index zero, preserving the order of others. -/
def roll (b : Fin (l+1) → ℕ) (r : Fin (l+1)) (i : Fin (l+1)) : ℕ :=
  if i = 0 then b r else if i ≤ r then b ⟨i.val-1,by omega⟩ else b i

lemma roll_zero (b : Fin (l+1) → ℕ) : roll b 0 = b := by
  funext i
  by_cases iz : i = 0
  · subst i; simp [roll]
  · simp [roll,iz,show ¬ i ≤ 0 from not_le.mpr (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm iz))]

lemma roll_next (b : Fin (l+1) → ℕ) (j : ℕ) (hj : j < l) :
    roll b ⟨j+1,by omega⟩ =
      roll b ⟨j,by omega⟩ ∘ Equiv.swap 0 (⟨j+1, by omega⟩ : Fin (l+1)) := by
  funext i
  simp only [Function.comp_apply, Equiv.swap_apply_def, roll]
  have z : (0 : Fin (l+1)).val = 0 := rfl
  have v : (⟨j+1,by omega⟩ : Fin (l+1)).val = j+1 := rfl
  have v₀ : (⟨j,by omega⟩ : Fin (l+1)).val = j := rfl
  have v₁ : (⟨i.val-1,by omega⟩ : Fin (l+1)).val = i.val-1 := rfl
  have v₂ : (⟨(j+1)-1,by omega⟩ : Fin (l+1)).val = j+1-1 := rfl
  split_ifs <;> first | omega | apply congrArg b; apply Fin.ext
  all_goals omega

lemma roll_sign (b : Fin (l+1) → ℕ) (K : ℕ → Fin (l+1) → ℚ)
    (r : Fin (l+1)) :
    alt K (roll b r) = (-1 : ℚ)^r.val * alt K b := by
  obtain ⟨j,hj⟩ := r
  induction j with
  | zero => simp [show (⟨0,hj⟩ : Fin (l+1)) = 0 from rfl,roll_zero]
  | succ j ih =>
    let i : Fin (l+1) := ⟨j+1,hj⟩
    have xn : 0 ≠ i := by intro e; have v := congrArg Fin.val e; change 0 = j+1 at v; omega
    rw [roll_next b j (by omega)]
    have h := Matrix.det_permute (Equiv.swap 0 i)
      (Matrix.of fun t z => K (roll b ⟨j,by omega⟩ t) z)
    rw [Equiv.Perm.sign_swap xn] at h
    have e : alt K (roll b ⟨j,by omega⟩ ∘ Equiv.swap 0 i) = -alt K (roll b ⟨j,by omega⟩) := by
      simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] using! h
    rw [e,ih (by omega)]
    simp only [pow_succ]
    ring

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

def unroll (b : Fin (l+1) → ℕ) (r i : Fin (l+1)) : ℕ :=
  if h : i < r then b ⟨i.val+1,by omega⟩ else if i = r then b 0 else b i

lemma roll_back (b : Fin (l+1) → ℕ) (r : Fin (l+1)) :
    roll (unroll b r) r = b := by
  funext i
  have z : (0 : Fin (l+1)).val = 0 := rfl
  have v : (⟨i.val-1,by omega⟩ : Fin (l+1)).val = i.val-1 := rfl
  unfold roll unroll
  split_ifs <;> first | omega | apply congrArg b; apply Fin.ext; try simp only [Fin.val_zero]
  all_goals omega

lemma wt_roll (b : Fin (l+1) → ℕ) (r : Fin (l+1)) : wt (roll b r) = wt b := by
  obtain ⟨j,hj⟩ := r
  induction j with
  | zero => rw [show (⟨0,hj⟩ : Fin (l+1)) = 0 from rfl,roll_zero]
  | succ j ih =>
    rw [roll_next b j (by omega)]
    exact (Equiv.sum_comp (Equiv.swap 0 (⟨j+1, hj⟩ : Fin (l+1)))
      (roll b ⟨j,by omega⟩)).trans (ih (by omega))

theorem unroll_sort (b : Fin (l+1) → ℕ) (inj : Function.Injective b)
    (tail : ∀ i j, 0 < i → i < j → b j < b i) :
    ∃ r, StrictAnti (unroll b r) := by
  let S := univ.filter fun i => i = 0 ∨ b 0 < b i
  have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  let r := S.max' hn
  have z : (0 : Fin (l+1)).val = 0 := rfl
  have top (i : Fin (l+1)) (ip : 0 < i) (ir : i ≤ r) : b 0 < b i := by
    have h := (mem_filter.mp (S.max'_mem hn)).2
    change r = 0 ∨ b 0 < b r at h
    have hr : b 0 < b r := h.resolve_left (by omega)
    rcases ir.eq_or_lt with rfl|lt
    · exact hr
    · exact hr.trans (tail i r ip lt)
  have bot (i : Fin (l+1)) (ip : r < i) : b i < b 0 := by
    by_contra n
    have e : b i ≠ b 0 := inj.ne (by omega)
    have h : i ∈ S := mem_filter.mpr ⟨mem_univ _,Or.inr (by omega)⟩
    exact ip.not_ge (S.le_max' i h)
  refine ⟨r,?_⟩
  intro i j ij
  by_cases ir : i < r
  · let t : Fin (l+1) := ⟨i.val+1,by omega⟩
    have tv : t.val = i.val+1 := rfl
    have ear : unroll b r i = b t := by rw [unroll,dif_pos ir]
    rw [ear]
    change unroll b r j < b t
    by_cases jr : j < r
    · let w : Fin (l+1) := ⟨j.val+1,by omega⟩
      have wv : w.val = j.val+1 := rfl
      rw [unroll,dif_pos jr]
      exact tail t w (by omega) (by omega)
    · rw [unroll,dif_neg jr]
      split
      · exact top t (by omega) (by omega)
      · exact tail t j (by omega) (by omega)
  · have jr : r < j := by omega
    rw [unroll,dif_neg (not_lt.mpr jr.le), if_neg jr.ne',unroll,dif_neg ir]
    split
    · exact bot j jr
    · exact tail i j (by omega) ij

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

def rise (m : ℕ) (b : Fin (l+1) → ℕ) := Function.update b 0 (b 0 + m)

lemma lower_rise (m : ℕ) (b : Fin (l+1) → ℕ) : lower m (rise m b) = b := by
  simp [lower,rise]

lemma valid_rise {b : Fin (l+1) → ℕ} {r : Fin (l+1)} (st : StrictAnti b)
    (hi : b 0 < b r + m) :
    StrictAnti (rise m (roll b r)) := by
  intro i j ij
  have z : (0 : Fin (l+1)).val = 0 := rfl
  have j0 : j ≠ 0 := by omega
  unfold rise
  rw [Function.update_of_ne j0]
  by_cases i0 : i = 0
  · subst i
    rw [Function.update_self]
    have h (j : Fin (l+1)) : b j < b r + m :=
      (st.antitone (Fin.zero_le _)).trans_lt hi
    simp only [roll,if_neg j0]
    split <;> exact h _
  rw [Function.update_of_ne i0]
  simp only [roll,if_neg i0,if_neg j0]
  have iv : (⟨i.val-1,by omega⟩ : Fin (l+1)).val = i.val-1 := rfl
  have jv : (⟨j.val-1,by omega⟩ : Fin (l+1)).val = j.val-1 := rfl
  split_ifs <;> first | omega | exact st (by omega)

lemma rise_bound {b : Fin (l+1) → ℕ} {r : Fin (l+1)} (mp : 0 < m)
    (st : StrictAnti (rise m (roll b r))) : b 0 < b r + m := by
  by_cases r0 : r = 0
  · subst r; omega
  let i : Fin (l+1) := ⟨1,by omega⟩
  have z : (0 : Fin (l+1)).val = 0 := rfl
  have iv : i.val = 1 := rfl
  have hi : 0 < i := by omega
  have e := st hi
  have j := hi.ne'
  simp only [rise,Function.update_of_ne j,Function.update_self,roll, if_neg j,
    if_pos (show i ≤ r by omega)] at e
  exact e

lemma hook_rise {j : ℕ} (jl : j ≤ l) (mp : 0 < m)
    (r : Fin (l+1)) :
    hook l m j 0 < hook l m j r + m ↔ r.val ≤ j := by
  by_cases rn : r = 0
  · subst r; simp; omega
  rw [hook_top,hook,Function.update_of_ne rn, rotate,if_neg rn]
  split_ifs <;> omega

lemma double_hook {j : ℕ} (jm : j < m) (hml : m ≤ l+1)
    (r : Fin (l+1)) (hr : r.val ≤ j) :
    rise m (roll (hook l m j) r) ∈ states l (m+m) := by
  obtain ⟨st,w⟩ := (mem_states _).mp (hook_mem jm hml)
  refine (mem_states _).mpr ⟨valid_rise st ((hook_rise (by omega) (by omega) _).mpr hr), ?_⟩
  let b := roll (hook l m j) r
  have eq := wt_set b 0 (b 0 + m)
  have bw : wt b = wt (ground l)+m := (wt_roll _ _).trans w
  change wt (Function.update b 0 (b 0 + m)) = _
  omega

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

lemma roll_uniq {b c : Fin (l+1) → ℕ} (sb : StrictAnti b) (sc : StrictAnti c)
    {i j : Fin (l+1)} (eq : roll b i = roll c j) : b = c ∧ i = j := by
  have ran (x : Fin (l+1) → ℕ) (r : Fin (l+1)) :
      Set.range (roll x r) = Set.range x := by
    obtain ⟨k,hk⟩ := r
    induction k with
    | zero => rw [show (⟨0,hk⟩ : Fin (l+1)) = 0 from rfl,roll_zero]
    | succ k ih =>
      rw [roll_next x k (by omega), Set.range_comp, (Equiv.swap 0 (⟨k+1, hk⟩ : Fin (l+1))).surjective.range_eq, Set.image_univ,
        ih (by omega)]
  have same := (sb.range_inj sc).mp (by rw [← ran b i,eq,ran])
  subst c
  have e := congrFun eq 0
  simp only [roll] at e
  exact ⟨rfl,sb.injective e⟩

lemma sort_lower {b : Fin (l+1) → ℕ} (hml : m ≤ l+1)
    (mp : 0 < m) (hb : b ∈ states l (m+m)) (inj : Function.Injective (lower m b)) :
    ∃ r c, c ∈ states l m ∧ lower m b = roll c r := by
  obtain ⟨st,w⟩ := (mem_states _).mp hb
  have top := states_top hb (by omega)
  obtain ⟨r,s⟩ := unroll_sort _ inj (by
    intro i j ip ij
    simp only [lower,Function.update_of_ne ip.ne',Function.update_of_ne (ip.trans ij).ne']
    exact st ij)
  let c := unroll (lower m b) r
  have e : lower m b = roll c r := (roll_back _ _).symm
  refine ⟨r,c,(mem_states _).mpr ⟨s,?_⟩,e⟩
  have v := wt_set b 0 (b 0 - m)
  change wt (lower m b) + b 0 = _ at v
  rw [e, wt_roll] at v
  omega

lemma balance {b : Fin (l+1) → ℕ} (hml : m ≤ l+1)
    (mp : 0 < m) (hb : b ∈ states l (m+m)) : rise m (lower m b) = b := by
  have top := states_top hb (by omega)
  simp only [rise,lower,Function.update_self, Nat.sub_add_cancel (by omega : m ≤ b 0),
    Function.update_idem,Function.update_eq_self]

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

lemma roll_injective {b : Fin (l+1) → ℕ} (h : Function.Injective b)
    (r : Fin (l+1)) : Function.Injective (roll b r) := by
  obtain ⟨j,hj⟩ := r
  induction j with
  | zero => rwa [show (⟨0,hj⟩ : Fin (l+1)) = 0 from rfl,roll_zero]
  | succ j ih =>
    rw [roll_next b j (by omega)]
    exact (ih (by omega)).comp (Equiv.injective _)

/-- A first lowering has exactly one sorted representative, with the
original first label moved through the admissible earlier slots. -/
lemma first_sum (hml : m ≤ l+1) (mp : 0 < m) (G : (Fin (l+1) → ℕ) → ℚ)
    (gone : ∀ b, ¬ Function.Injective b → G b = 0) :
    (∑ b ∈ states l (m+m), G (lower m b)) =
      ∑ c ∈ states l m, ∑ r : Fin (l+1), if c 0 < c r + m then G (roll c r) else 0 := by
  classical
  let S := (states l (m+m)).filter fun b => Function.Injective (lower m b)
  have small : (∑ b ∈ S, G (lower m b)) = ∑ b ∈ states l (m+m), G (lower m b) := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    exact gone _ fun h => hn (mem_filter.mpr ⟨hb,h⟩)
  rw [← small,← sum_product',← sum_filter]
  symm
  apply sum_bij (fun p _ => rise m (roll p.1 p.2))
  · intro p hp
    obtain ⟨hs,top⟩ := mem_filter.mp hp
    obtain ⟨st,w⟩ := (mem_states _).mp (mem_product.mp hs).1
    refine mem_filter.mpr ⟨(mem_states _).mpr ⟨valid_rise st top,?_⟩,?_⟩
    · have h := wt_set (roll p.1 p.2) 0 (roll p.1 p.2 0 + m)
      rw [wt_roll] at h
      unfold rise
      omega
    · rw [lower_rise]; exact roll_injective st.injective _
  · intro p hp q hq eq
    have e := congrArg (lower m) eq
    rw [lower_rise,lower_rise] at e
    exact Prod.ext (roll_uniq ((mem_states _).mp (mem_product.mp (mem_filter.mp hp).1).1).1
      ((mem_states _).mp (mem_product.mp (mem_filter.mp hq).1).1).1 e).1
      (roll_uniq ((mem_states _).mp (mem_product.mp (mem_filter.mp hp).1).1).1
      ((mem_states _).mp (mem_product.mp (mem_filter.mp hq).1).1).1 e).2
  · intro b hb
    obtain ⟨hs,inj⟩ := mem_filter.mp hb
    obtain ⟨r,c,hc,e⟩ := sort_lower hml mp hs inj
    have eq : rise m (roll c r) = b := by rw [← e,balance hml mp hs]
    refine ⟨(c,r),mem_filter.mpr ⟨mem_product.mpr ⟨hc,mem_univ _⟩,?_⟩,eq⟩
    have st := ((mem_states _).mp hs).1
    exact rise_bound mp (by rw [eq];exact st)
  · intro p hp
    rw [lower_rise]

lemma rot_sign (K : ℕ → Fin (l+1) → ℚ) (j : ℕ) (hj : j ≤ l) :
    alt K (rotate l j) = (-1:ℚ)^j * alt K (ground l) := by
  induction j with
  | zero => simp [rotate_zero]
  | succ j ih =>
    rw [rotate_alt_succ K j (by omega), ih (by omega),pow_succ]
    ring

lemma sign_front (j : ℕ) (hj : j ≤ l) (a : ℚ) :
    (∑ r : Fin (l+1), if r.val ≤ j then (-1:ℚ)^r.val * a else 0) =
      (∑ r ∈ range (j+1), (-1:ℚ)^r) * a := by
  rw [sum_mul, ← sum_filter]
  apply sum_bij (fun i _ => i.val)
  · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  · intro i _ k _ e; exact Fin.ext e
  · intro i hi
    have e := mem_range.mp hi
    exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ e⟩,rfl⟩
  · intros; rfl

lemma sign_even (d : ℕ) : (∑ i ∈ range (d+d), (-1:ℚ)^i) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d+1+(d+1)=d+d+1+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ]
    ring

lemma sign_double (d : ℕ) (a : ℚ) :
    (∑ j ∈ range (d+d), (∑ i ∈ range (j+1), (-1:ℚ)^i) * ((-1:ℚ)^j*a)) =
      (d:ℚ)*a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d+1+(d+1)=d+d+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      show (∑ i ∈ range (d+d+1+1), (-1:ℚ)^i) = 0 by
        rw [show d+d+1+1 = d+1+(d+1) by omega,sign_even],
      sum_range_succ,sign_even,show (-1:ℚ)^(d+d) = 1 by rw [pow_add,← mul_pow]; simp,
      Nat.cast_succ]
    ring

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

/-- A double lowering by m in the state sum at height 2m. The paired
hooks sum to m/2 copies of the vacuum. -/
theorem double_sum {d : ℕ} (hm : m = d+d) (mp : 0 < m) (hml : m ≤ l+1)
    (K : ℕ → Fin (l+1) → ℚ) (u : ℚ) (G : (Fin (l+1) → ℕ) → ℚ)
    (gone : ∀ b, ¬ Function.Injective b → G b = 0)
    (sg : ∀ b r, G (roll b r) = (-1:ℚ)^r.val * G b)
    (shape : ∀ b ∈ states l m, G b = u * alt K (lower m b)) :
    (∑ b ∈ states l (m+m), G (lower m b)) = (d:ℚ) * (u * alt K (ground l)) := by
  classical
  rw [first_sum hml mp G gone]
  let S := (states l m).filter fun b => Function.Injective (lower m b)
  let w (c : Fin (l+1) → ℕ) :=
    ∑ r : Fin (l+1), if c 0 < c r + m then G (roll c r) else 0
  have small : (∑ b ∈ S, w b) = ∑ b ∈ states l m, w b := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    apply sum_eq_zero
    intro i _
    have e := alt_zero (b:=lower m b) (fun h => hn (mem_filter.mpr ⟨hb,h⟩)) K
    rw [sg,shape _ hb,e]
    simp
  change (∑ b ∈ states l m, w b) = _
  rw [← small,← sign_double]
  symm
  rw [← hm]
  apply sum_bij (fun j _ => hook l m j)
  · intro j hj
    have jm := mem_range.mp hj
    refine mem_filter.mpr ⟨hook_mem jm hml, ?_⟩
    rw [lower_hook]
    exact (rotate_principle j (by omega : j ≤ l)).2
  · intro i hi j hj e
    have h := congrFun e 0
    rw [hook_top, hook_top] at h
    simp only [mem_range] at hi hj
    omega
  · intro b hb
    obtain ⟨hx,hy⟩ := mem_filter.mp hb
    obtain ⟨j,jm,e⟩ := sparse_hook hx mp hml hy
    exact ⟨j,jm,e.symm⟩
  · intro j hj
    have jm := mem_range.mp hj
    have jl : j ≤ l := by omega
    rw [← sign_front j jl]
    refine sum_congr rfl fun r _ => ?_
    simp only [hook_rise jl mp, sg, shape _ (hook_mem jm hml), lower_hook,rot_sign K j jl]
    rw [mul_left_comm u]

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m : ℕ}

abbrev Panel := Bool × Bool

def anchor : Panel := (false,false)

/-- The oriented pair and its conjugate pair, with signs +,+,−,−. -/
def polar (f : Panel → ℚ) :=
  f (false,false) + f (false,true) - f (true,false) - f (true,true)

lemma polar_sum {α : Type} (s : Finset α) (f : Panel → α → ℚ) :
    polar (fun u => ∑ i ∈ s, f u i) = ∑ i ∈ s, polar (fun u => f u i) := by
  simp only [polar,sum_sub_distrib,sum_add_distrib]

lemma polar_mul (a : ℚ) (g : Panel → ℚ) :
    polar (fun u => a * g u) = a * polar g := by unfold polar; ring

lemma polar_right (g : Panel → ℚ) (a : ℚ) :
    polar (fun u => g u * a) = polar g * a := by unfold polar; ring

lemma polar_add (f g : Panel → ℚ) :
    polar (fun u => f u + g u) = polar f + polar g := by unfold polar; ring

lemma polar_sub (f g : Panel → ℚ) :
    polar (fun u => f u - g u) = polar f - polar g := by unfold polar; ring

lemma polar_const (a : ℚ) : polar (fun _ => a) = 0 := by unfold polar; ring

lemma polar_uniform {f : Panel → ℚ} (h : ∀ u, f u = f anchor) :
    polar f = 0 := by rw [show f = fun _ => f anchor from funext h,polar_const]

lemma polar_congr {f g : Panel → ℚ} (e : ∀ u, f u = g u) : polar f = polar g :=
  congrArg polar (funext e)

lemma polar_low_left (f g : Panel → ℚ)
    (hc : ∀ u, f u = f anchor) (hz : polar g = 0) :
    polar (fun u => f u * g u) = 0 := by
  trans polar (fun u => f anchor * g u)
  · exact polar_congr fun u => by rw [hc u]
  · rw [polar_mul,hz,mul_zero]

lemma polar_low_right (f g : Panel → ℚ)
    (hc : ∀ u, g u = g anchor) (hz : polar f = 0) :
    polar (fun u => f u * g u) = 0 := by
  trans polar (fun u => f u * g anchor)
  · exact polar_congr fun u => by rw [hc u]
  · rw [polar_right,hz,zero_mul]

abbrev XSet (l : ℕ) := Panel → Fin (l+1) → ℕ

/-- Below rank m all panel members agree, even without averaging. -/
structure Flat (x : XSet l) (m : ℕ) : Prop where
  base : ∀ u, powerDet (x u) (ground l) = powerDet (x anchor) (ground l)
  ps_low : ∀ u j, j < m → ps (x u) j = ps (x anchor) j

lemma Flat.elem_low {x : XSet l} (a : Flat x m) (u : Panel) :
    ∀ j < m, elem (x u) j = elem (x anchor) j := elem_match (a.ps_low u)

lemma Flat.step_low {x : XSet l} (a : Flat x m) {j : ℕ} (hj : j+1 < m)
    (u : Panel) : stepCoeff (x u) j = stepCoeff (x anchor) j := by
  unfold stepCoeff
  rw [a.elem_low u _ hj]

lemma Flat.power_low {x : XSet l} (a : Flat x m) {b : Fin (l+1) → ℕ}
    (h : wt b < wt (ground l)+m) (u : Panel) :
    powerDet (x u) b = powerDet (x anchor) b :=
  power_prefix (a.base u) (a.elem_low u) b h

lemma polar_step {x : XSet l} {j : ℕ} (e : polar (fun u => elem (x u) (j+1)) = 0) :
    polar (fun u => stepCoeff (x u) j) = 0 := by
  unfold stepCoeff
  rw [polar_mul,e,mul_zero]

lemma polar_step_rev {x : XSet l} {j : ℕ}
    (e : polar (fun u => stepCoeff (x u) j) = 0) :
    polar (fun u => elem (x u) (j+1)) = 0 := by
  unfold stepCoeff at e
  rw [polar_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m k : ℕ}

lemma polar_split (x : XSet l) (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (hi : l < b i)
    (d : Panel → ℚ := fun _ => 1) :
    polar (fun u => d u * powerDet (x u) b) =
      ∑ j ∈ range (l+1), polar (fun u =>
        d u * (stepCoeff (x u) j * powerDet (x u) (downAt b i j))) := by
  rw [← polar_sum]
  exact polar_congr fun _ => by rw [power_split _ _ _ hi,mul_sum]

lemma polar_split_one (x : XSet l) (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (hi : l < b i) :
    polar (fun u => powerDet (x u) b) =
      ∑ j ∈ range (l+1), polar (fun u =>
        stepCoeff (x u) j * powerDet (x u) (downAt b i j)) := by
  rw [← polar_sum]
  exact polar_congr fun _ => power_split _ _ _ hi

lemma polar_prefix {x : XSet l} (a : Flat x m) (km : k ≤ m+m)
    (es : ∀ j < k, polar (fun u => elem (x u) j) = 0)
    (b : Fin (l+1) → ℕ) (size : wt b < wt (ground l)+k) :
    polar (fun u => powerDet (x u) b) = 0 := by
  generalize en : wt b = n
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases low : wt b ≤ wt (ground l)
    · exact polar_uniform fun u => power_base_eq (a.base u) low
    by_cases inj : Function.Injective b
    · obtain ⟨i,hi⟩ := hit_high inj (not_le.mp low)
      rw [polar_split_one _ _ _ hi]
      refine sum_eq_zero fun j hj => ?_
      have w := down_weight hi (Nat.le_of_lt_succ (mem_range.mp hj))
      by_cases small : j+1 < m
      · exact polar_low_left _ _ (a.step_low small)
          (ih (wt (downAt b i j)) (by omega) (downAt b i j) (by omega) rfl)
      · by_cases top : j+1 < k
        · exact polar_low_right _ _ (a.power_low (by omega)) (polar_step (es _ top))
        · have z (u : Panel) : powerDet (x u) (downAt b i j) = 0 :=
            power_too_low _ _ (by omega)
          simp only [z,mul_zero,polar_const]
    · have z (u : Panel) : powerDet (x u) b = 0 := alt_zero inj _
      simp only [z,polar_const]

lemma polar_convert (x : XSet l) (N : ℕ)
    (sm : ∀ z, wt z < N → polar (fun u => powerDet (x u) z) = 0)
    (b r : Fin (l+1) → ℕ) (size : wt b + wt r ≤ N) :
    polar (fun u => jet (x u) b r) = polar (fun u => powerDet (x u) (b+r)) := by
  generalize e : wt b = n
  induction n using Nat.strong_induction_on generalizing b r with
  | h n ih =>
    by_cases bz : b = 0
    · subst b
      rw [zero_add]
      rfl
    obtain ⟨i,hi⟩ : ∃ i, 0 < b i := by
      by_contra! hn
      exact bz (funext fun i => Nat.eq_zero_of_le_zero (hn i))
    let r' := Function.update r i (r i+1)
    have w := wt_dec b i hi
    have w' : wt r' = wt r + 1 := by
      have := wt_set r i (r i+1)
      unfold r'
      omega
    have sum : dec b i + r' = b+r := by
      funext j
      by_cases h : j = i
      · subst j
        simp only [Pi.add_apply, dec, r', Function.update_self]
        omega
      · simp [dec,r',h]
    have a := ih (wt (dec b i)) (by omega) (dec b i) r' (by omega) rfl
    have c := ih (wt (dec b i)) (by omega) (dec b i) r (by omega) rfl
    rw [sum] at a
    rw [sm _ (by rw [wt_add]; omega)] at c
    trans polar (fun u => jet (x u) (dec b i) r' - ((b i - 1 : ℕ) : ℚ) * jet (x u) (dec b i) r)
    · exact polar_congr fun _ => jet_predecessor _ _ _ _ hi
    rw [polar_sub,polar_mul,c,mul_zero,sub_zero,a]

lemma polar_reduction {x : XSet l} (a : Flat x m) (km : k ≤ m+m)
    (es : ∀ j < k, polar (fun u => elem (x u) j) = 0)
    {b : Fin (l+1) → ℕ} (hb : b ∈ states l k) :
    polar (fun u => minor (x u) b) = polar (fun u => powerDet (x u) b) := by
  have size := ((mem_states _).mp hb).2
  have e := polar_convert x _ (polar_prefix a km es) b 0 (by simp [wt] at size ⊢;omega)
  simpa only [minor_jet,add_zero] using e

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m k : ℕ}

def mix (x : XSet l) (m : ℕ) (b : Fin (l+1) → ℕ) :=
  polar (fun u => stepCoeff (x u) (m-1) * powerDet (x u) b)

lemma polar_break {x : XSet l} (a : Flat x m) (km : k+1 ≤ m+m) (kl : k ≤ l)
    (es : ∀ j < k+1, polar (fun u => elem (x u) j) = 0)
    {b : Fin (l+1) → ℕ} (hb : b ∈ states l (k+1)) :
    polar (fun u => minor (x u) b) =
      polar (fun u => stepCoeff (x u) k) * powerDet (x anchor) (lower (k+1) b) +
        if k+1 = m+m then mix x m (lower m b) else 0 := by
  have high := states_top hb (Nat.succ_pos _)
  have size := ((mem_states _).mp hb).2
  let F (j : ℕ) := polar (fun u => stepCoeff (x u) j * powerDet (x u) (downAt b 0 j))
  have z (j : ℕ) (hj : j ∈ range (l+1)) (ne : j ≠ k) (nb : k+1 ≠ m+m ∨ j+1 ≠ m) :
      F j = 0 := by
    have w := down_weight high (Nat.le_of_lt_succ (mem_range.mp hj))
    by_cases small : j+1 < m
    · exact polar_low_left _ _ (a.step_low small)
        (polar_prefix a km es _ (by omega))
    · by_cases top : j+1 < k+1
      · exact polar_low_right _ _ (a.power_low (by omega)) (polar_step (es _ top))
      · have z (u : Panel) : powerDet (x u) (downAt b 0 j) = 0 :=
          power_too_low _ _ (by omega)
        simp only [F,z,mul_zero,polar_const]
  have last : F k =
      polar (fun u => stepCoeff (x u) k) * powerDet (x anchor) (lower (k+1) b) := by
    have w := down_weight high kl
    rw [← polar_right]
    exact polar_congr fun u => congrArg (stepCoeff (x u) k * ·)
      (a.power_low (b:=downAt b 0 k) (by omega) u)
  have mk : k ∈ range (l+1) := mem_range.mpr (by omega)
  rw [polar_reduction a km es hb,polar_split_one x b 0 high,←last]
  change (∑ j ∈ range (l+1), F j) = _
  by_cases endp : k+1 = m+m
  · rw [if_pos endp,← add_sum_erase _ F mk]
    have mid : m-1 ∈ (range (l+1)).erase k :=
      mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    rw [sum_eq_single_of_mem (m-1) mid]
    · unfold F mix downAt lower
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    · intro j hj jn
      obtain ⟨jnk,jr⟩ := mem_erase.mp hj
      exact z j jr jnk (Or.inr (by omega))
  · rw [if_neg endp,add_zero,sum_eq_single_of_mem k mk]
    exact fun j hj ne => z j hj ne (Or.inl endp)

lemma polar_linear {x : XSet l} (a : Flat x m) (km : k+1 < m+m) (kl : k ≤ l)
    (es : ∀ j < k+1, polar (fun u => elem (x u) j) = 0)
    (odd : Odd (k+1)) (nz : powerDet (x anchor) (ground l) ≠ 0)
    (total : polar (fun u => ∑ b ∈ states l (k+1), minor (x u) b) = 0) :
    polar (fun u => elem (x u) (k+1)) = 0 := by
  apply polar_step_rev
  rw [polar_sum] at total
  have zero :
      polar (fun u => stepCoeff (x u) k) * powerDet (x anchor) (ground l) = 0 := by
    rw [← total]
    have w := hook_sum (col (x anchor) 0) odd (Nat.succ_le_succ kl)
    unfold powerDet
    rw [← w,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [polar_break a km.le kl es hb,if_neg km.ne,add_zero]
    rfl
  exact (mul_eq_zero.mp zero).resolve_right nz

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m k : ℕ}

lemma pure_difference {x y : Fin (l+1) → ℕ} {k : ℕ} (hk : k ≤ l)
    (base : powerDet x (ground l) = powerDet y (ground l))
    (es : ∀ j < k+1, elem x j = elem y j)
    {b : Fin (l+1) → ℕ} (hb : b ∈ states l (k+1)) :
    powerDet x b - powerDet y b =
    (stepCoeff x k - stepCoeff y k) * powerDet x (lower (k+1) b) := by
  have high := states_top hb (Nat.succ_pos _)
  have size := ((mem_states _).mp hb).2
  have pref := power_prefix base es
  rw [power_split x b 0 high, power_split y b 0 high, ← sum_sub_distrib,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le hk))]
  · have w := down_weight high hk
    rw [← pref (downAt b 0 k) (by omega), ← sub_mul]
    rfl
  · intro j hj ne
    have w := down_weight high (Nat.le_of_lt_succ (mem_range.mp hj))
    rcases lt_or_gt_of_ne ne with lt|gt
    · have eq : stepCoeff x j = stepCoeff y j := by
        unfold stepCoeff
        rw [es _ (by omega : j+1 < k+1)]
      rw [eq, pref (downAt b 0 j) (by omega), sub_self]
    · rw [power_too_low x _ (by omega), power_too_low y _ (by omega), mul_zero, mul_zero, sub_zero]

def squareStep (x : XSet l) (m : ℕ) :=
  polar (fun u => stepCoeff (x u) (m-1) ^ 2)

lemma mix_shape {x : XSet l} (a : Flat x m) (mp : 0 < m) (hml : m ≤ l+1)
    (es : polar (fun u => stepCoeff (x u) (m-1)) = 0)
    {b : Fin (l+1) → ℕ} (hb : b ∈ states l m) :
    mix x m b = squareStep x m * powerDet (x anchor) (lower m b) := by
  let z := powerDet (x anchor) (lower m b)
  let f (u : Panel) := stepCoeff (x u) (m-1)
  have w := states_top hb mp
  have ht := ((mem_states _).mp hb).2
  have lw : wt (lower m b) = wt (ground l) := by
    have h := wt_set b 0 (b 0-m)
    unfold lower
    omega
  have e (u : Panel) : powerDet (x u) b - powerDet (x anchor) b =
      (f u - f anchor) * z := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
    have e := pure_difference (by omega : j ≤ l) (a.base u) (a.elem_low u) hb
    rw [a.power_low (b:=lower j.succ b) (by omega) u] at e
    exact e
  let c := powerDet (x anchor) b - f anchor * z
  unfold mix
  trans polar (fun u => f u ^ 2 * z + f u * c)
  · refine polar_congr fun u => ?_
    change f u * powerDet (x u) b = _
    unfold c
    rw [sub_eq_iff_eq_add.mp (e u)]
    ring
  · have zero : polar f = 0 := es
    rw [polar_add,polar_right,polar_right,zero,zero_mul,add_zero]
    rfl

lemma mix_sum {x : XSet l} (a : Flat x m) (mp : 0 < m) (hml : m ≤ l+1)
    (es : polar (fun u => stepCoeff (x u) (m-1)) = 0)
    {d : ℕ} (hm : m = d+d) :
    (∑ b ∈ states l (m+m), mix x m (lower m b)) =
      (d:ℚ) * (squareStep x m * powerDet (x anchor) (ground l)) := by
  apply double_sum hm mp hml (col (x anchor) 0) (squareStep x m) (mix x m)
  · intro b bad
    have z (u : Panel) : powerDet (x u) b = 0 := alt_zero bad _
    simp only [mix,z,mul_zero,polar_const]
  · intro b r
    unfold mix
    rw [← polar_mul]
    refine polar_congr fun u => ?_
    unfold powerDet
    rw [roll_sign,mul_left_comm]
  · exact fun _ h => mix_shape a mp hml es h

/-- At twice an even height, the linear hook contribution is zero and
the double lowering survives with coefficient d = m/2. -/
theorem polar_quadratic {x : XSet l} (a : Flat x m) (mp : 0 < m) (em : Even m)
    (budget : m+m ≤ l+1)
    (es : ∀ j < m+m, polar (fun u => elem (x u) j) = 0)
    (nz : powerDet (x anchor) (ground l) ≠ 0)
    (total : polar (fun u => ∑ b ∈ states l (m+m), minor (x u) b) = 0) :
    squareStep x m = 0 := by
  have e : polar (fun u => stepCoeff (x u) (m-1)) = 0 :=
    polar_step (es _ (by omega))
  obtain ⟨d,hm⟩ := em
  have x0 :
      (∑ b ∈ states l (m+m), powerDet (x anchor) (lower (m+m) b)) = 0 :=
    hook_sum_even _ (by omega) ⟨m,rfl⟩ budget
  have term (b : Fin (l+1) → ℕ) (hb : b ∈ states l (m+m)) :
      polar (fun u => minor (x u) b) =
        polar (fun u => stepCoeff (x u) (m+m-1)) * powerDet (x anchor) (lower (m+m) b) +
          mix x m (lower m b) := by
    have e : m+m-1+1 = m+m := by omega
    have t := polar_break (k:=m+m-1) a e.le (by omega) (by rwa [e]) (b:=b) (by rwa [e])
    rw [e,if_pos rfl] at t
    exact t
  rw [polar_sum, sum_congr rfl term,sum_add_distrib,←mul_sum,x0,mul_zero,zero_add,
    mix_sum a mp (by omega) e hm] at total
  have dp : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp total).resolve_left dp)).resolve_right nz

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m k : ℕ}

lemma polar_newton {x : XSet l} (a : Flat x m) (hk : 0 < k) (hm : k < m+m)
    (hp : ∀ j < k, polar (fun u => ps (x u) j) = 0)
    (he : ∀ j < k, polar (fun u => elem (x u) j) = 0) :
    polar (fun u => ps (x u) k) =
      ((-1:ℚ)^(k+1) * k) * polar (fun u => elem (x u) k) := by
  let S := (antidiagonal k).filter fun b => b.1 ∈ Set.Ioo 0 k
  let H (u : Panel) := ∑ b ∈ S, (-1:ℚ)^b.1 * elem (x u) b.1 * ps (x u) b.2
  have z : polar H = 0 := by
    unfold H
    rw [polar_sum]
    refine sum_eq_zero fun b hb => ?_
    obtain ⟨e,t⟩ := mem_filter.mp hb
    rw [HasAntidiagonal.mem_antidiagonal] at e
    rw [Set.mem_Ioo] at t
    simp_rw [mul_assoc]
    rw [polar_mul]
    apply mul_eq_zero_of_right
    by_cases ba : b.1 < m
    · exact polar_low_left _ _ (fun u => a.elem_low u b.1 ba) (hp _ (by omega))
    · exact polar_low_right _ _ (fun u => a.ps_low u b.2 (by omega)) (he _ t.2)
  trans polar (fun u => ((-1:ℚ)^(k+1) * k) * elem (x u) k - H u)
  · exact polar_congr fun _ => newton _ _ hk
  rw [polar_sub,polar_mul,z,sub_zero]

lemma polar_elem {x : XSet l} (a : Flat x m) (hm : k ≤ m+m)
    (hp : ∀ j < k, polar (fun u => ps (x u) j) = 0) :
    ∀ j < k, polar (fun u => elem (x u) j) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases z : j = 0
    · subst j; simp only [elem_zero,polar_const]
    have p := hp j hj
    rw [polar_newton a (Nat.pos_of_ne_zero z) (by omega)
      (fun i hi => hp i (hi.trans hj)) (fun i hi => ih i hi (hi.trans hj))] at p
    exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr z))

lemma linear_newton {x y : Fin (l+1) → ℕ} (m : ℕ)
    (h : ∀ i < m+1, ps x i = ps y i) :
    ps x (m+1) - ps y (m+1) =
      ((m:ℚ)+1) * (stepCoeff x m - stepCoeff y m) := by
  have e :
      (∑ a ∈ antidiagonal (m+1) with a.1 ∈ Set.Ioo 0 (m+1),
        (-1 : ℚ)^a.1 * elem x a.1 * ps x a.2) =
      ∑ a ∈ antidiagonal (m+1) with a.1 ∈ Set.Ioo 0 (m+1),
        (-1 : ℚ)^a.1 * elem y a.1 * ps y a.2 := by
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨e,tp⟩ := mem_filter.mp ht
    rw [HasAntidiagonal.mem_antidiagonal] at e
    rw [Set.mem_Ioo] at tp
    rw [elem_match h _ tp.2,h _ (by omega : t.2 < m+1)]
  rw [newton x _ (Nat.succ_pos _),newton y _ (Nat.succ_pos _),e]
  unfold stepCoeff
  rw [Nat.succ_eq_add_one m,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
  ring

/-- At the first content dispute the companion coefficient changes
by exactly the unnormalized content moment. -/
lemma step_content (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0) (k : ℕ)
    (h : ∀ j < k, boxPow D j = boxPow E j) :
    stepCoeff (nodes D l) k - stepCoeff (nodes E l) k = boxPow D k - boxPow E k := by
  have v := linear_newton k (powers_match D E hl hl' k h)
  rw [triangular D hl,triangular E hl',lower_eq D E l k h] at v
  apply mul_left_cancel₀ (by positivity : (k:ℚ)+1 ≠ 0)
  rw [← v]
  ring

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m k : ℕ}

abbrev Family := Panel → YoungDiagram
def Xnodes (D : Family) (l : ℕ) : XSet l := fun u => nodes (D u) l

lemma polar_lowerSum {D : Family} (l : ℕ)
    (h : ∀ i < k, polar (fun u => boxPow (D u) i) = 0) :
    polar (fun u => lowerSum (D u) l k) = 0 := by
  unfold lowerSum
  rw [polar_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [polar_right,polar_right,h _ (mem_range.mp hi),zero_mul,zero_mul]

lemma polar_ps_succ {D : Family} (hl : ∀ u, (D u).rowLen (l+1) = 0)
    (h : ∀ i < k, polar (fun u => boxPow (D u) i) = 0) :
    polar (fun u => ps (Xnodes D l u) (k+1)) =
      ((k:ℚ)+1) * polar (fun u => boxPow (D u) k) := by
  trans polar (fun u => ps (ground l) (k+1) + lowerSum (D u) l k +
    ((k:ℚ)+1) * boxPow (D u) k)
  · exact polar_congr fun u => triangular _ (hl u) _
  rw [polar_add,polar_add,polar_const,polar_lowerSum l h,polar_mul,zero_add,zero_add]

lemma polar_ps_lo {D : Family} (hl : ∀ u, (D u).rowLen (l+1) = 0)
    (h : ∀ i < k, polar (fun u => boxPow (D u) i) = 0) :
    ∀ j < k+1, polar (fun u => ps (Xnodes D l u) j) = 0 := by
  intro j hj
  cases j with
  | zero => simp only [ps,pow_zero,polar_const]
  | succ j =>
    rw [polar_ps_succ hl (fun i hi => h i (by omega)),h j (by omega),mul_zero]

/-- The affine range extends to one below twice the first disagreement,
after taking the trace against conjugation. -/
theorem polar_linear_range {D : Family} (hl : ∀ u, (D u).rowLen (l+1) = 0)
    (hlm : m+m ≤ l+1) (a : Flat (Xnodes D l) m)
    (hodd : ∀ j, Odd j → polar (fun u => boxPow (D u) j) = 0)
    (ht : ∀ j, polar (fun u => total (D u) l j) = 0) :
    ∀ j < m+m, polar (fun u => elem (Xnodes D l u) j) = 0 := by
  have nz : powerDet (Xnodes D l anchor) (ground l) ≠ 0 := by
    rw [ground_power]
    exact (ground_pos _ (hl anchor)).ne'
  have h : ∀ j, j+1 < m+m → polar (fun u => boxPow (D u) j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      rcases Nat.even_or_odd j with even | odd
      · have below (i : ℕ) (hi : i < j) := ih i hi (by omega)
        have ps0 := polar_ps_lo hl below
        have e0 := polar_elem a hj.le ps0
        have ord : Odd (j+1) := by obtain ⟨d,eq⟩ := even; exact ⟨d,by omega⟩
        have next := polar_linear a hj (by omega) e0 ord nz (ht (j+1))
        have lin := polar_newton a (Nat.succ_pos _) hj ps0 e0
        rw [next,mul_zero,polar_ps_succ hl below] at lin
        exact (mul_eq_zero.mp lin).resolve_left (by positivity)
      · exact hodd _ odd
  apply polar_elem a le_rfl
  intro j hj
  cases j with
  | zero => simp only [ps,pow_zero,polar_const]
  | succ j => exact polar_ps_lo (k:=j+1) hl (fun i hi => h i (by omega)) _ (by omega)

theorem family_square {D : Family} (hl : ∀ u, (D u).rowLen (l+1) = 0)
    (hlm : k+1+(k+1) ≤ l+1) (a : Flat (Xnodes D l) (k+1))
    (low : ∀ u j, j < k → boxPow (D u) j = boxPow (D anchor) j)
    (hodd : ∀ j, Odd j → polar (fun u => boxPow (D u) j) = 0)
    (ht : ∀ j, polar (fun u => total (D u) l j) = 0) (odd : Odd k) :
    polar (fun u => boxPow (D u) k ^ 2) = 0 := by
  have nz : powerDet (Xnodes D l anchor) (ground l) ≠ 0 := by
    rw [ground_power]
    exact (ground_pos _ (hl anchor)).ne'
  have even : Even (k+1) := by obtain ⟨d,eq⟩ := odd; exact ⟨d+1,by omega⟩
  have es := polar_linear_range hl hlm a hodd ht
  have quad := polar_quadratic a (Nat.succ_pos k) even hlm es nz (ht _)
  let c := stepCoeff (nodes (D anchor) l) k - boxPow (D anchor) k
  have z (u : Panel) :
      stepCoeff (Xnodes D l u) (k+1-1) = c + boxPow (D u) k := by
    have lin := step_content (D u) (D anchor) (hl u) (hl anchor) k (low u)
    unfold c Xnodes
    rw [Nat.add_sub_cancel,sub_eq_iff_eq_add.mp lin]
    ring
  have sym :
      squareStep (Xnodes D l) (k+1) =
        polar (fun u => c^2 + (2*c) * boxPow (D u) k + boxPow (D u) k ^ 2) := by
    refine polar_congr fun u => ?_
    rw [z]
    ring
  rw [sym,polar_add,polar_add,polar_const,polar_mul,hodd _ odd,mul_zero,zero_add,zero_add] at quad
  exact quad

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l k : ℕ}

def quartet (D E : YoungDiagram) : Family
  | (false,false) => D
  | (false,true) => D.transpose
  | (true,false) => E
  | (true,true) => E.transpose

lemma quartet_odd (D E : YoungDiagram) (j : ℕ) (odd : Odd j) :
    polar (fun u => boxPow (quartet D E u) j) = 0 := by
  simp only [polar,quartet,young_boxPow_transpose,odd.neg_one_pow]
  ring

lemma quartet_low (D E : YoungDiagram)
    (h : ∀ j < k, boxPow D j = boxPow E j)
    (o : ∀ j < k, Odd j → boxPow D j = 0)
    (u : Panel) (j : ℕ) (hj : j < k) :
    boxPow (quartet D E u) j = boxPow (quartet D E anchor) j := by
  have eq : (-1:ℚ)^j * boxPow D j = boxPow D j := by
    rcases Nat.even_or_odd j with even|odd
    · rw [even.neg_one_pow,one_mul]
    · rw [o _ hj odd,mul_zero]
  obtain ⟨x,y⟩ := u
  cases x <;> cases y <;> simp only [anchor,quartet,young_boxPow_transpose,← h j hj,eq]

lemma quartet_area (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (u : Panel) : (quartet D E u).cells.card = D.cells.card := by
  obtain ⟨x,y⟩ := u
  cases x <;> cases y <;> simp only [quartet,young_card_transpose,hn]

lemma quartet_profile (D E : YoungDiagram) (j : ℕ) (h : betaCount D j = betaCount E j)
    (u : Panel) : betaCount (quartet D E u) j = betaCount D j := by
  obtain ⟨x,y⟩ := u
  have tr (F : YoungDiagram) : betaCount F.transpose j = betaCount F j := by
    unfold betaCount
    rw [publishedDeletions_transpose]
  cases x <;> cases y <;> simp only [quartet,tr,h]

lemma quartet_total (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r)
    (hl : ∀ u, (quartet D E u).rowLen (l+1) = 0)
    (j : ℕ) (u : Panel) :
    total (quartet D E u) l j = total (quartet D E anchor) l j := by
  apply total_of_profile _ _ (hl u) (hl anchor)
  · exact quartet_area D E hn u
  · intro r hr
    rw [quartet_area D E hn u] at hr
    exact quartet_profile D E r (g r hr) u

/-- If k is the first odd content index not known to vanish, then matching
all preceding moments determines the square of that index. -/
theorem first_odd (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r) (k : ℕ)
    (h : ∀ j < k, boxPow D j = boxPow E j)
    (odd : Odd k) (o : ∀ j < k, Odd j → boxPow D j = 0) :
    boxPow D k ^ 2 = boxPow E k ^ 2 := by
  let l := D.cells.card + 2*(k+1)
  have hl (u : Panel) : (quartet D E u).rowLen (l+1) = 0 := by
    have le : (quartet D E u).cells.card ≤ l+1 := by
      rw [quartet_area D E hn u]
      unfold l
      omega
    exact Nat.eq_zero_of_le_zero (((quartet D E u).rowLen_anti _ _ le).trans (betaPadding_card _).le)
  have same := quartet_total D E hn g hl
  have lo := quartet_low D E h o
  have flat : Flat (Xnodes (quartet D E) l) (k+1) := by
    constructor
    · intro u
      have s := same 0 u
      rw [ground_total,ground_total] at s
      rw [ground_power,ground_power]
      exact s
    · intro u
      exact powers_match _ _ (hl u) (hl anchor) k (lo u)
  have q := family_square hl (by unfold l;omega : k+1+(k+1) ≤ l+1) flat lo
    (quartet_odd D E) (fun j => polar_uniform (same j)) odd
  simp only [polar,quartet,young_boxPow_transpose,odd.neg_one_pow,neg_one_mul,neg_sq] at q
  linear_combination q / 2

theorem first_odd_int (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card,
      (publishedDeletions D r).ncard = (publishedDeletions E r).ncard) (k : ℕ)
    (h : ∀ j < k, diagonalSum D j = diagonalSum E j)
    (odd : Odd k) (o : ∀ j < k, Odd j → diagonalSum D j = 0) :
    diagonalSum D k ^ 2 = diagonalSum E k ^ 2 := by
  have c : ∀ j < k, boxPow D j = boxPow E j := by
    intro j hj
    rw [← diagonal_cast, ← diagonal_cast, h _ hj]
  have z : ∀ j < k, Odd j → boxPow D j = 0 := by
    intro j hj ho
    rw [← diagonal_cast, o _ hj ho, Int.cast_zero]
  have q : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r :=
    fun r hr => congrArg (Nat.cast : ℕ → ℚ) (g r hr)
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_pow,Int.cast_pow,diagonal_cast, diagonal_cast]
  exact first_odd D E hn q k c odd z

theorem oriented_first_odd (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card,
      (publishedDeletions D r).ncard = (publishedDeletions E r).ncard)
    (s : ℤ) (sign : s = 1 ∨ s = -1) (k : ℕ)
    (h : ∀ j < k, diagonalSum D j = s^j * diagonalSum E j) (odd : Odd k)
    (o : ∀ j < k, Odd j → diagonalSum D j = 0) :
    diagonalSum D k ^ 2 = (s^k * diagonalSum E k) ^ 2 := by
  rcases sign with rfl|rfl
  · simp only [one_pow,one_mul] at h ⊢
    exact first_odd_int D E hn g k h odd o
  · rw [← diagonal_transpose]
    exact first_odd_int D E.transpose (hn.trans (young_card_transpose E).symm)
      (fun i hi => (g i hi).trans (publishedDeletions_transpose _ _).symm) k
      (fun i hi => (h i hi).trans (diagonal_transpose _ _).symm) odd o

end YoungAlternant

open YoungAlternant in
theorem exact_content_H2 :
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card+1}.ncard
  let C (D : YoungDiagram) (i : ℕ) := ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^i
  let d (D : YoungDiagram) := (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  ∀ n (D E : YoungDiagram), D.cells.card = n → E.cells.card = n →
    (∀ i ≤ n, g D i = g E i) → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∀ k : ℕ, k ≤ 2 * min (d D) (d E) →
    (∀ i < k, C D i = s^i * C E i) → Odd k →
    (∀ i < k, Odd i → C D i = 0) → C D k ^ 2 = (s^k * C E k) ^ 2 := by
  intro g C d n D E hD hE hg s hs k _ h hk o
  exact oriented_first_odd D E (hD.trans hE.symm) (fun r hr => hg r (hD ▸ hr)) s hs k h hk o

theorem OMA.solution : OMA.R_mo_444983_R1_H3_R1_H2_R1.H2 := exact_content_H2

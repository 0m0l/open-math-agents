import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1 of step GracefulLabeling.graceful_tree_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4

/-!
# Trees of radius at most two in graceful step `H4`

Trees of radius at most two (every vertex within distance 2 of a centre; this includes every
tree of diameter four) are graceful: Hrnčiar and Haviar (2001), after Zhao (1989). The labeling
puts the leaves of an odd-degree centre's children through successive symmetric interval
transfers (`RadiusTwo.label_of_structure`); an even-degree centre gets one child at label 0 and
the rest shifted by one. That case is proved here (`RadiusTwo.radius2_dist`). The remaining trees
split into radius exactly three (`H1`) and radius at least four (`H2`).
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

open Finset

namespace RadiusTwo
open Finset

/-- Telescoping coverage for a chain of nested sets moved along symmetric transfers. -/
theorem cover (d : ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hsym : ∀ j < d, ∀ x ∈ B (j+1), x ≤ v j + v (j+1) ∧ v j + v (j+1) - x ∈ B (j+1))
    (hend : B d = ∅) :
    ∀ n j, d - j = n → j ≤ d → ∀ x ∈ B j,
      ∃ i, j ≤ i ∧ i < d ∧ ∃ y ∈ B i \ B (i+1), Nat.dist (v i) y = Nat.dist (v j) x := by
  intro n
  induction n with
  | zero =>
    intro j hn hj x hx
    have : j = d := by omega
    subst this
    simp [hend] at hx
  | succ n ih =>
    intro j hn hj x hx
    by_cases hx' : x ∈ B (j+1)
    · obtain ⟨hle, hmem⟩ := hsym j (by omega) x hx'
      obtain ⟨i, hi1, hi2, y, hy, hd⟩ := ih (j+1) (by omega) (by omega) _ hmem
      refine ⟨i, by omega, hi2, y, hy, ?_⟩
      rw [hd]
      unfold Nat.dist
      omega
    · exact ⟨j, le_rfl, by omega, x, mem_sdiff.2 ⟨hx, hx'⟩, rfl⟩

theorem antitone_of_step (d : ℕ) (B : ℕ → Finset ℕ) (hsub : ∀ j < d, B (j+1) ⊆ B j) :
    ∀ i j, i ≤ j → j ≤ d → B j ⊆ B i := by
  intro i j hij hjd
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j+1) with h | h
    · exact (hsub j (by omega)).trans (ih (by omega) (by omega))
    · have : i = j + 1 := by omega
      subst this; exact le_rfl

theorem kept_disjoint (d : ℕ) (B : ℕ → Finset ℕ) (hsub : ∀ j < d, B (j+1) ⊆ B j) (i j : ℕ)
    (hi : i < d) (hj : j < d) (hij : i ≠ j) :
    Disjoint (B i \ B (i+1)) (B j \ B (j+1)) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine disjoint_left.2 fun x hx hy => (mem_sdiff.1 hx).2 ?_
    exact antitone_of_step d B hsub (i+1) j (by omega) (by omega) (mem_sdiff.1 hy).1
  · refine disjoint_left.2 fun x hx hy => (mem_sdiff.1 hy).2 ?_
    exact antitone_of_step d B hsub (j+1) i (by omega) (by omega) (mem_sdiff.1 hx).1

/-- Interval states: one block `[lo, lo+n)` or two blocks `[α, α+r) ∪ [β, β+r)`. -/
private inductive St
  | one (lo n : ℕ)
  | two (α β r : ℕ)

private def St.set : St → Finset ℕ
  | .one lo n => Ico lo (lo + n)
  | .two α β r => Ico α (α + r) ∪ Ico β (β + r)

/-- One transfer: keep `a` leaves, moving the rest towards the new sum (`up`: sum + 1). -/
private def step (up : Bool) (a : ℕ) : St → St
  | .one lo n =>
    if a % 2 = 1 then .one (if up then lo + a / 2 + 1 else lo + a / 2) (n - a)
    else if up then .two (lo + 1) (lo + n - (n - a) / 2) ((n - a) / 2)
    else .two lo (lo + n - 1 - (n - a) / 2) ((n - a) / 2)
  | .two α β r =>
    if up then .two (α + a / 2) (β + 1) (r - a / 2)
    else .two (α + a / 2 - 1) β (r - a / 2)


/-- The symmetry centre before step `j`. -/
private def P (m j : ℕ) : ℕ := if j % 2 = 0 then m else m - 1

private def Inv (m d : ℕ) (a : ℕ → ℕ) (j : ℕ) : St → Prop
  | .one lo n => n = ∑ i ∈ Ico j d, a i ∧ 2 * lo + n = P m j + 1
  | .two α β r => 2 * r = ∑ i ∈ Ico j d, a i ∧ (r = 0 ∨ (α + β + r = P m j + 1 ∧ α + r ≤ β)) ∧
      ∀ i, j ≤ i → i < d → a i % 2 = 0

section
variable (m d : ℕ) (a : ℕ → ℕ)
  (hev : ∀ i i', i ≤ i' → i' < d → a i % 2 = 0 → a i' % 2 = 0)
  (hz : ∀ i i', i ≤ i' → i' < d → a i = 0 → a i' = 0)
include hev hz

theorem rest_even (j : ℕ) (hj : j < d) (h : a j % 2 = 0) : (∑ i ∈ Ico (j+1) d, a i) % 2 = 0 := by
  have : Even (∑ i ∈ Ico (j+1) d, a i) :=
    Finset.even_sum _ fun i hi => Nat.even_iff.2 (hev j i (by simp at hi; omega) (by simp at hi; omega) h)
  exact Nat.even_iff.1 this

theorem rest_zero (j : ℕ) (hj : j < d) (h : a j = 0) : ∑ i ∈ Ico (j+1) d, a i = 0 :=
  Finset.sum_eq_zero fun i hi => hz j i (by simp at hi; omega) (by simp at hi; omega) h

theorem inv_step (hm : 1 ≤ m) (j : ℕ) (hj : j < d) (s : St) (h : Inv m d a j s) :
    Inv m d a (j+1) (step (j % 2 == 1) (a j) s) ∧ (step (j % 2 == 1) (a j) s).set ⊆ s.set := by
  have hR : ∑ i ∈ Ico j d, a i = a j + ∑ i ∈ Ico (j+1) d, a i := Finset.sum_eq_sum_Ico_succ_bot hj _
  have hE := rest_even d a hev hz j hj
  have hZ := rest_zero d a hev hz j hj
  have hP : P m j = if j % 2 = 0 then m else m - 1 := rfl
  have hP' : P m (j+1) = if (j+1) % 2 = 0 then m else m - 1 := rfl
  cases s with
  | one lo n =>
    obtain ⟨h1, h2⟩ := h
    by_cases ha : a j % 2 = 1
    · by_cases hj2 : j % 2 = 1
      · simp only [step, ha, hj2, if_true, beq_self_eq_true]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · split_ifs at hP hP' <;> omega
        · intro x hx; simp only [St.set, mem_Ico] at hx ⊢; omega
      · have hj2' : (j % 2 == 1) = false := by simp; omega
        simp only [step, ha, hj2', if_true, Bool.false_eq_true, if_false]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · split_ifs at hP hP' <;> omega
        · intro x hx; simp only [St.set, mem_Ico] at hx ⊢; omega
    · have ha0 : a j % 2 = 0 := by omega
      have hE' := hE ha0
      by_cases hj2 : j % 2 = 1
      · simp only [step, ha, hj2, if_true, if_false, beq_self_eq_true]
        refine ⟨⟨by omega, ?_, fun i hi1 hi2 => hev j i (by omega) hi2 ha0⟩, ?_⟩
        · by_cases hr : (n - a j) / 2 = 0
          · exact Or.inl hr
          · right
            have : a j ≠ 0 := fun h0 => hr (by rw [hZ h0] at hR; omega)
            split_ifs at hP hP' <;> omega
        · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢
          have : a j = 0 → (n - a j) / 2 = 0 := fun h0 => by rw [hZ h0] at hR; omega
          omega
      · have hj2' : (j % 2 == 1) = false := by simp; omega
        simp only [step, ha, hj2', if_false, Bool.false_eq_true]
        refine ⟨⟨by omega, ?_, fun i hi1 hi2 => hev j i (by omega) hi2 ha0⟩, ?_⟩
        · by_cases hr : (n - a j) / 2 = 0
          · exact Or.inl hr
          · right
            have : a j ≠ 0 := fun h0 => hr (by rw [hZ h0] at hR; omega)
            split_ifs at hP hP' <;> omega
        · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢
          have : a j = 0 → (n - a j) / 2 = 0 := fun h0 => by rw [hZ h0] at hR; omega
          omega
  | two α β r =>
    obtain ⟨h1, h2, h3⟩ := h
    have ha0 : a j % 2 = 0 := h3 j le_rfl hj
    have hz' : a j = 0 → r - a j / 2 = 0 := fun h0 => by rw [hZ h0] at hR; omega
    by_cases hj2 : j % 2 = 1
    · simp only [step, hj2, if_true, beq_self_eq_true]
      refine ⟨⟨by omega, ?_, fun i hi1 hi2 => h3 i (by omega) hi2⟩, ?_⟩
      · by_cases hr : r - a j / 2 = 0
        · exact Or.inl hr
        · right
          rcases h2 with h2 | h2
          · omega
          · split_ifs at hP hP' <;> omega
      · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega
    · have hj2' : (j % 2 == 1) = false := by simp; omega
      simp only [step, hj2', if_false, Bool.false_eq_true]
      refine ⟨⟨by omega, ?_, fun i hi1 hi2 => h3 i (by omega) hi2⟩, ?_⟩
      · by_cases hr : r - a j / 2 = 0
        · exact Or.inl hr
        · right
          rcases h2 with h2 | h2
          · omega
          · split_ifs at hP hP' <;> omega
      · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega

end

theorem sym_of_inv (m d : ℕ) (a : ℕ → ℕ) (j : ℕ) (s : St) (h : Inv m d a j s) :
    ∀ x ∈ s.set, x ≤ P m j ∧ P m j - x ∈ s.set := by
  cases s with
  | one lo n =>
    obtain ⟨-, h2⟩ := h
    intro x hx; simp only [St.set, mem_Ico] at hx ⊢; omega
  | two α β r =>
    obtain ⟨-, h2, -⟩ := h
    intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega

theorem card_of_inv (m d : ℕ) (a : ℕ → ℕ) (j : ℕ) (s : St) (h : Inv m d a j s) :
    s.set.card = ∑ i ∈ Ico j d, a i := by
  cases s with
  | one lo n =>
    obtain ⟨h1, -⟩ := h
    simp [St.set, h1]
  | two α β r =>
    obtain ⟨h1, h2, -⟩ := h
    rcases h2 with h2 | h2
    · subst h2; simp [St.set] at h1 ⊢; omega
    · simp only [St.set]
      rw [card_union_of_disjoint (disjoint_left.2 fun x hx hy => by simp at hx hy; omega)]
      simp; omega


private def state (m k : ℕ) (a : ℕ → ℕ) : ℕ → St
  | 0 => .one (k + 1) (m - 2 * k - 1)
  | j + 1 => step (j % 2 == 1) (a j) (state m k a j)

private def vlab (m j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else m - 1 - j / 2

/-- The odd-degree construction of Hrnčiar and Haviar on abstract data: child `j` (of `2k+1`)
gets label `vlab m j`, its leaves get the labels `K j`, the centre gets `m`. -/
theorem odd_main (k : ℕ) (a : ℕ → ℕ) (m : ℕ)
    (hm : m = 2 * k + 1 + ∑ i ∈ range (2 * k + 1), a i)
    (hev : ∀ i i', i ≤ i' → i' < 2 * k + 1 → a i % 2 = 0 → a i' % 2 = 0)
    (hz : ∀ i i', i ≤ i' → i' < 2 * k + 1 → a i = 0 → a i' = 0) :
    let B := fun j => (state m k a j).set
    (∀ j < 2 * k + 1, (B j \ B (j+1)).card = a j) ∧
    (∀ i j, i < 2 * k + 1 → j < 2 * k + 1 → i ≠ j → Disjoint (B i \ B (i+1)) (B j \ B (j+1))) ∧
    (∀ j < 2 * k + 1, ∀ y ∈ B j \ B (j+1), k + 1 ≤ y ∧ y < m - k) ∧
    (∀ δ, k + 1 ≤ δ → δ < m - k →
      ∃ j < 2 * k + 1, ∃ y ∈ B j \ B (j+1), Nat.dist (vlab m j) y = δ) := by
  intro B
  set d := 2 * k + 1 with hd
  have hrange : ∑ i ∈ range d, a i = ∑ i ∈ Ico 0 d, a i := by rw [Finset.range_eq_Ico]
  have hm1 : 1 ≤ m := by omega
  have hinv : ∀ j ≤ d, Inv m d a j (state m k a j) := by
    intro j hj
    induction j with
    | zero =>
      show (m - 2 * k - 1) = ∑ i ∈ Ico 0 d, a i ∧ 2 * (k + 1) + (m - 2 * k - 1) = P m 0 + 1
      simp only [P, Nat.zero_mod, if_true]
      omega
    | succ j ih => exact (inv_step m d a hev hz hm1 j (by omega) _ (ih (by omega))).1
  have hsub : ∀ j < d, B (j+1) ⊆ B j := fun j hj =>
    (inv_step m d a hev hz hm1 j hj _ (hinv j hj.le)).2
  have hcard : ∀ j ≤ d, (B j).card = ∑ i ∈ Ico j d, a i := fun j hj =>
    card_of_inv m d a j _ (hinv j hj)
  have hB0 : B 0 = Ico (k + 1) (m - k) := by
    show Ico (k + 1) (k + 1 + (m - 2 * k - 1)) = _
    congr 1; omega
  have hend : B d = ∅ := by
    have := hcard d le_rfl
    simpa using this
  have hvl : ∀ j < d, vlab m j + vlab m (j+1) = P m (j+1) := by
    intro j hj
    simp only [vlab, P]
    split_ifs <;> omega
  refine ⟨fun j hj => ?_, fun i j hi hj hij => kept_disjoint d B hsub i j hi hj hij,
    fun j hj y hy => ?_, fun δ h1 h2 => ?_⟩
  · rw [card_sdiff_of_subset (hsub j hj), hcard j hj.le, hcard (j+1) hj,
      Finset.sum_eq_sum_Ico_succ_bot hj]
    omega
  · have := antitone_of_step d B hsub 0 j (by omega) hj.le (mem_sdiff.1 hy).1
    rw [hB0, mem_Ico] at this
    exact this
  · have hsym : ∀ j < d, ∀ x ∈ B (j+1),
        x ≤ vlab m j + vlab m (j+1) ∧ vlab m j + vlab m (j+1) - x ∈ B (j+1) := by
      intro j hj x hx
      rw [hvl j hj]
      exact sym_of_inv m d a (j+1) _ (hinv (j+1) hj) x hx
    have hx : δ ∈ B 0 := by rw [hB0, mem_Ico]; exact ⟨h1, h2⟩
    obtain ⟨i, -, hi, y, hy, hdist⟩ := cover d (vlab m) B hsym hend d 0 (by omega) (by omega) δ hx
    refine ⟨i, hi, y, hy, ?_⟩
    rw [hdist]
    simp [vlab, Nat.dist]


/-- Abstract labeling data for a radius-≤2 tree with `d` children having `a j` leaves. -/
private def Data (d : ℕ) (a : ℕ → ℕ) (m cl : ℕ) (vl : ℕ → ℕ) (K : ℕ → Finset ℕ) : Prop :=
  (∀ j < d, (K j).card = a j) ∧
  (∀ i j, i < d → j < d → i ≠ j → Disjoint (K i) (K j)) ∧
  (∀ i j, i < d → j < d → vl i = vl j → i = j) ∧
  (∀ j < d, vl j ≠ cl) ∧ (∀ j < d, cl ∉ K j) ∧ (∀ i j, i < d → j < d → vl i ∉ K j) ∧
  cl ≤ m ∧ (∀ j < d, vl j ≤ m) ∧ (∀ j < d, ∀ y ∈ K j, y ≤ m) ∧
  (∀ δ, 1 ≤ δ → δ ≤ m →
    (∃ j < d, Nat.dist cl (vl j) = δ) ∨ (∃ j < d, ∃ y ∈ K j, Nat.dist (vl j) y = δ))

theorem odd_data (k : ℕ) (a : ℕ → ℕ)
    (hev : ∀ i i', i ≤ i' → i' < 2 * k + 1 → a i % 2 = 0 → a i' % 2 = 0)
    (hz : ∀ i i', i ≤ i' → i' < 2 * k + 1 → a i = 0 → a i' = 0) :
    let m := 2 * k + 1 + ∑ i ∈ range (2 * k + 1), a i
    Data (2 * k + 1) a m m (vlab m)
      (fun j => (state m k a j).set \ (state m k a (j+1)).set) := by
  intro m
  obtain ⟨h1, h2, h3, h4⟩ := odd_main k a m rfl hev hz
  have hvl : ∀ j < 2 * k + 1, (j % 2 = 0 → vlab m j = j / 2) ∧ (j % 2 = 1 → vlab m j = m - 1 - j / 2) := by
    intro j _; constructor <;> intro h <;> simp [vlab, h]
  have hmk : 2 * k + 1 ≤ m := by simp only [m]; omega
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · intro i j hi hj he
    obtain ⟨a1, a2⟩ := hvl i hi; obtain ⟨b1, b2⟩ := hvl j hj
    rcases Nat.mod_two_eq_zero_or_one i with p | p <;>
      rcases Nat.mod_two_eq_zero_or_one j with q | q
    · rw [a1 p, b1 q] at he; omega
    · rw [a1 p, b2 q] at he; omega
    · rw [a2 p, b1 q] at he; omega
    · rw [a2 p, b2 q] at he; omega
  · intro j hj he
    obtain ⟨a1, a2⟩ := hvl j hj
    rcases Nat.mod_two_eq_zero_or_one j with p | p
    · rw [a1 p] at he; omega
    · rw [a2 p] at he; omega
  · intro j hj hm; have := h3 j hj m hm; omega
  · intro i j hi hj hm
    have := h3 j hj _ hm
    obtain ⟨a1, a2⟩ := hvl i hi
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · rw [a1 p] at this; omega
    · rw [a2 p] at this; omega
  · intro j hj
    obtain ⟨a1, a2⟩ := hvl j hj
    rcases Nat.mod_two_eq_zero_or_one j with p | p
    · rw [a1 p]; omega
    · rw [a2 p]; omega
  · intro j hj y hy; have := h3 j hj y hy; omega
  · intro δ hδ1 hδ2
    by_cases hlo : δ ≤ k
    · left
      refine ⟨2 * (δ - 1) + 1, by omega, ?_⟩
      rw [(hvl _ (by omega)).2 (by omega)]
      simp only [Nat.dist]; omega
    · by_cases hhi : m - k ≤ δ
      · left
        refine ⟨2 * (m - δ), by omega, ?_⟩
        rw [(hvl _ (by omega)).1 (by omega)]
        simp only [Nat.dist]; omega
      · right
        exact h4 δ (by omega) (by omega)

theorem data_succ (d : ℕ) (a : ℕ → ℕ) (m' : ℕ) (vl' : ℕ → ℕ) (K' : ℕ → Finset ℕ)
    (h : Data d a m' m' vl' K') :
    Data (d + 1) a (m' + 1 + a d) (m' + 1) (fun j => if j < d then vl' j + 1 else 0)
      (fun j => if j < d then (K' j).image (· + 1) else Ico (m' + 2) (m' + 2 + a d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10⟩ := h
  have himg : ∀ j < d, ∀ y, y ∈ (K' j).image (· + 1) ↔ 1 ≤ y ∧ y - 1 ∈ K' j := by
    intro j _ y
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · rintro ⟨hy, hx⟩; exact ⟨y - 1, hx, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjd : j < d
    · simp only [hjd, if_true]
      rw [card_image_of_injective _ (add_left_injective 1), h1 j hjd]
    · simp only [hjd, if_false, Nat.card_Ico]
      have : j = d := by omega
      subst this; omega
  · intro i j hi hj hij
    by_cases hid : i < d <;> by_cases hjd : j < d <;> simp only [hid, hjd, if_true, if_false]
    · refine disjoint_left.2 fun x hx hx' => ?_
      rw [himg i hid] at hx; rw [himg j hjd] at hx'
      exact disjoint_left.1 (h2 i j hid hjd hij) hx.2 hx'.2
    · refine disjoint_left.2 fun x hx hx' => ?_
      rw [himg i hid] at hx; rw [mem_Ico] at hx'
      have := h9 i hid _ hx.2; omega
    · refine disjoint_left.2 fun x hx' hx => ?_
      rw [himg j hjd] at hx; rw [mem_Ico] at hx'
      have := h9 j hjd _ hx.2; omega
    · omega
  · intro i j hi hj he
    by_cases hid : i < d <;> by_cases hjd : j < d <;> simp only [hid, hjd, if_true, if_false] at he
    · exact h3 i j hid hjd (by omega)
    · omega
    · omega
    · omega
  · intro j hj
    by_cases hjd : j < d <;> simp only [hjd, if_true, if_false]
    · have := h4 j hjd; omega
    · omega
  · intro j hj
    by_cases hjd : j < d <;> simp only [hjd, if_true, if_false]
    · rw [himg j hjd]; intro hm; exact h5 j hjd (by simpa using hm.2)
    · simp
  · intro i j hi hj
    by_cases hid : i < d <;> by_cases hjd : j < d <;> simp only [hid, hjd, if_true, if_false]
    · rw [himg j hjd]; intro hm; exact h6 i j hid hjd (by simpa using hm.2)
    · rw [mem_Ico]; have := h8 i hid; omega
    · rw [himg j hjd]; omega
    · simp
  · intro j hj
    by_cases hjd : j < d <;> simp only [hjd, if_true, if_false]
    · have := h8 j hjd; omega
    · omega
  · intro j hj y hy
    by_cases hjd : j < d <;> simp only [hjd, if_true, if_false] at hy
    · rw [himg j hjd] at hy; have := h9 j hjd _ hy.2; omega
    · rw [mem_Ico] at hy; omega
  · intro δ hδ1 hδ2
    by_cases hlo : δ ≤ m'
    · rcases h10 δ hδ1 hlo with ⟨j, hj, hdist⟩ | ⟨j, hj, y, hy, hdist⟩
      · left; refine ⟨j, by omega, ?_⟩
        simp only [hj, if_true]; simp only [Nat.dist] at hdist ⊢; omega
      · right; refine ⟨j, by omega, y + 1, ?_, ?_⟩
        · simp only [hj, if_true]; exact mem_image_of_mem _ hy
        · simp only [hj, if_true]; simp only [Nat.dist] at hdist ⊢; omega
    · by_cases hmid : δ = m' + 1
      · left; refine ⟨d, by omega, ?_⟩
        simp only [lt_irrefl, if_false]; simp only [Nat.dist]; omega
      · right; refine ⟨d, by omega, δ, ?_, ?_⟩
        · simp only [lt_irrefl, if_false, mem_Ico]; omega
        · simp only [lt_irrefl, if_false]; simp only [Nat.dist]; omega

theorem data (d : ℕ) (a : ℕ → ℕ)
    (hev : ∀ i i', i ≤ i' → i' < d → a i % 2 = 0 → a i' % 2 = 0)
    (hz : ∀ i i', i ≤ i' → i' < d → a i = 0 → a i' = 0) :
    ∃ cl vl K, Data d a (d + ∑ i ∈ range d, a i) cl vl K := by
  rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨k, hk⟩
  · rcases r with _ | k
    · subst hr
      refine ⟨0, fun _ => 0, fun _ => ∅, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
      omega
    · have hd : d = 2 * k + 1 + 1 := by omega
      subst hd
      have h := odd_data k a (fun i i' h1 h2 => hev i i' h1 (by omega))
        (fun i i' h1 h2 => hz i i' h1 (by omega))
      have hs := data_succ (2 * k + 1) a _ _ _ h
      have he : 2 * k + 1 + 1 + ∑ i ∈ range (2 * k + 1 + 1), a i =
          2 * k + 1 + ∑ i ∈ range (2 * k + 1), a i + 1 + a (2 * k + 1) := by
        rw [Finset.sum_range_succ]; ring
      rw [he]
      exact ⟨_, _, _, hs⟩
  · subst hk
    exact ⟨_, _, _, odd_data k a hev hz⟩


theorem exists_bij {V : Type} (s : Finset V) (t : Finset ℕ) (h : s.card = t.card) :
    ∃ φ : V → ℕ, (∀ x ∈ s, φ x ∈ t) ∧ (∀ x ∈ s, ∀ y ∈ s, φ x = φ y → x = y) ∧
      ∀ z ∈ t, ∃ x ∈ s, φ x = z := by
  classical
  let e := Finset.equivOfCardEq h
  refine ⟨fun x => if hx : x ∈ s then (e ⟨x, hx⟩ : ℕ) else 0, ?_, ?_, ?_⟩
  · intro x hx; simp only [hx, dif_pos]; exact (e ⟨x, hx⟩).2
  · intro x hx y hy hxy
    simp only [hx, hy, dif_pos] at hxy
    have := e.injective (Subtype.ext hxy)
    simpa using this
  · intro z hz
    refine ⟨(e.symm ⟨z, hz⟩ : V), (e.symm ⟨z, hz⟩).2, ?_⟩
    simp

private def key (x : ℕ) : ℕ := if x % 2 = 1 then 0 else if x = 0 then 2 else 1

/-- Labeling of any "centre + children + grandchildren" structure (only the designated edges
are used, so no acyclicity is needed). -/
theorem label_of_structure {V : Type} [Fintype V] [DecidableEq V] (Adj : V → V → Prop)
    (c : V) (N : Finset V) (hcN : c ∉ N) (hN : ∀ u ∈ N, Adj c u) (p : V → V)
    (hp : ∀ v, v ≠ c → v ∉ N → p v ∈ N ∧ Adj (p v) v) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ Fintype.card V - 1) ∧
      ∀ δ, 1 ≤ δ → δ ≤ Fintype.card V - 1 → ∃ x y, Adj x y ∧ Nat.dist (f x) (f y) = δ := by
  classical
  set d := N.card with hd
  let R : Finset V := univ \ insert c N
  have hR : ∀ v, v ∈ R ↔ v ≠ c ∧ v ∉ N := by intro v; simp [R]
  let L : V → Finset V := fun u => R.filter (fun v => p v = u)
  let e0 : Fin d ≃ N := N.equivFin.symm
  let cnt : Fin d → ℕ := fun j => (L (e0 j)).card
  let π := Tuple.sort (key ∘ cnt)
  have hmono := Tuple.monotone_sort (key ∘ cnt)
  let σ : Fin d ≃ N := π.trans e0
  have hσ : ∀ j, (σ j : V) = e0 (π j) := fun j => rfl
  let σn : ℕ → V := fun j => if h : j < d then (σ ⟨j, h⟩ : V) else c
  let ι : V → ℕ := fun u => if h : u ∈ N then (σ.symm ⟨u, h⟩ : ℕ) else 0
  have hι1 : ∀ u ∈ N, ι u < d ∧ σn (ι u) = u := by
    intro u hu
    simp only [ι, hu, dif_pos, σn, Fin.is_lt]
    simp
  have hι2 : ∀ j < d, σn j ∈ N ∧ ι (σn j) = j := by
    intro j hj
    have hm : (σ ⟨j, hj⟩ : V) ∈ N := (σ ⟨j, hj⟩).2
    simp only [σn, hj, dif_pos, ι, hm]
    simp
  let a : ℕ → ℕ := fun j => if h : j < d then (L (σ ⟨j, h⟩)).card else 0
  have ha : ∀ j < d, a j = (L (σn j)).card := by intro j hj; simp [a, σn, hj]
  have hkey : ∀ i i', i ≤ i' → i' < d → key (a i) ≤ key (a i') := by
    intro i i' hii hi'
    have := hmono (show (⟨i, by omega⟩ : Fin d) ≤ ⟨i', hi'⟩ from hii)
    simp only [Function.comp, cnt] at this
    simp only [a, show i < d by omega, hi', dif_pos]
    exact this
  have hev : ∀ i i', i ≤ i' → i' < d → a i % 2 = 0 → a i' % 2 = 0 := by
    intro i i' hii hi' he
    have := hkey i i' hii hi'
    simp only [key] at this
    split_ifs at this <;> omega
  have hz : ∀ i i', i ≤ i' → i' < d → a i = 0 → a i' = 0 := by
    intro i i' hii hi' he
    have := hkey i i' hii hi'
    simp only [key] at this
    split_ifs at this <;> omega
  obtain ⟨cl, vl, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := data d a hev hz
  -- counting
  have hcardR : R.card = ∑ i ∈ range d, a i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := N) (fun v hv => (hp v ((hR v).1 hv).1 ((hR v).1 hv).2).1)]
    rw [← Finset.sum_coe_sort N, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a, L]
  have hcardV : Fintype.card V = d + ∑ i ∈ range d, a i + 1 := by
    have : R.card = Fintype.card V - (insert c N).card := by
      simp only [R]; rw [card_sdiff_of_subset (subset_univ _), card_univ]
    rw [card_insert_of_notMem hcN] at this
    have hle : (insert c N).card ≤ Fintype.card V := card_le_univ _
    rw [card_insert_of_notMem hcN] at hle
    omega
  have hm : Fintype.card V - 1 = d + ∑ i ∈ range d, a i := by omega
  -- bijections
  have hbij : ∀ j, ∃ φ : V → ℕ, j < d → ((∀ x ∈ L (σn j), φ x ∈ K j) ∧
      (∀ x ∈ L (σn j), ∀ y ∈ L (σn j), φ x = φ y → x = y) ∧ ∀ z ∈ K j, ∃ x ∈ L (σn j), φ x = z) := by
    intro j
    by_cases hj : j < d
    · obtain ⟨φ, hφ⟩ := exists_bij (L (σn j)) (K j) (by rw [h1 j hj, ha j hj])
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose ψ hψ using hbij
  let f : V → ℕ := fun v => if v = c then cl else if v ∈ N then vl (ι v) else ψ (ι (p v)) v
  have fc : f c = cl := by simp [f]
  have fN : ∀ v ∈ N, f v = vl (ι v) := by
    intro v hv
    have : v ≠ c := fun h => hcN (h ▸ hv)
    simp [f, this, hv]
  have fR : ∀ v, v ≠ c → v ∉ N → f v = ψ (ι (p v)) v := by
    intro v h1 h2; simp [f, h1, h2]
  have hRmem : ∀ v, v ≠ c → v ∉ N → ι (p v) < d ∧ v ∈ L (σn (ι (p v))) := by
    intro v hv1 hv2
    obtain ⟨hpN, -⟩ := hp v hv1 hv2
    obtain ⟨hlt, heq⟩ := hι1 _ hpN
    refine ⟨hlt, ?_⟩
    simp only [L, mem_filter, heq]
    exact ⟨(hR v).2 ⟨hv1, hv2⟩, trivial⟩
  have fRK : ∀ v, v ≠ c → v ∉ N → f v ∈ K (ι (p v)) := by
    intro v hv1 hv2
    obtain ⟨hlt, hmem⟩ := hRmem v hv1 hv2
    rw [fR v hv1 hv2]
    exact ((hψ _ hlt).1) v hmem
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · exfalso
      subst hx
      by_cases hyN : y ∈ N
      · rw [fc, fN y hyN] at hxy
        exact h4 _ (hι1 y hyN).1 hxy.symm
      · have := fRK y hy hyN
        rw [← hxy, fc] at this
        exact h5 _ (hRmem y hy hyN).1 this
    · exfalso
      subst hy
      by_cases hxN : x ∈ N
      · rw [fc, fN x hxN] at hxy
        exact h4 _ (hι1 x hxN).1 hxy
      · have := fRK x hx hxN
        rw [hxy, fc] at this
        exact h5 _ (hRmem x hx hxN).1 this
    · by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
      · rw [fN x hxN, fN y hyN] at hxy
        have := h3 _ _ (hι1 x hxN).1 (hι1 y hyN).1 hxy
        rw [← (hι1 x hxN).2, ← (hι1 y hyN).2, this]
      · exfalso
        have := fRK y hy hyN
        rw [← hxy, fN x hxN] at this
        exact h6 _ _ (hι1 x hxN).1 (hRmem y hy hyN).1 this
      · exfalso
        have := fRK x hx hxN
        rw [hxy, fN y hyN] at this
        exact h6 _ _ (hι1 y hyN).1 (hRmem x hx hxN).1 this
      · have hxK := fRK x hx hxN
        have hyK := fRK y hy hyN
        by_cases hij : ι (p x) = ι (p y)
        · obtain ⟨hlt, hxm⟩ := hRmem x hx hxN
          obtain ⟨-, hym⟩ := hRmem y hy hyN
          rw [hij] at hxm hlt
          rw [fR x hx hxN, fR y hy hyN, hij] at hxy
          exact (hψ _ hlt).2.1 x hxm y hym hxy
        · exfalso
          rw [hxy] at hxK
          exact disjoint_left.1 (h2 _ _ (hRmem x hx hxN).1 (hRmem y hy hyN).1 hij) hxK hyK
  · intro v
    rw [hm]
    by_cases hv : v = c
    · subst hv; rw [fc]; exact h7
    · by_cases hvN : v ∈ N
      · rw [fN v hvN]; exact h8 _ (hι1 v hvN).1
      · exact h9 _ (hRmem v hv hvN).1 _ (fRK v hv hvN)
  · intro δ hδ1 hδ2
    rw [hm] at hδ2
    rcases h10 δ hδ1 hδ2 with ⟨j, hj, hdist⟩ | ⟨j, hj, y, hy, hdist⟩
    · obtain ⟨hjN, hιj⟩ := hι2 j hj
      refine ⟨c, σn j, hN _ hjN, ?_⟩
      rw [fc, fN _ hjN, hιj]; exact hdist
    · obtain ⟨hjN, hιj⟩ := hι2 j hj
      obtain ⟨x, hxL, hxy⟩ := (hψ j hj).2.2 y hy
      simp only [L, mem_filter] at hxL
      obtain ⟨hxR, hpx⟩ := hxL
      obtain ⟨hxc, hxN⟩ := (hR x).1 hxR
      refine ⟨σn j, x, ?_, ?_⟩
      · rw [← hpx]; exact (hp x hxc hxN).2
      · rw [fN _ hjN, hιj, fR x hxc hxN, hpx, hιj, hxy]; exact hdist


open SimpleGraph in
theorem radius2 {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (c : V) (hc : ∀ v : V, T.dist c v ≤ 2) :
    ∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ T.edgeFinset.card) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card := by
  classical
  have hE := hT.card_edgeFinset
  let p : V → V := fun v => if h : ∃ u, T.Adj c u ∧ T.Adj u v then h.choose else c
  have hp : ∀ v, v ≠ c → v ∉ T.neighborFinset c → p v ∈ T.neighborFinset c ∧ T.Adj (p v) v := by
    intro v hv hvN
    obtain ⟨w, hw⟩ := hT.isConnected.exists_walk_length_eq_dist c v
    have h2 := hc v
    have hex : ∃ u, T.Adj c u ∧ T.Adj u v := by
      cases w with
      | nil => exact absurd rfl hv
      | cons h1 w1 =>
        cases w1 with
        | nil => exact absurd ((mem_neighborFinset _ _ _).2 h1) hvN
        | cons h2' w2 =>
          cases w2 with
          | nil => exact ⟨_, h1, h2'⟩
          | cons h3 w3 => simp only [Walk.length_cons] at hw; omega
    have hpv : p v = hex.choose := by simp only [p, dif_pos hex]
    rw [hpv]
    exact ⟨(mem_neighborFinset _ _ _).2 hex.choose_spec.1, hex.choose_spec.2⟩
  obtain ⟨f, hf, hb, hd⟩ := label_of_structure T.Adj c (T.neighborFinset c)
    (by simp) (fun u hu => (mem_neighborFinset _ _ _).1 hu) p hp
  have hm : Fintype.card V - 1 = T.edgeFinset.card := by omega
  rw [hm] at hb hd
  refine ⟨f, hf, hb, ?_⟩
  ext δ
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have huv : f u ≠ f v := hf.ne (T.ne_of_adj he)
      have hu := hb u
      have hv := hb v
      simp only [Sym2.lift_mk]
      omega
  · intro hδ
    obtain ⟨x, y, hxy, hdist⟩ := hd δ hδ.1 hδ.2
    refine ⟨s(x, y), (mem_edgeFinset.2 ((mem_edgeSet T).2 hxy)), ?_⟩
    simp only [Sym2.lift_mk]
    rw [Nat.dist] at hdist
    omega


open SimpleGraph in
theorem radius2_dist {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (c : V) (hc : ∀ v : V, T.dist c v ≤ 2) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  classical
  obtain ⟨f, hf, hb, himg⟩ := radius2 T hT c hc
  refine ⟨f, hf, hb, fun d hd => ?_⟩
  rw [← himg, Finset.mem_image] at hd
  obtain ⟨e, he, hed⟩ := hd
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    refine ⟨u, v, he, ?_⟩
    simp only [Sym2.lift_mk] at hed
    rw [← hed, Nat.dist]
    omega

end RadiusTwo

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ¬ (∃ (a b c : ℕ) (φ : V → ℕ), Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    ¬ (∃ (a b c d : ℕ) (φ : V → ℕ),
      (b = 0 ∨ d + 1 = 2 * c ∨ d = 2 * c + 1 ∨
        (Odd b ∧ (d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c))) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ¬ (∃ (a b c : ℕ) (φ : V → ℕ), Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    ¬ (∃ (a b c d : ℕ) (φ : V → ℕ),
      (b = 0 ∨ d + 1 = 2 * c ∨ d = 2 * c + 1 ∨
        (Odd b ∧ (d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c))) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 V _ _ T _ hT hsp hn3 hn4 ih
  by_cases hr : ∃ c : V, ∀ v : V, T.dist c v ≤ 2
  · obtain ⟨c, hc⟩ := hr
    exact RadiusTwo.radius2_dist T hT c hc
  by_cases hr3 : ∃ c : V, ∀ v : V, T.dist c v ≤ 3
  · exact h1 T hT hsp hn3 hn4 hr hr3 ih
  · exact h2 T hT hsp hn3 hn4 hr3 ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

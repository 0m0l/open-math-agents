import OMAReductions.R_RingelConjecture_ringel_conjecture_R2_H2_R1
import Mathlib

/-!
# Trees of diameter five are graceful (Ringel step `R2.H2.R1.H2`)

The remaining trees (not caterpillars, radius at least three) split by diameter. Trees of diameter five (a
central edge `ab` with every vertex within distance two of `a` or of `b`) are graceful:
Hrnčiar and Haviar (2001), Theorem 3. This is proved here in full (`D5.d5_graceful`).

The labelling: the two centres get the counts of their branches (children with `t` leaves)
as multisets; a two-centre certificate (`D5.CertP`) is built by a dispatcher over the class
counts of the two multisets (odd, even positive, zero), each route being one of the paper's
constructions: a diameter-4 labelling glued through a centre swap (`glue_cert`, Lemma 2),
Theorem 1 for a single branch (`thm1_cert`), the start figures 18 to 24 (`std0_cls`,
`core_cls`, `u1_certC`, ...). Each start figure is a Lean interval-transfer recipe, checked by
the same telescoping coverage lemma as in diameter four (`D4.cover`). The 64 parity classes of
the dispatcher are closed by `omega`.

A graceful labelling gives the Ringel decomposition by Rosa's cyclic shift
(`graceful_implies_ringel`, adapted from the parent reduction).

What is left: diameter exactly six (`H1`) and radius at least four (`H2`).
-/

namespace OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H2_R1

namespace D4
open Finset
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
private inductive St
  | one (lo n : ℕ)
  | two (α β r : ℕ)
private def St.set : St → Finset ℕ
  | .one lo n => Ico lo (lo + n)
  | .two α β r => Ico α (α + r) ∪ Ico β (β + r)
private def step (up : Bool) (a : ℕ) : St → St
  | .one lo n =>
    if a % 2 = 1 then .one (if up then lo + a / 2 + 1 else lo + a / 2) (n - a)
    else if up then .two (lo + 1) (lo + n - (n - a) / 2) ((n - a) / 2)
    else .two lo (lo + n - 1 - (n - a) / 2) ((n - a) / 2)
  | .two α β r =>
    if up then .two (α + a / 2) (β + 1) (r - a / 2)
    else .two (α + a / 2 - 1) β (r - a / 2)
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
end D4

namespace D5
open Finset D4
private def keptAt (T : ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ) (c : ℕ) : Finset ℕ :=
  (range T).filter (fun i => v i = c) |>.biUnion (fun i => B i \ B (i+1))
theorem chain_cover (T : ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hsym : ∀ j < T, ∀ x ∈ B (j+1), x ≤ v j + v (j+1) ∧ v j + v (j+1) - x ∈ B (j+1))
    (hend : B T = ∅) :
    ∀ x ∈ B 0, ∃ c, (∃ i < T, v i = c) ∧ ∃ y ∈ keptAt T v B c, Nat.dist c y = Nat.dist (v 0) x := by
  intro x hx
  obtain ⟨i, -, hi, y, hy, hd⟩ := cover T v B hsym hend T 0 (by omega) (by omega) x hx
  refine ⟨v i, ⟨i, hi, rfl⟩, y, ?_, hd⟩
  simp only [keptAt, mem_biUnion, mem_filter, mem_range]
  exact ⟨i, ⟨hi, rfl⟩, hy⟩
theorem keptAt_disjoint (T : ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hsub : ∀ j < T, B (j+1) ⊆ B j) {c c' : ℕ} (hc : c ≠ c') :
    Disjoint (keptAt T v B c) (keptAt T v B c') := by
  simp only [keptAt]
  rw [disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  intro j hj
  simp only [mem_filter, mem_range] at hi hj
  have hij : i ≠ j := by rintro rfl; exact hc (hi.2.symm.trans hj.2)
  exact kept_disjoint T B hsub i j hi.1 hj.1 hij
theorem keptAt_subset (T : ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hsub : ∀ j < T, B (j+1) ⊆ B j) (c : ℕ) : keptAt T v B c ⊆ B 0 := by
  intro y hy
  simp only [keptAt, mem_biUnion, mem_filter, mem_range] at hy
  obtain ⟨i, ⟨hi, -⟩, hy⟩ := hy
  exact antitone_of_step T B hsub 0 i (by omega) (by omega) (mem_sdiff.1 hy).1
theorem chain_labels (N T : ℕ) (C : Finset ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hsym : ∀ j < T, ∀ x ∈ B (j+1), x ≤ v j + v (j+1) ∧ v j + v (j+1) - x ∈ B (j+1))
    (hend : B T = ∅) (hv : ∀ i < T, v i ∈ C)
    (hstart : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ ∃ x ∈ B 0, Nat.dist (v 0) x = δ) :
    ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ ∃ c ∈ C, ∃ y ∈ keptAt T v B c, Nat.dist c y = δ := by
  intro δ h1 h2
  rcases hstart δ h1 h2 with h | h | ⟨x, hx, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨c, ⟨i, hi, rfl⟩, y, hy, hd'⟩ := chain_cover T v B hsym hend x hx
    exact Or.inr (Or.inr ⟨v i, hv i hi, y, hy, hd'.trans hd⟩)
theorem pair_move (N : ℕ) (C S : Finset ℕ) (K : ℕ → Finset ℕ) (hC : ∀ c ∈ C, c ≤ N)
    (hS : S ⊆ C) (hpair : ∀ c ∈ S, N - c ∈ S)
    (hcov : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ ∃ c ∈ C, ∃ y ∈ K c, Nat.dist c y = δ) :
    ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C \ S, N - c = δ) ∨ (∃ c ∈ S, c = δ) ∨
        ∃ c ∈ C, ∃ y ∈ K c, Nat.dist c y = δ := by
  intro δ h1 h2
  rcases hcov δ h1 h2 with h | ⟨c, hc, hd⟩ | h
  · exact Or.inl h
  · by_cases hcS : c ∈ S
    · refine Or.inr (Or.inr (Or.inl ⟨N - c, hpair c hcS, ?_⟩))
      have := hC c hc; omega
    · exact Or.inr (Or.inl ⟨c, mem_sdiff.2 ⟨hc, hcS⟩, hd⟩)
  · exact Or.inr (Or.inr (Or.inr h))
end D5

namespace D5
open Finset D4
theorem two_centre {V : Type} [Fintype V] [DecidableEq V] (Adj : V → V → Prop)
    (a b : V) (hab : a ≠ b) (hAdj : Adj a b) (Ca Cb : Finset V)
    (haC : a ∉ Ca ∧ a ∉ Cb) (hbC : b ∉ Ca ∧ b ∉ Cb) (hdis : Disjoint Ca Cb)
    (hCa : ∀ u ∈ Ca, Adj a u) (hCb : ∀ u ∈ Cb, Adj b u) (p : V → V)
    (hp : ∀ v, v ≠ a → v ≠ b → v ∉ Ca → v ∉ Cb → (p v ∈ Ca ∨ p v ∈ Cb) ∧ Adj (p v) v)
    (N : ℕ) (hN : 0 < N) (C S : Finset ℕ) (K : ℕ → Finset ℕ) (lab : V → ℕ)
    (hlab : ∀ u, u ∈ Ca ∨ u ∈ Cb → lab u ∈ C)
    (hlabi : ∀ u v, (u ∈ Ca ∨ u ∈ Cb) → (v ∈ Ca ∨ v ∈ Cb) → lab u = lab v → u = v)
    (hlabs : ∀ c ∈ C, ∃ u, (u ∈ Ca ∨ u ∈ Cb) ∧ lab u = c)
    (hSC : S ⊆ C) (hS : ∀ u, (u ∈ Ca ∨ u ∈ Cb) → (lab u ∈ S ↔ u ∈ Cb))
    (hcnt : ∀ u, (u ∈ Ca ∨ u ∈ Cb) →
      ((univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card = (K (lab u)).card))
    (hC : ∀ c ∈ C, 0 < c ∧ c < N) (hK : ∀ c ∈ C, ∀ y ∈ K c, 0 < y ∧ y < N ∧ y ∉ C)
    (hKd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (K c) (K c'))
    (hcov : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C \ S, N - c = δ) ∨ (∃ c ∈ S, c = δ) ∨
        ∃ c ∈ C, ∃ y ∈ K c, Nat.dist c y = δ) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ N) ∧
      ∀ δ, 1 ≤ δ → δ ≤ N → ∃ x y, Adj x y ∧ Nat.dist (f x) (f y) = δ := by
  classical
  let isCh : V → Prop := fun u => u ∈ Ca ∨ u ∈ Cb
  let isR : V → Prop := fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb
  let L : V → Finset V := fun u => univ.filter fun v => isR v ∧ p v = u
  have hbij : ∀ u, ∃ φ : V → ℕ, isCh u → ((∀ x ∈ L u, φ x ∈ K (lab u)) ∧
      (∀ x ∈ L u, ∀ y ∈ L u, φ x = φ y → x = y) ∧ ∀ z ∈ K (lab u), ∃ x ∈ L u, φ x = z) := by
    intro u
    by_cases hu : isCh u
    · have hc := hcnt u hu
      obtain ⟨φ, hφ⟩ := exists_bij (L u) (K (lab u)) (by
        rw [← hc]; congr 1; ext v; simp [L, isR, and_assoc])
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose ψ hψ using hbij
  let f : V → ℕ := fun v =>
    if v = a then N else if v = b then 0 else if isCh v then lab v else ψ (p v) v
  have fa : f a = N := by simp [f]
  have fb : f b = 0 := by simp [f, hab.symm]
  have fC : ∀ v, isCh v → f v = lab v := by
    intro v hv
    have h1 : v ≠ a := by rintro rfl; rcases hv with h | h <;> simp_all
    have h2 : v ≠ b := by rintro rfl; rcases hv with h | h <;> simp_all
    simp [f, h1, h2, hv]
  have hR : ∀ v, isR v → isCh (p v) ∧ v ∈ L (p v) := by
    intro v hv
    obtain ⟨h1, h2, h3, h4⟩ := hv
    exact ⟨(hp v h1 h2 h3 h4).1, by simp [L, isR, h1, h2, h3, h4]⟩
  have fR : ∀ v, isR v → f v ∈ K (lab (p v)) := by
    intro v hv
    obtain ⟨h1, h2, h3, h4⟩ := hv
    have hch : ¬ isCh v := by rintro (h | h) <;> contradiction
    have : f v = ψ (p v) v := by simp [f, h1, h2, hch]
    rw [this]
    exact (hψ _ (hR v ⟨h1, h2, h3, h4⟩).1).1 v (hR v ⟨h1, h2, h3, h4⟩).2
  have cases4 : ∀ v, v = a ∨ v = b ∨ isCh v ∨ isR v := by
    intro v
    by_cases h1 : v = a; · exact Or.inl h1
    by_cases h2 : v = b; · exact Or.inr (Or.inl h2)
    by_cases h3 : v ∈ Ca; · exact Or.inr (Or.inr (Or.inl (Or.inl h3)))
    by_cases h4 : v ∈ Cb; · exact Or.inr (Or.inr (Or.inl (Or.inr h4)))
    exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
  have notChR : ∀ v, isCh v → ¬ isR v := by
    intro v h1 h2; obtain ⟨-, -, h3, h4⟩ := h2; rcases h1 with h | h <;> contradiction
  have aR : ¬ isR a := fun h => h.1 rfl
  have bR : ¬ isR b := fun h => h.2.1 rfl
  have aC : ¬ isCh a := by rintro (h | h); exact haC.1 h; exact haC.2 h
  have bC : ¬ isCh b := by rintro (h | h); exact hbC.1 h; exact hbC.2 h
  have val : ∀ v, (v = a ∧ f v = N) ∨ (v = b ∧ f v = 0) ∨ (isCh v ∧ f v ∈ C) ∨
      (isR v ∧ ∃ c ∈ C, f v ∈ K c) := by
    intro v
    rcases cases4 v with h | h | h | h
    · exact Or.inl ⟨h, h ▸ fa⟩
    · exact Or.inr (Or.inl ⟨h, h ▸ fb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, (fC v h).symm ▸ hlab v h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, _, hlab _ (hR v h).1, fR v h⟩))
  refine ⟨f, ?_, ?_, ?_⟩
  · have toA : ∀ y, f y = N → y = a := by
      intro y hy
      rcases val y with ⟨h, -⟩ | ⟨-, fy⟩ | ⟨-, fy⟩ | ⟨-, c, hc, fy⟩
      · exact h
      · exfalso; rw [hy] at fy; exact hN.ne' fy
      · exfalso; rw [hy] at fy; have := hC _ fy; omega
      · exfalso; rw [hy] at fy; have := hK _ hc _ fy; omega
    have toB : ∀ y, f y = 0 → y = b := by
      intro y hy
      rcases val y with ⟨-, fy⟩ | ⟨h, -⟩ | ⟨-, fy⟩ | ⟨-, c, hc, fy⟩
      · exfalso; rw [hy] at fy; exact hN.ne fy
      · exact h
      · exfalso; rw [hy] at fy; have := hC _ fy; omega
      · exfalso; rw [hy] at fy; have := hK _ hc _ fy; omega
    intro x y hxy
    rcases val x with ⟨hx, fx⟩ | ⟨hx, fx⟩ | ⟨hx, fx⟩ | ⟨hx, c, hc, fx⟩
    · rw [hx]; exact (toA y (hxy ▸ fx)).symm
    · rw [hx]; exact (toB y (hxy ▸ fx)).symm
    · rcases val y with ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, c', hc', fy⟩
      · rw [hy]; exact toA x (hxy.trans fy)
      · rw [hy]; exact toB x (hxy.trans fy)
      · rw [fC x hx, fC y hy] at hxy; exact hlabi x y hx hy hxy
      · exfalso; rw [hxy] at fx; exact (hK _ hc' _ fy).2.2 fx
    · rcases val y with ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, c', hc', fy⟩
      · rw [hy]; exact toA x (hxy.trans fy)
      · rw [hy]; exact toB x (hxy.trans fy)
      · exfalso; rw [← hxy] at fy; exact (hK _ hc _ fx).2.2 fy
      · have hxK := fR x hx
        have hyK := fR y hy
        by_cases hpp : p x = p y
        · obtain ⟨hch, hxm⟩ := hR x hx
          obtain ⟨-, hym⟩ := hR y hy
          rw [hpp] at hxm hch
          have ex : f x = ψ (p y) x := by
            obtain ⟨h1, h2, h3, h4⟩ := hx
            have hch' : ¬ isCh x := by rintro (h | h) <;> contradiction
            simp [f, h1, h2, hch', hpp]
          have ey : f y = ψ (p y) y := by
            obtain ⟨h1, h2, h3, h4⟩ := hy
            have hch' : ¬ isCh y := by rintro (h | h) <;> contradiction
            simp [f, h1, h2, hch']
          rw [ex, ey] at hxy
          exact (hψ _ hch).2.1 x hxm y hym hxy
        · exfalso
          have hne : lab (p x) ≠ lab (p y) := fun h =>
            hpp (hlabi _ _ (hR x hx).1 (hR y hy).1 h)
          rw [hxy] at hxK
          exact disjoint_left.1 (hKd _ (hlab _ (hR x hx).1) _ (hlab _ (hR y hy).1) hne) hxK hyK
  · intro v
    rcases val v with ⟨-, fv⟩ | ⟨-, fv⟩ | ⟨-, fv⟩ | ⟨-, c, hc, fv⟩
    · omega
    · omega
    · exact (hC _ fv).2.le
    · exact (hK _ hc _ fv).2.1.le
  · intro δ h1 h2
    rcases hcov δ h1 h2 with h | ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩ | ⟨c, hc, y, hy, hd⟩
    · exact ⟨a, b, hAdj, by rw [fa, fb, h]; simp [Nat.dist]⟩
    · obtain ⟨u, hu, rfl⟩ := hlabs c (mem_sdiff.1 hc).1
      have hua : u ∈ Ca := by
        rcases hu with h | h
        · exact h
        · exact absurd ((hS u (Or.inr h)).2 h) (mem_sdiff.1 hc).2
      refine ⟨a, u, hCa u hua, ?_⟩
      rw [fa, fC u hu]; have := hC _ (hlab u hu); unfold Nat.dist; omega
    · obtain ⟨u, hu, rfl⟩ := hlabs c (hSC hc)
      have hub : u ∈ Cb := (hS u hu).1 hc
      refine ⟨b, u, hCb u hub, ?_⟩
      rw [fb, fC u hu]; unfold Nat.dist; omega
    · obtain ⟨u, hu, rfl⟩ := hlabs c hc
      obtain ⟨x, hxL, hxy⟩ := (hψ u hu).2.2 y hy
      simp only [L, mem_filter] at hxL
      obtain ⟨-, hxR, hpx⟩ := hxL
      refine ⟨u, x, ?_, ?_⟩
      · rw [← hpx]; exact (hp x hxR.1 hxR.2.1 hxR.2.2.1 hxR.2.2.2).2
      · rw [fC u hu]
        have ex : f x = ψ (p x) x := by
          obtain ⟨h1, h2, h3, h4⟩ := hxR
          have hch' : ¬ isCh x := by rintro (h | h) <;> contradiction
          simp [f, h1, h2, hch']
        rw [ex, hpx, hxy]; exact hd
end D5

namespace D5
open Finset D4
private def shiftK (d : ℕ) (vl : ℕ → ℕ) (K : ℕ → Finset ℕ) (c : ℕ) : Finset ℕ :=
  ((range d).filter fun j => vl j + 1 = c).biUnion fun j => (K j).image (· + 1)
theorem shift_data (d : ℕ) (a : ℕ → ℕ) (m : ℕ) (vl : ℕ → ℕ) (K : ℕ → Finset ℕ)
    (h : Data d a m m vl K) :
    let C := (range d).image (fun j => vl j + 1)
    (∀ c ∈ C, 0 < c ∧ c < m + 1) ∧
    (∀ c ∈ C, ∀ y ∈ shiftK d vl K c, 0 < y ∧ y < m + 1 ∧ y ∉ C) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (shiftK d vl K c) (shiftK d vl K c')) ∧
    (∀ j < d, (shiftK d vl K (vl j + 1)).card = a j) ∧
    (∀ δ, 1 ≤ δ → δ ≤ m + 1 →
      δ = m + 1 ∨ (∃ c ∈ C, m + 1 - c = δ) ∨ ∃ c ∈ C, ∃ y ∈ shiftK d vl K c, Nat.dist c y = δ) := by
  intro C
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hvlt : ∀ j < d, vl j < m := fun j hj => lt_of_le_of_ne (h8 j hj) (h4 j hj)
  have hKlt : ∀ j < d, ∀ y ∈ K j, y < m := fun j hj y hy =>
    lt_of_le_of_ne (h9 j hj y hy) (fun e => h5 j hj (e ▸ hy))
  have memK : ∀ c y, y ∈ shiftK d vl K c ↔ ∃ j < d, vl j + 1 = c ∧ ∃ z ∈ K j, z + 1 = y := by
    intro c y; simp [shiftK, mem_biUnion, mem_filter, mem_range, mem_image, and_assoc]
  have eqK : ∀ j < d, shiftK d vl K (vl j + 1) = (K j).image (· + 1) := by
    intro j hj
    ext y
    rw [memK]
    constructor
    · rintro ⟨i, hi, hij, z, hz, rfl⟩
      have : i = j := h3 i j hi hj (by omega)
      subst this; exact mem_image.2 ⟨z, hz, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      exact ⟨j, hj, rfl, z, hz, rfl⟩
  have memC : ∀ c, c ∈ C ↔ ∃ j < d, vl j + 1 = c := by
    intro c; simp [C, mem_image, mem_range]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := (memC c).1 hc
    have := hvlt j hj; omega
  · intro c hc y hy
    obtain ⟨j, hj, rfl, z, hz, rfl⟩ := (memK c y).1 hy
    have := hKlt j hj z hz
    refine ⟨by omega, by omega, ?_⟩
    intro hyC
    obtain ⟨i, hi, hiz⟩ := (memC _).1 hyC
    exact h6 i j hi hj (by rw [show vl i = z by omega]; exact hz)
  · intro c hc c' hc' hne
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨j, hj, rfl, z, hz, rfl⟩ := (memK _ y).1 hy
    obtain ⟨j', hj', hjc, z', hz', hzz⟩ := (memK _ _).1 hy'
    have hjj : j ≠ j' := by rintro rfl; exact hne hjc
    have : z = z' := by omega
    subst this
    exact disjoint_left.1 (h2 j j' hj hj' hjj) hz hz'
  · intro j hj
    rw [eqK j hj, card_image_of_injective _ (fun x y h => by simpa using h), h1 j hj]
  · intro δ hδ1 hδ2
    by_cases hN : δ = m + 1
    · exact Or.inl hN
    have hδm : δ ≤ m := by omega
    rcases h10 δ hδ1 hδm with ⟨j, hj, hd⟩ | ⟨j, hj, y, hy, hd⟩
    · refine Or.inr (Or.inl ⟨vl j + 1, (memC _).2 ⟨j, hj, rfl⟩, ?_⟩)
      have := hvlt j hj; unfold Nat.dist at hd; omega
    · refine Or.inr (Or.inr ⟨vl j + 1, (memC _).2 ⟨j, hj, rfl⟩, y + 1, ?_, ?_⟩)
      · rw [eqK j hj]; exact mem_image.2 ⟨y, hy, rfl⟩
      · unfold Nat.dist at hd ⊢; omega
theorem vlab_pair (m t : ℕ) (h : 2 * t + 1 < m) :
    (vlab m (2 * t) + 1) + (vlab m (2 * t + 1) + 1) = m + 1 := by
  have h1 : (2 * t) % 2 = 0 := by omega
  have h2 : (2 * t + 1) % 2 = 1 := by omega
  simp only [vlab, h1, h2, if_true, show ¬ (1 = 0) from by decide, if_false]
  omega
end D5

namespace D5
open Finset D4
private def ivB (T : ℕ) (lo len : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  if j < T then Ico (lo j) (lo j + len j) else ∅
theorem ivB_sym (T : ℕ) (v lo len : ℕ → ℕ)
    (hsum : ∀ j, j + 1 < T → 2 * lo (j+1) + len (j+1) = v j + v (j+1) + 1) :
    ∀ j < T, ∀ x ∈ ivB T lo len (j+1), x ≤ v j + v (j+1) ∧ v j + v (j+1) - x ∈ ivB T lo len (j+1) := by
  intro j hj x hx
  by_cases h : j + 1 < T
  · simp only [ivB, h, if_true, mem_Ico] at hx ⊢
    have := hsum j h
    omega
  · simp [ivB, h] at hx
theorem ivB_sub (T : ℕ) (lo len : ℕ → ℕ)
    (hnest : ∀ j, j + 1 < T → lo j ≤ lo (j+1) ∧ lo (j+1) + len (j+1) ≤ lo j + len j) :
    ∀ j < T, ivB T lo len (j+1) ⊆ ivB T lo len j := by
  intro j hj x hx
  by_cases h : j + 1 < T
  · simp only [ivB, h, hj, if_true, mem_Ico] at hx ⊢
    have := hnest j h; omega
  · simp [ivB, h] at hx
theorem ivB_end (T : ℕ) (lo len : ℕ → ℕ) : ivB T lo len T = ∅ := by simp [ivB]
theorem interval_chain (N T : ℕ) (hT : 0 < T) (C : Finset ℕ) (v lo len : ℕ → ℕ)
    (hsum : ∀ j, j + 1 < T → 2 * lo (j+1) + len (j+1) = v j + v (j+1) + 1)
    (hv : ∀ i < T, v i ∈ C)
    (hstart : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ ∃ x ∈ Ico (lo 0) (lo 0 + len 0), Nat.dist (v 0) x = δ) :
    ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨
        ∃ c ∈ C, ∃ y ∈ keptAt T v (ivB T lo len) c, Nat.dist c y = δ := by
  refine chain_labels N T C v (ivB T lo len) (ivB_sym T v lo len hsum) (ivB_end T lo len) hv ?_
  intro δ h1 h2
  have h0 : ivB T lo len 0 = Ico (lo 0) (lo 0 + len 0) := by simp [ivB, hT]
  rw [h0]; exact hstart δ h1 h2
end D5

namespace D5
open Finset D4
private def walk (v κ : ℕ → ℕ) (lo0 len0 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (lo0, len0)
  | j + 1 =>
    let st := walk v κ lo0 len0 j
    ((v j + v (j+1) + 1 - (st.2 - κ j)) / 2, st.2 - κ j)
theorem walk_props (T : ℕ) (v κ : ℕ → ℕ) (lo0 len0 : ℕ) (σ0 : ℕ) (h0 : 2 * lo0 + len0 = σ0 + 1)
    (hk : ∀ j, j + 1 < T →
      ∃ e, κ j = Nat.dist (if j = 0 then σ0 else v (j-1) + v j) (v j + v (j+1)) + 2 * e)
    (hlen : ∀ j, j + 1 < T → κ j < (walk v κ lo0 len0 j).2) :
    ∀ j, j < T →
      2 * (walk v κ lo0 len0 j).1 + (walk v κ lo0 len0 j).2 =
        (if j = 0 then σ0 else v (j-1) + v j) + 1 ∧
      (j + 1 < T → (walk v κ lo0 len0 j).1 ≤ (walk v κ lo0 len0 (j+1)).1 ∧
        (walk v κ lo0 len0 (j+1)).1 + (walk v κ lo0 len0 (j+1)).2 ≤
          (walk v κ lo0 len0 j).1 + (walk v κ lo0 len0 j).2) := by
  intro j
  induction j with
  | zero =>
    intro hT
    refine ⟨by simpa [walk] using h0, fun h1 => ?_⟩
    obtain ⟨e, he⟩ := hk 0 h1
    have hl := hlen 0 h1
    simp only [walk, if_true] at he hl ⊢
    unfold Nat.dist at he
    omega
  | succ j ih =>
    intro hT
    obtain ⟨hs, -⟩ := ih (by omega)
    have hsum' : 2 * (walk v κ lo0 len0 (j+1)).1 + (walk v κ lo0 len0 (j+1)).2 = v j + v (j+1) + 1 := by
      obtain ⟨e, he⟩ := hk j (by omega)
      have hl := hlen j (by omega)
      simp only [walk] at hl ⊢
      unfold Nat.dist at he
      split_ifs at hs he with hj <;> omega
    refine ⟨by simpa using hsum', fun h1 => ?_⟩
    obtain ⟨e, he⟩ := hk (j+1) h1
    have hl := hlen (j+1) h1
    simp only [show j + 1 ≠ 0 from by omega, if_false, Nat.add_sub_cancel] at he
    have hw : walk v κ lo0 len0 (j+1+1) =
        ((v (j+1) + v (j+1+1) + 1 - ((walk v κ lo0 len0 (j+1)).2 - κ (j+1))) / 2,
          (walk v κ lo0 len0 (j+1)).2 - κ (j+1)) := rfl
    rw [hw]
    simp only
    unfold Nat.dist at he
    omega
end D5

namespace D5
open Finset D4
theorem keptAt_card (T : ℕ) (v : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hsub : ∀ j < T, B (j+1) ⊆ B j) (c : ℕ) :
    (keptAt T v B c).card = ∑ i ∈ (range T).filter (fun i => v i = c), (B i \ B (i+1)).card := by
  unfold keptAt
  rw [card_biUnion]
  intro i hi j hj hij
  simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hi hj
  exact kept_disjoint T B hsub i j hi.1 hj.1 hij
theorem ivB_kept_card (T : ℕ) (lo len : ℕ → ℕ)
    (hnest : ∀ j, j + 1 < T → lo j ≤ lo (j+1) ∧ lo (j+1) + len (j+1) ≤ lo j + len j) (j : ℕ) (hj : j < T) :
    (ivB T lo len j \ ivB T lo len (j+1)).card = len j - (if j + 1 < T then len (j+1) else 0) := by
  by_cases h : j + 1 < T
  · rw [card_sdiff_of_subset (ivB_sub T lo len hnest j hj)]
    simp [ivB, h, hj]
  · simp [ivB, h, hj]
end D5

namespace D5
open Finset D4
theorem fig5_start (n k : ℕ) (hk : 2 * k + 1 ≤ n) :
    ∀ δ, 1 ≤ δ → δ ≤ n + 1 →
      δ = n + 1 ∨ (∃ c ∈ Icc 1 (k+1) ∪ Icc (n-k+1) n, n + 1 - c = δ) ∨
        ∃ x ∈ Ico (k+2) (n-k+1), Nat.dist 1 x = δ := by
  intro δ h1 h2
  by_cases hN : δ = n + 1
  · exact Or.inl hN
  by_cases hlo : δ ≤ k
  · exact Or.inr (Or.inl ⟨n + 1 - δ, by simp only [mem_union, mem_Icc]; omega, by omega⟩)
  by_cases hhi : n - k ≤ δ
  · exact Or.inr (Or.inl ⟨n + 1 - δ, by simp only [mem_union, mem_Icc]; omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨δ + 1, by simp only [mem_Ico]; omega, by unfold Nat.dist; omega⟩)
theorem fig24_start (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k + 2 ≤ n) :
    ∀ δ, 1 ≤ δ → δ ≤ n + 1 →
      δ = n + 1 ∨ (∃ c ∈ Icc 1 (k+1) ∪ Icc (n-k+1) (n-1), n + 1 - c = δ) ∨
        Nat.dist (k+1) n = δ ∨ Nat.dist (n-k+1) (n-k) = δ ∨
        ∃ x ∈ Ico (k+2) (n-k), Nat.dist 1 x = δ := by
  intro δ h1 h2
  by_cases hN : δ = n + 1
  · exact Or.inl hN
  by_cases h1' : δ = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold Nat.dist; omega))))
  by_cases hlo : δ ≤ k
  · exact Or.inr (Or.inl ⟨n + 1 - δ, by simp only [mem_union, mem_Icc]; omega, by omega⟩)
  by_cases hhi : n - k ≤ δ
  · exact Or.inr (Or.inl ⟨n + 1 - δ, by simp only [mem_union, mem_Icc]; omega, by omega⟩)
  by_cases hm : δ = n - k - 1
  · exact Or.inr (Or.inr (Or.inl (by unfold Nat.dist; omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨δ + 1, by simp only [mem_Ico]; omega, by unfold Nat.dist; omega⟩)))
theorem fig19_start (n k : ℕ) (hk2 : 2 ≤ k) (hk : 2 * k + 3 ≤ n) :
    ∀ δ, 1 ≤ δ → δ ≤ n + 1 →
      δ = n + 1 ∨ (∃ c ∈ Icc 1 (k+1) ∪ ({n-k} ∪ Icc (n-k+2) n), n + 1 - c = δ) ∨
        Nat.dist 2 (k+2) = δ ∨ Nat.dist 2 (n-k+1) = δ ∨
        ∃ x ∈ Ico (k+3) (n-k), Nat.dist 1 x = δ := by
  intro δ h1 h2
  by_cases hN : δ = n + 1
  · exact Or.inl hN
  by_cases hlo : δ ≤ k - 1
  · exact Or.inr (Or.inl ⟨n + 1 - δ, by simp only [mem_union, mem_Icc, mem_singleton]; omega, by omega⟩)
  by_cases hk' : δ = k + 1
  · exact Or.inr (Or.inl ⟨n - k, mem_union_right _ (mem_union_left _ (mem_singleton_self _)), by omega⟩)
  by_cases hk'' : δ = k
  · exact Or.inr (Or.inr (Or.inl (by unfold Nat.dist; omega)))
  by_cases hhi : n - k ≤ δ
  · exact Or.inr (Or.inl ⟨n + 1 - δ, by simp only [mem_union, mem_Icc, mem_singleton]; omega, by omega⟩)
  by_cases hm : δ = n - k - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold Nat.dist; omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨δ + 1, by simp only [mem_Ico]; omega, by unfold Nat.dist; omega⟩)))
end D5

namespace D5
open Finset D4
private def gB (T : ℕ) (lo hi glo ghi : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  if j < T then Ico (lo j) (hi j) \ Ico (glo j) (ghi j) else ∅
theorem gB_sym (T : ℕ) (v lo hi glo ghi : ℕ → ℕ)
    (hs : ∀ j, j + 1 < T → lo (j+1) + hi (j+1) = v j + v (j+1) + 1 ∧
      (ghi (j+1) ≤ glo (j+1) ∨ glo (j+1) + ghi (j+1) = v j + v (j+1) + 1)) :
    ∀ j < T, ∀ x ∈ gB T lo hi glo ghi (j+1),
      x ≤ v j + v (j+1) ∧ v j + v (j+1) - x ∈ gB T lo hi glo ghi (j+1) := by
  intro j hj x hx
  by_cases h : j + 1 < T
  · simp only [gB, h, if_true, mem_sdiff, mem_Ico] at hx ⊢
    obtain ⟨h1, h2⟩ := hs j h
    omega
  · simp [gB, h] at hx
theorem gB_sub (T : ℕ) (lo hi glo ghi : ℕ → ℕ)
    (hn : ∀ j, j + 1 < T → lo j ≤ lo (j+1) ∧ hi (j+1) ≤ hi j ∧
      (ghi j ≤ glo j ∨ (glo (j+1) ≤ glo j ∧ ghi j ≤ ghi (j+1)))) :
    ∀ j < T, gB T lo hi glo ghi (j+1) ⊆ gB T lo hi glo ghi j := by
  intro j hj x hx
  by_cases h : j + 1 < T
  · simp only [gB, h, hj, if_true, mem_sdiff, mem_Ico] at hx ⊢
    have := hn j h; omega
  · simp [gB, h] at hx
theorem gB_end (T : ℕ) (lo hi glo ghi : ℕ → ℕ) : gB T lo hi glo ghi T = ∅ := by simp [gB]
theorem gap_chain (N T : ℕ) (hT : 0 < T) (C : Finset ℕ) (v lo hi glo ghi : ℕ → ℕ)
    (hs : ∀ j, j + 1 < T → lo (j+1) + hi (j+1) = v j + v (j+1) + 1 ∧
      (ghi (j+1) ≤ glo (j+1) ∨ glo (j+1) + ghi (j+1) = v j + v (j+1) + 1))
    (hv : ∀ i < T, v i ∈ C)
    (hstart : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ ∃ x ∈ Ico (lo 0) (hi 0) \ Ico (glo 0) (ghi 0), Nat.dist (v 0) x = δ) :
    ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨
        ∃ c ∈ C, ∃ y ∈ keptAt T v (gB T lo hi glo ghi) c, Nat.dist c y = δ := by
  refine chain_labels N T C v _ (gB_sym T v lo hi glo ghi hs) (gB_end T lo hi glo ghi) hv ?_
  intro δ h1 h2
  have h0 : gB T lo hi glo ghi 0 = Ico (lo 0) (hi 0) \ Ico (glo 0) (ghi 0) := by simp [gB, hT]
  rw [h0]; exact hstart δ h1 h2
theorem gB_kept_card (T : ℕ) (lo hi glo ghi : ℕ → ℕ)
    (hn : ∀ j, j + 1 < T → lo j ≤ lo (j+1) ∧ hi (j+1) ≤ hi j ∧
      (ghi j ≤ glo j ∨ (glo (j+1) ≤ glo j ∧ ghi j ≤ ghi (j+1)))) (j : ℕ) (hj : j < T) :
    (gB T lo hi glo ghi j \ gB T lo hi glo ghi (j+1)).card =
      (gB T lo hi glo ghi j).card - (gB T lo hi glo ghi (j+1)).card :=
  card_sdiff_of_subset (gB_sub T lo hi glo ghi hn j hj)
end D5

namespace D5
open Finset D4
private def step2 (s s' a : ℕ) : St → St
  | .one lo n =>
    if (a + s + s') % 2 = 0 then .one ((s' + 1 - (n - a)) / 2) (n - a)
    else if s' = s + 1 then .two (lo + 1) (lo + n - (n - a) / 2) ((n - a) / 2)
    else .two lo (lo + n - 1 - (n - a) / 2) ((n - a) / 2)
  | .two α β r =>
    if s' = s + 1 then .two (α + a / 2) (β + 1) (r - a / 2)
    else .two (α + a / 2 - 1) β (r - a / 2)
private def state2 (P a : ℕ → ℕ) (lo0 n0 : ℕ) : ℕ → St
  | 0 => .one lo0 n0
  | j + 1 => step2 (P j) (P (j+1)) (a j) (state2 P a lo0 n0 j)
private def Inv2 (T J : ℕ) (P a : ℕ → ℕ) (j : ℕ) : St → Prop
  | .one lo n => n = ∑ i ∈ Ico j T, a i ∧ 2 * lo + n = P j + 1 ∧ j ≤ J
  | .two α β r => 2 * r = ∑ i ∈ Ico j T, a i ∧ (r = 0 ∨ (α + β + r = P j + 1 ∧ α + r ≤ β)) ∧ J < j
section
variable (T J : ℕ) (P a : ℕ → ℕ)
  (hpre : ∀ j, j < J → j + 1 < T →
    Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0)
  (hsw : J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧ (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0))
  (hpost : ∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0))
  (hev : ∀ j, J ≤ j → j < T → a j % 2 = 0)
include hpre hsw hpost hev
theorem rest_even2 (j : ℕ) (hj : J ≤ j) : (∑ i ∈ Ico j T, a i) % 2 = 0 := by
  have : Even (∑ i ∈ Ico j T, a i) :=
    Finset.even_sum _ fun i hi => Nat.even_iff.2 (hev i (by simp at hi; omega) (by simp at hi; omega))
  exact Nat.even_iff.1 this
theorem inv2_step (j : ℕ) (hj : j + 1 < T) (s : St) (h : Inv2 T J P a j s) :
    Inv2 T J P a (j+1) (step2 (P j) (P (j+1)) (a j) s) ∧ (step2 (P j) (P (j+1)) (a j) s).set ⊆ s.set := by
  have hR : ∑ i ∈ Ico j T, a i = a j + ∑ i ∈ Ico (j+1) T, a i :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  cases s with
  | one lo n =>
    obtain ⟨h1, h2, h3⟩ := h
    rcases Nat.lt_or_ge j J with hjJ | hjJ
    · obtain ⟨hd, hp⟩ := hpre j hjJ hj
      unfold Nat.dist at hd
      rw [step2, if_pos hp]
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      intro x hx; simp only [St.set, mem_Ico] at hx ⊢; omega
    · have hJ : j = J := by omega
      subst hJ
      obtain ⟨hd, ha, ha2⟩ := hsw hj
      have hE := rest_even2 T j P a hpre hsw hpost hev (j+1) (by omega)
      unfold Nat.dist at hd
      have hp : (a j + P j + P (j+1)) % 2 ≠ 0 := by omega
      by_cases hup : P (j+1) = P j + 1
      · rw [step2, if_neg hp, if_pos hup]
        refine ⟨⟨by omega, ?_, by omega⟩, ?_⟩
        · by_cases hr : (n - a j) / 2 = 0
          · exact Or.inl hr
          · right; omega
        · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega
      · have hdn : P (j+1) + 1 = P j := by omega
        rw [step2, if_neg hp, if_neg hup]
        refine ⟨⟨by omega, ?_, by omega⟩, ?_⟩
        · by_cases hr : (n - a j) / 2 = 0
          · exact Or.inl hr
          · right; omega
        · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega
  | two α β r =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hd, ha2⟩ := hpost j h3 hj
    have ha := hev j (by omega) (by omega)
    unfold Nat.dist at hd
    by_cases hup : P (j+1) = P j + 1
    · rw [step2, if_pos hup]
      refine ⟨⟨by omega, ?_, by omega⟩, ?_⟩
      · by_cases hr : r - a j / 2 = 0
        · exact Or.inl hr
        · right; rcases h2 with h2 | h2 <;> omega
      · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega
    · have hdn : P (j+1) + 1 = P j := by omega
      rw [step2, if_neg hup]
      refine ⟨⟨by omega, ?_, by omega⟩, ?_⟩
      · by_cases hr : r - a j / 2 = 0
        · exact Or.inl hr
        · right; rcases h2 with h2 | h2 <;> omega
      · intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega
theorem inv2_all (lo0 n0 : ℕ) (h0 : n0 = ∑ i ∈ Ico 0 T, a i ∧ 2 * lo0 + n0 = P 0 + 1) :
    ∀ j < T, Inv2 T J P a j (state2 P a lo0 n0 j) ∧
      (j + 1 < T → (state2 P a lo0 n0 (j+1)).set ⊆ (state2 P a lo0 n0 j).set) := by
  intro j
  induction j with
  | zero =>
    intro hT
    have hI : Inv2 T J P a 0 (state2 P a lo0 n0 0) := ⟨h0.1, h0.2, Nat.zero_le _⟩
    exact ⟨hI, fun h1 => (inv2_step T J P a hpre hsw hpost hev 0 h1 _ hI).2⟩
  | succ j ih =>
    intro hT
    have hI := (inv2_step T J P a hpre hsw hpost hev j hT _ (ih (by omega)).1).1
    exact ⟨hI, fun h1 => (inv2_step T J P a hpre hsw hpost hev (j+1) h1 _ hI).2⟩
end
theorem sym_of_inv2 (T J : ℕ) (P a : ℕ → ℕ) (j : ℕ) (s : St) (h : Inv2 T J P a j s) :
    ∀ x ∈ s.set, x ≤ P j ∧ P j - x ∈ s.set := by
  cases s with
  | one lo n =>
    obtain ⟨-, h2, -⟩ := h
    intro x hx; simp only [St.set, mem_Ico] at hx ⊢; omega
  | two α β r =>
    obtain ⟨-, h2, -⟩ := h
    intro x hx; simp only [St.set, mem_Ico, mem_union] at hx ⊢; omega
theorem card_of_inv2 (T J : ℕ) (P a : ℕ → ℕ) (j : ℕ) (s : St) (h : Inv2 T J P a j s) :
    s.set.card = ∑ i ∈ Ico j T, a i := by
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
end D5

namespace D5
open Finset D4
private def eB (T : ℕ) (P a : ℕ → ℕ) (lo0 n0 : ℕ) (j : ℕ) : Finset ℕ :=
  if j < T then (state2 P a lo0 n0 j).set else ∅
section
variable (T J : ℕ) (P a v : ℕ → ℕ) (lo0 n0 : ℕ)
  (hpre : ∀ j, j < J → j + 1 < T →
    Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0)
  (hsw : J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧ (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0))
  (hpost : ∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0))
  (hev : ∀ j, J ≤ j → j < T → a j % 2 = 0)
  (h0 : n0 = ∑ i ∈ Ico 0 T, a i ∧ 2 * lo0 + n0 = P 0 + 1)
include hpre hsw hpost hev h0
theorem eB_sub : ∀ j < T, eB T P a lo0 n0 (j+1) ⊆ eB T P a lo0 n0 j := by
  intro j hj
  by_cases h : j + 1 < T
  · simp only [eB, h, hj, if_true]
    exact (inv2_all T J P a hpre hsw hpost hev lo0 n0 h0 j hj).2 h
  · simp [eB, h]
theorem eB_sym (hPv : ∀ j, j + 1 < T → P (j+1) = v j + v (j+1)) :
    ∀ j < T, ∀ x ∈ eB T P a lo0 n0 (j+1),
      x ≤ v j + v (j+1) ∧ v j + v (j+1) - x ∈ eB T P a lo0 n0 (j+1) := by
  intro j hj x hx
  by_cases h : j + 1 < T
  · simp only [eB, h, if_true] at hx ⊢
    rw [← hPv j h]
    exact sym_of_inv2 T J P a (j+1) _ (inv2_all T J P a hpre hsw hpost hev lo0 n0 h0 (j+1) h).1 x hx
  · simp [eB, h] at hx
theorem eB_card (j : ℕ) (hj : j < T) :
    (eB T P a lo0 n0 j \ eB T P a lo0 n0 (j+1)).card = a j := by
  rw [card_sdiff_of_subset (eB_sub T J P a lo0 n0 hpre hsw hpost hev h0 j hj)]
  have hR : ∑ i ∈ Ico j T, a i = a j + ∑ i ∈ Ico (j+1) T, a i :=
    Finset.sum_eq_sum_Ico_succ_bot hj _
  have c1 : (eB T P a lo0 n0 j).card = ∑ i ∈ Ico j T, a i := by
    simp only [eB, hj, if_true]
    exact card_of_inv2 T J P a j _ (inv2_all T J P a hpre hsw hpost hev lo0 n0 h0 j hj).1
  have c2 : (eB T P a lo0 n0 (j+1)).card = ∑ i ∈ Ico (j+1) T, a i := by
    by_cases h : j + 1 < T
    · simp only [eB, h, if_true]
      exact card_of_inv2 T J P a (j+1) _ (inv2_all T J P a hpre hsw hpost hev lo0 n0 h0 (j+1) h).1
    · have : j + 1 = T := by omega
      simp [eB, h, this]
  omega
theorem eB_zero (hT : 0 < T) : eB T P a lo0 n0 0 = Ico lo0 (lo0 + n0) := by
  simp [eB, hT, state2, St.set]
theorem engine_count (c : ℕ) :
    (keptAt T v (eB T P a lo0 n0) c).card = ∑ i ∈ (range T).filter (fun i => v i = c), a i := by
  rw [keptAt_card T v _ (eB_sub T J P a lo0 n0 hpre hsw hpost hev h0) c]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mem_filter, mem_range] at hi
  exact eB_card T J P a lo0 n0 hpre hsw hpost hev h0 i hi.1
theorem engine_kept_sub (c : ℕ) (hT : 0 < T) :
    keptAt T v (eB T P a lo0 n0) c ⊆ Ico lo0 (lo0 + n0) := by
  intro y hy
  simp only [keptAt, mem_biUnion, mem_filter, mem_range, mem_sdiff] at hy
  obtain ⟨i, ⟨hi, -⟩, hy, -⟩ := hy
  rw [← eB_zero T J P a lo0 n0 hpre hsw hpost hev h0 hT]
  exact antitone_of_step T _ (eB_sub T J P a lo0 n0 hpre hsw hpost hev h0) 0 i (Nat.zero_le _)
    (le_of_lt hi) hy
theorem engine_disjoint {c c' : ℕ} (hc : c ≠ c') :
    Disjoint (keptAt T v (eB T P a lo0 n0) c) (keptAt T v (eB T P a lo0 n0) c') :=
  keptAt_disjoint T v _ (eB_sub T J P a lo0 n0 hpre hsw hpost hev h0) hc
theorem engine_cover (N : ℕ) (hT : 0 < T) (C : Finset ℕ)
    (hPv : ∀ j, j + 1 < T → P (j+1) = v j + v (j+1)) (hv : ∀ i < T, v i ∈ C)
    (hstart : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ ∃ x ∈ Ico lo0 (lo0 + n0), Nat.dist (v 0) x = δ) :
    ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨
        ∃ c ∈ C, ∃ y ∈ keptAt T v (eB T P a lo0 n0) c, Nat.dist c y = δ := by
  refine chain_labels N T C v _ (eB_sym T J P a v lo0 n0 hpre hsw hpost hev h0 hPv) ?_ hv ?_
  · simp [eB]
  · rw [eB_zero T J P a lo0 n0 hpre hsw hpost hev h0 hT]; exact hstart
end
end D5

namespace D5
open Finset D4
private def Real (X Y : Multiset ℕ) : Prop :=
  ∃ (N : ℕ) (C S : Finset ℕ) (cnt : ℕ → ℕ) (K : ℕ → Finset ℕ),
    N = 1 + Multiset.card X + Multiset.card Y + X.sum + Y.sum ∧
    S ⊆ C ∧ S.val.map cnt = X ∧ (C \ S).val.map cnt = Y ∧
    (∀ c ∈ C, 0 < c ∧ c < N) ∧ (∀ c ∈ C, ∀ y ∈ K c, 0 < y ∧ y < N ∧ y ∉ C) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (K c) (K c')) ∧ (∀ c ∈ C, (K c).card = cnt c) ∧
    (∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C \ S, N - c = δ) ∨ (∃ c ∈ S, c = δ) ∨ ∃ c ∈ C, ∃ y ∈ K c, Nat.dist c y = δ)
private def fig5C (n k : ℕ) : Finset ℕ := Icc 1 (k+1) ∪ Icc (n-k+1) n
theorem fig5C_card (n k : ℕ) (hk : 2 * k + 1 ≤ n) : (fig5C n k).card = 2 * k + 1 := by
  unfold fig5C
  rw [card_union_of_disjoint (disjoint_left.2 fun x hx hy => by simp at hx hy; omega)]
  simp; omega
theorem engine_real (n k T J : ℕ) (P a v : ℕ → ℕ) (cnt : ℕ → ℕ) (S : Finset ℕ)
    (X Y : Multiset ℕ) (hk : 2 * k + 1 ≤ n) (hT : 0 < T)
    (hpre : ∀ j, j < J → j + 1 < T →
      Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0)
    (hsw : J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧ (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0))
    (hpost : ∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0))
    (hev : ∀ j, J ≤ j → j < T → a j % 2 = 0)
    (hP0 : P 0 = n + 2) (hPv : ∀ j, j + 1 < T → P (j+1) = v j + v (j+1))
    (hv : ∀ i < T, v i ∈ fig5C n k) (hv0 : v 0 = 1)
    (hsum : n - 2 * k - 1 = ∑ i ∈ Ico 0 T, a i)
    (hcnt : ∀ c ∈ fig5C n k, cnt c = ∑ i ∈ (range T).filter (fun i => v i = c), a i)
    (hSC : S ⊆ fig5C n k) (hpair : ∀ c ∈ S, n + 1 - c ∈ S)
    (hX : S.val.map cnt = X) (hY : (fig5C n k \ S).val.map cnt = Y) :
    Real X Y := by
  have h0 : n - 2 * k - 1 = ∑ i ∈ Ico 0 T, a i ∧ 2 * (k + 2) + (n - 2 * k - 1) = P 0 + 1 :=
    ⟨hsum, by omega⟩
  set K := keptAt T v (eB T P a (k+2) (n - 2 * k - 1)) with hKdef
  have hKsub : ∀ c, K c ⊆ Ico (k+2) (k + 2 + (n - 2 * k - 1)) := fun c =>
    engine_kept_sub T J P a v (k+2) (n - 2 * k - 1) hpre hsw hpost hev h0 c hT
  have hKcard : ∀ c, (K c).card = ∑ i ∈ (range T).filter (fun i => v i = c), a i := fun c =>
    engine_count T J P a v (k+2) (n - 2 * k - 1) hpre hsw hpost hev h0 c
  refine ⟨n + 1, fig5C n k, S, cnt, K, ?_, hSC, hX, hY, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hcardXY : Multiset.card X + Multiset.card Y = 2 * k + 1 := by
      rw [← hX, ← hY, Multiset.card_map, Multiset.card_map]
      change S.card + (fig5C n k \ S).card = _
      rw [card_sdiff_of_subset hSC]
      have := card_le_card hSC
      rw [fig5C_card n k hk] at this ⊢; omega
    have hsumXY : X.sum + Y.sum = ∑ c ∈ fig5C n k, cnt c := by
      rw [← hX, ← hY]
      change ∑ c ∈ S, cnt c + ∑ c ∈ fig5C n k \ S, cnt c = _
      rw [add_comm, sum_sdiff hSC]
    have hfib : ∑ c ∈ fig5C n k, cnt c = ∑ i ∈ range T, a i := by
      rw [sum_congr rfl hcnt]
      exact sum_fiberwise_of_maps_to (fun i hi => hv i (mem_range.1 hi)) a
    have hr : ∑ i ∈ range T, a i = ∑ i ∈ Ico 0 T, a i := by rw [range_eq_Ico]
    omega
  · intro c hc; simp only [fig5C, mem_union, mem_Icc] at hc; omega
  · intro c hc y hy
    have := hKsub c hy
    simp only [mem_Ico] at this
    simp only [fig5C, mem_union, mem_Icc]; omega
  · intro c _ c' _ hne
    exact engine_disjoint T J P a v (k+2) (n - 2 * k - 1) hpre hsw hpost hev h0 hne
  · intro c hc; rw [hKcard, hcnt c hc]
  · refine pair_move (n + 1) (fig5C n k) S K ?_ hSC (fun c hc => hpair c hc) ?_
    · intro c hc; simp only [fig5C, mem_union, mem_Icc] at hc; omega
    · refine engine_cover T J P a v (k+2) (n - 2 * k - 1) hpre hsw hpost hev h0 (n + 1) hT
        (fig5C n k) hPv hv ?_
      intro δ h1 h2
      rcases fig5_start n k hk δ h1 h2 with h | ⟨c, hc, hd⟩ | ⟨x, hx, hd⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨c, hc, hd⟩)
      · refine Or.inr (Or.inr ⟨x, ?_, by rw [hv0]; exact hd⟩)
        simp only [mem_Ico] at hx ⊢; omega
end D5

namespace D5
open Finset D4
theorem exists_match {V : Type} [DecidableEq V] (A : Finset V) (ℓ : V → ℕ) :
    ∀ (S : Finset ℕ) (cnt : ℕ → ℕ), A.val.map ℓ = S.val.map cnt →
    ∃ g : V → ℕ, (∀ u ∈ A, g u ∈ S ∧ cnt (g u) = ℓ u) ∧
      (∀ u ∈ A, ∀ u' ∈ A, g u = g u' → u = u') ∧ (∀ c ∈ S, ∃ u ∈ A, g u = c) := by
  induction A using Finset.induction_on with
  | empty =>
    intro S cnt h
    have : S = ∅ := by
      have h' : S.val.map cnt = 0 := by simpa using h.symm
      rw [Multiset.map_eq_zero] at h'
      exact Finset.val_eq_zero.1 h'
    subst this
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert u A hu ih =>
    intro S cnt h
    rw [Finset.insert_val_of_notMem hu, Multiset.map_cons] at h
    have hmem : ℓ u ∈ S.val.map cnt := by rw [← h]; exact Multiset.mem_cons_self _ _
    obtain ⟨c, hc, hcu⟩ := Multiset.mem_map.1 hmem
    replace hc : c ∈ S := hc
    have hS : S.val.map cnt = cnt c ::ₘ (S.erase c).val.map cnt := by
      conv_lhs => rw [← Finset.insert_erase hc]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase c S), Multiset.map_cons]
    rw [hS, hcu] at h
    obtain ⟨g, hg1, hg2, hg3⟩ := ih (S.erase c) cnt (Multiset.cons_inj_right _ |>.1 h)
    refine ⟨fun x => if x = u then c else g x, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp [hc, hcu]
      · have hxu : x ≠ u := fun e => hu (e ▸ hx)
        simp only [hxu, if_false]
        exact ⟨Finset.mem_of_mem_erase (hg1 x hx).1, (hg1 x hx).2⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · rfl
      · have hyu : y ≠ x := fun e => hu (e ▸ hy')
        simp only [hyu, if_true, if_false] at hxy
        exact absurd hxy.symm (Finset.ne_of_mem_erase (hg1 y hy').1)
      · have hxu : x ≠ y := fun e => hu (e ▸ hx')
        simp only [hxu, if_true, if_false] at hxy
        exact absurd hxy (Finset.ne_of_mem_erase (hg1 x hx').1)
      · have hxu : x ≠ u := fun e => hu (e ▸ hx')
        have hyu : y ≠ u := fun e => hu (e ▸ hy')
        simp only [hxu, hyu, if_false] at hxy
        exact hg2 x hx' y hy' hxy
    · intro d hd
      by_cases hdc : d = c
      · exact ⟨u, Finset.mem_insert_self _ _, by simp [hdc]⟩
      · obtain ⟨x, hx, hgx⟩ := hg3 d (Finset.mem_erase.2 ⟨hdc, hd⟩)
        have hxu : x ≠ u := fun e => hu (e ▸ hx)
        exact ⟨x, Finset.mem_insert_of_mem hx, by simp [hxu, hgx]⟩
theorem two_centre_real {V : Type} [Fintype V] [DecidableEq V] (Adj : V → V → Prop)
    (a b : V) (hab : a ≠ b) (hAdj : Adj a b) (Ca Cb : Finset V)
    (haC : a ∉ Ca ∧ a ∉ Cb) (hbC : b ∉ Ca ∧ b ∉ Cb) (hdis : Disjoint Ca Cb)
    (hCa : ∀ u ∈ Ca, Adj a u) (hCb : ∀ u ∈ Cb, Adj b u) (p : V → V)
    (hp : ∀ v, v ≠ a → v ≠ b → v ∉ Ca → v ∉ Cb → (p v ∈ Ca ∨ p v ∈ Cb) ∧ Adj (p v) v)
    (hreal : Real (Cb.val.map fun u =>
        (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card)
      (Ca.val.map fun u =>
        (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card)) :
    ∃ N : ℕ, N = 1 + Ca.card + Cb.card +
        (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb).card ∧
      ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ N) ∧
        ∀ δ, 1 ≤ δ → δ ≤ N → ∃ x y, Adj x y ∧ Nat.dist (f x) (f y) = δ := by
  classical
  set ℓ : V → ℕ := fun u =>
    (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card with hℓ
  obtain ⟨N, C, S, cnt, K, hN, hSC, hX, hY, hC, hK, hKd, hKc, hcov⟩ := hreal
  obtain ⟨gb, hgb1, hgb2, hgb3⟩ := exists_match Cb ℓ S cnt hX.symm
  obtain ⟨ga, hga1, hga2, hga3⟩ := exists_match Ca ℓ (C \ S) cnt hY.symm
  have hleaves : (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb).card =
      (Cb.val.map ℓ).sum + (Ca.val.map ℓ).sum := by
    change _ = ∑ u ∈ Cb, ℓ u + ∑ u ∈ Ca, ℓ u
    rw [← sum_union hdis.symm]
    rw [card_eq_sum_card_fiberwise (f := p) (t := Cb ∪ Ca)]
    · refine sum_congr rfl fun u _ => ?_
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, ℓ, and_assoc]
    · intro v hv
      rw [Finset.mem_coe, mem_filter] at hv
      obtain ⟨-, h1, h2, h3, h4⟩ := hv
      rcases (hp v h1 h2 h3 h4).1 with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ h
  refine ⟨N, ?_, ?_⟩
  · rw [hN, hleaves]
    simp only [Multiset.card_map, Finset.card_val]
    omega
  have hNpos : 0 < N := by omega
  let lab : V → ℕ := fun u => if u ∈ Cb then gb u else ga u
  have hlabCb : ∀ u ∈ Cb, lab u = gb u := fun u hu => by simp [lab, hu]
  have hlabCa : ∀ u ∈ Ca, lab u = ga u := fun u hu => by
    have : u ∉ Cb := disjoint_left.1 hdis hu
    simp [lab, this]
  refine two_centre Adj a b hab hAdj Ca Cb haC hbC hdis hCa hCb p hp N hNpos C S K lab ?_ ?_ ?_ hSC ?_ ?_
    hC hK hKd hcov
  · intro u hu
    rcases hu with hu | hu
    · rw [hlabCa u hu]; exact (mem_sdiff.1 (hga1 u hu).1).1
    · rw [hlabCb u hu]; exact hSC (hgb1 u hu).1
  · intro u v hu hv huv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hlabCa u hu, hlabCa v hv] at huv; exact hga2 u hu v hv huv
    · rw [hlabCa u hu, hlabCb v hv] at huv
      exact absurd (huv ▸ (hgb1 v hv).1) (mem_sdiff.1 (hga1 u hu).1).2
    · rw [hlabCb u hu, hlabCa v hv] at huv
      exact absurd (huv ▸ (hgb1 u hu).1) (mem_sdiff.1 (hga1 v hv).1).2
    · rw [hlabCb u hu, hlabCb v hv] at huv; exact hgb2 u hu v hv huv
  · intro c hc
    by_cases hcS : c ∈ S
    · obtain ⟨u, hu, hgu⟩ := hgb3 c hcS
      exact ⟨u, Or.inr hu, by rw [hlabCb u hu, hgu]⟩
    · obtain ⟨u, hu, hgu⟩ := hga3 c (mem_sdiff.2 ⟨hc, hcS⟩)
      exact ⟨u, Or.inl hu, by rw [hlabCa u hu, hgu]⟩
  · intro u hu
    rcases hu with hu | hu
    · rw [hlabCa u hu]
      exact ⟨fun h => absurd h (mem_sdiff.1 (hga1 u hu).1).2, fun h => absurd h (disjoint_left.1 hdis hu)⟩
    · rw [hlabCb u hu]; exact ⟨fun _ => hu, fun _ => (hgb1 u hu).1⟩
  · intro u hu
    rcases hu with hu | hu
    · rw [hlabCa u hu, hKc _ (mem_sdiff.1 (hga1 u hu).1).1, (hga1 u hu).2]
    · rw [hlabCb u hu, hKc _ (hSC (hgb1 u hu).1), (hgb1 u hu).2]
end D5

namespace D5
open Finset D4
private def stdv (n j : ℕ) : ℕ := if j % 2 = 0 then j / 2 + 1 else n - j / 2
theorem stdv_mem (n k j : ℕ) (hk : 2 * k + 1 ≤ n) (hj : j < 2 * k + 1) : stdv n j ∈ fig5C n k := by
  unfold stdv fig5C; split_ifs <;> simp only [mem_union, mem_Icc] <;> omega
theorem stdv_inj (n k i j : ℕ) (hk : 2 * k + 1 ≤ n) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1)
    (h : stdv n i = stdv n j) : i = j := by
  unfold stdv at h; split_ifs at h <;> omega
theorem stdv_surj (n k c : ℕ) (hk : 2 * k + 1 ≤ n) (hc : c ∈ fig5C n k) :
    ∃ j < 2 * k + 1, stdv n j = c := by
  simp only [fig5C, mem_union, mem_Icc] at hc
  rcases hc with hc | hc
  · exact ⟨2 * (c - 1), by omega, by unfold stdv; split_ifs <;> omega⟩
  · exact ⟨2 * (n - c) + 1, by omega, by unfold stdv; split_ifs <;> omega⟩
private def stdP (n j : ℕ) : ℕ := if j = 0 then n + 2 else stdv n (j - 1) + stdv n j
theorem stdP_eq (n k j : ℕ) (hk : 2 * k + 1 ≤ n) (hj : j < 2 * k + 1) :
    stdP n j = if j % 2 = 0 then n + 2 else n + 1 := by
  unfold stdP stdv; split_ifs <;> omega
theorem stdP_dist (n k j : ℕ) (hk : 2 * k + 1 ≤ n) (hj : j + 1 < 2 * k + 1) :
    Nat.dist (stdP n j) (stdP n (j+1)) = 1 ∧ (stdP n j + stdP n (j+1)) % 2 = 1 := by
  rw [stdP_eq n k j hk (by omega), stdP_eq n k (j+1) hk hj]
  unfold Nat.dist; split_ifs <;> omega
theorem sum_getD (L : List ℕ) : ∑ i ∈ range L.length, L.getD i 0 = L.sum := by
  rw [Finset.sum_range]
  have : ∀ i : Fin L.length, L.getD i 0 = L[i.1] := fun i => by
    rw [List.getD_eq_getElem _ _ i.2]
  simp only [this]
  exact Fin.sum_univ_getElem L
theorem std_real (n k J : ℕ) (L : List ℕ) (I : Finset ℕ) (hk : 2 * k + 1 ≤ n)
    (hlen : L.length = 2 * k + 1) (hsum : n - 2 * k - 1 = L.sum)
    (hodd : ∀ j < J, j < 2 * k + 1 → L.getD j 0 % 2 = 1)
    (hevn : ∀ j, J ≤ j → j < 2 * k + 1 → L.getD j 0 % 2 = 0)
    (hpos : ∀ j, J ≤ j → j + 1 < 2 * k + 1 →
      2 ≤ L.getD j 0 ∨ ∑ i ∈ Ico (j+1) (2 * k + 1), L.getD i 0 = 0)
    (hI : I ⊆ range (2 * k)) (hIp : ∀ j ∈ I, (if j % 2 = 0 then j + 1 else j - 1) ∈ I) :
    Real (I.val.map fun j => L.getD j 0)
      ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0) := by
  classical
  let a : ℕ → ℕ := fun j => L.getD j 0
  let inv : ℕ → ℕ := fun c => if c ≤ k + 1 then 2 * (c - 1) else 2 * (n - c) + 1
  have hinv : ∀ j < 2 * k + 1, inv (stdv n j) = j := by
    intro j hj; simp only [inv, stdv]; split_ifs <;> omega
  let cnt : ℕ → ℕ := fun c => a (inv c)
  have hinjI : ∀ s ⊆ range (2 * k + 1), Set.InjOn (stdv n) (s : Set ℕ) := by
    intro s hs i hi j hj h
    exact stdv_inj n k i j hk (mem_range.1 (hs hi)) (mem_range.1 (hs hj)) h
  have hmap : ∀ s ⊆ range (2 * k + 1), (s.image (stdv n)).val.map cnt = s.val.map a := by
    intro s hs
    rw [Finset.image_val_of_injOn (hinjI s hs), Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj => ?_
    simp only [Function.comp, cnt, hinv j (mem_range.1 (hs hj))]
  have hIT : I ⊆ range (2 * k + 1) := fun j hj => by
    have := mem_range.1 (hI hj); exact mem_range.2 (by omega)
  refine engine_real n k (2 * k + 1) J (stdP n) a (stdv n) cnt (I.image (stdv n)) _ _ hk (by omega)
    ?_ ?_ ?_ ?_ (by simp [stdP]) (fun j hj => by simp [stdP]) (fun i hi => stdv_mem n k i hk hi)
    (by simp [stdv]) ?_ ?_ ?_ ?_ (hmap I hIT) ?_
  · intro j hjJ hj
    obtain ⟨hd, hp⟩ := stdP_dist n k j hk hj
    have := hodd j hjJ (by omega)
    exact ⟨by rw [hd]; simp only [a]; omega, by simp only [a]; omega⟩
  · intro hJ
    obtain ⟨hd, -⟩ := stdP_dist n k J hk hJ
    exact ⟨hd, hevn J le_rfl (by omega), hpos J le_rfl hJ⟩
  · intro j hjJ hj
    exact ⟨(stdP_dist n k j hk hj).1, hpos j (by omega) hj⟩
  · intro j hjJ hj; exact hevn j hjJ hj
  · have h1 := sum_getD L
    rw [hlen] at h1
    rw [← range_eq_Ico, hsum, ← h1]
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := stdv_surj n k c hk hc
    have : (range (2 * k + 1)).filter (fun i => stdv n i = stdv n j) = {j} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, h⟩; exact stdv_inj n k i j hk hi hj h
      · rintro rfl; exact ⟨hj, rfl⟩
    rw [this, sum_singleton]
    simp only [cnt, hinv j hj]
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    exact stdv_mem n k j hk (mem_range.1 (hIT hj))
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    have hjr := mem_range.1 (hI hj)
    refine mem_image.2 ⟨_, hIp j hj, ?_⟩
    unfold stdv; split_ifs <;> omega
  · have : fig5C n k \ I.image (stdv n) = (range (2 * k + 1) \ I).image (stdv n) := by
      ext c
      simp only [mem_sdiff, mem_image, mem_range]
      constructor
      · rintro ⟨hc, hcI⟩
        obtain ⟨j, hj, rfl⟩ := stdv_surj n k c hk hc
        exact ⟨j, ⟨hj, fun hjI => hcI ⟨j, hjI, rfl⟩⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hjI⟩, rfl⟩
        refine ⟨stdv_mem n k j hk hj, ?_⟩
        rintro ⟨i, hi, hij⟩
        exact hjI (stdv_inj n k i j hk (mem_range.1 (hIT hi)) hj hij ▸ hi)
    rw [this]; exact hmap _ sdiff_subset
end D5

namespace D5
open Finset D4
private def segL : List (Bool × List ℕ) → List ℕ
  | [] => []
  | s :: rest => s.2 ++ segL rest
private def segM : List (Bool × List ℕ) → List ℕ
  | [] => []
  | s :: rest => (if s.1 then s.2 else []) ++ segM rest
private def segU : List (Bool × List ℕ) → List ℕ
  | [] => []
  | s :: rest => (if s.1 then [] else s.2) ++ segU rest
private def segI (flag : Bool) : ℕ → List (Bool × List ℕ) → Finset ℕ
  | _, [] => ∅
  | off, s :: rest => (if s.1 = flag then Ico off (off + s.2.length) else ∅) ∪ segI flag (off + s.2.length) rest
theorem ico_map_getD (pre l post : List ℕ) :
    (Ico pre.length (pre.length + l.length)).val.map (fun i => (pre ++ l ++ post).getD i 0) = ↑l := by
  induction l generalizing pre with
  | nil => simp
  | cons x l ih =>
    have h1 : Ico pre.length (pre.length + (x :: l).length) =
        insert pre.length (Ico (pre ++ [x]).length ((pre ++ [x]).length + l.length)) := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ext i; simp only [mem_Ico, mem_insert]; omega
    rw [h1, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]
    have h2 := ih (pre ++ [x])
    simp only [List.append_assoc, List.singleton_append] at h2
    simp only [List.append_assoc, List.cons_append] at h2 ⊢
    rw [h2]
    simp [List.getD_append_right]
theorem segI_sub (flag : Bool) : ∀ (segs : List (Bool × List ℕ)) (off : ℕ),
    segI flag off segs ⊆ Ico off (off + (segL segs).length) := by
  intro segs
  induction segs with
  | nil => intro off; simp [segI]
  | cons s rest ih =>
    intro off i hi
    simp only [segI, mem_union] at hi
    simp only [segL, List.length_append, mem_Ico]
    rcases hi with hi | hi
    · split_ifs at hi
      · simp only [mem_Ico] at hi; omega
      · simp at hi
    · have := ih _ hi; simp only [mem_Ico] at this; omega
theorem segI_map (flag : Bool) : ∀ (segs : List (Bool × List ℕ)) (pre : List ℕ),
    (segI flag pre.length segs).val.map (fun i => (pre ++ segL segs).getD i 0) =
      ↑(if flag then segM segs else segU segs) := by
  intro segs
  induction segs with
  | nil => intro pre; cases flag <;> simp [segI, segM, segU]
  | cons s rest ih =>
    intro pre
    have hdis : Disjoint (if s.1 = flag then Ico pre.length (pre.length + s.2.length) else ∅)
        (segI flag (pre.length + s.2.length) rest) := by
      refine disjoint_left.2 fun i hi hj => ?_
      have := segI_sub flag rest _ hj
      split_ifs at hi
      · simp only [mem_Ico] at hi this; omega
      · simp at hi
    simp only [segI]
    rw [← Finset.disjUnion_eq_union _ _ hdis]
    change Multiset.map _ (_ + _) = _
    rw [Multiset.map_add]
    have h2 := ih (pre ++ s.2)
    simp only [List.length_append] at h2
    have e : pre ++ segL (s :: rest) = pre ++ s.2 ++ segL rest := by simp [segL]
    rw [e, h2]
    have h3 : (if s.1 = flag then Ico pre.length (pre.length + s.2.length) else ∅).val.map
        (fun i => (pre ++ s.2 ++ segL rest).getD i 0) = if s.1 = flag then ↑s.2 else 0 := by
      split_ifs
      · exact ico_map_getD pre s.2 (segL rest)
      · simp
    rw [h3]
    cases flag <;> cases h : s.1 <;> simp [segM, segU, h, Multiset.coe_add]
theorem segI_union : ∀ (segs : List (Bool × List ℕ)) (off : ℕ),
    segI true off segs ∪ segI false off segs = Ico off (off + (segL segs).length) := by
  intro segs
  induction segs with
  | nil => intro off; simp [segI, segL]
  | cons s rest ih =>
    intro off
    have hr := ih (off + s.2.length)
    ext i
    simp only [segI, segL, List.length_append, mem_union]
    constructor
    · rintro ((h | h) | (h | h))
      · split_ifs at h
        · simp only [mem_Ico] at h ⊢; omega
        · simp at h
      · have := segI_sub true rest _ h; simp only [mem_Ico] at this ⊢; omega
      · split_ifs at h
        · simp only [mem_Ico] at h ⊢; omega
        · simp at h
      · have := segI_sub false rest _ h; simp only [mem_Ico] at this ⊢; omega
    · intro h
      simp only [mem_Ico] at h
      by_cases hi : i < off + s.2.length
      · cases hs : s.1
        · right; left; simp [hs, mem_Ico]; omega
        · left; left; simp [hs, mem_Ico]; omega
      · have : i ∈ segI true (off + s.2.length) rest ∪ segI false (off + s.2.length) rest := by
          rw [hr]; simp only [mem_Ico]; omega
        rcases mem_union.1 this with h' | h'
        · left; right; exact h'
        · right; right; exact h'
theorem segI_disj : ∀ (segs : List (Bool × List ℕ)) (off : ℕ),
    Disjoint (segI true off segs) (segI false off segs) := by
  intro segs
  induction segs with
  | nil => intro off; simp [segI]
  | cons s rest ih =>
    intro off
    refine disjoint_left.2 fun i h1 h2 => ?_
    simp only [segI, mem_union] at h1 h2
    have s1 : ∀ x, x ∈ segI true (off + s.2.length) rest → x ∈ Ico (off + s.2.length)
        (off + s.2.length + (segL rest).length) := fun x h => segI_sub true rest _ h
    have s2 : ∀ x, x ∈ segI false (off + s.2.length) rest → x ∈ Ico (off + s.2.length)
        (off + s.2.length + (segL rest).length) := fun x h => segI_sub false rest _ h
    cases hs : s.1 <;> simp only [hs, if_true, if_false, Bool.false_eq_true, reduceCtorEq,
      Finset.notMem_empty, false_or, or_false] at h1 h2
    · rcases h2 with h2 | h2
      · have := s1 i h1; simp only [mem_Ico] at h2 this; omega
      · exact disjoint_left.1 (ih _) h1 h2
    · rcases h1 with h1 | h1
      · have := s2 i h2; simp only [mem_Ico] at h1 this; omega
      · exact disjoint_left.1 (ih _) h1 h2
theorem segI_pair : ∀ (segs : List (Bool × List ℕ)) (off : ℕ), off % 2 = 0 →
    (∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0) →
    (∀ s ∈ segs.dropLast, s.2.length % 2 = 0) →
    ∀ j ∈ segI true off segs, (if j % 2 = 0 then j + 1 else j - 1) ∈ segI true off segs := by
  intro segs
  induction segs with
  | nil => intro off _ _ _ j hj; simp [segI] at hj
  | cons s rest ih =>
    intro off hoff hfl hdl j hj
    simp only [segI, mem_union] at hj ⊢
    rcases hj with hj | hj
    · left
      split_ifs at hj ⊢ with h1 h2
      · have := hfl s (List.mem_cons_self) h1
        simp only [mem_Ico] at hj ⊢; omega
      · have := hfl s (List.mem_cons_self) h1
        simp only [mem_Ico] at hj ⊢; omega
      · simp at hj
      · simp at hj
    · right
      rcases rest with _ | ⟨t, rest'⟩
      · simp [segI] at hj
      · have hs : s.2.length % 2 = 0 := hdl s (by simp)
        refine ih _ (by omega) (fun x hx => hfl x (List.mem_cons_of_mem _ hx)) ?_ j hj
        intro x hx
        exact hdl x (by simp only [List.dropLast_cons₂]; exact List.mem_cons_of_mem _ hx)
end D5
namespace D5
open Finset D4
theorem segL_ne (segs : List (Bool × List ℕ)) (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ [])
    (hne : segs ≠ []) : 1 ≤ (segL segs).length := by
  induction segs with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    rcases rest with _ | ⟨t, rest'⟩
    · have := (hlast s (by simp)).2
      simp only [segL, List.append_nil]
      exact List.length_pos_iff.2 this
    · have h := ih (by simpa using hlast) (by simp)
      simp only [segL, List.length_append] at h ⊢; omega
theorem segI_lt : ∀ (segs : List (Bool × List ℕ)) (off : ℕ),
    (∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) →
    ∀ j ∈ segI true off segs, j + 1 < off + (segL segs).length := by
  intro segs
  induction segs with
  | nil => intro off _ j hj; simp [segI] at hj
  | cons s rest ih =>
    intro off hlast j hj
    rcases rest with _ | ⟨t, rest'⟩
    · have := (hlast s (by simp)).1
      simp [segI, this] at hj
    · have hl' : ∀ x ∈ (t :: rest').getLast?, x.1 = false ∧ x.2 ≠ [] := by simpa using hlast
      have hne := segL_ne (t :: rest') hl' (by simp)
      rw [segI.eq_2, mem_union] at hj
      have e : (segL (s :: t :: rest')).length = s.2.length + (segL (t :: rest')).length := by
        rw [segL.eq_2, List.length_append]
      rw [e]
      rcases hj with hj | hj
      · split_ifs at hj
        · simp only [mem_Ico] at hj; omega
        · simp at hj
      · have := ih _ hl' j hj
        omega
theorem seg_std_real (n k : ℕ) (segs : List (Bool × List ℕ)) (Lo Le : List ℕ)
    (hk : 2 * k + 1 ≤ n) (hL : segL segs = Lo ++ Le)
    (hlen : (segL segs).length = 2 * k + 1) (hsum : n - 2 * k - 1 = (segL segs).sum)
    (ho : ∀ x ∈ Lo, x % 2 = 1) (he : ∀ x ∈ Le, x % 2 = 0)
    (hpos : ∀ j, Lo.length ≤ j → j + 1 < 2 * k + 1 →
      2 ≤ (segL segs).getD j 0 ∨ ∑ i ∈ Ico (j+1) (2 * k + 1), (segL segs).getD i 0 = 0)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) :
    Real ↑(segM segs) ↑(segU segs) := by
  classical
  set L := segL segs with hLdef
  have hun := segI_union segs 0
  have hdj := segI_disj segs 0
  simp only [zero_add] at hun
  rw [← hLdef, hlen] at hun
  have hIsub : segI true 0 segs ⊆ range (2 * k) := by
    intro j hj
    have := segI_lt segs 0 hlast j hj
    rw [← hLdef, hlen] at this
    exact mem_range.2 (by omega)
  have hcomp : range (2 * k + 1) \ segI true 0 segs = segI false 0 segs := by
    rw [range_eq_Ico, ← hun]
    ext i; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h; exact ⟨Or.inr h, fun h' => disjoint_left.1 hdj h' h⟩
  have hM := segI_map true segs []
  have hU := segI_map false segs []
  simp only [List.length_nil, List.nil_append, if_true, Bool.false_eq_true, if_false] at hM hU
  rw [← hM, ← hU, ← hcomp]
  refine std_real n k Lo.length L (segI true 0 segs) hk hlen hsum ?_ ?_ hpos hIsub
    (segI_pair segs 0 rfl hfl hdl)
  · intro j hj _
    rw [hL, List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ hj]
    exact ho _ (List.getElem_mem _)
  · intro j hj hjT
    rw [hL, List.getD_append_right _ _ _ _ hj]
    have hl : j - Lo.length < Le.length := by
      have := congrArg List.length hL; simp at this; omega
    rw [List.getD_eq_getElem _ _ hl]
    exact he _ (List.getElem_mem _)
end D5

namespace D5
open Finset D4
theorem segL_perm : ∀ segs : List (Bool × List ℕ), (segL segs).Perm (segM segs ++ segU segs) := by
  intro segs
  induction segs with
  | nil => simp [segL, segM, segU]
  | cons s rest ih =>
    simp only [segL, segM, segU]
    cases s.1
    · simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact (ih.append_left s.2).trans (List.perm_append_comm_assoc s.2 (segM rest) (segU rest))
    · simp only [if_true, List.nil_append, List.append_assoc]
      exact ih.append_left s.2
theorem segL_coe (segs : List (Bool × List ℕ)) :
    (↑(segL segs) : Multiset ℕ) = ↑(segM segs) + ↑(segU segs) := by
  rw [Multiset.coe_add, Multiset.coe_eq_coe]; exact segL_perm segs
theorem coe_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : (↑l1 : Multiset ℕ) = ↑l2 :=
  Multiset.coe_eq_coe.2 h
theorem seg_real (X Y : Multiset ℕ) (segs : List (Bool × List ℕ)) (Lo Le : List ℕ)
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 1)
    (hL : segL segs = Lo ++ Le) (ho : ∀ x ∈ Lo, x % 2 = 1) (he : ∀ x ∈ Le, x % 2 = 0 ∧ 2 ≤ x)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  have hc := segL_coe segs
  rw [hM, hU] at hc
  set k := (Multiset.card X + Multiset.card Y) / 2
  set n := 2 * k + 1 + X.sum + Y.sum
  have hlen : (segL segs).length = 2 * k + 1 := by
    have := congrArg Multiset.card hc
    simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hsum : n - 2 * k - 1 = (segL segs).sum := by
    have := congrArg Multiset.sum hc
    simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  rw [← hM, ← hU]
  refine seg_std_real n k segs Lo Le (by omega) hL hlen hsum ho (fun x hx => (he x hx).1) ?_ hfl hdl hlast
  intro j hj hjT
  left
  rw [hL, List.getD_append_right _ _ _ _ hj]
  have hl : j - Lo.length < Le.length := by
    have := congrArg List.length hL; simp at this; omega
  rw [List.getD_eq_getElem _ _ hl]
  exact (he _ (List.getElem_mem _)).2
private def oddPart (X : Multiset ℕ) : Multiset ℕ := X.filter (fun x => x % 2 = 1)
private def evenPart (X : Multiset ℕ) : Multiset ℕ := X.filter (fun x => ¬ x % 2 = 1)
theorem odd_even_add (X : Multiset ℕ) : oddPart X + evenPart X = X := Multiset.filter_add_not _ X
theorem mem_oddPart {X : Multiset ℕ} {x : ℕ} (h : x ∈ (oddPart X).toList) : x % 2 = 1 := by
  rw [Multiset.mem_toList, oddPart, Multiset.mem_filter] at h; exact h.2
theorem mem_evenPart {X : Multiset ℕ} (hX : ∀ x ∈ X, 0 < x) {x : ℕ} (h : x ∈ (evenPart X).toList) :
    x % 2 = 0 ∧ 2 ≤ x := by
  rw [Multiset.mem_toList, evenPart, Multiset.mem_filter] at h
  have := hX x h.1; omega
theorem coe_toList_add (A B : Multiset ℕ) : (↑(A.toList ++ B.toList) : Multiset ℕ) = A + B := by
  rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]
theorem sorted_real (X Y : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hXc : Multiset.card X % 2 = 0) (hYc : Multiset.card Y % 2 = 1)
    (hcase : (Multiset.card (oddPart X) % 2 = 1 ∧ Multiset.card (oddPart Y) % 2 = 0) ∨
      (Multiset.card (oddPart X) % 2 = 0 ∧ Multiset.card (oddPart Y) % 2 = 0) ∨
      (Multiset.card (oddPart X) % 2 = 0 ∧ Multiset.card (oddPart Y) % 2 = 1 ∧
        2 ≤ Multiset.card (evenPart Y))) :
    Real X Y := by
  have cX := congrArg Multiset.card (odd_even_add X)
  have cY := congrArg Multiset.card (odd_even_add Y)
  simp only [Multiset.card_add] at cX cY
  set Xo := (oddPart X).toList with hXo
  set Xe := (evenPart X).toList with hXe
  set Yo := (oddPart Y).toList with hYo
  set Ye := (evenPart Y).toList with hYe
  have lXo : Xo.length = Multiset.card (oddPart X) := Multiset.length_toList _
  have lXe : Xe.length = Multiset.card (evenPart X) := Multiset.length_toList _
  have lYo : Yo.length = Multiset.card (oddPart Y) := Multiset.length_toList _
  have lYe : Ye.length = Multiset.card (evenPart Y) := Multiset.length_toList _
  have mXo : ∀ x ∈ Xo, x % 2 = 1 := fun x h => mem_oddPart h
  have mYo : ∀ x ∈ Yo, x % 2 = 1 := fun x h => mem_oddPart h
  have mXe : ∀ x ∈ Xe, x % 2 = 0 ∧ 2 ≤ x := fun x h => mem_evenPart hX h
  have mYe : ∀ x ∈ Ye, x % 2 = 0 ∧ 2 ≤ x := fun x h => mem_evenPart hY h
  have eX : (↑(Xo ++ Xe) : Multiset ℕ) = X := by rw [coe_toList_add, odd_even_add]
  have eY : (↑(Yo ++ Ye) : Multiset ℕ) = Y := by rw [coe_toList_add, odd_even_add]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  ·
    obtain ⟨xo, Xo', hxo⟩ := List.exists_cons_of_ne_nil (show Xo ≠ [] by
      intro h; rw [h] at lXo; simp at lXo; omega)
    obtain ⟨xe, Xe', hxe⟩ := List.exists_cons_of_ne_nil (show Xe ≠ [] by
      intro h; rw [h] at lXe; simp at lXe; omega)
    have l1 : Xo'.length + 1 = Multiset.card (oddPart X) := by rw [← lXo, hxo]; simp
    have l2 : Xe'.length + 1 = Multiset.card (evenPart X) := by rw [← lXe, hxe]; simp
    have hYe' : Ye ≠ [] := by intro h; rw [h] at lYe; simp at lYe; omega
    refine seg_real X Y [(true, Xo'), (false, Yo), (true, [xo, xe]), (true, Xe'), (false, Ye)]
      (Xo' ++ Yo ++ [xo]) (xe :: (Xe' ++ Ye)) ?_ ?_ (by omega) (by simp [segL]) ?_ ?_ ?_ ?_ ?_
    · rw [← eX, hxo, hxe]; simp only [segM, if_true, Bool.false_eq_true, if_false, List.nil_append,
        List.append_nil]
      apply coe_perm
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.singleton_append]
      exact List.perm_middle
    · rw [← eY]; simp [segU]
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · exact mXo x (by rw [hxo]; exact List.mem_cons_of_mem _ hx)
      · exact mYo x hx
      · subst hx; exact mXo _ (by rw [hxo]; exact List.mem_cons_self)
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · subst hx; exact mXe _ (by rw [hxe]; exact List.mem_cons_self)
      · exact mXe x (by rw [hxe]; exact List.mem_cons_of_mem _ hx)
      · exact mYe x hx
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
    · intro s hs; simp at hs; subst hs; exact ⟨rfl, hYe'⟩
  ·
    have hYe' : Ye ≠ [] := by intro h; rw [h] at lYe; simp at lYe; omega
    refine seg_real X Y [(true, Xo), (false, Yo), (true, Xe), (false, Ye)]
      (Xo ++ Yo) (Xe ++ Ye) ?_ ?_ (by omega) (by simp [segL]) ?_ ?_ ?_ ?_ ?_
    · rw [← eX]; simp [segM]
    · rw [← eY]; simp [segU]
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact mXo x hx
      · exact mYo x hx
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact mXe x hx
      · exact mYe x hx
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp only at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp only <;> omega
    · intro s hs; simp at hs; subst hs; exact ⟨rfl, hYe'⟩
  ·
    obtain ⟨yo, Yo', hyo⟩ := List.exists_cons_of_ne_nil (show Yo ≠ [] by
      intro h; rw [h] at lYo; simp at lYo; omega)
    obtain ⟨ye, Ye', hye⟩ := List.exists_cons_of_ne_nil (show Ye ≠ [] by
      intro h; rw [h] at lYe; simp at lYe; omega)
    have l1 : Yo'.length + 1 = Multiset.card (oddPart Y) := by rw [← lYo, hyo]; simp
    have l2 : Ye'.length + 1 = Multiset.card (evenPart Y) := by rw [← lYe, hye]; simp
    have hYe' : Ye' ≠ [] := by intro h; rw [h] at l2; simp at l2; omega
    refine seg_real X Y [(true, Xo), (false, Yo'), (false, [yo, ye]), (true, Xe), (false, Ye')]
      (Xo ++ Yo' ++ [yo]) (ye :: (Xe ++ Ye')) ?_ ?_ (by omega) (by simp [segL]) ?_ ?_ ?_ ?_ ?_
    · rw [← eX]; simp [segM]
    · rw [← eY, hyo, hye]; simp only [segU, if_true, Bool.false_eq_true, if_false, List.nil_append,
        List.append_nil]
      apply coe_perm
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.singleton_append]
      exact List.perm_middle
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · exact mXo x hx
      · exact mYo x (by rw [hyo]; exact List.mem_cons_of_mem _ hx)
      · subst hx; exact mYo _ (by rw [hyo]; exact List.mem_cons_self)
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · subst hx; exact mYe _ (by rw [hye]; exact List.mem_cons_self)
      · exact mXe x hx
      · exact mYe x (by rw [hye]; exact List.mem_cons_of_mem _ hx)
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
    · intro s hs; simp at hs; subst hs; exact ⟨rfl, hYe'⟩
end D5

namespace D5
open Finset D4
theorem recipe_real (n k J T : ℕ) (σ a P : ℕ → ℕ) (L : List ℕ) (I : Finset ℕ)
    (hk : 2 * k + 1 ≤ n) (hlen : L.length = 2 * k + 1) (hsum : n - 2 * k - 1 = L.sum) (hT : 0 < T)
    (hpre : ∀ j, j < J → j + 1 < T →
      Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0)
    (hsw : J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧
      (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0))
    (hpost : ∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0))
    (hev : ∀ j, J ≤ j → j < T → a j % 2 = 0)
    (hP0 : P 0 = n + 2) (hPv : ∀ j, j + 1 < T → P (j+1) = stdv n (σ j) + stdv n (σ (j+1)))
    (hσ : ∀ j < T, σ j < 2 * k + 1) (hσ0 : σ 0 = 0)
    (hcnt : ∀ i < 2 * k + 1, ∑ j ∈ (range T).filter (fun j => σ j = i), a j = L.getD i 0)
    (hI : I ⊆ range (2 * k)) (hIp : ∀ j ∈ I, (if j % 2 = 0 then j + 1 else j - 1) ∈ I) :
    Real (I.val.map fun j => L.getD j 0)
      ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0) := by
  classical
  let inv : ℕ → ℕ := fun c => if c ≤ k + 1 then 2 * (c - 1) else 2 * (n - c) + 1
  have hinv : ∀ j < 2 * k + 1, inv (stdv n j) = j := by
    intro j hj; simp only [inv, stdv]; split_ifs <;> omega
  let cnt : ℕ → ℕ := fun c => L.getD (inv c) 0
  have hinjI : ∀ s ⊆ range (2 * k + 1), Set.InjOn (stdv n) (s : Set ℕ) := by
    intro s hs i hi j hj h
    exact stdv_inj n k i j hk (mem_range.1 (hs hi)) (mem_range.1 (hs hj)) h
  have hmap : ∀ s ⊆ range (2 * k + 1), (s.image (stdv n)).val.map cnt = s.val.map fun j => L.getD j 0 := by
    intro s hs
    rw [Finset.image_val_of_injOn (hinjI s hs), Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj => ?_
    simp only [Function.comp, cnt, hinv j (mem_range.1 (hs hj))]
  have hIT : I ⊆ range (2 * k + 1) := fun j hj => by
    have := mem_range.1 (hI hj); exact mem_range.2 (by omega)
  refine engine_real n k T J P a (fun j => stdv n (σ j)) cnt (I.image (stdv n)) _ _ hk hT
    hpre hsw hpost hev hP0 hPv (fun i hi => stdv_mem n k _ hk (hσ i hi))
    (by simp [hσ0, stdv]) ?_ ?_ ?_ ?_ (hmap I hIT) ?_
  ·
    have : ∑ i ∈ Ico 0 T, a i = ∑ i ∈ range (2 * k + 1), L.getD i 0 := by
      rw [← range_eq_Ico, ← sum_fiberwise_of_maps_to (g := σ) (t := range (2 * k + 1))
        (fun j hj => mem_range.2 (hσ j (mem_range.1 hj)))]
      exact sum_congr rfl fun i hi => hcnt i (mem_range.1 hi)
    rw [this, ← hlen, sum_getD, hsum]
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := stdv_surj n k c hk hc
    simp only [cnt, hinv i hi]
    rw [← hcnt i hi]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_range]
    constructor <;> rintro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩
    · first
        | exact stdv_inj n k _ _ hk (hσ j hj) hi (by simpa using h)
        | simp [h]
    · first
        | exact stdv_inj n k _ _ hk (hσ j hj) hi (by simpa using h)
        | simp [h]
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    exact stdv_mem n k j hk (mem_range.1 (hIT hj))
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    have hjr := mem_range.1 (hI hj)
    refine mem_image.2 ⟨_, hIp j hj, ?_⟩
    unfold stdv; split_ifs <;> omega
  · have : fig5C n k \ I.image (stdv n) = (range (2 * k + 1) \ I).image (stdv n) := by
      ext c
      simp only [mem_sdiff, mem_image, mem_range]
      constructor
      · rintro ⟨hc, hcI⟩
        obtain ⟨j, hj, rfl⟩ := stdv_surj n k c hk hc
        exact ⟨j, ⟨hj, fun hjI => hcI ⟨j, hjI, rfl⟩⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hjI⟩, rfl⟩
        refine ⟨stdv_mem n k j hk hj, ?_⟩
        rintro ⟨i, hi, hij⟩
        exact hjI (stdv_inj n k i j hk (mem_range.1 (hIT hi)) hj hij ▸ hi)
    rw [this]; exact hmap _ sdiff_subset
end D5
namespace D5
open Finset D4
private def Recipe (n k : ℕ) (L : List ℕ) : Prop :=
  ∃ (J T : ℕ) (σ a P : ℕ → ℕ), 0 < T ∧
    (∀ j, j < J → j + 1 < T → Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0) ∧
    (J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧
      (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0)) ∧
    (∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0)) ∧
    (∀ j, J ≤ j → j < T → a j % 2 = 0) ∧
    P 0 = n + 2 ∧ (∀ j, j + 1 < T → P (j+1) = stdv n (σ j) + stdv n (σ (j+1))) ∧
    (∀ j < T, σ j < 2 * k + 1) ∧ σ 0 = 0 ∧
    (∀ i < 2 * k + 1, ∑ j ∈ (range T).filter (fun j => σ j = i), a j = L.getD i 0)
theorem recipe_real' (n k : ℕ) (L : List ℕ) (I : Finset ℕ) (hk : 2 * k + 1 ≤ n)
    (hlen : L.length = 2 * k + 1) (hsum : n - 2 * k - 1 = L.sum) (hR : Recipe n k L)
    (hI : I ⊆ range (2 * k)) (hIp : ∀ j ∈ I, (if j % 2 = 0 then j + 1 else j - 1) ∈ I) :
    Real (I.val.map fun j => L.getD j 0)
      ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0) := by
  obtain ⟨J, T, σ, a, P, hT, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hR
  exact recipe_real n k J T σ a P L I hk hlen hsum hT h1 h2 h3 h4 h5 h6 h7 h8 h9 hI hIp
theorem seg_recipe_real (X Y : Multiset ℕ) (segs : List (Bool × List ℕ))
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 1)
    (hR : Recipe (Multiset.card X + Multiset.card Y + X.sum + Y.sum)
      ((Multiset.card X + Multiset.card Y) / 2) (segL segs))
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  classical
  have hc := segL_coe segs
  rw [hM, hU] at hc
  set k := (Multiset.card X + Multiset.card Y) / 2
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum
  have hlen : (segL segs).length = 2 * k + 1 := by
    have := congrArg Multiset.card hc
    simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hsum : n - 2 * k - 1 = (segL segs).sum := by
    have := congrArg Multiset.sum hc
    simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hun := segI_union segs 0
  have hdj := segI_disj segs 0
  simp only [zero_add] at hun
  rw [hlen] at hun
  have hIsub : segI true 0 segs ⊆ range (2 * k) := by
    intro j hj
    have := segI_lt segs 0 hlast j hj
    rw [hlen] at this
    exact mem_range.2 (by omega)
  have hcomp : range (2 * k + 1) \ segI true 0 segs = segI false 0 segs := by
    rw [range_eq_Ico, ← hun]
    ext i; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h; exact ⟨Or.inr h, fun h' => disjoint_left.1 hdj h' h⟩
  have hM' := segI_map true segs []
  have hU' := segI_map false segs []
  simp only [List.length_nil, List.nil_append, if_true, Bool.false_eq_true, if_false] at hM' hU'
  rw [← hM, ← hU, ← hM', ← hU', ← hcomp]
  exact recipe_real' n k (segL segs) _ (by omega) hlen hsum hR hIsub (segI_pair segs 0 rfl hfl hdl)
end D5

namespace D5
open Finset D4
private def dblσ (m j : ℕ) : ℕ := if j < 8 * m then 4 * (j / 8) + j % 4 else j - 4 * m
private def dblP (n m j : ℕ) : ℕ := if j = 0 then n + 2 else stdv n (dblσ m (j - 1)) + stdv n (dblσ m j)
theorem stdv_dbl (n k m j : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m ≤ 2 * k) (hT : j < 2 * k + 1 + 4 * m) :
    stdv n (dblσ m j) = if j % 2 = 0 then
      (if j < 8 * m then 2 * (j / 8) + (j % 4) / 2 + 1 else (j - 4 * m) / 2 + 1)
      else (if j < 8 * m then n - (2 * (j / 8) + (j % 4) / 2) else n - (j - 4 * m) / 2) := by
  unfold dblσ stdv
  by_cases h : j < 8 * m
  · simp only [h, if_true]
    by_cases hp : j % 2 = 0
    · rw [if_pos (by omega), if_pos hp]; omega
    · rw [if_neg (by omega), if_neg hp]; omega
  · simp only [h, if_false]
    by_cases hp : j % 2 = 0
    · rw [if_pos (by omega), if_pos hp]
    · rw [if_neg (by omega), if_neg hp]
theorem dblP_eq (n k m j : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m ≤ 2 * k) (hT : j < 2 * k + 1 + 4 * m) :
    dblP n m j = if j % 2 = 1 then n + 1 else if j ≤ 8 * m ∧ j % 8 = 4 then n else n + 2 := by
  unfold dblP
  by_cases h0 : j = 0
  · subst h0; simp
  rw [if_neg h0, stdv_dbl n k m (j - 1) hk hm (by omega), stdv_dbl n k m j hk hm hT]
  by_cases h1 : j < 8 * m
  · rw [if_pos (show j - 1 < 8 * m by omega), if_pos h1, if_pos h1]
    split_ifs <;> omega
  · by_cases h2 : j = 8 * m
    · rw [if_pos (show j - 1 < 8 * m by omega), if_neg h1, if_neg h1]
      split_ifs <;> omega
    · simp only [show ¬ j - 1 < 8 * m from by omega, h1, if_false]
      split_ifs <;> omega
theorem dblP_dist (n k m j : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m ≤ 2 * k)
    (hj : j + 1 < 2 * k + 1 + 4 * m) :
    Nat.dist (dblP n m j) (dblP n m (j+1)) = 1 ∧ (dblP n m j + dblP n m (j+1)) % 2 = 1 := by
  rw [dblP_eq n k m j hk hm (by omega), dblP_eq n k m (j+1) hk hm hj]
  unfold Nat.dist
  split_ifs <;> omega
theorem dbl_recipe (n k m Js : ℕ) (L : List ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m ≤ Js)
    (hJs : Js ≤ 2 * k + 1)
    (hE : ∀ i < 4 * m, L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0)
    (hO : ∀ i, 4 * m ≤ i → i < Js → L.getD i 0 % 2 = 1)
    (hV : ∀ i, Js ≤ i → i < 2 * k + 1 → L.getD i 0 % 2 = 0)
    (hZ : ∀ i i', Js ≤ i → i ≤ i' → i' < 2 * k + 1 → L.getD i 0 = 0 → L.getD i' 0 = 0) :
    Recipe n k L := by
  classical
  have hm' : 4 * m ≤ 2 * k := by omega
  set T := 2 * k + 1 + 4 * m with hTd
  let a : ℕ → ℕ := fun j => if j < 8 * m then (if j % 8 < 4 then 1 else L.getD (dblσ m j) 0 - 1)
    else L.getD (dblσ m j) 0
  have hσlt : ∀ j < T, dblσ m j < 2 * k + 1 := by intro j hj; unfold dblσ; split_ifs <;> omega
  have ha_hi : ∀ j, 8 * m ≤ j → a j = L.getD (j - 4 * m) 0 := by
    intro j hj; simp only [a, dblσ]; split_ifs <;> first | omega | rfl
  have hrest : ∀ j, Js + 4 * m ≤ j → j < T → a j < 2 →
      ∑ i ∈ Ico (j+1) T, a i = 0 := by
    intro j hj hjT hlt
    have h0 : L.getD (j - 4 * m) 0 = 0 := by
      rw [← ha_hi j (by omega)]
      have := hV (j - 4 * m) (by omega) (by omega)
      rw [ha_hi j (by omega)] at hlt ⊢; omega
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_Ico] at hi
    rw [ha_hi i (by omega)]
    exact hZ (j - 4 * m) (i - 4 * m) (by omega) (by omega) (by omega) h0
  refine ⟨Js + 4 * m, T, dblσ m, a, dblP n m, by omega, ?_, ?_, ?_, ?_, by simp [dblP],
    fun j _ => by simp [dblP], hσlt, by simp [dblσ], ?_⟩
  · intro j hjJ hjT
    obtain ⟨hd, hp⟩ := dblP_dist n k m j hk hm' hjT
    refine ⟨?_, ?_⟩ <;> rw [hd] at * <;> simp only [a] <;> split_ifs with h1 h2
    · omega
    · have := hE (dblσ m j) (by unfold dblσ; split_ifs <;> omega); omega
    · have := hO (dblσ m j) (by unfold dblσ; split_ifs <;> omega) (by unfold dblσ; split_ifs <;> omega)
      omega
    · omega
    · have := hE (dblσ m j) (by unfold dblσ; split_ifs <;> omega); omega
    · have := hO (dblσ m j) (by unfold dblσ; split_ifs <;> omega) (by unfold dblσ; split_ifs <;> omega)
      omega
  · intro hJ
    refine ⟨(dblP_dist n k m _ hk hm' hJ).1, ?_, ?_⟩
    · rw [ha_hi _ (by omega)]; exact hV _ (by omega) (by omega)
    · by_cases h2 : 2 ≤ a (Js + 4 * m)
      · exact Or.inl h2
      · exact Or.inr (hrest _ le_rfl (by omega) (by omega))
  · intro j hjJ hjT
    refine ⟨(dblP_dist n k m j hk hm' hjT).1, ?_⟩
    by_cases h2 : 2 ≤ a j
    · exact Or.inl h2
    · exact Or.inr (hrest _ (by omega) (by omega) (by omega))
  · intro j hjJ hjT
    rw [ha_hi j (by omega)]; exact hV _ (by omega) (by omega)
  · intro i hi
    by_cases him : i < 4 * m
    · have hf : (range T).filter (fun j => dblσ m j = i) =
          {8 * (i / 4) + i % 4, 8 * (i / 4) + i % 4 + 4} := by
        ext j
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        unfold dblσ
        by_cases hj : j < 8 * m
        · rw [if_pos hj]; constructor <;> intro h <;> omega
        · rw [if_neg hj]; constructor <;> intro h <;> omega
      rw [hf, sum_pair (by omega)]
      have he := hE i him
      have e1 : a (8 * (i / 4) + i % 4) = 1 := by
        simp only [a]; split_ifs <;> omega
      have e2 : a (8 * (i / 4) + i % 4 + 4) = L.getD i 0 - 1 := by
        simp only [a]
        have : dblσ m (8 * (i / 4) + i % 4 + 4) = i := by unfold dblσ; split_ifs <;> omega
        rw [this]; split_ifs <;> omega
      rw [e1, e2]; omega
    · have hf : (range T).filter (fun j => dblσ m j = i) = {i + 4 * m} := by
        ext j
        rw [mem_filter, mem_range, mem_singleton]
        unfold dblσ
        by_cases hj : j < 8 * m
        · rw [if_pos hj]; constructor <;> intro h <;> omega
        · rw [if_neg hj]; constructor <;> intro h <;> omega
      rw [hf, sum_singleton, ha_hi _ (by omega)]
      congr 1; omega
end D5
namespace D5
open Finset D4
theorem dbl_real_1142 (X Y : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hXc : Multiset.card X % 2 = 0) (hYc : Multiset.card Y % 2 = 1)
    (hr : Multiset.card (evenPart X) % 4 = 0) (hs : Multiset.card (evenPart Y) = 0) :
    Real X Y := by
  have cX := congrArg Multiset.card (odd_even_add X)
  have cY := congrArg Multiset.card (odd_even_add Y)
  simp only [Multiset.card_add] at cX cY
  set Xo := (oddPart X).toList with hXo
  set Xe := (evenPart X).toList with hXe
  set Yo := (oddPart Y).toList with hYo
  have lXo : Xo.length = Multiset.card (oddPart X) := Multiset.length_toList _
  have lXe : Xe.length = Multiset.card (evenPart X) := Multiset.length_toList _
  have lYo : Yo.length = Multiset.card (oddPart Y) := Multiset.length_toList _
  have mXo : ∀ x ∈ Xo, x % 2 = 1 := fun x h => mem_oddPart h
  have mYo : ∀ x ∈ Yo, x % 2 = 1 := fun x h => mem_oddPart h
  have mXe : ∀ x ∈ Xe, x % 2 = 0 ∧ 2 ≤ x := fun x h => mem_evenPart hX h
  have hYe0 : evenPart Y = 0 := Multiset.card_eq_zero.1 hs
  have eX : (↑(Xe ++ Xo) : Multiset ℕ) = X := by rw [coe_toList_add, add_comm, odd_even_add]
  have eY : (↑Yo : Multiset ℕ) = Y := by
    rw [hYo, Multiset.coe_toList]; conv_rhs => rw [← odd_even_add Y, hYe0, add_zero]
  have hYne : Yo ≠ [] := by intro h; rw [h] at lYo; simp at lYo; omega
  have hseg : segL [(true, Xe), (true, Xo), (false, Yo)] = Xe ++ (Xo ++ Yo) := by simp [segL]
  refine seg_recipe_real X Y [(true, Xe), (true, Xo), (false, Yo)] ?_ ?_ (by omega) ?_ ?_ ?_ ?_
  · rw [← eX]; simp [segM]
  · rw [← eY]; simp [segU]
  · rw [hseg]
    have hlen : (Xe ++ (Xo ++ Yo)).length = 2 * ((Multiset.card X + Multiset.card Y) / 2) + 1 := by
      simp only [List.length_append]; omega
    refine dbl_recipe _ _ (Xe.length / 4) (2 * ((Multiset.card X + Multiset.card Y) / 2) + 1) _
      ?_ (by omega) le_rfl ?_ ?_ (fun i h1 h2 => by omega) (fun i i' h1 h2 h3 => by omega)
    · have : 0 ≤ X.sum + Y.sum := Nat.zero_le _; omega
    · intro i hi
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact mXe _ (List.getElem_mem _)
    · intro i hi1 hi2
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have hl2 : i - Xe.length < (Xo ++ Yo).length := by simp only [List.length_append] at hlen ⊢; omega
      rw [List.getD_eq_getElem _ _ hl2]
      have hm := List.getElem_mem hl2
      rcases List.mem_append.1 hm with h | h
      · exact mXo _ h
      · exact mYo _ h
  · intro s hs h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only at h ⊢ <;> first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only <;> omega
  · intro s hs; simp at hs; subst hs; exact ⟨rfl, hYne⟩
end D5

namespace D5
open Finset D4
private def t5σ (m k j : ℕ) : ℕ :=
  if j < 2 * k - 4 + 4 * m then dblσ m j
  else [2 * k - 4, 2 * k - 3, 2 * k, 2 * k - 1, 2 * k - 2].getD (j - (2 * k - 4 + 4 * m)) 0
private def t5P (n m k j : ℕ) : ℕ := if j = 0 then n + 2 else stdv n (t5σ m k (j - 1)) + stdv n (t5σ m k j)
theorem t5P_eq_dbl (n m k j : ℕ) (hm : 4 * m + 4 ≤ 2 * k) (hj : j ≤ 2 * k - 4 + 4 * m) :
    t5P n m k j = dblP n m j := by
  unfold t5P dblP t5σ
  by_cases h0 : j = 0
  · simp [h0]
  rw [if_neg h0, if_neg h0, if_pos (show j - 1 < 2 * k - 4 + 4 * m by omega)]
  by_cases hj' : j < 2 * k - 4 + 4 * m
  · rw [if_pos hj']
  · rw [if_neg hj', show j - (2 * k - 4 + 4 * m) = 0 by omega]
    simp only [List.getD_cons_zero]
    congr 2; unfold dblσ; rw [if_neg (by omega)]; omega
theorem t5P_tail (n m k t : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 4 ≤ 2 * k) (ht : 1 ≤ t) (ht5 : t < 5) :
    t5P n m k (2 * k - 4 + 4 * m + t) =
      [n + 2, n + 1, n + 3, n + 2, n + 1].getD t 0 := by
  unfold t5P t5σ
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e1 : 2 * k - 4 + 4 * m + t - 1 - (2 * k - 4 + 4 * m) = t - 1 := by omega
  have e2 : 2 * k - 4 + 4 * m + t - (2 * k - 4 + 4 * m) = t := by omega
  rw [e1, e2]
  interval_cases t <;> simp [stdv] <;> split_ifs <;> omega
theorem t5σ_tail (m k j : ℕ) (h1 : 2 * k - 4 + 4 * m ≤ j) (h2 : j < 2 * k - 4 + 4 * m + 5) :
    t5σ m k j = if j = 2 * k - 4 + 4 * m then 2 * k - 4
      else if j = 2 * k - 4 + 4 * m + 1 then 2 * k - 3
      else if j = 2 * k - 4 + 4 * m + 2 then 2 * k
      else if j = 2 * k - 4 + 4 * m + 3 then 2 * k - 1 else 2 * k - 2 := by
  unfold t5σ
  rw [if_neg (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * k - 4 + 4 * m + t := ⟨j - (2 * k - 4 + 4 * m), by omega⟩
  have ht : t < 5 := by omega
  rw [show 2 * k - 4 + 4 * m + t - (2 * k - 4 + 4 * m) = t by omega]
  interval_cases t <;> simp
theorem t5σ_head (m k j : ℕ) (h : j < 2 * k - 4 + 4 * m) : t5σ m k j = dblσ m j := by
  unfold t5σ; rw [if_pos h]
theorem t5_recipe (n k m : ℕ) (sw : Bool) (L : List ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 4 ≤ 2 * k)
    (hE : ∀ i < 4 * m, L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0)
    (hO : ∀ i, 4 * m ≤ i → i < 2 * k - 4 → L.getD i 0 % 2 = 1)
    (h4 : L.getD (2 * k - 4) 0 % 2 = 1) (h3 : L.getD (2 * k - 3) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 3) 0)
    (h0 : L.getD (2 * k) 0 % 2 = 1)
    (h1 : if sw then L.getD (2 * k - 1) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 1) 0 ∧ L.getD (2 * k - 2) 0 % 2 = 0
      else L.getD (2 * k - 1) 0 % 2 = 1) :
    Recipe n k L := by
  classical
  set E := 2 * k - 4 + 4 * m with hEd
  set T := 2 * k + 1 + 4 * m with hTd
  let a : ℕ → ℕ := fun j => if j < 8 * m then (if j % 8 < 4 then 1 else L.getD (t5σ m k j) 0 - 1)
    else L.getD (t5σ m k j) 0
  have ha_hi : ∀ j, 8 * m ≤ j → a j = L.getD (t5σ m k j) 0 := by
    intro j hj; simp only [a]; rw [if_neg (by omega)]
  have hσlt : ∀ j < T, t5σ m k j < 2 * k + 1 := by
    intro j hj
    by_cases h : j < E
    · rw [t5σ_head m k j h]; unfold dblσ; split_ifs <;> omega
    · rw [t5σ_tail m k j (by omega) (by omega)]; split_ifs <;> omega
  have hPE : t5P n m k E = n + 2 := by
    rw [t5P_eq_dbl n m k E hm le_rfl, dblP_eq n k m E hk (by omega) (by omega)]
    split_ifs <;> omega
  have hPt : ∀ t, 1 ≤ t → t < 5 → t5P n m k (E + t) = [n + 2, n + 1, n + 3, n + 2, n + 1].getD t 0 :=
    fun t h1 h2 => t5P_tail n m k t hk hm h1 h2
  have hat : ∀ t < 5, a (E + t) = L.getD ([2 * k - 4, 2 * k - 3, 2 * k, 2 * k - 1, 2 * k - 2].getD t 0) 0 := by
    intro t ht
    rw [ha_hi _ (by omega), t5σ_tail m k _ (by omega) (by omega)]
    congr 1
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> split_ifs <;> omega
  refine ⟨if sw then E + 3 else T, T, t5σ m k, a, t5P n m k, by omega, ?_, ?_, ?_, ?_,
    by simp [t5P], fun j _ => by simp [t5P], hσlt, ?_, ?_⟩
  ·
    intro j hjJ hjT
    by_cases hjE : j < E
    · rw [t5P_eq_dbl n m k j hm (by omega), t5P_eq_dbl n m k (j+1) hm (by omega)]
      obtain ⟨hd, hp⟩ := dblP_dist n k m j hk (by omega) (by omega)
      rw [hd]
      simp only [a]
      by_cases h8 : j < 8 * m
      · rw [if_pos h8, t5σ_head m k j hjE]
        have := hE (dblσ m j) (by unfold dblσ; rw [if_pos h8]; omega)
        split_ifs <;> constructor <;> omega
      · rw [if_neg h8, t5σ_head m k j hjE]
        have := hO (dblσ m j) (by unfold dblσ; rw [if_neg h8]; omega) (by unfold dblσ; rw [if_neg h8]; omega)
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 4 := by omega
      rw [hat t (by omega)]
      have ht' : t < 3 ∨ (t = 3 ∧ sw = false) := by
        cases sw
        · by_cases h3 : t = 3
          · exact Or.inr ⟨h3, rfl⟩
          · exact Or.inl (by omega)
        · left; simp only [if_true] at hjJ; omega
      interval_cases t
      · rw [show E + 0 = E by omega, hPE, show E + 1 = E + 1 from rfl, hPt 1 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 1 (by omega) (by omega), show E + 1 + 1 = E + 2 by omega, hPt 2 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 2 (by omega) (by omega), show E + 2 + 1 = E + 3 by omega, hPt 3 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rcases ht' with h | ⟨-, hsw⟩
        · omega
        · simp only [hsw, Bool.false_eq_true, if_false] at h1
          rw [hPt 3 (by omega) (by omega), show E + 3 + 1 = E + 4 by omega, hPt 4 (by omega) (by omega)]
          simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
  ·
    intro hJ
    cases sw
    · simp only [Bool.false_eq_true, if_false] at hJ; omega
    · simp only [if_true] at hJ ⊢ h1
      rw [hPt 3 (by omega) (by omega), show E + 3 + 1 = E + 4 by omega, hPt 4 (by omega) (by omega),
        hat 3 (by omega)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; refine ⟨by omega, h1.1, Or.inl h1.2.1⟩
  · intro j hjJ hjT
    cases sw
    · simp only [Bool.false_eq_true, if_false] at hjJ; omega
    · simp only [if_true] at hjJ; omega
  · intro j hjJ hjT
    cases sw
    · simp only [Bool.false_eq_true, if_false] at hjJ; omega
    · simp only [if_true] at hjJ h1
      obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : 3 ≤ t ∧ t < 5 := by omega
      rw [hat t (by omega)]
      rcases ht with ⟨h3', h5'⟩
      interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
  · by_cases h : 0 < E
    · rw [t5σ_head m k 0 h]; simp [dblσ]
    · rw [t5σ_tail m k 0 (by omega) (by omega), if_pos (by omega)]; omega
  · intro i hi
    by_cases him : i < 4 * m
    · have hf : (range T).filter (fun j => t5σ m k j = i) =
          {8 * (i / 4) + i % 4, 8 * (i / 4) + i % 4 + 4} := by
        ext j
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        by_cases hjE : j < E
        · rw [t5σ_head m k j hjE]; unfold dblσ
          by_cases hj : j < 8 * m
          · rw [if_pos hj]; constructor <;> intro h <;> omega
          · rw [if_neg hj]; constructor <;> intro h <;> omega
        · constructor
          · rintro ⟨hj, h⟩
            rw [t5σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
          · intro h; omega
      rw [hf, sum_pair (by omega)]
      have he := hE i him
      have e1 : a (8 * (i / 4) + i % 4) = 1 := by
        simp only [a]; split_ifs <;> omega
      have e2 : a (8 * (i / 4) + i % 4 + 4) = L.getD i 0 - 1 := by
        simp only [a]
        have : t5σ m k (8 * (i / 4) + i % 4 + 4) = i := by
          rw [t5σ_head m k _ (by omega)]; unfold dblσ; split_ifs <;> omega
        rw [this]; split_ifs <;> omega
      rw [e1, e2]; omega
    ·
      obtain ⟨j0, hj0, hσ0, hu⟩ : ∃ j0 < T, t5σ m k j0 = i ∧ ∀ j < T, t5σ m k j = i → j = j0 := by
        by_cases hiE : i < 2 * k - 4
        · refine ⟨i + 4 * m, by omega, ?_, ?_⟩
          · rw [t5σ_head m k _ (by omega)]; unfold dblσ; rw [if_neg (by omega)]; omega
          · intro j hj h
            by_cases hjE : j < E
            · rw [t5σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
            · rw [t5σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
        · let t := if i = 2 * k - 4 then 0 else if i = 2 * k - 3 then 1 else if i = 2 * k then 2
            else if i = 2 * k - 1 then 3 else 4
          refine ⟨E + t, by simp only [t]; split_ifs <;> omega, ?_, ?_⟩
          · rw [t5σ_tail m k _ (by simp only [t]; split_ifs <;> omega) (by simp only [t]; split_ifs <;> omega)]
            simp only [t]; split_ifs <;> omega
          · intro j hj h
            by_cases hjE : j < E
            · rw [t5σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
            · rw [t5σ_tail m k j (by omega) (by omega)] at h
              simp only [t]; split_ifs at h ⊢ <;> omega
      have hf : (range T).filter (fun j => t5σ m k j = i) = {j0} := by
        ext j; rw [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; exact hu j hj h
        · rintro rfl; exact ⟨hj0, hσ0⟩
      rw [hf, sum_singleton]
      have : 8 * m ≤ j0 := by
        by_contra hlt
        have := hσ0
        rw [t5σ_head m k _ (by omega)] at this; unfold dblσ at this; rw [if_pos (by omega)] at this
        omega
      rw [ha_hi j0 this, hσ0]
end D5
namespace D5
open Finset D4
theorem getD_app3 (A B C : List ℕ) (i : ℕ) :
    (A ++ B ++ C).getD i 0 = if i < A.length then A.getD i 0
      else if i < A.length + B.length then B.getD (i - A.length) 0
      else C.getD (i - A.length - B.length) 0 := by
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getD_append _ _ _ _ h1]
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_append]
    congr 1; omega
theorem getD_mem_of_lt {A : List ℕ} {i : ℕ} (h : i < A.length) : A.getD i 0 ∈ A := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
theorem t5_list (n k m : ℕ) (sw : Bool) (Ld Ls : List ℕ) (l4 l3 l2 l1 l0 : ℕ)
    (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 4 ≤ 2 * k) (hLd : Ld.length = 4 * m)
    (hLs : Ls.length = 2 * k - 4 - 4 * m)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hs : ∀ x ∈ Ls, x % 2 = 1)
    (h4 : l4 % 2 = 1) (h3 : l3 % 2 = 0 ∧ 2 ≤ l3) (h0 : l0 % 2 = 1)
    (h1 : if sw then l1 % 2 = 0 ∧ 2 ≤ l1 ∧ l2 % 2 = 0 else l1 % 2 = 1) :
    Recipe n k (Ld ++ Ls ++ [l4, l3, l2, l1, l0]) := by
  have g : ∀ i, (Ld ++ Ls ++ [l4, l3, l2, l1, l0]).getD i 0 = _ := fun i => getD_app3 Ld Ls _ i
  have p4 : (Ld ++ Ls ++ [l4, l3, l2, l1, l0]).getD (2 * k - 4) 0 = l4 := by
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 4 - Ld.length - Ls.length = 0 by omega]; rfl
  have p3 : (Ld ++ Ls ++ [l4, l3, l2, l1, l0]).getD (2 * k - 3) 0 = l3 := by
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 3 - Ld.length - Ls.length = 1 by omega]; rfl
  have p2 : (Ld ++ Ls ++ [l4, l3, l2, l1, l0]).getD (2 * k - 2) 0 = l2 := by
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 2 - Ld.length - Ls.length = 2 by omega]; rfl
  have p1 : (Ld ++ Ls ++ [l4, l3, l2, l1, l0]).getD (2 * k - 1) 0 = l1 := by
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 1 - Ld.length - Ls.length = 3 by omega]; rfl
  have p0 : (Ld ++ Ls ++ [l4, l3, l2, l1, l0]).getD (2 * k) 0 = l0 := by
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - Ld.length - Ls.length = 4 by omega]; rfl
  refine t5_recipe n k m sw _ hk hm ?_ ?_ (by rw [p4]; exact h4) (by rw [p3]; exact h3)
    (by rw [p0]; exact h0) ?_
  · intro i hi
    rw [g, if_pos (by omega)]; exact hd _ (getD_mem_of_lt (by omega))
  · intro i hi1 hi2
    rw [g, if_neg (by omega), if_pos (by omega)]; exact hs _ (getD_mem_of_lt (by omega))
  · rw [p1, p2]; exact h1
end D5

namespace D5
open Finset D4
theorem seg_t5_real (X Y : Multiset ℕ) (segs : List (Bool × List ℕ)) (m : ℕ) (sw : Bool)
    (Ld Ls : List ℕ) (l4 l3 l2 l1 l0 : ℕ)
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 1)
    (hL : segL segs = Ld ++ Ls ++ [l4, l3, l2, l1, l0])
    (hm : 4 * m + 4 ≤ 2 * ((Multiset.card X + Multiset.card Y) / 2)) (hLd : Ld.length = 4 * m)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hs : ∀ x ∈ Ls, x % 2 = 1)
    (h4 : l4 % 2 = 1) (h3 : l3 % 2 = 0 ∧ 2 ≤ l3) (h0 : l0 % 2 = 1)
    (h1 : if sw then l1 % 2 = 0 ∧ 2 ≤ l1 ∧ l2 % 2 = 0 else l1 % 2 = 1)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  have hc := segL_coe segs
  rw [hM, hU] at hc
  have hlen := congrArg Multiset.card hc
  simp only [Multiset.coe_card, Multiset.card_add, hL, List.length_append, List.length_cons,
    List.length_nil] at hlen
  refine seg_recipe_real X Y segs hM hU hodd ?_ hfl hdl hlast
  rw [hL]
  exact t5_list _ _ m sw Ld Ls l4 l3 l2 l1 l0 (by omega) hm hLd (by omega) hd hs h4 h3 h0 h1
theorem take_drop_two {l : List ℕ} {a : ℕ} (h : l.length = a + 2) :
    ∃ x y, l.drop a = [x, y] := by
  have : (l.drop a).length = 2 := by simp; omega
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 this
  exact ⟨x, y, hxy⟩
theorem real_1143 (X Y : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hXc : Multiset.card X % 2 = 0) (hYc : Multiset.card Y % 2 = 1)
    (hr : Multiset.card (evenPart X) % 4 = 2) (hs : Multiset.card (evenPart Y) = 0)
    (hp : 2 ≤ Multiset.card (oddPart X)) : Real X Y := by
  have cX := congrArg Multiset.card (odd_even_add X)
  have cY := congrArg Multiset.card (odd_even_add Y)
  simp only [Multiset.card_add] at cX cY
  set Xo := (oddPart X).toList with hXo
  set Xe := (evenPart X).toList with hXe
  set Yo := (oddPart Y).toList with hYo
  have lXo : Xo.length = Multiset.card (oddPart X) := Multiset.length_toList _
  have lXe : Xe.length = Multiset.card (evenPart X) := Multiset.length_toList _
  have lYo : Yo.length = Multiset.card (oddPart Y) := Multiset.length_toList _
  have mXo : ∀ x ∈ Xo, x % 2 = 1 := fun x h => mem_oddPart h
  have mYo : ∀ x ∈ Yo, x % 2 = 1 := fun x h => mem_oddPart h
  have mXe : ∀ x ∈ Xe, x % 2 = 0 ∧ 2 ≤ x := fun x h => mem_evenPart hX h
  have hYe0 : evenPart Y = 0 := Multiset.card_eq_zero.1 hs
  have eX : (↑(Xo ++ Xe) : Multiset ℕ) = X := by rw [coe_toList_add, odd_even_add]
  have eY : (↑Yo : Multiset ℕ) = Y := by
    rw [hYo, Multiset.coe_toList]; conv_rhs => rw [← odd_even_add Y, hYe0, add_zero]
  set m := Xe.length / 4 with hmd
  obtain ⟨xo1, xo2, Xo'', hxo⟩ : ∃ a b l, Xo = a :: b :: l := by
    rcases hX' : Xo with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [hX'] at lXo; simp at lXo; omega
    · rw [hX'] at lXo; simp at lXo; omega
    · exact ⟨a, b, l, rfl⟩
  obtain ⟨yo, Yo', hyo⟩ := List.exists_cons_of_ne_nil (show Yo ≠ [] by
    intro h; rw [h] at lYo; simp at lYo; omega)
  obtain ⟨xe1, xe2, hxe⟩ := take_drop_two (l := Xe) (a := 4 * m) (by omega)
  have hXe' : Xe = Xe.take (4 * m) ++ [xe1, xe2] := by rw [← hxe, List.take_append_drop]
  have l1 : Xo''.length + 2 = Multiset.card (oddPart X) := by rw [← lXo, hxo]; simp
  have l2 : Yo'.length + 1 = Multiset.card (oddPart Y) := by rw [← lYo, hyo]; simp
  have l3 : (Xe.take (4 * m)).length = 4 * m := by simp; omega
  have mLd : ∀ x ∈ Xe.take (4 * m), x % 2 = 0 ∧ 2 ≤ x := fun x h => mXe x (List.mem_of_mem_take h)
  have mxe : ∀ x ∈ [xe1, xe2], x % 2 = 0 ∧ 2 ≤ x := fun x h => mXe x (by
    rw [hXe']; exact List.mem_append_right _ h)
  refine seg_t5_real X Y [(true, Xe.take (4 * m)), (true, Xo''), (false, Yo'),
      (true, [xo1, xe1, xe2, xo2]), (false, [yo])] m false (Xe.take (4 * m)) (Xo'' ++ Yo')
      xo1 xe1 xe2 xo2 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) l3 mLd ?_
      (mXo _ (by rw [hxo]; simp)) (mxe _ (by simp)) (mYo _ (by rw [hyo]; simp))
      (by simpa using mXo _ (by rw [hxo]; simp)) ?_ ?_ (by simp)
  · rw [← eX, hxo]; conv_rhs => rw [hXe']
    simp only [segM, if_true, Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
    apply coe_perm
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
    exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
  · rw [← eY, hyo]; simp [segU]
  · intro x hx; rcases List.mem_append.1 hx with h | h
    · exact mXo x (by rw [hxo]; simp [h])
    · exact mYo x (by rw [hyo]; simp [h])
  · intro s hs h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;>
      first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5
namespace D5
open Finset D4
theorem parts (X : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) : ∃ Xo Xe : List ℕ,
    (↑(Xo ++ Xe) : Multiset ℕ) = X ∧ Xo.length = Multiset.card (oddPart X) ∧
    Xe.length = Multiset.card (evenPart X) ∧ (∀ x ∈ Xo, x % 2 = 1) ∧
    (∀ x ∈ Xe, x % 2 = 0 ∧ 2 ≤ x) :=
  ⟨(oddPart X).toList, (evenPart X).toList, by rw [coe_toList_add, odd_even_add],
    Multiset.length_toList _, Multiset.length_toList _, fun x h => mem_oddPart h,
    fun x h => mem_evenPart hX h⟩
theorem cons_of_len {l : List ℕ} (h : 1 ≤ l.length) : ∃ a t, l = a :: t ∧ t.length + 1 = l.length := by
  rcases l with _ | ⟨a, t⟩
  · simp at h
  · exact ⟨a, t, rfl, by simp⟩
theorem card_split (X : Multiset ℕ) :
    Multiset.card X = Multiset.card (oddPart X) + Multiset.card (evenPart X) := by
  have := congrArg Multiset.card (odd_even_add X); simpa [Multiset.card_add] using this.symm
theorem real_1131 (X Y : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hp : Multiset.card (oddPart X) % 2 = 1) (hr : Multiset.card (evenPart X) % 2 = 1)
    (hq : Multiset.card (oddPart Y) % 2 = 1) (hs : Multiset.card (evenPart Y) % 2 = 0)
    (h3 : (Multiset.card (evenPart X) + Multiset.card (evenPart Y)) % 4 = 3) : Real X Y := by
  obtain ⟨Xo, Xe, eX, lXo, lXe, mXo, mXe⟩ := parts X hX
  obtain ⟨Yo, Ye, eY, lYo, lYe, mYo, mYe⟩ := parts Y hY
  have cX := card_split X
  have cY := card_split Y
  set m := (Multiset.card (evenPart X) + Multiset.card (evenPart Y)) / 4 with hmd
  obtain ⟨xo, Xo', rfl, lXo'⟩ := cons_of_len (l := Xo) (by omega)
  obtain ⟨yo, Yo', rfl, lYo'⟩ := cons_of_len (l := Yo) (by omega)
  obtain ⟨xe1, Xe1, rfl, lXe1⟩ := cons_of_len (l := Xe) (by omega)
  have pXo : ∀ x ∈ Xo', x % 2 = 1 := fun x h => mXo x (by simp [h])
  have pYo : ∀ x ∈ Yo', x % 2 = 1 := fun x h => mYo x (by simp [h])
  have hodd : ∀ x ∈ Xo' ++ Yo', x % 2 = 1 := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact pXo x h
    · exact pYo x h
  by_cases hr3 : 3 ≤ Multiset.card (evenPart X)
  · obtain ⟨xe2, Xe2, rfl, lXe2⟩ := cons_of_len (l := Xe1) (by omega)
    obtain ⟨xe3, Xe3, rfl, lXe3⟩ := cons_of_len (l := Xe2) (by omega)
    refine seg_t5_real X Y [(true, Xe3), (false, Ye), (true, Xo'), (false, Yo'),
        (true, [xo, xe1, xe2, xe3]), (false, [yo])] m true (Xe3 ++ Ye) (Xo' ++ Yo')
        xo xe1 xe2 xe3 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) (by simp; omega) ?_ hodd
        (mXo _ (by simp)) (mXe _ (by simp)) (mYo _ (by simp))
        ⟨(mXe _ (by simp)).1, (mXe _ (by simp)).2, (mXe _ (by simp)).1⟩ ?_ ?_ (by simp)
    · rw [← eX]; simp only [segM, if_true, Bool.false_eq_true, if_false]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · rw [← eY]; simp only [segU, if_true, Bool.false_eq_true, if_false, Bool.not_false,
        Bool.not_true]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · intro x hx; rcases List.mem_append.1 hx with h | h
      · exact mXe x (by simp [h])
      · exact mYe x h
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
  ·
    obtain ⟨ye1, Ye1, rfl, lYe1⟩ := cons_of_len (l := Ye) (by omega)
    obtain ⟨ye2, Ye2, rfl, lYe2⟩ := cons_of_len (l := Ye1) (by omega)
    have hXe1 : Xe1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hXe1
    refine seg_t5_real X Y [(false, Ye2), (true, Xo'), (false, Yo'),
        (true, [xo, xe1]), (false, [ye1, ye2, yo])] m true Ye2 (Xo' ++ Yo')
        xo xe1 ye1 ye2 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) (by omega)
        (fun x h => mYe x (by simp [h])) hodd
        (mXo _ (by simp)) (mXe _ (by simp)) (mYo _ (by simp))
        ⟨(mYe _ (by simp)).1, (mYe _ (by simp)).2, (mYe _ (by simp)).1⟩ ?_ ?_ (by simp)
    · rw [← eX]; simp only [segM, if_true, Bool.false_eq_true, if_false]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · rw [← eY]; simp only [segU, if_true, Bool.false_eq_true, if_false, Bool.not_false,
        Bool.not_true]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5
namespace D5
open Finset D4
theorem real_1133 (X Y : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hp : Multiset.card (oddPart X) % 2 = 1) (hr : Multiset.card (evenPart X) = 1)
    (hq : Multiset.card (oddPart Y) % 2 = 1) (hs : Multiset.card (evenPart Y) = 0)
    (h4 : 4 ≤ Multiset.card (oddPart X) + Multiset.card (oddPart Y)) : Real X Y := by
  obtain ⟨Xo, Xe, eX, lXo, lXe, mXo, mXe⟩ := parts X hX
  obtain ⟨Yo, Ye, eY, lYo, lYe, mYo, mYe⟩ := parts Y hY
  have cX := card_split X
  have cY := card_split Y
  obtain ⟨xe, Xe1, rfl, lXe1⟩ := cons_of_len (l := Xe) (by omega)
  have h0 : Xe1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h0' : Ye = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst h0 h0'
  obtain ⟨xo, Xo', rfl, lXo'⟩ := cons_of_len (l := Xo) (by omega)
  obtain ⟨yo, Yo', rfl, lYo'⟩ := cons_of_len (l := Yo) (by omega)
  by_cases hp3 : 3 ≤ Multiset.card (oddPart X)
  · obtain ⟨xo2, Xo2, rfl, lXo2⟩ := cons_of_len (l := Xo') (by omega)
    obtain ⟨xo3, Xo3, rfl, lXo3⟩ := cons_of_len (l := Xo2) (by omega)
    refine seg_t5_real X Y [(true, Xo3), (false, Yo'), (true, [xo, xe, xo2, xo3]), (false, [yo])]
        0 false [] (Xo3 ++ Yo') xo xe xo2 xo3 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) rfl
        (by simp) ?_ (mXo _ (by simp)) (mXe _ (by simp)) (mYo _ (by simp))
        (by simpa using mXo _ (by simp)) ?_ ?_ (by simp)
    · rw [← eX]; simp only [segM, if_true, Bool.false_eq_true, if_false]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · rw [← eY]; simp [segU]
    · intro x hx; rcases List.mem_append.1 hx with h | h
      · exact mXo x (by simp [h])
      · exact mYo x (by simp [h])
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;>
        simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
  · have hX0 : Xo' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hX0
    obtain ⟨yo2, Yo2, rfl, lYo2⟩ := cons_of_len (l := Yo') (by omega)
    obtain ⟨yo3, Yo3, rfl, lYo3⟩ := cons_of_len (l := Yo2) (by omega)
    refine seg_t5_real X Y [(false, Yo3), (true, [xo, xe]), (false, [yo, yo2, yo3])]
        0 false [] Yo3 xo xe yo yo2 yo3 ?_ ?_ (by omega) (by simp [segL]) (by omega) rfl
        (by simp) (fun x h => mYo x (by simp [h])) (mXo _ (by simp)) (mXe _ (by simp))
        (mYo _ (by simp)) (by simpa using mYo _ (by simp)) ?_ ?_ (by simp)
    · rw [← eX]; simp [segM]
    · rw [← eY]; simp only [segU, if_true, Bool.false_eq_true, if_false, Bool.not_false,
        Bool.not_true]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5

namespace D5
open Finset D4
private def t8σ (m k j : ℕ) : ℕ :=
  if j < 2 * k - 6 + 4 * m then dblσ m j
  else [2 * k - 6, 2 * k - 3, 2 * k - 4, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2, 2 * k - 1].getD
    (j - (2 * k - 6 + 4 * m)) 0
private def t8P (n m k j : ℕ) : ℕ := if j = 0 then n + 2 else stdv n (t8σ m k (j - 1)) + stdv n (t8σ m k j)
theorem t8σ_head (m k j : ℕ) (h : j < 2 * k - 6 + 4 * m) : t8σ m k j = dblσ m j := by
  unfold t8σ; rw [if_pos h]
theorem t8σ_tail (m k t : ℕ) :
    t8σ m k (2 * k - 6 + 4 * m + t) =
      [2 * k - 6, 2 * k - 3, 2 * k - 4, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2, 2 * k - 1].getD t 0 := by
  unfold t8σ; rw [if_neg (by omega), show 2 * k - 6 + 4 * m + t - (2 * k - 6 + 4 * m) = t by omega]
theorem t8P_eq_dbl (n m k j : ℕ) (hm : 4 * m + 6 ≤ 2 * k) (hj : j ≤ 2 * k - 6 + 4 * m) :
    t8P n m k j = dblP n m j := by
  unfold t8P dblP
  by_cases h0 : j = 0
  · simp [h0]
  rw [if_neg h0, if_neg h0, t8σ_head m k (j - 1) (by omega)]
  by_cases hj' : j < 2 * k - 6 + 4 * m
  · rw [t8σ_head m k j hj']
  · obtain rfl : j = 2 * k - 6 + 4 * m + 0 := by omega
    rw [t8σ_tail m k 0]
    simp only [List.getD_cons_zero]
    congr 2; unfold dblσ; rw [if_neg (by omega)]; omega
theorem t8P_tail (n m k t : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 6 ≤ 2 * k) (ht : 1 ≤ t)
    (ht8 : t < 8) :
    t8P n m k (2 * k - 6 + 4 * m + t) =
      [n + 2, n, n + 1, n + 2, n + 4, n + 3, n + 2, n + 1].getD t 0 := by
  unfold t8P
  rw [if_neg (by omega), show 2 * k - 6 + 4 * m + t - 1 = 2 * k - 6 + 4 * m + (t - 1) by omega,
    t8σ_tail, t8σ_tail]
  interval_cases t <;> simp [stdv] <;> split_ifs <;> omega
set_option maxHeartbeats 1600000 in
theorem t8_recipe (n k m : ℕ) (L : List ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 6 ≤ 2 * k)
    (hE : ∀ i < 4 * m, L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0)
    (hO : ∀ i, 4 * m ≤ i → i < 2 * k - 6 → L.getD i 0 % 2 = 1)
    (h6 : L.getD (2 * k - 6) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 6) 0)
    (h5 : L.getD (2 * k - 5) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 5) 0)
    (h4 : L.getD (2 * k - 4) 0 % 2 = 1)
    (h3 : L.getD (2 * k - 3) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 3) 0)
    (h2 : L.getD (2 * k - 2) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 2) 0)
    (h1 : L.getD (2 * k - 1) 0 % 2 = 0) (h0 : L.getD (2 * k) 0 % 2 = 1) :
    Recipe n k L := by
  classical
  set E := 2 * k - 6 + 4 * m with hEd
  set T := 2 * k + 2 + 4 * m with hTd
  let a : ℕ → ℕ := fun j => if j < 8 * m then (if j % 8 < 4 then 1 else L.getD (t8σ m k j) 0 - 1)
    else if j = E + 1 then 1 else if j = E + 5 then L.getD (2 * k - 3) 0 - 1
    else L.getD (t8σ m k j) 0
  have hσlt : ∀ j < T, t8σ m k j < 2 * k + 1 := by
    intro j hj
    by_cases h : j < E
    · rw [t8σ_head m k j h]; unfold dblσ; split_ifs <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 8 := by omega
      rw [t8σ_tail]; interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
  have hPE : t8P n m k E = n + 2 := by
    rw [t8P_eq_dbl n m k E hm le_rfl, dblP_eq n k m E hk (by omega) (by omega)]
    split_ifs <;> omega
  have hPt : ∀ t, 1 ≤ t → t < 8 →
      t8P n m k (E + t) = [n + 2, n, n + 1, n + 2, n + 4, n + 3, n + 2, n + 1].getD t 0 :=
    fun t h1 h2 => t8P_tail n m k t hk hm h1 h2
  have hat : ∀ t < 8, a (E + t) = [L.getD (2 * k - 6) 0, 1, L.getD (2 * k - 4) 0,
      L.getD (2 * k - 5) 0, L.getD (2 * k) 0, L.getD (2 * k - 3) 0 - 1, L.getD (2 * k - 2) 0,
      L.getD (2 * k - 1) 0].getD t 0 := by
    intro t ht
    simp only [a]
    rw [if_neg (by omega), t8σ_tail]
    interval_cases t <;> simp
  refine ⟨E + 6, T, t8σ m k, a, t8P n m k, by omega, ?_, ?_, ?_, ?_,
    by simp [t8P], fun j _ => by simp [t8P], hσlt, ?_, ?_⟩
  ·
    intro j hjJ hjT
    by_cases hjE : j < E
    · rw [t8P_eq_dbl n m k j hm (by omega), t8P_eq_dbl n m k (j+1) hm (by omega)]
      obtain ⟨hd, hp⟩ := dblP_dist n k m j hk (by omega) (by omega)
      rw [hd]
      simp only [a]
      by_cases h8 : j < 8 * m
      · rw [if_pos h8, t8σ_head m k j hjE]
        have := hE (dblσ m j) (by unfold dblσ; rw [if_pos h8]; omega)
        split_ifs <;> constructor <;> omega
      · rw [if_neg h8, if_neg (by omega), if_neg (by omega), t8σ_head m k j hjE]
        have := hO (dblσ m j) (by unfold dblσ; rw [if_neg h8]; omega)
          (by unfold dblσ; rw [if_neg h8]; omega)
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 6 := by omega
      rw [hat t (by omega), show E + t + 1 = E + (t + 1) by omega, hPt (t + 1) (by omega) (by omega)]
      by_cases ht0 : t = 0
      · subst ht0
        rw [show E + 0 = E by omega, hPE]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt t (by omega) (by omega)]
        interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
          unfold Nat.dist <;> constructor <;> omega
  ·
    intro _
    rw [hPt 6 (by omega) (by omega), show E + 6 + 1 = E + 7 by omega, hPt 7 (by omega) (by omega),
      hat 6 (by omega)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist
    exact ⟨by omega, h2.1, Or.inl h2.2⟩
  · intro j hjJ hjT; omega
  · intro j hjJ hjT
    obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
    have ht : 6 ≤ t ∧ t < 8 := by omega
    rw [hat t (by omega)]
    rcases ht with ⟨h6', h8'⟩
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
  · by_cases h : 0 < E
    · rw [t8σ_head m k 0 h]; simp [dblσ]
    · have h0' : (0 : ℕ) = E + 0 := by omega
      rw [h0', t8σ_tail]; simp only [List.getD_cons_zero]; omega
  · intro i hi
    have htail : ∀ j, E ≤ j → j < T → t8σ m k j = i →
        (i = 2 * k - 6 ∧ j = E) ∨ (i = 2 * k - 3 ∧ (j = E + 1 ∨ j = E + 5)) ∨
        (i = 2 * k - 4 ∧ j = E + 2) ∨ (i = 2 * k - 5 ∧ j = E + 3) ∨ (i = 2 * k ∧ j = E + 4) ∨
        (i = 2 * k - 2 ∧ j = E + 6) ∨ (i = 2 * k - 1 ∧ j = E + 7) := by
      intro j h1 h2 h
      obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 8 := by omega
      rw [t8σ_tail] at h
      interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> omega
    have hhead : ∀ j, j < E → t8σ m k j = i →
        (j < 8 * m ∧ (j = 8 * (i / 4) + i % 4 ∨ j = 8 * (i / 4) + i % 4 + 4) ∧ i < 4 * m) ∨
        (8 * m ≤ j ∧ j = i + 4 * m ∧ 4 * m ≤ i) := by
      intro j hj h
      rw [t8σ_head m k j hj] at h; unfold dblσ at h
      split_ifs at h with h8
      · left; refine ⟨h8, ?_, by omega⟩; omega
      · right; omega
    by_cases him : i < 4 * m
    · have hf : (range T).filter (fun j => t8σ m k j = i) =
          {8 * (i / 4) + i % 4, 8 * (i / 4) + i % 4 + 4} := by
        ext j
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩
          by_cases hjE : j < E
          · rcases hhead j hjE h with ⟨-, h', -⟩ | h' <;> omega
          · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
        · intro h
          refine ⟨by omega, ?_⟩
          rw [t8σ_head m k j (by omega)]; unfold dblσ; rw [if_pos (by omega)]; omega
      rw [hf, sum_pair (by omega)]
      have he := hE i him
      have e1 : a (8 * (i / 4) + i % 4) = 1 := by
        simp only [a]; split_ifs <;> omega
      have e2 : a (8 * (i / 4) + i % 4 + 4) = L.getD i 0 - 1 := by
        simp only [a]
        have : t8σ m k (8 * (i / 4) + i % 4 + 4) = i := by
          rw [t8σ_head m k _ (by omega)]; unfold dblσ; split_ifs <;> omega
        rw [this]; split_ifs <;> omega
      rw [e1, e2]; omega
    · by_cases hi3 : i = 2 * k - 3
      · have hf : (range T).filter (fun j => t8σ m k j = i) = {E + 1, E + 5} := by
          ext j
          rw [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hj, h⟩
            by_cases hjE : j < E
            · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
            · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
          · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;> rw [t8σ_tail] <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
        rw [hf, sum_pair (by omega), hat 1 (by omega), hat 5 (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hi3]; omega
      ·
        obtain ⟨j0, hj0, hσ0, hu⟩ : ∃ j0 < T, t8σ m k j0 = i ∧ ∀ j < T, t8σ m k j = i → j = j0 := by
          by_cases hiE : i < 2 * k - 6
          · refine ⟨i + 4 * m, by omega, ?_, ?_⟩
            · rw [t8σ_head m k _ (by omega)]; unfold dblσ; rw [if_neg (by omega)]; omega
            · intro j hj h
              by_cases hjE : j < E
              · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
              · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
          · obtain ⟨c, hc⟩ : ∃ c, (c = 0 ∧ i = 2 * k - 6) ∨ (c = 2 ∧ i = 2 * k - 4) ∨
                (c = 3 ∧ i = 2 * k - 5) ∨ (c = 4 ∧ i = 2 * k) ∨ (c = 6 ∧ i = 2 * k - 2) ∨
                (c = 7 ∧ i = 2 * k - 1) := by
              rcases (show i = 2 * k - 6 ∨ i = 2 * k - 4 ∨ i = 2 * k - 5 ∨ i = 2 * k ∨
                  i = 2 * k - 2 ∨ i = 2 * k - 1 by omega) with h | h | h | h | h | h
              exacts [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩,
                ⟨7, by omega⟩]
            have hc8 : c < 8 := by omega
            refine ⟨E + c, by omega, ?_, ?_⟩
            · rw [t8σ_tail]
              rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
                simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
            · intro j hj h
              by_cases hjE : j < E
              · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
              · have := htail j (by omega) hj h
                clear htail hhead
                rcases hc with ⟨rfl, h''⟩ | ⟨rfl, h''⟩ | ⟨rfl, h''⟩ | ⟨rfl, h''⟩ | ⟨rfl, h''⟩ |
                  ⟨rfl, h''⟩ <;>
                rcases this with ⟨h1', h2'⟩ | ⟨h1', h2' | h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
                  ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        have hf : (range T).filter (fun j => t8σ m k j = i) = {j0} := by
          ext j; rw [mem_filter, mem_range, mem_singleton]
          constructor
          · rintro ⟨hj, h⟩; exact hu j hj h
          · rintro rfl; exact ⟨hj0, hσ0⟩
        rw [hf, sum_singleton]
        have h8 : 8 * m ≤ j0 := by
          by_contra hlt
          rcases hhead j0 (by omega) hσ0 with ⟨-, -, h'⟩ | h' <;> omega
        have hne1 : j0 ≠ E + 1 := by
          rintro rfl; rw [t8σ_tail] at hσ0; simp at hσ0; omega
        have hne5 : j0 ≠ E + 5 := by
          rintro rfl; rw [t8σ_tail] at hσ0; simp at hσ0; omega
        simp only [a]; rw [if_neg (by omega), if_neg hne1, if_neg hne5, hσ0]
end D5
namespace D5
open Finset D4
theorem t8_list (n k m : ℕ) (Ld Ls : List ℕ) (l6 l5 l4 l3 l2 l1 l0 : ℕ)
    (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 6 ≤ 2 * k) (hLd : Ld.length = 4 * m)
    (hLs : Ls.length = 2 * k - 6 - 4 * m)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hs : ∀ x ∈ Ls, x % 2 = 1)
    (h6 : l6 % 2 = 0 ∧ 2 ≤ l6) (h5 : l5 % 2 = 0 ∧ 2 ≤ l5) (h4 : l4 % 2 = 1)
    (h3 : l3 % 2 = 0 ∧ 2 ≤ l3) (h2 : l2 % 2 = 0 ∧ 2 ≤ l2) (h1 : l1 % 2 = 0) (h0 : l0 % 2 = 1) :
    Recipe n k (Ld ++ Ls ++ [l6, l5, l4, l3, l2, l1, l0]) := by
  have g : ∀ i, (Ld ++ Ls ++ [l6, l5, l4, l3, l2, l1, l0]).getD i 0 = _ :=
    fun i => getD_app3 Ld Ls _ i
  have pt : ∀ t, t < 7 → (Ld ++ Ls ++ [l6, l5, l4, l3, l2, l1, l0]).getD (2 * k - 6 + t) 0 =
      [l6, l5, l4, l3, l2, l1, l0].getD t 0 := by
    intro t ht
    rw [g, if_neg (by omega), if_neg (by omega),
      show 2 * k - 6 + t - Ld.length - Ls.length = t by omega]
  have q6 := pt 0 (by omega); have q5 := pt 1 (by omega); have q4 := pt 2 (by omega)
  have q3 := pt 3 (by omega); have q2 := pt 4 (by omega); have q1 := pt 5 (by omega)
  have q0 := pt 6 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at q6 q5 q4 q3 q2 q1 q0
  rw [show 2 * k - 6 + 0 = 2 * k - 6 by omega] at q6
  rw [show 2 * k - 6 + 1 = 2 * k - 5 by omega] at q5
  rw [show 2 * k - 6 + 2 = 2 * k - 4 by omega] at q4
  rw [show 2 * k - 6 + 3 = 2 * k - 3 by omega] at q3
  rw [show 2 * k - 6 + 4 = 2 * k - 2 by omega] at q2
  rw [show 2 * k - 6 + 5 = 2 * k - 1 by omega] at q1
  rw [show 2 * k - 6 + 6 = 2 * k by omega] at q0
  refine t8_recipe n k m _ hk hm ?_ ?_ (by rw [q6]; exact h6) (by rw [q5]; exact h5)
    (by rw [q4]; exact h4) (by rw [q3]; exact h3) (by rw [q2]; exact h2) (by rw [q1]; exact h1)
    (by rw [q0]; exact h0)
  · intro i hi
    rw [g, if_pos (by omega)]; exact hd _ (getD_mem_of_lt (by omega))
  · intro i hi1 hi2
    rw [g, if_neg (by omega), if_pos (by omega)]; exact hs _ (getD_mem_of_lt (by omega))
theorem seg_t8_real (X Y : Multiset ℕ) (segs : List (Bool × List ℕ)) (m : ℕ)
    (Ld Ls : List ℕ) (l6 l5 l4 l3 l2 l1 l0 : ℕ)
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 1)
    (hL : segL segs = Ld ++ Ls ++ [l6, l5, l4, l3, l2, l1, l0])
    (hm : 4 * m + 6 ≤ 2 * ((Multiset.card X + Multiset.card Y) / 2)) (hLd : Ld.length = 4 * m)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hs : ∀ x ∈ Ls, x % 2 = 1)
    (h6 : l6 % 2 = 0 ∧ 2 ≤ l6) (h5 : l5 % 2 = 0 ∧ 2 ≤ l5) (h4 : l4 % 2 = 1)
    (h3 : l3 % 2 = 0 ∧ 2 ≤ l3) (h2 : l2 % 2 = 0 ∧ 2 ≤ l2) (h1 : l1 % 2 = 0) (h0 : l0 % 2 = 1)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  have hc := segL_coe segs
  rw [hM, hU] at hc
  have hlen := congrArg Multiset.card hc
  simp only [Multiset.coe_card, Multiset.card_add, hL, List.length_append, List.length_cons,
    List.length_nil] at hlen
  refine seg_recipe_real X Y segs hM hU hodd ?_ hfl hdl hlast
  rw [hL]
  exact t8_list _ _ m Ld Ls l6 l5 l4 l3 l2 l1 l0 (by omega) hm hLd (by omega) hd hs h6 h5 h4 h3 h2
    h1 h0
theorem real_1132 (X Y : Multiset ℕ) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hp : Multiset.card (oddPart X) % 2 = 1) (hr : Multiset.card (evenPart X) % 2 = 1)
    (hq : Multiset.card (oddPart Y) % 2 = 1) (hs : Multiset.card (evenPart Y) % 2 = 0)
    (h1 : (Multiset.card (evenPart X) + Multiset.card (evenPart Y)) % 4 = 1)
    (h5 : 5 ≤ Multiset.card (evenPart X) + Multiset.card (evenPart Y)) : Real X Y := by
  obtain ⟨Xo, Xe, eX, lXo, lXe, mXo, mXe⟩ := parts X hX
  obtain ⟨Yo, Ye, eY, lYo, lYe, mYo, mYe⟩ := parts Y hY
  have cX := card_split X
  have cY := card_split Y
  set m := (Multiset.card (evenPart X) + Multiset.card (evenPart Y)) / 4 - 1 with hmd
  obtain ⟨xo, Xo', rfl, lXo'⟩ := cons_of_len (l := Xo) (by omega)
  obtain ⟨yo, Yo', rfl, lYo'⟩ := cons_of_len (l := Yo) (by omega)
  obtain ⟨xe1, Xe1, rfl, lXe1⟩ := cons_of_len (l := Xe) (by omega)
  have pXo : ∀ x ∈ Xo', x % 2 = 1 := fun x h => mXo x (by simp [h])
  have pYo : ∀ x ∈ Yo', x % 2 = 1 := fun x h => mYo x (by simp [h])
  have hodd : ∀ x ∈ Xo' ++ Yo', x % 2 = 1 := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact pXo x h
    · exact pYo x h
  by_cases hr5 : 5 ≤ Multiset.card (evenPart X)
  · obtain ⟨xe2, Xe2, rfl, lXe2⟩ := cons_of_len (l := Xe1) (by omega)
    obtain ⟨xe3, Xe3, rfl, lXe3⟩ := cons_of_len (l := Xe2) (by omega)
    obtain ⟨xe4, Xe4, rfl, lXe4⟩ := cons_of_len (l := Xe3) (by omega)
    obtain ⟨xe5, Xe5, rfl, lXe5⟩ := cons_of_len (l := Xe4) (by omega)
    refine seg_t8_real X Y [(true, Xe5), (false, Ye), (true, Xo'), (false, Yo'),
        (true, [xe1, xe2, xo, xe3, xe4, xe5]), (false, [yo])] m (Xe5 ++ Ye) (Xo' ++ Yo')
        xe1 xe2 xo xe3 xe4 xe5 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) (by simp; omega) ?_ hodd
        (mXe _ (by simp)) (mXe _ (by simp)) (mXo _ (by simp)) (mXe _ (by simp)) (mXe _ (by simp))
        (mXe _ (by simp)).1 (mYo _ (by simp)) ?_ ?_ (by simp)
    · rw [← eX]; simp only [segM, if_true, Bool.false_eq_true, if_false]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · rw [← eY]; simp only [segU, if_true, Bool.false_eq_true, if_false, Bool.not_false,
        Bool.not_true]
      apply coe_perm
      exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
    · intro x hx; rcases List.mem_append.1 hx with h | h
      · exact mXe x (by simp [h])
      · exact mYe x h
    · intro s hs h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
    · intro s hs
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
  · by_cases hr3 : 3 ≤ Multiset.card (evenPart X)
    · obtain ⟨xe2, Xe2, rfl, lXe2⟩ := cons_of_len (l := Xe1) (by omega)
      obtain ⟨xe3, Xe3, rfl, lXe3⟩ := cons_of_len (l := Xe2) (by omega)
      have h0 : Xe3 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      obtain ⟨ye1, Ye1, rfl, lYe1⟩ := cons_of_len (l := Ye) (by omega)
      obtain ⟨ye2, Ye2, rfl, lYe2⟩ := cons_of_len (l := Ye1) (by omega)
      refine seg_t8_real X Y [(false, Ye2), (true, Xo'), (false, Yo'),
          (true, [xe1, xe2, xo, xe3]), (false, [ye1, ye2, yo])] m Ye2 (Xo' ++ Yo')
          xe1 xe2 xo xe3 ye1 ye2 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) (by omega)
          (fun x h => mYe x (by simp [h])) hodd
          (mXe _ (by simp)) (mXe _ (by simp)) (mXo _ (by simp)) (mXe _ (by simp)) (mYe _ (by simp))
          (mYe _ (by simp)).1 (mYo _ (by simp)) ?_ ?_ (by simp)
      · rw [← eX]; simp only [segM, if_true, Bool.false_eq_true, if_false]
        apply coe_perm
        exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
      · rw [← eY]; simp only [segU, if_true, Bool.false_eq_true, if_false, Bool.not_false,
          Bool.not_true]
        apply coe_perm
        exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
      · intro s hs h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
      · intro s hs
        simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
    · have h0 : Xe1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0
      obtain ⟨ye1, Ye1, rfl, lYe1⟩ := cons_of_len (l := Ye) (by omega)
      obtain ⟨ye2, Ye2, rfl, lYe2⟩ := cons_of_len (l := Ye1) (by omega)
      obtain ⟨ye3, Ye3, rfl, lYe3⟩ := cons_of_len (l := Ye2) (by omega)
      obtain ⟨ye4, Ye4, rfl, lYe4⟩ := cons_of_len (l := Ye3) (by omega)
      refine seg_t8_real X Y [(false, Ye4), (true, Xo'), (false, Yo'), (false, [ye1, ye2]),
          (true, [xo, xe1]), (false, [ye3, ye4, yo])] m Ye4 (Xo' ++ Yo')
          ye1 ye2 xo xe1 ye3 ye4 yo ?_ ?_ (by omega) (by simp [segL]) (by omega) (by omega)
          (fun x h => mYe x (by simp [h])) hodd
          (mYe _ (by simp)) (mYe _ (by simp)) (mXo _ (by simp)) (mXe _ (by simp)) (mYe _ (by simp))
          (mYe _ (by simp)).1 (mYo _ (by simp)) ?_ ?_ (by simp)
      · rw [← eX]; simp only [segM, if_true, Bool.false_eq_true, if_false]
        apply coe_perm
        exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
      · rw [← eY]; simp only [segU, if_true, Bool.false_eq_true, if_false, Bool.not_false,
          Bool.not_true]
        apply coe_perm
        exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
      · intro s hs h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.length_cons, List.length_nil] at h ⊢ <;> first | omega | exact absurd h (by decide)
      · intro s hs
        simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5

namespace D5
open Finset D4
private def CertP (A B : Multiset ℕ) (Q : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ (N la lb : ℕ) (Ca Cb : Finset ℕ) (cnt : ℕ → ℕ) (K : ℕ → Finset ℕ),
    Q N la lb ∧ N = 1 + Multiset.card A + Multiset.card B + A.sum + B.sum ∧
    Ca.val.map cnt = A ∧ Cb.val.map cnt = B ∧
    la ≤ N ∧ lb ≤ N ∧ la ≠ lb ∧ Disjoint Ca Cb ∧ la ∉ Ca ∧ la ∉ Cb ∧ lb ∉ Ca ∧ lb ∉ Cb ∧
    (∀ c ∈ Ca ∪ Cb, c ≤ N) ∧
    (∀ c ∈ Ca ∪ Cb, ∀ y ∈ K c, y ≤ N ∧ y ∉ Ca ∪ Cb ∧ y ≠ la ∧ y ≠ lb) ∧
    (∀ c ∈ Ca ∪ Cb, ∀ c' ∈ Ca ∪ Cb, c ≠ c' → Disjoint (K c) (K c')) ∧
    (∀ c ∈ Ca ∪ Cb, (K c).card = cnt c) ∧
    (∀ δ, 1 ≤ δ → δ ≤ N → Nat.dist la lb = δ ∨ (∃ c ∈ Ca, Nat.dist la c = δ) ∨
      (∃ c ∈ Cb, Nat.dist lb c = δ) ∨ ∃ c ∈ Ca ∪ Cb, ∃ y ∈ K c, Nat.dist c y = δ)
theorem certP_mono {A B : Multiset ℕ} {Q Q' : ℕ → ℕ → ℕ → Prop}
    (h : ∀ N la lb, Q N la lb → Q' N la lb) (hc : CertP A B Q) : CertP A B Q' := by
  obtain ⟨N, la, lb, Ca, Cb, cnt, K, hQ, rest⟩ := hc
  exact ⟨N, la, lb, Ca, Cb, cnt, K, h _ _ _ hQ, rest⟩
theorem certP_swap {A B : Multiset ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hc : CertP A B Q) :
    CertP B A (fun N la lb => Q N lb la) := by
  obtain ⟨N, la, lb, Ca, Cb, cnt, K, hQ, hN, hA, hB, hla, hlb, hne, hdis, h1, h2, h3, h4, hC, hK,
    hKd, hKc, hcov⟩ := hc
  refine ⟨N, lb, la, Cb, Ca, cnt, K, hQ, by rw [hN]; ring, hB, hA, hlb, hla, hne.symm,
    hdis.symm, h4, h3, h2, h1, by rwa [union_comm], ?_, by rwa [union_comm], by rwa [union_comm], ?_⟩
  · intro c hc y hy
    rw [union_comm] at hc
    obtain ⟨a1, a2, a3, a4⟩ := hK c hc y hy
    exact ⟨a1, by rwa [union_comm], a4, a3⟩
  · intro δ d1 d2
    rcases hcov δ d1 d2 with h | h | h | ⟨c, hc, y, hy, hd⟩
    · exact Or.inl (by rw [Nat.dist_comm]; exact h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨c, by rwa [union_comm], y, hy, hd⟩))
theorem dist_compl (N x y : ℕ) (hx : x ≤ N) (hy : y ≤ N) : Nat.dist (N - x) (N - y) = Nat.dist x y := by
  unfold Nat.dist; omega
theorem map_compl (N : ℕ) (C : Finset ℕ) (cnt : ℕ → ℕ) (hC : ∀ c ∈ C, c ≤ N) :
    (C.image (N - ·)).val.map (fun c => cnt (N - c)) = C.val.map cnt := by
  rw [Finset.image_val_of_injOn (fun x hx y hy h => by
    have := hC x hx; have := hC y hy; omega)]
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro c hc
  simp only [Function.comp]
  congr 1; have := hC c hc; omega
theorem certP_compl {A B : Multiset ℕ} {Q : ℕ → ℕ → ℕ → Prop} (hc : CertP A B Q) :
    CertP A B (fun N la lb => la ≤ N ∧ lb ≤ N ∧ Q N (N - la) (N - lb)) := by
  obtain ⟨N, la, lb, Ca, Cb, cnt, K, hQ, hN, hA, hB, hla, hlb, hne, hdis, h1, h2, h3, h4, hC, hK,
    hKd, hKc, hcov⟩ := hc
  have hCa : ∀ c ∈ Ca, c ≤ N := fun c h => hC c (mem_union_left _ h)
  have hCb : ∀ c ∈ Cb, c ≤ N := fun c h => hC c (mem_union_right _ h)
  have mimg : ∀ (D : Finset ℕ), (∀ c ∈ D, c ≤ N) → ∀ x, x ∈ D.image (N - ·) ↔ x ≤ N ∧ N - x ∈ D := by
    intro D hD x
    simp only [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; have := hD c hc; exact ⟨by omega, by rwa [show N - (N - c) = c by omega]⟩
    · rintro ⟨hx, hc⟩; exact ⟨N - x, hc, by omega⟩
  have mA := mimg Ca hCa
  have mB := mimg Cb hCb
  have mU : ∀ x, x ∈ Ca.image (N - ·) ∪ Cb.image (N - ·) ↔ x ≤ N ∧ N - x ∈ Ca ∪ Cb := by
    intro x; rw [mem_union, mA, mB, mem_union]; tauto
  let K' : ℕ → Finset ℕ := fun c => (K (N - c)).image (N - ·)
  have mK : ∀ c ∈ Ca ∪ Cb, ∀ y, y ∈ K' (N - c) ↔ y ≤ N ∧ N - y ∈ K c := by
    intro c hc y
    have hcN := hC c hc
    simp only [K', show N - (N - c) = c by omega, mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; have := (hK c hc z hz).1
      exact ⟨by omega, by rwa [show N - (N - z) = z by omega]⟩
    · rintro ⟨hy, hz⟩; exact ⟨N - y, hz, by omega⟩
  refine ⟨N, N - la, N - lb, Ca.image (N - ·), Cb.image (N - ·), fun c => cnt (N - c), K',
    ⟨by omega, by omega, by rwa [show N - (N - la) = la by omega, show N - (N - lb) = lb by omega]⟩,
    hN, by rw [map_compl N Ca cnt hCa, hA], by rw [map_compl N Cb cnt hCb, hB], by omega, by omega,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]; intro x hx hx'
    rw [mA] at hx; rw [mB] at hx'
    exact disjoint_left.1 hdis hx.2 hx'.2
  · rw [mA]; rintro ⟨-, h⟩; rw [show N - (N - la) = la by omega] at h; exact h1 h
  · rw [mB]; rintro ⟨-, h⟩; rw [show N - (N - la) = la by omega] at h; exact h2 h
  · rw [mA]; rintro ⟨-, h⟩; rw [show N - (N - lb) = lb by omega] at h; exact h3 h
  · rw [mB]; rintro ⟨-, h⟩; rw [show N - (N - lb) = lb by omega] at h; exact h4 h
  · intro c hc; exact ((mU c).1 hc).1
  · intro c hc y hy
    obtain ⟨hcN, hc'⟩ := (mU c).1 hc
    have hy' : y ∈ K' (N - (N - c)) := by rwa [show N - (N - c) = c by omega]
    obtain ⟨hyN, hz⟩ := (mK _ hc' y).1 hy'
    obtain ⟨z1, z2, z3, z4⟩ := hK _ hc' _ hz
    refine ⟨hyN, ?_, by omega, by omega⟩
    rw [mU]; rintro ⟨-, h⟩; exact z2 h
  · intro c hc c' hc' hne'
    obtain ⟨hcN, hc1⟩ := (mU c).1 hc
    obtain ⟨hcN', hc1'⟩ := (mU c').1 hc'
    rw [disjoint_left]; intro y hy hy'
    have e1 : y ∈ K' (N - (N - c)) := by rwa [show N - (N - c) = c by omega]
    have e2 : y ∈ K' (N - (N - c')) := by rwa [show N - (N - c') = c' by omega]
    rw [mK _ hc1] at e1; rw [mK _ hc1'] at e2
    exact disjoint_left.1 (hKd _ hc1 _ hc1' (by omega)) e1.2 e2.2
  · intro c hc
    obtain ⟨hcN, hc1⟩ := (mU c).1 hc
    simp only [K']
    rw [card_image_of_injOn (fun x hx y hy h => by
      have := (hK _ hc1 x hx).1; have := (hK _ hc1 y hy).1; omega)]
    exact hKc _ hc1
  · intro δ d1 d2
    rcases hcov δ d1 d2 with h | ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩ | ⟨c, hc, y, hy, hd⟩
    · exact Or.inl (by rw [dist_compl N _ _ hla hlb]; exact h)
    · refine Or.inr (Or.inl ⟨N - c, (mA _).2 ⟨by omega, by rwa [show N - (N - c) = c by
        have := hCa c hc; omega]⟩, ?_⟩)
      rw [dist_compl N _ _ hla (hCa c hc)]; exact hd
    · refine Or.inr (Or.inr (Or.inl ⟨N - c, (mB _).2 ⟨by omega, by rwa [show N - (N - c) = c by
        have := hCb c hc; omega]⟩, ?_⟩))
      rw [dist_compl N _ _ hlb (hCb c hc)]; exact hd
    · have hcN := hC c hc
      have hyN := (hK c hc y hy).1
      refine Or.inr (Or.inr (Or.inr ⟨N - c, (mU _).2 ⟨by omega, by
        rwa [show N - (N - c) = c by omega]⟩, N - y, (mK c hc _).2 ⟨by omega, by
        rwa [show N - (N - y) = y by omega]⟩, ?_⟩))
      rw [dist_compl N _ _ hcN hyN]; exact hd
theorem real_certP {X Y : Multiset ℕ} (h : Real X Y) :
    CertP X Y (fun N la lb => la = 0 ∧ lb = N) := by
  obtain ⟨N, C, S, cnt, K, hN, hSC, hX, hY, hC, hK, hKd, hKc, hcov⟩ := h
  have hU : S ∪ (C \ S) = C := union_sdiff_of_subset hSC
  have hNpos : 0 < N := by omega
  refine ⟨N, 0, N, S, C \ S, cnt, K, ⟨rfl, rfl⟩, hN, hX, hY, by omega, le_rfl, by omega,
    disjoint_sdiff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := hC 0 (hSC h); omega
  · intro h; have := hC 0 (mem_sdiff.1 h).1; omega
  · intro h; have := hC N (hSC h); omega
  · intro h; have := hC N (mem_sdiff.1 h).1; omega
  · rw [hU]; intro c hc; exact (hC c hc).2.le
  · rw [hU]; intro c hc y hy
    obtain ⟨y1, y2, y3⟩ := hK c hc y hy
    exact ⟨y2.le, y3, by omega, by omega⟩
  · rw [hU]; exact hKd
  · rw [hU]; exact hKc
  · rw [hU]; intro δ d1 d2
    rcases hcov δ d1 d2 with h | ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩ | ⟨c, hc, y, hy, hd⟩
    · exact Or.inl (by unfold Nat.dist; omega)
    · refine Or.inr (Or.inr (Or.inl ⟨c, hc, ?_⟩))
      have := hC c (mem_sdiff.1 hc).1; unfold Nat.dist; omega
    · exact Or.inr (Or.inl ⟨c, hc, by unfold Nat.dist; omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, y, hy, hd⟩))
theorem real_cert0 {X Y : Multiset ℕ} (h : Real X Y) :
    CertP X Y (fun _ la _ => la = 0) ∧ CertP Y X (fun _ la _ => la = 0) := by
  have h1 := real_certP h
  refine ⟨certP_mono (fun _ _ _ h => h.1) h1, ?_⟩
  have h2 := certP_swap (certP_compl h1)
  exact certP_mono (fun N la lb h => by obtain ⟨-, h2, -, h4⟩ := h; omega) h2
end D5
namespace D5
open Finset D4
theorem certP_zeros {A B : Multiset ℕ} (hc : CertP A B (fun _ la _ => la = 0)) (e : ℕ) :
    CertP (A + Multiset.replicate e 0) B (fun _ la _ => la = 0) := by
  obtain ⟨N, la, lb, Ca, Cb, cnt, K, hQ, hN, hA, hB, hla, hlb, hne, hdis, h1, h2, h3, h4, hC, hK,
    hKd, hKc, hcov⟩ := hc
  subst hQ
  have hCa : ∀ c ∈ Ca, c ≤ N := fun c h => hC c (mem_union_left _ h)
  have hCb : ∀ c ∈ Cb, c ≤ N := fun c h => hC c (mem_union_right _ h)
  set E := Ioc N (N + e) with hEd
  have hdE : Disjoint Ca E := disjoint_left.2 fun x hx hx' => by
    have := hCa x hx; simp [E] at hx'; omega
  let cnt' : ℕ → ℕ := fun c => if N < c then 0 else cnt c
  let K' : ℕ → Finset ℕ := fun c => if N < c then ∅ else K c
  have hU : ∀ c, c ∈ (Ca ∪ E) ∪ Cb ↔ c ∈ Ca ∪ Cb ∨ (N < c ∧ c ≤ N + e) := by
    intro c; simp only [mem_union, E, mem_Ioc]; tauto
  have hKold : ∀ c ∈ Ca ∪ Cb, K' c = K c := fun c hc => by
    simp only [K']; rw [if_neg (by have := hC c hc; omega)]
  refine ⟨N + e, 0, lb, Ca ∪ E, Cb, cnt', K', rfl, ?_, ?_, ?_, by omega, by omega, hne, ?_,
    ?_, h2, ?_, h4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN]; simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
      Multiset.sum_replicate, smul_zero, add_zero]; ring
  · rw [← disjUnion_eq_union _ _ hdE, disjUnion_val, Multiset.map_add, ← hA]
    congr 1
    · apply Multiset.map_congr rfl; intro c hc
      simp only [cnt']; rw [if_neg (by have := hCa c hc; omega)]
    · rw [Multiset.eq_replicate]; constructor
      · simp [E]
      · intro b hb; obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
        simp only [cnt']; rw [if_pos (by simp [E] at hc; omega)]
  · rw [← hB]; apply Multiset.map_congr rfl; intro c hc
    simp only [cnt']; rw [if_neg (by have := hCb c hc; omega)]
  · rw [disjoint_union_left]; refine ⟨hdis, disjoint_left.2 fun x hx hx' => ?_⟩
    have := hCb x hx'; simp [E] at hx; omega
  · rw [mem_union]; rintro (h | h)
    · exact h1 h
    · simp only [E, mem_Ioc] at h; omega
  · rw [mem_union]; rintro (h | h)
    · exact h3 h
    · simp only [E, mem_Ioc] at h; omega
  · intro c hc; rcases (hU c).1 hc with h | h
    · have := hC c h; omega
    · omega
  · intro c hc y hy
    rcases (hU c).1 hc with h | h
    · rw [hKold c h] at hy
      obtain ⟨y1, y2, y3, y4⟩ := hK c h y hy
      refine ⟨by omega, ?_, y3, y4⟩
      rw [hU]; rintro (h' | h')
      · exact y2 h'
      · omega
    · simp only [K'] at hy; rw [if_pos h.1] at hy; simp at hy
  · intro c hc c' hc' hne'
    rcases (hU c).1 hc with h | h
    · rcases (hU c').1 hc' with h' | h'
      · rw [hKold c h, hKold c' h']; exact hKd c h c' h' hne'
      · simp only [K']; rw [if_pos h'.1]; exact disjoint_empty_right _
    · simp only [K']; rw [if_pos h.1]; exact disjoint_empty_left _
  · intro c hc
    rcases (hU c).1 hc with h | h
    · rw [hKold c h, hKc c h]; simp only [cnt']; rw [if_neg (by have := hC c h; omega)]
    · simp only [K', cnt']; rw [if_pos h.1, if_pos h.1]; rfl
  · intro δ d1 d2
    by_cases hδ : δ ≤ N
    · rcases hcov δ d1 hδ with h | ⟨c, hc, hd⟩ | h | ⟨c, hc, y, hy, hd⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨c, mem_union_left _ hc, hd⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨c, (hU c).2 (Or.inl hc), y, ?_, hd⟩))
        rw [hKold c hc]; exact hy
    · refine Or.inr (Or.inl ⟨δ, mem_union_right _ (by simp [E]; omega), ?_⟩)
      unfold Nat.dist; omega
theorem certP_branch {A B : Multiset ℕ} (hc : CertP A B (fun _ la _ => la = 0)) (t : ℕ) :
    CertP (A + {t}) B (fun _ _ _ => True) := by
  obtain ⟨N, la, lb, Ca, Cb, cnt, K, hQ, hN, hA, hB, hla, hlb, hne, hdis, h1, h2, h3, h4, hC, hK,
    hKd, hKc, hcov⟩ := hc
  subst hQ
  have hCa : ∀ c ∈ Ca, c ≤ N := fun c h => hC c (mem_union_left _ h)
  have hCb : ∀ c ∈ Cb, c ≤ N := fun c h => hC c (mem_union_right _ h)
  set M := N + 1 with hM
  have mimg : ∀ (D : Finset ℕ), (∀ c ∈ D, c ≤ N) → ∀ x, x ∈ D.image (M - ·) ↔
      1 ≤ x ∧ x ≤ M ∧ M - x ∈ D := by
    intro D hD x
    simp only [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; have := hD c hc
      exact ⟨by omega, by omega, by rwa [show M - (M - c) = c by omega]⟩
    · rintro ⟨hx1, hx, hc⟩; exact ⟨M - x, hc, by omega⟩
  have mA := mimg Ca hCa
  have mB := mimg Cb hCb
  let Ca' := insert 0 (Ca.image (M - ·))
  let Cb' := Cb.image (M - ·)
  have mA' : ∀ x, x ∈ Ca' ↔ x = 0 ∨ (1 ≤ x ∧ x ≤ M ∧ M - x ∈ Ca) := by
    intro x; simp only [Ca', mem_insert, mA]
  have mU : ∀ x, x ∈ Ca' ∪ Cb' ↔ x = 0 ∨ (1 ≤ x ∧ x ≤ M ∧ M - x ∈ Ca ∪ Cb) := by
    intro x; rw [mem_union, mA', show x ∈ Cb' ↔ _ from mB x, mem_union]; tauto
  let cnt' : ℕ → ℕ := fun c => if c = 0 then t else cnt (M - c)
  let K' : ℕ → Finset ℕ := fun c => if c = 0 then Ioc M (M + t) else (K (M - c)).image (M - ·)
  have mK : ∀ c, 1 ≤ c → c ≤ M → M - c ∈ Ca ∪ Cb → ∀ y, y ∈ K' c ↔ 1 ≤ y ∧ y ≤ M ∧ M - y ∈ K (M - c) := by
    intro c hc1 hcM hc y
    simp only [K', show c ≠ 0 by omega, if_false, mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; have := (hK _ hc z hz).1
      exact ⟨by omega, by omega, by rwa [show M - (M - z) = z by omega]⟩
    · rintro ⟨hy1, hy, hz⟩; exact ⟨M - y, hz, by omega⟩
  have hnot0 : (0 : ℕ) ∉ Ca.image (M - ·) := by rw [mA]; omega
  refine ⟨M + t, M, M - lb, Ca', Cb', cnt', K', trivial, ?_, ?_, ?_, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Multiset.card_add, Multiset.card_singleton, Multiset.sum_add,
      Multiset.sum_singleton, hM]; omega
  · simp only [Ca']
    rw [insert_val_of_notMem hnot0, Multiset.map_cons]
    have : (Ca.image (M - ·)).val.map cnt' = A := by
      rw [← hA, Finset.image_val_of_injOn (fun x hx y hy h => by
        have := hCa x hx; have := hCa y hy; omega), Multiset.map_map]
      apply Multiset.map_congr rfl; intro c hc
      have := hCa c hc
      simp only [Function.comp, cnt']; rw [if_neg (by omega), show M - (M - c) = c by omega]
    rw [this]; simp only [cnt', if_pos rfl]
    rw [add_comm, Multiset.singleton_add]
  · rw [← hB, Finset.image_val_of_injOn (fun x hx y hy h => by
        have := hCb x hx; have := hCb y hy; omega), Multiset.map_map]
    apply Multiset.map_congr rfl; intro c hc
    have := hCb c hc
    simp only [Function.comp, cnt']; rw [if_neg (by omega), show M - (M - c) = c by omega]
  · rw [disjoint_left]; intro x hx hx'
    rw [mA'] at hx; rw [show x ∈ Cb' ↔ _ from mB x] at hx'
    rcases hx with h | h
    · omega
    · exact disjoint_left.1 hdis h.2.2 hx'.2.2
  · rw [mA']; rintro (h | h)
    · omega
    · rw [show M - M = 0 by omega] at h
      exact h1 (by have := h.2.2; rwa [← show (0:ℕ) = 0 from rfl] at this)
  · rw [show M ∈ Cb' ↔ _ from mB M]; rintro ⟨-, -, h⟩; rw [show M - M = 0 by omega] at h; exact h2 h
  · rw [mA']; rintro (h | h)
    · have : lb = M := by omega
      omega
    · rw [show M - (M - lb) = lb by omega] at h; exact h3 h.2.2
  · rw [show M - lb ∈ Cb' ↔ _ from mB _]; rintro ⟨-, -, h⟩
    rw [show M - (M - lb) = lb by omega] at h; exact h4 h
  · intro c hc; rcases (mU c).1 hc with h | h
    · omega
    · omega
  · intro c hc y hy
    rcases (mU c).1 hc with h | ⟨hc1, hcM, hc'⟩
    · subst h
      simp only [K', if_pos rfl, mem_Ioc] at hy
      refine ⟨by omega, ?_, by omega, by omega⟩
      rw [mU]; rintro (h' | ⟨-, h', -⟩) <;> omega
    · obtain ⟨y1, y2, y3⟩ := (mK c hc1 hcM hc' y).1 hy
      obtain ⟨z1, z2, z3, z4⟩ := hK _ hc' _ y3
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [mU]; rintro (h' | ⟨-, -, h'⟩)
        · omega
        · exact z2 h'
      · intro h'; exact z3 (by omega)
      · intro h'; exact z4 (by omega)
  · intro c hc c' hc' hne'
    rw [disjoint_left]; intro y hy hy'
    rcases (mU c).1 hc with h | ⟨hc1, hcM, hc1'⟩ <;> rcases (mU c').1 hc' with h' | ⟨hc2, hcM', hc2'⟩
    · omega
    · subst h; simp only [K', if_pos rfl, mem_Ioc] at hy
      have := ((mK c' hc2 hcM' hc2' y).1 hy').2.1; omega
    · subst h'; simp only [K', if_pos rfl, mem_Ioc] at hy'
      have := ((mK c hc1 hcM hc1' y).1 hy).2.1; omega
    · have e1 := ((mK c hc1 hcM hc1' y).1 hy).2.2
      have e2 := ((mK c' hc2 hcM' hc2' y).1 hy').2.2
      exact disjoint_left.1 (hKd _ hc1' _ hc2' (by omega)) e1 e2
  · intro c hc
    rcases (mU c).1 hc with h | ⟨hc1, hcM, hc'⟩
    · subst h; simp [K', cnt']
    · simp only [K', cnt', show c ≠ 0 by omega, if_false]
      rw [card_image_of_injOn (fun x hx y hy h => by
        have := (hK _ hc' x hx).1; have := (hK _ hc' y hy).1; omega)]
      exact hKc _ hc'
  · intro δ d1 d2
    by_cases hδ : δ ≤ N
    · rcases hcov δ d1 hδ with h | ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩ | ⟨c, hc, y, hy, hd⟩
      · left; rw [← h]; unfold Nat.dist; omega
      · have := hCa c hc
        refine Or.inr (Or.inl ⟨M - c, (mA' _).2 (Or.inr ⟨by omega, by omega, by
          rwa [show M - (M - c) = c by omega]⟩), ?_⟩)
        rw [← hd]; unfold Nat.dist; omega
      · have := hCb c hc
        refine Or.inr (Or.inr (Or.inl ⟨M - c, (mB _).2 ⟨by omega, by omega, by
          rwa [show M - (M - c) = c by omega]⟩, ?_⟩))
        rw [← hd]; unfold Nat.dist; omega
      · have hcN := hC c hc
        have hyN := (hK c hc y hy).1
        refine Or.inr (Or.inr (Or.inr ⟨M - c, (mU _).2 (Or.inr ⟨by omega, by omega, by
          rwa [show M - (M - c) = c by omega]⟩), M - y, ?_, ?_⟩))
        · rw [mK _ (by omega) (by omega) (by rwa [show M - (M - c) = c by omega])]
          exact ⟨by omega, by omega, by
            rwa [show M - (M - y) = y by omega, show M - (M - c) = c by omega]⟩
        · rw [← hd]; unfold Nat.dist; omega
    · by_cases hδM : δ = M
      · exact Or.inr (Or.inl ⟨0, (mA' 0).2 (Or.inl rfl), by unfold Nat.dist; omega⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨0, (mU 0).2 (Or.inl rfl), δ, ?_, by unfold Nat.dist; omega⟩))
        simp only [K', if_pos rfl, mem_Ioc]; omega
end D5
namespace D5
open Finset D4
set_option maxHeartbeats 1600000 in
theorem cert_label {V : Type} [Fintype V] [DecidableEq V] (Adj : V → V → Prop)
    (a b : V) (hab : a ≠ b) (hAdj : Adj a b) (Ca Cb : Finset V)
    (haC : a ∉ Ca ∧ a ∉ Cb) (hbC : b ∉ Ca ∧ b ∉ Cb) (hdis : Disjoint Ca Cb)
    (hCa : ∀ u ∈ Ca, Adj a u) (hCb : ∀ u ∈ Cb, Adj b u) (p : V → V)
    (hp : ∀ v, v ≠ a → v ≠ b → v ∉ Ca → v ∉ Cb → (p v ∈ Ca ∨ p v ∈ Cb) ∧ Adj (p v) v)
    {Q : ℕ → ℕ → ℕ → Prop}
    (hcert : CertP (Ca.val.map fun u =>
        (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card)
      (Cb.val.map fun u =>
        (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card) Q) :
    ∃ N : ℕ, N = 1 + Ca.card + Cb.card +
        (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb).card ∧
      ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ N) ∧
        ∀ δ, 1 ≤ δ → δ ≤ N → ∃ x y, Adj x y ∧ Nat.dist (f x) (f y) = δ := by
  classical
  set ℓ : V → ℕ := fun u =>
    (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card with hℓ
  obtain ⟨N, la, lb, LA, LB, cnt, K, -, hN, hA, hB, hla, hlb, hne, hLdis, h1, h2, h3, h4, hC, hK,
    hKd, hKc, hcov⟩ := hcert
  obtain ⟨ga, hga1, hga2, hga3⟩ := exists_match Ca ℓ LA cnt hA.symm
  obtain ⟨gb, hgb1, hgb2, hgb3⟩ := exists_match Cb ℓ LB cnt hB.symm
  have hleaves : (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb).card =
      (Cb.val.map ℓ).sum + (Ca.val.map ℓ).sum := by
    change _ = ∑ u ∈ Cb, ℓ u + ∑ u ∈ Ca, ℓ u
    rw [← sum_union hdis.symm]
    rw [card_eq_sum_card_fiberwise (f := p) (t := Cb ∪ Ca)]
    · refine sum_congr rfl fun u _ => ?_
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, ℓ, and_assoc]
    · intro v hv
      rw [Finset.mem_coe, mem_filter] at hv
      obtain ⟨-, h1', h2', h3', h4'⟩ := hv
      rcases (hp v h1' h2' h3' h4').1 with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ h
  refine ⟨N, ?_, ?_⟩
  · rw [hN, hleaves]
    simp only [Multiset.card_map, Finset.card_val]
    omega
  let isCh : V → Prop := fun u => u ∈ Ca ∨ u ∈ Cb
  let isR : V → Prop := fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb
  let lab : V → ℕ := fun u => if u ∈ Cb then gb u else ga u
  have hlabCb : ∀ u ∈ Cb, lab u = gb u := fun u hu => by simp [lab, hu]
  have hlabCa : ∀ u ∈ Ca, lab u = ga u := fun u hu => by
    have : u ∉ Cb := disjoint_left.1 hdis hu
    simp [lab, this]
  have hlabU : ∀ u, isCh u → lab u ∈ LA ∪ LB := by
    intro u hu; rcases hu with hu | hu
    · rw [hlabCa u hu]; exact mem_union_left _ (hga1 u hu).1
    · rw [hlabCb u hu]; exact mem_union_right _ (hgb1 u hu).1
  have hlabc : ∀ u, isCh u → cnt (lab u) = ℓ u := by
    intro u hu; rcases hu with hu | hu
    · rw [hlabCa u hu]; exact (hga1 u hu).2
    · rw [hlabCb u hu]; exact (hgb1 u hu).2
  have hlabi : ∀ u v, isCh u → isCh v → lab u = lab v → u = v := by
    intro u v hu hv huv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hlabCa u hu, hlabCa v hv] at huv; exact hga2 u hu v hv huv
    · rw [hlabCa u hu, hlabCb v hv] at huv
      exact absurd (huv ▸ (hgb1 v hv).1) (disjoint_left.1 hLdis (hga1 u hu).1)
    · rw [hlabCb u hu, hlabCa v hv] at huv
      exact absurd (huv ▸ (hgb1 u hu).1) (disjoint_left.1 hLdis (hga1 v hv).1)
    · rw [hlabCb u hu, hlabCb v hv] at huv; exact hgb2 u hu v hv huv
  let L : V → Finset V := fun u => univ.filter fun v => isR v ∧ p v = u
  have hbij : ∀ u, ∃ φ : V → ℕ, isCh u → ((∀ x ∈ L u, φ x ∈ K (lab u)) ∧
      (∀ x ∈ L u, ∀ y ∈ L u, φ x = φ y → x = y) ∧ ∀ z ∈ K (lab u), ∃ x ∈ L u, φ x = z) := by
    intro u
    by_cases hu : isCh u
    · obtain ⟨φ, hφ⟩ := exists_bij (L u) (K (lab u)) (by
        rw [hKc _ (hlabU u hu), hlabc u hu]; simp only [L, isR, ℓ, and_assoc])
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose ψ hψ using hbij
  let f : V → ℕ := fun v =>
    if v = a then la else if v = b then lb else if isCh v then lab v else ψ (p v) v
  have fa : f a = la := by simp [f]
  have fb : f b = lb := by simp [f, hab.symm]
  have fC : ∀ v, isCh v → f v = lab v := by
    intro v hv
    have h1' : v ≠ a := by rintro rfl; rcases hv with h | h <;> simp_all
    have h2' : v ≠ b := by rintro rfl; rcases hv with h | h <;> simp_all
    simp [f, h1', h2', hv]
  have hR : ∀ v, isR v → isCh (p v) ∧ v ∈ L (p v) := by
    intro v hv
    obtain ⟨h1', h2', h3', h4'⟩ := hv
    exact ⟨(hp v h1' h2' h3' h4').1, by simp [L, isR, h1', h2', h3', h4']⟩
  have fRe : ∀ v, isR v → f v = ψ (p v) v := by
    intro v hv
    obtain ⟨h1', h2', h3', h4'⟩ := hv
    have hch : ¬ isCh v := by rintro (h | h) <;> contradiction
    simp [f, h1', h2', hch]
  have fR : ∀ v, isR v → f v ∈ K (lab (p v)) := by
    intro v hv
    rw [fRe v hv]
    exact (hψ _ (hR v hv).1).1 v (hR v hv).2
  have cases4 : ∀ v, v = a ∨ v = b ∨ isCh v ∨ isR v := by
    intro v
    by_cases h1' : v = a; · exact Or.inl h1'
    by_cases h2' : v = b; · exact Or.inr (Or.inl h2')
    by_cases h3' : v ∈ Ca; · exact Or.inr (Or.inr (Or.inl (Or.inl h3')))
    by_cases h4' : v ∈ Cb; · exact Or.inr (Or.inr (Or.inl (Or.inr h4')))
    exact Or.inr (Or.inr (Or.inr ⟨h1', h2', h3', h4'⟩))
  have val : ∀ v, (v = a ∧ f v = la) ∨ (v = b ∧ f v = lb) ∨ (isCh v ∧ f v ∈ LA ∪ LB) ∨
      (isR v ∧ ∃ c ∈ LA ∪ LB, f v ∈ K c) := by
    intro v
    rcases cases4 v with h | h | h | h
    · exact Or.inl ⟨h, h ▸ fa⟩
    · exact Or.inr (Or.inl ⟨h, h ▸ fb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, (fC v h).symm ▸ hlabU v h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, _, hlabU _ (hR v h).1, fR v h⟩))
  have laU : la ∉ LA ∪ LB := by rw [mem_union]; rintro (h | h); exact h1 h; exact h2 h
  have lbU : lb ∉ LA ∪ LB := by rw [mem_union]; rintro (h | h); exact h3 h; exact h4 h
  refine ⟨f, ?_, ?_, ?_⟩
  · have toA : ∀ y, f y = la → y = a := by
      intro y hy
      rcases val y with ⟨h, -⟩ | ⟨-, fy⟩ | ⟨-, fy⟩ | ⟨-, c, hc, fy⟩
      · exact h
      · exfalso; exact hne (hy.symm.trans fy)
      · exfalso; rw [hy] at fy; exact laU fy
      · exfalso; rw [hy] at fy; exact (hK _ hc _ fy).2.2.1 rfl
    have toB : ∀ y, f y = lb → y = b := by
      intro y hy
      rcases val y with ⟨-, fy⟩ | ⟨h, -⟩ | ⟨-, fy⟩ | ⟨-, c, hc, fy⟩
      · exfalso; exact hne (fy.symm.trans hy)
      · exact h
      · exfalso; rw [hy] at fy; exact lbU fy
      · exfalso; rw [hy] at fy; exact (hK _ hc _ fy).2.2.2 rfl
    intro x y hxy
    rcases val x with ⟨hx, fx⟩ | ⟨hx, fx⟩ | ⟨hx, fx⟩ | ⟨hx, c, hc, fx⟩
    · rw [hx]; exact (toA y (hxy ▸ fx)).symm
    · rw [hx]; exact (toB y (hxy ▸ fx)).symm
    · rcases val y with ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, c', hc', fy⟩
      · rw [hy]; exact toA x (hxy.trans fy)
      · rw [hy]; exact toB x (hxy.trans fy)
      · rw [fC x hx, fC y hy] at hxy; exact hlabi x y hx hy hxy
      · exfalso; rw [hxy] at fx; exact (hK _ hc' _ fy).2.1 fx
    · rcases val y with ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, fy⟩ | ⟨hy, c', hc', fy⟩
      · rw [hy]; exact toA x (hxy.trans fy)
      · rw [hy]; exact toB x (hxy.trans fy)
      · exfalso; rw [← hxy] at fy; exact (hK _ hc _ fx).2.1 fy
      · have hxK := fR x hx
        have hyK := fR y hy
        by_cases hpp : p x = p y
        · obtain ⟨hch, hxm⟩ := hR x hx
          obtain ⟨-, hym⟩ := hR y hy
          rw [hpp] at hxm hch
          rw [fRe x hx, fRe y hy, hpp] at hxy
          exact (hψ _ hch).2.1 x hxm y hym hxy
        · exfalso
          have hne' : lab (p x) ≠ lab (p y) := fun h =>
            hpp (hlabi _ _ (hR x hx).1 (hR y hy).1 h)
          rw [hxy] at hxK
          exact disjoint_left.1 (hKd _ (hlabU _ (hR x hx).1) _ (hlabU _ (hR y hy).1) hne') hxK hyK
  · intro v
    rcases val v with ⟨-, fv⟩ | ⟨-, fv⟩ | ⟨-, fv⟩ | ⟨-, c, hc, fv⟩
    · omega
    · omega
    · exact hC _ fv
    · exact (hK _ hc _ fv).1
  · intro δ d1 d2
    rcases hcov δ d1 d2 with h | ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩ | ⟨c, hc, y, hy, hd⟩
    · exact ⟨a, b, hAdj, by rw [fa, fb]; exact h⟩
    · obtain ⟨u, hu, hgu⟩ := hga3 c hc
      refine ⟨a, u, hCa u hu, ?_⟩
      rw [fa, fC u (Or.inl hu), hlabCa u hu, hgu]; exact hd
    · obtain ⟨u, hu, hgu⟩ := hgb3 c hc
      refine ⟨b, u, hCb u hu, ?_⟩
      rw [fb, fC u (Or.inr hu), hlabCb u hu, hgu]; exact hd
    · have hu' : ∃ u, isCh u ∧ lab u = c := by
        rcases mem_union.1 hc with hc' | hc'
        · obtain ⟨u, hu, hgu⟩ := hga3 c hc'; exact ⟨u, Or.inl hu, by rw [hlabCa u hu, hgu]⟩
        · obtain ⟨u, hu, hgu⟩ := hgb3 c hc'; exact ⟨u, Or.inr hu, by rw [hlabCb u hu, hgu]⟩
      obtain ⟨u, hu, rfl⟩ := hu'
      obtain ⟨x, hxL, hxy⟩ := (hψ u hu).2.2 y hy
      simp only [L, mem_filter] at hxL
      obtain ⟨-, hxR, hpx⟩ := hxL
      refine ⟨u, x, ?_, ?_⟩
      · rw [← hpx]; exact (hp x hxR.1 hxR.2.1 hxR.2.2.1 hxR.2.2.2).2
      · rw [fC u hu, fRe x hxR, hpx, hxy]; exact hd
end D5

namespace D5
open Finset D4
theorem d4_cert0 (k : ℕ) (L : List ℕ) (ε : ℕ) (hε : ε ≤ 1) (hlen : L.length = 2 * k + 1)
    (hev : ∀ i i', i ≤ i' → i' < 2 * k + 1 → L.getD i 0 % 2 = 0 → L.getD i' 0 % 2 = 0)
    (hz : ∀ i i', i ≤ i' → i' < 2 * k + 1 → L.getD i 0 = 0 → L.getD i' 0 = 0) :
    CertP 0 ((L : Multiset ℕ) + Multiset.replicate ε 0) (fun _ la _ => la = 0) := by
  classical
  set a : ℕ → ℕ := fun j => L.getD j 0 with ha
  have hD := odd_data k a hev hz
  simp only at hD
  set m := 2 * k + 1 + ∑ i ∈ range (2 * k + 1), a i with hm
  set vl := vlab m
  set K := fun j => (state m k a j).set \ (state m k a (j+1)).set
  obtain ⟨hKc, hKd, hvi, hvcl, hclK, hvK, -, hvm, hKm, hcov⟩ := hD
  set d := 2 * k + 1 with hd
  set s := 1 + ε with hs
  let g : ℕ → ℕ := fun j => vl j + s
  have hginj : ∀ i j, i < d → j < d → g i = g j → i = j := fun i j hi hj h =>
    hvi i j hi hj (by simp only [g] at h; omega)
  let F : ℕ → Finset ℕ := fun c => (range d).filter (fun j => g j = c)
  have hF : ∀ j < d, F (g j) = {j} := by
    intro j hj; ext i; simp only [F, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, h⟩; exact hginj i j hi hj h
    · rintro rfl; exact ⟨hj, rfl⟩
  have hFe : ∀ c, (∀ j < d, g j ≠ c) → F c = ∅ := by
    intro c hc; ext i; simp only [F, mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
    exact fun hi => hc i hi
  let cnt : ℕ → ℕ := fun c => ∑ j ∈ F c, a j
  let K' : ℕ → Finset ℕ := fun c => (F c).biUnion (fun j => (K j).image (· + s))
  have hK'g : ∀ j < d, K' (g j) = (K j).image (· + s) := by
    intro j hj; simp only [K']; rw [hF j hj, singleton_biUnion]
  have hcg : ∀ j < d, cnt (g j) = a j := by
    intro j hj; simp only [cnt]; rw [hF j hj, sum_singleton]
  set Cb := (range d).image g ∪ Icc 1 ε with hCb
  have hIcc : ∀ c ∈ Icc 1 ε, ∀ j < d, g j ≠ c := by
    intro c hc j hj; simp only [mem_Icc] at hc; simp only [g]; omega
  have memCb : ∀ c, c ∈ Cb ↔ (∃ j < d, g j = c) ∨ (1 ≤ c ∧ c ≤ ε) := by
    intro c; simp only [hCb, mem_union, mem_image, mem_range, mem_Icc]
  have hm1 : 1 ≤ m := by omega
  refine ⟨m + s, 0, m + s, ∅, Cb, cnt, K', rfl, ?_, by simp, ?_, by omega, le_rfl, by omega,
    disjoint_empty_left _, Finset.notMem_empty _, ?_, Finset.notMem_empty _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Multiset.card_zero, Multiset.sum_zero, Multiset.card_add, Multiset.coe_card,
      Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero]
    have : (↑L : Multiset ℕ).sum = ∑ i ∈ range (2 * k + 1), a i := by
      have h := ico_map_getD [] L []
      simp only [List.length_nil, zero_add, List.nil_append, List.append_nil] at h
      rw [← h, ← range_eq_Ico, hlen]; rfl
    rw [this]; omega
  · have hdj : Disjoint ((range d).image g) (Icc 1 ε) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; exact hIcc _ hx' j (mem_range.1 hj) rfl
    rw [hCb, ← disjUnion_eq_union _ _ hdj, disjUnion_val, Multiset.map_add]
    congr 1
    · rw [Finset.image_val_of_injOn (fun x hx y hy h => hginj x y (mem_range.1 hx) (mem_range.1 hy) h),
        Multiset.map_map]
      have h := ico_map_getD [] L []
      simp only [List.length_nil, zero_add, List.nil_append, List.append_nil] at h
      rw [← h, ← range_eq_Ico, hlen]
      apply Multiset.map_congr rfl; intro j hj
      exact hcg j (mem_range.1 hj)
    · rw [Multiset.eq_replicate]; constructor
      · simp
      · intro b hb; obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
        simp only [cnt]; rw [hFe c (hIcc c hc), sum_empty]
  · rw [memCb]; rintro (⟨j, -, h⟩ | h)
    · simp only [g] at h; omega
    · omega
  · rw [memCb]; rintro (⟨j, hj, h⟩ | h)
    · exact hvcl j hj (by simp only [g] at h; omega)
    · omega
  · intro c hc
    rw [empty_union, memCb] at hc
    rcases hc with ⟨j, hj, rfl⟩ | h
    · have := hvm j hj; simp only [g]; omega
    · omega
  · intro c hc y hy
    rw [empty_union, memCb] at hc
    rcases hc with ⟨j, hj, rfl⟩ | h
    · rw [hK'g j hj, mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have := hKm j hj z hz
      refine ⟨by omega, ?_, by omega, ?_⟩
      · rw [empty_union, memCb]; rintro (⟨j', hj', h⟩ | h)
        · exact hvK j' j hj' hj (by simp only [g] at h; rw [show vl j' = z by omega]; exact hz)
        · omega
      · intro h; exact hclK j hj (by rw [show m = z by omega]; exact hz)
    · simp only [K'] at hy; rw [hFe c (hIcc c (by simp only [mem_Icc]; omega))] at hy; simp at hy
  · intro c hc c' hc' hne
    rw [empty_union, memCb] at hc hc'
    rcases hc with ⟨j, hj, rfl⟩ | h
    · rcases hc' with ⟨j', hj', rfl⟩ | h'
      · rw [hK'g j hj, hK'g j' hj']
        rw [disjoint_left]; intro y hy hy'
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        obtain ⟨z', hz', hzz⟩ := mem_image.1 hy'
        have : z' = z := by omega
        subst this
        exact disjoint_left.1 (hKd j j' hj hj' (fun h => hne (by rw [h]))) hz hz'
      · simp only [K']; rw [hFe c' (hIcc c' (by simp only [mem_Icc]; omega))]; simp
    · simp only [K']; rw [hFe c (hIcc c (by simp only [mem_Icc]; omega))]; simp
  · intro c hc
    rw [empty_union, memCb] at hc
    rcases hc with ⟨j, hj, rfl⟩ | h
    · rw [hK'g j hj, card_image_of_injective _ (add_left_injective s), hKc j hj, hcg j hj]
    · simp only [K', cnt]; rw [hFe c (hIcc c (by simp only [mem_Icc]; omega))]; simp
  · intro δ d1 d2
    by_cases hδ : δ ≤ m
    · rcases hcov δ d1 hδ with ⟨j, hj, hdj⟩ | ⟨j, hj, y, hy, hdj⟩
      · refine Or.inr (Or.inr (Or.inl ⟨g j, (memCb _).2 (Or.inl ⟨j, hj, rfl⟩), ?_⟩))
        have := hvm j hj; rw [← hdj]; simp only [g]; unfold Nat.dist; omega
      · have hgC : g j ∈ (∅ : Finset ℕ) ∪ Cb := by
          rw [empty_union]; exact (memCb _).2 (Or.inl ⟨j, hj, rfl⟩)
        refine Or.inr (Or.inr (Or.inr ⟨g j, hgC, y + s, ?_, ?_⟩))
        · rw [hK'g j hj]; exact mem_image_of_mem _ hy
        · rw [← hdj]; simp only [g]; unfold Nat.dist; omega
    · by_cases hδ' : δ = m + s
      · exact Or.inl (by unfold Nat.dist; omega)
      · refine Or.inr (Or.inr (Or.inl ⟨1, (memCb 1).2 (Or.inr (by omega)), ?_⟩))
        unfold Nat.dist; omega
end D5
namespace D5
open Finset D4
theorem d4_cls (Lo Le Lz : List ℕ) (mo : ∀ x ∈ Lo, x % 2 = 1) (me : ∀ x ∈ Le, x % 2 = 0 ∧ 0 < x)
    (mz : ∀ x ∈ Lz, x = 0) (j : ℕ) (hj : j < Lo.length + Le.length + Lz.length) :
    (j < Lo.length → (Lo ++ Le ++ Lz).getD j 0 % 2 = 1) ∧
    (Lo.length ≤ j → j < Lo.length + Le.length →
      (Lo ++ Le ++ Lz).getD j 0 % 2 = 0 ∧ 0 < (Lo ++ Le ++ Lz).getD j 0) ∧
    (Lo.length + Le.length ≤ j → (Lo ++ Le ++ Lz).getD j 0 = 0) := by
  rw [getD_app3]
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [if_pos h]; exact mo _ (getD_mem_of_lt h)
  · rw [if_neg (by omega), if_pos h2]; exact me _ (getD_mem_of_lt (by omega))
  · rw [if_neg (by omega), if_neg (by omega)]; exact mz _ (getD_mem_of_lt (by omega))
theorem d4_order (B : Multiset ℕ) : ∃ L : List ℕ, (L : Multiset ℕ) = B ∧
    (∀ i i', i ≤ i' → i' < L.length → L.getD i 0 % 2 = 0 → L.getD i' 0 % 2 = 0) ∧
    (∀ i i', i ≤ i' → i' < L.length → L.getD i 0 = 0 → L.getD i' 0 = 0) := by
  classical
  set Lo := (B.filter (fun x => x % 2 = 1)).toList
  set Le := (B.filter (fun x => x % 2 = 0 ∧ 0 < x)).toList
  set Lz := (B.filter (fun x => x = 0)).toList
  have mo : ∀ x ∈ Lo, x % 2 = 1 := fun x h => by
    rw [Multiset.mem_toList, Multiset.mem_filter] at h; exact h.2
  have me : ∀ x ∈ Le, x % 2 = 0 ∧ 0 < x := fun x h => by
    rw [Multiset.mem_toList, Multiset.mem_filter] at h; exact h.2
  have mz : ∀ x ∈ Lz, x = 0 := fun x h => by
    rw [Multiset.mem_toList, Multiset.mem_filter] at h; exact h.2
  refine ⟨Lo ++ Le ++ Lz, ?_, ?_, ?_⟩
  · rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
      Multiset.coe_toList]
    ext x
    simp only [Multiset.count_add, Multiset.count_filter]
    split_ifs <;> omega
  · intro i i' hii' hi' h
    simp only [List.length_append] at hi'
    have cls := fun j (hj : j < Lo.length + Le.length + Lz.length) =>
      d4_cls Lo Le Lz mo me mz j hj
    obtain ⟨c1, -, -⟩ := cls i (by omega)
    obtain ⟨-, c2', c3'⟩ := cls i' hi'
    by_cases g1 : i < Lo.length
    · have := c1 g1; omega
    · by_cases g2 : i' < Lo.length + Le.length
      · have := (c2' (by omega) g2).1; exact this
      · rw [c3' (by omega)]
  · intro i i' hii' hi' h
    simp only [List.length_append] at hi'
    have cls := fun j (hj : j < Lo.length + Le.length + Lz.length) =>
      d4_cls Lo Le Lz mo me mz j hj
    obtain ⟨c1, c2, -⟩ := cls i (by omega)
    obtain ⟨-, -, c3'⟩ := cls i' hi'
    by_cases g1 : i < Lo.length
    · have := c1 g1; omega
    · by_cases g2 : i < Lo.length + Le.length
      · have := (c2 (by omega) g2).2; omega
      · exact c3' (by omega)
end D5
namespace D5
open Finset D4
theorem thm1_route (B : Multiset ℕ) (hB : Multiset.card B % 2 = 1) (i t ε : ℕ) (hε : ε ≤ 1) :
    CertP (Multiset.replicate i 0 + {t}) (B + Multiset.replicate ε 0) (fun _ _ _ => True) := by
  obtain ⟨L, hL, hev, hz⟩ := d4_order B
  have hlen : L.length = 2 * (Multiset.card B / 2) + 1 := by
    rw [← Multiset.coe_card, hL]; omega
  have h0 := d4_cert0 (Multiset.card B / 2) L ε hε hlen (fun i i' h1 h2 => hev i i' h1 (by omega))
    (fun i i' h1 h2 => hz i i' h1 (by omega))
  rw [hL] at h0
  have h1 := certP_zeros h0 i
  rw [zero_add] at h1
  exact certP_branch h1 t
end D5

namespace D5
open Finset D4
private def kind (x : ℕ) : ℕ := if x % 2 = 1 then 0 else if x = 0 then 2 else 1
private def PH (l : List (Bool × ℕ)) : Prop :=
  ∀ i, 2 * i + 1 < l.length → (l.getD (2 * i) (false, 0)).1 = (l.getD (2 * i + 1) (false, 0)).1
theorem PH_append {A B : List (Bool × ℕ)} (hA : PH A) (hB : PH B) (he : A.length % 2 = 0) :
    PH (A ++ B) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : 2 * i + 1 < A.length
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]; exact hA i h
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    have := hB (i - A.length / 2) (by omega)
    rw [show 2 * (i - A.length / 2) = 2 * i - A.length by omega,
      show 2 * i - A.length + 1 = 2 * i + 1 - A.length by omega] at this
    exact this
theorem PH_run (b : Bool) (l : List ℕ) : PH (l.map fun x => (b, x)) := by
  intro i hi
  simp only [List.length_map] at hi
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp
theorem PH_fix {P : List (Bool × ℕ)} (hP : PH P) (ho : P.length % 2 = 1) (v : ℕ) :
    PH (P ++ [((P.getD (P.length - 1) (false, 0)).1, v)]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h : 2 * i + 1 < P.length
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]; exact hP i h
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      show 2 * i + 1 - P.length = 0 by omega, show 2 * i = P.length - 1 by omega]
    simp
private def side (P : List (Bool × ℕ)) : Bool := (P.getD (P.length - 1) (false, 0)).1
theorem side_append_run (P : List (Bool × ℕ)) (b : Bool) (l : List ℕ) (hl : l ≠ []) :
    side (P ++ l.map fun x => (b, x)) = b := by
  unfold side
  have hl' : 0 < l.length := List.length_pos_iff.2 hl
  simp only [List.length_append, List.length_map]
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp
private def Xv (P : List (Bool × ℕ)) : List ℕ := (P.filter fun p => p.1).map Prod.snd
private def Yv (P : List (Bool × ℕ)) : List ℕ := (P.filter fun p => !p.1).map Prod.snd
theorem Xv_append (A B : List (Bool × ℕ)) : Xv (A ++ B) = Xv A ++ Xv B := by
  simp [Xv, List.filter_append]
theorem Yv_append (A B : List (Bool × ℕ)) : Yv (A ++ B) = Yv A ++ Yv B := by
  simp [Yv, List.filter_append]
theorem Xv_run (b : Bool) (l : List ℕ) : Xv (l.map fun x => (b, x)) = if b then l else [] := by
  cases b <;> simp [Xv, List.filter_map, Function.comp_def]
theorem Yv_run (b : Bool) (l : List ℕ) : Yv (l.map fun x => (b, x)) = if b then [] else l := by
  cases b <;> simp [Yv, List.filter_map, Function.comp_def]
private def Srt (P : List (Bool × ℕ)) (κ : ℕ) : Prop :=
  (P.map Prod.snd).Pairwise (fun a b => kind a ≤ kind b) ∧ ∀ x ∈ P.map Prod.snd, kind x ≤ κ
theorem Srt_append {A B : List (Bool × ℕ)} {κ : ℕ} (hA : Srt A κ) (hB : ∀ x ∈ B.map Prod.snd, kind x = κ) :
    Srt (A ++ B) κ := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨hA.1, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]; intro i j hi hj _
      rw [hB _ (List.getElem_mem _), hB _ (List.getElem_mem _)]
    · intro a ha b hb; rw [hB b hb]; exact hA.2 a ha
  · intro x hx
    rw [List.map_append, List.mem_append] at hx
    rcases hx with h | h
    · exact hA.2 x h
    · exact (hB x h).le
theorem Srt_mono {A : List (Bool × ℕ)} {κ κ' : ℕ} (h : Srt A κ) (hk : κ ≤ κ') : Srt A κ' :=
  ⟨h.1, fun x hx => (h.2 x hx).trans hk⟩
theorem run_kind (b : Bool) (l : List ℕ) (κ : ℕ) (hk : ∀ x ∈ l, kind x = κ) :
    ∀ x ∈ (l.map fun x => (b, x)).map Prod.snd, kind x = κ := by
  intro x hx; simp only [List.map_map, Function.comp_def, List.map_id'] at hx; exact hk x hx
theorem block_even (P : List (Bool × ℕ)) (xs ys : List ℕ) (κ : ℕ) (hP : PH P)
    (hPe : P.length % 2 = 0) (hS : Srt P κ) (hkx : ∀ x ∈ xs, kind x = κ) (hky : ∀ x ∈ ys, kind x = κ)
    (hpar : ¬ (xs.length % 2 = 1 ∧ ys.length % 2 = 1)) :
    ∃ P', PH P' ∧ P'.length = P.length + xs.length + ys.length ∧
      (Xv P').Perm (Xv P ++ xs) ∧ (Yv P').Perm (Yv P ++ ys) ∧ Srt P' κ ∧
      (P'.length % 2 = 1 → (side P' = true ↔ xs.length % 2 = 1)) := by
  by_cases hx : xs.length % 2 = 1
  · refine ⟨P ++ ys.map (fun x => (false, x)) ++ xs.map (fun x => (true, x)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact PH_append (PH_append hP (PH_run _ _) hPe) (PH_run _ _) (by simp; omega)
    · simp; omega
    · rw [Xv_append, Xv_append, Xv_run, Xv_run]; simp
    · rw [Yv_append, Yv_append, Yv_run, Yv_run]; simp
    · exact Srt_append (Srt_append hS (run_kind _ _ _ hky)) (run_kind _ _ _ hkx)
    · intro _
      rw [side_append_run _ _ _ (by intro h; rw [h] at hx; simp at hx)]; simp [hx]
  · refine ⟨P ++ xs.map (fun x => (true, x)) ++ ys.map (fun x => (false, x)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact PH_append (PH_append hP (PH_run _ _) hPe) (PH_run _ _) (by simp; omega)
    · simp; omega
    · rw [Xv_append, Xv_append, Xv_run, Xv_run]; simp
    · rw [Yv_append, Yv_append, Yv_run, Yv_run]; simp
    · exact Srt_append (Srt_append hS (run_kind _ _ _ hkx)) (run_kind _ _ _ hky)
    · intro hodd
      have hy : ys ≠ [] := by
        intro h; rw [h] at hodd; simp at hodd; omega
      rw [side_append_run _ _ _ hy]; simp [hx]
theorem carry_fin (P' : List (Bool × ℕ)) (X Y : ℕ) (hX : X ≤ 1) (hY : Y ≤ 1)
    (hXY : ¬ (X = 1 ∧ Y = 1)) (hp : P'.length % 2 = (X + Y) % 2)
    (hs : P'.length % 2 = 1 → (side P' = true ↔ X = 1)) :
    X = (if P'.length % 2 = 1 ∧ side P' = true then 1 else 0) ∧
      Y = (if P'.length % 2 = 1 ∧ side P' = false then 1 else 0) := by
  by_cases ho : P'.length % 2 = 1
  · have := hs ho
    cases h : side P'
    · rw [h] at this
      have hX0 : X ≠ 1 := fun e => absurd (this.2 e) (by simp)
      rw [if_neg (by simp), if_pos ⟨ho, rfl⟩]; omega
    · rw [h] at this
      have hX1 : X = 1 := this.1 rfl
      rw [if_pos ⟨ho, rfl⟩, if_neg (by simp)]; omega
  · simp only [ho, false_and, if_false]; omega
theorem block_step (P : List (Bool × ℕ)) (xs ys : List ℕ) (κ cx cy : ℕ) (hP : PH P)
    (hS : Srt P κ) (hkx : ∀ x ∈ xs, kind x = κ) (hky : ∀ x ∈ ys, kind x = κ)
    (hcx : cx = if P.length % 2 = 1 ∧ side P = true then 1 else 0)
    (hcy : cy = if P.length % 2 = 1 ∧ side P = false then 1 else 0)
    (hok : xs.length + ys.length = 0 ∨ ((cx = 1 → 0 < xs.length) ∧ (cy = 1 → 0 < ys.length) ∧
      ¬ ((xs.length + cx) % 2 = 1 ∧ (ys.length + cy) % 2 = 1))) :
    ∃ P', PH P' ∧ P'.length = P.length + xs.length + ys.length ∧
      (Xv P').Perm (Xv P ++ xs) ∧ (Yv P').Perm (Yv P ++ ys) ∧ Srt P' κ ∧
      (if xs.length + ys.length = 0 then cx else (xs.length + cx) % 2) =
        (if P'.length % 2 = 1 ∧ side P' = true then 1 else 0) ∧
      (if xs.length + ys.length = 0 then cy else (ys.length + cy) % 2) =
        (if P'.length % 2 = 1 ∧ side P' = false then 1 else 0) := by
  by_cases hE : xs.length + ys.length = 0
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy
    refine ⟨P, hP, by simp, by simp, by simp, hS, ?_, ?_⟩
    · simp only [List.length_nil, add_zero, if_true]; exact hcx
    · simp only [List.length_nil, add_zero, if_true]; exact hcy
  · obtain ⟨hx1, hy1, hpar⟩ := hok.resolve_left hE
    have hne := hE
    simp only [hne, if_false]
    by_cases ho : P.length % 2 = 1
    · cases hsd : side P
      ·
        have e1 : cx = 0 := by rw [hcx, if_neg (by rw [hsd]; simp)]
        have e2 : cy = 1 := by rw [hcy, if_pos ⟨ho, hsd⟩]
        obtain ⟨v, ys', rfl⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (hy1 e2))
        have hP1 : PH (P ++ [(false, v)]) := by
          have := PH_fix hP ho v; unfold side at hsd; rw [hsd] at this; exact this
        have hkv : kind v = κ := hky v (by simp)
        have hS1 : Srt (P ++ [(false, v)]) κ :=
          Srt_append hS (by intro x hx; simp at hx; rw [hx]; exact hkv)
        have hpar' : ¬ (xs.length % 2 = 1 ∧ ys'.length % 2 = 1) := by
          simp only [List.length_cons] at hpar; omega
        obtain ⟨P', h1, h2, h3, h4, h5, h6⟩ := block_even (P ++ [(false, v)]) xs ys' κ hP1
          (by simp; omega) hS1 hkx (fun x hx => hky x (by simp [hx])) hpar'
        simp only [List.length_append, List.length_singleton] at h2
        simp only [List.length_cons] at hpar ⊢
        obtain ⟨g1, g2⟩ := carry_fin P' ((xs.length + cx) % 2) ((ys'.length + 1 + cy) % 2)
          (by omega) (by omega) hpar (by omega)
          (fun ho => by rw [h6 ho]; constructor <;> intro h <;> omega)
        refine ⟨P', h1, by omega, ?_, ?_, Srt_mono h5 le_rfl, g1, g2⟩
        · rw [Xv_append] at h3; refine h3.trans ?_; simp [Xv]
        · rw [Yv_append] at h4; refine h4.trans ?_; simp [Yv]
      ·
        have e1 : cx = 1 := by rw [hcx, if_pos ⟨ho, hsd⟩]
        have e2 : cy = 0 := by rw [hcy, if_neg (by rw [hsd]; simp)]
        obtain ⟨v, xs', rfl⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (hx1 e1))
        have hP1 : PH (P ++ [(true, v)]) := by
          have := PH_fix hP ho v; unfold side at hsd; rw [hsd] at this; exact this
        have hkv : kind v = κ := hkx v (by simp)
        have hS1 : Srt (P ++ [(true, v)]) κ :=
          Srt_append hS (by intro x hx; simp at hx; rw [hx]; exact hkv)
        have hpar' : ¬ (xs'.length % 2 = 1 ∧ ys.length % 2 = 1) := by
          simp only [List.length_cons] at hpar; omega
        obtain ⟨P', h1, h2, h3, h4, h5, h6⟩ := block_even (P ++ [(true, v)]) xs' ys κ hP1
          (by simp; omega) hS1 (fun x hx => hkx x (by simp [hx])) hky hpar'
        simp only [List.length_append, List.length_singleton] at h2
        simp only [List.length_cons] at hpar ⊢
        obtain ⟨g1, g2⟩ := carry_fin P' ((xs'.length + 1 + cx) % 2) ((ys.length + cy) % 2)
          (by omega) (by omega) hpar (by omega)
          (fun ho => by rw [h6 ho]; constructor <;> intro h <;> omega)
        refine ⟨P', h1, by omega, ?_, ?_, Srt_mono h5 le_rfl, g1, g2⟩
        · rw [Xv_append] at h3; refine h3.trans ?_; simp [Xv]
        · rw [Yv_append] at h4; refine h4.trans ?_; simp [Yv]
    · have e1 : cx = 0 := by rw [hcx, if_neg (by tauto)]
      have e2 : cy = 0 := by rw [hcy, if_neg (by tauto)]
      obtain ⟨P', h1, h2, h3, h4, h5, h6⟩ := block_even P xs ys κ hP (by omega) hS hkx hky
        (by omega)
      obtain ⟨g1, g2⟩ := carry_fin P' ((xs.length + cx) % 2) ((ys.length + cy) % 2)
        (by omega) (by omega) hpar (by omega)
        (fun ho => by rw [h6 ho]; constructor <;> intro h <;> omega)
      exact ⟨P', h1, h2, h3, h4, h5, g1, g2⟩
theorem list_eq_range (seq : List (Bool × ℕ)) :
    seq = (List.range seq.length).map fun j => seq.getD j (false, 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h1]
theorem filt_map (seq : List (Bool × ℕ)) (q : Bool → Bool) :
    ((range seq.length).filter fun j => q (seq.getD j (false, 0)).1 = true).val.map
        (fun j => (seq.getD j (false, 0)).2) = ↑((seq.filter fun p => q p.1).map Prod.snd) := by
  conv_rhs => rw [list_eq_range seq]
  rw [List.filter_map, List.map_map]
  simp only [Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.map_coe, Function.comp_def, Bool.decide_eq_true]
theorem sorted_odd_prefix : ∀ (L : List ℕ), L.Pairwise (fun a b => kind a ≤ kind b) →
    ∃ J, J ≤ L.length ∧ ∀ j < L.length, (j < J ↔ L.getD j 0 % 2 = 1)
  | [], _ => ⟨0, le_rfl, fun j hj => by simp at hj⟩
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨J, hJ, hJt⟩ := sorted_odd_prefix t h.2
    by_cases ha : a % 2 = 1
    · refine ⟨J + 1, by simp; omega, ?_⟩
      intro j hj
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.getD_cons_succ]
        have := hJt j (by simp at hj; omega)
        constructor
        · intro hj'; exact this.1 (by omega)
        · intro hj'; have := this.2 hj'; omega
    · refine ⟨0, by simp, ?_⟩
      intro j hj
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.getD_cons_succ]
        have hjt : j < t.length := by simp at hj; omega
        rw [List.getD_eq_getElem _ _ hjt]
        have hk := h.1 _ (List.getElem_mem hjt)
        unfold kind at hk
        constructor
        · intro h0; omega
        · intro h0; rw [if_neg ha] at hk; rw [if_pos h0] at hk; split_ifs at hk <;> omega
theorem seq_real (seq : List (Bool × ℕ)) (k : ℕ) (hlen : seq.length = 2 * k + 1) (hP : PH seq)
    (hlast : side seq = false) (hS : (seq.map Prod.snd).Pairwise (fun a b => kind a ≤ kind b)) :
    Real ↑(Xv seq) ↑(Yv seq) := by
  classical
  set L := seq.map Prod.snd with hL
  have hLg : ∀ j, L.getD j 0 = (seq.getD j (false, 0)).2 := by
    intro j
    by_cases hj : j < seq.length
    · rw [List.getD_eq_getElem _ _ (by simp [L]; exact hj), List.getD_eq_getElem _ _ hj]
      simp [L]
    · rw [List.getD_eq_default _ _ (by simp [L]; omega), List.getD_eq_default _ _ (by omega)]
  have hLl : L.length = 2 * k + 1 := by simp [L, hlen]
  obtain ⟨J, hJ, hJL⟩ := sorted_odd_prefix L hS
  set I := (range (2 * k + 1)).filter fun j => (seq.getD j (false, 0)).1 = true with hI
  have hside : ∀ j, j ∈ I ↔ j < 2 * k + 1 ∧ (seq.getD j (false, 0)).1 = true := by
    intro j; simp [I]
  have h2k : (seq.getD (2 * k) (false, 0)).1 = false := by
    unfold side at hlast; rw [hlen] at hlast; simpa using hlast
  have hsum : (2 * k + 1 + L.sum) - 2 * k - 1 = L.sum := by omega
  have hR := std_real (2 * k + 1 + L.sum) k J L I (by omega) hLl hsum
    (fun j hj hjk => (hJL j (by omega)).1 hj)
    (fun j hj hjk => by
      have := hJL j (by omega)
      by_contra hc; have := this.2 (by omega); omega)
    (by
      intro j hj hjk
      have hjL : j < L.length := by omega
      have hev : L.getD j 0 % 2 = 0 := by
        have := hJL j hjL; by_contra hc; have := this.2 (by omega); omega
      by_cases h0 : L.getD j 0 = 0
      · right
        apply Finset.sum_eq_zero
        intro i hi
        rw [mem_Ico] at hi
        have hiL : i < L.length := by omega
        have hp := (List.pairwise_iff_getElem.1 hS) j i hjL hiL (by omega)
        rw [List.getD_eq_getElem _ _ hjL] at h0
        rw [List.getD_eq_getElem _ _ hiL]
        rw [h0, show kind 0 = 2 from rfl] at hp
        unfold kind at hp
        split_ifs at hp <;> omega
      · left; omega)
    (by
      intro j hj
      rw [hside] at hj
      rw [mem_range]
      by_contra hc
      have : j = 2 * k := by omega
      rw [this, h2k] at hj; simp at hj)
    (by
      intro j hj
      rw [hside] at hj ⊢
      obtain ⟨hj1, hj2⟩ := hj
      have hj2k : j ≠ 2 * k := by intro e; rw [e, h2k] at hj2; simp at hj2
      split_ifs with he
      · refine ⟨by omega, ?_⟩
        have := hP (j / 2) (by omega)
        rw [show 2 * (j / 2) = j by omega] at this
        rw [← this]; exact hj2
      · refine ⟨by omega, ?_⟩
        have := hP (j / 2) (by omega)
        rw [show 2 * (j / 2) = j - 1 by omega, show j - 1 + 1 = j by omega] at this
        rw [this]; exact hj2)
  have hX : (I.val.map fun j => L.getD j 0) = ↑(Xv seq) := by
    simp only [hLg]
    rw [hI]
    have h := filt_map seq id
    rw [hlen] at h
    exact h
  have hY : ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0) = ↑(Yv seq) := by
    simp only [hLg]
    have : range (2 * k + 1) \ I =
        (range seq.length).filter fun j => (!(seq.getD j (false, 0)).1) = true := by
      rw [hlen, hI]; ext j; simp <;> tauto
    rw [this]
    exact filt_map seq (fun b => !b)
  rw [hX, hY] at hR
  exact hR
theorem carry_next (P : List (Bool × ℕ)) (x y c c' : ℕ)
    (g : (if x + y = 0 then c else (x + c) % 2) = (if P.length % 2 = 1 ∧ side P = true then 1 else 0))
    (hc' : c' = if x + y = 0 then c else (x + c) % 2) :
    c' = if P.length % 2 = 1 ∧ side P = true then 1 else 0 := by rw [hc', g]
theorem carry_nextY (P : List (Bool × ℕ)) (x y c c' : ℕ)
    (g : (if x + y = 0 then c else (y + c) % 2) = (if P.length % 2 = 1 ∧ side P = false then 1 else 0))
    (hc' : c' = if x + y = 0 then c else (y + c) % 2) :
    c' = if P.length % 2 = 1 ∧ side P = false then 1 else 0 := by rw [hc', g]
theorem blocks_real (xo yo xe ye xz yz : List ℕ) (a2 b2 a3 b3 : ℕ)
    (ko : ∀ x ∈ xo ++ yo, x % 2 = 1) (ke : ∀ x ∈ xe ++ ye, x % 2 = 0 ∧ 2 ≤ x)
    (kz : ∀ x ∈ xz ++ yz, x = 0)
    (h1 : ¬ (xo.length % 2 = 1 ∧ yo.length % 2 = 1))
    (ha2 : a2 = if xo.length + yo.length = 0 then 0 else (xo.length + 0) % 2)
    (hb2 : b2 = if xo.length + yo.length = 0 then 0 else (yo.length + 0) % 2)
    (h2 : xe.length + ye.length = 0 ∨ ((a2 = 1 → 0 < xe.length) ∧ (b2 = 1 → 0 < ye.length) ∧
      ¬ ((xe.length + a2) % 2 = 1 ∧ (ye.length + b2) % 2 = 1)))
    (ha3 : a3 = if xe.length + ye.length = 0 then a2 else (xe.length + a2) % 2)
    (hb3 : b3 = if xe.length + ye.length = 0 then b2 else (ye.length + b2) % 2)
    (h3 : xz.length + yz.length = 0 ∨ ((a3 = 1 → 0 < xz.length) ∧ (b3 = 1 → 0 < yz.length) ∧
      ¬ ((xz.length + a3) % 2 = 1 ∧ (yz.length + b3) % 2 = 1)))
    (hfa : (if xz.length + yz.length = 0 then a3 else (xz.length + a3) % 2) = 0)
    (hfb : (if xz.length + yz.length = 0 then b3 else (yz.length + b3) % 2) = 1) :
    Real ↑(xo ++ xe ++ xz) ↑(yo ++ ye ++ yz) := by
  have k0 : ∀ x ∈ xo ++ yo, kind x = 0 := fun x hx => by
    unfold kind; rw [if_pos (ko x hx)]
  have k1 : ∀ x ∈ xe ++ ye, kind x = 1 := fun x hx => by
    have := ke x hx; unfold kind; rw [if_neg (by omega), if_neg (by omega)]
  have k2 : ∀ x ∈ xz ++ yz, kind x = 2 := fun x hx => by
    have := kz x hx; unfold kind; rw [if_neg (by omega), if_pos this]
  have hP0 : PH ([] : List (Bool × ℕ)) := fun i hi => by simp at hi
  have hS0 : Srt ([] : List (Bool × ℕ)) 0 := ⟨by simp, by simp⟩
  obtain ⟨P1, p1, l1, x1, y1, s1, g1, g1'⟩ := block_step [] xo yo 0 0 0 hP0 hS0
    (fun x hx => k0 x (by simp [hx])) (fun x hx => k0 x (by simp [hx])) (by simp) (by simp)
    (Or.inr ⟨by simp, by simp, by simpa using h1⟩)
  obtain ⟨P2, p2, l2, x2, y2, s2, g2, g2'⟩ := block_step P1 xe ye 1 a2 b2 p1 (Srt_mono s1 (by omega))
    (fun x hx => k1 x (by simp [hx])) (fun x hx => k1 x (by simp [hx]))
    (carry_next P1 _ _ _ _ g1 ha2) (carry_nextY P1 _ _ _ _ g1' hb2) h2
  obtain ⟨P3, p3, l3, x3, y3, s3, g3, g3'⟩ := block_step P2 xz yz 2 a3 b3 p2 (Srt_mono s2 (by omega))
    (fun x hx => k2 x (by simp [hx])) (fun x hx => k2 x (by simp [hx]))
    (carry_next P2 _ _ _ _ g2 ha3) (carry_nextY P2 _ _ _ _ g2' hb3) h3
  rw [hfb] at g3'
  have hodd : P3.length % 2 = 1 ∧ side P3 = false := by
    by_contra hc; rw [if_neg hc] at g3'; omega
  have hR := seq_real P3 (P3.length / 2) (by omega) p3 hodd.2 s3.1
  have ex : (Xv P3).Perm (xo ++ xe ++ xz) := by
    refine x3.trans (List.Perm.append_right _ (x2.trans (List.Perm.append_right _ ?_)))
    refine x1.trans ?_; simp [Xv]
  have ey : (Yv P3).Perm (yo ++ ye ++ yz) := by
    refine y3.trans (List.Perm.append_right _ (y2.trans (List.Perm.append_right _ ?_)))
    refine y1.trans ?_; simp [Yv]
  rw [Multiset.coe_eq_coe.2 ex, Multiset.coe_eq_coe.2 ey] at hR
  exact hR
end D5

namespace D5
open Finset D4
private def t2σ (m k j : ℕ) : ℕ :=
  if j < 2 * k - 6 + 4 * m then dblσ m j
  else [2 * k - 6, 2 * k - 3, 2 * k - 4, 2 * k - 5, 2 * k].getD (j - (2 * k - 6 + 4 * m)) 0
private def t2P (n m k j : ℕ) : ℕ := if j = 0 then n + 2 else stdv n (t2σ m k (j - 1)) + stdv n (t2σ m k j)
theorem t2P_eq_dbl (n m k j : ℕ) (hm : 4 * m + 6 ≤ 2 * k) (hj : j ≤ 2 * k - 6 + 4 * m) :
    t2P n m k j = dblP n m j := by
  unfold t2P dblP t2σ
  by_cases h0 : j = 0
  · simp [h0]
  rw [if_neg h0, if_neg h0, if_pos (show j - 1 < 2 * k - 6 + 4 * m by omega)]
  by_cases hj' : j < 2 * k - 6 + 4 * m
  · rw [if_pos hj']
  · rw [if_neg hj', show j - (2 * k - 6 + 4 * m) = 0 by omega]
    simp only [List.getD_cons_zero]
    congr 2; unfold dblσ; rw [if_neg (by omega)]; omega
theorem t2P_tail (n m k t : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 6 ≤ 2 * k) (ht : 1 ≤ t) (ht5 : t < 5) :
    t2P n m k (2 * k - 6 + 4 * m + t) = [n + 2, n, n + 1, n + 2, n + 4].getD t 0 := by
  unfold t2P t2σ
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e1 : 2 * k - 6 + 4 * m + t - 1 - (2 * k - 6 + 4 * m) = t - 1 := by omega
  have e2 : 2 * k - 6 + 4 * m + t - (2 * k - 6 + 4 * m) = t := by omega
  rw [e1, e2]
  interval_cases t <;> simp [stdv] <;> split_ifs <;> omega
theorem t2σ_tail (m k j : ℕ) (h1 : 2 * k - 6 + 4 * m ≤ j) (h2 : j < 2 * k - 6 + 4 * m + 5) :
    t2σ m k j = if j = 2 * k - 6 + 4 * m then 2 * k - 6
      else if j = 2 * k - 6 + 4 * m + 1 then 2 * k - 3
      else if j = 2 * k - 6 + 4 * m + 2 then 2 * k - 4
      else if j = 2 * k - 6 + 4 * m + 3 then 2 * k - 5 else 2 * k := by
  unfold t2σ
  rw [if_neg (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * k - 6 + 4 * m + t := ⟨j - (2 * k - 6 + 4 * m), by omega⟩
  have ht : t < 5 := by omega
  rw [show 2 * k - 6 + 4 * m + t - (2 * k - 6 + 4 * m) = t by omega]
  interval_cases t <;> simp
theorem t2σ_head (m k j : ℕ) (h : j < 2 * k - 6 + 4 * m) : t2σ m k j = dblσ m j := by
  unfold t2σ; rw [if_pos h]
theorem t2_recipe (n k m : ℕ) (L : List ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 6 ≤ 2 * k)
    (hE : ∀ i < 4 * m, L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0)
    (hO : ∀ i, 4 * m ≤ i → i < 2 * k - 6 → L.getD i 0 % 2 = 1)
    (h6 : L.getD (2 * k - 6) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 6) 0)
    (h3 : L.getD (2 * k - 3) 0 % 2 = 1) (h4 : L.getD (2 * k - 4) 0 % 2 = 1)
    (h5 : L.getD (2 * k - 5) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 5) 0)
    (hz2 : L.getD (2 * k - 2) 0 = 0) (hz1 : L.getD (2 * k - 1) 0 = 0) :
    Recipe n k L := by
  classical
  set E := 2 * k - 6 + 4 * m with hEd
  set T := E + 5 with hTd
  let a : ℕ → ℕ := fun j => if j < 8 * m then (if j % 8 < 4 then 1 else L.getD (t2σ m k j) 0 - 1)
    else L.getD (t2σ m k j) 0
  have ha_hi : ∀ j, 8 * m ≤ j → a j = L.getD (t2σ m k j) 0 := by
    intro j hj; simp only [a]; rw [if_neg (by omega)]
  have hσlt : ∀ j < T, t2σ m k j < 2 * k + 1 := by
    intro j hj
    by_cases h : j < E
    · rw [t2σ_head m k j h]; unfold dblσ; split_ifs <;> omega
    · rw [t2σ_tail m k j (by omega) (by omega)]; split_ifs <;> omega
  have hPE : t2P n m k E = n + 2 := by
    rw [t2P_eq_dbl n m k E hm le_rfl, dblP_eq n k m E hk (by omega) (by omega)]
    split_ifs <;> omega
  have hPt : ∀ t, 1 ≤ t → t < 5 → t2P n m k (E + t) = [n + 2, n, n + 1, n + 2, n + 4].getD t 0 :=
    fun t h1 h2 => t2P_tail n m k t hk hm h1 h2
  have hat : ∀ t < 5, a (E + t) =
      L.getD ([2 * k - 6, 2 * k - 3, 2 * k - 4, 2 * k - 5, 2 * k].getD t 0) 0 := by
    intro t ht
    rw [ha_hi _ (by omega), t2σ_tail m k _ (by omega) (by omega)]
    congr 1
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> split_ifs <;> omega
  refine ⟨T, T, t2σ m k, a, t2P n m k, by omega, ?_, ?_, ?_, ?_,
    by simp [t2P], fun j _ => by simp [t2P], hσlt, ?_, ?_⟩
  · intro j hjJ hjT
    by_cases hjE : j < E
    · rw [t2P_eq_dbl n m k j hm (by omega), t2P_eq_dbl n m k (j+1) hm (by omega)]
      obtain ⟨hd, hp⟩ := dblP_dist n k m j hk (by omega) (by omega)
      rw [hd]
      simp only [a]
      by_cases h8 : j < 8 * m
      · rw [if_pos h8, t2σ_head m k j hjE]
        have := hE (dblσ m j) (by unfold dblσ; rw [if_pos h8]; omega)
        split_ifs <;> constructor <;> omega
      · rw [if_neg h8, t2σ_head m k j hjE]
        have := hO (dblσ m j) (by unfold dblσ; rw [if_neg h8]; omega)
          (by unfold dblσ; rw [if_neg h8]; omega)
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 4 := by omega
      rw [hat t (by omega)]
      interval_cases t
      · rw [show E + 0 = E by omega, hPE, show E + 1 = E + 1 from rfl, hPt 1 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 1 (by omega) (by omega), show E + 1 + 1 = E + 2 by omega, hPt 2 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 2 (by omega) (by omega), show E + 2 + 1 = E + 3 by omega, hPt 3 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 3 (by omega) (by omega), show E + 3 + 1 = E + 4 by omega, hPt 4 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
  · intro hJ; omega
  · intro j hjJ hjT; omega
  · intro j hjJ hjT; omega
  · by_cases h : 0 < E
    · rw [t2σ_head m k 0 h]; simp [dblσ]
    · rw [t2σ_tail m k 0 (by omega) (by omega), if_pos (by omega)]; omega
  · intro i hi
    by_cases him : i < 4 * m
    · have hf : (range T).filter (fun j => t2σ m k j = i) =
          {8 * (i / 4) + i % 4, 8 * (i / 4) + i % 4 + 4} := by
        ext j
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        by_cases hjE : j < E
        · rw [t2σ_head m k j hjE]; unfold dblσ
          by_cases hj : j < 8 * m
          · rw [if_pos hj]; constructor <;> intro h <;> omega
          · rw [if_neg hj]; constructor <;> intro h <;> omega
        · constructor
          · rintro ⟨hj, h⟩
            rw [t2σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
          · intro h; omega
      rw [hf, sum_pair (by omega)]
      have he := hE i him
      have e1 : a (8 * (i / 4) + i % 4) = 1 := by
        simp only [a]; split_ifs <;> omega
      have e2 : a (8 * (i / 4) + i % 4 + 4) = L.getD i 0 - 1 := by
        simp only [a]
        have : t2σ m k (8 * (i / 4) + i % 4 + 4) = i := by
          rw [t2σ_head m k _ (by omega)]; unfold dblσ; split_ifs <;> omega
        rw [this]; split_ifs <;> omega
      rw [e1, e2]; omega
    · by_cases hiz : i = 2 * k - 2 ∨ i = 2 * k - 1
      ·
        have hf : (range T).filter (fun j => t2σ m k j = i) = ∅ := by
          ext j
          rw [mem_filter, mem_range]
          simp only [Finset.notMem_empty, iff_false, not_and]
          intro hj h
          by_cases hjE : j < E
          · rw [t2σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
          · rw [t2σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
        rw [hf, sum_empty]
        rcases hiz with rfl | rfl
        · exact hz2.symm
        · exact hz1.symm
      obtain ⟨j0, hj0, hσ0, hu⟩ : ∃ j0 < T, t2σ m k j0 = i ∧ ∀ j < T, t2σ m k j = i → j = j0 := by
        by_cases hiE : i < 2 * k - 6
        · refine ⟨i + 4 * m, by omega, ?_, ?_⟩
          · rw [t2σ_head m k _ (by omega)]; unfold dblσ; rw [if_neg (by omega)]; omega
          · intro j hj h
            by_cases hjE : j < E
            · rw [t2σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
            · rw [t2σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
        · let t := if i = 2 * k - 6 then 0 else if i = 2 * k - 3 then 1 else if i = 2 * k - 4 then 2
            else if i = 2 * k - 5 then 3 else 4
          refine ⟨E + t, by simp only [t]; split_ifs <;> omega, ?_, ?_⟩
          · rw [t2σ_tail m k _ (by simp only [t]; split_ifs <;> omega)
              (by simp only [t]; split_ifs <;> omega)]
            simp only [t]; split_ifs <;> omega
          · intro j hj h
            by_cases hjE : j < E
            · rw [t2σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
            · rw [t2σ_tail m k j (by omega) (by omega)] at h
              simp only [t]; split_ifs at h ⊢ <;> omega
      have hf : (range T).filter (fun j => t2σ m k j = i) = {j0} := by
        ext j; rw [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; exact hu j hj h
        · rintro rfl; exact ⟨hj0, hσ0⟩
      rw [hf, sum_singleton]
      have : 8 * m ≤ j0 := by
        by_contra hlt
        have := hσ0
        rw [t2σ_head m k _ (by omega)] at this; unfold dblσ at this; rw [if_pos (by omega)] at this
        omega
      rw [ha_hi j0 this, hσ0]
end D5
namespace D5
open Finset D4
private def t3σ (m k j : ℕ) : ℕ :=
  if j < 2 * k - 4 + 4 * m then dblσ m j
  else [2 * k - 4, 2 * k - 1, 2 * k, 2 * k - 3].getD (j - (2 * k - 4 + 4 * m)) 0
private def t3P (n m k j : ℕ) : ℕ := if j = 0 then n + 2 else stdv n (t3σ m k (j - 1)) + stdv n (t3σ m k j)
theorem t3P_eq_dbl (n m k j : ℕ) (hm : 4 * m + 4 ≤ 2 * k) (hj : j ≤ 2 * k - 4 + 4 * m) :
    t3P n m k j = dblP n m j := by
  unfold t3P dblP t3σ
  by_cases h0 : j = 0
  · simp [h0]
  rw [if_neg h0, if_neg h0, if_pos (show j - 1 < 2 * k - 4 + 4 * m by omega)]
  by_cases hj' : j < 2 * k - 4 + 4 * m
  · rw [if_pos hj']
  · rw [if_neg hj', show j - (2 * k - 4 + 4 * m) = 0 by omega]
    simp only [List.getD_cons_zero]
    congr 2; unfold dblσ; rw [if_neg (by omega)]; omega
theorem t3P_tail (n m k t : ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 4 ≤ 2 * k) (ht : 1 ≤ t) (ht5 : t < 4) :
    t3P n m k (2 * k - 4 + 4 * m + t) = [n + 2, n, n + 2, n + 3].getD t 0 := by
  unfold t3P t3σ
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e1 : 2 * k - 4 + 4 * m + t - 1 - (2 * k - 4 + 4 * m) = t - 1 := by omega
  have e2 : 2 * k - 4 + 4 * m + t - (2 * k - 4 + 4 * m) = t := by omega
  rw [e1, e2]
  interval_cases t <;> simp [stdv] <;> split_ifs <;> omega
theorem t3σ_tail (m k j : ℕ) (h1 : 2 * k - 4 + 4 * m ≤ j) (h2 : j < 2 * k - 4 + 4 * m + 4) :
    t3σ m k j = if j = 2 * k - 4 + 4 * m then 2 * k - 4
      else if j = 2 * k - 4 + 4 * m + 1 then 2 * k - 1
      else if j = 2 * k - 4 + 4 * m + 2 then 2 * k else 2 * k - 3 := by
  unfold t3σ
  rw [if_neg (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * k - 4 + 4 * m + t := ⟨j - (2 * k - 4 + 4 * m), by omega⟩
  have ht : t < 4 := by omega
  rw [show 2 * k - 4 + 4 * m + t - (2 * k - 4 + 4 * m) = t by omega]
  interval_cases t <;> simp
theorem t3σ_head (m k j : ℕ) (h : j < 2 * k - 4 + 4 * m) : t3σ m k j = dblσ m j := by
  unfold t3σ; rw [if_pos h]
theorem t3_recipe (n k m : ℕ) (L : List ℕ) (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 4 ≤ 2 * k)
    (hE : ∀ i < 4 * m, L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0)
    (hO : ∀ i, 4 * m ≤ i → i < 2 * k - 4 → L.getD i 0 % 2 = 1)
    (h4 : L.getD (2 * k - 4) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 4) 0)
    (h1 : L.getD (2 * k - 1) 0 % 2 = 0 ∧ 2 ≤ L.getD (2 * k - 1) 0) (h0 : L.getD (2 * k) 0 % 2 = 1)
    (hz2 : L.getD (2 * k - 2) 0 = 0) :
    Recipe n k L := by
  classical
  set E := 2 * k - 4 + 4 * m with hEd
  set T := E + 4 with hTd
  let a : ℕ → ℕ := fun j => if j < 8 * m then (if j % 8 < 4 then 1 else L.getD (t3σ m k j) 0 - 1)
    else L.getD (t3σ m k j) 0
  have ha_hi : ∀ j, 8 * m ≤ j → a j = L.getD (t3σ m k j) 0 := by
    intro j hj; simp only [a]; rw [if_neg (by omega)]
  have hσlt : ∀ j < T, t3σ m k j < 2 * k + 1 := by
    intro j hj
    by_cases h : j < E
    · rw [t3σ_head m k j h]; unfold dblσ; split_ifs <;> omega
    · rw [t3σ_tail m k j (by omega) (by omega)]; split_ifs <;> omega
  have hPE : t3P n m k E = n + 2 := by
    rw [t3P_eq_dbl n m k E hm le_rfl, dblP_eq n k m E hk (by omega) (by omega)]
    split_ifs <;> omega
  have hPt : ∀ t, 1 ≤ t → t < 4 → t3P n m k (E + t) = [n + 2, n, n + 2, n + 3].getD t 0 :=
    fun t h1 h2 => t3P_tail n m k t hk hm h1 h2
  have hat : ∀ t < 4, a (E + t) =
      L.getD ([2 * k - 4, 2 * k - 1, 2 * k, 2 * k - 3].getD t 0) 0 := by
    intro t ht
    rw [ha_hi _ (by omega), t3σ_tail m k _ (by omega) (by omega)]
    congr 1
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> split_ifs <;> omega
  refine ⟨T, T, t3σ m k, a, t3P n m k, by omega, ?_, ?_, ?_, ?_,
    by simp [t3P], fun j _ => by simp [t3P], hσlt, ?_, ?_⟩
  · intro j hjJ hjT
    by_cases hjE : j < E
    · rw [t3P_eq_dbl n m k j hm (by omega), t3P_eq_dbl n m k (j+1) hm (by omega)]
      obtain ⟨hd, hp⟩ := dblP_dist n k m j hk (by omega) (by omega)
      rw [hd]
      simp only [a]
      by_cases h8 : j < 8 * m
      · rw [if_pos h8, t3σ_head m k j hjE]
        have := hE (dblσ m j) (by unfold dblσ; rw [if_pos h8]; omega)
        split_ifs <;> constructor <;> omega
      · rw [if_neg h8, t3σ_head m k j hjE]
        have := hO (dblσ m j) (by unfold dblσ; rw [if_neg h8]; omega)
          (by unfold dblσ; rw [if_neg h8]; omega)
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 3 := by omega
      rw [hat t (by omega)]
      interval_cases t
      · rw [show E + 0 = E by omega, hPE, show E + 1 = E + 1 from rfl, hPt 1 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 1 (by omega) (by omega), show E + 1 + 1 = E + 2 by omega, hPt 2 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt 2 (by omega) (by omega), show E + 2 + 1 = E + 3 by omega, hPt 3 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
  · intro hJ; omega
  · intro j hjJ hjT; omega
  · intro j hjJ hjT; omega
  · by_cases h : 0 < E
    · rw [t3σ_head m k 0 h]; simp [dblσ]
    · rw [t3σ_tail m k 0 (by omega) (by omega), if_pos (by omega)]; omega
  · intro i hi
    by_cases him : i < 4 * m
    · have hf : (range T).filter (fun j => t3σ m k j = i) =
          {8 * (i / 4) + i % 4, 8 * (i / 4) + i % 4 + 4} := by
        ext j
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        by_cases hjE : j < E
        · rw [t3σ_head m k j hjE]; unfold dblσ
          by_cases hj : j < 8 * m
          · rw [if_pos hj]; constructor <;> intro h <;> omega
          · rw [if_neg hj]; constructor <;> intro h <;> omega
        · constructor
          · rintro ⟨hj, h⟩
            rw [t3σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
          · intro h; omega
      rw [hf, sum_pair (by omega)]
      have he := hE i him
      have e1 : a (8 * (i / 4) + i % 4) = 1 := by
        simp only [a]; split_ifs <;> omega
      have e2 : a (8 * (i / 4) + i % 4 + 4) = L.getD i 0 - 1 := by
        simp only [a]
        have : t3σ m k (8 * (i / 4) + i % 4 + 4) = i := by
          rw [t3σ_head m k _ (by omega)]; unfold dblσ; split_ifs <;> omega
        rw [this]; split_ifs <;> omega
      rw [e1, e2]; omega
    · by_cases hiz : i = 2 * k - 2
      ·
        have hf : (range T).filter (fun j => t3σ m k j = i) = ∅ := by
          ext j
          rw [mem_filter, mem_range]
          simp only [Finset.notMem_empty, iff_false, not_and]
          intro hj h
          by_cases hjE : j < E
          · rw [t3σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
          · rw [t3σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
        rw [hf, sum_empty, hiz]
        exact hz2.symm
      obtain ⟨j0, hj0, hσ0, hu⟩ : ∃ j0 < T, t3σ m k j0 = i ∧ ∀ j < T, t3σ m k j = i → j = j0 := by
        by_cases hiE : i < 2 * k - 4
        · refine ⟨i + 4 * m, by omega, ?_, ?_⟩
          · rw [t3σ_head m k _ (by omega)]; unfold dblσ; rw [if_neg (by omega)]; omega
          · intro j hj h
            by_cases hjE : j < E
            · rw [t3σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
            · rw [t3σ_tail m k j (by omega) (by omega)] at h; split_ifs at h <;> omega
        · let t := if i = 2 * k - 4 then 0 else if i = 2 * k - 1 then 1 else if i = 2 * k then 2
            else 3
          refine ⟨E + t, by simp only [t]; split_ifs <;> omega, ?_, ?_⟩
          · rw [t3σ_tail m k _ (by simp only [t]; split_ifs <;> omega)
              (by simp only [t]; split_ifs <;> omega)]
            simp only [t]; split_ifs <;> omega
          · intro j hj h
            by_cases hjE : j < E
            · rw [t3σ_head m k j hjE] at h; unfold dblσ at h; split_ifs at h <;> omega
            · rw [t3σ_tail m k j (by omega) (by omega)] at h
              simp only [t]; split_ifs at h ⊢ <;> omega
      have hf : (range T).filter (fun j => t3σ m k j = i) = {j0} := by
        ext j; rw [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; exact hu j hj h
        · rintro rfl; exact ⟨hj0, hσ0⟩
      rw [hf, sum_singleton]
      have : 8 * m ≤ j0 := by
        by_contra hlt
        have := hσ0
        rw [t3σ_head m k _ (by omega)] at this; unfold dblσ at this; rw [if_pos (by omega)] at this
        omega
      rw [ha_hi j0 this, hσ0]
end D5
namespace D5
open Finset D4
theorem t2_list (n k m : ℕ) (Ld Ls : List ℕ) (e1 e2 o1 o2 o3 : ℕ)
    (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 6 ≤ 2 * k) (hLd : Ld.length = 4 * m)
    (hLs : Ls.length = 2 * k - 6 - 4 * m)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hs : ∀ x ∈ Ls, x % 2 = 1)
    (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) (he2 : e2 % 2 = 0 ∧ 2 ≤ e2) (ho1 : o1 % 2 = 1) (ho2 : o2 % 2 = 1) :
    Recipe n k (Ld ++ Ls ++ [e1, e2, o1, o2, 0, 0, o3]) := by
  have g : ∀ i, (Ld ++ Ls ++ [e1, e2, o1, o2, 0, 0, o3]).getD i 0 = _ := fun i => getD_app3 Ld Ls _ i
  have p : ∀ t, t < 7 → (Ld ++ Ls ++ [e1, e2, o1, o2, 0, 0, o3]).getD (2 * k - 6 + t) 0 =
      [e1, e2, o1, o2, 0, 0, o3].getD t 0 := by
    intro t ht
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 6 + t - Ld.length - Ls.length = t by omega]
  refine t2_recipe n k m _ hk hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [g, if_pos (by omega)]; exact hd _ (getD_mem_of_lt (by omega))
  · intro i hi1 hi2
    rw [g, if_neg (by omega), if_pos (by omega)]; exact hs _ (getD_mem_of_lt (by omega))
  · have := p 0 (by omega); rw [show 2 * k - 6 + 0 = 2 * k - 6 by omega] at this; rw [this]; exact he1
  · have := p 3 (by omega); rw [show 2 * k - 6 + 3 = 2 * k - 3 by omega] at this; rw [this]; exact ho2
  · have := p 2 (by omega); rw [show 2 * k - 6 + 2 = 2 * k - 4 by omega] at this; rw [this]; exact ho1
  · have := p 1 (by omega); rw [show 2 * k - 6 + 1 = 2 * k - 5 by omega] at this; rw [this]; exact he2
  · have := p 4 (by omega); rw [show 2 * k - 6 + 4 = 2 * k - 2 by omega] at this; rw [this]; rfl
  · have := p 5 (by omega); rw [show 2 * k - 6 + 5 = 2 * k - 1 by omega] at this; rw [this]; rfl
theorem t3_list (n k m : ℕ) (Ld Ls : List ℕ) (e1 e2 e3 o : ℕ)
    (hk : 2 * k + 1 ≤ n) (hm : 4 * m + 4 ≤ 2 * k) (hLd : Ld.length = 4 * m)
    (hLs : Ls.length = 2 * k - 4 - 4 * m)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hs : ∀ x ∈ Ls, x % 2 = 1)
    (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) (he3 : e3 % 2 = 0 ∧ 2 ≤ e3) (ho : o % 2 = 1) :
    Recipe n k (Ld ++ Ls ++ [e1, e2, 0, e3, o]) := by
  have g : ∀ i, (Ld ++ Ls ++ [e1, e2, 0, e3, o]).getD i 0 = _ := fun i => getD_app3 Ld Ls _ i
  have p : ∀ t, t < 5 → (Ld ++ Ls ++ [e1, e2, 0, e3, o]).getD (2 * k - 4 + t) 0 =
      [e1, e2, 0, e3, o].getD t 0 := by
    intro t ht
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 4 + t - Ld.length - Ls.length = t by omega]
  refine t3_recipe n k m _ hk hm ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [g, if_pos (by omega)]; exact hd _ (getD_mem_of_lt (by omega))
  · intro i hi1 hi2
    rw [g, if_neg (by omega), if_pos (by omega)]; exact hs _ (getD_mem_of_lt (by omega))
  · have := p 0 (by omega); rw [show 2 * k - 4 + 0 = 2 * k - 4 by omega] at this; rw [this]; exact he1
  · have := p 3 (by omega); rw [show 2 * k - 4 + 3 = 2 * k - 1 by omega] at this; rw [this]; exact he3
  · have := p 4 (by omega); rw [show 2 * k - 4 + 4 = 2 * k by omega] at this; rw [this]; exact ho
  · have := p 2 (by omega); rw [show 2 * k - 4 + 2 = 2 * k - 2 by omega] at this; rw [this]; rfl
theorem real_T2 (Ev Od : List ℕ) (m l : ℕ) (hEv : Ev.length = 4 * m + 2) (hOd : Od.length = 2 * l + 1)
    (hl : 1 ≤ l) (he : ∀ x ∈ Ev, x % 2 = 0 ∧ 2 ≤ x) (ho : ∀ x ∈ Od, x % 2 = 1) :
    Real ((Ev ++ [0, 0] : List ℕ) : Multiset ℕ) (Od : Multiset ℕ) := by
  obtain ⟨e1, e2, hxe⟩ := take_drop_two (l := Ev) (a := 4 * m) (by omega)
  have hEv' : Ev = Ev.take (4 * m) ++ [e1, e2] := by rw [← hxe, List.take_append_drop]
  have hdrop : (Od.drop (2 * l - 2)).length = 3 := by simp; omega
  obtain ⟨o1, o2, o3, h3⟩ : ∃ a b c, Od.drop (2 * l - 2) = [a, b, c] := by
    rcases h : Od.drop (2 * l - 2) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> rw [h] at hdrop <;>
      simp at hdrop
    exact ⟨a, b, c, rfl⟩
  have hOd' : Od = Od.take (2 * l - 2) ++ [o1, o2, o3] := by rw [← h3, List.take_append_drop]
  set Ed := Ev.take (4 * m)
  set Os := Od.take (2 * l - 2)
  have lEd : Ed.length = 4 * m := by simp [Ed]; omega
  have lOs : Os.length = 2 * l - 2 := by simp [Os]; omega
  have mEd : ∀ x ∈ Ed, x % 2 = 0 ∧ 2 ≤ x := fun x h => he x (List.mem_of_mem_take h)
  have mOs : ∀ x ∈ Os, x % 2 = 1 := fun x h => ho x (List.mem_of_mem_take h)
  have me : ∀ x ∈ [e1, e2], x % 2 = 0 ∧ 2 ≤ x := fun x h => he x (by
    rw [hEv']; exact List.mem_append_right _ h)
  have mo : ∀ x ∈ [o1, o2, o3], x % 2 = 1 := fun x h => ho x (by
    rw [hOd']; exact List.mem_append_right _ h)
  set segs : List (Bool × List ℕ) := [(true, Ed), (false, Os), (true, [e1, e2]), (false, [o1, o2]),
    (true, [0, 0]), (false, [o3])]
  have hM : (↑(segM segs) : Multiset ℕ) = ((Ev ++ [0, 0] : List ℕ) : Multiset ℕ) := by
    conv_rhs => rw [hEv']
    simp only [segs, segM, if_true, Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
      List.append_assoc]
  have hU : (↑(segU segs) : Multiset ℕ) = (Od : Multiset ℕ) := by
    conv_rhs => rw [hOd']
    simp only [segs, segU, if_true, Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
      List.append_assoc, List.cons_append, List.singleton_append]
  have hcX : Multiset.card ((Ev ++ [0, 0] : List ℕ) : Multiset ℕ) = 4 * m + 4 := by simp; omega
  have hcY : Multiset.card (↑Od : Multiset ℕ) = 2 * l + 1 := by simp; omega
  refine seg_recipe_real _ _ segs hM hU (by omega) ?_ ?_ ?_ (by simp [segs])
  · have hL : segL segs = Ed ++ Os ++ [e1, e2, o1, o2, 0, 0, o3] := by
      simp [segs, segL]
    rw [hL, hcX, hcY]
    exact t2_list _ _ m Ed Os e1 e2 o1 o2 o3 (by omega) (by omega) lEd (by omega) mEd mOs
      (me _ (by simp)) (me _ (by simp)) (mo _ (by simp)) (mo _ (by simp))
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;>
      first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
theorem real_T3 (Ev Od : List ℕ) (m l : ℕ) (hEv : Ev.length = 4 * m + 3) (hOd : Od.length = 2 * l + 1)
    (he : ∀ x ∈ Ev, x % 2 = 0 ∧ 2 ≤ x) (ho : ∀ x ∈ Od, x % 2 = 1) :
    Real ((Ev ++ [0] : List ℕ) : Multiset ℕ) (Od : Multiset ℕ) := by
  have hdrop : (Ev.drop (4 * m)).length = 3 := by simp; omega
  obtain ⟨e1, e2, e3, h3⟩ : ∃ a b c, Ev.drop (4 * m) = [a, b, c] := by
    rcases h : Ev.drop (4 * m) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> rw [h] at hdrop <;>
      simp at hdrop
    exact ⟨a, b, c, rfl⟩
  have hEv' : Ev = Ev.take (4 * m) ++ [e1, e2, e3] := by rw [← h3, List.take_append_drop]
  obtain ⟨o, Os', ho'⟩ : ∃ o Os', Od = Os' ++ [o] := by
    rcases List.eq_nil_or_concat Od with h | ⟨L, b, h⟩
    · rw [h] at hOd; simp at hOd
    · exact ⟨b, L, by rw [h, List.concat_eq_append]⟩
  set Ed := Ev.take (4 * m)
  have lEd : Ed.length = 4 * m := by simp [Ed]; omega
  have lOs : Os'.length = 2 * l := by rw [ho'] at hOd; simp at hOd; omega
  have mEd : ∀ x ∈ Ed, x % 2 = 0 ∧ 2 ≤ x := fun x h => he x (List.mem_of_mem_take h)
  have mOs : ∀ x ∈ Os', x % 2 = 1 := fun x h => ho x (by rw [ho']; exact List.mem_append_left _ h)
  have me : ∀ x ∈ [e1, e2, e3], x % 2 = 0 ∧ 2 ≤ x := fun x h => he x (by
    rw [hEv']; exact List.mem_append_right _ h)
  have mo : o % 2 = 1 := ho o (by rw [ho']; simp)
  set segs : List (Bool × List ℕ) := [(true, Ed), (false, Os'), (true, [e1, e2, 0, e3]), (false, [o])]
  have hM : (↑(segM segs) : Multiset ℕ) = ((Ev ++ [0] : List ℕ) : Multiset ℕ) := by
    conv_rhs => rw [hEv']
    simp only [segs, segM, if_true, Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
      List.append_assoc]
    apply coe_perm
    simp only [List.cons_append, List.nil_append, List.singleton_append]
    exact List.perm_iff_count.2 fun a => by simp [List.count_cons, List.count_append]; omega
  have hU : (↑(segU segs) : Multiset ℕ) = (Od : Multiset ℕ) := by
    rw [ho']
    simp only [segs, segU, if_true, Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  have hcX : Multiset.card ((Ev ++ [0] : List ℕ) : Multiset ℕ) = 4 * m + 4 := by simp; omega
  have hcY : Multiset.card (↑Od : Multiset ℕ) = 2 * l + 1 := by simp; omega
  refine seg_recipe_real _ _ segs hM hU (by omega) ?_ ?_ ?_ (by simp [segs])
  · have hL : segL segs = Ed ++ Os' ++ [e1, e2, 0, e3, o] := by
      simp [segs, segL]
    rw [hL, hcX, hcY]
    exact t3_list _ _ m Ed Os' e1 e2 e3 o (by omega) (by omega) lEd (by omega) mEd mOs
      (me _ (by simp)) (me _ (by simp)) mo
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;>
      first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5

namespace D5
open Finset D4
set_option maxHeartbeats 1600000 in
theorem fig18_cert (t u v : ℕ) (ht : t % 2 = 1) (hu : u % 2 = 0) (hu2 : 2 ≤ u) (hv : v % 2 = 1) :
    CertP {t} {u, v} (fun _ la _ => la = 0) := by
  classical
  set N := t + u + v + 4 with hN
  set b := (t + 7) / 2 with hb
  set a := b + (v - 1) / 2 with ha
  have hbt : 2 * b = t + 7 := by omega
  have hav : 2 * a = t + 6 + v := by omega
  set K1 : Finset ℕ := Icc a (N + 1 - a)
  set K2 : Finset ℕ := ({3} : Finset ℕ) ∪ Icc b (a - 1) ∪ Icc (N + 3 - a) (N + 2 - b)
  set K0 : Finset ℕ := Icc 4 (b - 1) ∪ {N + 2 - a} ∪ Icc (N + 3 - b) (N - 2)
  have m1 : ∀ y, y ∈ K1 ↔ a ≤ y ∧ y ≤ N + 1 - a := fun y => by simp [K1]
  have m2 : ∀ y, y ∈ K2 ↔ y = 3 ∨ (b ≤ y ∧ y ≤ a - 1) ∨ (N + 3 - a ≤ y ∧ y ≤ N + 2 - b) :=
    fun y => by simp [K2, or_assoc]
  have m0 : ∀ y, y ∈ K0 ↔ (4 ≤ y ∧ y ≤ b - 1) ∨ y = N + 2 - a ∨ (N + 3 - b ≤ y ∧ y ≤ N - 2) :=
    fun y => by simp [K0, or_assoc]; tauto
  have c1 : K1.card = u := by simp only [K1, Nat.card_Icc]; omega
  have c2 : K2.card = v := by
    simp only [K2]
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · simp only [card_singleton, Nat.card_Icc]; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
  have c0 : K0.card = t := by
    simp only [K0]
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · simp only [card_singleton, Nat.card_Icc]; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
  have hN1 : N ≠ 1 := by omega
  have hN2 : N ≠ 2 := by omega
  let cnt : ℕ → ℕ := fun c => if c = 1 then u else if c = 2 then v else t
  let K : ℕ → Finset ℕ := fun c => if c = 1 then K1 else if c = 2 then K2 else K0
  have KN : K N = K0 := by simp only [K, if_neg hN1, if_neg hN2]
  have K_1 : K 1 = K1 := by simp only [K, if_true]
  have K_2 : K 2 = K2 := by simp only [K]; rfl
  have hU : ∀ c, c ∈ ({N} : Finset ℕ) ∪ {1, 2} ↔ c = N ∨ c = 1 ∨ c = 2 := fun c => by simp; tauto
  have hKm : ∀ c, c ∈ ({N} : Finset ℕ) ∪ {1, 2} → ∀ y ∈ K c, 3 ≤ y ∧ y ≤ N - 2 := by
    intro c hc y hy
    rw [hU] at hc
    rcases hc with rfl | rfl | rfl
    · rw [KN, m0] at hy; omega
    · rw [K_1, m1] at hy; omega
    · rw [K_2, m2] at hy; omega
  refine ⟨N, 0, N - 1, {N}, {1, 2}, cnt, K, rfl, ?_, ?_, ?_, by omega, by omega, by omega,
    ?_, by simp <;> omega, by simp <;> omega, by simp <;> omega, by simp <;> omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp [cnt, hN1, hN2]
  · simp [cnt]
  · rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  · intro c hc; rw [hU] at hc; omega
  · intro c hc y hy
    have := hKm c hc y hy
    refine ⟨by omega, ?_, by omega, by omega⟩
    rw [hU]; omega
  · intro c hc c' hc' hne
    rw [hU] at hc hc'
    rw [disjoint_left]
    intro y hy hy'
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      simp only [KN, K_1, K_2, m0, m1, m2] at hy hy' <;> omega
  · intro c hc
    rw [hU] at hc
    rcases hc with rfl | rfl | rfl
    · rw [KN, c0]; simp [cnt, hN1, hN2]
    · rw [K_1, c1]; simp [cnt]
    · rw [K_2, c2]; simp [cnt]
  · intro δ d1 d2
    have memN : N ∈ ({N} : Finset ℕ) ∪ {1, 2} := by simp
    have mem1 : (1 : ℕ) ∈ ({N} : Finset ℕ) ∪ {1, 2} := by simp
    have mem2 : (2 : ℕ) ∈ ({N} : Finset ℕ) ∪ {1, 2} := by simp
    by_cases e0 : δ = N
    · exact Or.inr (Or.inl ⟨N, by simp, by unfold Nat.dist; omega⟩)
    by_cases e1 : δ = N - 1
    · exact Or.inl (by unfold Nat.dist; omega)
    by_cases e2 : δ = N - 2
    · exact Or.inr (Or.inr (Or.inl ⟨1, by simp, by unfold Nat.dist; omega⟩))
    by_cases e3 : δ = N - 3
    · exact Or.inr (Or.inr (Or.inl ⟨2, by simp, by unfold Nat.dist; omega⟩))
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases r1 : δ = 1
    · exact ⟨2, mem2, 3, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
    by_cases r2 : δ ≤ b - 3
    · exact ⟨N, memN, N - δ, by rw [KN, m0]; omega, by unfold Nat.dist; omega⟩
    by_cases r3 : δ ≤ a - 3
    · exact ⟨2, mem2, δ + 2, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
    by_cases r4 : δ = a - 2
    · exact ⟨N, memN, N + 2 - a, by rw [KN, m0]; omega, by unfold Nat.dist; omega⟩
    by_cases r5 : δ ≤ N - a
    · exact ⟨1, mem1, δ + 1, by rw [K_1, m1]; omega, by unfold Nat.dist; omega⟩
    by_cases r6 : δ ≤ N - b
    · exact ⟨2, mem2, δ + 2, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
    · exact ⟨N, memN, N - δ, by rw [KN, m0]; omega, by unfold Nat.dist; omega⟩
end D5

namespace D5
open Finset D4
theorem engine_real_gen (N T J : ℕ) (P a v : ℕ → ℕ) (cnt : ℕ → ℕ) (C S : Finset ℕ)
    (F : ℕ → Finset ℕ) (lo0 n0 : ℕ) (X Y : Multiset ℕ) (hT : 0 < T)
    (hpre : ∀ j, j < J → j + 1 < T →
      Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0)
    (hsw : J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧ (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0))
    (hpost : ∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0))
    (hev : ∀ j, J ≤ j → j < T → a j % 2 = 0)
    (h0 : n0 = ∑ i ∈ Ico 0 T, a i ∧ 2 * lo0 + n0 = P 0 + 1)
    (hPv : ∀ j, j + 1 < T → P (j+1) = v j + v (j+1)) (hv : ∀ i < T, v i ∈ C)
    (hN : N = 1 + Multiset.card X + Multiset.card Y + X.sum + Y.sum)
    (hSC : S ⊆ C) (hX : S.val.map cnt = X) (hY : (C \ S).val.map cnt = Y)
    (hC : ∀ c ∈ C, 0 < c ∧ c < N)
    (hpool : ∀ y, lo0 ≤ y → y < lo0 + n0 → 0 < y ∧ y < N ∧ y ∉ C)
    (hF : ∀ c ∈ C, ∀ y ∈ F c, 0 < y ∧ y < N ∧ y ∉ C ∧ (y < lo0 ∨ lo0 + n0 ≤ y))
    (hFd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (F c) (F c'))
    (hcnt : ∀ c ∈ C, cnt c = (F c).card + ∑ i ∈ (range T).filter (fun i => v i = c), a i)
    (hpair : ∀ c ∈ S, N - c ∈ S)
    (hstart : ∀ δ, 1 ≤ δ → δ ≤ N →
      δ = N ∨ (∃ c ∈ C, N - c = δ) ∨ (∃ c ∈ C, ∃ y ∈ F c, Nat.dist c y = δ) ∨
        ∃ x ∈ Ico lo0 (lo0 + n0), Nat.dist (v 0) x = δ) :
    Real X Y := by
  classical
  set B := eB T P a lo0 n0 with hBdef
  set Kc := keptAt T v B with hKcdef
  have hKsub : ∀ c, Kc c ⊆ Ico lo0 (lo0 + n0) := fun c =>
    engine_kept_sub T J P a v lo0 n0 hpre hsw hpost hev h0 c hT
  have hKcard : ∀ c, (Kc c).card = ∑ i ∈ (range T).filter (fun i => v i = c), a i := fun c =>
    engine_count T J P a v lo0 n0 hpre hsw hpost hev h0 c
  let K : ℕ → Finset ℕ := fun c => Kc c ∪ F c
  have hKF : ∀ c ∈ C, Disjoint (Kc c) (F c) := by
    intro c hc
    rw [disjoint_left]; intro y hy hy'
    have h1 := mem_Ico.1 (hKsub c hy)
    have := hF c hc y hy'; omega
  refine ⟨N, C, S, cnt, K, hN, hSC, hX, hY, hC, ?_, ?_, ?_, ?_⟩
  · intro c hc y hy
    rcases mem_union.1 hy with hy | hy
    · have h1 := mem_Ico.1 (hKsub c hy)
      exact hpool y h1.1 h1.2
    · obtain ⟨a1, a2, a3, -⟩ := hF c hc y hy
      exact ⟨a1, a2, a3⟩
  · intro c hc c' hc' hne
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, disjoint_union_right.2 ⟨?_, hFd c hc c' hc' hne⟩⟩
    · exact engine_disjoint T J P a v lo0 n0 hpre hsw hpost hev h0 hne
    · rw [disjoint_left]; intro y hy hy'
      have h1 := mem_Ico.1 (hKsub c hy)
      have := hF c' hc' y hy'; omega
    · rw [disjoint_left]; intro y hy hy'
      have h1 := mem_Ico.1 (hKsub c' hy')
      have := hF c hc y hy; omega
  · intro c hc
    rw [card_union_of_disjoint (hKF c hc), hKcard, hcnt c hc]; ring
  · refine pair_move N C S K (fun c hc => le_of_lt (hC c hc).2) hSC hpair ?_
    intro δ h1 h2
    rcases hstart δ h1 h2 with h | h | ⟨c, hc, y, hy, hd⟩ | ⟨x, hx, hd⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, hc, y, mem_union_right _ hy, hd⟩)
    · have hx0 : x ∈ B 0 := by
        rw [hBdef, eB_zero T J P a lo0 n0 hpre hsw hpost hev h0 hT]; exact hx
      obtain ⟨c, ⟨i, hi, rfl⟩, y, hy, hd'⟩ := chain_cover T v B
        (eB_sym T J P a v lo0 n0 hpre hsw hpost hev h0 hPv) (by simp [hBdef, eB]) x hx0
      exact Or.inr (Or.inr ⟨v i, hv i hi, y, mem_union_left _ hy, hd'.trans hd⟩)
end D5

namespace D5
open Finset D4
set_option maxHeartbeats 1600000 in
theorem fig20_cert (e1 e2 o : ℕ) (he : e1 % 2 = 0) (he2 : 2 ≤ e1) (ho : o % 2 = 1) :
    CertP {o} {e1, e2} (fun _ la _ => la = 0) := by
  classical
  set n := 3 + e1 + e2 + o with hn
  set s := (e1 - 2) / 2 with hs
  set t := (o - 1) / 2 with ht
  have hs2 : 2 * s + 2 = e1 := by omega
  have ht2 : 2 * t + 1 = o := by omega
  set K2 : Finset ℕ := ({1, n - 1} : Finset ℕ) ∪ Icc 4 (3 + s) ∪ Icc (n - 1 - s) (n - 2)
  set Kn : Finset ℕ := Icc (4 + s) (4 + s + t) ∪ Icc (n - 1 - s - t) (n - 2 - s)
  set K3 : Finset ℕ := Icc (5 + s + t) (n - 2 - s - t)
  have m2 : ∀ y, y ∈ K2 ↔ y = 1 ∨ y = n - 1 ∨ (4 ≤ y ∧ y ≤ 3 + s) ∨ (n - 1 - s ≤ y ∧ y ≤ n - 2) :=
    fun y => by simp [K2, or_assoc]
  have mn : ∀ y, y ∈ Kn ↔ (4 + s ≤ y ∧ y ≤ 4 + s + t) ∨ (n - 1 - s - t ≤ y ∧ y ≤ n - 2 - s) :=
    fun y => by simp [Kn]
  have m3 : ∀ y, y ∈ K3 ↔ 5 + s + t ≤ y ∧ y ≤ n - 2 - s - t := fun y => by simp [K3]
  have c2 : K2.card = e1 := by
    simp only [K2]
    rw [card_union_of_disjoint, card_union_of_disjoint, card_pair (by omega)]
    · simp only [Nat.card_Icc]; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
  have cn : Kn.card = o := by
    simp only [Kn]
    rw [card_union_of_disjoint]
    · simp only [Nat.card_Icc]; omega
    · rw [disjoint_left]; intro y h1 h2; simp at h1 h2; omega
  have c3 : K3.card = e2 := by simp only [K3, Nat.card_Icc]; omega
  have hn2 : n ≠ 2 := by omega
  have hn3 : n ≠ 3 := by omega
  let cnt : ℕ → ℕ := fun c => if c = 2 then e1 else if c = 3 then e2 else o
  let K : ℕ → Finset ℕ := fun c => if c = 2 then K2 else if c = 3 then K3 else Kn
  have K_n : K n = Kn := by simp only [K, if_neg hn2, if_neg hn3]
  have K_2 : K 2 = K2 := by simp only [K, if_true]
  have K_3 : K 3 = K3 := by simp only [K]; rfl
  have hU : ∀ c, c ∈ ({n} : Finset ℕ) ∪ {2, 3} ↔ c = n ∨ c = 2 ∨ c = 3 := fun c => by simp; tauto
  have hKm : ∀ c, c ∈ ({n} : Finset ℕ) ∪ {2, 3} → ∀ y ∈ K c,
      y ≤ n + 1 ∧ y ≠ n ∧ y ≠ 2 ∧ y ≠ 3 ∧ y ≠ 0 ∧ y ≠ n + 1 := by
    intro c hc y hy
    rw [hU] at hc
    rcases hc with rfl | rfl | rfl
    · rw [K_n, mn] at hy; omega
    · rw [K_2, m2] at hy; omega
    · rw [K_3, m3] at hy; omega
  refine ⟨n + 1, 0, n + 1, {n}, {2, 3}, cnt, K, rfl, ?_, ?_, ?_, by omega, le_rfl, by omega,
    ?_, by simp; omega, by simp, by simp, by simp <;> omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp [cnt, hn2, hn3]
  · simp [cnt]
  · rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  · intro c hc; rw [hU] at hc; omega
  · intro c hc y hy
    have := hKm c hc y hy
    refine ⟨this.1, ?_, this.2.2.2.2.1, this.2.2.2.2.2⟩
    rw [hU]; omega
  · intro c hc c' hc' hne
    rw [hU] at hc hc'
    rw [disjoint_left]
    intro y hy hy'
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      simp only [K_n, K_2, K_3, m2, mn, m3] at hy hy' <;> omega
  · intro c hc
    rw [hU] at hc
    rcases hc with rfl | rfl | rfl
    · rw [K_n, cn]; simp [cnt, hn2, hn3]
    · rw [K_2, c2]; simp [cnt]
    · rw [K_3, c3]; simp [cnt]
  · intro δ d1 d2
    have memn : n ∈ ({n} : Finset ℕ) ∪ {2, 3} := by simp
    have mem2 : (2 : ℕ) ∈ ({n} : Finset ℕ) ∪ {2, 3} := by simp
    have mem3 : (3 : ℕ) ∈ ({n} : Finset ℕ) ∪ {2, 3} := by simp
    by_cases e0 : δ = n + 1
    · exact Or.inl (by unfold Nat.dist; omega)
    by_cases e1' : δ = n
    · exact Or.inr (Or.inl ⟨n, by simp, by unfold Nat.dist; omega⟩)
    by_cases e2' : δ = n - 1
    · exact Or.inr (Or.inr (Or.inl ⟨2, by simp, by unfold Nat.dist; omega⟩))
    by_cases e3 : δ = n - 2
    · exact Or.inr (Or.inr (Or.inl ⟨3, by simp, by unfold Nat.dist; omega⟩))
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases r1 : δ = 1
    · exact ⟨2, mem2, 1, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
    by_cases r2 : δ ≤ 1 + s
    · exact ⟨2, mem2, δ + 2, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
    by_cases r3 : δ ≤ s + 1 + t
    · exact ⟨n, memn, n - δ, by rw [K_n, mn]; omega, by unfold Nat.dist; omega⟩
    by_cases r4 : δ ≤ n - 5 - s - t
    · exact ⟨3, mem3, δ + 3, by rw [K_3, m3]; omega, by unfold Nat.dist; omega⟩
    by_cases r5 : δ ≤ n - 4 - s
    · exact ⟨n, memn, n - δ, by rw [K_n, mn]; omega, by unfold Nat.dist; omega⟩
    by_cases r6 : δ ≤ n - 4
    · exact ⟨2, mem2, δ + 2, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
    · exact ⟨2, mem2, n - 1, by rw [K_2, m2]; omega, by unfold Nat.dist; omega⟩
end D5

namespace D5
open Finset D4
private def f19v (n k j : ℕ) : ℕ :=
  if j = 2 * k - 2 then k + 1 else if j = 2 * k - 1 then n - k else if j = 2 * k then k else stdv n j
private def fig19C (n k : ℕ) : Finset ℕ := Icc 1 (k+1) ∪ ({n-k} ∪ Icc (n-k+2) n)
private def inv19 (n k c : ℕ) : ℕ :=
  if c ≤ k - 1 then 2 * (c - 1) else if c = k then 2 * k else if c = k + 1 then 2 * k - 2
  else if c = n - k then 2 * k - 1 else 2 * (n - c) + 1
section
variable (n k : ℕ) (hk2 : 2 ≤ k) (hk : 2 * k + 3 ≤ n)
include hk2 hk
theorem f19v_mem (j : ℕ) (hj : j < 2 * k + 1) : f19v n k j ∈ fig19C n k := by
  unfold f19v fig19C stdv; split_ifs <;> simp only [mem_union, mem_Icc, mem_singleton] <;>
    first | omega | simp
theorem inv19_f19v (j : ℕ) (hj : j < 2 * k + 1) : inv19 n k (f19v n k j) = j := by
  unfold f19v inv19 stdv; split_ifs <;> omega
theorem f19v_inv19 (c : ℕ) (hc : c ∈ fig19C n k) : f19v n k (inv19 n k c) = c := by
  simp only [fig19C, mem_union, mem_Icc, mem_singleton] at hc
  unfold f19v inv19 stdv; split_ifs <;> omega
theorem inv19_lt (c : ℕ) (hc : c ∈ fig19C n k) : inv19 n k c < 2 * k + 1 := by
  simp only [fig19C, mem_union, mem_Icc, mem_singleton] at hc
  unfold inv19; split_ifs <;> omega
theorem f19v_inj (i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (h : f19v n k i = f19v n k j) :
    i = j := by
  rw [← inv19_f19v n k hk2 hk i hi, ← inv19_f19v n k hk2 hk j hj, h]
theorem f19v_pair (j : ℕ) (hj : j < 2 * k) :
    f19v n k (if j % 2 = 0 then j + 1 else j - 1) = n + 1 - f19v n k j := by
  unfold f19v stdv; split_ifs <;> omega
theorem f19v_bounds (j : ℕ) (hj : j < 2 * k + 1) : 0 < f19v n k j ∧ f19v n k j < n + 1 := by
  unfold f19v stdv; split_ifs <;> omega
end
theorem recipe19_real (n k J T : ℕ) (σ a P : ℕ → ℕ) (L : List ℕ) (I : Finset ℕ)
    (hk2 : 2 ≤ k) (hk : 2 * k + 3 ≤ n) (hlen : L.length = 2 * k + 1) (hsum : n - 2 * k - 1 = L.sum)
    (hT : 0 < T)
    (hpre : ∀ j, j < J → j + 1 < T →
      Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0)
    (hsw : J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧
      (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0))
    (hpost : ∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0))
    (hev : ∀ j, J ≤ j → j < T → a j % 2 = 0)
    (hP0 : P 0 = n + 2) (hPv : ∀ j, j + 1 < T → P (j+1) = f19v n k (σ j) + f19v n k (σ (j+1)))
    (hσ : ∀ j < T, σ j < 2 * k + 1) (hσ0 : σ 0 = 0)
    (hcnt : ∀ i < 2 * k + 1, (if f19v n k i = 2 then 2 else 0) +
      ∑ j ∈ (range T).filter (fun j => σ j = i), a j = L.getD i 0)
    (hI : I ⊆ range (2 * k)) (hIp : ∀ j ∈ I, (if j % 2 = 0 then j + 1 else j - 1) ∈ I) :
    Real (I.val.map fun j => L.getD j 0)
      ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0) := by
  classical
  set v : ℕ → ℕ := fun j => f19v n k (σ j) with hvdef
  let cnt : ℕ → ℕ := fun c => L.getD (inv19 n k c) 0
  let F : ℕ → Finset ℕ := fun c => if c = 2 then {k + 2, n - k + 1} else ∅
  have hinjI : ∀ s ⊆ range (2 * k + 1), Set.InjOn (f19v n k) (s : Set ℕ) := by
    intro s hs i hi j hj h
    exact f19v_inj n k hk2 hk i j (mem_range.1 (hs hi)) (mem_range.1 (hs hj)) h
  have hmap : ∀ s ⊆ range (2 * k + 1),
      (s.image (f19v n k)).val.map cnt = s.val.map fun j => L.getD j 0 := by
    intro s hs
    rw [Finset.image_val_of_injOn (hinjI s hs), Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj => ?_
    simp only [Function.comp, cnt, inv19_f19v n k hk2 hk j (mem_range.1 (hs hj))]
  have hIT : I ⊆ range (2 * k + 1) := fun j hj => by
    have := mem_range.1 (hI hj); exact mem_range.2 (by omega)
  have hCeq : fig19C n k = (range (2 * k + 1)).image (f19v n k) := by
    ext c; constructor
    · intro hc
      exact mem_image.2 ⟨_, mem_range.2 (inv19_lt n k hk2 hk c hc), f19v_inv19 n k hk2 hk c hc⟩
    · intro hc
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
      exact f19v_mem n k hk2 hk j (mem_range.1 hj)
  have hCcard : (fig19C n k).card = 2 * k + 1 := by
    rw [hCeq, card_image_of_injOn (hinjI _ subset_rfl), card_range]
  have h2C : (2 : ℕ) ∈ fig19C n k := by simp only [fig19C, mem_union, mem_Icc]; omega
  have hsumT : ∑ i ∈ Ico 0 T, a i = n - 2 * k - 3 := by
    have e1 : ∑ i ∈ Ico 0 T, a i =
        ∑ i ∈ range (2 * k + 1), ∑ j ∈ (range T).filter (fun j => σ j = i), a j := by
      rw [← range_eq_Ico, ← sum_fiberwise_of_maps_to (g := σ) (t := range (2 * k + 1))
        (fun j hj => mem_range.2 (hσ j (mem_range.1 hj)))]
    have e2 : ∑ i ∈ range (2 * k + 1), (if f19v n k i = 2 then 2 else 0) = 2 := by
      rw [← sum_filter]
      have : (range (2 * k + 1)).filter (fun i => f19v n k i = 2) = {inv19 n k 2} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hi, h⟩; rw [← h, inv19_f19v n k hk2 hk i hi]
        · rintro rfl; exact ⟨inv19_lt n k hk2 hk 2 h2C, f19v_inv19 n k hk2 hk 2 h2C⟩
      rw [this, sum_singleton]
    have e3 : ∑ i ∈ range (2 * k + 1), ((if f19v n k i = 2 then 2 else 0) +
        ∑ j ∈ (range T).filter (fun j => σ j = i), a j) = L.sum := by
      rw [sum_congr rfl fun i hi => hcnt i (mem_range.1 hi), ← hlen, sum_getD]
    rw [sum_add_distrib, e2] at e3
    omega
  refine engine_real_gen (n + 1) T J P a v cnt (fig19C n k) (I.image (f19v n k)) F (k + 3)
    (n - 2 * k - 3) _ _ hT hpre hsw hpost hev ⟨hsumT.symm, by omega⟩ hPv
    (fun i hi => f19v_mem n k hk2 hk _ (hσ i hi)) ?_ ?_ (hmap I hIT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·
    have h1 : (I.val.map fun j => L.getD j 0).sum + ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0).sum
        = L.sum := by
      change ∑ j ∈ I, L.getD j 0 + ∑ j ∈ range (2 * k + 1) \ I, L.getD j 0 = _
      rw [add_comm, sum_sdiff hIT, ← hlen, sum_getD]
    have h2 : Multiset.card (I.val.map fun j => L.getD j 0) +
        Multiset.card ((range (2 * k + 1) \ I).val.map fun j => L.getD j 0) = 2 * k + 1 := by
      simp only [Multiset.card_map, Finset.card_val]
      rw [card_sdiff_of_subset hIT, card_range]
      have := card_le_card hIT; rw [card_range] at this; omega
    omega
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    exact f19v_mem n k hk2 hk j (mem_range.1 (hIT hj))
  · have : fig19C n k \ I.image (f19v n k) = (range (2 * k + 1) \ I).image (f19v n k) := by
      rw [hCeq, image_sdiff_of_injOn (hinjI _ subset_rfl) hIT]
    rw [this]; exact hmap _ sdiff_subset
  · intro c hc
    simp only [fig19C, mem_union, mem_Icc, mem_singleton] at hc; omega
  · intro y h1 h2
    simp only [fig19C, mem_union, mem_Icc, mem_singleton]; omega
  · intro c hc y hy
    simp only [F] at hy
    split_ifs at hy
    · simp only [mem_insert, mem_singleton] at hy
      simp only [fig19C, mem_union, mem_Icc, mem_singleton]; omega
    · simp at hy
  · intro c _ c' _ hne
    simp only [F]; split_ifs <;> first | omega | simp
  · intro c hc
    have hi := inv19_lt n k hk2 hk c hc
    have := hcnt _ hi
    rw [f19v_inv19 n k hk2 hk c hc] at this
    simp only [cnt, F]
    rw [← this]
    congr 1
    · by_cases h : c = 2
      · subst h; rw [if_pos rfl, if_pos rfl, card_pair (by omega)]
      · rw [if_neg h, if_neg h, card_empty]
    · refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_range, hvdef]
      constructor <;> rintro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩
      · rw [h, f19v_inv19 n k hk2 hk c hc]
      · rw [← h, inv19_f19v n k hk2 hk _ (hσ j hj)]
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    have hjr := mem_range.1 (hI hj)
    refine mem_image.2 ⟨_, hIp j hj, ?_⟩
    exact f19v_pair n k hk2 hk j hjr
  · intro δ d1 d2
    rcases fig19_start n k hk2 hk δ d1 d2 with h | ⟨c, hc, hd⟩ | h | h | ⟨x, hx, hd⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, hc, hd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨2, h2C, k + 2, by simp [F], h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, h2C, n - k + 1, by simp [F], h⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨x, ?_, ?_⟩))
      · simp only [mem_Ico] at hx ⊢; omega
      · have : v 0 = 1 := by
          simp only [hvdef, hσ0, f19v, stdv]; split_ifs <;> omega
        rw [this]; exact hd
end D5

namespace D5
open Finset D4
private def Recipe19 (n k : ℕ) (K : List ℕ) : Prop :=
  ∃ (J T : ℕ) (σ a P : ℕ → ℕ), 0 < T ∧
    (∀ j, j < J → j + 1 < T → Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0) ∧
    (J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧
      (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0)) ∧
    (∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0)) ∧
    (∀ j, J ≤ j → j < T → a j % 2 = 0) ∧
    P 0 = n + 2 ∧ (∀ j, j + 1 < T → P (j+1) = f19v n k (σ j) + f19v n k (σ (j+1))) ∧
    (∀ j < T, σ j < 2 * k + 1) ∧ σ 0 = 0 ∧
    (∀ i < 2 * k + 1, ∑ j ∈ (range T).filter (fun j => σ j = i), a j = K.getD i 0)
private def tAσ (M k j : ℕ) : ℕ :=
  if j < 2 * k - 6 + 4 * M then dblσ M j
  else [2 * k - 6, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k - 4, 2 * k - 3,
    2 * k - 6].getD (j - (2 * k - 6 + 4 * M)) 0
private def tAP (n M k j : ℕ) : ℕ := if j = 0 then n + 2 else f19v n k (tAσ M k (j - 1)) + f19v n k (tAσ M k j)
theorem tAσ_head (M k j : ℕ) (h : j < 2 * k - 6 + 4 * M) : tAσ M k j = dblσ M j := by
  unfold tAσ; rw [if_pos h]
theorem tAσ_tail (M k t : ℕ) :
    tAσ M k (2 * k - 6 + 4 * M + t) =
      [2 * k - 6, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k - 4, 2 * k - 3,
        2 * k - 6].getD t 0 := by
  unfold tAσ; rw [if_neg (by omega), show 2 * k - 6 + 4 * M + t - (2 * k - 6 + 4 * M) = t by omega]
theorem f19v_low (n k j : ℕ) (h : j < 2 * k - 2) : f19v n k j = stdv n j := by
  unfold f19v; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem tAP_eq_dbl (n M k j : ℕ) (hm : 4 * M + 6 ≤ 2 * k) (hj : j ≤ 2 * k - 6 + 4 * M) :
    tAP n M k j = dblP n M j := by
  unfold tAP dblP
  by_cases h0 : j = 0
  · simp [h0]
  have hl : ∀ i, i < 2 * k - 6 + 4 * M → dblσ M i < 2 * k - 6 := by
    intro i hi; unfold dblσ; split_ifs <;> omega
  rw [if_neg h0, if_neg h0, tAσ_head M k (j - 1) (by omega), f19v_low n k _ (by have := hl (j-1) (by omega); omega)]
  by_cases hj' : j < 2 * k - 6 + 4 * M
  · rw [tAσ_head M k j hj', f19v_low n k _ (by have := hl j hj'; omega)]
  · obtain rfl : j = 2 * k - 6 + 4 * M + 0 := by omega
    rw [tAσ_tail M k 0]
    simp only [List.getD_cons_zero]
    rw [f19v_low n k _ (by omega)]
    congr 2; unfold dblσ; rw [if_neg (by omega)]; omega
theorem tAP_tail (n M k t : ℕ) (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 6 ≤ 2 * k) (ht : 1 ≤ t)
    (ht9 : t < 9) :
    tAP n M k (2 * k - 6 + 4 * M + t) =
      [n + 2, n + 1, n + 3, n + 2, n + 3, n + 1, n - 1, n + 1, n].getD t 0 := by
  unfold tAP
  rw [if_neg (by omega), show 2 * k - 6 + 4 * M + t - 1 = 2 * k - 6 + 4 * M + (t - 1) by omega,
    tAσ_tail, tAσ_tail]
  interval_cases t <;> simp [f19v, stdv] <;> split_ifs <;> omega
set_option maxHeartbeats 3200000 in
theorem tA_recipe (n k M : ℕ) (K : List ℕ) (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 6 ≤ 2 * k)
    (hE : ∀ i < 4 * M, K.getD i 0 % 2 = 0 ∧ 2 ≤ K.getD i 0)
    (hO : ∀ i, 4 * M ≤ i → i < 2 * k - 6 → K.getD i 0 % 2 = 1)
    (h6 : 1 ≤ K.getD (2 * k - 6) 0)
    (h5 : K.getD (2 * k - 5) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 5) 0)
    (h4 : K.getD (2 * k - 4) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 4) 0)
    (h3 : K.getD (2 * k - 3) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 3) 0)
    (h2 : K.getD (2 * k - 2) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 2) 0)
    (h1 : K.getD (2 * k - 1) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 1) 0)
    (h0 : K.getD (2 * k) 0 % 2 = 1) :
    Recipe19 n k K := by
  classical
  set E := 2 * k - 6 + 4 * M with hEd
  set T := 2 * k + 3 + 4 * M with hTd
  have hk1 : 2 * k + 1 ≤ n := by omega
  let a : ℕ → ℕ := fun j => if j < 8 * M then (if j % 8 < 4 then 1 else K.getD (tAσ M k j) 0 - 1)
    else if j = E ∨ j = E + 3 then 1 else if j = E + 7 ∨ j = E + 8 then K.getD (tAσ M k j) 0 - 1
    else K.getD (tAσ M k j) 0
  have hσlt : ∀ j < T, tAσ M k j < 2 * k + 1 := by
    intro j hj
    by_cases h : j < E
    · rw [tAσ_head M k j h]; unfold dblσ; split_ifs <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 9 := by omega
      rw [tAσ_tail]; interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
  have hPE : tAP n M k E = n + 2 := by
    rw [tAP_eq_dbl n M k E hm le_rfl, dblP_eq n k M E hk1 (by omega) (by omega)]
    split_ifs <;> omega
  have hPt : ∀ t, 1 ≤ t → t < 9 →
      tAP n M k (E + t) = [n + 2, n + 1, n + 3, n + 2, n + 3, n + 1, n - 1, n + 1, n].getD t 0 :=
    fun t h1 h2 => tAP_tail n M k t hk hm h1 h2
  have hat : ∀ t < 9, a (E + t) = [1, K.getD (2 * k - 5) 0, K.getD (2 * k) 0, 1,
      K.getD (2 * k - 2) 0, K.getD (2 * k - 1) 0, K.getD (2 * k - 4) 0,
      K.getD (2 * k - 3) 0 - 1, K.getD (2 * k - 6) 0 - 1].getD t 0 := by
    intro t ht
    simp only [a]
    rw [if_neg (by omega), tAσ_tail]
    interval_cases t <;> simp
  refine ⟨T, T, tAσ M k, a, tAP n M k, by omega, ?_, by omega, ?_, ?_,
    by simp [tAP], fun j _ => by simp [tAP], hσlt, ?_, ?_⟩
  ·
    intro j hjJ hjT
    by_cases hjE : j < E
    · rw [tAP_eq_dbl n M k j hm (by omega), tAP_eq_dbl n M k (j+1) hm (by omega)]
      obtain ⟨hd, hp⟩ := dblP_dist n k M j hk1 (by omega) (by omega)
      rw [hd]
      simp only [a]
      by_cases h8 : j < 8 * M
      · rw [if_pos h8, tAσ_head M k j hjE]
        have := hE (dblσ M j) (by unfold dblσ; rw [if_pos h8]; omega)
        split_ifs <;> constructor <;> omega
      · rw [if_neg h8, if_neg (by omega), if_neg (by omega), tAσ_head M k j hjE]
        have := hO (dblσ M j) (by unfold dblσ; rw [if_neg h8]; omega)
          (by unfold dblσ; rw [if_neg h8]; omega)
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 8 := by omega
      rw [hat t (by omega), show E + t + 1 = E + (t + 1) by omega, hPt (t + 1) (by omega) (by omega)]
      by_cases ht0 : t = 0
      · subst ht0
        rw [show E + 0 = E by omega, hPE]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt t (by omega) (by omega)]
        interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
          unfold Nat.dist <;> constructor <;> omega
  · intro j hjJ hjT; omega
  · intro j hjJ hjT; omega
  · by_cases h : 0 < E
    · rw [tAσ_head M k 0 h]; simp [dblσ]
    · have h0' : (0 : ℕ) = E + 0 := by omega
      rw [h0', tAσ_tail]; simp only [List.getD_cons_zero]; omega
  · intro i hi
    have htail : ∀ j, E ≤ j → j < T → tAσ M k j = i →
        (i = 2 * k - 6 ∧ (j = E ∨ j = E + 8)) ∨ (i = 2 * k - 3 ∧ (j = E + 3 ∨ j = E + 7)) ∨
        (i = 2 * k - 5 ∧ j = E + 1) ∨ (i = 2 * k ∧ j = E + 2) ∨ (i = 2 * k - 2 ∧ j = E + 4) ∨
        (i = 2 * k - 1 ∧ j = E + 5) ∨ (i = 2 * k - 4 ∧ j = E + 6) := by
      intro j h1 h2 h
      obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 9 := by omega
      rw [tAσ_tail] at h
      interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> omega
    have hhead : ∀ j, j < E → tAσ M k j = i →
        (j < 8 * M ∧ (j = 8 * (i / 4) + i % 4 ∨ j = 8 * (i / 4) + i % 4 + 4) ∧ i < 4 * M) ∨
        (8 * M ≤ j ∧ j = i + 4 * M ∧ 4 * M ≤ i) := by
      intro j hj h
      rw [tAσ_head M k j hj] at h; unfold dblσ at h
      split_ifs at h with h8
      · left; refine ⟨h8, ?_, by omega⟩; omega
      · right; omega
    by_cases him : i < 4 * M
    · have hf : (range T).filter (fun j => tAσ M k j = i) =
          {8 * (i / 4) + i % 4, 8 * (i / 4) + i % 4 + 4} := by
        ext j
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩
          by_cases hjE : j < E
          · rcases hhead j hjE h with ⟨-, h', -⟩ | h' <;> omega
          · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
        · intro h
          refine ⟨by omega, ?_⟩
          rw [tAσ_head M k j (by omega)]; unfold dblσ; rw [if_pos (by omega)]; omega
      rw [hf, sum_pair (by omega)]
      have he := hE i him
      have e1 : a (8 * (i / 4) + i % 4) = 1 := by
        simp only [a]; split_ifs <;> omega
      have e2 : a (8 * (i / 4) + i % 4 + 4) = K.getD i 0 - 1 := by
        simp only [a]
        have : tAσ M k (8 * (i / 4) + i % 4 + 4) = i := by
          rw [tAσ_head M k _ (by omega)]; unfold dblσ; split_ifs <;> omega
        rw [this]; split_ifs <;> omega
      rw [e1, e2]; omega
    · by_cases hi6 : i = 2 * k - 6
      · have hf : (range T).filter (fun j => tAσ M k j = i) = {E, E + 8} := by
          ext j
          rw [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hj, h⟩
            by_cases hjE : j < E
            · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
            · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
          · rintro (rfl | rfl)
            · refine ⟨by omega, ?_⟩
              have := tAσ_tail M k 0
              simp only [List.getD_cons_zero, Nat.add_zero] at this; rw [this]; omega
            · refine ⟨by omega, ?_⟩; rw [tAσ_tail]; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
        rw [hf, sum_pair (by omega), show E = E + 0 by omega, hat 0 (by omega), hat 8 (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hi6]; omega
      by_cases hi3 : i = 2 * k - 3
      · have hf : (range T).filter (fun j => tAσ M k j = i) = {E + 3, E + 7} := by
          ext j
          rw [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hj, h⟩
            by_cases hjE : j < E
            · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
            · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
          · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;> rw [tAσ_tail] <;>
              simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
        rw [hf, sum_pair (by omega), hat 3 (by omega), hat 7 (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hi3]; omega
      ·
        obtain ⟨j0, hj0, hσ0, hu⟩ : ∃ j0 < T, tAσ M k j0 = i ∧ ∀ j < T, tAσ M k j = i → j = j0 := by
          by_cases hiE : i < 2 * k - 6
          · refine ⟨i + 4 * M, by omega, ?_, ?_⟩
            · rw [tAσ_head M k _ (by omega)]; unfold dblσ; rw [if_neg (by omega)]; omega
            · intro j hj h
              by_cases hjE : j < E
              · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
              · rcases htail j (by omega) hj h with h' | h' | h' | h' | h' | h' | h' <;> omega
          · obtain ⟨c, hc⟩ : ∃ c, (c = 1 ∧ i = 2 * k - 5) ∨ (c = 2 ∧ i = 2 * k) ∨
                (c = 4 ∧ i = 2 * k - 2) ∨ (c = 5 ∧ i = 2 * k - 1) ∨ (c = 6 ∧ i = 2 * k - 4) := by
              rcases (show i = 2 * k - 5 ∨ i = 2 * k ∨ i = 2 * k - 2 ∨ i = 2 * k - 1 ∨
                  i = 2 * k - 4 by omega) with h | h | h | h | h
              exacts [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩]
            have hc8 : c < 9 := by omega
            refine ⟨E + c, by omega, ?_, ?_⟩
            · rw [tAσ_tail]
              rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
                simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
            · intro j hj h
              by_cases hjE : j < E
              · rcases hhead j hjE h with ⟨-, -, h'⟩ | h' <;> omega
              · have := htail j (by omega) hj h
                clear htail hhead
                rcases hc with ⟨rfl, h''⟩ | ⟨rfl, h''⟩ | ⟨rfl, h''⟩ | ⟨rfl, h''⟩ | ⟨rfl, h''⟩ <;>
                rcases this with ⟨h1', h2' | h2'⟩ | ⟨h1', h2' | h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
                  ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
        have hf : (range T).filter (fun j => tAσ M k j = i) = {j0} := by
          ext j; rw [mem_filter, mem_range, mem_singleton]
          constructor
          · rintro ⟨hj, h⟩; exact hu j hj h
          · rintro rfl; exact ⟨hj0, hσ0⟩
        rw [hf, sum_singleton]
        have h8 : 8 * M ≤ j0 := by
          by_contra hlt
          rcases hhead j0 (by omega) hσ0 with ⟨-, -, h'⟩ | h' <;> omega
        have hne : ¬ (j0 = E ∨ j0 = E + 3) := by
          rintro (rfl | rfl)
          · have := tAσ_tail M k 0
            simp only [List.getD_cons_zero, Nat.add_zero] at this; rw [this] at hσ0; omega
          · rw [tAσ_tail] at hσ0; simp at hσ0; omega
        have hne' : ¬ (j0 = E + 7 ∨ j0 = E + 8) := by
          rintro (rfl | rfl) <;> rw [tAσ_tail] at hσ0 <;> simp at hσ0 <;> omega
        simp only [a]; rw [if_neg (by omega), if_neg hne, if_neg hne', hσ0]
end D5
namespace D5
open Finset D4
theorem getD_set' (L : List ℕ) (p x i : ℕ) :
    (L.set p x).getD i 0 = if i = p ∧ p < L.length then x else L.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h3 <;> simp_all
theorem tA19_list (n k M : ℕ) (Ld Lr : List ℕ) (t0 t1 t2 t3 t4 t5 o : ℕ)
    (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 6 ≤ 2 * k) (hLd : Ld.length = 4 * M)
    (hLr : Lr.length = 2 * k - 6 - 4 * M)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hr : ∀ x ∈ Lr, x % 2 = 1)
    (ht : ∀ x ∈ [t0, t1, t2, t3, t4, t5], x % 2 = 0 ∧ 2 ≤ x) (ho : o % 2 = 1)
    (h2 : 3 ≤ (Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o]).getD 2 0) :
    Recipe19 n k ((Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o]).set 2
      ((Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o]).getD 2 0 - 2)) := by
  set L := Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o] with hL
  have hlen : L.length = 2 * k + 1 := by simp [hL]; omega
  have g : ∀ i, L.getD i 0 = _ := fun i => getD_app3 Ld Lr _ i
  have p : ∀ t, t < 7 → L.getD (2 * k - 6 + t) 0 = [t0, t1, t2, t3, t4, t5, o].getD t 0 := by
    intro t htt
    rw [g, if_neg (by omega), if_neg (by omega), show 2 * k - 6 + t - Ld.length - Lr.length = t by omega]
  have hs : ∀ i, (L.set 2 (L.getD 2 0 - 2)).getD i 0 = if i = 2 then L.getD 2 0 - 2 else L.getD i 0 := by
    intro i; rw [getD_set']; split_ifs <;> first | rfl | omega
  have hev : ∀ i, 2 * k - 6 ≤ i → i < 2 * k → L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0 := by
    intro i h1 h2'
    obtain ⟨t, rfl⟩ : ∃ t, i = 2 * k - 6 + t := ⟨i - (2 * k - 6), by omega⟩
    rw [p t (by omega)]
    have ht6 : t < 6 := by omega
    interval_cases t <;> exact ht _ (by simp)
  have hcls : ∀ i < 2 * k + 1, (i < 4 * M → L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0) ∧
      (4 * M ≤ i → i < 2 * k - 6 → L.getD i 0 % 2 = 1) := by
    intro i hi
    refine ⟨fun h => ?_, fun h1 h2' => ?_⟩
    · rw [g, if_pos (by omega)]; exact hd _ (getD_mem_of_lt (by omega))
    · rw [g, if_neg (by omega), if_pos (by omega)]; exact hr _ (getD_mem_of_lt (by omega))
  have h2' : 3 ≤ L.getD 2 0 := h2
  have hE' : ∀ i, 2 * k - 6 ≤ i → i < 2 * k →
      (if i = 2 then L.getD 2 0 - 2 else L.getD i 0) % 2 = 0 ∧
        2 ≤ (if i = 2 then L.getD 2 0 - 2 else L.getD i 0) := by
    intro i h1 h3
    have := hev i h1 h3
    split_ifs with h
    · subst h; omega
    · exact this
  refine tA_recipe n k M _ hk hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := (hcls i (by omega)).1 hi
    rw [hs]; split_ifs with h
    · subst h; omega
    · exact this
  · intro i h1 h3
    have := (hcls i (by omega)).2 h1 h3
    rw [hs]; split_ifs with h
    · subst h; omega
    · exact this
  · rw [hs]
    have := hev (2 * k - 6) le_rfl (by omega)
    split_ifs with h
    · omega
    · omega
  · rw [hs]; exact hE' _ (by omega) (by omega)
  · rw [hs]; exact hE' _ (by omega) (by omega)
  · rw [hs]; exact hE' _ (by omega) (by omega)
  · rw [hs]; exact hE' _ (by omega) (by omega)
  · rw [hs]; exact hE' _ (by omega) (by omega)
  · rw [hs, if_neg (by omega)]
    have := p 6 (by omega); rw [show 2 * k - 6 + 6 = 2 * k by omega] at this; rw [this]; exact ho
end D5

namespace D5
open Finset D4
theorem seg_recipe19_real (X Y : Multiset ℕ) (segs : List (Bool × List ℕ))
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 1)
    (K : List ℕ)
    (hk2 : 2 ≤ (Multiset.card X + Multiset.card Y) / 2)
    (hk : 2 * ((Multiset.card X + Multiset.card Y) / 2) + 3 ≤ Multiset.card X + Multiset.card Y + X.sum + Y.sum)
    (hR : Recipe19 (Multiset.card X + Multiset.card Y + X.sum + Y.sum)
      ((Multiset.card X + Multiset.card Y) / 2) K)
    (hK : ∀ i < 2 * ((Multiset.card X + Multiset.card Y) / 2) + 1,
      (if f19v (Multiset.card X + Multiset.card Y + X.sum + Y.sum)
        ((Multiset.card X + Multiset.card Y) / 2) i = 2 then 2 else 0) + K.getD i 0 = (segL segs).getD i 0)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  classical
  have hc := segL_coe segs
  rw [hM, hU] at hc
  set k := (Multiset.card X + Multiset.card Y) / 2
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum
  have hlen : (segL segs).length = 2 * k + 1 := by
    have := congrArg Multiset.card hc
    simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hsum : n - 2 * k - 1 = (segL segs).sum := by
    have := congrArg Multiset.sum hc
    simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hun := segI_union segs 0
  have hdj := segI_disj segs 0
  simp only [zero_add] at hun
  rw [hlen] at hun
  have hIsub : segI true 0 segs ⊆ range (2 * k) := by
    intro j hj
    have := segI_lt segs 0 hlast j hj
    rw [hlen] at this
    exact mem_range.2 (by omega)
  have hcomp : range (2 * k + 1) \ segI true 0 segs = segI false 0 segs := by
    rw [range_eq_Ico, ← hun]
    ext i; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h; exact ⟨Or.inr h, fun h' => disjoint_left.1 hdj h' h⟩
  have hM' := segI_map true segs []
  have hU' := segI_map false segs []
  simp only [List.length_nil, List.nil_append, if_true, Bool.false_eq_true, if_false] at hM' hU'
  rw [← hM, ← hU, ← hM', ← hU', ← hcomp]
  obtain ⟨J, T, σ, a, P, hT, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hR
  exact recipe19_real n k J T σ a P (segL segs) _ hk2 hk hlen hsum hT h1 h2 h3 h4 h5 h6 h7 h8
    (fun i hi => by rw [h9 i hi]; exact hK i hi) hIsub (segI_pair segs 0 rfl hfl hdl)
end D5

namespace D5
open Finset D4
theorem f19v_eq_two (n k i : ℕ) (hk3 : 3 ≤ k) (hk : 2 * k + 3 ≤ n) (hi : i < 2 * k + 1) :
    f19v n k i = 2 ↔ i = 2 := by
  unfold f19v stdv; split_ifs <;> omega
theorem real_A19 (M l : ℕ) (Ld Lr : List ℕ) (t0 t1 t2 t3 t4 t5 o : ℕ)
    (hLd : Ld.length = 4 * M) (hLr : Lr.length = 2 * l)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hr : ∀ x ∈ Lr, x % 2 = 1)
    (ht : ∀ x ∈ [t0, t1, t2, t3, t4, t5], x % 2 = 0 ∧ 2 ≤ x) (ho : o % 2 = 1)
    (h2 : 3 ≤ (Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o]).getD 2 0) :
    Real ((Ld ++ [t0, t1, t2, t3, t4, t5] : List ℕ) : Multiset ℕ) ((Lr ++ [o] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) := [(true, Ld), (false, Lr), (true, [t0, t1, t2, t3, t4, t5]), (false, [o])]
  have hL : segL segs = Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = ((Ld ++ [t0, t1, t2, t3, t4, t5] : List ℕ) : Multiset ℕ) := by
    simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = ((Lr ++ [o] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := ((Ld ++ [t0, t1, t2, t3, t4, t5] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := ((Lr ++ [o] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 4 * M + 6 := by simp [X]; omega
  have hcY : Multiset.card Y = 2 * l + 1 := by simp [Y]; omega
  have hsX : 12 ≤ X.sum := by
    have h0 := ht t0 (by simp); have h1 := ht t1 (by simp); have h2' := ht t2 (by simp)
    have h3 := ht t3 (by simp); have h4 := ht t4 (by simp); have h5 := ht t5 (by simp)
    simp only [X, Multiset.sum_coe, List.sum_append, List.sum_cons, List.sum_nil]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 2 * M + l + 3 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  set L := Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o] with hLdef
  have hlen : L.length = 2 * k + 1 := by simp [hLdef]; omega
  refine seg_recipe19_real X Y segs hM hU (by omega) (L.set 2 (L.getD 2 0 - 2)) (by omega) hkn ?_ ?_
    ?_ ?_ (by simp [segs])
  · try rw [← hkd]
    try rw [← hnd]
    have := tA19_list n k M Ld Lr t0 t1 t2 t3 t4 t5 o hkn (by omega) hLd (by omega) hd hr ht ho h2
    exact this
  · intro i hi
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hL, getD_set']
    have hlen' : 2 < L.length := by omega
    by_cases h : i = 2
    · subst h
      rw [if_pos ((f19v_eq_two n k 2 (by omega) hkn hi).2 rfl), if_pos ⟨rfl, hlen'⟩]; omega
    · rw [if_neg (fun h' => h ((f19v_eq_two n k i (by omega) hkn hi).1 h')),
        if_neg (fun h' => h h'.1)]
      simp
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;>
      first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5

namespace D5
open Finset D4
private def tBσ (M k j : ℕ) : ℕ :=
  if j < 4 then [0, 1, 0, 3].getD j 0
  else if j < 2 * k - 6 + 4 * M then 4 + dblσ M (j - 4)
  else [2 * k - 6, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k - 4, 2 * k - 3,
    2 * k - 6].getD (j - (2 * k - 6 + 4 * M)) 0
private def tBP (n M k j : ℕ) : ℕ := if j = 0 then n + 2 else f19v n k (tBσ M k (j - 1)) + f19v n k (tBσ M k j)
theorem tBσ_tail (M k t : ℕ) (hm : 4 * M + 10 ≤ 2 * k) :
    tBσ M k (2 * k - 6 + 4 * M + t) =
      [2 * k - 6, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k - 4, 2 * k - 3,
        2 * k - 6].getD t 0 := by
  unfold tBσ; rw [if_neg (by omega), if_neg (by omega),
    show 2 * k - 6 + 4 * M + t - (2 * k - 6 + 4 * M) = t by omega]
theorem tBσ_mid (M k j : ℕ) (h1 : 4 ≤ j) (h2 : j < 2 * k - 6 + 4 * M) :
    tBσ M k j = 4 + dblσ M (j - 4) := by
  unfold tBσ; rw [if_neg (by omega), if_pos h2]
theorem tBσ_four (M k : ℕ) (hm : 4 * M + 10 ≤ 2 * k) : tBσ M k 4 = 4 := by
  unfold tBσ; rw [if_neg (by omega)]
  split_ifs with h
  · unfold dblσ; split_ifs <;> omega
  · rw [show 4 - (2 * k - 6 + 4 * M) = 0 by omega]; simp; omega
theorem dblσ_par (M i : ℕ) : (dblσ M i + dblσ M (i + 1)) % 2 = 1 := by
  unfold dblσ; split_ifs <;> omega
theorem stdv_add4 (n p : ℕ) (hp : p + 4 ≤ 2 * (n / 2)) :
    stdv n (4 + p) = if p % 2 = 0 then stdv n p + 2 else stdv n p - 2 := by
  unfold stdv; split_ifs <;> omega
theorem tBP_mid (n M k j : ℕ) (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 10 ≤ 2 * k) (h1 : 5 ≤ j)
    (h2 : j ≤ 2 * k - 6 + 4 * M) : tBP n M k j = dblP n M (j - 4) := by
  have hl : ∀ i, i < 2 * k - 6 + 4 * M - 4 → dblσ M i < 2 * k - 10 := by
    intro i hi; unfold dblσ; split_ifs <;> omega
  unfold tBP dblP
  rw [if_neg (by omega), if_neg (by omega), tBσ_mid M k (j - 1) (by omega) (by omega),
    show j - 1 - 4 = j - 4 - 1 by omega]
  have hpar := dblσ_par M (j - 4 - 1)
  rw [show j - 4 - 1 + 1 = j - 4 by omega] at hpar
  have ha := hl (j - 4 - 1) (by omega)
  rw [f19v_low n k _ (by omega)]
  by_cases hj' : j < 2 * k - 6 + 4 * M
  · have hb := hl (j - 4) (by omega)
    rw [tBσ_mid M k j (by omega) hj', f19v_low n k _ (by omega)]
    unfold stdv; split_ifs <;> omega
  · obtain rfl : j = 2 * k - 6 + 4 * M + 0 := by omega
    rw [tBσ_tail M k 0 hm]
    simp only [List.getD_cons_zero]
    rw [f19v_low n k _ (by omega)]
    have : dblσ M (2 * k - 6 + 4 * M + 0 - 4) = 2 * k - 10 := by unfold dblσ; split_ifs <;> omega
    rw [this]
    unfold stdv; split_ifs <;> omega
theorem tBP_tail (n M k t : ℕ) (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 10 ≤ 2 * k) (ht : 1 ≤ t)
    (ht9 : t < 9) :
    tBP n M k (2 * k - 6 + 4 * M + t) =
      [n + 2, n + 1, n + 3, n + 2, n + 3, n + 1, n - 1, n + 1, n].getD t 0 := by
  unfold tBP
  rw [if_neg (by omega), show 2 * k - 6 + 4 * M + t - 1 = 2 * k - 6 + 4 * M + (t - 1) by omega,
    tBσ_tail M k _ hm, tBσ_tail M k _ hm]
  interval_cases t <;> simp [f19v, stdv] <;> split_ifs <;> omega
set_option maxHeartbeats 3200000 in
theorem tB_recipe (n k M : ℕ) (K : List ℕ) (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 10 ≤ 2 * k)
    (hp0 : K.getD 0 0 % 2 = 0 ∧ 2 ≤ K.getD 0 0) (hp1 : K.getD 1 0 % 2 = 0) (hp2 : K.getD 2 0 = 0)
    (hp3 : K.getD 3 0 % 2 = 0 ∧ 2 ≤ K.getD 3 0)
    (hE : ∀ i, 4 ≤ i → i < 4 * M + 4 → K.getD i 0 % 2 = 0 ∧ 2 ≤ K.getD i 0)
    (hO : ∀ i, 4 * M + 4 ≤ i → i < 2 * k - 6 → K.getD i 0 % 2 = 1)
    (h6 : 1 ≤ K.getD (2 * k - 6) 0)
    (h5 : K.getD (2 * k - 5) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 5) 0)
    (h4 : K.getD (2 * k - 4) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 4) 0)
    (h3 : K.getD (2 * k - 3) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 3) 0)
    (h2 : K.getD (2 * k - 2) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 2) 0)
    (h1 : K.getD (2 * k - 1) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 1) 0)
    (h0 : K.getD (2 * k) 0 % 2 = 1) :
    Recipe19 n k K := by
  classical
  set E := 2 * k - 6 + 4 * M with hEd
  set T := 2 * k + 3 + 4 * M with hTd
  have hk1 : 2 * k + 1 ≤ n := by omega
  let a : ℕ → ℕ := fun j =>
    if j = 0 then 1 else if j = 1 then K.getD 1 0 else if j = 2 then K.getD 0 0 - 1
    else if j = 3 then K.getD 3 0
    else if j < 4 + 8 * M then (if (j - 4) % 8 < 4 then 1 else K.getD (tBσ M k j) 0 - 1)
    else if j = E ∨ j = E + 3 then 1 else if j = E + 7 ∨ j = E + 8 then K.getD (tBσ M k j) 0 - 1
    else K.getD (tBσ M k j) 0
  have hσlt : ∀ j < T, tBσ M k j < 2 * k + 1 := by
    intro j hj
    by_cases h4 : j < 4
    · unfold tBσ; rw [if_pos h4]; interval_cases j <;> simp <;> omega
    by_cases h : j < E
    · rw [tBσ_mid M k j (by omega) h]; unfold dblσ; split_ifs <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 9 := by omega
      rw [tBσ_tail M k t hm]; interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
  have hpre4 : ∀ j < 4, tBσ M k j = [0, 1, 0, 3].getD j 0 := by
    intro j hj; unfold tBσ; rw [if_pos hj]
  have hP : ∀ j ≤ 4, tBP n M k j = [n + 2, n + 1, n + 1, n, n + 2].getD j 0 := by
    intro j hj
    interval_cases j
    · simp [tBP]
    all_goals
      unfold tBP
      simp only [show ¬ (1 : ℕ) = 0 from by omega, show ¬ (2 : ℕ) = 0 from by omega,
        show ¬ (3 : ℕ) = 0 from by omega, show ¬ (4 : ℕ) = 0 from by omega, if_false]
    · rw [hpre4 0 (by omega), hpre4 1 (by omega)]; simp [f19v, stdv]; split_ifs <;> omega
    · rw [hpre4 1 (by omega), hpre4 2 (by omega)]; simp [f19v, stdv]; split_ifs <;> omega
    · rw [hpre4 2 (by omega), hpre4 3 (by omega)]; simp [f19v, stdv]; split_ifs <;> omega
    · rw [hpre4 3 (by omega), tBσ_four M k hm]
      simp [f19v, stdv]; split_ifs <;> omega
  have hPE : tBP n M k E = n + 2 := by
    by_cases hE4 : E = 4
    · rw [hE4, hP 4 le_rfl]; rfl
    rw [tBP_mid n M k E hk hm (by omega) le_rfl, dblP_eq n k M (E - 4) hk1 (by omega) (by omega)]
    split_ifs <;> omega
  have aP0 : a 0 = 1 := by simp [a]
  have aP1 : a 1 = K.getD 1 0 := by simp [a]
  have aP2 : a 2 = K.getD 0 0 - 1 := by simp [a]
  have aP3 : a 3 = K.getD 3 0 := by simp [a]
  have aD : ∀ j, 4 ≤ j → j < 4 + 8 * M →
      a j = if (j - 4) % 8 < 4 then 1 else K.getD (tBσ M k j) 0 - 1 := by
    intro j h1 h2; simp only [a]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
  have aR : ∀ j, 4 + 8 * M ≤ j → j < E → a j = K.getD (tBσ M k j) 0 := by
    intro j h1 h2; simp only [a]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  have hPt : ∀ t, 1 ≤ t → t < 9 →
      tBP n M k (E + t) = [n + 2, n + 1, n + 3, n + 2, n + 3, n + 1, n - 1, n + 1, n].getD t 0 :=
    fun t h1 h2 => tBP_tail n M k t hk hm h1 h2
  have hat : ∀ t < 9, a (E + t) = [1, K.getD (2 * k - 5) 0, K.getD (2 * k) 0, 1,
      K.getD (2 * k - 2) 0, K.getD (2 * k - 1) 0, K.getD (2 * k - 4) 0,
      K.getD (2 * k - 3) 0 - 1, K.getD (2 * k - 6) 0 - 1].getD t 0 := by
    intro t ht
    simp only [a]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), tBσ_tail M k t hm]
    interval_cases t <;> simp
  refine ⟨T, T, tBσ M k, a, tBP n M k, by omega, ?_, by omega, ?_, ?_,
    by simp [tBP], fun j _ => by simp [tBP], hσlt, by rw [hpre4 0 (by omega)]; rfl, ?_⟩
  · intro j hjJ hjT
    by_cases hj4 : j < 4
    · rw [hP j (by omega), hP (j + 1) (by omega)]
      interval_cases j
      · rw [aP0]; simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [aP1]; simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [aP2]; simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [aP3]; simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
    by_cases hjE : j < E
    · by_cases hj4' : j = 4
      · subst hj4'
        rw [hP 4 le_rfl, tBP_mid n M k 5 hk hm le_rfl (by omega), dblP_eq n k M 1 hk1 (by omega) (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        by_cases hM : 4 < 4 + 8 * M
        · rw [aD 4 le_rfl hM]; simp; unfold Nat.dist; omega
        · rw [aR 4 (by omega) hjE, tBσ_four M k hm]
          have hM0 : M = 0 := by omega
          have h4E : 4 < 2 * k - 6 := by rw [hEd] at hjE; omega
          have := hO 4 (by omega) h4E
          try simp only [ite_true, if_true]
          unfold Nat.dist; constructor <;> omega
      rw [tBP_mid n M k j hk hm (by omega) (by omega), tBP_mid n M k (j+1) hk hm (by omega) (by omega),
        show j + 1 - 4 = j - 4 + 1 by omega]
      obtain ⟨hd, hp⟩ := dblP_dist n k M (j - 4) hk1 (by omega) (by omega)
      rw [hd]
      by_cases h8 : j < 4 + 8 * M
      · rw [aD j (by omega) h8, tBσ_mid M k j (by omega) hjE]
        have := hE (4 + dblσ M (j - 4)) (by omega) (by unfold dblσ; rw [if_pos (by omega)]; omega)
        split_ifs <;> constructor <;> omega
      · rw [aR j (by omega) hjE, tBσ_mid M k j (by omega) hjE]
        have := hO (4 + dblσ M (j - 4)) (by unfold dblσ; rw [if_neg (by omega)]; omega)
          (by unfold dblσ; rw [if_neg (by omega)]; omega)
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 8 := by omega
      rw [hat t (by omega), show E + t + 1 = E + (t + 1) by omega, hPt (t + 1) (by omega) (by omega)]
      by_cases ht0 : t = 0
      · subst ht0
        rw [show E + 0 = E by omega, hPE]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Nat.dist; constructor <;> omega
      · rw [hPt t (by omega) (by omega)]
        interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
          unfold Nat.dist <;> constructor <;> omega
  · intro j hjJ hjT; omega
  · intro j hjJ hjT; omega
  · intro i hi
    have htail : ∀ j, E ≤ j → j < T → tBσ M k j = i →
        (i = 2 * k - 6 ∧ (j = E ∨ j = E + 8)) ∨ (i = 2 * k - 3 ∧ (j = E + 3 ∨ j = E + 7)) ∨
        (i = 2 * k - 5 ∧ j = E + 1) ∨ (i = 2 * k ∧ j = E + 2) ∨ (i = 2 * k - 2 ∧ j = E + 4) ∨
        (i = 2 * k - 1 ∧ j = E + 5) ∨ (i = 2 * k - 4 ∧ j = E + 6) := by
      intro j h1 h2 h
      obtain ⟨t, rfl⟩ : ∃ t, j = E + t := ⟨j - E, by omega⟩
      have ht : t < 9 := by omega
      rw [tBσ_tail M k t hm] at h
      interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> omega
    have hfront : ∀ j, j < 4 → tBσ M k j = i →
        (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) := by
      intro j hj h
      rw [hpre4 j hj] at h
      interval_cases j <;> simp at h <;> omega
    have hhead : ∀ j, 4 ≤ j → j < E → tBσ M k j = i →
        (j < 4 + 8 * M ∧ (j = 4 + 8 * ((i - 4) / 4) + (i - 4) % 4 ∨
          j = 4 + 8 * ((i - 4) / 4) + (i - 4) % 4 + 4) ∧ 4 ≤ i ∧ i < 4 * M + 4) ∨
        (4 + 8 * M ≤ j ∧ j = i + 4 * M ∧ 4 * M + 4 ≤ i) := by
      intro j hj hj' h
      rw [tBσ_mid M k j hj hj'] at h; unfold dblσ at h
      split_ifs at h with h8
      · left; refine ⟨by omega, ?_, by omega, by omega⟩; omega
      · right; omega
    have cls : ∀ j < T, tBσ M k j = i →
        ((i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3)) ∨
        ((j < 4 + 8 * M ∧ (j = 4 + 8 * ((i - 4) / 4) + (i - 4) % 4 ∨
          j = 4 + 8 * ((i - 4) / 4) + (i - 4) % 4 + 4) ∧ 4 ≤ i ∧ i < 4 * M + 4) ∨
         (4 + 8 * M ≤ j ∧ j < E ∧ j = i + 4 * M ∧ 4 * M + 4 ≤ i)) ∨
        ((i = 2 * k - 6 ∧ (j = E ∨ j = E + 8)) ∨ (i = 2 * k - 3 ∧ (j = E + 3 ∨ j = E + 7)) ∨
        (i = 2 * k - 5 ∧ j = E + 1) ∨ (i = 2 * k ∧ j = E + 2) ∨ (i = 2 * k - 2 ∧ j = E + 4) ∨
        (i = 2 * k - 1 ∧ j = E + 5) ∨ (i = 2 * k - 4 ∧ j = E + 6)) := by
      intro j hj h
      by_cases h4 : j < 4
      · exact Or.inl (hfront j h4 h)
      by_cases hE' : j < E
      · rcases hhead j (by omega) hE' h with h' | h'
        · exact Or.inr (Or.inl (Or.inl h'))
        · exact Or.inr (Or.inl (Or.inr ⟨h'.1, hE', h'.2⟩))
      · exact Or.inr (Or.inr (htail j (by omega) hj h))
    have hsum2 : ∀ j1 j2, j1 < T → j2 < T → j1 ≠ j2 → tBσ M k j1 = i → tBσ M k j2 = i →
        (∀ j < T, tBσ M k j = i → j = j1 ∨ j = j2) →
        ∑ j ∈ (range T).filter (fun j => tBσ M k j = i), a j = a j1 + a j2 := by
      intro j1 j2 h1 h2 hne e1 e2 hu
      have : (range T).filter (fun j => tBσ M k j = i) = {j1, j2} := by
        ext j; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; exact hu j hj h
        · rintro (rfl | rfl) <;> exact ⟨by assumption, by assumption⟩
      rw [this, sum_pair hne]
    have hsum1 : ∀ j1, j1 < T → tBσ M k j1 = i → (∀ j < T, tBσ M k j = i → j = j1) →
        ∑ j ∈ (range T).filter (fun j => tBσ M k j = i), a j = a j1 := by
      intro j1 h1 e1 hu
      have : (range T).filter (fun j => tBσ M k j = i) = {j1} := by
        ext j; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; exact hu j hj h
        · rintro rfl; exact ⟨h1, e1⟩
      rw [this, sum_singleton]
    have hsum0 : (∀ j < T, tBσ M k j ≠ i) →
        ∑ j ∈ (range T).filter (fun j => tBσ M k j = i), a j = 0 := by
      intro hn
      rw [sum_eq_zero]; intro j hj; simp only [mem_filter, mem_range] at hj; exact absurd hj.2 (hn j hj.1)
    have aval := aR
    by_cases hi0 : i = 0
    · subst hi0
      rw [hsum2 0 2 (by omega) (by omega) (by omega) (by rw [hpre4 0 (by omega)]; rfl)
        (by rw [hpre4 2 (by omega)]; rfl) (fun j hj h => by
          rcases cls j hj h with h' | h' | h' <;> omega)]
      rw [aP0, aP2]; omega
    by_cases hi1 : i = 1
    · subst hi1
      rw [hsum1 1 (by omega) (by rw [hpre4 1 (by omega)]; rfl) (fun j hj h => by
          rcases cls j hj h with h' | h' | h' <;> omega)]
      rw [aP1]
    by_cases hi2 : i = 2
    · subst hi2
      rw [hsum0 (fun j hj h => by rcases cls j hj h with h' | h' | h' <;> omega), hp2]
    by_cases hi3 : i = 3
    · subst hi3
      rw [hsum1 3 (by omega) (by rw [hpre4 3 (by omega)]; rfl) (fun j hj h => by
          rcases cls j hj h with h' | h' | h' <;> omega)]
      rw [aP3]
    by_cases him : i < 4 * M + 4
    · set j1 := 4 + 8 * ((i - 4) / 4) + (i - 4) % 4
      have e1 : tBσ M k j1 = i := by
        rw [tBσ_mid M k _ (by omega) (by omega)]; unfold dblσ; rw [if_pos (by omega)]; omega
      have e2 : tBσ M k (j1 + 4) = i := by
        rw [tBσ_mid M k _ (by omega) (by omega)]; unfold dblσ; rw [if_pos (by omega)]; omega
      rw [hsum2 j1 (j1 + 4) (by omega) (by omega) (by omega) e1 e2 (fun j hj h => by
          rcases cls j hj h with h' | h' | h' <;> omega)]
      have he := hE i (by omega) him
      have a1 : a j1 = 1 := by
        rw [aD j1 (by omega) (by omega), if_pos (by omega)]
      have a2 : a (j1 + 4) = K.getD i 0 - 1 := by
        rw [aD (j1 + 4) (by omega) (by omega), if_neg (by omega), e2]
      rw [a1, a2]; omega
    by_cases hiE : i < 2 * k - 6
    · have e1 : tBσ M k (i + 4 * M) = i := by
        rw [tBσ_mid M k _ (by omega) (by omega)]; unfold dblσ; rw [if_neg (by omega)]; omega
      rw [hsum1 (i + 4 * M) (by omega) e1 (fun j hj h => by
          rcases cls j hj h with h' | h' | h' <;> omega), aval _ (by omega) (by omega), e1]
    have tl : ∀ t < 9, tBσ M k (E + t) = [2 * k - 6, 2 * k - 5, 2 * k, 2 * k - 3, 2 * k - 2,
        2 * k - 1, 2 * k - 4, 2 * k - 3, 2 * k - 6].getD t 0 := fun t _ => tBσ_tail M k t hm
    have uniq : ∀ c < 9, tBσ M k (E + c) = i → (∀ j < T, tBσ M k j = i → j = E + c) →
        ∑ j ∈ (range T).filter (fun j => tBσ M k j = i), a j = a (E + c) :=
      fun c hc e hu => hsum1 (E + c) (by omega) e hu
    rcases (show i = 2 * k - 6 ∨ i = 2 * k - 5 ∨ i = 2 * k - 4 ∨ i = 2 * k - 3 ∨ i = 2 * k - 2 ∨
        i = 2 * k - 1 ∨ i = 2 * k by omega) with h | h | h | h | h | h | h
    · rw [hsum2 E (E + 8) (by omega) (by omega) (by omega)
        (by have := tl 0 (by omega); simp only [Nat.add_zero, List.getD_cons_zero] at this; rw [this]; omega)
        (by rw [tl 8 (by omega)]; simp; omega) (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega),
        show E = E + 0 by omega, hat 0 (by omega), hat 8 (by omega)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [h]; omega
    · rw [uniq 1 (by omega) (by rw [tl 1 (by omega)]; simp; omega)
        (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega), hat 1 (by omega)]
      simp [h]
    · rw [uniq 6 (by omega) (by rw [tl 6 (by omega)]; simp; omega)
        (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega), hat 6 (by omega)]
      simp [h]
    · rw [hsum2 (E + 3) (E + 7) (by omega) (by omega) (by omega)
        (by rw [tl 3 (by omega)]; simp; omega) (by rw [tl 7 (by omega)]; simp; omega)
        (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega),
        hat 3 (by omega), hat 7 (by omega)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [h]; omega
    · rw [uniq 4 (by omega) (by rw [tl 4 (by omega)]; simp; omega)
        (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega), hat 4 (by omega)]
      simp [h]
    · rw [uniq 5 (by omega) (by rw [tl 5 (by omega)]; simp; omega)
        (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega), hat 5 (by omega)]
      simp [h]
    · rw [uniq 2 (by omega) (by rw [tl 2 (by omega)]; simp; omega)
        (fun j hj h' => by rcases cls j hj h' with h'' | h'' | h'' <;> omega), hat 2 (by omega)]
      simp [h]
end D5

namespace D5
open Finset D4
theorem tB19_list (n k M : ℕ) (x0 x1 x3 : ℕ) (Ld Lr : List ℕ) (t0 t1 t2 t3 t4 t5 o : ℕ)
    (hk : 2 * k + 3 ≤ n) (hm : 4 * M + 10 ≤ 2 * k) (hLd : Ld.length = 4 * M)
    (hLr : Lr.length = 2 * k - 10 - 4 * M)
    (hx : ∀ x ∈ [x0, x1, x3], x % 2 = 0 ∧ 2 ≤ x)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hr : ∀ x ∈ Lr, x % 2 = 1)
    (ht : ∀ x ∈ [t0, t1, t2, t3, t4, t5], x % 2 = 0 ∧ 2 ≤ x) (ho : o % 2 = 1) :
    Recipe19 n k (([x0, x1, 2, x3] ++ Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o]).set 2 0) := by
  set L := [x0, x1, 2, x3] ++ Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o] with hL
  have hlen : L.length = 2 * k + 1 := by simp [hL]; omega
  have g : ∀ i, L.getD i 0 = _ := fun i => getD_app3 ([x0, x1, 2, x3] ++ Ld) Lr _ i
  have hA : ([x0, x1, 2, x3] ++ Ld).length = 4 * M + 4 := by simp; omega
  have p : ∀ t, t < 7 → L.getD (2 * k - 6 + t) 0 = [t0, t1, t2, t3, t4, t5, o].getD t 0 := by
    intro t htt
    rw [g, if_neg (by omega), if_neg (by omega),
      show 2 * k - 6 + t - ([x0, x1, 2, x3] ++ Ld).length - Lr.length = t by omega]
  have hs : ∀ i, (L.set 2 0).getD i 0 = if i = 2 then 0 else L.getD i 0 := by
    intro i; rw [getD_set']; split_ifs <;> first | rfl | omega
  have hev : ∀ i, 2 * k - 6 ≤ i → i < 2 * k → L.getD i 0 % 2 = 0 ∧ 2 ≤ L.getD i 0 := by
    intro i h1 h2'
    obtain ⟨t, rfl⟩ : ∃ t, i = 2 * k - 6 + t := ⟨i - (2 * k - 6), by omega⟩
    rw [p t (by omega)]
    have ht6 : t < 6 := by omega
    interval_cases t <;> exact ht _ (by simp)
  have hfront : ∀ i < 4, L.getD i 0 = [x0, x1, 2, x3].getD i 0 := by
    intro i hi
    rw [g, if_pos (by omega), List.getD_append _ _ _ _ (by simp; omega)]
  have hmid : ∀ i, 4 ≤ i → i < 4 * M + 4 → L.getD i 0 ∈ Ld := by
    intro i h1 h2
    rw [g, if_pos (by omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    exact getD_mem_of_lt (by simp at *; omega)
  refine tB_recipe n k M _ hk hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs, if_neg (by omega), hfront 0 (by omega)]; exact hx _ (by simp)
  · rw [hs, if_neg (by omega), hfront 1 (by omega)]; exact (hx _ (by simp)).1
  · rw [hs, if_pos rfl]
  · rw [hs, if_neg (by omega), hfront 3 (by omega)]; exact hx _ (by simp)
  · intro i h1 h2; rw [hs, if_neg (by omega)]; exact hd _ (hmid i h1 h2)
  · intro i h1 h2
    rw [hs, if_neg (by omega), g, if_neg (by omega), if_pos (by omega)]
    exact hr _ (getD_mem_of_lt (by omega))
  · rw [hs, if_neg (by omega)]; have := hev (2 * k - 6) le_rfl (by omega); omega
  all_goals first
    | (rw [hs, if_neg (by omega)]; exact hev _ (by omega) (by omega))
    | (rw [hs, if_neg (by omega)]
       have := p 6 (by omega); rw [show 2 * k - 6 + 6 = 2 * k by omega] at this; rw [this]; exact ho)
theorem real_B19 (M l : ℕ) (x0 x1 x3 : ℕ) (Ld Lr : List ℕ) (t0 t1 t2 t3 t4 t5 o : ℕ)
    (hLd : Ld.length = 4 * M) (hLr : Lr.length = 2 * l)
    (hx : ∀ x ∈ [x0, x1, x3], x % 2 = 0 ∧ 2 ≤ x)
    (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hr : ∀ x ∈ Lr, x % 2 = 1)
    (ht : ∀ x ∈ [t0, t1, t2, t3, t4, t5], x % 2 = 0 ∧ 2 ≤ x) (ho : o % 2 = 1) :
    Real (([x0, x1, 2, x3] ++ Ld ++ [t0, t1, t2, t3, t4, t5] : List ℕ) : Multiset ℕ)
      ((Lr ++ [o] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) :=
    [(true, [x0, x1, 2, x3] ++ Ld), (false, Lr), (true, [t0, t1, t2, t3, t4, t5]), (false, [o])]
  have hL : segL segs = [x0, x1, 2, x3] ++ Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o] := by
    simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) =
      (([x0, x1, 2, x3] ++ Ld ++ [t0, t1, t2, t3, t4, t5] : List ℕ) : Multiset ℕ) := by
    simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = ((Lr ++ [o] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := (([x0, x1, 2, x3] ++ Ld ++ [t0, t1, t2, t3, t4, t5] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := ((Lr ++ [o] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 4 * M + 10 := by simp [X]; omega
  have hcY : Multiset.card Y = 2 * l + 1 := by simp [Y]; omega
  have hsX : 12 ≤ X.sum := by
    have h0 := ht t0 (by simp); have h1 := ht t1 (by simp); have h2' := ht t2 (by simp)
    have h3 := ht t3 (by simp); have h4 := ht t4 (by simp); have h5 := ht t5 (by simp)
    simp only [X, Multiset.sum_coe, List.sum_append, List.sum_cons, List.sum_nil]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 2 * M + l + 5 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  set L := [x0, x1, 2, x3] ++ Ld ++ Lr ++ [t0, t1, t2, t3, t4, t5, o] with hLdef
  have hlen : L.length = 2 * k + 1 := by simp [hLdef]; omega
  have hL2 : L.getD 2 0 = 2 := by simp [hLdef]
  refine seg_recipe19_real X Y segs hM hU (by omega) (L.set 2 0) (by omega) hkn ?_ ?_
    ?_ ?_ (by simp [segs])
  · try rw [← hkd]
    try rw [← hnd]
    exact tB19_list n k M x0 x1 x3 Ld Lr t0 t1 t2 t3 t4 t5 o hkn (by omega) hLd (by omega) hx hd hr ht ho
  · intro i hi
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hL, getD_set']
    have hlen' : 2 < L.length := by omega
    by_cases h : i = 2
    · subst h
      rw [if_pos ((f19v_eq_two n k 2 (by omega) hkn hi).2 rfl), if_pos ⟨rfl, hlen'⟩, hL2]
    · rw [if_neg (fun h' => h ((f19v_eq_two n k i (by omega) hkn hi).1 h')),
        if_neg (fun h' => h h'.1)]
      simp
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil,
      List.length_append] at h ⊢ <;> first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil,
      List.length_append] <;> omega
end D5

namespace D5
open Finset D4
private def tCσ (k j : ℕ) : ℕ :=
  if j < 2 * k - 4 then j else [2 * k - 2, 2 * k - 3, 2 * k - 4, 2 * k - 1, 2 * k].getD (j - (2 * k - 4)) 0
private def tCP (n k j : ℕ) : ℕ := if j = 0 then n + 2 else f19v n k (tCσ k (j - 1)) + f19v n k (tCσ k j)
theorem tCσ_low (k j : ℕ) (h : j < 2 * k - 4) : tCσ k j = j := by unfold tCσ; rw [if_pos h]
theorem tCσ_top (k t : ℕ) (hk : 4 ≤ k) :
    tCσ k (2 * k - 4 + t) = [2 * k - 2, 2 * k - 3, 2 * k - 4, 2 * k - 1, 2 * k].getD t 0 := by
  unfold tCσ; rw [if_neg (by omega), show 2 * k - 4 + t - (2 * k - 4) = t by omega]
theorem tCP_low (n k i : ℕ) (hk : 2 * k + 3 ≤ n) (hk4 : 4 ≤ k) (h1 : 1 ≤ i) (h2 : i ≤ 2 * k - 5) :
    tCP n k i = if i % 2 = 1 then n + 1 else n + 2 := by
  unfold tCP
  rw [if_neg (by omega), tCσ_low k _ (by omega), tCσ_low k _ (by omega), f19v_low n k _ (by omega),
    f19v_low n k _ (by omega)]
  unfold stdv; split_ifs <;> omega
theorem tCP_top (n k t : ℕ) (hk : 2 * k + 3 ≤ n) (hk4 : 4 ≤ k) (ht : t < 5) :
    tCP n k (2 * k - 4 + t) = [n + 4, n + 3, n + 1, n - 1, n].getD t 0 := by
  have e5 : f19v n k (2 * k - 5) = n - k + 3 := by
    unfold f19v stdv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  have e4 : f19v n k (2 * k - 4) = k - 1 := by
    unfold f19v stdv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  have e3 : f19v n k (2 * k - 3) = n - k + 2 := by
    unfold f19v stdv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  have e2 : f19v n k (2 * k - 2) = k + 1 := by unfold f19v; rw [if_pos rfl]
  have e1 : f19v n k (2 * k - 1) = n - k := by unfold f19v; rw [if_neg (by omega), if_pos rfl]
  have e0 : f19v n k (2 * k) = k := by unfold f19v; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  unfold tCP
  rw [if_neg (by omega)]
  interval_cases t
  · rw [show 2 * k - 4 + 0 - 1 = 2 * k - 5 by omega, tCσ_low k _ (by omega), tCσ_top k 0 hk4]
    simp only [List.getD_cons_zero]; rw [e5, e2]; omega
  · rw [show 2 * k - 4 + 1 - 1 = 2 * k - 4 + 0 by omega, tCσ_top k 0 hk4, tCσ_top k 1 hk4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e2, e3]; omega
  · rw [show 2 * k - 4 + 2 - 1 = 2 * k - 4 + 1 by omega, tCσ_top k 1 hk4, tCσ_top k 2 hk4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e3, e4]; omega
  · rw [show 2 * k - 4 + 3 - 1 = 2 * k - 4 + 2 by omega, tCσ_top k 2 hk4, tCσ_top k 3 hk4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e4, e1]; omega
  · rw [show 2 * k - 4 + 4 - 1 = 2 * k - 4 + 3 by omega, tCσ_top k 3 hk4, tCσ_top k 4 hk4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [e1, e0]; omega
theorem tC_recipe (n k : ℕ) (K : List ℕ) (hk : 2 * k + 3 ≤ n) (hk4 : 4 ≤ k)
    (hO : ∀ i, i < 2 * k - 5 → K.getD i 0 % 2 = 1)
    (h5 : K.getD (2 * k - 5) 0 % 2 = 1 ∧ 3 ≤ K.getD (2 * k - 5) 0)
    (h4 : K.getD (2 * k - 4) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 4) 0)
    (h3 : K.getD (2 * k - 3) 0 % 2 = 0 ∧ 2 ≤ K.getD (2 * k - 3) 0)
    (h2 : K.getD (2 * k - 2) 0 % 2 = 1)
    (h1 : K.getD (2 * k - 1) 0 % 2 = 1) :
    Recipe19 n k K := by
  classical
  set T := 2 * k + 1 with hTd
  have top := fun u (hu : u < 5) => tCP_top n k u hk hk4 hu
  have stop := fun u => tCσ_top k u hk4
  refine ⟨T, T, tCσ k, fun j => K.getD (tCσ k j) 0, tCP n k, by omega, ?_, fun h => by omega,
    fun j h1 h2 => by omega, fun j h1 h2 => by omega, by simp [tCP], fun j _ => by simp [tCP], ?_,
    by rw [tCσ_low k 0 (by omega)], ?_⟩
  · intro j hjJ hjT
    beta_reduce
    by_cases hj : j < 2 * k - 5
    · rw [tCσ_low k j (by omega)]
      have := hO j hj
      have hP1 := tCP_low n k (j + 1) hk hk4 (by omega) (by omega)
      by_cases hj0 : j = 0
      · subst hj0
        have hP0 : tCP n k 0 = n + 2 := by simp [tCP]
        rw [hP0, hP1]; split_ifs <;> unfold Nat.dist <;> constructor <;> omega
      · rw [tCP_low n k j hk hk4 (by omega) (by omega), hP1]
        split_ifs <;> unfold Nat.dist <;> constructor <;> omega
    by_cases hj5 : j = 2 * k - 5
    · subst hj5
      rw [tCσ_low k (2 * k - 5) (by omega), tCP_low n k (2 * k - 5) hk hk4 (by omega) le_rfl, if_pos (by omega),
        show 2 * k - 5 + 1 = 2 * k - 4 + 0 by omega, top 0 (by omega)]
      simp only [List.getD_cons_zero]
      unfold Nat.dist; constructor <;> omega
    obtain ⟨t, rfl⟩ : ∃ t, j = 2 * k - 4 + t := ⟨j - (2 * k - 4), by omega⟩
    have ht : t < 4 := by omega
    rw [stop t, top t (by omega), show 2 * k - 4 + t + 1 = 2 * k - 4 + (t + 1) by omega,
      top (t + 1) (by omega)]
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
      unfold Nat.dist <;> constructor <;> omega
  · intro j hj
    by_cases h : j < 2 * k - 4
    · rw [tCσ_low k j h]; omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = 2 * k - 4 + t := ⟨j - (2 * k - 4), by omega⟩
      have ht : t < 5 := by omega
      rw [stop t]; interval_cases t <;> simp <;> omega
  · intro i hi
    let inv : ℕ → ℕ := fun i => if i < 2 * k - 4 then i else
      if i = 2 * k - 4 then 2 * k - 2 else if i = 2 * k - 2 then 2 * k - 4 else i
    have hinv : ∀ j < T, tCσ k j = i ↔ j = inv i := by
      intro j hj
      by_cases h : j < 2 * k - 4
      · rw [tCσ_low k j h]; simp only [inv]; split_ifs <;> omega
      · obtain ⟨t, rfl⟩ : ∃ t, j = 2 * k - 4 + t := ⟨j - (2 * k - 4), by omega⟩
        have ht : t < 5 := by omega
        rw [stop t]; simp only [inv]
        interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
          split_ifs <;> omega
    have hinvT : inv i < T := by simp only [inv]; split_ifs <;> omega
    have : (range T).filter (fun j => tCσ k j = i) = {inv i} := by
      ext j; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hj, h⟩; exact (hinv j hj).1 h
      · rintro rfl; exact ⟨hinvT, (hinv _ hinvT).2 rfl⟩
    rw [this, sum_singleton, (hinv _ hinvT).2 rfl]
end D5

namespace D5
open Finset D4
theorem tC19_list (n k : ℕ) (a b c d e1 e2 o2 o1 o0 : ℕ) (Lm : List ℕ)
    (hk : 2 * k + 3 ≤ n) (hk4 : 4 ≤ k) (hLm : Lm.length = 2 * k - 8)
    (hm : ∀ x ∈ Lm, x % 2 = 1) (ho : ∀ x ∈ [a, b, c, d, o2, o1, o0], x % 2 = 1)
    (hc : 3 ≤ c) (hd : 3 ≤ d) (he : ∀ x ∈ [e1, e2], x % 2 = 0 ∧ 2 ≤ x) :
    Recipe19 n k (([a, b, c] ++ Lm ++ [d, e1, e2, o2, o1, o0]).set 2 (c - 2)) := by
  set L := [a, b, c] ++ Lm ++ [d, e1, e2, o2, o1, o0] with hL
  have hlen : L.length = 2 * k + 1 := by simp [hL]; omega
  have g : ∀ i, L.getD i 0 = _ := fun i => getD_app3 [a, b, c] Lm [d, e1, e2, o2, o1, o0] i
  have hs : ∀ i, (L.set 2 (c - 2)).getD i 0 = if i = 2 then c - 2 else L.getD i 0 := by
    intro i; rw [getD_set']; split_ifs <;> first | rfl | omega
  have p : ∀ t, t < 6 → L.getD (2 * k - 5 + t) 0 = [d, e1, e2, o2, o1, o0].getD t 0 := by
    intro t ht
    rw [g, if_neg (by simp; omega), if_neg (by simp; omega)]
    congr 1; simp; omega
  have oa := ho a (by simp); have ob := ho b (by simp); have oc := ho c (by simp)
  have od := ho d (by simp); have o2' := ho o2 (by simp); have o1' := ho o1 (by simp)
  have e1' := he e1 (by simp); have e2' := he e2 (by simp)
  refine tC_recipe n k _ hk hk4 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [hs]
    by_cases h2 : i = 2
    · rw [if_pos h2]; omega
    rw [if_neg h2, g]
    by_cases h3 : i < 3
    · rw [if_pos (by simpa using h3)]
      interval_cases i <;> simp <;> omega
    · rw [if_neg (by simpa using h3), if_pos (by simp; omega)]
      exact hm _ (getD_mem_of_lt (by simp at *; omega))
  · rw [hs, if_neg (by omega), show 2 * k - 5 = 2 * k - 5 + 0 by omega, p 0 (by omega)]; simp; omega
  all_goals
    rw [hs, if_neg (by omega)]
  · rw [show 2 * k - 4 = 2 * k - 5 + 1 by omega, p 1 (by omega)]; simpa using e1'
  · rw [show 2 * k - 3 = 2 * k - 5 + 2 by omega, p 2 (by omega)]; simpa using e2'
  · rw [show 2 * k - 2 = 2 * k - 5 + 3 by omega, p 3 (by omega)]; simpa using o2'
  · rw [show 2 * k - 1 = 2 * k - 5 + 4 by omega, p 4 (by omega)]; simpa using o1'
theorem real_C19 (l : ℕ) (a b c d e1 e2 o2 o1 o0 : ℕ) (Lm : List ℕ) (hLm : Lm.length = 2 * l)
    (hm : ∀ x ∈ Lm, x % 2 = 1) (ho : ∀ x ∈ [a, b, c, d, o2, o1, o0], x % 2 = 1)
    (hc : 3 ≤ c) (hd : 3 ≤ d) (he : ∀ x ∈ [e1, e2], x % 2 = 0 ∧ 2 ≤ x) :
    Real (([e1, e2] : List ℕ) : Multiset ℕ) ((([a, b, c] ++ Lm ++ [d]) ++ [o2, o1, o0] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) := [(false, [a, b, c] ++ Lm ++ [d]), (true, [e1, e2]), (false, [o2, o1, o0])]
  have hL : segL segs = [a, b, c] ++ Lm ++ [d, e1, e2, o2, o1, o0] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = (([e1, e2] : List ℕ) : Multiset ℕ) := by simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = ((([a, b, c] ++ Lm ++ [d]) ++ [o2, o1, o0] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := (([e1, e2] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := ((([a, b, c] ++ Lm ++ [d]) ++ [o2, o1, o0] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 2 := by simp [X]
  have hcY : Multiset.card Y = 2 * l + 7 := by simp [Y]; omega
  have hsY : 6 ≤ Y.sum := by
    simp only [Y, Multiset.sum_coe, List.sum_append, List.sum_cons, List.sum_nil]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = l + 4 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  set L := [a, b, c] ++ Lm ++ [d, e1, e2, o2, o1, o0] with hLdef
  have hlen : L.length = 2 * k + 1 := by simp [hLdef]; omega
  have hL2 : L.getD 2 0 = c := by simp [hLdef]
  refine seg_recipe19_real X Y segs hM hU (by omega) (L.set 2 (c - 2)) (by omega) hkn ?_ ?_
    ?_ ?_ (by simp [segs])
  · try rw [← hkd]
    try rw [← hnd]
    exact tC19_list n k a b c d e1 e2 o2 o1 o0 Lm hkn (by omega) (by omega) hm ho hc hd he
  · intro i hi
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hL, getD_set']
    have hlen' : 2 < L.length := by omega
    by_cases h : i = 2
    · subst h
      rw [if_pos ((f19v_eq_two n k 2 (by omega) hkn hi).2 rfl), if_pos ⟨rfl, hlen'⟩, hL2]; omega
    · rw [if_neg (fun h' => h ((f19v_eq_two n k i (by omega) hkn hi).1 h')),
        if_neg (fun h' => h h'.1)]
      simp
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil,
      List.length_append] at h ⊢ <;> first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only [List.length_cons, List.length_nil,
      List.length_append] <;> omega
end D5

namespace D5
open Finset D4
theorem list_recipe (n k : ℕ) (s a K : List ℕ) (hT : 0 < s.length) (h0 : s.getD 0 0 = 0)
    (hs : ∀ j < s.length, s.getD j 0 < 2 * k + 1)
    (hpre : ∀ j, j + 1 < s.length →
      Nat.dist (if j = 0 then n + 2 else f19v n k (s.getD (j - 1) 0) + f19v n k (s.getD j 0))
        (f19v n k (s.getD j 0) + f19v n k (s.getD (j + 1) 0)) ≤ a.getD j 0 ∧
      (a.getD j 0 + (if j = 0 then n + 2 else f19v n k (s.getD (j - 1) 0) + f19v n k (s.getD j 0)) +
        (f19v n k (s.getD j 0) + f19v n k (s.getD (j + 1) 0))) % 2 = 0)
    (hcnt : ∀ i < 2 * k + 1,
      ∑ j ∈ (range s.length).filter (fun j => s.getD j 0 = i), a.getD j 0 = K.getD i 0) :
    Recipe19 n k K := by
  refine ⟨s.length, s.length, fun j => s.getD j 0, fun j => a.getD j 0,
    fun j => if j = 0 then n + 2 else f19v n k (s.getD (j - 1) 0) + f19v n k (s.getD j 0),
    hT, ?_, fun h => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega, by simp,
    fun j _ => by simp, hs, h0, hcnt⟩
  intro j _ hj
  have := hpre j hj
  simpa using this
set_option maxHeartbeats 1600000 in
theorem rT1 (n k o0 o1 e0 e1 o2 : ℕ) (hk : k = 2) (hn : 2 * k + 3 ≤ n)
    (h0 : o0 % 2 = 1 ∧ 3 ≤ o0) (h1 : o1 % 2 = 1) (he0 : e0 % 2 = 0 ∧ 2 ≤ e0)
    (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) :
    Recipe19 n k [o0, o1, e0, e1, o2] := by
  subst hk
  refine list_recipe n 2 [0, 3, 2, 1, 4] [o0, e1, e0, o1, o2] _ (by simp) rfl ?_ ?_ ?_
  · intro j hj; simp at hj; interval_cases j <;> simp
  · intro j hj
    have hj' : j + 1 < _ := hj
    simp only [List.length_cons, List.length_nil] at hj'
    have hj'' : j < 9 := by omega
    interval_cases j <;> first | omega | (simp [f19v, stdv] <;> unfold Nat.dist <;> constructor <;> omega)
  · intro i hi
    interval_cases i <;> simp [Finset.sum_filter, Finset.sum_range_succ]
set_option maxHeartbeats 1600000 in
theorem rT5 (n k e0 e1 o0 o1 o2 o3 o4 : ℕ) (hk : k = 3) (hn : 2 * k + 3 ≤ n)
    (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) (h0 : o0 % 2 = 1 ∧ 1 ≤ o0)
    (h1 : o1 % 2 = 1) (h2 : o2 % 2 = 1 ∧ 3 ≤ o2) (h3 : o3 % 2 = 1) :
    Recipe19 n k [e0, e1, o0, o1, o2, o3, o4] := by
  subst hk
  refine list_recipe n 3 [0, 3, 2, 1, 4, 5, 6] [e0, o1, o0, e1, o2, o3, o4] _ (by simp) rfl ?_ ?_ ?_
  · intro j hj; simp at hj; interval_cases j <;> simp
  · intro j hj
    have hj' : j + 1 < _ := hj
    simp only [List.length_cons, List.length_nil] at hj'
    have hj'' : j < 9 := by omega
    interval_cases j <;> first | omega | (simp [f19v, stdv] <;> unfold Nat.dist <;> constructor <;> omega)
  · intro i hi
    interval_cases i <;> simp [Finset.sum_filter, Finset.sum_range_succ]
set_option maxHeartbeats 1600000 in
theorem rD4 (n k e0 e1 e3 o0 o1 e6 e7 o2 : ℕ) (hk : k = 4) (hn : 2 * k + 3 ≤ n)
    (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0) (he3 : e3 % 2 = 0 ∧ 2 ≤ e3)
    (h0 : o0 % 2 = 1 ∧ 3 ≤ o0) (h1 : o1 % 2 = 1) (he6 : e6 % 2 = 0 ∧ 2 ≤ e6)
    (he7 : e7 % 2 = 0 ∧ 2 ≤ e7) :
    Recipe19 n k [e0, e1, 0, e3, o0, o1, e6, e7, o2] := by
  subst hk
  refine list_recipe n 4 [0, 1, 0, 3, 4, 7, 6, 5, 8] [1, e1, e0 - 1, e3, o0, e7, e6, o1, o2] _
    (by simp) rfl ?_ ?_ ?_
  · intro j hj; simp at hj; interval_cases j <;> simp
  · intro j hj
    have hj' : j + 1 < _ := hj
    simp only [List.length_cons, List.length_nil] at hj'
    have hj'' : j < 9 := by omega
    interval_cases j <;> first | omega | (simp [f19v, stdv] <;> unfold Nat.dist <;> constructor <;> omega)
  · intro i hi
    interval_cases i <;> simp [Finset.sum_filter, Finset.sum_range_succ] <;> omega
set_option maxHeartbeats 1600000 in
theorem rS2 (n k e0 e1 e3 e4 e5 o : ℕ) (hk : k = 3) (hn : 2 * k + 3 ≤ n)
    (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0) (he3 : e3 % 2 = 0 ∧ 2 ≤ e3)
    (he4 : e4 % 2 = 0) (he5 : e5 % 2 = 0 ∧ 2 ≤ e5) (ho : 2 ≤ o) :
    Recipe19 n k [e0, e1, 0, e3, e4, e5, o] := by
  subst hk
  refine list_recipe n 3 [0, 1, 0, 3, 6, 5, 4, 5, 6] [1, e1, e0 - 1, e3, 2, 1, e4, e5 - 1, o - 2] _
    (by simp) rfl ?_ ?_ ?_
  · intro j hj; simp at hj; interval_cases j <;> simp
  · intro j hj
    have hj' : j + 1 < _ := hj
    simp only [List.length_cons, List.length_nil] at hj'
    have hj'' : j < 9 := by omega
    interval_cases j <;> first | omega | (simp [f19v, stdv] <;> unfold Nat.dist <;> constructor <;> omega)
  · intro i hi
    interval_cases i <;> simp [Finset.sum_filter, Finset.sum_range_succ] <;> omega
end D5

namespace D5
open Finset D4
set_option maxHeartbeats 1600000 in
theorem real_T1 (o0 o1 e0 e1 o2 : ℕ) (h0 : o0 % 2 = 1 ∧ 3 ≤ o0) (h1 : o1 % 2 = 1)
    (h2 : o2 % 2 = 1 ∧ 3 ≤ o2) (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) :
    Real (([e0, e1] : List ℕ) : Multiset ℕ) (([o0, o1] ++ [o2] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) := [(false, [o0, o1]), (true, [e0, e1]), (false, [o2])]
  have hL : segL segs = [o0, o1, e0, e1, o2] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = (([e0, e1] : List ℕ) : Multiset ℕ) := by simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = (([o0, o1] ++ [o2] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := (([e0, e1] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := (([o0, o1] ++ [o2] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 2 := by simp [X]
  have hcY : Multiset.card Y = 3 := by simp [Y]
  have hsX : X.sum = e0 + e1 := by simp [X]
  have hsY : Y.sum = o0 + o1 + o2 := by simp [Y]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 2 := by omega
  have hnv : n = 5 + e0 + e1 + o0 + o1 + o2 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  refine seg_recipe19_real X Y segs hM hU (by omega) [o0, o1, e0, e1, o2 - 2] (by omega) hkn
    (rT1 n k o0 o1 e0 e1 (o2 - 2) hk hkn h0 h1 he0 he1) ?_ ?_ ?_ (by simp [segs])
  · intro i hi
    rw [hL]
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hk] at hi ⊢
    interval_cases i <;> simp [f19v, stdv] <;> (try split_ifs) <;> omega
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp_all
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp
set_option maxHeartbeats 1600000 in
theorem real_T5 (e0 e1 o0 o1 o2 o3 o4 : ℕ) (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0 ∧ 2 ≤ e1)
    (h0 : o0 % 2 = 1 ∧ 3 ≤ o0) (h1 : o1 % 2 = 1) (h2 : o2 % 2 = 1 ∧ 3 ≤ o2) (h3 : o3 % 2 = 1) :
    Real (([e0, e1] : List ℕ) : Multiset ℕ) (([o0, o1, o2, o3, o4] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) := [(true, [e0, e1]), (false, [o0, o1, o2, o3, o4])]
  have hL : segL segs = [e0, e1, o0, o1, o2, o3, o4] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = (([e0, e1] : List ℕ) : Multiset ℕ) := by simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = (([o0, o1, o2, o3, o4] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := (([e0, e1] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := (([o0, o1, o2, o3, o4] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 2 := by simp [X]
  have hcY : Multiset.card Y = 5 := by simp [Y]
  have hsX : X.sum = e0 + e1 := by simp [X]
  have hsY : Y.sum = o0 + o1 + o2 + o3 + o4 := by simp [Y]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 3 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  refine seg_recipe19_real X Y segs hM hU (by omega) [e0, e1, o0 - 2, o1, o2, o3, o4] (by omega) hkn
    (rT5 n k e0 e1 (o0 - 2) o1 o2 o3 o4 hk hkn he0 he1 (by omega) h1 h2 h3) ?_ ?_ ?_ (by simp [segs])
  · intro i hi
    rw [hL]
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hk] at hi ⊢
    interval_cases i <;> simp [f19v, stdv] <;> (try split_ifs) <;> omega
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp_all
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl <;> simp
set_option maxHeartbeats 1600000 in
theorem real_D4 (e0 e1 e3 o0 o1 e6 e7 o2 : ℕ) (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0 ∧ 2 ≤ e1)
    (he3 : e3 % 2 = 0 ∧ 2 ≤ e3) (h0 : o0 % 2 = 1 ∧ 3 ≤ o0) (h1 : o1 % 2 = 1)
    (he6 : e6 % 2 = 0 ∧ 2 ≤ e6) (he7 : e7 % 2 = 0 ∧ 2 ≤ e7) :
    Real (([e0, e1, 2, e3] ++ [e6, e7] : List ℕ) : Multiset ℕ) (([o0, o1] ++ [o2] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) :=
    [(true, [e0, e1, 2, e3]), (false, [o0, o1]), (true, [e6, e7]), (false, [o2])]
  have hL : segL segs = [e0, e1, 2, e3, o0, o1, e6, e7, o2] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = (([e0, e1, 2, e3] ++ [e6, e7] : List ℕ) : Multiset ℕ) := by
    simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = (([o0, o1] ++ [o2] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := (([e0, e1, 2, e3] ++ [e6, e7] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := (([o0, o1] ++ [o2] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 6 := by simp [X]
  have hcY : Multiset.card Y = 3 := by simp [Y]
  have hsX : X.sum = e0 + e1 + 2 + e3 + e6 + e7 := by simp [X]; omega
  have hsY : Y.sum = o0 + o1 + o2 := by simp [Y]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 4 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  refine seg_recipe19_real X Y segs hM hU (by omega) [e0, e1, 0, e3, o0, o1, e6, e7, o2] (by omega) hkn
    (rD4 n k e0 e1 e3 o0 o1 e6 e7 o2 hk hkn he0 he1.1 he3 h0 h1 he6 he7) ?_ ?_ ?_ (by simp [segs])
  · intro i hi
    rw [hL]
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hk] at hi ⊢
    interval_cases i <;> simp [f19v, stdv] <;> (try split_ifs) <;> omega
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp_all
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp
set_option maxHeartbeats 1600000 in
theorem real_S2 (e0 e1 e3 e4 e5 o : ℕ) (he0 : e0 % 2 = 0 ∧ 2 ≤ e0) (he1 : e1 % 2 = 0 ∧ 2 ≤ e1)
    (he3 : e3 % 2 = 0 ∧ 2 ≤ e3) (he4 : e4 % 2 = 0 ∧ 2 ≤ e4) (he5 : e5 % 2 = 0 ∧ 2 ≤ e5) (ho : 3 ≤ o) :
    Real (([e0, e1, 2, e3, e4, e5] : List ℕ) : Multiset ℕ) (([o] : List ℕ) : Multiset ℕ) := by
  set segs : List (Bool × List ℕ) := [(true, [e0, e1, 2, e3, e4, e5]), (false, [o])]
  have hL : segL segs = [e0, e1, 2, e3, e4, e5, o] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = (([e0, e1, 2, e3, e4, e5] : List ℕ) : Multiset ℕ) := by
    simp [segs, segM]
  have hU : (↑(segU segs) : Multiset ℕ) = (([o] : List ℕ) : Multiset ℕ) := by simp [segs, segU]
  set X : Multiset ℕ := (([e0, e1, 2, e3, e4, e5] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := (([o] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 6 := by simp [X]
  have hcY : Multiset.card Y = 1 := by simp [Y]
  have hsX : X.sum = e0 + e1 + 2 + e3 + e4 + e5 := by simp [X]; omega
  have hsY : Y.sum = o := by simp [Y]
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 3 := by omega
  have hkn : 2 * k + 3 ≤ n := by omega
  refine seg_recipe19_real X Y segs hM hU (by omega) [e0, e1, 0, e3, e4, e5, o] (by omega) hkn
    (rS2 n k e0 e1 e3 e4 e5 o hk hkn he0 he1.1 he3 he4.1 he5 (by omega)) ?_ ?_ ?_ (by simp [segs])
  · intro i hi
    rw [hL]
    try rw [← hkd] at hi ⊢
    try rw [← hnd] at hi ⊢
    rw [hk] at hi ⊢
    interval_cases i <;> simp [f19v, stdv] <;> (try split_ifs) <;> omega
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp_all
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl <;> simp
end D5

namespace D5
open Finset D4
private def f24v (n k j : ℕ) : ℕ := if j = 2 * k - 1 then k + 1 else stdv (n - 1) j
private def fig24C (n k : ℕ) : Finset ℕ := Icc 1 (k+1) ∪ Icc (n-k+1) (n-1)
private def inv24 (n k c : ℕ) : ℕ := if c ≤ k then 2 * (c - 1) else if c = k + 1 then 2 * k - 1 else 2 * (n - c) - 1
section
variable (n k : ℕ) (hk2 : 2 ≤ k) (hk : 2 * k + 2 ≤ n)
include hk2 hk
theorem f24v_mem (j : ℕ) (hj : j < 2 * k) : f24v n k j ∈ fig24C n k := by
  unfold f24v fig24C stdv; split_ifs <;> simp only [mem_union, mem_Icc] <;> omega
theorem inv24_f24v (j : ℕ) (hj : j < 2 * k) : inv24 n k (f24v n k j) = j := by
  unfold f24v inv24 stdv; split_ifs <;> omega
theorem f24v_inv24 (c : ℕ) (hc : c ∈ fig24C n k) : f24v n k (inv24 n k c) = c := by
  simp only [fig24C, mem_union, mem_Icc] at hc
  unfold f24v inv24 stdv; split_ifs <;> omega
theorem inv24_lt (c : ℕ) (hc : c ∈ fig24C n k) : inv24 n k c < 2 * k := by
  simp only [fig24C, mem_union, mem_Icc] at hc
  unfold inv24; split_ifs <;> omega
theorem f24v_inj (i j : ℕ) (hi : i < 2 * k) (hj : j < 2 * k) (h : f24v n k i = f24v n k j) : i = j := by
  rw [← inv24_f24v n k hk2 hk i hi, ← inv24_f24v n k hk2 hk j hj, h]
theorem f24v_pair (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2 * k - 2) :
    f24v n k (if j % 2 = 1 then j + 1 else j - 1) = n + 1 - f24v n k j := by
  unfold f24v stdv; split_ifs <;> omega
end
private def Recipe24 (n k : ℕ) (K : List ℕ) : Prop :=
  ∃ (J T : ℕ) (σ a P : ℕ → ℕ), 0 < T ∧
    (∀ j, j < J → j + 1 < T → Nat.dist (P j) (P (j+1)) ≤ a j ∧ (a j + P j + P (j+1)) % 2 = 0) ∧
    (J + 1 < T → Nat.dist (P J) (P (J+1)) = 1 ∧ a J % 2 = 0 ∧
      (2 ≤ a J ∨ ∑ i ∈ Ico (J+1) T, a i = 0)) ∧
    (∀ j, J < j → j + 1 < T → Nat.dist (P j) (P (j+1)) = 1 ∧ (2 ≤ a j ∨ ∑ i ∈ Ico (j+1) T, a i = 0)) ∧
    (∀ j, J ≤ j → j < T → a j % 2 = 0) ∧
    P 0 = n + 1 ∧ (∀ j, j + 1 < T → P (j+1) = f24v n k (σ j) + f24v n k (σ (j+1))) ∧
    (∀ j < T, σ j < 2 * k) ∧ σ 0 = 0 ∧
    (∀ i < 2 * k, ∑ j ∈ (range T).filter (fun j => σ j = i), a j = K.getD i 0)
theorem recipe24_real (n k : ℕ) (K L : List ℕ) (I : Finset ℕ)
    (hk2 : 2 ≤ k) (hk : 2 * k + 2 ≤ n) (hlen : L.length = 2 * k) (hsum : n - 2 * k = L.sum)
    (hR : Recipe24 n k K)
    (hK : ∀ i < 2 * k, (if i = 2 * k - 1 ∨ i = 2 * k - 3 then 1 else 0) + K.getD i 0 = L.getD i 0)
    (hI : I ⊆ Icc 1 (2 * k - 2)) (hIp : ∀ j ∈ I, (if j % 2 = 1 then j + 1 else j - 1) ∈ I) :
    Real (I.val.map fun j => L.getD j 0)
      ((range (2 * k) \ I).val.map fun j => L.getD j 0) := by
  classical
  obtain ⟨J, T, σ, a, P, hT, hpre, hsw, hpost, hev, hP0, hPv, hσ, hσ0, hcnt0⟩ := hR
  have hcnt : ∀ i < 2 * k, (if i = 2 * k - 1 ∨ i = 2 * k - 3 then 1 else 0) +
      ∑ j ∈ (range T).filter (fun j => σ j = i), a j = L.getD i 0 := fun i hi => by
    rw [hcnt0 i hi]; exact hK i hi
  set v : ℕ → ℕ := fun j => f24v n k (σ j) with hvdef
  let cnt : ℕ → ℕ := fun c => L.getD (inv24 n k c) 0
  let F : ℕ → Finset ℕ := fun c => if c = k + 1 then {n} else if c = n - k + 1 then {n - k} else ∅
  have hinjI : ∀ s ⊆ range (2 * k), Set.InjOn (f24v n k) (s : Set ℕ) := by
    intro s hs i hi j hj h
    exact f24v_inj n k hk2 hk i j (mem_range.1 (hs hi)) (mem_range.1 (hs hj)) h
  have hmap : ∀ s ⊆ range (2 * k),
      (s.image (f24v n k)).val.map cnt = s.val.map fun j => L.getD j 0 := by
    intro s hs
    rw [Finset.image_val_of_injOn (hinjI s hs), Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj => ?_
    simp only [Function.comp, cnt, inv24_f24v n k hk2 hk j (mem_range.1 (hs hj))]
  have hIT : I ⊆ range (2 * k) := fun j hj => by
    have := mem_Icc.1 (hI hj); exact mem_range.2 (by omega)
  have hCeq : fig24C n k = (range (2 * k)).image (f24v n k) := by
    ext c; constructor
    · intro hc
      exact mem_image.2 ⟨_, mem_range.2 (inv24_lt n k hk2 hk c hc), f24v_inv24 n k hk2 hk c hc⟩
    · intro hc
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
      exact f24v_mem n k hk2 hk j (mem_range.1 hj)
  have hk1C : k + 1 ∈ fig24C n k := by simp only [fig24C, mem_union, mem_Icc]; omega
  have hnkC : n - k + 1 ∈ fig24C n k := by simp only [fig24C, mem_union, mem_Icc]; omega
  have hsumT : ∑ i ∈ Ico 0 T, a i = n - 2 * k - 2 := by
    have e1 : ∑ i ∈ Ico 0 T, a i =
        ∑ i ∈ range (2 * k), ∑ j ∈ (range T).filter (fun j => σ j = i), a j := by
      rw [← range_eq_Ico, ← sum_fiberwise_of_maps_to (g := σ) (t := range (2 * k))
        (fun j hj => mem_range.2 (hσ j (mem_range.1 hj)))]
    have e2 : ∑ i ∈ range (2 * k), (if i = 2 * k - 1 ∨ i = 2 * k - 3 then 1 else 0) = 2 := by
      rw [← sum_filter]
      have : (range (2 * k)).filter (fun i => i = 2 * k - 1 ∨ i = 2 * k - 3) = {2 * k - 1, 2 * k - 3} := by
        ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
      rw [this, sum_pair (by omega)]
    have e3 : ∑ i ∈ range (2 * k), ((if i = 2 * k - 1 ∨ i = 2 * k - 3 then 1 else 0) +
        ∑ j ∈ (range T).filter (fun j => σ j = i), a j) = L.sum := by
      rw [sum_congr rfl fun i hi => hcnt i (mem_range.1 hi), ← hlen, sum_getD]
    rw [sum_add_distrib, e2] at e3
    omega
  refine engine_real_gen (n + 1) T J P a v cnt (fig24C n k) (I.image (f24v n k)) F (k + 2)
    (n - 2 * k - 2) _ _ hT hpre hsw hpost hev ⟨hsumT.symm, by omega⟩ hPv
    (fun i hi => f24v_mem n k hk2 hk _ (hσ i hi)) ?_ ?_ (hmap I hIT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : (I.val.map fun j => L.getD j 0).sum + ((range (2 * k) \ I).val.map fun j => L.getD j 0).sum
        = L.sum := by
      change ∑ j ∈ I, L.getD j 0 + ∑ j ∈ range (2 * k) \ I, L.getD j 0 = _
      rw [add_comm, sum_sdiff hIT, ← hlen, sum_getD]
    have h2 : Multiset.card (I.val.map fun j => L.getD j 0) +
        Multiset.card ((range (2 * k) \ I).val.map fun j => L.getD j 0) = 2 * k := by
      simp only [Multiset.card_map, Finset.card_val]
      rw [card_sdiff_of_subset hIT, card_range]
      have := card_le_card hIT; rw [card_range] at this; omega
    omega
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    exact f24v_mem n k hk2 hk j (mem_range.1 (hIT hj))
  · have : fig24C n k \ I.image (f24v n k) = (range (2 * k) \ I).image (f24v n k) := by
      rw [hCeq, image_sdiff_of_injOn (hinjI _ subset_rfl) hIT]
    rw [this]; exact hmap _ sdiff_subset
  · intro c hc
    simp only [fig24C, mem_union, mem_Icc] at hc; omega
  · intro y h1 h2
    simp only [fig24C, mem_union, mem_Icc]; omega
  · intro c hc y hy
    simp only [F] at hy
    split_ifs at hy
    · simp only [mem_singleton] at hy; subst hy
      simp only [fig24C, mem_union, mem_Icc]; omega
    · simp only [mem_singleton] at hy; subst hy
      simp only [fig24C, mem_union, mem_Icc]; omega
    · simp at hy
  · intro c _ c' _ hne
    simp only [F]; split_ifs <;> first | omega | simp <;> omega
  · intro c hc
    have hi := inv24_lt n k hk2 hk c hc
    have := hcnt _ hi
    simp only [cnt, F]
    rw [← this]
    congr 1
    · have hb := f24v_inv24 n k hk2 hk c hc
      by_cases h1 : c = k + 1
      · subst h1; rw [if_pos rfl, card_singleton, if_pos]; left
        unfold inv24; rw [if_neg (by omega), if_pos rfl]
      · rw [if_neg h1]
        by_cases h2 : c = n - k + 1
        · subst h2; rw [if_pos rfl, card_singleton, if_pos]; right
          unfold inv24; rw [if_neg (by omega), if_neg (by omega)]; omega
        · rw [if_neg h2, card_empty, if_neg]
          rintro (h | h)
          · apply h1; rw [← hb, h]; unfold f24v; rw [if_pos rfl]
          · apply h2; rw [← hb, h]; unfold f24v stdv; rw [if_neg (by omega), if_neg (by omega)]; omega
    · refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_range, hvdef]
      constructor <;> rintro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩
      · rw [h, f24v_inv24 n k hk2 hk c hc]
      · rw [← h, inv24_f24v n k hk2 hk _ (hσ j hj)]
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
    have hjr := mem_Icc.1 (hI hj)
    refine mem_image.2 ⟨_, hIp j hj, ?_⟩
    exact f24v_pair n k hk2 hk j hjr.1 hjr.2
  · intro δ d1 d2
    rcases fig24_start n k (by omega) hk δ d1 d2 with h | ⟨c, hc, hd⟩ | h | h | ⟨x, hx, hd⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨c, ?_, hd⟩)
      simpa [fig24C] using hc
    · exact Or.inr (Or.inr (Or.inl ⟨k + 1, hk1C, n, by simp [F], h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨n - k + 1, hnkC, n - k, by simp only [F]; rw [if_neg (by omega)]; simp, h⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨x, ?_, ?_⟩))
      · simp only [mem_Ico] at hx ⊢; omega
      · have : v 0 = 1 := by
          simp only [hvdef, hσ0, f24v, stdv]; split_ifs <;> omega
        rw [this]; exact hd
end D5

namespace D5
open Finset D4
theorem segI_shift (flag : Bool) : ∀ (segs : List (Bool × List ℕ)) (off : ℕ),
    segI flag (off + 1) segs = (segI flag off segs).image (· + 1) := by
  intro segs
  induction segs with
  | nil => intro off; simp [segI]
  | cons s rest ih =>
    intro off
    simp only [segI]
    rw [show off + 1 + s.2.length = off + s.2.length + 1 by omega, ih, image_union]
    congr 1
    split_ifs
    · ext j; simp only [mem_Ico, mem_image]
      constructor
      · intro h; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    · simp
theorem segI_pair1 (segs : List (Bool × List ℕ))
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0) :
    ∀ j ∈ segI true 1 segs, (if j % 2 = 1 then j + 1 else j - 1) ∈ segI true 1 segs := by
  intro j hj
  have e := segI_shift true segs 0
  simp only [zero_add] at e
  rw [e] at hj ⊢
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
  have hp := segI_pair segs 0 rfl hfl hdl i hi
  refine mem_image.2 ⟨_, hp, ?_⟩
  have : 1 ≤ i ∨ i % 2 = 0 := by omega
  split_ifs <;> omega
theorem seg_recipe24_real (X Y : Multiset ℕ) (o0 : ℕ) (segs : List (Bool × List ℕ))
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : o0 ::ₘ (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 0)
    (K : List ℕ)
    (hk2 : 2 ≤ (Multiset.card X + Multiset.card Y) / 2)
    (hk : 2 * ((Multiset.card X + Multiset.card Y) / 2) + 2 ≤ Multiset.card X + Multiset.card Y + X.sum + Y.sum)
    (hR : Recipe24 (Multiset.card X + Multiset.card Y + X.sum + Y.sum)
      ((Multiset.card X + Multiset.card Y) / 2) K)
    (hK : ∀ i < 2 * ((Multiset.card X + Multiset.card Y) / 2),
      (if i = 2 * ((Multiset.card X + Multiset.card Y) / 2) - 1 ∨
          i = 2 * ((Multiset.card X + Multiset.card Y) / 2) - 3 then 1 else 0) + K.getD i 0 =
        (o0 :: segL segs).getD i 0)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  classical
  have hc := segL_coe segs
  rw [hM] at hc
  set k := (Multiset.card X + Multiset.card Y) / 2
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum
  have hY' : Y = o0 ::ₘ (↑(segU segs) : Multiset ℕ) := hU.symm
  have hcard : (segL segs).length = Multiset.card X + (segU segs).length := by
    have := congrArg Multiset.card hc; simpa using this
  have hYc : Multiset.card Y = 1 + (segU segs).length := by rw [hY']; simp; omega
  have hsL : (segL segs).sum = X.sum + (segU segs).sum := by
    have := congrArg Multiset.sum hc; simpa using this
  have hYs : Y.sum = o0 + (segU segs).sum := by rw [hY']; simp
  have hlen : (o0 :: segL segs).length = 2 * k := by simp only [List.length_cons]; omega
  have hsum : n - 2 * k = (o0 :: segL segs).sum := by simp only [List.sum_cons]; omega
  have hun := segI_union segs 1
  have hdj := segI_disj segs 1
  have hLl : (segL segs).length + 1 = 2 * k := by simp only [List.length_cons] at hlen; omega
  have hIsub : segI true 1 segs ⊆ Icc 1 (2 * k - 2) := by
    intro j hj
    have h1 := segI_lt segs 1 hlast j hj
    have h2 : j ∈ Ico 1 (1 + (segL segs).length) := by rw [← hun]; exact mem_union_left _ hj
    simp only [mem_Ico] at h2
    exact mem_Icc.2 ⟨h2.1, by omega⟩
  have hcomp : range (2 * k) \ segI true 1 segs = insert 0 (segI false 1 segs) := by
    ext i; simp only [mem_sdiff, mem_range, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        have : i ∈ Ico 1 (1 + (segL segs).length) := mem_Ico.2 ⟨by omega, by omega⟩
        rw [← hun] at this
        rcases mem_union.1 this with h | h
        · exact absurd h h2
        · exact h
    · rintro (rfl | h)
      · refine ⟨by omega, fun h' => ?_⟩
        have := (mem_Icc.1 (hIsub h')).1; omega
      · have h3 : i ∈ Ico 1 (1 + (segL segs).length) := by rw [← hun]; exact mem_union_right _ h
        simp only [mem_Ico] at h3
        exact ⟨by omega, fun h' => disjoint_left.1 hdj h' h⟩
  have h0n : (0 : ℕ) ∉ segI false 1 segs := by
    intro h
    have h3 : (0 : ℕ) ∈ Ico 1 (1 + (segL segs).length) := by rw [← hun]; exact mem_union_right _ h
    simp at h3
  have hM' := segI_map true segs [o0]
  have hU' := segI_map false segs [o0]
  simp only [List.length_singleton, List.singleton_append, if_true, Bool.false_eq_true,
    if_false] at hM' hU'
  have hYm : ((range (2 * k) \ segI true 1 segs).val.map fun j => (o0 :: segL segs).getD j 0) = Y := by
    rw [hcomp, Finset.insert_val_of_notMem h0n, Multiset.map_cons, hU', hY']
    simp
  rw [← hM, ← hYm, ← hM']
  exact recipe24_real n k K (o0 :: segL segs) _ hk2 hk hlen hsum hR hK hIsub
    (segI_pair1 segs hfl hdl)
end D5

namespace D5
open Finset D4
private def t24σ (M j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ 8 * M then 1 + 4 * ((j - 1) / 8) + (j - 1) % 4 else j - 4 * M
private def t24P (n M j : ℕ) : ℕ :=
  if j = 0 then n + 1 else stdv (n - 1) (t24σ M (j - 1)) + stdv (n - 1) (t24σ M j)
theorem t24P_val (n k M j : ℕ) (hk : 2 * k + 2 ≤ n) (hm : 4 * M + 4 ≤ 2 * k) (h1 : 1 ≤ j)
    (hj : j ≤ 2 * k - 2 + 4 * M) :
    t24P n M j = if j ≤ 8 * M then
        n + (if (j - 1) % 8 % 2 = 1 then 1 else if (j - 1) % 8 = 4 then 2 else 0)
      else if (j - 4 * M) % 2 = 1 then n else n + 1 := by
  unfold t24P t24σ stdv
  rw [if_neg (by omega), if_neg (by omega : ¬ j = 0)]
  split_ifs <;> omega
theorem t24P_step (n k M j : ℕ) (hk : 2 * k + 2 ≤ n) (hm : 4 * M + 4 ≤ 2 * k)
    (hj : j + 1 ≤ 2 * k - 2 + 4 * M) :
    Nat.dist (t24P n M j) (t24P n M (j + 1)) = 1 ∧ (t24P n M j + t24P n M (j + 1)) % 2 = 1 := by
  have h1 := t24P_val n k M (j + 1) hk hm (by omega) hj
  by_cases h0 : j = 0
  · have e : t24P n M j = n + 1 := by subst h0; simp [t24P]
    rw [e, h1]; unfold Nat.dist; split_ifs <;> omega
  rw [t24P_val n k M j hk hm (by omega) (by omega), h1]
  unfold Nat.dist; split_ifs <;> omega
set_option maxHeartbeats 1600000 in
theorem t24_recipe (n k M : ℕ) (K : List ℕ) (hk : 2 * k + 2 ≤ n) (hm : 4 * M + 4 ≤ 2 * k)
    (h0 : K.getD 0 0 % 2 = 1)
    (hE : ∀ i, 1 ≤ i → i ≤ 4 * M → K.getD i 0 % 2 = 0 ∧ 2 ≤ K.getD i 0)
    (hO : ∀ i, 4 * M + 1 ≤ i → i ≤ 2 * k - 3 → K.getD i 0 % 2 = 1)
    (hL : K.getD (2 * k - 2) 0 % 2 = 0) (hZ : K.getD (2 * k - 1) 0 = 0) :
    Recipe24 n k K := by
  classical
  set T := 2 * k - 1 + 4 * M with hTd
  let a : ℕ → ℕ := fun j =>
    if j = 0 then K.getD 0 0 else if j ≤ 8 * M then
      (if (j - 1) % 8 < 4 then 1 else K.getD (t24σ M j) 0 - 1) else K.getD (t24σ M j) 0
  have hσlt : ∀ j < T, t24σ M j ≤ 2 * k - 2 := by
    intro j hj; unfold t24σ; split_ifs <;> omega
  have hf : ∀ p, p ≤ 2 * k - 2 → f24v n k p = stdv (n - 1) p := by
    intro p hp; unfold f24v; rw [if_neg (by omega)]
  refine ⟨T - 1, T, t24σ M, a, t24P n M, by omega, ?_, fun h => by omega, fun j h1 h2 => by omega,
    ?_, by simp [t24P], ?_, fun j hj => by have := hσlt j hj; omega, by simp [t24σ], ?_⟩
  · intro j hjJ hjT
    obtain ⟨hd, hp⟩ := t24P_step n k M j hk hm (by omega)
    rw [hd]
    have ha : a j % 2 = 1 := by
      simp only [a]
      split_ifs with h1 h2 h3
      · exact h0
      · rfl
      · have := hE (t24σ M j) (by unfold t24σ; rw [if_neg h1, if_pos h2]; omega)
          (by unfold t24σ; rw [if_neg h1, if_pos h2]; omega)
        omega
      · exact hO _ (by unfold t24σ; rw [if_neg h1, if_neg h2]; omega)
          (by unfold t24σ; rw [if_neg h1, if_neg h2]; omega)
    constructor <;> omega
  · intro j h1 h2
    obtain rfl : j = T - 1 := by omega
    simp only [a]
    rw [if_neg (by omega), if_neg (by omega)]
    have : t24σ M (T - 1) = 2 * k - 2 := by unfold t24σ; rw [if_neg (by omega), if_neg (by omega)]; omega
    rw [this]; exact hL
  · intro j hj
    unfold t24P
    rw [if_neg (by omega), Nat.add_sub_cancel, hf _ (hσlt j (by omega)), hf _ (hσlt (j + 1) hj)]
  · intro i hi
    have cls : ∀ j < T, t24σ M j = i →
        (i = 0 ∧ j = 0) ∨
        (1 ≤ i ∧ i ≤ 4 * M ∧ (j = 1 + 8 * ((i - 1) / 4) + (i - 1) % 4 ∨
          j = 1 + 8 * ((i - 1) / 4) + (i - 1) % 4 + 4)) ∨
        (4 * M + 1 ≤ i ∧ i ≤ 2 * k - 2 ∧ j = i + 4 * M) := by
      intro j hj h
      unfold t24σ at h
      split_ifs at h <;> omega
    have hsum0 : (∀ j < T, t24σ M j ≠ i) →
        ∑ j ∈ (range T).filter (fun j => t24σ M j = i), a j = 0 := by
      intro hn
      rw [sum_eq_zero]; intro j hj; simp only [mem_filter, mem_range] at hj; exact absurd hj.2 (hn j hj.1)
    have hsum1 : ∀ j1, j1 < T → t24σ M j1 = i → (∀ j < T, t24σ M j = i → j = j1) →
        ∑ j ∈ (range T).filter (fun j => t24σ M j = i), a j = a j1 := by
      intro j1 h1 e1 hu
      have : (range T).filter (fun j => t24σ M j = i) = {j1} := by
        ext j; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; exact hu j hj h
        · rintro rfl; exact ⟨h1, e1⟩
      rw [this, sum_singleton]
    by_cases hi0 : i = 0
    · subst hi0
      rw [hsum1 0 (by omega) (by simp [t24σ]) (fun j hj h => by rcases cls j hj h with h' | h' | h' <;> omega)]
      simp [a]
    by_cases hiz : i = 2 * k - 1
    · rw [hsum0 (fun j hj h => by rcases cls j hj h with h' | h' | h' <;> omega), hiz, hZ]
    by_cases hid : i ≤ 4 * M
    · set j1 := 1 + 8 * ((i - 1) / 4) + (i - 1) % 4
      have e1 : t24σ M j1 = i := by unfold t24σ; rw [if_neg (by omega), if_pos (by omega)]; omega
      have e2 : t24σ M (j1 + 4) = i := by unfold t24σ; rw [if_neg (by omega), if_pos (by omega)]; omega
      have : (range T).filter (fun j => t24σ M j = i) = {j1, j1 + 4} := by
        ext j; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hj, h⟩; rcases cls j hj h with h' | h' | h' <;> omega
        · rintro (rfl | rfl)
          · exact ⟨by omega, e1⟩
          · exact ⟨by omega, e2⟩
      rw [this, sum_pair (by omega)]
      have a1 : a j1 = 1 := by simp only [a]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      have a2 : a (j1 + 4) = K.getD i 0 - 1 := by
        simp only [a]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), e2]
      have := hE i (by omega) hid
      rw [a1, a2]; omega
    · have e1 : t24σ M (i + 4 * M) = i := by unfold t24σ; rw [if_neg (by omega), if_neg (by omega)]; omega
      rw [hsum1 (i + 4 * M) (by omega) e1 (fun j hj h => by rcases cls j hj h with h' | h' | h' <;> omega)]
      simp only [a]; rw [if_neg (by omega), if_neg (by omega), e1]
end D5

namespace D5
open Finset D4
theorem t24_list (n k M : ℕ) (o0 e1 e2 : ℕ) (Ld Lr : List ℕ) (hk : 2 * k + 2 ≤ n)
    (hm : 4 * M + 4 ≤ 2 * k) (hLd : Ld.length = 4 * M) (hLr : Lr.length = 2 * k - 4 - 4 * M)
    (ho : o0 % 2 = 1) (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x) (hr : ∀ x ∈ Lr, x % 2 = 1)
    (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) (he2 : e2 % 2 = 0) :
    Recipe24 n k (o0 :: (Ld ++ Lr ++ [e1 - 1, e2, 0])) := by
  have g : ∀ i, (Ld ++ Lr ++ [e1 - 1, e2, 0]).getD i 0 = _ := fun i => getD_app3 Ld Lr _ i
  refine t24_recipe n k M _ hk hm (by simpa using ho) ?_ ?_ ?_ ?_
  · intro i h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [List.getD_cons_succ, g, if_pos (by omega)]
    exact hd _ (getD_mem_of_lt (by omega))
  · intro i h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [List.getD_cons_succ, g, if_neg (by omega)]
    by_cases h : j < Ld.length + Lr.length
    · rw [if_pos h]; exact hr _ (getD_mem_of_lt (by omega))
    · rw [if_neg h, show j - Ld.length - Lr.length = 0 by omega]; simp; omega
  · rw [show 2 * k - 2 = (2 * k - 3) + 1 by omega, List.getD_cons_succ, g, if_neg (by omega),
      if_neg (by omega), show 2 * k - 3 - Ld.length - Lr.length = 1 by omega]
    simpa using he2
  · rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, List.getD_cons_succ, g, if_neg (by omega),
      if_neg (by omega), show 2 * k - 2 - Ld.length - Lr.length = 2 by omega]
    simp
theorem real_24 (M l : ℕ) (o0 e1 e2 : ℕ) (Ld Lr : List ℕ) (hLd : Ld.length = 4 * M)
    (hLr : Lr.length = 2 * l) (ho : o0 % 2 = 1) (hd : ∀ x ∈ Ld, x % 2 = 0 ∧ 2 ≤ x)
    (hr : ∀ x ∈ Lr, x % 2 = 1) (he1 : e1 % 2 = 0 ∧ 2 ≤ e1) (he2 : e2 % 2 = 0 ∧ 2 ≤ e2) :
    Real ((Ld ++ [e1, e2] : List ℕ) : Multiset ℕ) (o0 ::ₘ ((Lr ++ [1] : List ℕ) : Multiset ℕ)) := by
  set segs : List (Bool × List ℕ) := [(true, Ld), (false, Lr), (true, [e1, e2]), (false, [1])]
  have hL : segL segs = Ld ++ Lr ++ [e1, e2, 1] := by simp [segs, segL]
  have hM : (↑(segM segs) : Multiset ℕ) = ((Ld ++ [e1, e2] : List ℕ) : Multiset ℕ) := by
    simp [segs, segM]
  have hU : o0 ::ₘ (↑(segU segs) : Multiset ℕ) = o0 ::ₘ ((Lr ++ [1] : List ℕ) : Multiset ℕ) := by
    simp [segs, segU]
  set X : Multiset ℕ := ((Ld ++ [e1, e2] : List ℕ) : Multiset ℕ)
  set Y : Multiset ℕ := o0 ::ₘ ((Lr ++ [1] : List ℕ) : Multiset ℕ)
  have hcX : Multiset.card X = 4 * M + 2 := by simp [X]; omega
  have hcY : Multiset.card Y = 2 * l + 2 := by simp [Y]; omega
  have hsX : 4 ≤ X.sum := by
    simp only [X, Multiset.sum_coe, List.sum_append, List.sum_cons, List.sum_nil]; omega
  set k := (Multiset.card X + Multiset.card Y) / 2 with hkd
  set n := Multiset.card X + Multiset.card Y + X.sum + Y.sum with hnd
  have hk : k = 2 * M + l + 2 := by omega
  have hkn : 2 * k + 2 ≤ n := by omega
  refine seg_recipe24_real X Y o0 segs hM hU (by omega) (o0 :: (Ld ++ Lr ++ [e1 - 1, e2, 0]))
    (by omega) hkn ?_ ?_ ?_ ?_ (by simp [segs])
  · try rw [← hkd]
    try rw [← hnd]
    exact t24_list n k M o0 e1 e2 Ld Lr hkn (by omega) hLd (by omega) ho hd hr he1 he2.1
  · intro i hi
    try rw [← hkd] at hi ⊢
    rw [hL]
    by_cases h0 : i = 0
    · subst h0; simp; omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [List.getD_cons_succ, List.getD_cons_succ, getD_app3, getD_app3]
    split_ifs <;> first | omega | (simp; done) | skip
    all_goals
      have hj : j - Ld.length - Lr.length < 3 := by omega
      interval_cases h : j - Ld.length - Lr.length <;> simp at * <;> omega
  · intro s hs h
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at h ⊢ <;>
      first | omega | exact absurd h (by decide)
  · intro s hs
    simp only [segs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] <;> omega
end D5

namespace D5
open Finset D4
private def k621 : ℕ → Finset ℕ := fun c =>
  if c = 2 then {18, 20} else if c = 3 then {9, 11} else if c = 4 then {14, 15}
  else if c = 12 then {7, 13} else if c = 17 then {8, 10} else if c = 19 then {5, 6}
  else if c = 1 then {16} else ∅
theorem real_621 : Real (([2, 2, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) (([1] : List ℕ) : Multiset ℕ) := by
  refine ⟨21, {1, 2, 3, 4, 12, 17, 19}, {2, 3, 4, 12, 17, 19}, fun c => if c = 1 then 1 else 2, k621,
    by simp, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro δ h1 h2
  interval_cases δ <;> decide
end D5

namespace D5
open Finset D4
theorem ms_list (s : Multiset ℕ) : ∃ l : List ℕ, (l : Multiset ℕ) = s := Quot.exists_rep s
theorem ms_split (s : Multiset ℕ) (a b : ℕ) (h : Multiset.card s = a + b) :
    ∃ l1 l2 : List ℕ, l1.length = a ∧ l2.length = b ∧ s = ↑l1 + ↑l2 := by
  obtain ⟨l, rfl⟩ := ms_list s
  simp only [Multiset.coe_card] at h
  refine ⟨l.take a, l.drop a, by simp; omega, by simp; omega, ?_⟩
  rw [Multiset.coe_add, List.take_append_drop]
theorem list1 (l : List ℕ) (h : l.length = 1) : ∃ a, l = [a] := by
  match l, h with | [a], _ => exact ⟨a, rfl⟩
theorem list2 (l : List ℕ) (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with | [a, b], _ => exact ⟨a, b, rfl⟩
theorem list3 (l : List ℕ) (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
theorem list5 (l : List ℕ) (h : l.length = 5) : ∃ a b c d e, l = [a, b, c, d, e] := by
  match l, h with | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
theorem list6 (l : List ℕ) (h : l.length = 6) : ∃ a b c d e f, l = [a, b, c, d, e, f] := by
  match l, h with | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
theorem ms_cons {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : ∃ t, s = a ::ₘ t :=
  Multiset.exists_cons_of_mem h
theorem real_of_eq {X Y X' Y' : Multiset ℕ} (h : Real X Y) (hX : X = X') (hY : Y = Y') : Real X' Y' := by
  subst hX; subst hY; exact h
theorem odd_side (Y : Multiset ℕ) (l : ℕ) (hc : Multiset.card Y = 2 * l + 1) :
    ∃ (Lr : List ℕ) (o : ℕ), Lr.length = 2 * l ∧ Y = ((Lr ++ [o] : List ℕ) : Multiset ℕ) := by
  obtain ⟨l1, l2, h1, h2, rfl⟩ := ms_split Y (2 * l) 1 hc
  obtain ⟨o, rfl⟩ := list1 l2 h2
  exact ⟨l1, o, h1, by rw [Multiset.coe_add]⟩
set_option maxHeartbeats 1600000 in
theorem realA_even (X Y : Multiset ℕ) (M l big : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ Y, y % 2 = 1) (hb : big ∈ X) (hb4 : 4 ≤ big)
    (hcX : Multiset.card X = 4 * M + 6) (hcY : Multiset.card Y = 2 * l + 1) (hM : 1 ≤ M ∨ l ≤ 1) :
    Real X Y := by
  obtain ⟨X', rfl⟩ := ms_cons hb
  obtain ⟨Lr, o, hLr, rfl⟩ := odd_side Y l hcY
  have hr : ∀ x ∈ Lr, x % 2 = 1 := fun x hx => hY x (by simp [hx])
  have ho : o % 2 = 1 := hY o (by simp)
  have hcX' : Multiset.card X' = 4 * M + 5 := by rw [Multiset.card_cons] at hcX; omega
  have hX' : ∀ x ∈ X', x % 2 = 0 ∧ 2 ≤ x := fun x hx => hX x (Multiset.mem_cons_of_mem hx)
  have hbig := hX big (Multiset.mem_cons_self _ _)
  by_cases hM1 : 1 ≤ M
  ·
    obtain ⟨l1, r1, h1, hr1, rfl⟩ := ms_split X' 2 (4 * M + 3) (by omega)
    obtain ⟨l2, l3, h2, h3, hr1e⟩ := ms_split (↑r1 : Multiset ℕ) (4 * M - 3) 6 (by simp; omega)
    obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := list6 l3 h3
    have hm : ∀ x, x ∈ l1 ∨ x ∈ l2 ∨ x ∈ [t0, t1, t2, t3, t4, t5] → x % 2 = 0 ∧ 2 ≤ x := by
      intro x hx; apply hX'; rw [Multiset.mem_add, hr1e, Multiset.mem_add]
      rcases hx with hx | hx | hx
      · exact Or.inl (by simpa using hx)
      · exact Or.inr (Or.inl (by simpa using hx))
      · exact Or.inr (Or.inr (by simpa using hx))
    have := real_A19 M l (l1 ++ [big] ++ l2) Lr t0 t1 t2 t3 t4 t5 o (by simp; omega) hLr
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hm x (Or.inl hx)
        · exact hbig
        · exact hm x (Or.inr (Or.inl hx)))
      hr (fun x hx => hm x (Or.inr (Or.inr hx))) ho
      (by rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
          obtain ⟨a, b, rfl⟩ := list2 l1 h1; simp; omega)
    refine real_of_eq this ?_ rfl
    rw [hr1e, Multiset.coe_add, Multiset.coe_add, Multiset.cons_coe]
    refine Multiset.coe_eq_coe.2 ?_
    rw [List.append_assoc, List.append_assoc, List.singleton_append]
    exact List.perm_middle
  ·
    have hM0 : M = 0 := by omega
    have hl1' : l ≤ 1 := by omega
    subst hM0
    obtain ⟨u0, u1, u2, u3, u4, rfl⟩ : ∃ u0 u1 u2 u3 u4 : ℕ,
        X' = (([u0, u1, u2, u3, u4] : List ℕ) : Multiset ℕ) := by
      obtain ⟨l5, rfl⟩ := ms_list X'
      obtain ⟨a, b, c, d, e, rfl⟩ := list5 l5 (by simpa using hcX')
      exact ⟨a, b, c, d, e, rfl⟩
    have hu : ∀ x ∈ [u0, u1, u2, u3, u4], x % 2 = 0 ∧ 2 ≤ x := fun x hx => hX' x (by simpa using hx)
    have hu' := fun x (hx : x ∈ [u0, u1, u2, u3, u4]) => hu x hx
    by_cases hl : l = 0
    · subst hl
      have hL0 : Lr = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hL0
      have := real_A19 0 0 [] [] u0 u1 big u2 u3 u4 o rfl rfl (by simp) (by simp)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hu' _ (by simp)
          · exact hu' _ (by simp)
          · exact hbig
          · exact hu' _ (by simp)
          · exact hu' _ (by simp)
          · exact hu' _ (by simp)) ho (by simp; omega)
      refine real_of_eq this ?_ rfl
      simp only [List.nil_append, ← Multiset.cons_coe]
      rw [Multiset.cons_swap u1 big, Multiset.cons_swap u0 big]
    · have hl1 : l = 1 := by omega
      subst hl1
      have := real_A19 0 1 [] Lr big u0 u1 u2 u3 u4 o rfl hLr (by simp) hr
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hbig
          all_goals exact hu' _ (by simp)) ho
        (by obtain ⟨a, b, rfl⟩ := list2 Lr (by omega); simp; omega)
      refine real_of_eq this ?_ rfl
      simp
end D5

namespace D5
open Finset D4
theorem cert_of_eq {X Y X' Y' : Multiset ℕ} {Q : ℕ → ℕ → ℕ → Prop} (h : CertP X Y Q) (hX : X = X')
    (hY : Y = Y') : CertP X' Y' Q := by
  subst hX; subst hY; exact h
theorem realA_odd (X Y : Multiset ℕ) (l big : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ Y, y % 2 = 1) (hb : big ∈ Y) (hb3 : 3 ≤ big)
    (hcX : Multiset.card X = 6) (hcY : Multiset.card Y = 2 * l + 1) (hl : 2 ≤ l) : Real X Y := by
  obtain ⟨Y', rfl⟩ := ms_cons hb
  have hcY' : Multiset.card Y' = 2 + ((2 * l - 3) + 1) := by rw [Multiset.card_cons] at hcY; omega
  obtain ⟨l1, r1, h1, hr1, rfl⟩ := ms_split Y' 2 _ hcY'
  obtain ⟨l2, l3, h2, h3, hr1e⟩ := ms_split (↑r1 : Multiset ℕ) (2 * l - 3) 1 (by simp; omega)
  obtain ⟨o, rfl⟩ := list1 l3 h3
  obtain ⟨lx, rfl⟩ := ms_list X
  obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := list6 lx (by simpa using hcX)
  have hoY : ∀ x, x ∈ l1 ∨ x ∈ l2 ∨ x = o → x % 2 = 1 := by
    intro x hx; apply hY; rw [Multiset.mem_cons, Multiset.mem_add, hr1e, Multiset.mem_add]
    rcases hx with hx | hx | rfl
    · exact Or.inr (Or.inl (by simpa using hx))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hx)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  have hbig := hY big (Multiset.mem_cons_self _ _)
  have := real_A19 0 l [] (l1 ++ [big] ++ l2) t0 t1 t2 t3 t4 t5 o rfl (by simp; omega) (by simp)
    (fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact hoY x (Or.inl hx)
      · exact hbig
      · exact hoY x (Or.inr (Or.inl hx)))
    (fun x hx => hX x (by simpa using hx)) (hoY o (Or.inr (Or.inr rfl)))
    (by obtain ⟨a, b, rfl⟩ := list2 l1 h1; simp; omega)
  refine real_of_eq this (by simp) ?_
  rw [hr1e]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append]
  abel
set_option maxHeartbeats 1600000 in
theorem realB_ms (X Y : Multiset ℕ) (M l : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ Y, y % 2 = 1) (h2 : 2 ∈ X)
    (hcX : Multiset.card X = 4 * M + 10) (hcY : Multiset.card Y = 2 * l + 1) : Real X Y := by
  obtain ⟨X', rfl⟩ := ms_cons h2
  obtain ⟨Lr, o, hLr, rfl⟩ := odd_side Y l hcY
  have hcX' : Multiset.card X' = 3 + (4 * M + 6) := by rw [Multiset.card_cons] at hcX; omega
  obtain ⟨l1, r1, h1, hr1, rfl⟩ := ms_split X' 3 _ hcX'
  obtain ⟨l2, l3, h2', h3, hr1e⟩ := ms_split (↑r1 : Multiset ℕ) (4 * M) 6 (by simp; omega)
  obtain ⟨x0, x1, x3, rfl⟩ := list3 l1 h1
  obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := list6 l3 h3
  have hm : ∀ x, x ∈ [x0, x1, x3] ∨ x ∈ l2 ∨ x ∈ [t0, t1, t2, t3, t4, t5] → x % 2 = 0 ∧ 2 ≤ x := by
    intro x hx; apply hX; rw [Multiset.mem_cons, Multiset.mem_add, hr1e, Multiset.mem_add]
    rcases hx with hx | hx | hx
    · exact Or.inr (Or.inl (by simpa using hx))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hx)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using hx)))
  have := real_B19 M l x0 x1 x3 l2 Lr t0 t1 t2 t3 t4 t5 (o) h2' hLr
    (fun x hx => hm x (Or.inl hx)) (fun x hx => hm x (Or.inr (Or.inl hx)))
    (fun x hx => hY x (by simp [hx])) (fun x hx => hm x (Or.inr (Or.inr hx))) (hY o (by simp))
  refine real_of_eq this ?_ rfl
  rw [hr1e]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero, List.append_assoc, List.cons_append, List.singleton_append]
  abel
set_option maxHeartbeats 1600000 in
theorem realC_ms (X Y : Multiset ℕ) (l c d : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ c ::ₘ d ::ₘ Y, y % 2 = 1) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hcX : Multiset.card X = 2) (hcY : Multiset.card Y = 2 * l + 5) : Real X (c ::ₘ d ::ₘ Y) := by
  obtain ⟨l1, r1, h1, hr1, rfl⟩ := ms_split Y 2 (2 * l + 3) (by omega)
  obtain ⟨l2, l3, h2, h3, hr1e⟩ := ms_split (↑r1 : Multiset ℕ) (2 * l) 3 (by simp; omega)
  obtain ⟨a, b, rfl⟩ := list2 l1 h1
  obtain ⟨o2, o1, o0, rfl⟩ := list3 l3 h3
  obtain ⟨lx, rfl⟩ := ms_list X
  obtain ⟨e1, e2, rfl⟩ := list2 lx (by simpa using hcX)
  have hm : ∀ x, x ∈ [a, b] ∨ x ∈ l2 ∨ x ∈ [o2, o1, o0] → x % 2 = 1 := by
    intro x hx; apply hY
    rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_add, hr1e, Multiset.mem_add]
    rcases hx with hx | hx | hx
    · exact Or.inr (Or.inr (Or.inl (by simpa using hx)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hx))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa using hx))))
  have hcm := hY c (by simp)
  have hdm := hY d (by simp)
  have := real_C19 l a b c d e1 e2 o2 o1 o0 l2 h2 (fun x hx => hm x (Or.inr (Or.inl hx)))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hm _ (Or.inl (by simp))
      · exact hm _ (Or.inl (by simp))
      · exact hcm
      · exact hdm
      all_goals exact hm _ (Or.inr (Or.inr (by simp))))
    hc hd (fun x hx => hX x (by simpa using hx))
  refine real_of_eq this rfl ?_
  rw [hr1e]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  abel
end D5

namespace D5
open Finset D4
theorem ms_eq2 {X : Multiset ℕ} (h : Multiset.card X = 2) : ∃ a b, X = (([a, b] : List ℕ) : Multiset ℕ) := by
  obtain ⟨l, rfl⟩ := ms_list X
  obtain ⟨a, b, rfl⟩ := list2 l (by simpa using h)
  exact ⟨a, b, rfl⟩
theorem ms_eq5 {X : Multiset ℕ} (h : Multiset.card X = 5) :
    ∃ a b c d e, X = (([a, b, c, d, e] : List ℕ) : Multiset ℕ) := by
  obtain ⟨l, rfl⟩ := ms_list X
  obtain ⟨a, b, c, d, e, rfl⟩ := list5 l (by simpa using h)
  exact ⟨a, b, c, d, e, rfl⟩
theorem ms_eq1 {X : Multiset ℕ} (h : Multiset.card X = 1) : ∃ a, X = (([a] : List ℕ) : Multiset ℕ) := by
  obtain ⟨l, rfl⟩ := ms_list X
  obtain ⟨a, rfl⟩ := list1 l (by simpa using h)
  exact ⟨a, rfl⟩
theorem ms_eq3 {X : Multiset ℕ} (h : Multiset.card X = 3) :
    ∃ a b c, X = (([a, b, c] : List ℕ) : Multiset ℕ) := by
  obtain ⟨l, rfl⟩ := ms_list X
  obtain ⟨a, b, c, rfl⟩ := list3 l (by simpa using h)
  exact ⟨a, b, c, rfl⟩
theorem realT1_ms (X Y : Multiset ℕ) (c d : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ c ::ₘ d ::ₘ Y, y % 2 = 1) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hcX : Multiset.card X = 2) (hcY : Multiset.card Y = 1) : Real X (c ::ₘ d ::ₘ Y) := by
  obtain ⟨e0, e1, rfl⟩ := ms_eq2 hcX
  obtain ⟨y, rfl⟩ := ms_eq1 hcY
  have := real_T1 c y e0 e1 d ⟨hY c (by simp), hc⟩ (hY y (by simp)) ⟨hY d (by simp), hd⟩
    (hX e0 (by simp)) (hX e1 (by simp))
  refine real_of_eq this rfl ?_
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero, List.cons_append, List.singleton_append, List.nil_append]
  abel
theorem realT5_ms (X Y : Multiset ℕ) (c d : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ c ::ₘ d ::ₘ Y, y % 2 = 1) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hcX : Multiset.card X = 2) (hcY : Multiset.card Y = 3) : Real X (c ::ₘ d ::ₘ Y) := by
  obtain ⟨e0, e1, rfl⟩ := ms_eq2 hcX
  obtain ⟨y0, y1, y2, rfl⟩ := ms_eq3 hcY
  have := real_T5 e0 e1 c y0 d y1 y2 (hX e0 (by simp)) (hX e1 (by simp)) ⟨hY c (by simp), by omega⟩
    (hY y0 (by simp)) ⟨hY d (by simp), hd⟩ (hY y1 (by simp))
  refine real_of_eq this rfl ?_
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero]
  abel
theorem realD4_ms (X Y : Multiset ℕ) (c : ℕ) (hX : ∀ x ∈ 2 ::ₘ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ c ::ₘ Y, y % 2 = 1) (hc : 3 ≤ c)
    (hcX : Multiset.card X = 5) (hcY : Multiset.card Y = 2) : Real (2 ::ₘ X) (c ::ₘ Y) := by
  obtain ⟨e0, e1, e3, e6, e7, rfl⟩ := ms_eq5 hcX
  obtain ⟨y0, y1, rfl⟩ := ms_eq2 hcY
  have := real_D4 e0 e1 e3 c y0 e6 e7 y1 (hX e0 (by simp)) (hX e1 (by simp)) (hX e3 (by simp))
    ⟨hY c (by simp), hc⟩ (hY y0 (by simp)) (hX e6 (by simp)) (hX e7 (by simp))
  refine real_of_eq this ?_ ?_
  all_goals
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero, List.cons_append, List.singleton_append, List.nil_append]
    try abel
theorem realS2_ms (X : Multiset ℕ) (o : ℕ) (hX : ∀ x ∈ 2 ::ₘ X, x % 2 = 0 ∧ 2 ≤ x) (ho : 3 ≤ o)
    (hcX : Multiset.card X = 5) : Real (2 ::ₘ X) (([o] : List ℕ) : Multiset ℕ) := by
  obtain ⟨e0, e1, e3, e4, e5, rfl⟩ := ms_eq5 hcX
  have := real_S2 e0 e1 e3 e4 e5 o (hX e0 (by simp)) (hX e1 (by simp)) (hX e3 (by simp))
    (hX e4 (by simp)) (hX e5 (by simp)) ho
  refine real_of_eq this ?_ rfl
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero]
  abel
theorem cert_of_real {X Y : Multiset ℕ} (h : Real X Y) : CertP X Y (fun _ _ _ => True) :=
  certP_mono (fun _ _ _ _ => trivial) (real_cert0 h).1
theorem fig20_ms (X : Multiset ℕ) (o : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x) (ho : o % 2 = 1)
    (hcX : Multiset.card X = 2) : CertP {o} X (fun _ la _ => la = 0) := by
  obtain ⟨e0, e1, rfl⟩ := ms_eq2 hcX
  have h0 := hX e0 (by simp)
  exact cert_of_eq (fig20_cert e0 e1 o h0.1 h0.2 ho) rfl rfl
set_option maxHeartbeats 1600000 in
theorem fig24_ms (X Y : Multiset ℕ) (M l : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x)
    (hY : ∀ y ∈ Y, y % 2 = 1) (h1 : 1 ∈ Y)
    (hcX : Multiset.card X = 4 * M + 2) (hcY : Multiset.card Y = 2 * l + 3) :
    CertP X Y (fun _ _ _ => True) := by
  obtain ⟨Y1, rfl⟩ := ms_cons h1
  obtain ⟨t, Y2, rfl⟩ : ∃ t Y2, Y1 = t ::ₘ Y2 := by
    have : 0 < Multiset.card Y1 := by rw [Multiset.card_cons] at hcY; omega
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.1 this
    obtain ⟨Y2, h⟩ := ms_cons ht
    exact ⟨t, Y2, h⟩
  have hcY2 : Multiset.card Y2 = 1 + 2 * l := by simp at hcY; omega
  obtain ⟨l1, Lr, h1', hLr, rfl⟩ := ms_split Y2 1 (2 * l) hcY2
  obtain ⟨o0, rfl⟩ := list1 l1 h1'
  obtain ⟨Ld, l3, hLd, h3, rfl⟩ := ms_split X (4 * M) 2 hcX
  obtain ⟨e1, e2, rfl⟩ := list2 l3 h3
  have hXm : ∀ x, x ∈ Ld ∨ x ∈ [e1, e2] → x % 2 = 0 ∧ 2 ≤ x := by
    intro x hx; apply hX; rcases hx with hx | hx
    · exact Multiset.mem_add.2 (Or.inl (by simpa using hx))
    · exact Multiset.mem_add.2 (Or.inr (by simpa using hx))
  have hR := real_24 M l o0 e1 e2 Ld Lr hLd hLr (hY o0 (by simp)) (fun x hx => hXm x (Or.inl hx))
    (fun x hx => hY x (by simp [hx])) (hXm e1 (Or.inr (by simp))) (hXm e2 (Or.inr (by simp)))
  have hB := certP_branch (real_cert0 hR).2 t
  have hS := certP_swap hB
  refine cert_of_eq hS ?_ ?_
  · simp only [← Multiset.coe_add]
  · simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero]
    abel
end D5

namespace D5
open Finset D4
theorem ms_two_mem (Y : Multiset ℕ) (h : 2 ≤ Multiset.card Y) : ∃ c d Y', Y = c ::ₘ d ::ₘ Y' := by
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card Y)
  obtain ⟨Y1, rfl⟩ := ms_cons hc
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [Multiset.card_cons] at h; omega :
    0 < Multiset.card Y1)
  obtain ⟨Y', rfl⟩ := ms_cons hd
  exact ⟨c, d, Y', rfl⟩
set_option maxHeartbeats 3200000 in
theorem u1_cert (X Y : Multiset ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x) (hY : ∀ y ∈ Y, y % 2 = 1)
    (hcX : Multiset.card X % 4 = 2) (hcY : Multiset.card Y % 2 = 1) :
    CertP X Y (fun _ _ _ => True) := by
  obtain ⟨m, hm⟩ : ∃ m, Multiset.card X = 4 * m + 2 := ⟨Multiset.card X / 4, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, Multiset.card Y = 2 * l + 1 := ⟨Multiset.card Y / 2, by omega⟩
  by_cases h1 : 1 ∈ Y ∧ 1 ≤ l
  · exact fig24_ms X Y m (l - 1) hX hY h1.1 hm (by omega)
  have hall2 : (¬ ∃ x ∈ X, 4 ≤ x) → 2 ∈ X ∧ ∀ x ∈ X, x = 2 := by
    intro hn
    have h2 : ∀ x ∈ X, x = 2 := by
      intro x hx; have := hX x hx; by_contra h; exact hn ⟨x, hx, by omega⟩
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card X)
    exact ⟨h2 x hx ▸ hx, h2⟩
  by_cases hm2 : 2 ≤ m
  · by_cases hb : ∃ x ∈ X, 4 ≤ x
    · obtain ⟨big, hbX, hb4⟩ := hb
      exact cert_of_real (realA_even X Y (m - 1) l big hX hY hbX hb4 (by omega) hl (Or.inl (by omega)))
    · exact cert_of_real (realB_ms X Y (m - 2) l hX hY (hall2 hb).1 (by omega) hl)
  by_cases hl0 : l = 0
  ·
    subst hl0
    obtain ⟨o, rfl⟩ := ms_eq1 (by omega : Multiset.card Y = 1)
    have ho := hY o (by simp)
    by_cases hm0 : m = 0
    · subst hm0
      have h20 := fig20_ms X o hX ho (by omega)
      exact certP_mono (fun _ _ _ _ => trivial) (cert_of_eq (certP_swap h20) rfl (by simp))
    have hm1 : m = 1 := by omega
    subst hm1
    by_cases hb : ∃ x ∈ X, 4 ≤ x
    · obtain ⟨big, hbX, hb4⟩ := hb
      exact cert_of_real (realA_even X _ 0 0 big hX hY hbX hb4 (by omega) (by simp) (Or.inr (by omega)))
    obtain ⟨h2X, h2⟩ := hall2 hb
    obtain ⟨X', rfl⟩ := ms_cons h2X
    by_cases ho3 : 3 ≤ o
    · exact cert_of_real (realS2_ms X' o hX ho3 (by rw [Multiset.card_cons] at hm; omega))
    · have ho1 : o = 1 := by omega
      subst ho1
      have hX6 : 2 ::ₘ X' = (([2, 2, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
        rw [Multiset.eq_replicate.2 ⟨hm, h2⟩]; rfl
      rw [hX6]; exact cert_of_real real_621
  have hY3 : ∀ y ∈ Y, 3 ≤ y := by
    intro y hy
    have := hY y hy
    by_contra h
    have : y = 1 := by omega
    subst this; exact h1 ⟨hy, by omega⟩
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨c, d, Y', rfl⟩ := ms_two_mem Y (by omega)
    have hc := hY3 c (by simp)
    have hd := hY3 d (by simp)
    have hcY' : Multiset.card Y' = 2 * l - 1 := by simp at hl; omega
    by_cases hl1 : l = 1
    · exact cert_of_real (realT1_ms X Y' c d hX hY hc hd (by omega) (by omega))
    by_cases hl2 : l = 2
    · exact cert_of_real (realT5_ms X Y' c d hX hY hc hd (by omega) (by omega))
    · exact cert_of_real (realC_ms X Y' (l - 3) c d hX hY hc hd (by omega) (by omega))
  have hm1 : m = 1 := by omega
  subst hm1
  by_cases hl2 : 2 ≤ l
  · obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card Y)
    exact cert_of_real (realA_odd X Y l c hX hY hc (hY3 c hc) (by omega) hl hl2)
  have hl1 : l = 1 := by omega
  subst hl1
  by_cases hb : ∃ x ∈ X, 4 ≤ x
  · obtain ⟨big, hbX, hb4⟩ := hb
    exact cert_of_real (realA_even X Y 0 1 big hX hY hbX hb4 (by omega) hl (Or.inr (by omega)))
  obtain ⟨h2X, -⟩ := hall2 hb
  obtain ⟨X', rfl⟩ := ms_cons h2X
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card Y)
  obtain ⟨Y', rfl⟩ := ms_cons hc
  exact cert_of_real (realD4_ms X' Y' c hX hY (hY3 c hc) (by rw [Multiset.card_cons] at hm; omega)
    (by rw [Multiset.card_cons] at hl; omega))
theorem u1_zeros (X : Multiset ℕ) (o j : ℕ) (hX : ∀ x ∈ X, x % 2 = 0 ∧ 2 ≤ x) (ho : o % 2 = 1)
    (hcX : Multiset.card X % 4 = 2) :
    CertP ({o} + Multiset.replicate j 0) X (fun _ la _ => la = 0) := by
  refine certP_zeros ?_ j
  obtain ⟨m, hm⟩ : ∃ m, Multiset.card X = 4 * m + 2 := ⟨Multiset.card X / 4, by omega⟩
  have hY : ∀ y ∈ ({o} : Multiset ℕ), y % 2 = 1 := by simp [ho]
  have hR : (m = 0 → CertP {o} X (fun _ la _ => la = 0)) ∧ (1 ≤ m → Real X {o}) := by
    refine ⟨fun h => fig20_ms X o hX ho (by omega), fun h => ?_⟩
    have hall2 : (¬ ∃ x ∈ X, 4 ≤ x) → 2 ∈ X ∧ ∀ x ∈ X, x = 2 := by
      intro hn
      have h2 : ∀ x ∈ X, x = 2 := by
        intro x hx; have := hX x hx; by_contra h; exact hn ⟨x, hx, by omega⟩
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card X)
      exact ⟨h2 x hx ▸ hx, h2⟩
    by_cases hb : ∃ x ∈ X, 4 ≤ x
    · obtain ⟨big, hbX, hb4⟩ := hb
      exact realA_even X {o} (m - 1) 0 big hX hY hbX hb4 (by omega) (by simp) (Or.inr (by omega))
    obtain ⟨h2X, h2⟩ := hall2 hb
    by_cases hm2 : 2 ≤ m
    · exact realB_ms X {o} (m - 2) 0 hX hY h2X (by omega) (by simp)
    have hm1 : m = 1 := by omega
    subst hm1
    obtain ⟨X', rfl⟩ := ms_cons h2X
    by_cases ho3 : 3 ≤ o
    · exact realS2_ms X' o hX ho3 (by rw [Multiset.card_cons] at hm; omega)
    · have ho1 : o = 1 := by omega
      subst ho1
      have hX6 : 2 ::ₘ X' = (([2, 2, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
        rw [Multiset.eq_replicate.2 ⟨hm, h2⟩]; rfl
      rw [hX6]; exact real_621
  by_cases hm0 : m = 0
  · exact hR.1 hm0
  · exact (real_cert0 (hR.2 (by omega))).2
end D5

namespace D5
open Finset D4
theorem seg_real0 (X Y : Multiset ℕ) (segs : List (Bool × List ℕ)) (Lo Le Lz : List ℕ)
    (hM : (↑(segM segs) : Multiset ℕ) = X) (hU : (↑(segU segs) : Multiset ℕ) = Y)
    (hodd : (Multiset.card X + Multiset.card Y) % 2 = 1)
    (hL : segL segs = Lo ++ Le ++ Lz) (ho : ∀ x ∈ Lo, x % 2 = 1) (he : ∀ x ∈ Le, x % 2 = 0 ∧ 2 ≤ x)
    (hz : ∀ x ∈ Lz, x = 0)
    (hfl : ∀ s ∈ segs, s.1 = true → s.2.length % 2 = 0)
    (hdl : ∀ s ∈ segs.dropLast, s.2.length % 2 = 0)
    (hlast : ∀ s ∈ segs.getLast?, s.1 = false ∧ s.2 ≠ []) : Real X Y := by
  have hc := segL_coe segs
  rw [hM, hU] at hc
  set k := (Multiset.card X + Multiset.card Y) / 2
  set n := 2 * k + 1 + X.sum + Y.sum
  have hlen : (segL segs).length = 2 * k + 1 := by
    have := congrArg Multiset.card hc
    simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hsum : n - 2 * k - 1 = (segL segs).sum := by
    have := congrArg Multiset.sum hc
    simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hLl : Lo.length + Le.length + Lz.length = 2 * k + 1 := by
    have := congrArg List.length hL; simp at this; omega
  rw [← hM, ← hU]
  refine seg_std_real n k segs Lo (Le ++ Lz) (by omega) (by rw [hL, List.append_assoc]) hlen hsum ho
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (he x hx).1
      · rw [hz x hx])
    ?_ hfl hdl hlast
  intro j hj hjT
  by_cases hjE : j < Lo.length + Le.length
  · left
    rw [hL, List.append_assoc, List.getD_append_right _ _ _ _ hj, List.getD_append _ _ _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    exact (he _ (List.getElem_mem _)).2
  · right
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [hL, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    exact hz _ (List.getElem_mem _)
theorem std0_gen (Xoo Yoo m1 Xee Yee m2 Xzz Yzz : List ℕ) (y : ℕ) (f1 f2 : Bool) (Lo Le Lz : List ℕ)
    (hL : Xoo ++ Yoo ++ m1 ++ Xee ++ Yee ++ m2 ++ Xzz ++ Yzz ++ [y] = Lo ++ Le ++ Lz)
    (ho : ∀ x ∈ Lo, x % 2 = 1) (he : ∀ x ∈ Le, x % 2 = 0 ∧ 2 ≤ x) (hz : ∀ x ∈ Lz, x = 0)
    (h1 : Xoo.length % 2 = 0) (h2 : Yoo.length % 2 = 0) (h3 : m1.length % 2 = 0)
    (h4 : Xee.length % 2 = 0) (h5 : Yee.length % 2 = 0) (h6 : m2.length % 2 = 0)
    (h7 : Xzz.length % 2 = 0) (h8 : Yzz.length % 2 = 0) :
    Real ↑(Xoo ++ (if f1 then m1 else []) ++ Xee ++ (if f2 then m2 else []) ++ Xzz)
      ↑(Yoo ++ (if f1 then [] else m1) ++ Yee ++ (if f2 then [] else m2) ++ Yzz ++ [y]) := by
  have hM : segM [(true, Xoo), (false, Yoo), (f1, m1), (true, Xee), (false, Yee), (f2, m2),
      (true, Xzz), (false, Yzz), (false, [y])] =
      Xoo ++ (if f1 then m1 else []) ++ Xee ++ (if f2 then m2 else []) ++ Xzz := by
    simp [segM, List.append_assoc]
  have hU : segU [(true, Xoo), (false, Yoo), (f1, m1), (true, Xee), (false, Yee), (f2, m2),
      (true, Xzz), (false, Yzz), (false, [y])] =
      Yoo ++ (if f1 then [] else m1) ++ Yee ++ (if f2 then [] else m2) ++ Yzz ++ [y] := by
    simp [segU, List.append_assoc]
  refine seg_real0 _ _ [(true, Xoo), (false, Yoo), (f1, m1), (true, Xee), (false, Yee), (f2, m2),
      (true, Xzz), (false, Yzz), (false, [y])] Lo Le Lz (by rw [hM]) (by rw [hU]) ?_ ?_ ho he hz ?_ ?_ ?_
  · cases f1 <;> cases f2 <;> simp <;> omega
  · rw [← hL]; simp [segL, List.append_assoc]
  · intro s hs hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro s hs
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro s hs; simp at hs; subst hs; simp
end D5

namespace D5
open Finset D4
private def nO (S : Multiset ℕ) : ℕ := (S.filter (fun x => x % 2 = 1)).card
private def nE (S : Multiset ℕ) : ℕ := (S.filter (fun x => x % 2 = 0 ∧ x ≠ 0)).card
private def nZ (S : Multiset ℕ) : ℕ := (S.filter (fun x => x = 0)).card
theorem cls3 (S : Multiset ℕ) : ∃ lo le lz : List ℕ, S = ↑lo + ↑le + ↑lz ∧ lo.length = nO S ∧
    le.length = nE S ∧ lz.length = nZ S ∧ (∀ x ∈ lo, x % 2 = 1) ∧ (∀ x ∈ le, x % 2 = 0 ∧ 2 ≤ x) ∧
    (∀ x ∈ lz, x = 0) := by
  refine ⟨(S.filter (fun x => x % 2 = 1)).toList, (S.filter (fun x => x % 2 = 0 ∧ x ≠ 0)).toList,
    (S.filter (fun x => x = 0)).toList, ?_, by simp [nO], by simp [nE], by simp [nZ], ?_, ?_, ?_⟩
  · simp only [Multiset.coe_toList]
    have h1 := Multiset.filter_add_not (fun x => x % 2 = 1) S
    have h2 := Multiset.filter_add_not (fun x => x ≠ 0) (S.filter (fun x => ¬ x % 2 = 1))
    rw [Multiset.filter_filter, Multiset.filter_filter] at h2
    have e1 : S.filter (fun x => x ≠ 0 ∧ ¬ x % 2 = 1) = S.filter (fun x => x % 2 = 0 ∧ x ≠ 0) :=
      Multiset.filter_congr (fun x _ => by omega)
    have e2 : S.filter (fun x => ¬ x ≠ 0 ∧ ¬ x % 2 = 1) = S.filter (fun x => x = 0) :=
      Multiset.filter_congr (fun x _ => by omega)
    rw [e1, e2] at h2
    rw [add_assoc, h2, h1]
  · intro x hx; simp at hx; exact hx.2
  · intro x hx; simp at hx; omega
  · intro x hx; simp at hx; exact hx.2
private def std0P (po pe pz qo qe qz : ℕ) : Prop :=
  ((po + qo) % 2 = 0 ∧ (pe + qe) % 2 = 0 ∧ (pz + qz) % 2 = 1 ∧ po % 2 = 0 ∧ pe % 2 = 0 ∧ pz % 2 = 0) ∨
  ((po + qo) % 2 = 0 ∧ (pe + qe) % 2 = 1 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 0 ∧ pe % 2 = 0 ∧ pz % 2 = 0 ∧
    2 ≤ qz) ∨
  ((po + qo) % 2 = 0 ∧ (pe + qe) % 2 = 1 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 0 ∧ pe % 2 = 1 ∧ pz % 2 = 1) ∨
  ((po + qo) % 2 = 1 ∧ (pe + qe) % 2 = 1 ∧ (pz + qz) % 2 = 1 ∧ po % 2 = 0 ∧ pe % 2 = 0 ∧ pz % 2 = 0) ∨
  ((po + qo) % 2 = 1 ∧ (pe + qe) % 2 = 1 ∧ (pz + qz) % 2 = 1 ∧ po % 2 = 1 ∧ pe % 2 = 1 ∧ pz % 2 = 0) ∨
  ((po + qo) % 2 = 1 ∧ (pe + qe) % 2 = 0 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 0 ∧ pe % 2 = 0 ∧ pz % 2 = 0 ∧
    2 ≤ qe ∧ 2 ≤ qz) ∨
  ((po + qo) % 2 = 1 ∧ (pe + qe) % 2 = 0 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 1 ∧ pe % 2 = 1 ∧ pz % 2 = 0 ∧
    2 ≤ qz) ∨
  ((po + qo) % 2 = 1 ∧ (pe + qe) % 2 = 0 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 0 ∧ pe % 2 = 1 ∧ pz % 2 = 1) ∨
  ((po + qo) % 2 = 1 ∧ (pe + qe) % 2 = 0 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 1 ∧ pe % 2 = 0 ∧ 2 ≤ pe ∧
    pz % 2 = 1) ∨
  ((po + qo) % 2 = 1 ∧ pe + qe = 0 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 0 ∧ pz % 2 = 0 ∧ 2 ≤ qz) ∨
  ((po + qo) % 2 = 1 ∧ pe + qe = 0 ∧ (pz + qz) % 2 = 0 ∧ po % 2 = 1 ∧ pz % 2 = 1)
theorem pull1 {l : List ℕ} (h : 1 ≤ l.length) : ∃ a t, l = a :: t := List.exists_cons_of_length_pos h
theorem fa_app {P : ℕ → Prop} {l1 l2 : List ℕ} (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) :
    ∀ x ∈ l1 ++ l2, P x := fun x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x)
theorem fa_one {P : ℕ → Prop} {a : ℕ} (h : P a) : ∀ x ∈ [a], P x := fun x hx => by
  rw [List.mem_singleton] at hx; subst hx; exact h
theorem fa_nil {P : ℕ → Prop} : ∀ x ∈ ([] : List ℕ), P x := fun _ hx => absurd hx List.not_mem_nil
theorem fa_cons {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (h1 : P a) (h2 : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := List.forall_mem_cons.2 ⟨h1, h2⟩
theorem std0_c1 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 0 ∧ (xe.length + ye.length) % 2 = 0 ∧ (xz.length + yz.length) % 2 = 1 ∧ xo.length % 2 = 0 ∧ xe.length % 2 = 0 ∧ xz.length % 2 = 0) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo [] xe ye [] xz t y true true (xo ++ yo) (xe ++ ye) (xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c3 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 0 ∧ (xe.length + ye.length) % 2 = 1 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 0 ∧ xe.length % 2 = 0 ∧ xz.length % 2 = 0 ∧ 2 ≤ yz.length) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨e, ye', rfl⟩ : ∃ e ye', ye = e :: ye' := pull1 (by omega)
  obtain ⟨_, mye⟩ := List.forall_mem_cons.1 mye
  obtain ⟨z, y, t, rfl⟩ : ∃ z y t, yz = z :: y :: t := by
    obtain ⟨z, l1, h1⟩ := pull1 (l := yz) (by omega)
    obtain ⟨y, l2, h2⟩ := pull1 (l := l1) (by subst h1; simp at h ⊢; omega)
    exact ⟨z, y, l2, by rw [h1, h2]⟩
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo [] xe ye' [e, z] xz t y true false (xo ++ yo) (xe ++ ye' ++ [e]) ([z] ++ xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c4 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 0 ∧ (xe.length + ye.length) % 2 = 1 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 0 ∧ xe.length % 2 = 1 ∧ xz.length % 2 = 1) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨e, xe', rfl⟩ : ∃ e xe', xe = e :: xe' := pull1 (by omega)
  obtain ⟨_, mxe⟩ := List.forall_mem_cons.1 mxe
  obtain ⟨z, xz', rfl⟩ : ∃ z xz', xz = z :: xz' := pull1 (by omega)
  obtain ⟨_, mxz⟩ := List.forall_mem_cons.1 mxz
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo [] xe' ye [e, z] xz' t y true true (xo ++ yo) (xe' ++ ye ++ [e]) ([z] ++ xz' ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c5 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ (xe.length + ye.length) % 2 = 1 ∧ (xz.length + yz.length) % 2 = 1 ∧ xo.length % 2 = 0 ∧ xe.length % 2 = 0 ∧ xz.length % 2 = 0) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨o, yo', rfl⟩ : ∃ o yo', yo = o :: yo' := pull1 (by omega)
  obtain ⟨_, myo⟩ := List.forall_mem_cons.1 myo
  obtain ⟨e, ye', rfl⟩ : ∃ e ye', ye = e :: ye' := pull1 (by omega)
  obtain ⟨_, mye⟩ := List.forall_mem_cons.1 mye
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo' [o, e] xe ye' [] xz t y false true (xo ++ yo' ++ [o]) ([e] ++ xe ++ ye') (xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c6 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ (xe.length + ye.length) % 2 = 1 ∧ (xz.length + yz.length) % 2 = 1 ∧ xo.length % 2 = 1 ∧ xe.length % 2 = 1 ∧ xz.length % 2 = 0) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨o, xo', rfl⟩ : ∃ o xo', xo = o :: xo' := pull1 (by omega)
  obtain ⟨_, mxo⟩ := List.forall_mem_cons.1 mxo
  obtain ⟨e, xe', rfl⟩ : ∃ e xe', xe = e :: xe' := pull1 (by omega)
  obtain ⟨_, mxe⟩ := List.forall_mem_cons.1 mxe
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo' yo [o, e] xe' ye [] xz t y true true (xo' ++ yo ++ [o]) ([e] ++ xe' ++ ye) (xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c9 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ (xe.length + ye.length) % 2 = 0 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 0 ∧ xe.length % 2 = 0 ∧ xz.length % 2 = 0 ∧ 2 ≤ ye.length ∧ 2 ≤ yz.length) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨o, yo', rfl⟩ : ∃ o yo', yo = o :: yo' := pull1 (by omega)
  obtain ⟨_, myo⟩ := List.forall_mem_cons.1 myo
  obtain ⟨e1, e2, ye', rfl⟩ : ∃ e1 e2 ye', ye = e1 :: e2 :: ye' := by
    obtain ⟨e1, l1, h1⟩ := pull1 (l := ye) (by omega)
    obtain ⟨e2, l2, h2⟩ := pull1 (l := l1) (by subst h1; simp at h ⊢; omega)
    exact ⟨e1, e2, l2, by rw [h1, h2]⟩
  obtain ⟨_, mye⟩ := List.forall_mem_cons.1 mye
  obtain ⟨_, mye⟩ := List.forall_mem_cons.1 mye
  obtain ⟨z, y, t, rfl⟩ : ∃ z y t, yz = z :: y :: t := by
    obtain ⟨z, l1, h1⟩ := pull1 (l := yz) (by omega)
    obtain ⟨y, l2, h2⟩ := pull1 (l := l1) (by subst h1; simp at h ⊢; omega)
    exact ⟨z, y, l2, by rw [h1, h2]⟩
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo' [o, e1] xe ye' [e2, z] xz t y false false (xo ++ yo' ++ [o]) ([e1] ++ xe ++ ye' ++ [e2]) ([z] ++ xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c10 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ (xe.length + ye.length) % 2 = 0 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 1 ∧ xe.length % 2 = 1 ∧ xz.length % 2 = 0 ∧ 2 ≤ yz.length) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨o, xo', rfl⟩ : ∃ o xo', xo = o :: xo' := pull1 (by omega)
  obtain ⟨_, mxo⟩ := List.forall_mem_cons.1 mxo
  obtain ⟨e1, xe', rfl⟩ : ∃ e1 xe', xe = e1 :: xe' := pull1 (by omega)
  obtain ⟨_, mxe⟩ := List.forall_mem_cons.1 mxe
  obtain ⟨e2, ye', rfl⟩ : ∃ e2 ye', ye = e2 :: ye' := pull1 (by omega)
  obtain ⟨_, mye⟩ := List.forall_mem_cons.1 mye
  obtain ⟨z, y, t, rfl⟩ : ∃ z y t, yz = z :: y :: t := by
    obtain ⟨z, l1, h1⟩ := pull1 (l := yz) (by omega)
    obtain ⟨y, l2, h2⟩ := pull1 (l := l1) (by subst h1; simp at h ⊢; omega)
    exact ⟨z, y, l2, by rw [h1, h2]⟩
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo' yo [o, e1] xe' ye' [e2, z] xz t y true false (xo' ++ yo ++ [o]) ([e1] ++ xe' ++ ye' ++ [e2]) ([z] ++ xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c11 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ (xe.length + ye.length) % 2 = 0 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 0 ∧ xe.length % 2 = 1 ∧ xz.length % 2 = 1) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨o, yo', rfl⟩ : ∃ o yo', yo = o :: yo' := pull1 (by omega)
  obtain ⟨_, myo⟩ := List.forall_mem_cons.1 myo
  obtain ⟨e1, ye', rfl⟩ : ∃ e1 ye', ye = e1 :: ye' := pull1 (by omega)
  obtain ⟨_, mye⟩ := List.forall_mem_cons.1 mye
  obtain ⟨e2, xe', rfl⟩ : ∃ e2 xe', xe = e2 :: xe' := pull1 (by omega)
  obtain ⟨_, mxe⟩ := List.forall_mem_cons.1 mxe
  obtain ⟨z, xz', rfl⟩ : ∃ z xz', xz = z :: xz' := pull1 (by omega)
  obtain ⟨_, mxz⟩ := List.forall_mem_cons.1 mxz
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo' [o, e1] xe' ye' [e2, z] xz' t y false true (xo ++ yo' ++ [o]) ([e1] ++ xe' ++ ye' ++ [e2]) ([z] ++ xz' ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c12 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ (xe.length + ye.length) % 2 = 0 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 1 ∧ xe.length % 2 = 0 ∧ 2 ≤ xe.length ∧ xz.length % 2 = 1) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain ⟨o, xo', rfl⟩ : ∃ o xo', xo = o :: xo' := pull1 (by omega)
  obtain ⟨_, mxo⟩ := List.forall_mem_cons.1 mxo
  obtain ⟨e1, e2, xe', rfl⟩ : ∃ e1 e2 xe', xe = e1 :: e2 :: xe' := by
    obtain ⟨e1, l1, h1⟩ := pull1 (l := xe) (by omega)
    obtain ⟨e2, l2, h2⟩ := pull1 (l := l1) (by subst h1; simp at h ⊢; omega)
    exact ⟨e1, e2, l2, by rw [h1, h2]⟩
  obtain ⟨_, mxe⟩ := List.forall_mem_cons.1 mxe
  obtain ⟨_, mxe⟩ := List.forall_mem_cons.1 mxe
  obtain ⟨z, xz', rfl⟩ : ∃ z xz', xz = z :: xz' := pull1 (by omega)
  obtain ⟨_, mxz⟩ := List.forall_mem_cons.1 mxz
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo' yo [o, e1] xe' ye [e2, z] xz' t y true true (xo' ++ yo ++ [o]) ([e1] ++ xe' ++ ye ++ [e2]) ([z] ++ xz' ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c13 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ xe.length + ye.length = 0 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 0 ∧ xz.length % 2 = 0 ∧ 2 ≤ yz.length) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain rfl : xe = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : ye = [] := List.length_eq_zero_iff.1 (by omega)
  obtain ⟨o, yo', rfl⟩ : ∃ o yo', yo = o :: yo' := pull1 (by omega)
  obtain ⟨_, myo⟩ := List.forall_mem_cons.1 myo
  obtain ⟨z, y, t, rfl⟩ : ∃ z y t, yz = z :: y :: t := by
    obtain ⟨z, l1, h1⟩ := pull1 (l := yz) (by omega)
    obtain ⟨y, l2, h2⟩ := pull1 (l := l1) (by subst h1; simp at h ⊢; omega)
    exact ⟨z, y, l2, by rw [h1, h2]⟩
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo yo' [o, z] [] [] [] xz t y false true (xo ++ yo' ++ [o]) ([]) ([z] ++ xz ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_c14 (xo xe xz yo ye yz : List ℕ) (mxo : ∀ x ∈ xo, x % 2 = 1)
    (mxe : ∀ x ∈ xe, x % 2 = 0 ∧ 2 ≤ x) (mxz : ∀ x ∈ xz, x = 0) (myo : ∀ x ∈ yo, x % 2 = 1)
    (mye : ∀ x ∈ ye, x % 2 = 0 ∧ 2 ≤ x) (myz : ∀ x ∈ yz, x = 0)
    (h : (xo.length + yo.length) % 2 = 1 ∧ xe.length + ye.length = 0 ∧ (xz.length + yz.length) % 2 = 0 ∧ xo.length % 2 = 1 ∧ xz.length % 2 = 1) :
    Real (↑xo + ↑xe + ↑xz) (↑yo + ↑ye + ↑yz) := by
  obtain rfl : xe = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : ye = [] := List.length_eq_zero_iff.1 (by omega)
  obtain ⟨o, xo', rfl⟩ : ∃ o xo', xo = o :: xo' := pull1 (by omega)
  obtain ⟨_, mxo⟩ := List.forall_mem_cons.1 mxo
  obtain ⟨z, xz', rfl⟩ : ∃ z xz', xz = z :: xz' := pull1 (by omega)
  obtain ⟨_, mxz⟩ := List.forall_mem_cons.1 mxz
  obtain ⟨y, t, rfl⟩ : ∃ y t, yz = y :: t := pull1 (by omega)
  obtain ⟨_, myz⟩ := List.forall_mem_cons.1 myz
  simp only [List.length_cons, List.length_nil] at h
  refine real_of_eq (std0_gen xo' yo [o, z] [] [] [] xz' t y true true (xo' ++ yo ++ [o]) ([]) ([z] ++ xz' ++ t ++ [y])
    (by simp) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by repeat (first | assumption | apply fa_app | apply fa_cons | apply fa_one | exact fa_nil)) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)
    (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega) (by (try simp only [List.length_cons, List.length_nil]) <;> omega)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel)) (by (try simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]) <;> (try abel))
theorem std0_cls (X Y : Multiset ℕ) (h : std0P (nO X) (nE X) (nZ X) (nO Y) (nE Y) (nZ Y)) :
    Real X Y := by
  obtain ⟨xo, xe, xz, hX, lxo, lxe, lxz, mxo, mxe, mxz⟩ := cls3 X
  obtain ⟨yo, ye, yz, hY, lyo, lye, lyz, myo, mye, myz⟩ := cls3 Y
  rw [← lxo, ← lxe, ← lxz, ← lyo, ← lye, ← lyz] at h
  rw [hX, hY]
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact std0_c1 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c3 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c4 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c5 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c6 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c9 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c10 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c11 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c12 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c13 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
  · exact std0_c14 _ _ _ _ _ _ mxo mxe mxz myo mye myz h
end D5

namespace D5
open Finset D4
theorem card_eq_cls (S : Multiset ℕ) : Multiset.card S = nO S + nE S + nZ S := by
  obtain ⟨lo, le, lz, hS, h1, h2, h3, -, -, -⟩ := cls3 S
  rw [← h1, ← h2, ← h3, hS]; simp [add_assoc]
theorem pos_of_nZ {S : Multiset ℕ} (h : nZ S = 0) : ∀ x ∈ S, 0 < x := by
  intro x hx
  by_contra hc
  have : 0 ∈ S.filter (fun x => x = 0) := Multiset.mem_filter.2 ⟨by rwa [show x = 0 by omega] at hx, rfl⟩
  rw [nZ, Multiset.card_eq_zero] at h
  rw [h] at this; simp at this
theorem nO_eq (S : Multiset ℕ) : Multiset.card (oddPart S) = nO S := rfl
theorem nE_eq {S : Multiset ℕ} (h : nZ S = 0) : Multiset.card (evenPart S) = nE S := by
  have := congrArg Multiset.card (odd_even_add S)
  rw [Multiset.card_add, nO_eq] at this
  have h2 := card_eq_cls S
  omega
theorem core_cls (X Y : Multiset ℕ) (hzX : nZ X = 0) (hzY : nZ Y = 0)
    (hXc : (nO X + nE X) % 2 = 0) (hYc : (nO Y + nE Y) % 2 = 1)
    (hU1 : ¬ (nO X = 0 ∧ nE Y = 0 ∧ nE X % 4 = 2))
    (hF18 : ¬ (nO X = 1 ∧ nO Y = 1 ∧ nE X = 1 ∧ nE Y = 0)) : Real X Y := by
  have pX := pos_of_nZ hzX
  have pY := pos_of_nZ hzY
  have eX := nE_eq hzX
  have eY := nE_eq hzY
  have oX := nO_eq X
  have oY := nO_eq Y
  have cX : Multiset.card X % 2 = 0 := by rw [card_eq_cls, hzX]; omega
  have cY : Multiset.card Y % 2 = 1 := by rw [card_eq_cls, hzY]; omega
  by_cases hs : (nO X % 2 = 1 ∧ nO Y % 2 = 0) ∨ (nO X % 2 = 0 ∧ nO Y % 2 = 0) ∨
      (nO X % 2 = 0 ∧ nO Y % 2 = 1 ∧ 2 ≤ nE Y)
  · exact sorted_real X Y pX pY cX cY (by rw [oX, oY, eY]; exact hs)
  by_cases hp : nO X % 2 = 1
  · have hq : nO Y % 2 = 1 := by omega
    by_cases h3 : (nE X + nE Y) % 4 = 3
    · exact real_1131 X Y pX pY (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h1 : (nE X + nE Y) % 4 = 1 ∧ 5 ≤ nE X + nE Y
    · exact real_1132 X Y pX pY (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact real_1133 X Y pX pY (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hs0 : nE Y = 0 := by omega
    by_cases h0 : nE X % 4 = 0
    · exact dbl_real_1142 X Y pX pY cX cY (by omega) (by omega)
    · exact real_1143 X Y pX pY cX cY (by omega) (by omega) (by omega)
end D5

namespace D5
open Finset D4
theorem cls_len (lo le lz : List ℕ) (mo : ∀ x ∈ lo, x % 2 = 1) (me : ∀ x ∈ le, x % 2 = 0 ∧ 2 ≤ x)
    (mz : ∀ x ∈ lz, x = 0) :
    nO (↑lo + ↑le + ↑lz) = lo.length ∧ nE (↑lo + ↑le + ↑lz) = le.length ∧
      nZ (↑lo + ↑le + ↑lz) = lz.length := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nO, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 (fun x hx => mo x hx),
      Multiset.filter_eq_nil.2 (fun x hx => by have := me x hx; omega),
      Multiset.filter_eq_nil.2 (fun x hx => by have := mz x hx; omega)]
    simp
  · rw [nE, Multiset.filter_add, Multiset.filter_add,
      Multiset.filter_eq_nil.2 (fun x hx => by have := mo x hx; omega),
      Multiset.filter_eq_self.2 (fun x hx => by have := me x hx; omega),
      Multiset.filter_eq_nil.2 (fun x hx => by have := mz x hx; omega)]
    simp
  · rw [nZ, Multiset.filter_add, Multiset.filter_add,
      Multiset.filter_eq_nil.2 (fun x hx => by have := mo x hx; omega),
      Multiset.filter_eq_nil.2 (fun x hx => by have := me x hx; omega),
      Multiset.filter_eq_self.2 (fun x hx => mz x hx)]
    simp
private def realP (po pe pz qo qe qz : ℕ) : Prop :=
  (pz = 0 ∧ qz = 0 ∧ (po + pe) % 2 = 0 ∧ (qo + qe) % 2 = 1 ∧ ¬ (po = 0 ∧ qe = 0 ∧ pe % 4 = 2) ∧
    ¬ (po = 1 ∧ qo = 1 ∧ pe = 1 ∧ qe = 0)) ∨
  (po = 0 ∧ pz = 2 ∧ pe % 4 = 2 ∧ qe = 0 ∧ qz = 0 ∧ qo % 2 = 1 ∧ 3 ≤ qo) ∨
  (po = 0 ∧ pz = 1 ∧ pe % 4 = 3 ∧ qe = 0 ∧ qz = 0 ∧ qo % 2 = 1) ∨
  std0P po pe pz qo qe qz
theorem realC (X Y : Multiset ℕ) (h : realP (nO X) (nE X) (nZ X) (nO Y) (nE Y) (nZ Y)) : Real X Y := by
  rcases h with h | h | h | h
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact core_cls X Y h1 h2 h3 h4 h5 h6
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨xo, xe, xz, hX, lxo, lxe, lxz, -, mxe, mxz⟩ := cls3 X
    obtain ⟨yo, ye, yz, hY, lyo, lye, lyz, myo, -, -⟩ := cls3 Y
    obtain rfl : xo = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : ye = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : yz = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : xz = [0, 0] := by
      match xz, lxz, mxz with
      | [a, b], _, m => rw [m a (by simp), m b (by simp)]
      | [], h, _ => simp at h; omega
      | [_], h, _ => simp at h; omega
      | _ :: _ :: _ :: _, h, _ => simp at h; omega
    have := real_T2 xe yo (xe.length / 4) (yo.length / 2) (by omega) (by omega) (by omega) mxe myo
    refine real_of_eq this ?_ ?_
    · rw [hX]; simp
    · rw [hY]; simp
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨xo, xe, xz, hX, lxo, lxe, lxz, -, mxe, mxz⟩ := cls3 X
    obtain ⟨yo, ye, yz, hY, lyo, lye, lyz, myo, -, -⟩ := cls3 Y
    obtain rfl : xo = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : ye = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : yz = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : xz = [0] := by
      match xz, lxz, mxz with
      | [a], _, m => rw [m a (by simp)]
      | [], h, _ => simp at h; omega
      | _ :: _ :: _, h, _ => simp at h; omega
    have := real_T3 xe yo (xe.length / 4) (yo.length / 2) (by omega) (by omega) mxe myo
    refine real_of_eq this ?_ ?_
    · rw [hX]; simp only [Multiset.coe_nil, zero_add, add_zero, Multiset.coe_add]
    · rw [hY]; simp
  · exact std0_cls X Y h
private def la0C (ao ae az bo be bz : ℕ) : Prop :=
  realP ao ae az bo be bz ∨ realP bo be bz ao ae az ∨
  (ao = 1 ∧ ae = 0 ∧ az = 0 ∧ bo = 1 ∧ be = 1 ∧ bz = 0) ∨
  (ao = 1 ∧ ae = 0 ∧ bo = 0 ∧ bz = 0 ∧ be % 4 = 2)
theorem all_even_of {S : Multiset ℕ} (h0 : nO S = 0) (hz : nZ S = 0) : ∀ x ∈ S, x % 2 = 0 ∧ 2 ≤ x := by
  obtain ⟨lo, le, lz, hS, l1, l2, l3, -, me, -⟩ := cls3 S
  obtain rfl : lo = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : lz = [] := List.length_eq_zero_iff.1 (by omega)
  intro x hx; rw [hS] at hx; simp at hx; exact me x hx
theorem all_odd_of {S : Multiset ℕ} (h0 : nE S = 0) (hz : nZ S = 0) : ∀ x ∈ S, x % 2 = 1 := by
  obtain ⟨lo, le, lz, hS, l1, l2, l3, mo, -, -⟩ := cls3 S
  obtain rfl : le = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : lz = [] := List.length_eq_zero_iff.1 (by omega)
  intro x hx; rw [hS] at hx; simp at hx; exact mo x hx
theorem la0_of (A B : Multiset ℕ) (h : la0C (nO A) (nE A) (nZ A) (nO B) (nE B) (nZ B)) :
    CertP A B (fun _ la _ => la = 0) := by
  rcases h with h | h | h | h
  · exact (real_cert0 (realC A B h)).1
  · exact (real_cert0 (realC B A h)).2
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨ao, ae, az, hA, la1, la2, la3, mao, -, -⟩ := cls3 A
    obtain ⟨bo, be, bz, hB, lb1, lb2, lb3, mbo, mbe, -⟩ := cls3 B
    obtain rfl : ae = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : az = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : bz = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, ao = [t] := by
      match ao, la1 with
      | [t], _ => exact ⟨t, rfl⟩
      | [], h => simp at h; omega
      | _ :: _ :: _, h => simp at h; omega
    obtain ⟨v, rfl⟩ : ∃ v, bo = [v] := by
      match bo, lb1 with
      | [t], _ => exact ⟨t, rfl⟩
      | [], h => simp at h; omega
      | _ :: _ :: _, h => simp at h; omega
    obtain ⟨u, rfl⟩ : ∃ u, be = [u] := by
      match be, lb2 with
      | [t], _ => exact ⟨t, rfl⟩
      | [], h => simp at h; omega
      | _ :: _ :: _, h => simp at h; omega
    have hu := mbe u (by simp)
    refine cert_of_eq (fig18_cert t u v (mao t (by simp)) hu.1 hu.2 (mbo v (by simp))) ?_ ?_
    · rw [hA]; simp
    · rw [hB]; simp [Multiset.insert_eq_cons, add_comm]; exact Multiset.cons_swap u v 0
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨ao, ae, az, hA, la1, la2, la3, mao, -, maz⟩ := cls3 A
    obtain rfl : ae = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, ao = [t] := by
      match ao, la1 with
      | [t], _ => exact ⟨t, rfl⟩
      | [], h => simp at h; omega
      | _ :: _ :: _, h => simp at h; omega
    have hz : az = List.replicate az.length 0 := List.eq_replicate_iff.2 ⟨rfl, maz⟩
    refine cert_of_eq (u1_zeros B t az.length (all_even_of h3 h4) (mao t (by simp)) (by
      rw [card_eq_cls, h3, h4]; omega)) ?_ rfl
    rw [hA, hz]; simp <;> rfl
theorem glue_aux (lo le lz : List ℕ) (B : Multiset ℕ) (k : ℕ) (mo : ∀ x ∈ lo, x % 2 = 1)
    (me : ∀ x ∈ le, x % 2 = 0 ∧ 2 ≤ x) (mz : ∀ x ∈ lz, x = 0) (hk : k ≤ lz.length)
    (h : la0C lo.length le.length k (nO B) (nE B) (nZ B)) :
    CertP (↑lo + ↑le + ↑lz) B (fun _ la _ => la = 0) := by
  have mz1 : ∀ x ∈ lz.take k, x = 0 := fun x hx => mz x (List.mem_of_mem_take hx)
  have mz2 : ∀ x ∈ lz.drop k, x = 0 := fun x hx => mz x (List.mem_of_mem_drop hx)
  obtain ⟨c1, c2, c3⟩ := cls_len lo le (lz.take k) mo me mz1
  have hc := la0_of (↑lo + ↑le + ↑(lz.take k)) B (by
    rw [c1, c2, c3, List.length_take, min_eq_left hk]; exact h)
  have hz := certP_zeros hc (lz.drop k).length
  refine cert_of_eq hz ?_ rfl
  have hd : lz.drop k = List.replicate (lz.drop k).length 0 := List.eq_replicate_iff.2 ⟨rfl, mz2⟩
  conv_rhs => rw [← List.take_append_drop k lz]
  rw [← Multiset.coe_add (lz.take k), ← add_assoc]
  congr 1
  conv_rhs => rw [hd]
  simp <;> rfl
theorem glue_cert (A B : Multiset ℕ) (k δo δe : ℕ) (hδ : δo + δe ≤ 1) (hk : k ≤ nZ A)
    (ho : δo ≤ nO A) (he : δe ≤ nE A)
    (h : la0C (nO A - δo) (nE A - δe) k (nO B) (nE B) (nZ B)) : CertP A B (fun _ _ _ => True) := by
  obtain ⟨lo, le, lz, hA, l1, l2, l3, mo, me, mz⟩ := cls3 A
  rw [hA]
  rcases (by omega : (δo = 0 ∧ δe = 0) ∨ (δo = 1 ∧ δe = 0) ∨ (δo = 0 ∧ δe = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact certP_mono (fun _ _ _ _ => trivial) (glue_aux lo le lz B k mo me mz (by omega)
      (by rw [l1, l2]; simpa using h))
  · obtain ⟨t, lo', rfl⟩ := pull1 (l := lo) (by omega)
    obtain ⟨-, mo'⟩ := List.forall_mem_cons.1 mo
    have := certP_branch (glue_aux lo' le lz B k mo' me mz (by omega)
      (by simp at l1; rw [show lo'.length = nO A - 1 by omega, l2]; simpa using h)) t
    refine cert_of_eq this ?_ rfl
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
  · obtain ⟨t, le', rfl⟩ := pull1 (l := le) (by omega)
    obtain ⟨-, me'⟩ := List.forall_mem_cons.1 me
    have := certP_branch (glue_aux lo le' lz B k mo me' mz (by omega)
      (by simp at l2; rw [show le'.length = nE A - 1 by omega, l1]; simpa using h)) t
    refine cert_of_eq this ?_ rfl
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
theorem thm1_cert (A B : Multiset ℕ) (h1 : nO A + nE A = 1)
    (h2 : (nO B + nE B + nZ B) % 2 = 1 ∨ 1 ≤ nZ B) : CertP A B (fun _ _ _ => True) := by
  obtain ⟨t, hA⟩ : ∃ t, A = Multiset.replicate (nZ A) 0 + {t} := by
    obtain ⟨lo, le, lz, hA, l1, l2, l3, -, -, mz⟩ := cls3 A
    have hz : (↑lz : Multiset ℕ) = Multiset.replicate lz.length 0 :=
      Multiset.eq_replicate.2 ⟨Multiset.coe_card lz, fun x hx => mz x (Multiset.mem_coe.1 hx)⟩
    rcases (by omega : (lo.length = 1 ∧ le.length = 0) ∨ (lo.length = 0 ∧ le.length = 1)) with
      ⟨a1, a2⟩ | ⟨a1, a2⟩
    · obtain ⟨t, lo', rfl⟩ := pull1 (l := lo) (by omega)
      obtain rfl : lo' = [] := List.length_eq_zero_iff.1 (by simpa using a1)
      obtain rfl : le = [] := List.length_eq_zero_iff.1 a2
      refine ⟨t, ?_⟩
      rw [← l3, hA, hz]; simp [add_comm]
    · obtain ⟨t, le', rfl⟩ := pull1 (l := le) (by omega)
      obtain rfl : le' = [] := List.length_eq_zero_iff.1 (by simpa using a2)
      obtain rfl : lo = [] := List.length_eq_zero_iff.1 a1
      refine ⟨t, ?_⟩
      rw [← l3, hA, hz]; simp [add_comm]
  rw [hA]
  have cB := card_eq_cls B
  by_cases hB : (nO B + nE B + nZ B) % 2 = 1
  · exact cert_of_eq (thm1_route B (by omega) (nZ A) t 0 (by omega)) rfl (by simp)
  · have hz : 1 ≤ nZ B := by omega
    have h0 : (0 : ℕ) ∈ B := by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [nZ] at hz; omega :
        0 < Multiset.card (B.filter (fun x => x = 0)))
      have := Multiset.mem_filter.1 hx
      rw [← this.2]; exact this.1
    obtain ⟨B', rfl⟩ := ms_cons h0
    exact cert_of_eq (thm1_route B' (by rw [Multiset.card_cons] at cB; omega) (nZ A) t 1 le_rfl) rfl
      (by rw [Multiset.replicate_one, add_comm, Multiset.singleton_add])
theorem u1_certC (A B : Multiset ℕ)
    (h : nO A = 0 ∧ nZ A = 0 ∧ nE B = 0 ∧ nZ B = 0 ∧ nE A % 4 = 2 ∧ nO B % 2 = 1) :
    CertP A B (fun _ _ _ => True) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact u1_cert A B (all_even_of h1 h2) (all_odd_of h3 h4) (by rw [card_eq_cls]; omega)
    (by rw [card_eq_cls]; omega)
end D5

namespace D5
open Finset D4
set_option maxHeartbeats 4000000 in
theorem d5c0 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ B
  · exact Or.inr (glue_cert B A 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
  by_cases c1 : 1 ≤ nE A ∧ nZ B = 0
  · exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c2 : 1 ≤ nO A ∧ nZ B = 0 ∧ ¬ (nO B = 0 ∧ nE A = 0 ∧ (nE B) % 4 = 2)
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c3 : 1 ≤ nZ A
  · exact Or.inl (glue_cert A B 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
  by_cases c4 : 1 ≤ nE B ∧ nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c1 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c2 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c3 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
set_option maxHeartbeats 4000000 in
theorem d5c4 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ B
  · exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
  by_cases c1 : nZ B = 0 ∧ ¬ (nO A = 0 ∧ nE B = 0 ∧ (nE A) % 4 = 2)
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1 ∧ ((nO A + nE A + nZ A) % 2 = 1 ∨ 1 ≤ nZ A)
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c3 : nZ A = 0 ∧ ¬ (nO A = 0 ∧ nE B = 0 ∧ (nE A) % 4 = 2)
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c4 : 2 ≤ nZ A ∧ nO A = 0 ∧ (nE A) % 4 = 2 ∧ nE B = 0 ∧ nZ B = 0 ∧ 3 ≤ nO B
  · exact Or.inl (glue_cert A B 2 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inl (by omega)))))
  by_cases c5 : nO A = 0 ∧ nZ A = 0 ∧ nE B = 0 ∧ nZ B = 0 ∧ (nE A) % 4 = 2
  · exact Or.inl (u1_certC A B (by omega))
  by_cases c6 : 1 ≤ nZ B ∧ nO B = 1 ∧ nE B = 0 ∧ nO A = 0 ∧ nZ A = 0 ∧ (nE A) % 4 = 2
  · exact Or.inr (glue_cert B A 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c5 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
set_option maxHeartbeats 4000000 in
theorem d5c6 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inr (glue_cert B A 2 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega))))))))))
  by_cases c1 : 1 ≤ nE A ∧ nZ B = 0
  · exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c2 : 1 ≤ nO A ∧ nZ B = 0 ∧ ¬ (nO B = 1 ∧ nO A = 2 ∧ nE B = 1 ∧ nE A = 0)
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c3 : 1 ≤ nO A ∧ nO A = 2 ∧ nE A = 0 ∧ nO B = 1 ∧ nE B = 1 ∧ nZ B = 0
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c7 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c8 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c9 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c10 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c11 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c12 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c13 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c14 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c15 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c16 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c17 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c18 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c19 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c20 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c21 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c22 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  by_cases c1 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c23 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c24 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
set_option maxHeartbeats 4000000 in
theorem d5c25 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c26 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ B
  · exact Or.inr (glue_cert B A 1 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  by_cases c1 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c3 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c27 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c28 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ B
  · exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  by_cases c1 : nZ B = 0 ∧ ¬ (nO A = 0 ∧ nE B = 0 ∧ (nE A) % 4 = 3)
  · exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c3 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c4 : nO A = 0 ∧ (nE A) % 4 = 3 ∧ nE B = 0 ∧ nZ B = 0
  · exact Or.inl (glue_cert A B 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c29 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c30 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c31 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 0) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c32 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ A
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
  by_cases c1 : nZ A = 0 ∧ ¬ (nO B = 0 ∧ nE A = 0 ∧ (nE B) % 4 = 2)
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO A + nE A = 1 ∧ ((nO B + nE B + nZ B) % 2 = 1 ∨ 1 ≤ nZ B)
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c3 : nZ B = 0 ∧ ¬ (nO B = 0 ∧ nE A = 0 ∧ (nE B) % 4 = 2)
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c4 : 2 ≤ nZ B ∧ nO B = 0 ∧ (nE B) % 4 = 2 ∧ nE A = 0 ∧ nZ A = 0 ∧ 3 ≤ nO A
  · exact Or.inr (glue_cert B A 2 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inl (by omega)))))
  by_cases c5 : nO B = 0 ∧ nZ B = 0 ∧ nE A = 0 ∧ nZ A = 0 ∧ (nE B) % 4 = 2
  · exact Or.inr (u1_certC B A (by omega))
  by_cases c6 : 2 ≤ nZ A ∧ nO A = 1 ∧ nE A = 0 ∧ nO B = 0 ∧ nZ B = 0 ∧ (nE B) % 4 = 2
  · exact Or.inl (glue_cert A B 2 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c33 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c34 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c35 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ A
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  by_cases c1 : nZ A = 0 ∧ ¬ (nO B = 0 ∧ nE A = 0 ∧ (nE B) % 4 = 3)
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c3 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c4 : nO B = 0 ∧ (nE B) % 4 = 3 ∧ nE A = 0 ∧ nZ A = 0
  · exact Or.inr (glue_cert B A 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c36 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nE B ∧ 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  by_cases c1 : nZ B = 0 ∧ ¬ (nO A = 1 ∧ nE B = 0 ∧ (nE A) % 4 = 2)
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : 2 ≤ nE A ∧ 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  by_cases c3 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c4 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c5 : nZ A = 0 ∧ ¬ (nO B = 1 ∧ nE A = 0 ∧ (nE B) % 4 = 2)
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c6 : nE A + nE B = 0 ∧ 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c37 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nE A ∧ 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  by_cases c1 : nZ A = 0 ∧ ¬ (nO B = 1 ∧ nE A = 0 ∧ (nE B) % 4 = 2)
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : 1 ≤ nZ A ∧ 2 ≤ nE B
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  by_cases c3 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c4 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c5 : nE B + nE A = 0 ∧ 2 ≤ nZ A
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  by_cases c6 : 1 ≤ nE B ∧ nZ A = 0 ∧ ¬ (nO B = 1 ∧ nO A = 1 ∧ nE B = 2 ∧ nE A = 0)
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c38 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ A
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  by_cases c1 : nZ A = 0 ∧ ¬ (nO B = 1 ∧ nO A = 1 ∧ nE B = 1 ∧ nE A = 0)
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO A + nE A = 1 ∧ ((nO B + nE B + nZ B) % 2 = 1 ∨ 1 ≤ nZ B)
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c3 : nZ B = 0 ∧ ¬ (nO B = 1 ∧ nO A = 1 ∧ nE B = 1 ∧ nE A = 0)
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c4 : nO A = 1 ∧ nE A = 0 ∧ nO B = 1 ∧ nE B = 1 ∧ nZ B = 0
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c39 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c40 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega)))))))))
set_option maxHeartbeats 4000000 in
theorem d5c41 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inl (by omega))))))))
set_option maxHeartbeats 4000000 in
theorem d5c42 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega)))))))))
  by_cases c1 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c43 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c44 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nE B ∧ 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  by_cases c1 : nZ B = 0 ∧ ¬ (nO A = 1 ∧ nE B = 0 ∧ (nE A) % 4 = 2)
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : 1 ≤ nZ B ∧ 2 ≤ nE A
  · exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  by_cases c3 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c4 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c5 : nE A + nE B = 0 ∧ 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  by_cases c6 : 1 ≤ nE A ∧ nZ B = 0 ∧ ¬ (nO A = 1 ∧ nO B = 1 ∧ nE A = 2 ∧ nE B = 0)
  · exact Or.inl (glue_cert A B 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c45 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nE B
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  by_cases c1 : 2 ≤ nE A
  · exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  by_cases c2 : nO A + nE A = 1
  · exact Or.inl (thm1_cert A B (by omega) (by omega))
  by_cases c3 : nO B + nE B = 1
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c4 : nE B + nE A = 0
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c46 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c47 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 0) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c48 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inl (glue_cert A B 2 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inl (by omega))))))))))
  by_cases c1 : 1 ≤ nE B ∧ nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c2 : 1 ≤ nO B ∧ nZ A = 0 ∧ ¬ (nO A = 1 ∧ nO B = 2 ∧ nE A = 1 ∧ nE B = 0)
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c3 : 1 ≤ nO B ∧ nO B = 2 ∧ nE B = 0 ∧ nO A = 1 ∧ nE A = 1 ∧ nZ A = 0
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c49 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c50 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  by_cases c1 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c51 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c52 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 1 ≤ nZ B
  · exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  by_cases c1 : nZ B = 0 ∧ ¬ (nO A = 1 ∧ nO B = 1 ∧ nE A = 1 ∧ nE B = 0)
  · exact Or.inl (glue_cert A B 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inl (by omega))))
  by_cases c2 : nO B + nE B = 1 ∧ ((nO A + nE A + nZ A) % 2 = 1 ∨ 1 ≤ nZ A)
  · exact Or.inr (thm1_cert B A (by omega) (by omega))
  by_cases c3 : nZ A = 0 ∧ ¬ (nO A = 1 ∧ nO B = 1 ∧ nE A = 1 ∧ nE B = 0)
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  by_cases c4 : nO B = 1 ∧ nE B = 0 ∧ nO A = 1 ∧ nE A = 1 ∧ nZ A = 0
  · exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c53 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c54 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inr (glue_cert B A 2 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  by_cases c1 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c55 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 0) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ B
  · exact Or.inr (glue_cert B A 2 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  by_cases c1 : 1 ≤ nZ A
  · exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  by_cases c2 : nZ A = 0
  · exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c56 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c57 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inl (by omega))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c58 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 0 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c59 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 0) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c60 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c61 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 0) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inr (glue_cert B A 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
set_option maxHeartbeats 4000000 in
theorem d5c62 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 0) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  by_cases c0 : 2 ≤ nZ A
  · exact Or.inl (glue_cert A B 2 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  by_cases c1 : 1 ≤ nZ B
  · exact Or.inr (glue_cert B A 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  by_cases c2 : nZ B = 0
  · exact Or.inl (glue_cert A B 0 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (Or.inl (by omega)))))
  exfalso; omega
set_option maxHeartbeats 4000000 in
theorem d5c63 (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) (p1 : nO A % 2 = 1) (p2 : nE A % 2 = 1) (p3 : nZ A % 2 = 1) (p4 : nO B % 2 = 1) (p5 : nE B % 2 = 1) (p6 : nZ B % 2 = 1) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  exact Or.inl (glue_cert A B 1 1 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (Or.inr (Or.inr (Or.inr (by unfold std0P; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
theorem d5_disp (A B : Multiset ℕ) (hA : 1 ≤ nO A + nE A) (hB : 1 ≤ nO B + nE B) :
    CertP A B (fun _ _ _ => True) ∨ CertP B A (fun _ _ _ => True) := by
  rcases Nat.mod_two_eq_zero_or_one (nO A) with p1 | p1 <;>
  rcases Nat.mod_two_eq_zero_or_one (nE A) with p2 | p2 <;>
  rcases Nat.mod_two_eq_zero_or_one (nZ A) with p3 | p3 <;>
  rcases Nat.mod_two_eq_zero_or_one (nO B) with p4 | p4 <;>
  rcases Nat.mod_two_eq_zero_or_one (nE B) with p5 | p5 <;>
  rcases Nat.mod_two_eq_zero_or_one (nZ B) with p6 | p6
  · exact d5c0 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c1 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c2 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c3 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c4 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c5 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c6 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c7 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c8 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c9 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c10 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c11 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c12 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c13 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c14 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c15 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c16 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c17 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c18 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c19 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c20 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c21 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c22 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c23 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c24 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c25 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c26 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c27 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c28 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c29 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c30 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c31 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c32 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c33 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c34 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c35 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c36 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c37 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c38 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c39 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c40 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c41 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c42 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c43 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c44 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c45 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c46 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c47 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c48 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c49 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c50 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c51 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c52 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c53 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c54 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c55 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c56 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c57 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c58 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c59 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c60 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c61 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c62 A B hA hB p1 p2 p3 p4 p5 p6
  · exact d5c63 A B hA hB p1 p2 p3 p4 p5 p6
end D5

namespace D5
open Finset SimpleGraph
theorem no_tri {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {a b u : V} (hab : T.Adj a b)
    (hua : T.Adj u a) (hub : T.Adj u b) : False := by
  have hne1 : u ≠ b := T.ne_of_adj hub
  have hne2 : u ≠ a := T.ne_of_adj hua
  have hne3 : a ≠ b := T.ne_of_adj hab
  let p : T.Path u b := ⟨Walk.cons hub Walk.nil, by simp [Walk.cons_isPath_iff, hne1]⟩
  let q : T.Path u b := ⟨Walk.cons hua (Walk.cons hab Walk.nil),
    by simp [Walk.cons_isPath_iff, hne2, hne1, hne3]⟩
  have := congrArg (fun r : T.Path u b => r.1.length) (hT.IsAcyclic.path_unique p q)
  simp [p, q] at this
theorem near2 {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (c v : V) (h : T.dist c v ≤ 2)
    (hv : v ≠ c) (hn : ¬ T.Adj c v) : ∃ u, T.Adj c u ∧ T.Adj u v := by
  obtain ⟨w, hw⟩ := hT.isConnected.exists_walk_length_eq_dist c v
  cases w with
  | nil => exact absurd rfl hv
  | cons h1 w1 =>
    cases w1 with
    | nil => exact absurd h1 hn
    | cons h2 w2 =>
      cases w2 with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 w3 => simp only [Walk.length_cons] at hw; omega
theorem dist_le2 {V : Type} {T : SimpleGraph V} {x y z : V} (h1 : T.Adj x y) (h2 : T.Adj y z) :
    T.dist x z ≤ 2 := by
  have := SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  simpa using this
theorem dist_le1 {V : Type} {T : SimpleGraph V} {x y : V} (h1 : T.Adj x y) : T.dist x y ≤ 2 := by
  have := SimpleGraph.dist_le (Walk.cons h1 Walk.nil)
  simp at this; omega
theorem pos_cls {S : Multiset ℕ} {x : ℕ} (hx : x ∈ S) (h0 : 0 < x) : 1 ≤ nO S + nE S := by
  by_cases ho : x % 2 = 1
  · have : x ∈ S.filter (fun x => x % 2 = 1) := Multiset.mem_filter.2 ⟨hx, ho⟩
    have := Multiset.card_pos_iff_exists_mem.2 ⟨x, this⟩
    unfold nO; omega
  · have : x ∈ S.filter (fun x => x % 2 = 0 ∧ x ≠ 0) := Multiset.mem_filter.2 ⟨hx, by omega, by omega⟩
    have := Multiset.card_pos_iff_exists_mem.2 ⟨x, this⟩
    unfold nE; omega
theorem d5_graceful {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (a b : V) (hab : T.Adj a b) (hcov : ∀ v, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2)
    (hna : ¬ ∀ v, T.dist b v ≤ 2) (hnb : ¬ ∀ v, T.dist a v ≤ 2) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  classical
  set Ca := (T.neighborFinset a).erase b with hCa_def
  set Cb := (T.neighborFinset b).erase a with hCb_def
  have mCa : ∀ u, u ∈ Ca ↔ u ≠ b ∧ T.Adj a u := fun u => by simp [Ca]
  have mCb : ∀ u, u ∈ Cb ↔ u ≠ a ∧ T.Adj b u := fun u => by simp [Cb]
  have hab' : a ≠ b := T.ne_of_adj hab
  have haC : a ∉ Ca ∧ a ∉ Cb := ⟨fun h => T.ne_of_adj ((mCa a).1 h).2 rfl, fun h => ((mCb a).1 h).1 rfl⟩
  have hbC : b ∉ Ca ∧ b ∉ Cb := ⟨fun h => ((mCa b).1 h).1 rfl, fun h => T.ne_of_adj ((mCb b).1 h).2 rfl⟩
  have hdis : Disjoint Ca Cb := Finset.disjoint_left.2 fun u h1 h2 =>
    no_tri hT hab ((mCa u).1 h1).2.symm ((mCb u).1 h2).2.symm
  have hCa : ∀ u ∈ Ca, T.Adj a u := fun u h => ((mCa u).1 h).2
  have hCb : ∀ u ∈ Cb, T.Adj b u := fun u h => ((mCb u).1 h).2
  let P : V → Prop := fun v => ∃ u, (u ∈ Ca ∨ u ∈ Cb) ∧ T.Adj u v
  let p : V → V := fun v => if h : P v then h.choose else v
  have hp : ∀ v, v ≠ a → v ≠ b → v ∉ Ca → v ∉ Cb → (p v ∈ Ca ∨ p v ∈ Cb) ∧ T.Adj (p v) v := by
    intro v h1 h2 h3 h4
    have hPv : P v := by
      rcases hcov v with h | h
      · obtain ⟨u, hu1, hu2⟩ := near2 hT a v h h1 (fun hav => h3 ((mCa v).2 ⟨h2, hav⟩))
        by_cases hub : u = b
        · subst hub; exact absurd ((mCb v).2 ⟨h1, hu2⟩) h4
        · exact ⟨u, Or.inl ((mCa u).2 ⟨hub, hu1⟩), hu2⟩
      · obtain ⟨u, hu1, hu2⟩ := near2 hT b v h h2 (fun hbv => h4 ((mCb v).2 ⟨h1, hbv⟩))
        by_cases hua : u = a
        · subst hua; exact absurd ((mCa v).2 ⟨h2, hu2⟩) h3
        · exact ⟨u, Or.inr ((mCb u).2 ⟨hua, hu1⟩), hu2⟩
    have : p v = hPv.choose := by simp only [p, dif_pos hPv]
    rw [this]; exact hPv.choose_spec
  set cnt : V → ℕ := fun u =>
    (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb ∧ p v = u).card with hcnt
  have posA : 1 ≤ nO (Ca.val.map cnt) + nE (Ca.val.map cnt) := by
    by_contra hc
    apply hna
    intro v
    by_cases h1 : v = b; · subst h1; simp
    by_cases h2 : v = a; · subst h2; have := dist_le1 hab.symm; omega
    by_cases h3 : v ∈ Cb; · have := dist_le1 (hCb v h3); omega
    by_cases h4 : v ∈ Ca; · exact dist_le2 hab.symm (hCa v h4)
    obtain ⟨hq, hqv⟩ := hp v h2 h1 h4 h3
    rcases hq with hq | hq
    · exfalso; apply hc
      refine pos_cls (x := cnt (p v)) (Multiset.mem_map.2 ⟨p v, hq, rfl⟩) ?_
      exact Finset.card_pos.2 ⟨v, by simp [h1, h2, h3, h4]⟩
    · exact dist_le2 (hCb _ hq) hqv
  have posB : 1 ≤ nO (Cb.val.map cnt) + nE (Cb.val.map cnt) := by
    by_contra hc
    apply hnb
    intro v
    by_cases h1 : v = a; · subst h1; simp
    by_cases h2 : v = b; · subst h2; have := dist_le1 hab; omega
    by_cases h3 : v ∈ Ca; · have := dist_le1 (hCa v h3); omega
    by_cases h4 : v ∈ Cb; · exact dist_le2 hab (hCb v h4)
    obtain ⟨hq, hqv⟩ := hp v h1 h2 h3 h4
    rcases hq with hq | hq
    · exact dist_le2 (hCa _ hq) hqv
    · exfalso; apply hc
      refine pos_cls (x := cnt (p v)) (Multiset.mem_map.2 ⟨p v, hq, rfl⟩) ?_
      exact Finset.card_pos.2 ⟨v, by simp [h1, h2, h3, h4]⟩
  set rest := univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb with hrest
  have hV : Fintype.card V = 2 + Ca.card + Cb.card + rest.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset V)) (p := fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb)
    have h2 : (univ.filter fun v => ¬ (v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb)) =
        insert a (insert b (Ca ∪ Cb)) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]; tauto
    rw [h2, card_insert_of_notMem (by simp [hab', haC.1, haC.2]),
      card_insert_of_notMem (by simp [hbC.1, hbC.2]), card_union_of_disjoint hdis] at h1
    rw [card_univ] at h1
    have h3 : rest.card = (univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ∉ Ca ∧ v ∉ Cb).card := rfl
    omega
  have hE := hT.card_edgeFinset
  rcases d5_disp (Ca.val.map cnt) (Cb.val.map cnt) posA posB with h | h
  · obtain ⟨N, hN, f, hf, hb, hd⟩ := cert_label T.Adj a b hab' hab Ca Cb haC hbC hdis hCa hCb p hp h
    have hNr : N = 1 + Ca.card + Cb.card + rest.card := hN
    have hNe : N = T.edgeFinset.card := by omega
    refine ⟨f, hf, fun v => hNe ▸ hb v, fun d hd' => ?_⟩
    rw [Finset.mem_Icc] at hd'
    exact hd d hd'.1 (hNe ▸ hd'.2)
  · have e : (fun u => (univ.filter fun v => v ≠ b ∧ v ≠ a ∧ v ∉ Cb ∧ v ∉ Ca ∧ p v = u).card) = cnt :=
      funext fun u => congrArg Finset.card (Finset.filter_congr (fun v _ => by tauto))
    have er : (univ.filter fun v => v ≠ b ∧ v ≠ a ∧ v ∉ Cb ∧ v ∉ Ca).card = rest.card :=
      congrArg Finset.card (Finset.filter_congr (fun v _ => by tauto))
    obtain ⟨N, hN, f, hf, hb, hd⟩ := cert_label T.Adj b a hab'.symm hab.symm Cb Ca
      ⟨hbC.2, hbC.1⟩ ⟨haC.2, haC.1⟩ hdis.symm hCb hCa p
      (fun v h1 h2 h3 h4 => by
        obtain ⟨hq, hqv⟩ := hp v h2 h1 h4 h3
        exact ⟨hq.symm, hqv⟩) (by rw [e]; exact h)
    have hNe : N = T.edgeFinset.card := by rw [hN, er]; omega
    refine ⟨f, hf, fun v => hNe ▸ hb v, fun d hd' => ?_⟩
    rw [Finset.mem_Icc] at hd'
    exact hd d hd'.1 (hNe ▸ hd'.2)
end D5

section Rosa
open SimpleGraph Finset
open scoped Classical

-- Adapted from reductions/RingelConjecture.ringel_conjecture.R2.H2.R1.lean (@danwahl): Rosa's cyclic shift.
theorem graceful_implies_ringel {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (g : V ↪ Fin (n + 1))
    (hgrace : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let E : Fin (2 * n + 1) ≃ ZMod (2 * n + 1) := ZMod.finEquiv (2 * n + 1)
  let gv : V → ZMod (2 * n + 1) := fun v => ((g v).val : ZMod (2 * n + 1))
  have hgv_inj : Function.Injective gv := by
    intro u v heq
    have hu : (gv u).val = (g u).val := ZMod.val_natCast_of_lt (by have := (g u).isLt; omega)
    have hv : (gv v).val = (g v).val := ZMod.val_natCast_of_lt (by have := (g v).isLt; omega)
    exact g.injective (Fin.ext (by rw [← hu, ← hv, heq]))
  let elen : Sym2 V → ℕ := Sym2.lift ⟨fun u v => if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val,
    fun u v => by
      dsimp only
      by_cases h1 : (g u).val ≤ (g v).val <;> by_cases h2 : (g v).val ≤ (g u).val
      · have : (g u).val = (g v).val := le_antisymm h1 h2
        simp [h1, h2, this]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega⟩
  have helen_mk : ∀ u v : V, elen s(u, v) = if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val :=
    fun _ _ => rfl
  have hcard_ef : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have himg_sub : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) ⊆ T.edgeFinset.image elen := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨u, v, huv, hdiff⟩ := hgrace d
    refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
    rw [helen_mk, if_pos (by omega)]
    omega
  have himg_card : (T.edgeFinset.image elen).card = T.edgeFinset.card := by
    have h1 : (T.edgeFinset.image elen).card ≤ T.edgeFinset.card := Finset.card_image_le
    have h2 : n ≤ (T.edgeFinset.image elen).card := by
      have hc : ((Finset.univ : Finset (Fin n)).image (fun d => d.val + 1)).card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
      rw [← hc]
      exact Finset.card_le_card himg_sub
    omega
  have helen_inj : Set.InjOn elen (T.edgeFinset : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq himg_card
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => E.symm (gv v + E i), fun u v heq => hgv_inj (add_right_cancel (E.symm.injective heq))⟩
  have hEf : ∀ i v, E (f i v) = gv v + E i := fun i v => E.apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      change (T.map (f i)).Adj x y at he1
      change (T.map (f j)).Adj x y at he2
      rw [map_adj] at he1 he2
      rcases he1 with ⟨u₁, v₁, he1_mem, hx1, hy1⟩
      rcases he2 with ⟨u₂, v₂, he2_mem, hx2, hy2⟩
      have hs : s(f i u₁, f i v₁) = s(f j u₂, f j v₂) := by
        rw [hx1, hy1, hx2, hy2]
      have hlt_ord : ∀ a b : V, T.Adj a b → (g a).val ≠ (g b).val := fun a b hab h =>
        T.ne_of_adj hab (g.injective (Fin.ext h))
      have hori : ∀ a b : V, T.Adj a b → ∃ a' b' : V, s(a, b) = s(a', b') ∧ T.Adj a' b' ∧ (g a').val < (g b').val := by
        intro a b hab
        rcases lt_or_gt_of_ne (hlt_ord a b hab) with hlt | hgt
        · exact ⟨a, b, rfl, hab, hlt⟩
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hgt⟩
      obtain ⟨a₁, b₁, hs1, hadj1, hlt1⟩ := hori u₁ v₁ he1_mem
      obtain ⟨a₂, b₂, hs2, hadj2, hlt2⟩ := hori u₂ v₂ he2_mem
      have hs' : s(f i a₁, f i b₁) = s(f j a₂, f j b₂) := by
        have h1 : s(f i u₁, f i v₁) = s(f i a₁, f i b₁) := by
          simpa only [Sym2.map_pair_eq] using congrArg (Sym2.map (f i)) hs1
        have h2 : s(f j u₂, f j v₂) = s(f j a₂, f j b₂) := by
          simpa only [Sym2.map_pair_eq] using congrArg (Sym2.map (f j)) hs2
        exact h1.symm.trans (hs.trans h2)
      let d₁ : ℕ := (g b₁).val - (g a₁).val
      let d₂ : ℕ := (g b₂).val - (g a₂).val
      have hd1_pos : 1 ≤ d₁ := by omega
      have hd1_le : d₁ ≤ n := by have := (g b₁).isLt; omega
      have hd2_pos : 1 ≤ d₂ := by omega
      have hd2_le : d₂ ≤ n := by have := (g b₂).isLt; omega
      have hdiff1 : gv b₁ - gv a₁ = (d₁ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₁]
        rw [← Nat.cast_sub (le_of_lt hlt1)]
      have hdiff2 : gv b₂ - gv a₂ = (d₂ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₂]
        rw [← Nat.cast_sub (le_of_lt hlt2)]
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hEa : gv a₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E hb
        have hdeq : (d₁ : ZMod (2 * n + 1)) = (d₂ : ZMod (2 * n + 1)) := by
          rw [← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ = (gv b₁ + E i) - (gv a₁ + E i) := by abel
            _ = (gv b₂ + E j) - (gv a₂ + E j) := by rw [hEa, hEb]
            _ = gv b₂ - gv a₂ := by abel
        have hd_nat : d₁ = d₂ := by
          have hv1 : ((d₁ : ZMod (2 * n + 1))).val = d₁ := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((d₂ : ZMod (2 * n + 1))).val = d₂ := ZMod.val_natCast_of_lt (by omega)
          rw [← hv1, ← hv2, hdeq]
        have hel_eq : elen s(a₁, b₁) = elen s(a₂, b₂) := by
          rw [helen_mk, helen_mk, if_pos (le_of_lt hlt1), if_pos (le_of_lt hlt2)]
          exact hd_nat
        have hedge_eq : s(a₁, b₁) = s(a₂, b₂) :=
          helen_inj (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj1))
            (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj2)) hel_eq
        rw [Sym2.eq_iff] at hedge_eq
        rcases hedge_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij (E.injective (add_left_cancel hEa))
        · omega
      · have hEa : gv a₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E hb
        have hsum0 : ((d₁ + d₂ : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, ← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ + (gv b₂ - gv a₂)
              = (gv b₁ + E i) - (gv a₁ + E i) + ((gv b₂ + E j) - (gv a₂ + E j)) := by abel
            _ = (gv a₂ + E j) - (gv b₂ + E j) + ((gv b₂ + E j) - (gv a₂ + E j)) := by rw [hEa, hEb]
            _ = 0 := by abel
        have hval := congrArg ZMod.val hsum0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
  · ext x y
    simp only [iSup_adj, map_adj, top_adj]
    constructor
    · rintro ⟨i, u, v, huv, rfl, rfl⟩
      exact fun heq => T.ne_of_adj huv ((f i).injective heq)
    · intro hxy
      let d : ZMod (2 * n + 1) := E y - E x
      have hd_ne : d ≠ 0 := fun h => hxy (E.injective (sub_eq_zero.mp h).symm)
      have hd_pos : 0 < d.val := by
        by_contra h
        exact hd_ne ((ZMod.val_eq_zero d).mp (by omega))
      have hd_lt : d.val < 2 * n + 1 := d.val_lt
      by_cases hle : d.val ≤ n
      · obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d.val - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E x - gv u)
        refine ⟨i, u, v, huv, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have : (g v).val - (g u).val = d.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          calc gv v + (E x - gv u) = (gv v - gv u) + E x := by abel
            _ = (E y - E x) + E x := by rw [hgv_diff]
            _ = E y := by abel
      · let d' : ℕ := 2 * n + 1 - d.val
        have hd'_pos : 1 ≤ d' := by omega
        have hd'_le : d' ≤ n := by omega
        obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d' - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E y - gv u)
        refine ⟨i, v, u, huv.symm, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = -d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have h1 : (g v).val - (g u).val = d' := by omega
            rw [h1]
            have hsum : ((d' + d.val : ℕ) : ZMod (2 * n + 1)) = 0 := by
              rw [show d' + d.val = 2 * n + 1 by omega]
              exact ZMod.natCast_self (2 * n + 1)
            rw [Nat.cast_add, ZMod.natCast_zmod_val] at hsum
            exact eq_neg_of_add_eq_zero_left hsum
          calc gv v + (E y - gv u) = (gv v - gv u) + E y := by abel
            _ = -(E y - E x) + E y := by rw [hgv_diff]
            _ = E x := by abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel

/-- An `Icc`-graceful labelling gives the embedding form used by `graceful_implies_ringel`. -/
theorem ringel_of_icc {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (n : ℕ) (hn : T.edgeSet.ncard = n) (f : V → ℕ) (hf : Function.Injective f)
    (hb : ∀ v, f v ≤ T.edgeFinset.card)
    (hd : ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) :
    ∃ F : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (F i)).edgeSet (T.map (F j)).edgeSet) ∧
      ⨆ i, T.map (F i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  have hm : T.edgeFinset.card = n := by
    rw [← hn, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let g : V ↪ Fin (n + 1) := ⟨fun v => ⟨f v, by have := hb v; omega⟩,
    fun u v h => hf (by simpa using congrArg Fin.val h)⟩
  have : DecidableEq V := Classical.decEq V
  refine graceful_implies_ringel T n hn g (fun d => ?_)
  obtain ⟨x, y, hxy, hdist⟩ := hd (d.val + 1) (Finset.mem_Icc.2 ⟨by omega, by have := d.isLt; omega⟩)
  rw [Nat.dist] at hdist
  by_cases h : f x ≤ f y
  · refine ⟨x, y, hxy, ?_⟩
    show f x + (d.val + 1) = f y
    omega
  · refine ⟨y, x, hxy.symm, ?_⟩
    show f y + (d.val + 1) = f x
    omega

end Rosa

/-- Diameter exactly six: radius three, no central edge. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    (¬ ∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2) →
    ∀ n : ℕ, 6 ≤ n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- Radius at least four. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
    ∀ n : ℕ, 6 ≤ n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem main : H1 → H2 → OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 V _ T hT hcat hr2 n hn6 hn
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hr3 : ∃ c : V, ∀ v : V, T.dist c v ≤ 3
  · by_cases hce : ∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2
    · obtain ⟨a, b, hab, hcov⟩ := hce
      obtain ⟨f, hf, hb, hd⟩ := D5.d5_graceful T hT a b hab hcov
        (fun h => hr2 ⟨b, h⟩) (fun h => hr2 ⟨a, h⟩)
      exact ringel_of_icc T n hn f hf hb hd
    · exact h1 T hT hcat hr2 hr3 hce n hn6 hn
  · exact h2 T hT hcat hr3 n hn6 hn

end OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H2_R1

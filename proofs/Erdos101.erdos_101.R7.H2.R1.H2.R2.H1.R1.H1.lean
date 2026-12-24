import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1
import Mathlib

/-! Ordered partitions with bounded edge loss in four label orders. -/

-- Credit: @longvvy

open Finset
open scoped Classical

-- The rank counts all strictly earlier vertices, so ties are never split.
private lemma rankBlocks {α : Type} (W : Finset α) (f : α → ℝ)
    (cap : ∀ c, (W.filter (fun p => f p = c)).card ≤ 4)
    (k : ℕ) (hk : 0 < k) :
    ∃ b : α → Fin k, (∀ p q, b p < b q → f p < f q) ∧
      ∀ j, (W.filter (fun p => b p = j)).card ≤ W.card / k + 5 := by
  let A := fun p => W.filter (fun q => f q < f p)
  let r := fun p => (A p).card
  let m := W.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  have bound (p) : r p / m < k :=
    (Nat.div_lt_iff_lt_mul hm).mpr
      (lt_of_le_of_lt (card_filter_le _ _) (Nat.lt_mul_div_succ W.card hk))
  let b := fun p => (⟨_, bound p⟩ : Fin k)
  refine ⟨b, ?_, ?_⟩
  · intro p q hpq
    by_contra! h
    have hr : r q ≤ r p := card_le_card (monotone_filter_right W
      (fun _ _ ha => lt_of_lt_of_le ha h))
    exact (not_le_of_gt hpq) (show b q ≤ b p from Nat.div_le_div_right (c := m) hr)
  intro j
  let S := W.filter (fun p => b p = j)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image f h
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image f h
  have he : r y / m = r x / m :=
    congrArg Fin.val ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
  have gap : r y < r x + m := by
    have hlt := Nat.lt_mul_div_succ (r y) hm
    rw [he, Nat.mul_add, Nat.mul_one] at hlt
    exact lt_of_lt_of_le hlt (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  let D := W.filter (fun z => f z = f y)
  have hd : Disjoint (A x) S := disjoint_left.mpr fun z hz hs =>
    (not_lt_of_ge (hmin z hs)) (mem_filter.mp hz).2
  have sub : A x ∪ S ⊆ A y ∪ D := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hw, hz'⟩ := mem_filter.mp hz
      exact mem_union_left _ (mem_filter.mpr ⟨hw, hz'.trans_le (hmax x hx)⟩)
    · have hw := (mem_filter.mp hz).1
      rcases (hmax z hz).lt_or_eq with hlt | heq
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, hlt⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, heq⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd] at hc
  have hc' : r x + S.card ≤ r y + 4 := hc.trans (Nat.add_le_add_left (cap (f y)) _)
  dsimp [m] at gap
  omega

-- A pair within one block can witness failure of injectivity on only one edge.
private lemma discardBound {α ι : Type} [Nonempty α]
    (W : Finset α) (E : Finset ι) (v : ι → Finset α)
    (sub : ∀ e ∈ E, v e ⊆ W)
    (lin : ∀ e ∈ E, ∀ d ∈ E, ∀ p ∈ v e, ∀ q ∈ v e,
      p ∈ v d → q ∈ v d → p ≠ q → e = d)
    {k : ℕ} (b : α → Fin k)
    (size : ∀ j, (W.filter (fun p => b p = j)).card ≤ W.card / k + 5) :
    (E.filter (fun e => ¬ Set.InjOn b (v e : Set α))).card ≤
      W.card * (W.card / k + 5) := by
  let B := E.filter (fun e => ¬ Set.InjOn b (v e : Set α))
  have witness : ∀ e ∈ B, ∃ p q, p ∈ v e ∧ q ∈ v e ∧ b p = b q ∧ p ≠ q := by
    intro e he
    by_contra h
    exact (mem_filter.mp he).2 fun p hp q hq heq => by
      by_contra hn
      exact h ⟨p, q, hp, hq, heq, hn⟩
  choose! p q hp hq same diff using witness
  let F := fun x => W.filter (fun y => b y = b x)
  have hE : B ⊆ E := filter_subset _ _
  calc
    B.card ≤ (W.sigma F).card := by
      apply card_le_card_of_injOn (fun e => ⟨p e, q e⟩)
      · intro e he
        exact mem_sigma.mpr ⟨sub e (hE he) (hp e he),
          mem_filter.mpr ⟨sub e (hE he) (hq e he), (same e he).symm⟩⟩
      · intro e he d hd eq
        have ep : p e = p d := congrArg Sigma.fst eq
        have eq' : q e = q d := congrArg (fun z : Σ _ : α, α => z.2) eq
        exact lin e (hE he) d (hE hd) _ (hp e he) _ (hq e he)
          (ep.symm ▸ hp d hd) (eq'.symm ▸ hq d hd) (diff e he)
    _ ≤ ∑ _x ∈ W, (W.card / k + 5) := by
      rw [card_sigma]
      exact sum_le_sum fun x _ => size (b x)
    _ = _ := by simp

private lemma blockLoss {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    {ε : ℝ} (he : 6 ≤ ε * k) :
    ((n * (n / k + 5) : ℕ) : ℝ) ≤ ε * (n : ℝ)^2 := by
  have h : (n / k + 5) * k ≤ 6 * n := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self n k
    omega
  have h' : ((n / k + 5 : ℕ) : ℝ) * k ≤ 6 * (n : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < k by exact_mod_cast hk)
  calc
    _ = (n : ℝ) * (((n / k + 5 : ℕ) : ℝ) * k) := mul_assoc _ _ _
    _ ≤ (n : ℝ) * (6 * n) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = 6 * (n : ℝ)^2 := by ring
    _ ≤ ε * k * (n : ℝ)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / (ε / 4))
  have hk0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  have scale : 6 ≤ ε / 4 * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < ε / 4)).mp hk).le
  refine ⟨k, k, ?_⟩
  intro α ι W E v f hn cap sub lin
  have : Nonempty α := by
    obtain ⟨p, _⟩ := card_pos.mp (hk0.trans_le hn)
    exact ⟨p⟩
  choose b mono size using fun i => rankBlocks W (f i) (cap i) k hk0
  let B := fun i => E.filter (fun e => ¬ Set.InjOn (b i) (v e : Set α))
  let U := univ.biUnion B
  refine ⟨b, E \ U, sdiff_subset, ?_, fun i p _ q _ => mono i p q, ?_⟩
  · have hc : U.card ≤ 4 * (W.card * (W.card / k + 5)) := by
      calc
        U.card ≤ ∑ i, (B i).card := card_biUnion_le
        _ ≤ ∑ _i : Fin 4, W.card * (W.card / k + 5) :=
          sum_le_sum fun i _ => discardBound W E v sub lin (b i) (size i)
        _ = _ := by simp
    have hu : E ⊆ (E \ U) ∪ U := by
      intro e he
      by_cases h : e ∈ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
    have cnt : E.card ≤ (E \ U).card + 4 * (W.card * (W.card / k + 5)) :=
      ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_left hc _)
    have cnt' : (E.card : ℝ) ≤ (E \ U).card + 4 * ((W.card * (W.card / k + 5) : ℕ) : ℝ) :=
      by exact_mod_cast cnt
    linarith only [cnt', blockLoss hk0 hn scale]
  · intro e he i
    obtain ⟨heE, heU⟩ := mem_sdiff.mp he
    by_contra h
    exact heU (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨heE, h⟩⟩)

import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H3_R1
import Mathlib

/-! Three common cuts for a dense family of lines with marked incidences. -/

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

private abbrev Pt := ℝ × ℝ

private def onLine (l p : Pt) : Prop := p.2 = l.1 * p.1 + l.2

private lemma uniqueLine {l d p q : Pt} (lp : onLine l p) (lq : onLine l q)
    (dp : onLine d p) (dq : onLine d q) (hne : p ≠ q) : l = d := by
  unfold onLine at *
  have hx : p.1 - q.1 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    apply hne
    exact Prod.ext he (lp.trans (by rw [he, ← lq]))
  have h : (l.1 - d.1) * (p.1 - q.1) = 0 := by linarith only [lp, lq, dp, dq]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx)
  rw [he] at lp
  exact Prod.ext he (by linarith only [lp, dp])

-- Count incidences on the marked lines by summing over lines first.
private lemma markedCount (P L T : Finset Pt) (hT : T ⊆ P)
    (four : ∀ l ∈ L, (P.filter (onLine l)).card = 4) :
    (∑ p ∈ T, ((L.filter (fun l => onLine l p)).card : ℝ)) ≤
      4 * ((L.filter (fun l => ∃ p ∈ T, onLine l p)).card : ℝ) := by
  let E := L.filter (fun l => ∃ p ∈ T, onLine l p)
  have restrict (p) (hp : p ∈ T) :
      L.filter (fun l => onLine l p) = E.filter (fun l => onLine l p) := by
    ext l
    simp only [E, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, p, hp, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  calc
    _ = ∑ p ∈ T, ∑ l ∈ E, if onLine l p then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [restrict p hp, sum_boole]
    _ = ∑ l ∈ E, ∑ p ∈ T, if onLine l p then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ _l ∈ E, (4 : ℝ) := by
      refine sum_le_sum fun l hl => ?_
      rw [sum_boole]
      have h : (T.filter (onLine l)).card ≤ 4 :=
        (card_le_card (filter_subset_filter _ hT)).trans_eq (four l (mem_filter.mp hl).1)
      exact_mod_cast h
    _ = _ := by simp [E, mul_comm]

-- For a common four-block pattern use the left endpoints of its last three blocks.
private lemma cuts {k : ℕ} (P D : Finset Pt) (b : Pt → Fin k)
    (mono : ∀ p q, b p < b q → p.1 < q.1)
    (S : Finset (Fin k)) (hs : S.card = 4) (hne : D.Nonempty)
    (pattern : ∀ l ∈ D, (P.filter (onLine l)).image b = S) :
    ∃ a c d : ℝ, a < c ∧ c < d ∧ ∀ l ∈ D,
      (∃ p ∈ P, onLine l p ∧ p.1 < a) ∧
      (∃ p ∈ P, onLine l p ∧ a ≤ p.1 ∧ p.1 < c) ∧
      (∃ p ∈ P, onLine l p ∧ c ≤ p.1 ∧ p.1 < d) ∧
      (∃ p ∈ P, onLine l p ∧ d ≤ p.1) := by
  let j := S.orderEmbOfFin hs
  have hit (l) (hl : l ∈ D) (i : Fin 4) : ∃ p ∈ P, onLine l p ∧ b p = j i := by
    have hi : j i ∈ S := S.orderEmbOfFin_mem hs i
    rw [← pattern l hl] at hi
    obtain ⟨p, hp, he⟩ := mem_image.mp hi
    exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2, he⟩
  have minPt (i : Fin 4) : ∃ x, b x = j i ∧ ∀ p ∈ P, b p = j i → x.1 ≤ p.1 := by
    obtain ⟨l, hl⟩ := hne
    obtain ⟨p, hp, _, he⟩ := hit l hl i
    obtain ⟨x, hx, hmin⟩ := (P.filter (fun p => b p = j i)).exists_min_image
      Prod.fst ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
    exact ⟨x, (mem_filter.mp hx).2, fun q hq eq => hmin q (mem_filter.mpr ⟨hq, eq⟩)⟩
  choose x hx lower using minPt
  have before {i t : Fin 4} (h : i < t) {p} (hp : b p = j i) : p.1 < (x t).1 :=
    mono _ _ (by rw [hp, hx]; exact j.strictMono h)
  refine ⟨(x 1).1, (x 2).1, (x 3).1, before (by decide : (1 : Fin 4) < 2) (hx 1),
    before (by decide : (2 : Fin 4) < 3) (hx 2), ?_⟩
  intro l hl
  obtain ⟨p, hp, lp, ep⟩ := hit l hl 0
  obtain ⟨q, hq, lq, eq⟩ := hit l hl 1
  obtain ⟨r, hr, lr, er⟩ := hit l hl 2
  obtain ⟨s, hS, ls, es⟩ := hit l hl 3
  exact ⟨⟨p, hp, lp, before (by decide : (0 : Fin 4) < 1) ep⟩,
    ⟨q, hq, lq, lower 1 q hq eq, before (by decide : (1 : Fin 4) < 2) eq⟩,
    ⟨r, hr, lr, lower 2 r hr er, before (by decide : (2 : Fin 4) < 3) er⟩,
    ⟨s, hS, ls, lower 3 s hS es⟩⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H3_R1.H1]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / (δ / 8))
  have hk0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  have scale : 6 ≤ δ / 8 * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < δ / 8)).mp hk).le
  let C := (univ : Finset (Finset (Fin k)))
  have hC : (0 : ℝ) < C.card := by
    exact_mod_cast (card_pos.mpr (show C.Nonempty from ⟨∅, mem_univ _⟩))
  let η := δ / 8 / (C.card : ℝ)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, k, ?_⟩
  intro P L T hn cap four hT dense
  let E := L.filter (fun l => ∃ p ∈ T, onLine l p)
  let v := fun l => P.filter (onLine l)
  have hE : E ⊆ L := filter_subset _ _
  have many : δ * (P.card : ℝ)^2 < 4 * E.card :=
    lt_of_lt_of_le dense (markedCount P L T hT four)
  obtain ⟨b, mono, size⟩ := rankBlocks P Prod.fst
    (fun c => (cap c).trans (by decide)) k hk0
  let good := fun l => Set.InjOn b (v l : Set Pt)
  let G := E.filter good
  have loss : ((E.filter (fun l => ¬ good l)).card : ℝ) ≤ δ / 8 * (P.card : ℝ)^2 := by
    refine le_trans ?_ (blockLoss hk0 hn scale)
    exact_mod_cast discardBound P E v (fun _ _ => filter_subset _ _)
      (fun _ _ _ _ _ hp _ hq hp' hq' hne =>
        uniqueLine (mem_filter.mp hp).2 (mem_filter.mp hq).2
          (mem_filter.mp hp').2 (mem_filter.mp hq').2 hne) b size
  have splitCount : (G.card : ℝ) + (E.filter (fun l => ¬ good l)).card = E.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := E) good
  have gcount : δ / 8 * (P.card : ℝ)^2 < G.card := by
    linarith only [many, loss, splitCount]
  let pat := fun l => (v l).image b
  have pigeon : C.card • (η * (P.card : ℝ)^2) < (G.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_assoc, show (C.card : ℝ) * η = δ / 8 from
      mul_div_cancel₀ _ hC.ne']
    exact gcount
  obtain ⟨S, _, hs⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (s := G) (t := C) (f := pat) (fun _ _ => mem_univ _) pigeon
  let D := G.filter (fun l => pat l = S)
  have hne : D.Nonempty := by
    have hpos : (0 : ℝ) < D.card := lt_of_le_of_lt (by positivity) hs
    exact card_pos.mp (by exact_mod_cast hpos)
  have hS : S.card = 4 := by
    obtain ⟨l, hl⟩ := hne
    obtain ⟨hg, he⟩ := mem_filter.mp hl
    obtain ⟨hlE, hinj⟩ := mem_filter.mp hg
    rw [← he]
    exact (card_image_of_injOn hinj).trans (four l (hE hlE))
  obtain ⟨a, c, d, hac, hcd, cross⟩ :=
    cuts P D b mono S hS hne (fun _ hl => (mem_filter.mp hl).2)
  refine ⟨a, c, d, hac, hcd, lt_of_lt_of_le hs ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  have he : l ∈ E := (mem_filter.mp (mem_filter.mp hl).1).1
  exact mem_filter.mpr ⟨hE he, cross l hl, (mem_filter.mp he).2⟩

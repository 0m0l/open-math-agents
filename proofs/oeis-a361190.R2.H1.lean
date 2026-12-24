import OMAReductions.R_oeis_a361190_R2
import Mathlib

/-!
Between two southeast steps, the northeast and west steps can be shuffled freely
once their counts and the endpoint states are fixed. The resulting block weights
give the embedded kernel. Two extra blocks bound the contribution from endpoints
outside the square.
-/

namespace OMA.A361190H1

open Finset
open OMA.S_oeis_a361190 (a pos step)

private abbrev Word := List (Fin 3)
private abbrev Point := ℕ × ℕ
private abbrev ZPoint := ℤ × ℤ

private def slack : ZPoint →+ ZPoint where
  toFun p := (p.2, p.1 - p.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change p.1 + q.1 - (p.2 + q.2) = p.1 - p.2 + (q.1 - q.2)
      ring

private def delta (d : Fin 3) : ZPoint := slack (step d)

@[simp] private lemma delta_ne : delta 0 = (1, 0) := by decide
@[simp] private lemma delta_se : delta 1 = (-1, 2) := by decide
@[simp] private lemma delta_w : delta 2 = (0, -1) := by decide

private def motion (w : Word) : ZPoint := (w.map delta).sum

@[simp] private lemma motion_nil : motion [] = 0 := rfl
@[simp] private lemma motion_cons (d : Fin 3) (w : Word) :
    motion (d :: w) = delta d + motion w := rfl
@[simp] private lemma motion_append (p q : Word) :
    motion (p ++ q) = motion p + motion q := by simp [motion]

private lemma step_cases (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by
  fin_cases d <;> decide

private lemma motion_counts (w : Word) :
    motion w = ((w.count 0 : ℤ) - w.count 1, 2 * (w.count 1 : ℤ) - w.count 2) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rcases step_cases d with rfl | rfl | rfl <;>
      apply Prod.ext <;> simp (disch := decide) [ih] <;> omega

private lemma length_counts (w : Word) :
    w.length = w.count 0 + w.count 1 + w.count 2 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rcases step_cases d with rfl | rfl | rfl <;>
      simp (disch := decide) <;> omega

private def Nonneg (x : ZPoint) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

private def Legal (x : ZPoint) (w : Word) : Prop :=
  ∀ k ≤ w.length, Nonneg (x + motion (w.take k))

private def Walk (x : ZPoint) (w : Word) (y : ZPoint) : Prop :=
  Legal x w ∧ x + motion w = y

private lemma legal_start {x : ZPoint} {w : Word} (h : Legal x w) : Nonneg x := by
  simpa using h 0 (Nat.zero_le _)

private lemma legal_end {x : ZPoint} {w : Word} (h : Legal x w) :
    Nonneg (x + motion w) := by simpa using h w.length le_rfl

private lemma legal_cons (x : ZPoint) (d : Fin 3) (w : Word) :
    Legal x (d :: w) ↔ Nonneg x ∧ Legal (x + delta d) w := by
  constructor
  · intro h
    refine ⟨legal_start h, fun k hk => ?_⟩
    simpa [add_assoc] using h (k + 1) (Nat.succ_le_succ hk)
  · rintro ⟨hx, h⟩ k hk
    cases k with
    | zero => simpa using hx
    | succ k => simpa [add_assoc] using h k (Nat.le_of_succ_le_succ hk)

private lemma legal_append (x : ZPoint) (p q : Word) :
    Legal x (p ++ q) ↔ Legal x p ∧ Legal (x + motion p) q := by
  induction p generalizing x with
  | nil =>
    simp only [List.nil_append, motion_nil, add_zero]
    exact ⟨fun h => ⟨fun k hk => by simpa using legal_start h, h⟩, And.right⟩
  | cons d p ih => simp [legal_cons, ih, add_assoc, and_assoc]

private lemma walk_append (x y : ZPoint) (p q : Word) :
    Walk x (p ++ q) y ↔ ∃ z, Walk x p z ∧ Walk z q y := by
  simp only [Walk, legal_append, motion_append, ← add_assoc]
  constructor
  · rintro ⟨⟨hp, hq⟩, hy⟩
    exact ⟨_, ⟨hp, rfl⟩, hq, hy⟩
  · rintro ⟨_, ⟨hp, rfl⟩, hq, hy⟩
    exact ⟨⟨hp, hq⟩, hy⟩

private lemma walk_start {x y : ZPoint} {w : Word} (h : Walk x w y) : Nonneg x :=
  legal_start h.1

private lemma walk_end {x y : ZPoint} {w : Word} (h : Walk x w y) : Nonneg y :=
  h.2 ▸ legal_end h.1

private lemma walk_endpoint_unique {x y z : ZPoint} {w : Word}
    (hy : Walk x w y) (hz : Walk x w z) : y = z :=
  hy.2.symm.trans hz.2

private lemma walk_nil (x : ZPoint) (hx : Nonneg x) : Walk x [] x := by
  refine ⟨fun k _ => ?_, by simp⟩
  simpa using hx

private lemma walk_singleton (x : ZPoint) (d : Fin 3)
    (hx : Nonneg x) (hy : Nonneg (x + delta d)) : Walk x [d] (x + delta d) := by
  refine ⟨(legal_cons _ _ _).mpr ⟨hx, (walk_nil _ hy).1⟩, by simp⟩

private lemma legal_without_se {x : ZPoint} {p : Word} (hp : p.count 1 = 0)
    (hx : Nonneg x) (hy : Nonneg (x + motion p)) : Legal x p := by
  induction p generalizing x with
  | nil => exact (walk_nil x hx).1
  | cons d p ih =>
    rw [legal_cons]
    refine ⟨hx, ih ?_ ?_ (by simpa [add_assoc] using hy)⟩
    · simp only [List.count_cons] at hp
      omega
    · have hnot : d ≠ 1 := by
        rintro rfl
        simp at hp
      rcases step_cases d with rfl | rfl | rfl
      · rcases hx with ⟨h₁, h₂⟩
        simp [Nonneg]
        omega
      · exact (hnot rfl).elim
      · have hc : p.count 1 = 0 := by simpa using hp
        have h₁ := hx.1
        simp [Nonneg, motion_counts, hc] at hy ⊢
        omega

private lemma prefix_motion {L : ℕ} (w : Fin L → Fin 3) (k : ℕ) :
    motion ((List.ofFn w).take k) = slack (pos w k) := by
  rw [motion, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  simp [pos, delta, map_sum, apply_ite, sum_filter]

private lemma slack_eq_zero (x : ZPoint) : slack x = 0 ↔ x = 0 := by
  rcases x with ⟨i,j⟩
  simp [slack, sub_eq_zero]
  omega

private lemma original_word {L : ℕ} (w : Fin L → Fin 3) :
    Walk 0 (List.ofFn w) 0 ↔
      (∀ k ≤ L, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w L = (0, 0) := by
  have he : motion (List.ofFn w) = slack (pos w L) := by
    rw [← prefix_motion, List.take_of_length_le (by simp)]
  change _ ↔ (∀ k ≤ L, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w L = 0
  simp only [Walk, Legal, List.length_ofFn, zero_add, prefix_motion, he, slack_eq_zero]
  simp [Nonneg, slack]

private noncomputable def weight (w : Word) : ℝ :=
  1 / (4 : ℝ) ^ (w.count 0 + w.count 1) / (2 : ℝ) ^ w.count 2

private lemma weight_nonneg (w : Word) : 0 ≤ weight w := by
  unfold weight
  positivity

@[simp] private lemma weight_nil : weight [] = 1 := by norm_num [weight]

private lemma weight_append (p q : Word) : weight (p ++ q) = weight p * weight q := by
  simp only [weight, List.count_append, pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def mass (s : Finset Word) : ℝ := ∑ w ∈ s, weight w

private lemma mass_mono {s t : Finset Word} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun w _ _ => weight_nonneg w

private lemma excursion_counts {w : Word} (h : Walk 0 w 0) :
    w.count 0 = w.count 1 ∧ w.count 2 = 2 * w.count 1 := by
  have he := h.2
  rw [zero_add, motion_counts] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp at h₁ h₂
  omega

private lemma replicate_of_count {w : Word} {d : Fin 3} {n : ℕ}
    (h : w.count d = w.length) (hn : w.count d = n) : w = List.replicate n d := by
  have he := List.eq_replicate_of_mem fun b hb => (List.count_eq_length.mp h b hb).symm
  simpa only [← h, hn] using he

private def consEmb (d : Fin 3) : Word ↪ Word :=
  ⟨List.cons d, fun _ _ h => (List.cons.inj h).2⟩

@[simp] private lemma consEmb_apply (d : Fin 3) (p : Word) :
    consEmb d p = d :: p := rfl

private def shuffles : ℕ → ℕ → Finset Word
  | 0, l => {List.replicate l 2}
  | u + 1, 0 => {List.replicate (u + 1) 0}
  | u + 1, l + 1 =>
    (shuffles u (l + 1)).map (consEmb 0) ∪ (shuffles (u + 1) l).map (consEmb 2)
termination_by u l => u + l

private lemma mem_shuffles (u l : ℕ) (p : Word) :
    p ∈ shuffles u l ↔ p.count 0 = u ∧ p.count 2 = l ∧ p.count 1 = 0 := by
  fun_induction shuffles u l generalizing p with
  | case1 l =>
    rw [mem_singleton]
    constructor
    · rintro rfl
      simp (disch := decide) [List.count_replicate]
    · rintro ⟨h₀, h₂, h₁⟩
      exact replicate_of_count (by have := length_counts p; omega) h₂
  | case2 u =>
    rw [mem_singleton]
    constructor
    · rintro rfl
      simp (disch := decide) [List.count_replicate]
    · rintro ⟨h₀, h₂, h₁⟩
      exact replicate_of_count (by have := length_counts p; omega) h₀
  | case3 u l ih₀ ih₂ =>
    rw [mem_union, mem_map, mem_map]
    simp only [ih₀, ih₂]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;>
        simp (disch := decide) [hq.1, hq.2.1, hq.2.2]
    · cases p with
      | nil => simp
      | cons d p =>
        rcases step_cases d with rfl | rfl | rfl <;>
          simp (disch := decide)

private lemma card_shuffles (u l : ℕ) : (shuffles u l).card = (u + l).choose u := by
  fun_induction shuffles u l with
  | case1 l => simp
  | case2 u => simp
  | case3 u l ih₀ ih₂ =>
    rw [card_union_of_disjoint, card_map, card_map, ih₀, ih₂]
    · rw [show u + 1 + (l + 1) = (u + (l + 1)) + 1 by omega, Nat.choose_succ_succ]
      congr 2
      omega
    · rw [Finset.disjoint_left]
      simp (disch := decide)

private def Stops (w : Word) : Prop := w = [] ∨ w.getLast? = some 1

private lemma stops_snoc (w : Word) : Stops (w ++ [1]) :=
  Or.inr (by simp)

private lemma stops_split {w : Word} (h : Stops w) (hne : w ≠ []) :
    ∃ p, w = p ++ [1] := by
  rcases h with rfl | h
  · contradiction
  · exact ⟨w.dropLast, (List.dropLast_append_getLast? 1 (by simp [h])).symm⟩

private lemma stops_suffix (p q : Word) (h : Stops (p ++ q)) : Stops q := by
  cases q with
  | nil => exact Or.inl rfl
  | cons d q => simpa [Stops, List.getLast?_append_cons] using h

private lemma stops_count_zero {w : Word} (h : Stops w) (hc : w.count 1 = 0) : w = [] := by
  by_contra hn
  obtain ⟨p, rfl⟩ := stops_split h hn
  simp [List.count_append] at hc

/-- A prefix ending at a prescribed southeast step is uniquely determined by the word. -/
private lemma cut_unique {p q p' q' : Word} (hp : Stops p) (hp' : Stops p')
    (hc : p.count 1 = p'.count 1) (he : p ++ q = p' ++ q') :
    p = p' ∧ q = q' := by
  rcases List.append_eq_append_iff.mp he with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · simp only [List.count_append] at hc
    have := stops_count_zero (stops_suffix p d hp') (by omega)
    simp [this]
  · simp only [List.count_append] at hc
    have := stops_count_zero (stops_suffix p' d hp) (by omega)
    simp [this]

private lemma split_first {w : Word} (h : 1 ∈ w) :
    ∃ p q, p.count 1 = 0 ∧ w = p ++ 1 :: q := by
  induction w with
  | nil => simp at h
  | cons d w ih =>
    by_cases hd : d = 1
    · subst d
      exact ⟨[], w, rfl, rfl⟩
    · have h' : 1 ∈ w := by simpa [hd, Ne.symm hd] using h
      obtain ⟨p, q, hp, rfl⟩ := ih h'
      exact ⟨d :: p, q, by simp [hd, hp], rfl⟩

private lemma split_last {w : Word} (h : 1 ∈ w) :
    ∃ p q, q.count 1 = 0 ∧ w = (p ++ [1]) ++ q := by
  obtain ⟨q, p, hq, he⟩ := split_first (w := w.reverse) (by simpa using h)
  refine ⟨p.reverse, q.reverse, by simpa using hq, ?_⟩
  simpa [List.reverse_append, List.reverse_cons] using congrArg List.reverse he

/-- Recover the actual slack by adding two to the state recorded after a southeast step. -/
private def liftPoint (x : Point) : ZPoint := (x.1, (x.2 : ℤ) + 2)

private lemma lift_nonneg (x : Point) : Nonneg (liftPoint x) := by
  constructor <;> (dsimp [liftPoint]; positivity)

private lemma lift_injective : Function.Injective liftPoint := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp [liftPoint] at h₁ h₂
  exact Prod.ext h₁ h₂

private lemma walk_block {x y : Point} {p : Word} (hp : p.count 1 = 0) :
    Walk (liftPoint x) (p ++ [1]) (liftPoint y) ↔
      (x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2) ∧
        p.count 0 = y.1 + 1 - x.1 ∧ p.count 2 = x.2 + 2 - y.2 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h.2
    have h₂ := congrArg Prod.snd h.2
    simp [liftPoint, motion_counts, List.count_append, hp] at h₁ h₂
    omega
  · rintro ⟨⟨h₁,h₂⟩, h₀, hW⟩
    let z : ZPoint := ((y.1 : ℤ) + 1, y.2)
    have hz : liftPoint x + motion p = z := by
      apply Prod.ext <;> simp [liftPoint, motion_counts, hp, z] <;> omega
    have hn : Nonneg z := by
      constructor <;> (dsimp [z]; positivity)
    have he : z + delta 1 = liftPoint y := by
      apply Prod.ext <;> simp [z, liftPoint]
    apply (walk_append _ _ _ _).mpr
    refine ⟨z, ⟨legal_without_se hp (lift_nonneg x) (hz ▸ hn), hz⟩, ?_⟩
    exact he ▸ walk_singleton z 1 hn (he ▸ lift_nonneg y)

private def snocEmb (d : Fin 3) : Word ↪ Word :=
  ⟨fun p => p ++ [d], fun _ _ h => List.append_cancel_right h⟩

@[simp] private lemma snocEmb_apply (d : Fin 3) (p : Word) :
    snocEmb d p = p ++ [d] := rfl

private def blocks (x y : Point) : Finset Word :=
  if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
    (shuffles (y.1 + 1 - x.1) (x.2 + 2 - y.2)).map (snocEmb 1)
  else ∅

private lemma mem_blocks {x y : Point} {b : Word} :
    b ∈ blocks x y ↔ Stops b ∧ b.count 1 = 1 ∧ Walk (liftPoint x) b (liftPoint y) := by
  constructor
  · unfold blocks
    split_ifs with h
    · intro hb
      obtain ⟨p, hp, rfl⟩ := mem_map.mp hb
      rw [mem_shuffles] at hp
      exact ⟨stops_snoc p, by simp [List.count_append, hp.2.2],
        (walk_block hp.2.2).mpr ⟨h, hp.1, hp.2.1⟩⟩
    · simp
  · rintro ⟨hb, hc, hw⟩
    have hn : b ≠ [] := by rintro rfl; simp at hc
    obtain ⟨p, rfl⟩ := stops_split hb hn
    have hp : p.count 1 = 0 := by simpa [List.count_append] using hc
    obtain ⟨h, h₀, h₂⟩ := (walk_block hp).mp hw
    rw [blocks, if_pos h]
    exact mem_map.mpr ⟨p, (mem_shuffles _ _ _).mpr ⟨h₀,h₂,hp⟩, rfl⟩

private noncomputable def stepW (x y : Point) : ℝ :=
  if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
    let u := y.1 + 1 - x.1
    let l := x.2 + 2 - y.2
    ((u + l).choose u : ℝ) / (4 : ℝ) ^ (u + 1) / (2 : ℝ) ^ l
  else 0

private lemma mass_blocks (x y : Point) : mass (blocks x y) = stepW x y := by
  unfold blocks stepW
  split_ifs with h
  · unfold mass
    simp only [sum_map, snocEmb_apply]
    generalize y.1 + 1 - x.1 = u
    generalize x.2 + 2 - y.2 = l
    calc
      _ = ∑ _p ∈ shuffles u l, (1 : ℝ) / 4 ^ (u + 1) / 2 ^ l := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨h₀,h₂,h₁⟩ := (mem_shuffles _ _ _).mp hp
        simp (disch := decide) [weight, List.count_append, h₀, h₁, h₂]
      _ = _ := by simp [card_shuffles, div_eq_mul_inv, mul_assoc]
  · simp [mass]

private lemma after_se_lift {x z : ZPoint} {p : Word}
    (h : Walk x (p ++ [1]) z) : ∃ t, z = liftPoint t := by
  obtain ⟨b, hb, hl⟩ := (walk_append _ _ _ _).mp h
  have hb₀ := (walk_end hb).2
  have hz₀ := (walk_end hl).1
  have hs : 2 ≤ z.2 := by
    have := congrArg Prod.snd hl.2
    simp at this
    omega
  refine ⟨(z.1.toNat, (z.2 - 2).toNat), ?_⟩
  apply Prod.ext
  · exact (Int.toNat_of_nonneg hz₀).symm
  · change z.2 = (↑(z.2 - 2).toNat : ℤ) + 2
    rw [Int.toNat_of_nonneg (by omega)]
    omega

private lemma recorded_bounds {x y : Point} {w : Word} (h : Walk (liftPoint x) w (liftPoint y)) :
    x.1 ≤ y.1 + w.count 1 ∧ y.2 ≤ x.2 + 2 * w.count 1 := by
  have h₁ := congrArg Prod.fst h.2
  have h₂ := congrArg Prod.snd h.2
  simp [liftPoint, motion_counts] at h₁ h₂
  omega

private def joinAt (c : Σ _ : Point, Word × Word) : Word := c.2.1 ++ c.2.2

private def paths : ℕ → Point → Point → Finset Word
  | 0, x, y => if x = y then {[]} else ∅
  | n + 1, x, y =>
    ((range (y.1 + n + 1) ×ˢ range (x.2 + 3)).sigma
        (fun z => blocks x z ×ˢ paths n z y)).image joinAt

/-- The height can drop by at most one per block, and the slack can rise by at most two.
These bounds give the finite ranges for the next recorded state. -/
private lemma mem_paths (n : ℕ) {x y : Point} {w : Word} :
    w ∈ paths n x y ↔
      Stops w ∧ w.count 1 = n ∧ Walk (liftPoint x) w (liftPoint y) := by
  induction n generalizing x y w with
  | zero =>
    simp only [paths]
    constructor
    · split_ifs with h
      · intro hw
        rw [mem_singleton] at hw
        subst w
        subst y
        exact ⟨Or.inl rfl, rfl, walk_nil _ (lift_nonneg x)⟩
      · simp
    · rintro ⟨hw,hc,h⟩
      have := stops_count_zero hw hc
      subst w
      have he : x = y := lift_injective (by simpa using h.2)
      simp [he]
  | succ n ih =>
    simp only [paths, mem_image, mem_sigma]
    constructor
    · rintro ⟨⟨z,b,q⟩, ⟨_,hpair⟩,rfl⟩
      obtain ⟨hb,hq⟩ := mem_product.mp hpair
      obtain ⟨hbs,hbc, hbl⟩ := mem_blocks.mp hb
      obtain ⟨hqs,hqc,hql⟩ := ih.mp hq
      refine ⟨?_, ?_, (walk_append _ _ _ _).mpr ⟨liftPoint z,hbl,hql⟩⟩
      · rcases hqs with rfl | hs
        · simpa [joinAt] using hbs
        · exact Or.inr (by simp [joinAt, hs])
      · simp [joinAt, List.count_append, hbc, hqc, Nat.add_comm]
    · rintro ⟨hw,hc,h⟩
      have hmem : 1 ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨p,q,hp,he⟩ := split_first hmem
      have hform : w = (p ++ [1]) ++ q := by simp [he]
      rw [hform] at hw hc h ⊢
      have hqcount : q.count 1 = n := by
        simp [List.count_append, hp] at hc
        omega
      obtain ⟨z,hb,hq⟩ := (walk_append _ _ (p ++ [1]) q).mp h
      obtain ⟨t,rfl⟩ := after_se_lift hb
      have h₁ := (recorded_bounds hq).1
      have h₂ := (recorded_bounds hb).2
      have hbc : (p ++ [1]).count 1 = 1 := by simp [List.count_append, hp]
      refine ⟨⟨t, p ++ [1], q⟩, ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩,
        mem_product.mpr ⟨?_, ?_⟩⟩, rfl⟩
      · change t.1 < y.1 + n + 1
        omega
      · change t.2 < x.2 + 3
        omega
      · exact mem_blocks.mpr ⟨stops_snoc p, hbc, hb⟩
      · exact ih.mpr ⟨stops_suffix (p ++ [1]) q hw, hqcount, hq⟩

private noncomputable def K (n : ℕ) : Point → Point → ℝ := Nat.rec
  (fun x y => if x = y then 1 else 0)
  (fun t tail x y =>
    ∑ i ∈ range (y.1 + t + 1), ∑ j ∈ range (x.2 + 3), stepW x (i,j) * tail (i,j) y) n

private lemma mass_paths (n : ℕ) (x y : Point) : mass (paths n x y) = K n x y := by
  induction n generalizing x y with
  | zero =>
    change mass (if x = y then {[]} else ∅) = if x = y then 1 else 0
    split_ifs <;> simp [mass]
  | succ n ih =>
    change mass (((range (y.1 + n + 1) ×ˢ range (x.2 + 3)).sigma
        (fun z => blocks x z ×ˢ paths n z y)).image joinAt) =
      ∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3), stepW x (i,j) * K n (i,j) y
    unfold mass
    rw [sum_image]
    · rw [sum_sigma, sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [sum_product, ← mass_blocks, ← ih]
      simp only [joinAt, weight_append, mass]
      rw [sum_mul]
      apply sum_congr rfl
      intro b hb
      rw [mul_sum]
    · rintro ⟨z,b,q⟩ hc ⟨z',b',q'⟩ hc' he
      simp only [mem_coe, mem_sigma, mem_product] at hc hc'
      obtain ⟨hs,hn,hw⟩ := mem_blocks.mp hc.2.1
      obtain ⟨hs',hn',hw'⟩ := mem_blocks.mp hc'.2.1
      obtain ⟨rfl,rfl⟩ := cut_unique hs hs' (hn.trans hn'.symm) he
      have : z = z' := lift_injective (walk_endpoint_unique hw hw')
      subst z'
      rfl

private noncomputable def excursions (m : ℕ) : Finset Word := by
  classical
  exact (univ.filter (fun f : Fin (4 * m) → Fin 3 => Walk 0 (List.ofFn f) 0)).map
    ⟨List.ofFn, List.ofFn_injective⟩

private lemma mem_excursions {m : ℕ} {w : Word} :
    w ∈ excursions m ↔ Walk 0 w 0 ∧ w.length = 4 * m := by
  classical
  unfold excursions
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, List.length_ofFn⟩
  · rintro ⟨hw,hlen⟩
    have hex : ∃ f : Fin (4 * m) → Fin 3, List.ofFn f = w := by
      rw [← hlen]
      exact ⟨w.get, List.ofFn_get w⟩
    obtain ⟨f, hf⟩ := hex
    exact ⟨f,hf.symm ▸ hw,hf⟩

private lemma mass_excursions (m : ℕ) : mass (excursions m) = (a m : ℝ) / 2 ^ (6 * m) := by
  classical
  have hc : (excursions m).card = a m := by
    simp only [excursions, card_map, a]
    congr 1
    ext f
    simp [original_word]
  calc
    mass (excursions m) = ∑ _w ∈ excursions m, (1 : ℝ) / 2 ^ (6 * m) := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨h,hl⟩ := mem_excursions.mp hw
      obtain ⟨h₀,h₂⟩ := excursion_counts h
      have h₁ : w.count 1 = m := by have := length_counts w; omega
      rw [weight, h₀, h₂, h₁, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, div_div, ← pow_add]
      congr 2
      omega
    _ = _ := by simp [hc, div_eq_mul_inv]

private def entryWord (r : ℕ) : Word := List.replicate (r + 1) 0 ++ [1]
private def exitWord (s : ℕ) : Word := List.replicate (s + 2) 2

private lemma entry_stops (r : ℕ) : Stops (entryWord r) := stops_snoc _
private lemma entry_count (r : ℕ) : (entryWord r).count 1 = 1 := by
  simp (disch := decide) [entryWord, List.count_append, List.count_replicate]

private lemma exit_count (s : ℕ) : (exitWord s).count 1 = 0 := by
  simp (disch := decide) [exitWord, List.count_replicate]

private lemma entry_weight (r : ℕ) : weight (entryWord r) = 1 / (4 : ℝ) ^ (r + 2) := by
  simp (disch := decide) [entryWord, weight, List.count_append, List.count_replicate]

private lemma exit_weight (s : ℕ) : weight (exitWord s) = 1 / (2 : ℝ) ^ (s + 2) := by
  simp (disch := decide) [exitWord, weight, List.count_replicate]

private lemma entry_walk (r : ℕ) : Walk 0 (entryWord r) (liftPoint (r,0)) := by
  let p : Word := List.replicate (r + 1) 0
  let z : ZPoint := ((r : ℤ) + 1, 0)
  have hc : p.count 1 = 0 := by simp (disch := decide) [p, List.count_replicate]
  have hz : (0 : ZPoint) + motion p = z := by
    simp (disch := decide) [p, z, motion_counts, List.count_replicate]
  have hn : Nonneg z := by constructor <;> (dsimp [z]; positivity)
  have he : z + delta 1 = liftPoint (r,0) := by simp [z, liftPoint]
  have hb : Walk 0 p z := ⟨legal_without_se hc (by simp [Nonneg]) (hz ▸ hn), hz⟩
  rw [entryWord, walk_append]
  exact ⟨z,hb,he ▸ walk_singleton z 1 hn (he ▸ lift_nonneg (r,0))⟩

private lemma exit_walk (s : ℕ) : Walk (liftPoint (0,s)) (exitWord s) 0 := by
  have he : liftPoint (0,s) + motion (exitWord s) = 0 := by
    apply Prod.ext <;>
      simp (disch := decide) [liftPoint, motion_counts, exitWord, List.count_replicate]
  exact ⟨legal_without_se (exit_count s) (lift_nonneg (0,s)) (he ▸ (by simp [Nonneg] : Nonneg 0)), he⟩

private lemma entry_shape {p : Word} {z : Point} (hp : p.count 1 = 0)
    (h : Walk 0 (p ++ [1]) (liftPoint z)) :
    z.2 = 0 ∧ p ++ [1] = entryWord z.1 := by
  obtain ⟨v,hv,_⟩ := (walk_append _ _ _ _).mp h
  have he : Nonneg (motion p) := by simpa [← hv.2] using walk_end hv
  have hn := he.2
  have h₁ := congrArg Prod.fst h.2
  have h₂ := congrArg Prod.snd h.2
  simp [liftPoint, motion_counts, List.count_append, hp] at hn h₁ h₂
  have hw : p.count 2 = 0 := by omega
  have hrep := replicate_of_count (d := 0) (by have := length_counts p; omega)
    (n := z.1 + 1) (w := p) (by omega)
  exact ⟨by omega, congrArg (· ++ [1]) hrep⟩

private lemma exit_shape {q : Word} {z : Point} (hq : q.count 1 = 0)
    (h : Walk (liftPoint z) q 0) : z.1 = 0 ∧ q = exitWord z.2 := by
  have h₁ := congrArg Prod.fst h.2
  have h₂ := congrArg Prod.snd h.2
  simp [liftPoint, motion_counts, hq] at h₁ h₂
  have hne : q.count 0 = 0 := by omega
  exact ⟨by omega, replicate_of_count (by have := length_counts q; omega) (by omega)⟩

private lemma split_after_last (w : Word) :
    ∃ p q, Stops p ∧ q.count 1 = 0 ∧ w = p ++ q := by
  by_cases hm : 1 ∈ w
  · obtain ⟨p,q,hq,hw⟩ := split_last hm
    exact ⟨p ++ [1],q,stops_snoc p,hq,hw⟩
  · exact ⟨[],w,Or.inl rfl,List.count_eq_zero.mpr hm,rfl⟩

private lemma after_stops_lift {x : Point} {w : Word} {y : ZPoint}
    (hs : Stops w) (h : Walk (liftPoint x) w y) : ∃ z, y = liftPoint z := by
  by_cases hw : w = []
  · subst w
    exact ⟨x, by simpa using h.2.symm⟩
  · obtain ⟨p,rfl⟩ := stops_split hs hw
    exact after_se_lift h

private def capJoin (c : Σ _ : Point, Word × Word × Word) : Word :=
  c.2.1 ++ c.2.2.1 ++ c.2.2.2

private def capped (n : ℕ) (D : Finset Point) (enter leave : ℕ → Finset Word) : Finset Word :=
  (D.sigma (fun z => enter z.1 ×ˢ (paths n (z.1,0) (0,z.2) ×ˢ leave z.2))).image capJoin

private lemma mem_capped {n : ℕ} {D : Finset Point} {enter leave : ℕ → Finset Word} {w : Word} :
    w ∈ capped n D enter leave ↔ ∃ z ∈ D, ∃ b p e,
      b ∈ enter z.1 ∧ p ∈ paths n (z.1,0) (0,z.2) ∧ e ∈ leave z.2 ∧ b ++ p ++ e = w := by
  simp only [capped, mem_image, mem_sigma]
  constructor
  · rintro ⟨⟨z,b,p,e⟩, ⟨hz,hrest⟩, hw⟩
    obtain ⟨hb,hrest⟩ := mem_product.mp hrest
    obtain ⟨hp,he⟩ := mem_product.mp hrest
    exact ⟨z,hz,b,p,e,hb,hp,he,hw⟩
  · rintro ⟨z,hz,b,p,e,hb,hp,he,hw⟩
    exact ⟨⟨z,b,p,e⟩, ⟨hz,mem_product.mpr ⟨hb,mem_product.mpr ⟨hp,he⟩⟩⟩, hw⟩

private lemma mass_capped (n : ℕ) (D : Finset Point) (enter leave : ℕ → Finset Word) (x : ZPoint)
    (henter : ∀ r b, b ∈ enter r → Stops b ∧ b.count 1 = 1 ∧ Walk x b (liftPoint (r,0))) :
    mass (capped n D enter leave) =
      ∑ z ∈ D, mass (enter z.1) * K n (z.1,0) (0,z.2) * mass (leave z.2) := by
  unfold capped mass
  rw [sum_image]
  · rw [sum_sigma]
    apply sum_congr rfl
    intro z hz
    rw [sum_product, ← mass_paths]
    simp only [sum_product, capJoin, weight_append, mass, ← mul_sum, ← sum_mul]
  · rintro ⟨z,b,p,e⟩ h ⟨z',b',p',e'⟩ h' hw
    change (⟨z,b,p,e⟩ : Σ _ : Point, Word × Word × Word) ∈ _ at h
    change (⟨z',b',p',e'⟩ : Σ _ : Point, Word × Word × Word) ∈ _ at h'
    have hb := (mem_product.mp (mem_sigma.mp h).2).1
    have hb' := (mem_product.mp (mem_sigma.mp h').2).1
    have hp := (mem_product.mp (mem_product.mp (mem_sigma.mp h).2).2).1
    have hp' := (mem_product.mp (mem_product.mp (mem_sigma.mp h').2).2).1
    obtain ⟨bs,bc,bw⟩ := henter _ _ hb
    obtain ⟨bs',bc',bw'⟩ := henter _ _ hb'
    change b ++ p ++ e = b' ++ p' ++ e' at hw
    simp only [List.append_assoc] at hw
    obtain ⟨rfl,ht⟩ := cut_unique bs bs' (bc.trans bc'.symm) hw
    obtain ⟨ps,pc,pw⟩ := (mem_paths n).mp hp
    obtain ⟨ps',pc',pw'⟩ := (mem_paths n).mp hp'
    obtain ⟨rfl,rfl⟩ := cut_unique ps ps' (pc.trans pc'.symm) ht
    have hentry : (z.1,0) = (z'.1,0) := lift_injective (walk_endpoint_unique bw bw')
    have h₁ := (Prod.mk.inj hentry).1
    have h₂ : z.2 = z'.2 := by
      change Walk (liftPoint (z'.1,0)) p (liftPoint (0,z'.2)) at pw'
      rw [← h₁] at pw'
      have hmiddle : (0,z.2) = (0,z'.2) := lift_injective (walk_endpoint_unique pw pw')
      exact (Prod.mk.inj hmiddle).2
    have he := Prod.ext h₁ h₂
    subst z'
    rfl

private def ordinary (n : ℕ) (D : Finset Point) : Finset Word :=
  capped n D (fun r => {entryWord r}) (fun s => {exitWord s})

private noncomputable def term (n : ℕ) (z : Point) : ℝ :=
  (1 / (4 : ℝ) ^ (z.1 + 2)) * K n (z.1,0) (0,z.2) * (1 / (2 : ℝ) ^ (z.2 + 2))

private lemma mass_ordinary (n : ℕ) (D : Finset Point) :
    mass (ordinary n D) = ∑ z ∈ D, term n z := by
  unfold ordinary
  rw [mass_capped n D _ _ 0]
  · simp [mass, term, entry_weight, exit_weight]
  · intro r b hb
    rw [mem_singleton] at hb
    subst b
    exact ⟨entry_stops r, entry_count r, entry_walk r⟩

/-- Before the first southeast step there are only northeast steps. After the last one
there are only west steps. The middle path bounds the two recorded coordinates. -/
private lemma ordinary_eq_excursions (n : ℕ) (D : Finset Point)
    (hD : ∀ r s, r ≤ n → s ≤ 2 * n → (r,s) ∈ D) :
    ordinary n D = excursions (n + 1) := by
  ext w
  rw [ordinary, mem_capped, mem_excursions]
  constructor
  · rintro ⟨z,hz,b,p,e,hb,hp,he,rfl⟩
    rw [mem_singleton] at hb he
    subst b
    subst e
    obtain ⟨_,hc,hw⟩ := (mem_paths n).mp hp
    have h₁ := (walk_append _ _ _ _).mpr ⟨liftPoint (z.1,0),entry_walk z.1,hw⟩
    have h₂ := (walk_append _ _ _ _).mpr ⟨liftPoint (0,z.2),h₁,exit_walk z.2⟩
    refine ⟨h₂, ?_⟩
    obtain ⟨h₀,hW⟩ := excursion_counts h₂
    rw [length_counts, h₀, hW]
    simp [List.count_append, entry_count, exit_count, hc]
    omega
  · rintro ⟨hw,hlen⟩
    obtain ⟨h₀,hW⟩ := excursion_counts hw
    have hc : w.count 1 = n + 1 := by have := length_counts w; omega
    obtain ⟨p,q,hp,he⟩ := split_first (List.count_pos_iff.mp (by omega : 0 < w.count 1))
    have hwform : w = (p ++ [1]) ++ q := by simp [he]
    rw [hwform] at hw hc ⊢
    obtain ⟨x,hb,hq⟩ := (walk_append _ _ _ _).mp hw
    obtain ⟨⟨r,i⟩,rfl⟩ := after_se_lift hb
    obtain ⟨hi,hentry⟩ := entry_shape hp hb
    change i = 0 at hi
    subst i
    obtain ⟨t,e,ht,hno,hqform⟩ := split_after_last q
    rw [hqform] at hq hc ⊢
    obtain ⟨y,hmid,heWalk⟩ := (walk_append _ _ _ _).mp hq
    obtain ⟨⟨j,s⟩,rfl⟩ := after_stops_lift ht hmid
    obtain ⟨hj,hexit⟩ := exit_shape hno heWalk
    change j = 0 at hj
    subst j
    have htcount : t.count 1 = n := by
      simp [List.count_append, hp, hno] at hc
      omega
    obtain ⟨hr,hs⟩ := recorded_bounds hmid
    refine ⟨(r,s), hD r s (by simpa [htcount] using hr) (by simpa [htcount] using hs),
      p ++ [1], t, e, mem_singleton.mpr hentry, (mem_paths n).mpr ⟨ht,htcount,hmid⟩,
      mem_singleton.mpr hexit, List.append_assoc _ _ _⟩

private def padded (n : ℕ) (D : Finset Point) : Finset Word :=
  capped n D (fun r => blocks (0,0) (r,0)) (fun s => blocks (0,s) (0,0))

private noncomputable def padTerm (n : ℕ) (z : Point) : ℝ :=
  stepW (0,0) (z.1,0) * K n (z.1,0) (0,z.2) * stepW (0,z.2) (0,0)

private lemma mass_padded (n : ℕ) (D : Finset Point) :
    mass (padded n D) = ∑ z ∈ D, padTerm n z := by
  unfold padded
  rw [mass_capped n D _ _ (liftPoint (0,0))]
  · simp [padTerm, mass_blocks]
  · intro r b hb
    exact mem_blocks.mp hb

/-- The padded words start and end at the lifted origin with two additional southeast steps. -/
private lemma padded_subset (n : ℕ) (D : Finset Point) :
    padded n D ⊆ paths (n + 2) (0,0) (0,0) := by
  intro w hw
  obtain ⟨z,_,b,p,e,hb,hp,he,rfl⟩ := mem_capped.mp hw
  obtain ⟨_,hbc,hbw⟩ := mem_blocks.mp hb
  obtain ⟨_,hpc,hpw⟩ := (mem_paths n).mp hp
  obtain ⟨hes,hec,hew⟩ := mem_blocks.mp he
  refine (mem_paths (n + 2)).mpr ⟨?_, ?_, ?_⟩
  · obtain ⟨e',rfl⟩ := stops_split hes (by rintro rfl; simp at hec)
    simpa only [← List.append_assoc] using stops_snoc (b ++ p ++ e')
  · simp only [List.count_append, hbc, hpc, hec]
    omega
  · exact (walk_append _ _ _ _).mpr
      ⟨liftPoint (0,z.2), (walk_append _ _ _ _).mpr ⟨liftPoint (z.1,0),hbw,hpw⟩, hew⟩

private lemma K_nonneg (n : ℕ) (x y : Point) : 0 ≤ K n x y := by
  rw [← mass_paths]
  exact sum_nonneg fun w _ => weight_nonneg w

private lemma stepW_nonneg (x y : Point) : 0 ≤ stepW x y := by
  rw [← mass_blocks]
  exact sum_nonneg fun w _ => weight_nonneg w

private lemma term_nonneg (n : ℕ) (z : Point) : 0 ≤ term n z := by
  have := K_nonneg n (z.1,0) (0,z.2)
  unfold term
  positivity

private lemma padTerm_nonneg (n : ℕ) (z : Point) : 0 ≤ padTerm n z :=
  mul_nonneg (mul_nonneg (stepW_nonneg _ _) (K_nonneg _ _ _)) (stepW_nonneg _ _)

private lemma entry_coeff (r : ℕ) :
    1 / (4 : ℝ) ^ (r + 2) ≤ (4 / ((r : ℝ) + 1)) * stepW (0,0) (r,0) := by
  have hsym : (r + 3).choose (r + 1) = (r + 3).choose 2 := by
    simpa [show r + 3 - 2 = r + 1 by omega] using
      (Nat.choose_symm (n := r + 3) (k := 2) (by omega))
  have hs : stepW (0,0) (r,0) = ((r + 3).choose 2 : ℝ) / 4 ^ (r + 2) / 4 := by
    norm_num [stepW, hsym]
  have hchoose : r + 1 ≤ (r + 3).choose 2 := by
    rw [show r + 3 = (r + 2).succ by rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  rw [hs]
  calc
    _ = (4 / ((r : ℝ) + 1)) * (((r : ℝ) + 1) / 4 ^ (r + 2) / 4) := by
      field_simp
    _ ≤ _ := by
      gcongr
      exact_mod_cast hchoose

private lemma exit_coeff (s : ℕ) :
    1 / (2 : ℝ) ^ (s + 2) ≤ (16 / ((s : ℝ) + 1)) * stepW (0,s) (0,0) := by
  have hs : stepW (0,s) (0,0) = ((s : ℝ) + 3) / 16 / 2 ^ (s + 2) := by
    norm_num [stepW, Nat.choose_one_right, add_comm]
    ring
  rw [hs]
  calc
    _ = (16 / ((s : ℝ) + 1)) * (((s : ℝ) + 1) / 16 / 2 ^ (s + 2)) := by
      field_simp
    _ ≤ _ := by
      gcongr
      norm_num

/-- Off the square, the product of the entrance and exit weight ratios is at most
`64 / (M + 1)`. -/
private lemma tail_term (M n : ℕ) (z : Point) (hz : M ≤ z.1 ∨ M ≤ z.2) :
    term n z ≤ (64 / ((M : ℝ) + 1)) * padTerm n z := by
  obtain ⟨r,s⟩ := z
  have hk := K_nonneg n (r,0) (0,s)
  have he := stepW_nonneg (0,0) (r,0)
  have ht := mul_le_mul
    (mul_le_mul_of_nonneg_right (entry_coeff r) hk) (exit_coeff s)
    (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (s + 2))
    (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 / ((r : ℝ) + 1)) he) hk)
  calc
    term n (r,s) ≤ _ := ht
    _ = (4 / ((r : ℝ) + 1) * (16 / ((s : ℝ) + 1))) * padTerm n (r,s) := by
      unfold padTerm
      dsimp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (padTerm_nonneg _ _)
      rw [div_mul_div_comm]
      have hden : (M : ℝ) + 1 ≤ ((r : ℝ) + 1) * ((s : ℝ) + 1) := by
        rcases hz with hr | hs
        · have h : (M : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hr
          exact h.trans (le_mul_of_one_le_right (by positivity) (by simp))
        · have h : (M : ℝ) + 1 ≤ (s : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hs
          exact h.trans (le_mul_of_one_le_left (by positivity) (by simp))
      norm_num only [show (4 : ℝ) * 16 = 64 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

private def square (M : ℕ) : Finset Point := range M ×ˢ range M

private lemma bounds (M n : ℕ) :
    (∑ z ∈ square M, term n z) ≤ (a (n + 1) : ℝ) / 2 ^ (6 * (n + 1)) ∧
    (a (n + 1) : ℝ) / 2 ^ (6 * (n + 1)) ≤
      (∑ z ∈ square M, term n z) + (64 / ((M : ℝ) + 1)) * K (n + 2) (0,0) (0,0) := by
  let D := square (max M (2 * n + 1))
  have hsub : square M ⊆ D := by
    intro z hz
    dsimp [square, D] at hz ⊢
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans_le (le_max_left _ _)),
      mem_range.mpr ((mem_range.mp h₂).trans_le (le_max_left _ _))⟩
  have hfull : (∑ z ∈ D, term n z) = (a (n + 1) : ℝ) / 2 ^ (6 * (n + 1)) := by
    rw [← mass_ordinary, ordinary_eq_excursions, mass_excursions]
    intro r s hr hs
    dsimp [square, D]
    apply mem_product.mpr
    simp only [mem_range]
    constructor <;> exact (show _ < 2 * n + 1 by omega).trans_le (le_max_right _ _)
  rw [← hfull]
  refine ⟨sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => term_nonneg n z), ?_⟩
  have htail : (∑ z ∈ D \ square M, term n z) ≤
      (64 / ((M : ℝ) + 1)) * K (n + 2) (0,0) (0,0) := by
    calc
      _ ≤ ∑ z ∈ D \ square M, (64 / ((M : ℝ) + 1)) * padTerm n z := by
        apply sum_le_sum
        intro z hz
        apply tail_term
        have h := (mem_sdiff.mp hz).2
        simp [square] at h
        omega
      _ = (64 / ((M : ℝ) + 1)) * mass (padded n (D \ square M)) := by
        rw [mass_padded, mul_sum]
      _ ≤ _ := by
        rw [← mass_paths]
        exact mul_le_mul_of_nonneg_left (mass_mono (padded_subset _ _)) (by positivity)
  have hsum : (∑ z ∈ D, term n z) =
      (∑ z ∈ square M, term n z) + (∑ z ∈ D \ square M, term n z) := by
    rw [add_comm, sum_sdiff hsub]
  rw [hsum]
  exact add_le_add_right htail _

private theorem finite_square : OMA.R_oeis_a361190_R2.H1 := by
  intro M n
  have h := bounds M n
  simp only [square, sum_product, term] at h
  exact h

end OMA.A361190H1

theorem OMA.solution : OMA.R_oeis_a361190_R2.H1 :=
  OMA.A361190H1.finite_square

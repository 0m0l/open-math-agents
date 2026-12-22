import OMAStatements.S_mo_77005

open OMA.S_mo_77005

namespace OMA.Mo77005

open private GridSquare GridSquare.mk GridSquare.x GridSquare.y GridSquare.side gridFits from OMAStatements.S_mo_77005

private def Apart (x y s X Y S : ℕ) : Prop :=
  x + s ≤ X ∨ X + S ≤ x ∨ y + s ≤ Y ∨ Y + S ≤ y

private theorem apart_swap {x y s X Y S : ℕ} (h : Apart x y s X Y S) :
    Apart X Y S x y s := by
  unfold Apart at *
  tauto

private def Grid (w h k : ℕ) (ps : List GridSquare) : Prop :=
  ∃ x y : ℕ → ℕ,
    (∀ i < k, x i + (i + 1) ≤ w ∧ y i + (i + 1) ≤ h ∧
      ∀ q ∈ ps, Apart (x i) (y i) (i + 1) (GridSquare.x q) (GridSquare.y q) (GridSquare.side q)) ∧
    ∀ i < k, ∀ j < k, i ≠ j → Apart (x i) (y i) (i + 1) (x j) (y j) (j + 1)

private theorem grid_step (w h k : ℕ) (ps : List GridSquare) :
    gridFits w h (k + 1) ps = true ↔
      ∃ a b : ℕ, a + (k + 1) ≤ w ∧ b + (k + 1) ≤ h ∧
        (∀ q ∈ ps, Apart a b (k + 1) (GridSquare.x q) (GridSquare.y q) (GridSquare.side q)) ∧
        gridFits w h k (GridSquare.mk a b (k + 1) :: ps) = true := by
  simp only [gridFits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, List.mem_range, Apart]
  constructor
  · rintro ⟨⟨hw, hh⟩, a, ha, b, hb, hp, hg⟩
    exact ⟨a, b, by omega, by omega, (fun q hq => by specialize hp q hq; tauto), hg⟩
  · rintro ⟨a, b, ha, hb, hp, hg⟩
    exact ⟨⟨by omega, by omega⟩, a, by omega, b, by omega,
      (fun q hq => by specialize hp q hq; tauto), hg⟩

private theorem grid_iff (w h k : ℕ) (ps : List GridSquare) :
    gridFits w h k ps = true ↔ Grid w h k ps := by
  induction k generalizing ps with
  | zero =>
    simp [gridFits, Grid]
  | succ k ih =>
    rw [grid_step]
    simp only [ih]
    constructor
    · rintro ⟨a, b, ha, hb, hp, x, y, hxy, hd⟩
      refine ⟨Function.update x k a, Function.update y k b, ?_, ?_⟩
      · intro i hi
        by_cases e : i = k
        · subst i
          simpa using And.intro ha (And.intro hb hp)
        · have hs := hxy i (by omega)
          simpa [Function.update_of_ne e] using
            And.intro hs.1 (And.intro hs.2.1 (fun q hq => hs.2.2 q (List.mem_cons_of_mem _ hq)))
      · intro i hi j hj hij
        by_cases ei : i = k
        · subst i
          simpa [Function.update_of_ne (Ne.symm hij)] using
            apart_swap ((hxy j (by omega)).2.2 _ (List.mem_cons_self ..))
        · by_cases ej : j = k
          · subst j
            simpa [Function.update_of_ne ei] using
              (hxy i (by omega)).2.2 _ (List.mem_cons_self ..)
          · simpa [Function.update_of_ne ei, Function.update_of_ne ej] using
              hd i (by omega) j (by omega) hij
    · rintro ⟨x, y, hxy, hd⟩
      have hk := hxy k (by omega)
      refine ⟨x k, y k, hk.1, hk.2.1, hk.2.2, x, y, ?_, ?_⟩
      · intro i hi
        have hs := hxy i (by omega)
        refine ⟨hs.1, hs.2.1, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hd i (by omega) k (by omega) (by omega)
        · exact hs.2.2 q hq
      · intro i hi j hj hij
        exact hd i (by omega) j (by omega) hij

private def row (n : ℕ) : ℕ := n * (n + 1) / 2

private abbrev area (d : ℕ × ℕ) : ℕ := d.1 * d.2

private def choose (n w h : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  if (decide (w * h < area d) && gridFits w h n []) = true then (w, h) else d

private def sweep {β : Type} (a b : ℕ) (d : β) (f : ℕ → β → β) : β :=
  ForIn.forIn [a:b] d (fun i s => (pure (ForInStep.yield (f i s)) : Id _))

private theorem best_eq (n : ℕ) :
    bestRectangle n =
      sweep n (row n + 1) (n, row n) (fun w d =>
        sweep w (row n + 1) d (choose n w)) := by
  simp only [bestRectangle, sweep, row, choose, area, Id.run, bind, pure]
  congr 1
  funext w d
  congr 1
  congr 1
  funext h s
  split <;> rfl

private theorem scan {β : Type} (xs : List ℕ) (f : ℕ → β → β)
    (P Q : β → Prop) (hit : ℕ → Prop)
    (hp : ∀ i ∈ xs, ∀ s, P s → P (f i s))
    (hq : ∀ i ∈ xs, ∀ s, Q s → Q (f i s))
    (hh : ∀ i ∈ xs, hit i → ∀ s, Q (f i s))
    (d : β) (hd : P d) :
    let t := (ForIn.forIn xs d (fun i s => (pure (ForInStep.yield (f i s)) : Id _)) : β)
    P t ∧ (Q d ∨ (∃ i ∈ xs, hit i) → Q t) := by
  induction xs generalizing d with
  | nil =>
    refine ⟨hd, ?_⟩
    rintro (hq' | ⟨i, hi, _⟩)
    · exact hq'
    · simp at hi
  | cons i xs ih =>
    have hmem : ∀ j ∈ xs, j ∈ i :: xs := fun _ hj => List.mem_cons_of_mem _ hj
    have H := ih (fun j hj => hp j (hmem j hj)) (fun j hj => hq j (hmem j hj))
      (fun j hj => hh j (hmem j hj)) (f i d) (hp i (List.mem_cons_self ..) d hd)
    simp only [List.forIn_cons, pure_bind]
    refine ⟨H.1, ?_⟩
    rintro (hdq | ⟨j, hj, hj'⟩)
    · exact H.2 (Or.inl (hq i (List.mem_cons_self ..) d hdq))
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact H.2 (Or.inl (hh j (List.mem_cons_self ..) hj' d))
      · exact H.2 (Or.inr ⟨j, hj, hj'⟩)

private theorem sweep_spec {β : Type} (a b : ℕ) (f : ℕ → β → β)
    (P Q : β → Prop) (hit : ℕ → Prop)
    (hp : ∀ i, a ≤ i → i < b → ∀ s, P s → P (f i s))
    (hq : ∀ i, a ≤ i → i < b → ∀ s, Q s → Q (f i s))
    (hh : ∀ i, a ≤ i → i < b → hit i → ∀ s, Q (f i s))
    (d : β) (hd : P d) :
    P (sweep a b d f) ∧ (Q d ∨ (∃ i, a ≤ i ∧ i < b ∧ hit i) → Q (sweep a b d f)) := by
  have hm (i : ℕ) : i ∈ List.range' a (b - a) ↔ a ≤ i ∧ i < b := by
    simp only [List.mem_range', Nat.one_mul]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨hai, hib⟩
      exact ⟨i - a, by omega, by omega⟩
  unfold sweep
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  simpa only [hm, and_assoc] using
    scan (List.range' a (b - a)) f P Q hit
      (fun i hi => hp i (hm i |>.mp hi).1 (hm i |>.mp hi).2)
      (fun i hi => hq i (hm i |>.mp hi).1 (hm i |>.mp hi).2)
      (fun i hi => hh i (hm i |>.mp hi).1 (hm i |>.mp hi).2) d hd

private theorem row_step (i : ℕ) : row (i + 1) = row i + (i + 1) := by
  have E : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  unfold row
  rw [E]
  omega

private theorem row_mono : Monotone row :=
  monotone_nat_of_le_succ (fun i => by rw [row_step]; omega)

private theorem row_grid (n : ℕ) : Grid n (row n) n [] := by
  refine ⟨fun _ => 0, row, ?_, ?_⟩
  · intro i hi
    have H := row_mono (show i + 1 ≤ n by omega)
    rw [row_step] at H
    exact ⟨by simpa using Nat.succ_le_of_lt hi, H, by simp⟩
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inr (Or.inr (Or.inl (by
        rw [← row_step]
        exact row_mono h)))
    · exact Or.inr (Or.inr (Or.inr (by
        rw [← row_step]
        exact row_mono h)))

private theorem cast_grid {n w h : ℕ} (H : Grid w h n []) : Packs n w h := by
  rcases H with ⟨x, y, hb, hd⟩
  refine ⟨fun i => x i.val, fun i => y i.val, ?_, ?_⟩
  · intro i
    dsimp only
    have H := hb i.val i.isLt
    refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_⟩
    · exact_mod_cast H.1
    · exact_mod_cast H.2.1
  · intro i j hij
    dsimp only
    have H := hd i.val i.isLt j.val j.isLt (fun e => hij (Fin.ext e))
    unfold Apart at H
    rcases H with H | H | H | H
    · exact Or.inl (by exact_mod_cast H)
    · exact Or.inr (Or.inl (by exact_mod_cast H))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast H)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast H)))

private theorem floor_shift {a b : ℝ} (ha : 0 ≤ a) (s : ℕ) (H : a + (s : ℝ) ≤ b) :
    ⌊a⌋₊ + s ≤ ⌊b⌋₊ := by
  rw [← Nat.floor_add_natCast ha]
  exact Nat.floor_mono H

private theorem floor_grid {n : ℕ} {w h : ℝ} (H : Packs n w h) :
    Grid ⌊w⌋₊ ⌊h⌋₊ n [] := by
  rcases H with ⟨x, y, hb, hd⟩
  refine ⟨fun i => if hi : i < n then ⌊x ⟨i, hi⟩⌋₊ else 0,
    fun i => if hi : i < n then ⌊y ⟨i, hi⟩⌋₊ else 0, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    have H := hb ⟨i, hi⟩
    exact ⟨floor_shift H.1 _ H.2.2.1, floor_shift H.2.1 _ H.2.2.2, by simp⟩
  · intro i hi j hj hij
    simp only [dif_pos hi, dif_pos hj, Apart]
    have H := hd ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))
    rcases H with H | H | H | H
    · exact Or.inl (floor_shift (hb ⟨i, hi⟩).1 _ H)
    · exact Or.inr (Or.inl (floor_shift (hb ⟨j, hj⟩).1 _ H))
    · exact Or.inr (Or.inr (Or.inl (floor_shift (hb ⟨i, hi⟩).2.1 _ H)))
    · exact Or.inr (Or.inr (Or.inr (floor_shift (hb ⟨j, hj⟩).2.1 _ H)))

private theorem packs_swap {n : ℕ} {w h : ℝ} (H : Packs n w h) : Packs n h w := by
  rcases H with ⟨x, y, hb, hd⟩
  refine ⟨y, x, ?_, ?_⟩
  · intro i
    obtain ⟨hx, hy, hx', hy'⟩ := hb i
    exact ⟨hy, hx, hy', hx'⟩
  · intro i j hij
    have H := hd i j hij
    tauto

private def Valid (n : ℕ) (d : ℕ × ℕ) : Prop :=
  gridFits d.1 d.2 n [] = true

private theorem choose_valid {n w h : ℕ} {d : ℕ × ℕ} (H : Valid n d) :
    Valid n (choose n w h d) := by
  unfold choose
  split
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact e.2
  · exact H

private theorem choose_le (n w h : ℕ) (d : ℕ × ℕ) :
    area (choose n w h d) ≤ area d := by
  unfold choose
  split
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact e.1.le
  · exact le_rfl

private theorem choose_hit {n w h : ℕ} (H : gridFits w h n [] = true) (d : ℕ × ℕ) :
    area (choose n w h d) ≤ w * h := by
  unfold choose
  simp only [H, Bool.and_true, decide_eq_true_eq]
  split
  · exact le_rfl
  · omega

private theorem best_spec (n u v : ℕ) :
    Valid n (bestRectangle n) ∧
      (area (n, row n) ≤ u * v ∨
        (n ≤ u ∧ u ≤ v ∧ v ≤ row n ∧ gridFits u v n [] = true) →
        area (bestRectangle n) ≤ u * v) := by
  let Q : ℕ × ℕ → Prop := fun d => area d ≤ u * v
  rw [best_eq]
  have H := sweep_spec n (row n + 1)
    (fun w d => sweep w (row n + 1) d (choose n w)) (Valid n) Q
    (fun w => w = u ∧ u ≤ v ∧ v ≤ row n ∧ gridFits u v n [] = true)
    (fun w _ _ d hd =>
      (sweep_spec w (row n + 1) (choose n w) (Valid n) (fun _ => True) (fun _ => False)
        (fun _ _ _ _ hs => choose_valid hs)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ e => e.elim) d hd).1)
    (fun w _ _ d hq => by
      -- This bound also holds when the starting state is infeasible.
      have J := sweep_spec w (row n + 1) (choose n w) (fun _ => True) Q
        (fun _ => False) (fun _ _ _ _ _ => trivial)
        (fun h _ _ s hs => (choose_le n w h s).trans hs)
        (fun _ _ _ e => e.elim) d trivial
      exact J.2 (Or.inl hq))
    (fun w _ _ hw d => by
      rcases hw with ⟨rfl, huv, hvr, hg⟩
      have J := sweep_spec w (row n + 1) (choose n w) (fun _ => True) Q
        (fun h => h = v ∧ gridFits w v n [] = true)
        (fun _ _ _ _ _ => trivial)
        (fun h _ _ s hs => (choose_le n w h s).trans hs)
        (by rintro h _ _ ⟨rfl, H⟩ s; exact choose_hit H s) d trivial
      exact J.2 (Or.inr ⟨v, huv, by omega, rfl, hg⟩))
    (n, row n) ((grid_iff n (row n) n []).2 (row_grid n))
  refine ⟨H.1, ?_⟩
  rintro (hb | ⟨hnu, huv, hvr, hg⟩)
  · exact H.2 (Or.inl hb)
  · exact H.2 (Or.inr ⟨u, hnu, by omega, rfl, huv, hvr, hg⟩)

private theorem ordered_bound {n : ℕ} (hn : 0 < n) {w h : ℝ} (wh : w ≤ h)
    (hp : Packs n w h) : (area (bestRectangle n) : ℝ) ≤ w * h := by
  have G := floor_grid hp
  have n_le : n ≤ ⌊w⌋₊ := by
    obtain ⟨x, y, hb, _⟩ := G
    have H := (hb (n - 1) (by omega)).1
    omega
  have uv : ⌊w⌋₊ ≤ ⌊h⌋₊ := Nat.floor_mono wh
  have a_le : area (bestRectangle n) ≤ ⌊w⌋₊ * ⌊h⌋₊ := by
    apply (best_spec n ⌊w⌋₊ ⌊h⌋₊).2
    by_cases hr : ⌊h⌋₊ ≤ row n
    · exact Or.inr ⟨n_le, uv, hr, (grid_iff _ _ _ _).2 G⟩
    · exact Or.inl (Nat.mul_le_mul n_le (by omega))
  obtain ⟨x, y, hb, _⟩ := hp
  have H := hb ⟨0, hn⟩
  have hw : 0 ≤ w := le_trans (add_nonneg H.1 (Nat.cast_nonneg _)) H.2.2.1
  have hh : 0 ≤ h := hw.trans wh
  calc
    (area (bestRectangle n) : ℝ) ≤ (⌊w⌋₊ : ℝ) * (⌊h⌋₊ : ℝ) := by exact_mod_cast a_le
    _ ≤ w * h := mul_le_mul (Nat.floor_le hw) (Nat.floor_le hh) (Nat.cast_nonneg _) hw

private theorem optimal {n : ℕ} (hn : 0 < n) :
    Packs n (bestRectangle n).1 (bestRectangle n).2 ∧
      ∀ w h : ℝ, Packs n w h → ((bestRectangle n).1 : ℝ) * (bestRectangle n).2 ≤ w * h := by
  refine ⟨cast_grid ((grid_iff _ _ _ _).mp (best_spec n 0 0).1), ?_⟩
  intro w h hp
  have H : (area (bestRectangle n) : ℝ) ≤ w * h := by
    rcases le_total w h with wh | hw
    · exact ordered_bound hn wh hp
    · simpa only [mul_comm h w] using ordered_bound hn hw (packs_swap hp)
  simpa only [area, Nat.cast_mul] using H

end OMA.Mo77005

theorem OMA.solution : type_of% @OMA.S_mo_77005.main := by
  intro n hn
  exact OMA.Mo77005.optimal (by omega)

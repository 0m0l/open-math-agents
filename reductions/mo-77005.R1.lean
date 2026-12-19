import OMAStatements.S_mo_77005

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_77005_R1

open OMA.S_mo_77005
open private GridSquare GridSquare.mk GridSquare.x GridSquare.y GridSquare.side gridFits from OMAStatements.S_mo_77005

/-- Flooring a real placement yields integer coordinates; integer coordinates
also give a real placement in the original rectangle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w h : ℝ), Packs n w h ↔
    ∃ x y : Fin n → ℕ,
      (∀ i, x i + (i.val + 1) ≤ ⌊w⌋₊ ∧ y i + (i.val + 1) ≤ ⌊h⌋₊) ∧
      ∀ i j, i ≠ j →
        x i + (i.val + 1) ≤ x j ∨ x j + (j.val + 1) ≤ x i ∨
        y i + (i.val + 1) ≤ y j ∨ y j + (j.val + 1) ≤ y i

/-- The recursive search decides completion around an arbitrary list of obstacles. -/
def H2 : Prop :=
  ∀ (w h k : ℕ) (placed : List GridSquare), gridFits w h k placed = true ↔
    ∃ x y : Fin k → ℕ,
      (∀ i, x i + (i.val + 1) ≤ w ∧ y i + (i.val + 1) ≤ h) ∧
      (∀ i j, i ≠ j →
        x i + (i.val + 1) ≤ x j ∨ x j + (j.val + 1) ≤ x i ∨
        y i + (i.val + 1) ≤ y j ∨ y j + (j.val + 1) ≤ y i) ∧
      ∀ i q, q ∈ placed →
        x i + (i.val + 1) ≤ GridSquare.x q ∨ GridSquare.x q + GridSquare.side q ≤ x i ∨
        y i + (i.val + 1) ≤ GridSquare.y q ∨ GridSquare.y q + GridSquare.side q ≤ y i

/-- The nested scan retains a feasible minimum, including its initial seed. -/
def H3 : Prop :=
  ∀ (ok : ℕ → ℕ → Bool) (lo hi : ℕ) (seed : ℕ × ℕ), ok seed.1 seed.2 = true →
    let d : ℕ × ℕ := Id.run do
      let mut best := seed
      for w in [lo:hi] do
        for h in [w:hi] do
          if w * h < best.1 * best.2 && ok w h then
            best := (w, h)
      return best
    ok d.1 d.2 = true ∧ d.1 * d.2 ≤ seed.1 * seed.2 ∧
      ∀ w h, lo ≤ w → w ≤ h → h < hi → ok w h = true → d.1 * d.2 ≤ w * h

/-- The seed is a single stack, with the smaller squares at its base. -/
def H4 : Prop :=
  ∀ n : ℕ, Packs n n ((n * (n + 1) / 2 : ℕ) : ℝ)

theorem flooring : H1 := by
  intro n w h
  have round {s : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a + (s : ℝ) ≤ b) :
      ⌊a⌋₊ + s ≤ ⌊b⌋₊ := by
    rw [← Nat.floor_add_natCast ha]
    exact Nat.floor_mono hab
  have lift {s a : ℕ} {b : ℝ} (hs : 0 < s) (hab : a + s ≤ ⌊b⌋₊) :
      (a : ℝ) + (s : ℝ) ≤ b := by
    by_cases hb : 0 ≤ b
    · exact le_trans (by exact_mod_cast hab) (Nat.floor_le hb)
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb)] at hab
      omega
  constructor
  · rintro ⟨x, y, hb, hd⟩
    refine ⟨fun i => ⌊x i⌋₊, fun i => ⌊y i⌋₊, ?_, ?_⟩
    · intro i
      exact ⟨round (hb i).1 (hb i).2.2.1, round (hb i).2.1 (hb i).2.2.2⟩
    · intro i j hij
      rcases hd i j hij with e | e | e | e
      · exact Or.inl (round (hb i).1 e)
      · exact Or.inr (Or.inl (round (hb j).1 e))
      · exact Or.inr (Or.inr (Or.inl (round (hb i).2.1 e)))
      · exact Or.inr (Or.inr (Or.inr (round (hb j).2.1 e)))
  · rintro ⟨x, y, hb, hd⟩
    refine ⟨fun i => (x i : ℝ), fun i => (y i : ℝ), ?_, ?_⟩
    · intro i
      exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, lift (by omega) (hb i).1,
        lift (by omega) (hb i).2⟩
    · intro i j hij
      dsimp only
      rcases hd i j hij with e | e | e | e
      · exact Or.inl (by exact_mod_cast e)
      · exact Or.inr (Or.inl (by exact_mod_cast e))
      · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast e)))
      · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast e)))

theorem grid_completion : H2 := by
  intro w h k
  induction k with
  | zero =>
    intro placed
    constructor
    · intro _
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · intro _
      rfl
  | succ k ih =>
    intro placed
    simp only [gridFits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      List.all_eq_true, Bool.or_eq_true, or_assoc]
    constructor
    · rintro ⟨⟨_, _⟩, X, hX, Y, hY, hO, hR⟩
      rename_i hw hh
      obtain ⟨x, y, hb, hd, ho⟩ := (ih _).1 hR
      refine ⟨Fin.snoc x X, Fin.snoc y Y, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]
          exact ⟨by omega, by omega⟩
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hb j
      · intro i j
        refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun j hij => ?_) j
          · exact fun e => (e rfl).elim
          · have e := ho j (GridSquare.mk X Y (k + 1)) (by simp)
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            dsimp only at e
            tauto
        · refine Fin.lastCases ?_ (fun j hij => ?_) j
          · intro _
            have e := ho i (GridSquare.mk X Y (k + 1)) (by simp)
            simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] using e
          · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
              hd i j (fun e => hij (congrArg Fin.castSucc e))
      · intro i
        refine Fin.lastCases ?_ (fun j q hq => ?_) i
        · simpa only [Fin.snoc_last, Fin.val_last] using hO
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
            ho j q (List.mem_cons_of_mem _ hq)
    · rintro ⟨x, y, hb, hd, ho⟩
      let l := Fin.last k
      obtain ⟨hw, hh⟩ := hb l
      change x l + (k + 1) ≤ w at hw
      change y l + (k + 1) ≤ h at hh
      refine ⟨⟨by omega, by omega⟩, x l, by omega, y l, by omega, ho l, ?_⟩
      apply (ih _).2
      refine ⟨fun i => x i.castSucc, fun i => y i.castSucc, fun i => hb i.castSucc, ?_, ?_⟩
      · intro i j hij
        exact hd i.castSucc j.castSucc (fun e => hij (Fin.ext (congrArg (fun z : Fin (k + 1) => z.val) e)))
      · intro i q hq
        rcases List.mem_cons.mp hq with rfl | e
        · exact hd i.castSucc l (by
            intro e
            have hv := congrArg Fin.val e
            change i.val = k at hv
            exact (Nat.ne_of_lt i.isLt) hv)
        · exact ho i.castSucc q e

theorem stack_seed : H4 := by
  intro n
  let T (i : ℕ) := i * (i + 1) / 2
  have hsum (i : ℕ) : (∑ j ∈ Finset.range (i + 1), j) = T i := by
    rw [Finset.sum_range_id, Nat.add_sub_cancel]
    exact congrArg (· / 2) (Nat.mul_comm (i + 1) i)
  have step (i : ℕ) : T i + (i + 1) = T (i + 1) := by
    rw [← hsum i, ← hsum (i + 1)]
    exact (Finset.sum_range_succ (fun j : ℕ => j) (i + 1)).symm
  have mono : Monotone T := by
    apply monotone_nat_of_le_succ
    intro i
    rw [← step]
    omega
  refine ⟨fun _ => 0, fun i => (T i.val : ℝ), ?_, ?_⟩
  · intro i
    refine ⟨le_rfl, Nat.cast_nonneg _, ?_, ?_⟩
    · rw [zero_add]
      exact_mod_cast i.isLt
    · change (T i.val : ℝ) + ((i.val + 1 : ℕ) : ℝ) ≤ (T n : ℝ)
      exact_mod_cast (step i.val).trans_le (mono i.isLt)
  · intro i j hij
    change (0 : ℝ) + _ ≤ 0 ∨ (0 : ℝ) + _ ≤ 0 ∨
      (T i.val : ℝ) + ((i.val + 1 : ℕ) : ℝ) ≤ (T j.val : ℝ) ∨
      (T j.val : ℝ) + ((j.val + 1 : ℕ) : ℝ) ≤ (T i.val : ℝ)
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with e | e
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast (step i.val).trans_le (mono e))))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast (step j.val).trans_le (mono e))))

open private Std.Legacy.Range.forIn'.loop from Init.Data.Range.Basic

private theorem for_range {α : Type} (lo hi : ℕ) (a : α) (f : ℕ → α → α) :
    ForIn.forIn (m := Id) [lo:hi] a (fun i x => pure (.yield (f i x))) =
      (List.range' lo (hi - lo)).foldl (fun x i => f i x) a := by
  unfold ForIn.forIn instForInOfForIn' ForIn'.forIn' Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad
  dsimp only
  unfold Std.Legacy.Range.forIn'
  have run (d : ℕ) : ∀ (i : ℕ) (x : α) (hs : _) (ht : _), hi - i = d →
      Std.Legacy.Range.forIn'.loop (m := Id) [lo:hi]
        (fun j _ b => pure (.yield (f j b))) x i hs ht =
      (List.range' i (hi - i)).foldl (fun x j => f j x) x := by
    induction d with
    | zero =>
      intro i x hs ht hd
      have hstop : ¬ i < [lo:hi].stop := by change ¬ i < hi; omega
      rw [Std.Legacy.Range.forIn'.loop, dif_neg hstop, hd]
      rfl
    | succ d ih =>
      intro i x hs ht hd
      have hgo : i < [lo:hi].stop := by change i < hi; omega
      rw [Std.Legacy.Range.forIn'.loop, dif_pos hgo, hd]
      have hs' : ((i + 1) - [lo:hi].start) % [lo:hi].step = 0 := Nat.mod_one _
      have ht' : [lo:hi].start ≤ i + 1 := ht.trans (Nat.le_succ i)
      have e := ih (i + 1) (f i x) hs' ht' (by omega)
      rw [show hi - (i + 1) = d by omega] at e
      exact e
  exact run (hi - lo) lo a _ _ rfl

theorem scan_minimum : H3 := by
  intro ok lo hi seed hseed d
  let update (w h : ℕ) (p : ℕ × ℕ) :=
    if w * h < p.1 * p.2 && ok w h then (w, h) else p
  let inner (w : ℕ) (p : ℕ × ℕ) :=
    ForIn.forIn (m := Id) [w:hi] p (fun h q => pure (.yield (update w h q)))
  have step_eq (w h : ℕ) (p : ℕ × ℕ) :
      (if w * h < p.1 * p.2 && ok w h then (pure (.yield (w, h)) : Id (ForInStep (ℕ × ℕ)))
        else pure (.yield p)) = pure (.yield (update w h p)) := by
    unfold update
    split <;> rfl
  have hd : d = ForIn.forIn (m := Id) [lo:hi] seed (fun w q => pure (.yield (inner w q))) := by
    change ForIn.forIn (m := Id) [lo:hi] seed (fun w q => pure (.yield
      (ForIn.forIn (m := Id) [w:hi] q (fun h p =>
        if w * h < p.1 * p.2 && ok w h then pure (.yield (w, h)) else pure (.yield p))))) = _
    simp_rw [step_eq]
    rfl
  rw [hd, for_range]
  let area (p : ℕ × ℕ) := p.1 * p.2
  let valid (p : ℕ × ℕ) := ok p.1 p.2 = true
  have fold_min (f : ℕ → (ℕ × ℕ) → (ℕ × ℕ)) (R : ℕ → ℕ → ℕ → Prop)
      (hf : ∀ i p, valid p → valid (f i p) ∧ area (f i p) ≤ area p ∧
        ∀ w h, R i w h → ok w h = true → area (f i p) ≤ w * h) :
      ∀ (xs : List ℕ) (p : ℕ × ℕ), valid p →
        let q := xs.foldl (fun q i => f i q) p
        valid q ∧ area q ≤ area p ∧
          ∀ i ∈ xs, ∀ w h, R i w h → ok w h = true → area q ≤ w * h := by
    intro xs
    induction xs with
    | nil =>
      intro p hp
      exact ⟨hp, le_rfl, fun _ hi => (List.not_mem_nil hi).elim⟩
    | cons i xs ih =>
      intro p hp
      obtain ⟨hv, hp', hfirst⟩ := hf i p hp
      obtain ⟨hq, hq', hrest⟩ := ih (f i p) hv
      refine ⟨hq, hq'.trans hp', ?_⟩
      intro j hj w h hR hok
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact hq'.trans (hfirst w h hR hok)
      · exact hrest j hmem w h hR hok
  have inner_min (w : ℕ) (p : ℕ × ℕ) (hp : valid p) :
      valid (inner w p) ∧ area (inner w p) ≤ area p ∧
      ∀ a b, a = w ∧ w ≤ b ∧ b < hi → ok a b = true → area (inner w p) ≤ a * b := by
    dsimp only [inner]
    rw [for_range]
    have upd (i : ℕ) (q : ℕ × ℕ) (hq : valid q) :
        valid (update w i q) ∧ area (update w i q) ≤ area q ∧
        ∀ a b, a = w ∧ b = i → ok a b = true → area (update w i q) ≤ a * b := by
      dsimp only [update]
      split <;> rename_i htest
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at htest
        exact ⟨htest.2, htest.1.le, by rintro _ _ ⟨rfl, rfl⟩ _; exact le_rfl⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at htest
        refine ⟨hq, le_rfl, ?_⟩
        rintro _ _ ⟨rfl, rfl⟩ hok
        exact le_of_not_gt (fun hlt => htest ⟨hlt, hok⟩)
    obtain ⟨hv, harea, hm⟩ :=
      fold_min (update w) (fun i a b => a = w ∧ b = i) upd (List.range' w (hi - w)) p hp
    refine ⟨hv, harea, ?_⟩
    rintro a b ⟨rfl, hab, hb⟩ hok
    exact hm b (List.mem_range'_1.mpr ⟨hab, by omega⟩) a b ⟨rfl, rfl⟩ hok
  obtain ⟨hv, harea, hm⟩ :=
    fold_min inner (fun i a b => a = i ∧ i ≤ b ∧ b < hi) inner_min (List.range' lo (hi - lo)) seed hseed
  refine ⟨hv, harea, ?_⟩
  intro w h hlo hwh hhi hok
  exact hm w (List.mem_range'_1.mpr ⟨hlo, by omega⟩) w h ⟨rfl, hwh, hhi⟩ hok

private theorem grid_iff (a : H1) (b : H2) (n w h : ℕ) :
    gridFits w h n [] = true ↔ Packs n w h := by
  rw [a n (w : ℝ) (h : ℝ), b w h n []]
  simp

private theorem swap_pack {n : ℕ} {w h : ℝ} (hp : Packs n w h) : Packs n h w := by
  obtain ⟨x, y, hb, hd⟩ := hp
  refine ⟨y, x, ?_, ?_⟩
  · intro i
    obtain ⟨a, b, c, d⟩ := hb i
    exact ⟨b, a, d, c⟩
  · intro i j hij
    have := hd i j hij
    tauto

private theorem pack_dims {n : ℕ} {w h : ℝ} (hn : 0 < n) (hp : Packs n w h) :
    (n : ℝ) ≤ w ∧ (n : ℝ) ≤ h := by
  obtain ⟨x, y, hb, _⟩ := hp
  obtain ⟨a, b, c, d⟩ := hb ⟨n - 1, by omega⟩
  have he : n - 1 + 1 = n := by omega
  change x _ + ((n - 1 + 1 : ℕ) : ℝ) ≤ w at c
  change y _ + ((n - 1 + 1 : ℕ) : ℝ) ≤ h at d
  rw [he] at c d
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_77005.main := by
  intro a b c stack n hn
  have hn' : 0 < n := by rcases hn with h | h <;> omega
  let row := n * (n + 1) / 2
  have hseed := (grid_iff a b n n row).2 (stack n)
  have hc := c (fun w h => gridFits w h n []) n (row + 1) (n, row) hseed
  change gridFits (bestRectangle n).1 (bestRectangle n).2 n [] = true ∧
    (bestRectangle n).1 * (bestRectangle n).2 ≤ n * row ∧
    (∀ w h, n ≤ w → w ≤ h → h < row + 1 → gridFits w h n [] = true →
      (bestRectangle n).1 * (bestRectangle n).2 ≤ w * h) at hc
  obtain ⟨hf, hseedmin, hmin⟩ := hc
  refine ⟨(grid_iff a b n _ _).1 hf, ?_⟩
  intro w h hp
  have hwpos : 0 ≤ w := le_trans (Nat.cast_nonneg n) (pack_dims hn' hp).1
  have hhpos : 0 ≤ h := le_trans (Nat.cast_nonneg n) (pack_dims hn' hp).2
  let u := ⌊w⌋₊
  let v := ⌊h⌋₊
  have hp' : Packs n (u : ℝ) (v : ℝ) := by
    have hh := (a n w h).1 hp
    apply (a n (u : ℝ) (v : ℝ)).2
    simpa [u, v] using hh
  have ordered (s t : ℕ) (hst : s ≤ t) (hs : Packs n (s : ℝ) (t : ℝ)) :
      (bestRectangle n).1 * (bestRectangle n).2 ≤ s * t := by
    have hs' : n ≤ s := by exact_mod_cast (pack_dims hn' hs).1
    by_cases ht : t < row + 1
    · exact hmin s t hs' hst ht ((grid_iff a b n s t).2 hs)
    · exact hseedmin.trans (Nat.mul_le_mul hs' (by omega))
  have hu : (bestRectangle n).1 * (bestRectangle n).2 ≤ u * v := by
    rcases le_total u v with huv | hvu
    · exact ordered u v huv hp'
    · rw [Nat.mul_comm u v]
      exact ordered v u hvu (swap_pack hp')
  have hcast : ((bestRectangle n).1 : ℝ) * (bestRectangle n).2 ≤ (u : ℝ) * v := by
    exact_mod_cast hu
  exact hcast.trans (mul_le_mul (Nat.floor_le hwpos) (Nat.floor_le hhpos)
    (Nat.cast_nonneg v) hwpos)

end OMA.R_mo_77005_R1

import OMAReductions.R_mo_471302_R1

/-!
An infinite-board strategy splice and the forced-reply alternative for five in a row.

Credit: @connoranderson
-/

namespace OMA.R_mo_471302_R1_H2_R1

open OMA.S_mo_471302 (Cell Opening HasLine turn vacantInOpening stonesAfter CanForceWin)

private lemma turn_shift (f : Bool) (n : ℕ) : turn f (n+1) = turn (!f) n := by
  unfold turn
  split <;> split <;> simp_all <;> omega

private lemma vac_add (o : Opening) (f : Bool) (x c : Cell) :
    vacantInOpening (fun b => if b = f then insert x (o b) else o b) c ↔
      vacantInOpening o c ∧ c ≠ x := by
  constructor
  · intro h
    have hf := h f
    simp at hf
    refine ⟨fun b => ?_, hf.1⟩
    by_cases hb : b = f
    · subst b
      exact hf.2
    · simpa only [if_neg hb] using h b
  · rintro ⟨h, ne⟩ b
    dsimp only
    split
    · exact fun hv => (Finset.mem_insert.mp hv).elim ne (h b)
    · exact h b

private lemma tail_board (o : Opening) (f : Bool) (a : ℕ → Cell) (n : ℕ) (p : Bool) :
    stonesAfter o f a (n+1) p =
      stonesAfter (fun b => if b = f then insert (a 0) (o b) else o b)
        (!f) (fun i => a (i+1)) n p := by
  ext c
  simp only [stonesAfter, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨i, hi, ht, he⟩)
    · left
      split
      · exact Finset.mem_insert_of_mem h
      · exact h
    · cases i with
      | zero =>
        have h : f = p := by simpa [turn] using ht
        exact Or.inl (by rw [if_pos h.symm, ← he]; exact Finset.mem_insert_self _ _)
      | succ i =>
        exact Or.inr ⟨i, by omega, (turn_shift f i).symm.trans ht, he⟩
  · rintro (h | ⟨i, hi, ht, he⟩)
    · split at h
      · rename_i hp
        rcases Finset.mem_insert.mp h with hx | ho
        · exact Or.inr ⟨0, by omega, by simpa [turn] using hp.symm, hx.symm⟩
        · exact Or.inl ho
      · exact Or.inl h
    · exact Or.inr ⟨i+1, by omega, (turn_shift f i).trans ht, he⟩

private lemma board_zero (o : Opening) (f : Bool) (a : ℕ → Cell) (p : Bool) :
    stonesAfter o f a 0 p = (o p : Set Cell) := by
  ext
  simp [stonesAfter]

/-- Assemble a strategy from its continuations. If it is our turn, only the
chosen move needs a continuation. Otherwise every legal first move needs one. -/
theorem splice {k : ℕ} {o : Opening} {f p : Bool} {x : Cell}
    (hx : vacantInOpening o x) (h0 : ¬ HasLine k (o (!p) : Set Cell))
    (h : ∀ c : Cell, vacantInOpening o c ∧ (f = p → c = x) →
      CanForceWin k (fun b => if b = f then insert c (o b) else o b) (!f) p) :
    CanForceWin k o f p := by
  classical
  let ok := fun c => vacantInOpening o c ∧ (f = p → c = x)
  let s : List Cell → Cell
    | [] => x
    | c :: l => if hc : ok c then (h c hc).choose l else
        (OMA.R_mo_471302_R1.fresh_cell o (c :: l)).choose
  refine ⟨s, ?_, ?_⟩
  · intro l hn hv ht
    cases l with
    | nil => exact ⟨hx, by simp⟩
    | cons c l =>
      by_cases hc : ok c
      · rw [show s (c :: l) = (h c hc).choose l by simp [s, hc]]
        rw [List.nodup_cons] at hn
        rw [List.length_cons, turn_shift] at ht
        have hs := (h c hc).choose_spec.1 l hn.2 (by
          intro y hy
          exact (vac_add o f c y).mpr ⟨hv y (List.mem_cons_of_mem _ hy), by
            intro he; subst y; exact hn.1 hy⟩) ht
        rw [vac_add] at hs
        exact ⟨hs.1.1, fun ha => (List.mem_cons.mp ha).elim hs.1.2 hs.2⟩
      · simpa only [s, dif_neg hc] using (OMA.R_mo_471302_R1.fresh_cell o (c :: l)).choose_spec
  intro a ha hv follow
  have hc : ok (a 0) := ⟨hv 0, fun he => follow 0 (by simpa [turn] using he)⟩
  have hinj : Function.Injective (fun i : ℕ => a (i+1)) :=
    fun _ _ he => Nat.succ.inj (ha he)
  obtain ⟨n, hn, hsafe⟩ := (h (a 0) hc).choose_spec.2 (fun i => a (i+1)) hinj
    (fun i => (vac_add o f (a 0) _).mpr ⟨hv _, fun he => Nat.succ_ne_zero i (ha he)⟩)
    (by
      intro i hi
      have hs := follow (i+1) ((turn_shift f i).trans hi)
      rw [List.ofFn_succ] at hs
      simpa only [Fin.val_zero, Fin.val_succ, s, dif_pos hc] using hs)
  refine ⟨n+1, by rwa [tail_board], ?_⟩
  intro m hm
  cases m with
  | zero => rwa [board_zero]
  | succ m =>
    rw [tail_board]
    exact hsafe m (by omega)

private lemma win_now {k : ℕ} {o : Opening} {f p : Bool}
    (h : HasLine k (o p : Set Cell)) : CanForceWin k o f p := by
  let fresh := OMA.R_mo_471302_R1.fresh_cell o
  exact ⟨fun l => (fresh l).choose, fun l _ _ _ => (fresh l).choose_spec,
    fun a _ _ _ => ⟨0, by rwa [board_zero], fun _ hm => (Nat.not_lt_zero _ hm).elim⟩⟩

private lemma win_in_one {k : ℕ} {o : Opening} {f : Bool} {x : Cell}
    (hx : vacantInOpening o x) (h0 : ¬ HasLine k (o (!f) : Set Cell))
    (h : HasLine k (insert x (o f : Set Cell))) : CanForceWin k o f f := by
  apply splice hx h0
  rintro c ⟨_, he⟩
  apply win_now
  simpa [he rfl] using h

private lemma one_turn {k : ℕ} {o : Opening} {f : Bool}
    (hd : Disjoint (o false) (o true))
    (hs : ∀ b, ¬ HasLine k (o b : Set Cell))
    (hn : ∀ b, ¬ CanForceWin k o f b) (x : Cell) (hx : vacantInOpening o x)
    (ht : HasLine k (insert x (o (!f) : Set Cell))) :
    let u : Opening := fun b => if b = f then insert x (o b) else o b
    Disjoint (u false) (u true) ∧ (∀ b, ¬ HasLine k (u b : Set Cell)) ∧
      (∀ b, ¬ CanForceWin k u (!f) b) := by
  intro u
  have safe (c : Cell) (hv : vacantInOpening o c) :
      ¬ HasLine k (insert c (o f : Set Cell)) :=
    fun h => hn f (win_in_one hv (hs _) h)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left] at hd ⊢
    intro y h₁ h₂
    cases f with
    | false =>
      change y ∈ insert x (o false) at h₁
      change y ∈ o true at h₂
      rcases Finset.mem_insert.mp h₁ with rfl | h
      · exact hx true h₂
      · exact hd h h₂
    | true =>
      change y ∈ o false at h₁
      change y ∈ insert x (o true) at h₂
      rcases Finset.mem_insert.mp h₂ with rfl | h
      · exact hx false h₁
      · exact hd h₁ h
  · intro b
    by_cases h : b = f
    · subst b
      simpa [u] using safe x hx
    · simpa [u, h] using hs b
  · intro b win
    apply hn b
    apply splice hx (hs _)
    rintro c ⟨hc, he⟩
    by_cases h : c = x
    · subst c
      exact win
    · have hb : b = !f := Bool.eq_not_of_ne (fun h' => h (he h'.symm))
      subst b
      apply win_in_one ((vac_add o f c x).mpr ⟨hx, Ne.symm h⟩)
      · simpa using safe c hc
      · simpa using ht

/-- The remaining tactical case has no immediate win on either side and no move
by the player to move creating two different winning cells. -/
def H1 : Prop := ∀ (o : Opening) (f : Bool),
  Disjoint (o false) (o true) →
  (∀ b, ¬ HasLine 5 (o b : Set Cell)) →
  (∀ b x, vacantInOpening o x → ¬ HasLine 5 (insert x (o b : Set Cell))) →
  (∀ x, vacantInOpening o x →
    ∀ y z, vacantInOpening o y → vacantInOpening o z → y ≠ x → z ≠ x →
      HasLine 5 (insert y (insert x (o f : Set Cell))) →
      HasLine 5 (insert z (insert x (o f : Set Cell))) → y = z) →
  ∃ p, CanForceWin 5 o f p

/-- Purely geometric obstruction. Each step of the proposed infinite sequence
blocks the sole winning cell of the opponent and the mover has no winning cell.
The next threat must therefore be created by the block itself. -/
def H2 : Prop := ¬ ∃ (o : ℕ → Opening) (f : ℕ → Bool) (a : ℕ → Cell),
  Disjoint (o 0 false) (o 0 true) ∧
  ∀ n, (∀ b, ¬ HasLine 5 (o n b : Set Cell)) ∧
    f (n+1) = !f n ∧
    o (n+1) = (fun b => if b = f n then insert (a n) (o n b) else o n b) ∧
    vacantInOpening (o n) (a n) ∧
    (∀ x, vacantInOpening (o n) x →
      ¬ HasLine 5 (insert x (o n (f n) : Set Cell))) ∧
    (∀ x, vacantInOpening (o n) x →
      (HasLine 5 (insert x (o n (!(f n)) : Set Cell)) ↔ x = a n))

lemma forced {k : ℕ} {o : Opening} {f : Bool}
    (hd : Disjoint (o false) (o true))
    (hs : ∀ b, ¬ HasLine k (o b : Set Cell))
    (hn : ∀ b, ¬ CanForceWin k o f b)
    (x : Cell) (hx : vacantInOpening o x)
    (ht : HasLine k (insert x (o (!f) : Set Cell))) :
    ∀ y, vacantInOpening o y → (HasLine k (insert y (o (!f) : Set Cell)) ↔ y = x) := by
  intro y hy
  refine ⟨?_, fun he => he.symm ▸ ht⟩
  intro hl
  by_contra he
  obtain ⟨_, safe, none⟩ := one_turn hd hs hn x hx ht
  apply none (!f)
  apply win_in_one ((vac_add o f x y).mpr ⟨hy, he⟩) (safe _)
  simpa using hl

private lemma must_block (h₁ : H1) {o : Opening} {f : Bool}
    (hd : Disjoint (o false) (o true))
    (hs : ∀ b, ¬ HasLine 5 (o b : Set Cell))
    (hn : ∀ b, ¬ CanForceWin 5 o f b) :
    ∃ x, vacantInOpening o x ∧ HasLine 5 (insert x (o (!f) : Set Cell)) := by
  classical
  by_contra h
  have no (b : Bool) (x : Cell) (hx : vacantInOpening o x) :
      ¬ HasLine 5 (insert x (o b : Set Cell)) := by
    by_cases hb : b = f
    · subst b
      exact fun hw => hn f (win_in_one hx (hs _) hw)
    · rw [Bool.eq_not_of_ne hb]
      exact fun hw => h ⟨x, hx, hw⟩
  apply (show ¬ ∃ p, CanForceWin 5 o f p from fun ⟨p, hp⟩ => hn p hp)
  apply h₁ o f hd hs no
  intro x hx y z hy hz hyx hzx wy wz
  by_contra hne
  apply hn f
  apply splice hx (hs _)
  rintro c ⟨_, he⟩
  rw [he rfl]
  apply splice ((vac_add o f x y).mpr ⟨hy, hyx⟩)
  · simpa using hs (!f)
  rintro d ⟨hd', _⟩
  have hdv := (vac_add o f x d).mp hd'
  have safe := no (!f) d hdv.1
  rw [Bool.not_not]
  by_cases dy : d = y
  · apply win_in_one ((vac_add _ (!f) d z).mpr
      ⟨(vac_add o f x z).mpr ⟨hz, hzx⟩, by exact fun e => hne (dy.symm.trans e.symm)⟩)
    · simpa using safe
    · simpa using wz
  · apply win_in_one ((vac_add _ (!f) d y).mpr
      ⟨(vac_add o f x y).mpr ⟨hy, hyx⟩, Ne.symm dy⟩)
    · simpa using safe
    · simpa using wy

/-- If quiet positions are settled, any remaining counterexample generates
an infinite sequence of unique forced replies from that very opening. -/
theorem resolve (h₁ : H1) (h₂ : H2) (o : Opening) (f : Bool)
    (hd : Disjoint (o false) (o true))
    (hs : ∀ b, ¬ HasLine 5 (o b : Set Cell)) :
    ∃ p, CanForceWin 5 o f p := by
  classical
  by_contra hn
  push Not at hn
  let D := {z : Opening × Bool // Disjoint (z.1 false) (z.1 true) ∧
    (∀ b, ¬ HasLine 5 (z.1 b : Set Cell)) ∧ (∀ b, ¬ CanForceWin 5 z.1 z.2 b)}
  let s : D := ⟨(o, f), hd, hs, hn⟩
  have step (z : D) := must_block h₁ z.2.1 z.2.2.1 z.2.2.2
  choose a ha ht using step
  let next : D → D := fun z =>
    ⟨((fun b => if b = z.1.2 then insert (a z) (z.1.1 b) else z.1.1 b), !z.1.2),
      one_turn z.2.1 z.2.2.1 z.2.2.2 (a z) (ha z) (ht z)⟩
  let r : ℕ → D := fun n => next^[n] s
  apply h₂
  refine ⟨fun n => (r n).1.1, fun n => (r n).1.2, fun n => a (r n), hd, ?_⟩
  intro n
  have he : r (n+1) = next (r n) := Function.iterate_succ_apply' next n s
  let z := r n
  refine ⟨z.2.2.1, ?_, ?_, ha z, ?_, forced z.2.1 z.2.2.1 z.2.2.2 (a z) (ha z) (ht z)⟩
  · exact congrArg (fun w : D => w.1.2) he
  · exact congrArg (fun w : D => w.1.1) he
  · intro x hx hw
    exact z.2.2.2 _ (win_in_one hx (z.2.2.1 _) hw)

theorem main : H1 → H2 → OMA.R_mo_471302_R1.H2 := by
  intro h₁ h₂ o f hd hs _
  exact resolve h₁ h₂ o f hd hs

end OMA.R_mo_471302_R1_H2_R1

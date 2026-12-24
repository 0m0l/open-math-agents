import OMAReductions.R_mo_471302_six_R1

-- Step mo-471302-six.R1.H1: hypothesis H1 of reduction mo-471302-six.R1
-- Credit: @SkylerIreland
-- H1 := ¬ CanForceWin 6 (fun _ => ∅) false true
-- Strategy stealing: Black plays a spare stone, then answers as the assumed winning White strategy
-- would in a virtual game without it, replacing the spare whenever that strategy asks for its cell.
-- Both players would then complete six in a row first in the same play, which is impossible.

open OMA.S_mo_471302_six (Cell HasLine turn vacantInOpening stonesAfter CanForceWin)

namespace OMA.Steal_mo_471302_six

lemma exists_fresh (h : List Cell) : ∃ c : Cell, c ∉ h := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset h.toFinset
  exact ⟨c, by simpa using hc⟩

noncomputable def fresh (h : List Cell) : Cell := Classical.choose (exists_fresh h)

lemma fresh_spec (h : List Cell) : fresh h ∉ h := Classical.choose_spec (exists_fresh h)

/-- Real history, virtual history and spare stone after `t` real moves, when Black steals the
strategy `σ` of White. -/
noncomputable def st (σ : List Cell → Cell) : ℕ → List Cell × List Cell × Cell
  | 0 => ([], [], (0, 0))
  | t + 1 =>
    if t = 0 then ([fresh []], [], fresh [])
    else if t % 2 = 1 then
      ((st σ t).1 ++ [σ (st σ t).1], (st σ t).2.1 ++ [σ (st σ t).1], (st σ t).2.2)
    else if σ (st σ t).2.1 ∈ (st σ t).1 then
      ((st σ t).1 ++ [fresh (st σ t).1], (st σ t).2.1 ++ [σ (st σ t).2.1], fresh (st σ t).1)
    else
      ((st σ t).1 ++ [σ (st σ t).2.1], (st σ t).2.1 ++ [σ (st σ t).2.1], (st σ t).2.2)

/-- The real move number `t`. -/
noncomputable def mv (σ : List Cell → Cell) (t : ℕ) : Cell :=
  if t = 0 then fresh []
  else if t % 2 = 1 then σ (st σ t).1
  else if σ (st σ t).2.1 ∈ (st σ t).1 then fresh (st σ t).1
  else σ (st σ t).2.1

/-- The move added to the virtual history at real step `t` (for `t ≠ 0`). -/
noncomputable def vm (σ : List Cell → Cell) (t : ℕ) : Cell :=
  if t % 2 = 1 then σ (st σ t).1 else σ (st σ t).2.1

lemma st_one (σ : List Cell → Cell) : st σ 1 = ([fresh []], [], fresh []) := by
  simp [st]

lemma st_odd (σ : List Cell → Cell) {t : ℕ} (ht : t % 2 = 1) :
    st σ (t + 1) =
      ((st σ t).1 ++ [σ (st σ t).1], (st σ t).2.1 ++ [σ (st σ t).1], (st σ t).2.2) := by
  have h0 : t ≠ 0 := by omega
  rw [st, if_neg h0, if_pos ht]

lemma st_even_in (σ : List Cell → Cell) {t : ℕ} (h0 : t ≠ 0) (ht : t % 2 = 0)
    (hc : σ (st σ t).2.1 ∈ (st σ t).1) :
    st σ (t + 1) =
      ((st σ t).1 ++ [fresh (st σ t).1], (st σ t).2.1 ++ [σ (st σ t).2.1],
        fresh (st σ t).1) := by
  have h1 : ¬ t % 2 = 1 := by omega
  rw [st, if_neg h0, if_neg h1, if_pos hc]

lemma st_even_out (σ : List Cell → Cell) {t : ℕ} (h0 : t ≠ 0) (ht : t % 2 = 0)
    (hc : σ (st σ t).2.1 ∉ (st σ t).1) :
    st σ (t + 1) =
      ((st σ t).1 ++ [σ (st σ t).2.1], (st σ t).2.1 ++ [σ (st σ t).2.1], (st σ t).2.2) := by
  have h1 : ¬ t % 2 = 1 := by omega
  rw [st, if_neg h0, if_neg h1, if_neg hc]

lemma st_fst_succ (σ : List Cell → Cell) (t : ℕ) :
    (st σ (t + 1)).1 = (st σ t).1 ++ [mv σ t] := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp [st, mv]
  · have h0 : t ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · by_cases hc : σ (st σ t).2.1 ∈ (st σ t).1
      · have h1 : ¬ t % 2 = 1 := by omega
        rw [st_even_in σ h0 ht hc, mv, if_neg h0, if_neg h1, if_pos hc]
      · have h1 : ¬ t % 2 = 1 := by omega
        rw [st_even_out σ h0 ht hc, mv, if_neg h0, if_neg h1, if_neg hc]
    · rw [st_odd σ ht, mv, if_neg h0, if_pos ht]

lemma st_snd_succ (σ : List Cell → Cell) {t : ℕ} (h0 : t ≠ 0) :
    (st σ (t + 1)).2.1 = (st σ t).2.1 ++ [vm σ t] := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · by_cases hc : σ (st σ t).2.1 ∈ (st σ t).1
    · have h1 : ¬ t % 2 = 1 := by omega
      rw [st_even_in σ h0 ht hc, vm, if_neg h1]
    · have h1 : ¬ t % 2 = 1 := by omega
      rw [st_even_out σ h0 ht hc, vm, if_neg h1]
  · rw [st_odd σ ht, vm, if_pos ht]

lemma hist_eq (σ : List Cell → Cell) (t : ℕ) :
    (st σ t).1 = List.ofFn (fun j : Fin t => mv σ j.val) := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st_fst_succ, ih, List.ofFn_succ', List.concat_eq_append]
    simp

lemma vhist_eq (σ : List Cell → Cell) (u : ℕ) :
    (st σ (u + 1)).2.1 = List.ofFn (fun j : Fin u => vm σ (j.val + 1)) := by
  induction u with
  | zero => simp [st]
  | succ u ih =>
    rw [st_snd_succ σ (Nat.succ_ne_zero u), ih, List.ofFn_succ', List.concat_eq_append]
    simp

lemma nodup_snoc {l : List Cell} {x : Cell} (hl : l.Nodup) (hx : x ∉ l) :
    (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, List.nodup_cons]
    rw [List.nodup_cons] at hl
    refine ⟨?_, ih hl.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
    rw [List.mem_append, List.mem_singleton]
    rintro (h | rfl)
    · exact hl.1 h
    · exact hx (by simp)

/-- The invariant of the stolen play after `t ≥ 1` real moves. -/
def Inv (σ : List Cell → Cell) (t : ℕ) : Prop :=
  (st σ t).1.Nodup ∧ (st σ t).2.1.Nodup ∧
    (∀ x, x ∈ (st σ t).1 ↔ (x ∈ (st σ t).2.1 ∨ x = (st σ t).2.2)) ∧
    (st σ t).2.2 ∉ (st σ t).2.1 ∧
    ∃ i < t, i % 2 = 0 ∧ mv σ i = (st σ t).2.2

lemma len_snd (σ : List Cell → Cell) (u : ℕ) : (st σ (u + 1)).2.1.length = u := by
  rw [vhist_eq]; simp

lemma len_fst (σ : List Cell → Cell) (t : ℕ) : (st σ t).1.length = t := by
  rw [hist_eq]; simp

lemma inv_all (σ : List Cell → Cell)
    (hl : ∀ h : List Cell, h.Nodup → h.length % 2 = 1 → σ h ∉ h) :
    ∀ t, Inv σ (t + 1) := by
  intro t
  induction t with
  | zero =>
    rw [Inv, st_one]
    refine ⟨by simp, by simp, by simp, by simp, ⟨0, by omega, rfl, by simp [mv]⟩⟩
  | succ t ih =>
    obtain ⟨nd1, nd2, mem, so, sb⟩ := ih
    have h0 : t + 1 ≠ 0 := by omega
    have hsub : ∀ x, x ∈ (st σ (t + 1)).2.1 → x ∈ (st σ (t + 1)).1 :=
      fun x hx => (mem x).2 (Or.inl hx)
    have hspare : (st σ (t + 1)).2.2 ∈ (st σ (t + 1)).1 := (mem _).2 (Or.inr rfl)
    rcases Nat.mod_two_eq_zero_or_one (t + 1) with ht | ht
    · -- Black steals: the strategy's answer to the virtual history
      have hlen : (st σ (t + 1)).2.1.length % 2 = 1 := by
        rw [len_snd]; omega
      have hc_out : σ (st σ (t + 1)).2.1 ∉ (st σ (t + 1)).2.1 := hl _ nd2 hlen
      by_cases hc : σ (st σ (t + 1)).2.1 ∈ (st σ (t + 1)).1
      · have hce : σ (st σ (t + 1)).2.1 = (st σ (t + 1)).2.2 := by
          rcases (mem _).1 hc with h | h
          · exact absurd h hc_out
          · exact h
        have hf := fresh_spec (st σ (t + 1)).1
        rw [Inv, st_even_in σ h0 ht hc]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact nodup_snoc nd1 hf
        · exact nodup_snoc nd2 hc_out
        · intro x
          simp only [List.mem_append, List.mem_singleton]
          rw [mem x, hce]
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨fun h => hf (hsub _ h), fun h => hf (h ▸ hc)⟩
        · refine ⟨t + 1, by omega, ht, ?_⟩
          have h1 : ¬ (t + 1) % 2 = 1 := by omega
          rw [mv, if_neg h0, if_neg h1, if_pos hc]
      · rw [Inv, st_even_out σ h0 ht hc]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact nodup_snoc nd1 hc
        · exact nodup_snoc nd2 hc_out
        · intro x
          simp only [List.mem_append, List.mem_singleton]
          rw [mem x]
          tauto
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨so, fun h => hc (h ▸ hspare)⟩
        · obtain ⟨i, hi, hi2, hmv⟩ := sb
          exact ⟨i, by omega, hi2, hmv⟩
    · -- White's move, copied into the virtual history
      have hlen : (st σ (t + 1)).1.length % 2 = 1 := by
        rw [len_fst]; exact ht
      have hw : σ (st σ (t + 1)).1 ∉ (st σ (t + 1)).1 := hl _ nd1 hlen
      rw [Inv, st_odd σ ht]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact nodup_snoc nd1 hw
      · exact nodup_snoc nd2 (fun h => hw (hsub _ h))
      · intro x
        simp only [List.mem_append, List.mem_singleton]
        rw [mem x]
        tauto
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨so, fun h => hw (h ▸ hspare)⟩
      · obtain ⟨i, hi, hi2, hmv⟩ := sb
        exact ⟨i, by omega, hi2, hmv⟩

lemma turn_false_eq_true {i : ℕ} : turn false i = true ↔ i % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [turn, h]

lemma turn_false_eq_false {i : ℕ} : turn false i = false ↔ i % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [turn, h]

lemma hasLine_mono {L : ℕ} {A B : Set Cell} (h : HasLine L A) (hAB : A ⊆ B) : HasLine L B := by
  obtain ⟨s, dx, dy, hd, hj⟩ := h
  exact ⟨s, dx, dy, hd, fun j => hAB (hj j)⟩

lemma not_hasLine_empty : ¬ HasLine 6 (∅ : Set Cell) := by
  rintro ⟨s, dx, dy, hd, hj⟩
  simpa using hj ⟨0, by norm_num⟩

lemma mem_stonesAfter {moves : ℕ → Cell} {n : ℕ} {p : Bool} {c : Cell} :
    c ∈ stonesAfter (fun _ => ∅) false moves n p ↔ ∃ i < n, turn false i = p ∧ moves i = c := by
  simp [stonesAfter]

lemma stonesAfter_succ_sub {moves : ℕ → Cell} {n : ℕ} {p : Bool} (h : turn false n ≠ p) :
    stonesAfter (fun _ => ∅) false moves (n + 1) p ⊆ stonesAfter (fun _ => ∅) false moves n p := by
  intro c hc
  rw [mem_stonesAfter] at hc ⊢
  obtain ⟨i, hi, hti, hc⟩ := hc
  refine ⟨i, ?_, hti, hc⟩
  have : i ≠ n := by
    rintro rfl
    exact h hti
  omega

/-- Strategy stealing: the second player cannot force a win at six-in-a-row. -/
theorem white_cannot_win : ¬ CanForceWin 6 (fun _ => ∅) false true := by
  rintro ⟨σ, hlegal, hwin⟩
  have hl : ∀ h : List Cell, h.Nodup → h.length % 2 = 1 → σ h ∉ h := fun h hnd hlen =>
    (hlegal h hnd (fun _ _ => by simp [vacantInOpening]) (turn_false_eq_true.2 hlen)).2
  have hinv := inv_all σ hl
  -- the real play
  have hnd : ∀ t, (List.ofFn (fun j : Fin t => mv σ j.val)).Nodup := by
    intro t
    rw [← hist_eq]
    rcases t with _ | t
    · simp [st]
    · exact (hinv t).1
  have hinj : Function.Injective (mv σ) := by
    intro a b hab
    have h := List.nodup_ofFn.mp (hnd (a + b + 1))
    have := @h ⟨a, by omega⟩ ⟨b, by omega⟩ hab
    exact congrArg Fin.val this
  have hfollow : ∀ i, turn false i = true →
      mv σ i = σ (List.ofFn fun j : Fin i => mv σ j.val) := by
    intro i hi
    have hi1 := turn_false_eq_true.1 hi
    have h0 : i ≠ 0 := by omega
    rw [← hist_eq, mv, if_neg h0, if_pos hi1]
  -- the virtual play, in which the real Black answers as the second player with `σ`
  have hvnd : ∀ u, (List.ofFn (fun j : Fin u => vm σ (j.val + 1))).Nodup := by
    intro u
    rw [← vhist_eq]
    exact (hinv u).2.1
  have hvinj : Function.Injective (fun j => vm σ (j + 1)) := by
    intro a b hab
    have h := List.nodup_ofFn.mp (hvnd (a + b + 1))
    have := @h ⟨a, by omega⟩ ⟨b, by omega⟩ hab
    exact congrArg Fin.val this
  have hvfollow : ∀ i, turn false i = true →
      (fun j => vm σ (j + 1)) i =
        σ (List.ofFn fun j : Fin i => (fun j => vm σ (j + 1)) j.val) := by
    intro i hi
    have hi1 := turn_false_eq_true.1 hi
    have h1 : ¬ (i + 1) % 2 = 1 := by omega
    show vm σ (i + 1) = σ (List.ofFn fun j : Fin i => vm σ (j.val + 1))
    rw [← vhist_eq, vm, if_neg h1]
  obtain ⟨n, hWn, hBn⟩ := hwin (mv σ) hinj (fun _ => by simp [vacantInOpening]) hfollow
  obtain ⟨n', hVW, hVB⟩ :=
    hwin (fun j => vm σ (j + 1)) hvinj (fun _ => by simp [vacantInOpening]) hvfollow
  -- (a) the real White's stones are the virtual Black's stones
  have ha : ∀ m, stonesAfter (fun _ => ∅) false (mv σ) (m + 1) true ⊆
      stonesAfter (fun _ => ∅) false (fun j => vm σ (j + 1)) m false := by
    intro m c hc
    rw [mem_stonesAfter] at hc ⊢
    obtain ⟨i, hi, hti, rfl⟩ := hc
    have hi1 := turn_false_eq_true.1 hti
    refine ⟨i - 1, by omega, turn_false_eq_false.2 (by omega), ?_⟩
    have he : i - 1 + 1 = i := by omega
    have h0 : i ≠ 0 := by omega
    show vm σ (i - 1 + 1) = mv σ i
    rw [he]
    simp [mv, vm, h0, hi1]
  -- (b) the virtual White's stones are stones of the real Black
  have hb : stonesAfter (fun _ => ∅) false (fun j => vm σ (j + 1)) n' true ⊆
      stonesAfter (fun _ => ∅) false (mv σ) (n' + 1) false := by
    intro c hc
    rw [mem_stonesAfter] at hc ⊢
    obtain ⟨i, hi, hti, rfl⟩ := hc
    have hi1 := turn_false_eq_true.1 hti
    have hv : vm σ (i + 1) ∈ (st σ (i + 1 + 1)).2.1 := by
      rw [vhist_eq]
      exact List.mem_ofFn.2 ⟨⟨i, by omega⟩, rfl⟩
    obtain ⟨-, -, hmem, -, -⟩ := hinv (i + 1)
    have hr : vm σ (i + 1) ∈ (st σ (i + 1 + 1)).1 := (hmem _).2 (Or.inl hv)
    rw [hist_eq] at hr
    obtain ⟨⟨s, hs⟩, hse⟩ := List.mem_ofFn.1 hr
    refine ⟨s, by omega, ?_, hse⟩
    rcases Nat.mod_two_eq_zero_or_one s with h2 | h2
    · exact turn_false_eq_false.2 h2
    · exfalso
      have h0 : s ≠ 0 := by omega
      have hsv : mv σ s = vm σ (s - 1 + 1) := by
        have he : s - 1 + 1 = s := by omega
        rw [he]
        simp [mv, vm, h0, h2]
      have := hvinj (show vm σ (s - 1 + 1) = vm σ (i + 1) from hsv.symm.trans hse)
      omega
  -- (c) the race: both players cannot complete a line first
  have hBline : HasLine 6 (stonesAfter (fun _ => ∅) false (mv σ) (n' + 1) false) :=
    hasLine_mono hVW hb
  have hle : n ≤ n' + 1 := by
    by_contra h
    exact hBn (n' + 1) (by omega) hBline
  have hW : ∀ k ≤ n', ¬ HasLine 6 (stonesAfter (fun _ => ∅) false (mv σ) k true) := by
    intro k hk hline
    rcases k with _ | m
    · apply not_hasLine_empty
      apply hasLine_mono hline
      intro c hc
      rw [mem_stonesAfter] at hc
      obtain ⟨i, hi, _⟩ := hc
      exact absurd hi (Nat.not_lt_zero _)
    · exact hVB m (by omega) (hasLine_mono hline (ha m))
  have hn : n = n' + 1 := by
    by_contra h
    exact hW n (by omega) hWn
  subst hn
  rcases Nat.mod_two_eq_zero_or_one n' with h2 | h2
  · exact hW n' le_rfl
      (hasLine_mono hWn (stonesAfter_succ_sub (by rw [turn_false_eq_false.2 h2]; decide)))
  · exact hBn n' (by omega)
      (hasLine_mono hBline (stonesAfter_succ_sub (by rw [turn_false_eq_true.2 h2]; decide)))

end OMA.Steal_mo_471302_six

theorem OMA.solution : OMA.R_mo_471302_six_R1.H1 := OMA.Steal_mo_471302_six.white_cannot_win

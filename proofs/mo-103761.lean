import OMAStatements.S_mo_103761
import Mathlib

-- Problem: mo-103761
-- Upstream: https://mathoverflow.net/questions/103761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_103761

open OMA.S_mo_103761

theorem iter_ge (f : Nat → Nat) (h : ∀ n, 1 ≤ n → n < f n)
    (k n : Nat) (hn : 1 ≤ n) : n ≤ iterFn f k n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [iterFn]
    exact ih.trans (h _ (hn.trans ih)).le

theorem iter_gt (f : Nat → Nat) (h : ∀ n, 1 ≤ n → n < f n)
    (k n : Nat) (hn : 1 ≤ n) : iterFn f k n < iterFn f (k+1) n := by
  rw [iterFn]
  exact h _ (hn.trans (iter_ge f h k n hn))

theorem fgh_gt (a : TreeOrd) (n : Nat) (hn : 1 ≤ n) : n < fgh a n := by
  induction a generalizing n with
  | zero => simp [fgh]
  | succ a ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    rw [fgh]
    exact (iter_ge _ ih k (k+1) hn).trans_lt
      (iter_gt _ ih k (k+1) hn)
  | lim g ih => exact ih n n hn

theorem iter_one (k n : Nat) : iterFn (fgh (ordNat 0)) k n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterFn, ih]
    rfl

theorem fgh_one (n : Nat) : fgh (ordNat 1) n = 2*n := by
  change iterFn (fgh (ordNat 0)) n n = _
  rw [iter_one]
  omega

theorem iter_two (k n : Nat) : iterFn (fgh (ordNat 1)) k n = 2^k*n := by
  induction k with
  | zero => simp [iterFn]
  | succ k ih =>
    rw [iterFn, fgh_one, ih, pow_succ]
    ring

theorem iter_mono_index (f : Nat → Nat) (h : ∀ n, 1 ≤ n → n < f n)
    (n : Nat) (hn : 1 ≤ n) : Monotone (fun k => iterFn f k n) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (iter_gt f h k n hn).le

theorem growth : part1_fgh_growth := by
  refine ⟨fun n => rfl, fgh_one, ?_, fun n => rfl, fgh_gt, ?_, ?_, ?_⟩
  · intro n
    exact iter_two n n
  · intro a n hn
    change iterFn (fgh a) 1 n ≤ iterFn (fgh a) n n
    exact iter_mono_index _ (fgh_gt a) n hn hn
  · intro a n hn
    change iterFn (fgh a) 1 n < iterFn (fgh a) n n
    exact (iter_gt _ (fgh_gt a) 1 n (by omega)).trans_le
      (iter_mono_index _ (fgh_gt a) n (by omega) hn)
  · intro n hn
    exact ⟨fgh_gt _ _ hn, fgh_gt _ _ hn⟩

theorem ones_write (t : Tape) (b : Bool) (d : Dir) :
    tapeOnes (writeAndMove t b d) ≤ tapeOnes t + 1 := by
  rcases t with ⟨l,c,r⟩
  cases d
  · cases l with
    | nil =>
      cases b <;> cases c <;> simp [writeAndMove, moveLeft, tapeOnes, listOnes]
      all_goals omega
    | cons x xs =>
      cases x <;> cases b <;> cases c <;> simp [writeAndMove, moveLeft, tapeOnes, listOnes]
      all_goals omega
  · cases r with
    | nil =>
      cases b <;> cases c <;> simp [writeAndMove, moveRight, tapeOnes, listOnes]
      all_goals omega
    | cons x xs =>
      cases x <;> cases b <;> cases c <;> simp [writeAndMove, moveRight, tapeOnes, listOnes]
      all_goals omega

theorem ones_steps (M : TM) (t : Nat) (c : Config M) (out : Tape)
    (h : haltsAt M t c out) : tapeOnes out ≤ tapeOnes c.tape + t := by
  induction t generalizing c with
  | zero =>
    rw [haltsAt] at h
    rw [h.2, Nat.add_zero]
  | succ t ih =>
    simp only [haltsAt, step] at h
    cases he : M.trans c.state c.tape.cur with
    | none => simp [he] at h
    | some p =>
      rcases p with ⟨q,b,d⟩
      simp only [he] at h
      have h' := ih _ h
      change tapeOnes out ≤ tapeOnes (writeAndMove c.tape b d) + t at h'
      have hw := ones_write c.tape b d
      omega

theorem blank_steps (M : TM) (t : Nat) (out : Tape)
    (h : haltsAt M t ⟨M.start, blankTape⟩ out) : tapeOnes out ≤ t := by
  simpa [blankTape, tapeOnes, listOnes] using ones_steps M t _ _ h

theorem lift_halts (M : TM) (m t : Nat) (q : Fin M.states) (tape out : Tape)
    (h : haltsAt M t ⟨q,tape⟩ out) :
    haltsAt (composePrefix M m) t
      ⟨⟨q.val, q.isLt.trans_le (Nat.le_add_right _ _)⟩, tape⟩ out := by
  induction t generalizing q tape with
  | zero =>
    simp only [haltsAt] at h ⊢
    simpa [composePrefix, q.isLt, h.1] using h
  | succ t ih =>
    simp only [haltsAt, step] at h ⊢
    simp only [composePrefix, dif_pos q.isLt]
    cases he : M.trans q tape.cur with
    | none => simp [he] at h
    | some p =>
      rcases p with ⟨q', b, d⟩
      simp only [he] at h ⊢
      exact ih _ _ h

theorem prepend (M : TM) (c c' : Config M) (out : Tape)
    (h : step M c = some c') (hh : ∃ t, haltsAt M t c' out) :
    ∃ t, haltsAt M t c out := by
  obtain ⟨t, ht⟩ := hh
  exact ⟨t+1, by simpa only [haltsAt, h] using ht⟩

theorem prefix_halts (M : TM) (m : Nat) (out : Tape)
    (h : ∃ t, haltsAt M t ⟨M.start, unaryTape m⟩ out) :
    ∃ t, haltsAt (composePrefix M m) t ⟨(composePrefix M m).start, blankTape⟩ out := by
  have aux : ∀ j r : Nat, ∀ (he : j+r=m) (hr : 0 < r),
      ∃ t, haltsAt (composePrefix M m) t
        ⟨⟨M.states+j, by change M.states+j < M.states+m; omega⟩, unaryTape j⟩ out := by
    intro j r
    induction r generalizing j with
    | zero => omega
    | succ r ih =>
      intro he hr
      by_cases hz : r = 0
      · subst r
        apply prepend (c' := ⟨⟨M.start.val, M.start.isLt.trans_le (Nat.le_add_right _ _)⟩, unaryTape m⟩)
        · have hq : ¬ M.states+j < M.states := by omega
          have hn : ¬ M.states+j+1 < M.states+m := by omega
          simp only [step, composePrefix, dif_neg hq, dif_neg hn, unaryTape, writeAndMove, moveLeft]
          have hm : m = j+1 := by omega
          rw [hm, List.replicate_succ]
        · obtain ⟨t, ht⟩ := h
          exact ⟨t, lift_halts M m t _ _ _ ht⟩
      · have hj : j+1+r=m := by omega
        have hp : 0 < r := by omega
        apply prepend (c' := ⟨⟨M.states+(j+1), by change M.states+(j+1)<M.states+m; omega⟩, unaryTape (j+1)⟩)
        · have hq : ¬ M.states+j < M.states := by omega
          have hn : M.states+j+1 < M.states+m := by omega
          simp only [step, composePrefix, dif_neg hq, dif_pos hn, unaryTape, writeAndMove, moveLeft, List.replicate_succ]
          congr 2
        · exact ih (j+1) hj hp
  by_cases hm : m = 0
  · subst m
    obtain ⟨t, ht⟩ := h
    exact ⟨t, lift_halts M 0 t _ _ _ ht⟩
  · simpa [composePrefix, hm, unaryTape, blankTape] using aux 0 m (Nat.zero_add m) (Nat.pos_of_ne_zero hm)

theorem bridge : part2_tm_bb_bridge := by
  refine ⟨blank_steps, ?_⟩
  intro a M h m
  obtain ⟨t, out, ht, ho⟩ := h m
  obtain ⟨T, hT⟩ := prefix_halts M m out ⟨t, ht⟩
  have hle : fgh a m ≤ T := ho ▸ blank_steps _ _ _ hT
  refine ⟨rfl, ⟨T,out,hT,ho,hle⟩, ?_, ?_⟩
  · intro B hb
    exact ho ▸ hb _ rfl _ _ hT
  · intro B hb
    exact hle.trans (hb _ rfl _ _ hT)


theorem list_ones_append (l r : List Bool) : listOnes (l ++ r) = listOnes l + listOnes r := by
  induction l with
  | nil => simp [listOnes]
  | cons b l ih =>
    cases b <;> simp [listOnes, ih]
    all_goals omega

theorem list_ones_true (n : Nat) : listOnes (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, listOnes, ih]

theorem list_ones_false (n : Nat) : listOnes (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, listOnes, ih]

theorem f0_computes : tmComputes tmF0 (fgh (ordNat 0)) := by
  intro n
  cases n with
  | zero => exact ⟨1, ⟨[true],false,[]⟩, by simp [haltsAt, step, tmF0, unaryTape, writeAndMove, moveRight], rfl⟩
  | succ n =>
    refine ⟨1, ⟨[true],true,List.replicate n true⟩, ?_, ?_⟩
    · simp [haltsAt, step, tmF0, unaryTape, List.replicate_succ, writeAndMove, moveRight]
    · simp [tapeOnes, listOnes, list_ones_true, ordNat, fgh]
      omega

def cfg (q : Fin 8) (l : List Bool) (b : Bool) (r : List Bool) : Config tmF1 :=
  ⟨q, ⟨l,b,r⟩⟩

def rightCfg (q : Fin 8) (l : List Bool) (r : List Bool) : Config tmF1 :=
  match r with
  | [] => cfg q l false []
  | b::r => cfg q l b r

def leftCfg (q : Fin 8) (l : List Bool) (r : List Bool) : Config tmF1 :=
  match l with
  | [] => cfg q [] false r
  | b::l => cfg q l b r

def Good (c : Config tmF1) (n : Nat) : Prop :=
  ∃ t out, haltsAt tmF1 t c out ∧ tapeOnes out = n

theorem go {c c' : Config tmF1} {n : Nat} (h : step tmF1 c = some c')
    (hh : Good c' n) : Good c n := by
  obtain ⟨t,out,ht,ho⟩ := hh
  exact ⟨t+1,out,by simpa only [haltsAt,h] using ht,ho⟩

theorem goR {q q' : Fin 8} {b w : Bool} {l r : List Bool} {n : Nat}
    (h : tmF1.trans q b = some (q',w,.R)) (hh : Good (rightCfg q' (w::l) r) n) :
    Good (cfg q l b r) n := by
  apply go (c' := rightCfg q' (w::l) r) _ hh
  cases r <;> simp [step,cfg,h,rightCfg,writeAndMove,moveRight]

theorem goL {q q' : Fin 8} {b w : Bool} {l r : List Bool} {n : Nat}
    (h : tmF1.trans q b = some (q',w,.L)) (hh : Good (leftCfg q' l (w::r)) n) :
    Good (cfg q l b r) n := by
  apply go (c' := leftCfg q' l (w::r)) _ hh
  cases l <;> simp [step,cfg,h,leftCfg,writeAndMove,moveLeft]

theorem rep_cons (b : Bool) (n : Nat) (l : List Bool) :
    List.replicate n b ++ b::l = List.replicate (n+1) b ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem scanR (q : Fin 8) (hq : tmF1.trans q true = some (q,true,.R))
    (k : Nat) (l r : List Bool) (n : Nat)
    (h : Good (rightCfg q (List.replicate k true ++ l) r) n) :
    Good (rightCfg q l (List.replicate k true ++ r)) n := by
  induction k generalizing l with
  | zero => exact h
  | succ k ih =>
    apply goR hq
    apply ih
    simpa only [rep_cons] using h

theorem scanL (q : Fin 8) (hq : tmF1.trans q true = some (q,true,.L))
    (k : Nat) (l r : List Bool) (n : Nat)
    (h : Good (leftCfg q l (List.replicate k true ++ r)) n) :
    Good (leftCfg q (List.replicate k true ++ l) r) n := by
  induction k generalizing r with
  | zero => exact h
  | succ k ih =>
    apply goL hq
    apply ih
    simpa only [rep_cons] using h


theorem returnGood (n z k N : Nat)
    (hh : Good (rightCfg 1 (List.replicate (z+1) false)
      (List.replicate n true ++ false :: List.replicate k true)) N) :
    Good (cfg 5 (List.replicate n true ++ List.replicate (z+1) false)
      false (List.replicate k true)) N := by
  apply goL (q' := 6) (w := false) (by rfl)
  cases n with
  | zero =>
    apply goR (q' := 1) (w := false) (by rfl)
    exact hh
  | succ n =>
    apply goL (q' := 7) (w := true) (by rfl)
    apply scanL 7 (by rfl) n
    apply goR (q' := 1) (w := false) (by rfl)
    rw [rep_cons]
    simpa only [List.replicate_succ] using hh

theorem appendGood (l : List Bool) (k N : Nat)
    (hh : Good (cfg 5 l false (List.replicate (k+2) true)) N) :
    Good (cfg 2 l false (List.replicate k true)) N := by
  apply goR (q' := 3) (w := false) (by rfl)
  rw [← List.append_nil (List.replicate k true)]
  apply scanR 3 (by rfl) k
  apply goR (q' := 4) (w := true) (by rfl)
  apply goL (q' := 5) (w := true) (by rfl)
  change Good (leftCfg 5 (List.replicate (k+1) true ++ false :: l) [true]) N
  apply scanL 5 (by rfl) (k+1)
  change Good (cfg 5 l false (List.replicate (k+1) true ++ [true])) N
  rw [rep_cons, List.append_nil]
  exact hh

theorem cycleGood (n z k N : Nat) (tail : List Bool)
    (htail : ∀ l, rightCfg 2 l tail = cfg 2 l false (List.replicate k true))
    (hh : Good (rightCfg 1 (List.replicate (z+1) false)
      (List.replicate n true ++ false :: List.replicate (k+2) true)) N) :
    Good (rightCfg 1 (List.replicate z false)
      (List.replicate (n+1) true ++ tail)) N := by
  apply goR (q' := 2) (w := false) (by rfl)
  apply scanR 2 (by rfl) n
  rw [htail]
  apply appendGood
  exact returnGood n z (k+2) N hh

theorem f1_explicit (n z k : Nat) :
    Good (rightCfg 1 (List.replicate z false)
      (List.replicate n true ++ false :: List.replicate k true)) (2*n+k) := by
  induction n generalizing z k with
  | zero =>
    refine ⟨0, ⟨List.replicate z false,false,List.replicate k true⟩, ?_, ?_⟩
    · exact ⟨rfl,rfl⟩
    · simp [tapeOnes,list_ones_false,list_ones_true]
  | succ n ih =>
    apply cycleGood n z k _ (false :: List.replicate k true) (fun _ => rfl)
    rw [show 2*(n+1)+k = 2*n+(k+2) by omega]
    exact ih (z+1) (k+2)

theorem f1_computes : tmComputes tmF1 (fgh (ordNat 1)) := by
  intro n
  rw [fgh_one]
  change Good (cfg 0 [] false (List.replicate n true)) (2*n)
  apply goR (q' := 1) (w := false) (by rfl)
  cases n with
  | zero =>
    exact ⟨0, ⟨[false],false,[]⟩, ⟨rfl,rfl⟩, rfl⟩
  | succ n =>
    rw [← List.append_nil (List.replicate (n+1) true)]
    change Good (rightCfg 1 (List.replicate 1 false)
      (List.replicate (n+1) true ++ [])) (2*(n+1))
    apply cycleGood n 1 0 _ [] (fun _ => rfl)
    rw [show 2*(n+1) = 2*n+2 by omega]
    exact f1_explicit n 2 2

theorem loop_no_halt (t : Nat) (c : Config tmLoop) (out : Tape) :
    ¬ haltsAt tmLoop t c out := by
  induction t generalizing c with
  | zero => simp [haltsAt,tmLoop]
  | succ t ih =>
    intro h
    simp only [haltsAt,step,tmLoop] at h
    exact ih _ h

theorem witnesses : part3_witnesses := by
  refine ⟨rfl, f0_computes, rfl, f1_computes, ?_, ?_, ?_, rfl, ?_⟩
  · intro m h
    have h' := (bridge.2 (ordNat 0) tmF0 f0_computes m).2.2.2 m h
    change m+1 ≤ m at h'
    omega
  · intro m hm h
    have h' := (bridge.2 (ordNat 1) tmF1 f1_computes m).2.2.2 (2*m-1) h
    rw [fgh_one] at h'
    omega
  · intro m hm h
    have h' := (bridge.2 (ordNat 1) tmF1 f1_computes m).2.2.1 (2*m-1) h
    rw [fgh_one] at h'
    omega
  · intro t out
    exact loop_no_halt t _ out

end OMA.Aux_mo_103761

theorem OMA.solution : type_of% @OMA.S_mo_103761.main := by
  exact ⟨OMA.Aux_mo_103761.growth, OMA.Aux_mo_103761.bridge, OMA.Aux_mo_103761.witnesses⟩

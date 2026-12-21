import OMAStatements.S_mo_432568
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_432568

private lemma rankLe_refl : ∀ t, RankLe t t
  | WFTree.mk _ ch => fun n hn => ⟨n, hn, rankLe_refl (ch n hn)⟩

private lemma rankLe_trans : ∀ t₁ t₂ t₃, RankLe t₁ t₂ → RankLe t₂ t₃ → RankLe t₁ t₃
  | WFTree.mk _ ch₁, WFTree.mk _ ch₂, WFTree.mk _ ch₃, h12, h23 =>
    fun n hn => let ⟨m, hm, h1⟩ := h12 n hn; let ⟨k, hk, h2⟩ := h23 m hm
      ⟨k, hk, rankLe_trans (ch₁ n hn) (ch₂ m hm) (ch₃ k hk) h1 h2⟩

private lemma rankLe_child_aux : ∀ (t : WFTree),
    match t with | WFTree.mk has ch => ∀ m (hm : has m = true), RankLe (ch m hm) (WFTree.mk has ch)
  | WFTree.mk has ch => fun m hm => by
    have ih := rankLe_child_aux (ch m hm); generalize hc : ch m hm = u at ih ⊢
    cases u with | mk _ _ => exact fun n hn => ⟨m, hm, hc ▸ ih n hn⟩

private lemma rankLt_irrefl : ∀ t, ¬ RankLt t t
  | WFTree.mk _ ch => fun ⟨m, hm, hle⟩ => by
    have ih := rankLt_irrefl (ch m hm); generalize hc : ch m hm = u at ih hle
    cases u with | mk _ _ => rcases hle m hm with ⟨k, hk, hsub⟩; exact ih ⟨k, hk, hc ▸ hsub⟩

private lemma rankLt_to_le : ∀ {t₁ t₂}, RankLt t₁ t₂ → RankLe t₁ t₂
  | _, WFTree.mk has ch, ⟨m, hm, hle⟩ => rankLe_trans _ _ _ hle (rankLe_child_aux (WFTree.mk has ch) m hm)

private lemma rankLt_le_trans : ∀ {t₁ t₂ t₃}, RankLt t₁ t₂ → RankLe t₂ t₃ → RankLt t₁ t₃
  | _, WFTree.mk _ _, WFTree.mk _ _, ⟨m, hm, h1⟩, h2 =>
    let ⟨k, hk, hmk⟩ := h2 m hm; ⟨k, hk, rankLe_trans _ _ _ h1 hmk⟩

private lemma indToWF_unfold (eval : Nat → Nat → Option Nat) (x : Nat)
    (hstep : ∀ y, IndChild eval y x → Acc (IndChild eval) y) :
    indToWF eval x (Acc.intro x hstep) =
      WFTree.mk (fun n => decide (x ≠ 0) && (eval x n).isSome)
        (fun n hn =>
          if hx : x = 0 then False.elim (by simp [hx] at hn)
          else match hval : eval x n with
            | none => False.elim (by simp [hval] at hn)
            | some c => indToWF eval c (hstep c ⟨hx, n, hval⟩)) := rfl

private lemma indToWF_child (eval : Nat → Nat → Option Nat) {x c n : Nat}
    (hx : x ≠ 0) (heval : eval x n = some c) (hstep : ∀ y, IndChild eval y x → Acc (IndChild eval) y)
    (hn : (decide (x ≠ 0) && (eval x n).isSome) = true) :
    (if h0 : x = 0 then False.elim (by simp [h0] at hn)
     else match hval : eval x n with | none => False.elim (by simp [hval] at hn) | some c' => indToWF eval c' (hstep c' ⟨h0, n, hval⟩)) =
    indToWF eval c (hstep c ⟨hx, n, heval⟩) := by
  simp only [dif_neg hx]; split
  · rename_i hval; rw [heval] at hval; cases hval
  · rename_i c' hval; rw [heval] at hval; cases hval; rfl

private lemma traceCode_append (eval : Nat → Nat → Option Nat) (e : Nat) (s : List Nat) (n : Nat) :
    traceCode eval e (s ++ [n]) = match traceCode eval e s with | none => none | some c => if c = 0 then none else eval c n := by
  induction s generalizing e with
  | nil =>
    simp only [List.nil_append, traceCode]
    by_cases he : e = 0
    · simp [he]
    · simp only [if_neg he]; cases eval e n <;> rfl
  | cons a t ih =>
    simp only [List.cons_append, traceCode]
    by_cases he : e = 0
    · simp [he]
    · simp only [if_neg he]; cases eval e a with | none => rfl | some c => exact ih c

private lemma indCode_acc (eval : Nat → Nat → Option Nat) {e : Nat} (h : IndTreeCode eval e) : Acc (IndChild eval) e := by
  induction h with
  | leaf => exact Acc.intro 0 fun _ ⟨hne, _⟩ => False.elim (hne rfl)
  | node e _ _ heval _ ih => exact Acc.intro e fun c ⟨_, n, hn⟩ => by rw [heval n] at hn; cases hn; exact ih n

private lemma indCode_trace_acc (eval : Nat → Nat → Option Nat) (e : Nat) :
    ∀ {c}, Acc (IndChild eval) c → ∀ s, traceCode eval e s = some c → Acc (TreeChild (indMem eval e)) s := by
  intro c hc; induction hc with
  | intro c _ ih =>
    intro s hs; refine Acc.intro s fun s' ⟨n, hs', hm⟩ => ?_; rw [hs'] at hm ⊢
    simp only [indMem, traceCode_append, hs] at hm
    by_cases hc0 : c = 0
    · simp [hc0] at hm
    · simp only [if_neg hc0] at hm
      cases hval : eval c n with
      | none => simp [hval] at hm
      | some c' => exact ih c' ⟨hc0, n, hval⟩ (s ++ [n]) (by simp only [traceCode_append, hs, if_neg hc0, hval])

private lemma indToWF_rankEq_tree (eval : Nat → Nat → Option Nat) (e : Nat) :
    ∀ {c} (hc : Acc (IndChild eval) c) (s : List Nat) (hs : Acc (TreeChild (indMem eval e)) s),
      traceCode eval e s = some c → RankEq (indToWF eval c hc) (treeToWF (indMem eval e) s hs) := by
  intro c hc; induction hc with
  | intro c hstep ih =>
    intro s hs htr; cases hs with
    | intro _ hstep' =>
      rw [indToWF_unfold eval c hstep]
      constructor
      · intro n hn
        have hc0 : c ≠ 0 := by intro h; simp [h] at hn
        cases hval : eval c n with
        | none => simp [hval] at hn
        | some c' =>
          have htr' : traceCode eval e (s ++ [n]) = some c' := by simp only [traceCode_append, htr, if_neg hc0, hval]
          have hm : indMem eval e (s ++ [n]) = true := by simp [indMem, htr']
          refine ⟨n, hm, ?_⟩; dsimp only; rw [indToWF_child eval hc0 hval hstep hn]
          exact (ih c' ⟨hc0, n, hval⟩ (s ++ [n]) (hstep' (s ++ [n]) ⟨n, rfl, hm⟩) htr').1
      · intro n hm
        have hm' := hm; simp only [indMem, traceCode_append, htr] at hm'
        have hc0 : c ≠ 0 := by intro h; simp [h] at hm'
        simp only [if_neg hc0] at hm'
        cases hval : eval c n with
        | none => simp [hval] at hm'
        | some c' =>
          have hn : (decide (c ≠ 0) && (eval c n).isSome) = true := by simp [hc0, hval]
          have htr' : traceCode eval e (s ++ [n]) = some c' := by simp only [traceCode_append, htr, if_neg hc0, hval]
          refine ⟨n, hn, ?_⟩; dsimp only; rw [indToWF_child eval hc0 hval hstep hn]
          exact (ih c' ⟨hc0, n, hval⟩ (s ++ [n]) (hstep' (s ++ [n]) ⟨n, rfl, hm⟩) htr').2

private lemma tree_to_indCode (M : CompModel) (T : CompWFTree M) (codeOf : List Nat → Nat)
    (hne : ∀ s, codeOf s ≠ 0) (heval : ∀ s n, M.eval (codeOf s) n = some (if T.mem (s ++ [n]) then codeOf (s ++ [n]) else 0)) :
    ∀ s (hs : Acc (TreeChild T.mem) s),
      ∃ (_ : IndTreeCode M.eval (codeOf s)) (hacc : Acc (IndChild M.eval) (codeOf s)),
        RankLe (treeToWF T.mem s hs) (indToWF M.eval (codeOf s) hacc) := by
  intro s hs; induction hs with
  | intro s _ ih =>
    have hsub : ∀ n, IndTreeCode M.eval (if T.mem (s ++ [n]) then codeOf (s ++ [n]) else 0) := fun n => by
      cases hm : T.mem (s ++ [n]) with
      | false => exact IndTreeCode.leaf
      | true => rcases ih (s ++ [n]) ⟨n, rfl, hm⟩ with ⟨hc', _, _⟩; exact hc'
    have hc : IndTreeCode M.eval (codeOf s) := IndTreeCode.node (codeOf s) (hne s) _ (heval s) hsub
    have hacc : Acc (IndChild M.eval) (codeOf s) := indCode_acc M.eval hc
    refine ⟨hc, hacc, ?_⟩; cases hacc with
    | intro _ hstep_c =>
      rw [indToWF_unfold M.eval (codeOf s) hstep_c]
      intro n hm
      have hval : M.eval (codeOf s) n = some (codeOf (s ++ [n])) := by simp [heval s n, hm]
      have hn : (decide (codeOf s ≠ 0) && (M.eval (codeOf s) n).isSome) = true := by simp [hne s, hval]
      refine ⟨n, hn, ?_⟩; dsimp only; rw [indToWF_child M.eval (hne s) hval hstep_c hn]
      rcases ih (s ++ [n]) ⟨n, rfl, hm⟩ with ⟨_, _, hle'⟩; exact hle'

theorem OMA.solution : type_of% @OMA.S_mo_432568.main := by
  refine ⟨⟨rankLe_refl, rankLe_trans, rankLt_irrefl, fun _ _ => rankLt_to_le⟩, fun M => ?_⟩
  have hdir1 : ∀ e (he : IndTreeCode M.eval e),
      ∃ (hacc : Acc (IndChild M.eval) e) (T : CompWFTree M), RankEq (indToWF M.eval e hacc) T.toWF := by
    intro e he; rcases M.trace_comp e he with ⟨p, hp⟩
    have hacc := indCode_acc M.eval he; have hwf := indCode_trace_acc M.eval e hacc [] rfl
    have hpref : ∀ s n, indMem M.eval e (s ++ [n]) = true → indMem M.eval e s = true := fun s n hm => by
      simp only [indMem, traceCode_append] at hm ⊢; cases htr : traceCode M.eval e s with | none => simp [htr] at hm | some _ => rfl
    exact ⟨hacc, ⟨indMem M.eval e, p, hp, rfl, hpref, hwf⟩, indToWF_rankEq_tree M.eval e hacc [] hwf rfl⟩
  have hdir2 : ∀ (T : CompWFTree M),
      (∃ (e : Nat) (_ : IndTreeCode M.eval e) (hacc : Acc (IndChild M.eval) e), RankLe T.toWF (indToWF M.eval e hacc)) ∧
      (∃ (e' : Nat) (_ : IndTreeCode M.eval e') (hacc' : Acc (IndChild M.eval) e'), RankLt T.toWF (indToWF M.eval e' hacc')) := by
    intro T; rcases M.tree_rec T.prog (fun s => ⟨T.mem s, T.mem_comp s⟩) with ⟨codeOf, hne, heval_raw⟩
    have heval : ∀ s n, M.eval (codeOf s) n = some (if T.mem (s ++ [n]) then codeOf (s ++ [n]) else 0) := fun s n => by
      rw [heval_raw s n, T.mem_comp (s ++ [n])]; cases T.mem (s ++ [n]) <;> rfl
    rcases tree_to_indCode M T codeOf hne heval [] T.wf with ⟨hc, hacc, hle⟩
    rcases M.const_comp (codeOf []) with ⟨e', he'0, he'val⟩
    have hc' : IndTreeCode M.eval e' := IndTreeCode.node e' he'0 (fun _ => codeOf []) he'val (fun _ => hc)
    have hacc' : Acc (IndChild M.eval) e' := indCode_acc M.eval hc'
    refine ⟨⟨codeOf [], hc, hacc, hle⟩, ⟨e', hc', hacc', ?_⟩⟩
    cases hacc' with | intro _ hstep' =>
      rw [indToWF_unfold M.eval e' hstep']
      have hn : (decide (e' ≠ 0) && (M.eval e' 0).isSome) = true := by simp [he'0, he'val 0]
      refine ⟨0, hn, ?_⟩; dsimp only; rw [indToWF_child M.eval he'0 (he'val 0) hstep' hn]; exact hle
  refine ⟨hdir1, hdir2, fun W => ⟨⟨fun ⟨e, he, _, hle⟩ => let ⟨_, T, heq⟩ := hdir1 e he; ⟨T, rankLe_trans _ _ _ hle heq.1⟩,
    fun ⟨T, hle⟩ => let ⟨e, he, hacc, hle'⟩ := (hdir2 T).1; ⟨e, he, hacc, rankLe_trans _ _ _ hle hle'⟩⟩,
    ⟨fun ⟨e, he, _, hlt⟩ => let ⟨_, T, heq⟩ := hdir1 e he; ⟨T, rankLt_le_trans hlt heq.1⟩,
     fun ⟨T, hlt⟩ => let ⟨e, he, hacc, hle'⟩ := (hdir2 T).1; ⟨e, he, hacc, rankLt_le_trans hlt hle'⟩⟩⟩, ?_⟩
  intro k; induction k with
  | zero =>
    have hacc0 := indCode_acc M.eval IndTreeCode.leaf; refine ⟨0, IndTreeCode.leaf, hacc0, ?_⟩
    cases hacc0 with | intro _ hstep0 =>
      rw [indToWF_unfold M.eval 0 hstep0]; exact ⟨(fun _ hn => nomatch hn), (fun _ hn => by simp at hn)⟩
  | succ k ih =>
    rcases ih with ⟨e, he, _, heq⟩; rcases M.const_comp e with ⟨e', he'0, he'val⟩
    have he' : IndTreeCode M.eval e' := IndTreeCode.node e' he'0 (fun _ => e) he'val (fun _ => he)
    have hacc' : Acc (IndChild M.eval) e' := indCode_acc M.eval he'
    refine ⟨e', he', hacc', ?_⟩; cases hacc' with | intro _ hstep' =>
      rw [indToWF_unfold M.eval e' hstep']
      have hn : (decide (e' ≠ 0) && (M.eval e' 0).isSome) = true := by simp [he'0, he'val 0]
      exact ⟨fun _ _ => ⟨0, hn, by dsimp only; rw [indToWF_child M.eval he'0 (he'val 0) hstep' hn]; exact heq.1⟩,
             fun n hn' => ⟨0, rfl, by dsimp only; rw [indToWF_child M.eval he'0 (he'val n) hstep' hn']; exact heq.2⟩⟩

import OMAStatements.S_mo_320751
import Mathlib

-- Problem: mo-320751
-- Upstream: https://mathoverflow.net/questions/320751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_320751
namespace OMA.Aux_mo_320751
variable {A O : Type*} (L : CritLDAlgebra A O)

lemma extensive (x : A) (a : O) : L.le a (L.act x a) := by
  induction a using L.wf.induction with
  | h a ih =>
    rcases L.lt_trichotomy a (L.act x a) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    have d := L.act_strictMono x _ _ h
    rcases ih _ h with e | e
    · exact (L.lt_irrefl _ (L.lt_trans _ _ _ d e)).elim
    · exact (L.lt_irrefl _ (e ▸ d : L.lt (L.act x (L.act x a)) (L.act x (L.act x a)))).elim

lemma shift (x y : A) (h : L.lt (L.crit x) (L.crit y)) :
    L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x)) := by
  rw [L.crit_op, L.crit_op, ← L.act_op, L.act_fix_lt y _ h]

lemma pattern (x : A) :
    let c := fun n => L.crit (leftPow L.op x n)
    L.lt (c 0) (c 1) ∧ L.lt (c 1) (c 3) ∧ L.lt (c 3) (c 7) ∧
    c 2 = c 0 ∧ c 4 = c 0 ∧ c 5 = c 1 ∧ c 6 = c 0 := by
  let p := leftPow L.op x
  let c := fun n => L.crit (p n)
  have step (n : ℕ) : c (n+1) = L.act (p n) (c 0) := L.crit_op _ _
  have h01 : L.lt (c 0) (c 1) := (step 0).symm ▸ L.act_crit_gt (p 0)
  have e3 : c 3 = L.act (p 1) (c 1) := shift L x (p 1) h01
  have h13 : L.lt (c 1) (c 3) := e3.symm ▸ L.act_crit_gt (p 1)
  have h03 := L.lt_trans _ _ _ h01 h13
  have e5 : c 5 = c 1 := (shift L x (p 3) h03).trans (L.act_fix_lt _ _ h13)
  have e31 : c 3 = L.act x (c 1) := by
    have t := L.act_op x x (c 0)
    change L.act (p 1) (L.act (p 0) (c 0)) = L.act x (L.act (p 0) (c 0)) at t
    rw [← step 0] at t
    exact e3.trans t
  have e7 : c 7 = L.act (p 3) (c 3) := by
    have t := L.act_op (p 4) x (c 0)
    rw [← step 4, e5] at t
    calc
      c 7 = L.act (p 5) (c 1) := shift L x (p 5) (show L.lt (c 0) (c 5) by rw [e5]; exact h01)
      _ = L.act (p 4) (L.act x (c 0)) := t
      _ = L.act (p 4) (c 1) := by rw [show L.act x (c 0) = c 1 from (step 0).symm]
      _ = L.act (p 3) (c 3) := by
        have s := L.act_op (p 3) x (c 1)
        rw [L.act_fix_lt _ _ h13, ← e31] at s
        exact s
  refine ⟨h01, h13, ?_, (step 1).trans (L.act_fix_lt _ _ h01),
    (step 3).trans (L.act_fix_lt _ _ h03), e5, (step 5).trans (L.act_fix_lt _ _ ?_)⟩
  · change L.lt (c 3) (c 7)
    rw [e7]
    exact L.act_crit_gt _
  · change L.lt (c 0) (c 5)
    rw [e5]
    exact h01

variable {r : ℕ} (j : Fin r → A)

lemma ev (i : Fin r) (n : ℕ) :
    evalSeq L.op j (constSeq i n) = leftPow L.op (j i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold evalSeq constSeq at *
    simp only [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
      leftPow] at *
    rw [ih]

lemma arr (i : Fin r) (n : ℕ) :
    ArrivesAt L.op L.crit L.lt j (constSeq i n) (L.crit (leftPow L.op (j i) n)) ↔
    ∀ k < n, L.lt (L.crit (leftPow L.op (j i) k)) (L.crit (leftPow L.op (j i) n)) := by
  unfold ArrivesAt
  rw [ev, eq_self, true_and]
  change (∀ k < (List.replicate n i).length, _) ↔ _
  rw [List.length_replicate]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have e : prefixSeq (constSeq i n) k = constSeq i k := by
    simp [prefixSeq, constSeq, List.take_replicate, min_eq_left hk.le]
  rw [e, ev]

lemma records (i : Fin r) :
    ArrivesAt L.op L.crit L.lt j (constSeq i 0) (L.crit (leftPow L.op (j i) 0)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 1) (L.crit (leftPow L.op (j i) 1)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 3) (L.crit (leftPow L.op (j i) 3)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 7) (L.crit (leftPow L.op (j i) 7)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq i 2) (L.crit (leftPow L.op (j i) 2)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq i 4) (L.crit (leftPow L.op (j i) 4)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq i 5) (L.crit (leftPow L.op (j i) 5)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq i 6) (L.crit (leftPow L.op (j i) 6)) := by
  obtain ⟨a,b,d,e,f,g,h⟩ := pattern L (j i)
  dsimp only at e f g h
  have ab := L.lt_trans _ _ _ a b
  have bd := L.lt_trans _ _ _ b d
  have abd := L.lt_trans _ _ _ ab d
  simp only [arr]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    exact a
  · intro k hk
    interval_cases k
    · exact ab
    · exact b
    · rw [e]
      exact ab
  · intro k hk
    interval_cases k
    · exact abd
    · exact bd
    · rw [e]
      exact abd
    · exact d
    · rw [f]
      exact abd
    · rw [g]
      exact bd
    · rw [h]
      exact abd
  · intro t
    have s := t 0 (by decide)
    rw [e] at s
    exact L.lt_irrefl _ s
  · intro t
    have s := t 0 (by decide)
    rw [f] at s
    exact L.lt_irrefl _ s
  · intro t
    have s := t 1 (by decide)
    rw [g] at s
    exact L.lt_irrefl _ s
  · intro t
    have s := t 0 (by decide)
    rw [h] at s
    exact L.lt_irrefl _ s

lemma single (i : Fin r) : ArrivesAt L.op L.crit L.lt j (i, []) (L.crit (j i)) :=
  ⟨rfl, by simp⟩

lemma uniq (u : Fin 1 → A) : UniqueArrival L.op L.crit L.lt u := by
  intro α w v hw hv
  have pref (s t : NonemptySeq 1) (le : s.2.length ≤ t.2.length) :
      prefixSeq t s.2.length = s := by
    apply Prod.ext (Subsingleton.elim _ _)
    apply List.ext_getElem
    · simp [prefixSeq, min_eq_left le]
    · intros
      exact Subsingleton.elim _ _
  have bound (s t : NonemptySeq 1) (hs : ArrivesAt L.op L.crit L.lt u s α)
      (ht : ArrivesAt L.op L.crit L.lt u t α) : ¬ s.2.length < t.2.length := by
    intro lt
    have h := ht.2 _ lt
    rw [pref s t lt.le, hs.1] at h
    exact L.lt_irrefl _ h
  have eq := Nat.le_antisymm (Nat.le_of_not_gt (bound v w hv hw)) (Nat.le_of_not_gt (bound w v hw hv))
  have h := pref w v eq.le
  rw [eq] at h
  simpa [prefixSeq] using h.symm

lemma lastStep (U : UniqueArrival L.op L.crit L.lt j) (a : Fin r)
    (mid : List (Fin r)) (last : Fin r) (α : O)
    (h : ArrivesAt L.op L.crit L.lt j (a, mid ++ [last]) α) :
    L.le (L.crit (evalSeq L.op j (a, mid))) (L.crit (j last)) ∧ L.lt (L.crit (j last)) α := by
  let x := evalSeq L.op j (a, mid)
  have he : L.act x (L.crit (j last)) = α := by
    rw [← L.crit_op]
    simpa [evalSeq, List.foldl_append, x] using h.1
  have ne : L.crit (j last) ≠ α := by
    intro e
    have s := single L j last
    rw [e] at s
    have t := U _ _ _ h s
    simp at t
  have b := extensive L x (L.crit (j last))
  rw [he] at b
  refine ⟨?_, b.resolve_right ne⟩
  rcases L.lt_trichotomy (L.crit x) (L.crit (j last)) with t | t | t
  · exact Or.inl t
  · exact Or.inr t
  exact (ne ((L.act_fix_lt _ _ t).symm.trans he)).elim

end OMA.Aux_mo_320751
open OMA.Aux_mo_320751

theorem OMA.solution : type_of% @OMA.S_mo_320751.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A O L x y z
    refine ⟨extensive L x, ?_, ?_, ?_, ?_, shift L x y⟩
    · intro e
      rw [L.crit_op, ← e]
      exact L.act_crit_gt _
    · intro h
      rw [L.crit_op, L.act_fix_lt _ _ h]
    · rw [L.crit_op]
      exact extensive L x _
    · intro h
      rw [L.ld, L.crit_op, L.crit_op x z, L.act_fix_lt _ _ h, L.crit_op]
  · intro A O L j
    obtain ⟨a,b,c,d,e,f,g⟩ := pattern L (j 0)
    exact ⟨uniq L j, a,b,c,d,e,f,g, records L j 0⟩
  · intro A O L r j U
    have iso (q : Fin r) (w : NonemptySeq r)
        (h : ArrivesAt L.op L.crit L.lt j w (L.crit (j q))) :=
      U _ _ _ h (single L j q)
    refine ⟨?_, iso, ?_, lastStep L j U⟩
    · intro p q e
      have s := single L j p
      rw [e] at s
      exact congrArg Prod.fst (iso q _ s)
    · intro p q _
      obtain ⟨_,a,b,c,_⟩ := records L j p
      have avoid (n : ℕ) (hn : 0 < n)
          (h : ArrivesAt L.op L.crit L.lt j (constSeq p n) (L.crit (leftPow L.op (j p) n))) :
          L.crit (leftPow L.op (j p) n) ≠ L.crit (j q) := by
        intro e
        rw [e] at h
        have t := congrArg (fun w : NonemptySeq r => w.2.length) (iso q _ h)
        simp [constSeq] at t
        omega
      exact ⟨avoid 1 (by decide) a, avoid 3 (by decide) b, avoid 7 (by decide) c⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    let j : Fin 2 → Fin 4 := fun i => i.castLE (by decide)
    refine ⟨j, by decide +revert, ?_⟩
    intro U
    have a : ArrivesAt laver2Op laver2Crit (· < ·) j (0, [0]) 1 := by
      refine ⟨rfl, ?_⟩
      intro k hk
      change k < 1 at hk
      interval_cases k
      exact Nat.zero_lt_one
    have b : ArrivesAt laver2Op laver2Crit (· < ·) j (1, []) 1 := ⟨rfl, by simp⟩
    have t := U _ _ _ a b
    simp at t

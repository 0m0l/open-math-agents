import OMAStatements.S_mo_51765

open OMA.S_mo_51765

namespace BoundedAutomata

lemma short {α σ : Type*} [Fintype σ] (M : DFA α σ) (s : σ) (w : List α) :
    ∃ v : List α, v.length < Fintype.card σ ∧ M.evalFrom s v = M.evalFrom s w := by
  by_cases h : w.length < Fintype.card σ
  · exact ⟨w,h,rfl⟩
  · obtain ⟨q,a,b,c,hw,_,hb,ha,_,hc⟩ := M.evalFrom_split (s := s) (le_of_not_gt h)
      (show M.evalFrom s w = M.evalFrom s w from rfl)
    have shorter : (a ++ c).length < w.length := by
      have hpos := List.length_pos_iff.mpr hb
      simp only [hw, List.length_append]
      omega
    obtain ⟨v,hv,he⟩ := short M s (a ++ c)
    exact ⟨v,hv,he.trans (by rw [M.evalFrom_of_append, ha, hc])⟩
termination_by w.length
decreasing_by exact shorter

def trans {α σ : Type*} (M : DFA α σ) : DFA α (σ → σ) :=
  ⟨fun f a s => M.step (f s) a, id, Set.univ⟩

lemma transEval {α σ : Type*} (M : DFA α σ) (f : σ → σ) (w : List α) (s : σ) :
    (trans M).evalFrom f w s = M.evalFrom (f s) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => exact ih (fun t => M.step (f t) a)

lemma repeatSucc {α : Type*} (w : List α) (k : ℕ) :
    repeatWord w (k+1) = w ++ repeatWord w k := by
  simp [repeatWord, List.replicate_succ]

lemma sameRepeats {α σ : Type*} (M : DFA α σ) (w v : List α)
    (h : ∀ s, M.evalFrom s w = M.evalFrom s v) (k : ℕ) (s : σ) :
    M.evalFrom s (repeatWord w k) = M.evalFrom s (repeatWord v k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [repeatSucc, M.evalFrom_of_append, h, ih]

def unary {α σ : Type*} (M : DFA α σ) (v : List α) : DFA Unit σ :=
  ⟨fun s _ => M.evalFrom s v, M.start, M.accept⟩

lemma unaryEval {α σ : Type*} (M : DFA α σ) (v : List α) (s : σ) (l : List Unit) :
    (unary M v).evalFrom s l = M.evalFrom s (repeatWord v l.length) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, repeatSucc, M.evalFrom_of_append]
    exact ih (M.evalFrom s v)

end BoundedAutomata

open BoundedAutomata

theorem OMA.solution : type_of% @OMA.S_mo_51765.main := by
  intro α σ _ _ _ _ M _
  let _ : Decidable (SmallCheck M) := smallCheckDecidable M
  unfold circularDecision
  rw [decide_eq_true_eq]
  constructor
  · intro test w hw k hk
    obtain ⟨v,hv,he⟩ := short (trans M) id w
    have same : ∀ s, M.evalFrom s v = M.evalFrom s w := fun s => by
      simpa only [transEval, id_eq] using congrFun he s
    have hvA : M.eval v ∈ M.accept := by
      change M.evalFrom M.start v ∈ M.accept
      rw [same]
      exact hw
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    obtain ⟨l,hl,he'⟩ := short (unary M v) (M.eval v) (List.replicate j ())
    simp only [unaryEval, List.length_replicate] at he'
    have checked := test ⟨v.length,hv⟩ ⟨v,rfl⟩ hvA ⟨l.length,hl⟩
    change M.evalFrom M.start (repeatWord v (l.length+1)) ∈ M.accept at checked
    change M.evalFrom M.start (repeatWord w (j+1)) ∈ M.accept
    rw [← sameRepeats M v w same, repeatSucc, M.evalFrom_of_append]
    rw [repeatSucc, M.evalFrom_of_append] at checked
    exact he' ▸ checked
  · intro h n v hv k
    exact h v.val hv (k.val+1) (Nat.succ_pos _)

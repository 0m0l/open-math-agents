import OMAStatements.S_mo_436842
import Mathlib
open OMA.S_mo_436842
private def atom (n : ℕ) : Sentence := ((0,0), (Nat.pair 0 (Nat.pair (Encodable.encode (0:ℤ)) n))+1)
private theorem hatom (v) (n) : holds v (atom n) ↔ v 0 n = true := by simp [holds, atom, truth]; rfl
private def gate (S : Set ℕ) (b : ℤ) (v : ℤ → ℕ → Bool) := ∀ i ≥ b, ∀ n ∈ S, v i n = true
private def th (S : Set ℕ) (b : ℤ) : Set Sentence := {x | ∀ v, gate S b v → holds v x}
private theorem closedTh (S b x) : entails (th S b) x ↔ x ∈ th S b := by
  constructor
  · intro h v hv; exact h v (fun y hy => hy v hv)
  · intro h v hv; exact hv x h
private theorem slide (v : ℤ → ℕ → Bool) (d k : ℤ) (n : ℕ) : truth (fun i => v (i+d)) k n = truth v (k+d) n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simp [truth]
    | succ t =>
      have a := Nat.unpair_right_le t
      have b := Nat.unpair_left_le t.unpair.2
      have c := Nat.unpair_right_le t.unpair.2
      have e := ih t.unpair.2 (by omega) k
      have f := ih t.unpair.2.unpair.1 (by omega) k
      have g := ih t.unpair.2.unpair.2 (by omega) k
      rw [truth, truth]; split <;> simp_all [add_right_comm]
private theorem move (S b d) (x y : Sentence) (hn : x.2 = y.2) (hk : ((y.1.1:ℤ)-y.1.2) = ((x.1.1:ℤ)-x.1.2)+d) : x ∈ th S b ↔ y ∈ th S (b+d) := by
  constructor
  · intro h v hv; have e := h (fun i => v (i+d)) (fun i hi => hv _ (by omega)); simpa [holds, hn, hk, slide] using e
  · intro h v hv; have e := h (fun i => v (i+ -d)) (fun i hi => hv _ (by omega)); simpa [holds, hn, hk, slide] using e
private def W (c : Nat.Partrec.Code) : Set Sentence := {x | (c.eval (Encodable.encode x)).Dom}
private def freePos : Set Sentence := {x | ∀ v : ℤ → ℕ → Bool, (∀ i > 0, ∀ n, v i n = true) → holds v x}
private def readSet (c : Nat.Partrec.Code) : Set ℕ := {n | entails (freePos ∪ W c) (atom n)}
theorem OMA.solution : type_of% @OMA.S_mo_436842.main := by
  classical
  let S : Set ℕ := {n | ∀ c : Nat.Partrec.Code, Encodable.encode c = n → n ∉ readSet c}
  have diff (c : Nat.Partrec.Code) : S ≠ readSet c := by
    intro e
    have hh : Encodable.encode c ∈ S ↔ Encodable.encode c ∉ readSet c := by simp [S]
    rw [e] at hh; tauto
  refine ⟨th S 1, th S 0, fun x h v hv => h v (fun i hi => hv i (by omega)), closedTh S 1, closedTh S 0, ?_, ?_, ?_⟩
  · refine ⟨fun x => ((x.1.1,x.1.2+1),x.2), ?_, fun x => ?_⟩
    · exact ((Computable.fst.comp Computable.fst).pair (Computable.succ.comp (Computable.snd.comp Computable.fst))).pair Computable.snd
    · exact move S 1 (-1) x ((x.1.1,x.1.2+1),x.2) rfl (by simp; omega)
  · refine ⟨fun x => ((x.1.1+1,x.1.2),x.2), ?_, fun x => ?_⟩
    · exact ((Computable.succ.comp (Computable.fst.comp Computable.fst)).pair (Computable.snd.comp Computable.fst)).pair Computable.snd
    · exact move S 0 1 x ((x.1.1+1,x.1.2),x.2) rfl (by simp; omega)
  · intro T hT sub gen
    obtain ⟨c,hc⟩ := hT
    have eqT : T = W c := Set.ext hc
    subst T
    apply diff c; ext n; constructor
    · intro hn v hv
      apply gen (atom n) (fun w hw => (hatom ..).2 (hw 0 (by omega) n hn)) v
      intro y hy; apply hv; rcases hy with hy | hy
      · left; intro w hw; exact hy w (fun i hi m _ => hw i (by omega) m)
      · exact Or.inr hy
    · intro hn
      let v : ℤ → ℕ → Bool := fun i m => decide (0 < i ∨ m ∈ S)
      have h := hn v (by
        intro y hy; rcases hy with hy | hy
        · exact hy v (by intro i hi m; simp [v,hi])
        · exact sub hy v (by intro i hi m hm; simp [v,hm]))
      simpa [v] using (hatom ..).1 h

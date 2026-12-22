import OMAStatements.S_mo_352829
import Mathlib
open OMA.S_mo_352829
private lemma action (g h : G) (x : ℝ) : act (xor g h) x = act g (act h x) := by
  cases g <;> cases h <;> simp [act]
private lemma free (g : G) (z : ℝ × G) (h : diag g z = z) : g = false := by
  rcases z with ⟨x,i⟩; cases g <;> cases i <;> simp [diag] at *
private lemma orbit (z w : ℝ × G) : q z = q w ↔ ∃ g, diag g z = w := by
  rcases z with ⟨x,i⟩; rcases w with ⟨y,j⟩
  constructor
  · intro h; use xor i j
    cases i <;> cases j <;> simp [diag,q,act] at h ⊢ <;> linarith
  · rintro ⟨g,h⟩; cases i <;> cases j <;> cases g <;> simp [diag,q,act] at h ⊢ <;> linarith
private lemma absorbit (x y : ℝ) : b x = b y ↔ ∃ g, act g x = y := by
  constructor
  · intro h
    have e : |x| = |y| := congrArg Subtype.val h
    rcases abs_eq_abs.mp e with e | e
    · exact ⟨false, by simp [act,e]⟩
    · exact ⟨true, by simp [act,e]⟩
  · rintro ⟨g,h⟩
    cases g <;> subst y <;> ext <;> simp [act,b]
private lemma base (z : ℝ × G) : b (q z) = b z.1 := by
  rcases z with ⟨x,i⟩; cases i <;> simp [q,act,b]
private lemma smooth (i : G) : ContDiff ℝ ⊤ (fun x : ℝ => q (x,i)) := by
  cases i <;> simp [q,act] <;> fun_prop
private lemma qc : Continuous q := by
  let t : G → ℝ := fun i => if i then -1 else 1
  have ht : Continuous t := continuous_of_discreteTopology
  have he : q = fun z : ℝ × G => t z.2 * z.1 := by
    funext ⟨x,i⟩; cases i <;> simp [q,t,act]
  rw [he]; exact (ht.comp continuous_snd).mul continuous_fst
theorem OMA.solution : type_of% @OMA.S_mo_352829.main := by
  refine ⟨action, free, ?_, ?_, orbit, absorbit, base, smooth, inferInstance, inferInstance⟩
  · apply Topology.IsQuotientMap.of_inverse (f := fun x : ℝ => (x,false)) (by fun_prop) qc
    intro x; rfl
  · apply Topology.IsQuotientMap.of_inverse (f := fun x : Set.Ici (0:ℝ) => x.val) continuous_subtype_val
    · unfold b; fun_prop
    · intro x; exact Subtype.ext (abs_of_nonneg x.property)

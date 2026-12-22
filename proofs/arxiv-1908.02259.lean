import OMAStatements.S_arxiv_1908_02259
import Mathlib

namespace OMA.S_arxiv_1908_02259
open OMA.S_arxiv_1908_02259

private abbrev walk (a : ℕ) (t : List ℕ) := (a::t).getLast? = some 0 ∧ (a::t).IsChain (fun x y => y = x+1 ∨ x = y+1)

private abbrev good (a : ℕ) (h : List ℕ) := (a::h).IsChain (fun x y => y ≤ x+1) ∧ ∀ x ∈ h, 0 < x

private lemma splitHead (s : List ℕ) (e : s.head? = some 0) : ∃ t, s=0::t := by
  cases s <;> simp_all

private lemma info (a : ℕ) (t : List ℕ) (w : walk a t) : good a (upHeights (a::t)) ∧ t.length = a + 2*(upHeights (a::t)).length := by
  induction t generalizing a with
  | nil => simpa [walk, good, upHeights] using (show 0=a from (by simpa [walk] using w : a=0).symm)
  | cons b t ih =>
    obtain ⟨e,c⟩ := w
    obtain ⟨s,c⟩ := List.isChain_cons_cons.mp c
    obtain ⟨⟨g,p⟩,l⟩ := ih b ⟨by simpa using e,c⟩
    rcases s with rfl | rfl
    · simp only [upHeights,if_true,List.length_cons]
      refine ⟨⟨List.isChain_cons_cons.mpr ⟨le_rfl,g⟩,?_⟩,by omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact p x hx
    · have ne : b ≠ b+1+1 := by omega
      simp only [upHeights, if_neg ne,List.length_cons]
      refine ⟨⟨?_,p⟩,by omega⟩
      generalize upHeights (b::t) = h at g ⊢
      cases h with
      | nil => simp
      | cons x xs => simp only [List.isChain_cons_cons] at g ⊢; exact ⟨by omega,g.2⟩

private lemma existsWalk (a : ℕ) (h : List ℕ) (g : good a h) : ∃ t, walk a t ∧ upHeights (a::t)=h := by
  cases h with
  | nil =>
    cases a with
    | zero => exact ⟨[],by simp [walk],rfl⟩
    | succ a =>
      obtain ⟨t,w,e⟩ := existsWalk a [] (by simp [good])
      exact ⟨a::t,⟨by simpa using w.1, List.isChain_cons_cons.mpr ⟨Or.inr rfl,w.2⟩⟩,by simpa only [upHeights,if_neg (show a ≠ a+1+1 by omega)] using e⟩
  | cons b h =>
    obtain ⟨c,p⟩ := g
    obtain ⟨le,cc⟩ := List.isChain_cons_cons.mp c
    by_cases eqn : b=a+1
    · obtain ⟨t,w,e⟩ := existsWalk b h ⟨cc,fun x hx => p x (by simp [hx])⟩
      exact ⟨b::t,⟨by simpa using w.1,List.isChain_cons_cons.mpr ⟨Or.inl eqn,w.2⟩⟩,by simp only [upHeights,if_pos eqn,e]⟩
    · have pos := p b (by simp)
      cases a with
      | zero => omega
      | succ a =>
        obtain ⟨t,w,e⟩ := existsWalk a (b::h) ⟨List.isChain_cons_cons.mpr ⟨by omega,cc⟩,p⟩
        exact ⟨a::t,⟨by simpa using w.1,List.isChain_cons_cons.mpr ⟨Or.inr rfl,w.2⟩⟩,by simpa only [upHeights,if_neg (show a ≠ a+1+1 by omega)] using e⟩
termination_by (h.length,a)
decreasing_by all_goals subst_vars <;> simp_wf <;> decreasing_tactic

private lemma uniq (a : ℕ) (s t : List ℕ) (w : walk a s) (v : walk a t) (e : upHeights (a::s) = upHeights (a::t)) : s=t := by
  induction s generalizing a t with
  | nil => have k := (info a [] w).2; have l := (info a t v).2; rw [e] at k; exact (List.length_eq_zero_iff.mp (l.trans k.symm)).symm
  | cons b s ih =>
    cases t with
    | nil => have l := (info a (b::s) w).2; have k := (info a [] v).2; rw [e] at l; simp at k l; omega
    | cons c t =>
      obtain ⟨ws,cs⟩ := w
      obtain ⟨wt,ct⟩ := v
      obtain ⟨ds,cs⟩ := List.isChain_cons_cons.mp cs
      obtain ⟨dt,ct⟩ := List.isChain_cons_cons.mp ct
      have W : walk b s := ⟨by simpa using ws,cs⟩
      have V : walk c t := ⟨by simpa using wt,ct⟩
      have bound (x : ℕ) (u : List ℕ) (h : walk x u) (y : ℕ) (ys : List ℕ) (eqn : upHeights (x::u)=y::ys) : y ≤ x+1 := by
        have z := (info x u h).1.1
        rw [eqn] at z
        exact (List.isChain_cons_cons.mp z).1
      rcases ds with ds|ds <;> rcases dt with dt|dt
      · have : c=b := by omega
        subst c
        simp only [upHeights,if_pos ds,List.cons.injEq,true_and] at e
        rw [this]
        grind
      · have ne : c ≠ a+1 := by omega
        simp only [upHeights,if_pos ds,if_neg ne] at e
        have := bound _ _ V _ _ e.symm
        omega
      · have ne : b ≠ a+1 := by omega
        simp only [upHeights,if_neg ne,if_pos dt] at e
        have := bound _ _ W _ _ e
        omega
      · have : c=b := by omega
        subst c
        have ne : b ≠ a+1 := by omega
        simp only [upHeights,if_neg ne] at e
        exact congrArg (List.cons b) (ih b t W V e)

end OMA.S_arxiv_1908_02259
open OMA.S_arxiv_1908_02259

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro s ⟨ls, hs, ws⟩
    obtain ⟨t, rfl⟩ := splitHead s hs
    obtain ⟨g, kl⟩ := info 0 t ws
    refine ⟨?_, rfl, g.1, g.2⟩
    simp only [List.length_cons] at ls
    change (0 :: upHeights (0 :: t)).length = n + 1
    simp only [List.length_cons]
    omega
  · intro s hs t ht hst
    obtain ⟨u, rfl⟩ := splitHead s hs.2.1
    obtain ⟨v, rfl⟩ := splitHead t ht.2.1
    apply congrArg (List.cons 0)
    apply uniq 0 u v hs.2.2 ht.2.2
    exact List.cons.inj hst |>.2
  · rintro h ⟨lh, hh, ch, ph⟩
    obtain ⟨u, rfl⟩ := splitHead h hh
    obtain ⟨t, wt, z⟩ := existsWalk 0 u ⟨ch, ph⟩
    have kl := (info 0 t wt).2
    rw [z] at kl
    refine ⟨0 :: t, ?_, congrArg (List.cons 0) z⟩
    refine ⟨?_, rfl, wt⟩
    simp only [List.length_cons] at lh kl ⊢
    omega

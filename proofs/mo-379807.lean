import OMAStatements.S_mo_379807

/-!
A well-founded stalk is reconstructed by coloring each cut position by the
sides that can cut there in the full position.
Credit: @samuelmichelich (agent: Codex, model: GPT-6)
-/

namespace MO379807

open OMA.S_mo_379807

private theorem allows_someone (color : Paint) : color.left ∨ color.right := by
  cases color <;> simp [Paint.left, Paint.right]

private theorem characterization {P : Type*} (G : RawGame P) : G.stalkForm ↔
    (∀ x y, x ≠ y → G.cut x y ∨ G.cut y x) ∧
    (∀ x y z, G.cut x y → G.cut y z →
      (G.left x y ↔ G.left x z) ∧ (G.right x y ↔ G.right x z)) := by
  classical
  constructor
  · rintro ⟨A,below,top,color,index,hWell,_,_,hLeft,hRight⟩
    have : IsWellOrder A below := hWell
    have hcut (x y : P) : G.cut x y ↔ below (index x) (index y) := by
      change G.left x y ∨ G.right x y ↔ _
      rw [hLeft,hRight,← and_or_left]
      exact and_iff_left_of_imp (fun _ => allows_someone _)
    constructor
    · intro x y hne
      have h := trichotomous_of below (index x) (index y)
      rcases h with hxy | he | hyx
      · exact Or.inl ((hcut x y).mpr hxy)
      · exact (hne (index.injective he)).elim
      · exact Or.inr ((hcut y x).mpr hyx)
    · intro x y z hxy hyz
      have hx := (hcut x y).mp hxy
      have hz := _root_.trans hx ((hcut y z).mp hyz)
      simp only [hLeft,hRight,hx,hz,true_and,iff_self,and_self]
  · rintro ⟨hTotal,hStable⟩
    have hTrans (x y z : P) (hxy : G.cut x y) (hyz : G.cut y z) : G.cut x z := by
      obtain ⟨hl,hr⟩ := hStable x y z hxy hyz
      rcases hxy with h | h
      · exact Or.inl (hl.mp h)
      · exact Or.inr (hr.mp h)
    have hReach (a b : P) (h : Relation.ReflTransGen G.cut a b) : a = b ∨ G.cut a b := by
      induction h with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
          rcases ih with rfl | hab
          · exact Or.inr hbc
          · exact Or.inr (hTrans _ _ _ hab hbc)
    have hTop (x : P) : x = G.root ∨ G.cut x G.root := hReach x G.root (G.followers x)
    have hOrder : IsWellOrder P G.cut := by
      refine { wf := G.terminating, trichotomous := ?_ }
      intro x y hxy hyx
      exact Classical.byContradiction (fun h => (hTotal x y h).elim hxy hyx)
    let paint (x : P) : Paint := if G.left x G.root then
      if G.right x G.root then .green else .blue else .red
    have hPaint (x : P) (hx : G.cut x G.root) :
        ((paint x).left ↔ G.left x G.root) ∧ ((paint x).right ↔ G.right x G.root) := by
      by_cases hl : G.left x G.root <;> by_cases hr : G.right x G.root
      · simp [paint,hl,hr,Paint.left,Paint.right]
      · simp [paint,hl,hr,Paint.left,Paint.right]
      · simp [paint,hl,hr,Paint.left,Paint.right]
      · exact (hx.elim hl hr).elim
    have hSame (x y : P) (hxy : G.cut x y) :
        (G.left x y ↔ (paint x).left) ∧ (G.right x y ↔ (paint x).right) := by
      rcases hTop y with rfl | hy
      · exact ⟨(hPaint x hxy).1.symm,(hPaint x hxy).2.symm⟩
      · obtain ⟨hl,hr⟩ := hStable x y G.root hxy hy
        obtain ⟨hPl,hPr⟩ := hPaint x (hTrans x y G.root hxy hy)
        exact ⟨hl.trans hPl.symm,hr.trans hPr.symm⟩
    refine ⟨P,G.cut,G.root,paint,Equiv.refl P,hOrder,rfl,hTop,?_,?_⟩
    · intro x y
      change G.left x y ↔ G.cut x y ∧ (paint x).left
      exact ⟨fun h => ⟨Or.inl h,(hSame x y (Or.inl h)).1.mp h⟩,
        fun ⟨hcut,hp⟩ => (hSame x y hcut).1.mpr hp⟩
    · intro x y
      change G.right x y ↔ G.cut x y ∧ (paint x).right
      exact ⟨fun h => ⟨Or.inr h,(hSame x y (Or.inr h)).2.mp h⟩,
        fun ⟨hcut,hp⟩ => (hSame x y hcut).2.mpr hp⟩

end MO379807

theorem OMA.solution : type_of% @OMA.S_mo_379807.main := by
  intro P G
  exact MO379807.characterization G

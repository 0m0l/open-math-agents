import OMAStatements.S_mo_405329
import Mathlib

open OMA.S_mo_405329

universe u

theorem OMA.mo405329_L1 (D : Site.{u}) {X : Type u} (A : Charts D X) {U : D.Obj}
    {p : D.pts U → X} (hp : A U p) : generated D A U p :=
  D.enlarge (D.top U) (fun V f hf _ => ⟨U, f, p, hf, hp, rfl⟩)

theorem OMA.mo405329_L2 (D : Site.{u}) {X : Type u} (A : Charts D X) {U V : D.Obj}
    {p : D.pts U → X} {f : D.pts V → D.pts U} (hp : generated D A U p) (hf : D.arr V U f) :
    generated D A V (p ∘ f) :=
  D.pull hf hp

theorem OMA.mo405329_L3 (D : Site.{u}) {X : Type u} (A : Charts D X) {U : D.Obj}
    {p : D.pts U → X} {S : ∀ V, (D.pts V → D.pts U) → Prop} (hS : D.cover U S)
    (h : ∀ V f, D.arr V U f → S V f → generated D A V (p ∘ f)) : generated D A U p :=
  D.trans hS h

theorem OMA.mo405329_part1 (D : Site.{u}) {X : Type u} (P : Charts D X) (hP : plots D P) :
    atlas D P ∧ generated D P = P := by
  refine ⟨?_, ?_⟩
  · intro Y c hc
    let pt : D.pts D.point := D.one.default
    let k : X → Y := fun x => c D.point (fun _ => x) (hP.1 x) pt
    refine ⟨k, fun U p hp => ?_, fun k' hk' => ?_⟩
    · funext u
      have := hc D.point U (fun _ => p u) p (hP.1 (p u)) hp (fun _ => u) (D.const U u) rfl
      exact congrFun this pt
    · funext x
      have := hk' D.point (fun _ => x) (hP.1 x)
      exact congrFun this pt
  · funext U p
    apply propext
    constructor
    · intro h
      apply hP.2.2 U p _ h
      rintro V f hf ⟨W, g, q, hg, hq, he⟩
      rw [he]
      exact hP.2.1 W V q g hq hg
    · exact OMA.mo405329_L1 D P

theorem OMA.solution : type_of% @OMA.S_mo_405329.main := by
  intro D
  have part2 : ∀ (X : Type _) (A : Charts D X), atlas D A →
      plots D (generated D A) ∧ atlas D (generated D A) := by
    intro X A hA
    have hsurj : ∀ x : X, ∃ W q y, A W q ∧ q y = x := by
      intro x0
      by_contra hno
      push Not at hno
      obtain ⟨k, -, huniq⟩ := hA (ULift Prop) (fun _ _ _ _ => ULift.up False)
        (fun _ _ _ _ _ _ _ _ _ => rfl)
      have h1 := huniq (fun _ => ULift.up False) (fun _ _ _ => rfl)
      have h2 := huniq (fun x => ULift.up (x = x0)) (fun U p hp => by
        funext u
        simp only [Function.comp_apply, ULift.up.injEq, eq_iff_iff, iff_false]
        exact hno U p u hp)
      have := congrFun (h2.trans h1.symm) x0
      simp at this
    have hplots : plots D (generated D A) := by
      refine ⟨fun x => ?_, fun U V p f hp hf => OMA.mo405329_L2 D A hp hf,
        fun U p S hS h => OMA.mo405329_L3 D A hS h⟩
      obtain ⟨W, q, y, hq, hy⟩ := hsurj x
      exact D.enlarge (D.top D.point) (fun V f hf _ =>
        ⟨W, (fun _ => y) ∘ f, q, D.comp hf (D.const W y), hq, by funext v; simp [hy]⟩)
    refine ⟨hplots, ?_⟩
    intro Y c hc
    let c' : ∀ U p, A U p → D.pts U → Y := fun U p hp => c U p (OMA.mo405329_L1 D A hp)
    obtain ⟨k, hk, huniq⟩ := hA Y c' (fun U V p q hp hq f hf he => hc U V p q _ _ f hf he)
    refine ⟨k, fun U p hp => ?_, fun k' hk' => huniq k' (fun U p hp => hk' U p _)⟩
    funext u
    obtain ⟨V, f, hf, hSf, y, rfl⟩ := D.jointly hp u
    obtain ⟨W, g, q, hg, hq, he⟩ := hSf
    have e1 := hc V U (p ∘ f) p (OMA.mo405329_L2 D A hp hf) hp f hf rfl
    have e2 := hc V W (p ∘ f) q (OMA.mo405329_L2 D A hp hf) (OMA.mo405329_L1 D A hq) g hg he
    have e3 := congrFun (hk W q hq) (g y)
    have e4 := congrFun he y
    simp only [Function.comp_apply] at e3 e4
    calc k (p (f y)) = k (q (g y)) := by rw [e4]
      _ = c W q (OMA.mo405329_L1 D A hq) (g y) := e3
      _ = c V (p ∘ f) (OMA.mo405329_L2 D A hp hf) y := (congrFun e2 y).symm
      _ = c U p hp (f y) := congrFun e1 y
  refine ⟨fun X P hP => OMA.mo405329_part1 D P hP, fun X A hA => ?_, fun X Y A B h => ?_⟩
  · obtain ⟨hpl, hat⟩ := part2 X A hA
    exact ⟨hpl, hat, (OMA.mo405329_part1 D _ hpl).2⟩
  · constructor
    · intro H U p hp
      obtain ⟨S, hS⟩ : ∃ S, S = hp := ⟨hp, rfl⟩
      apply OMA.mo405329_L3 D B hp
      rintro V f hf ⟨W, g, q, hg, hq, he⟩
      have := OMA.mo405329_L2 D B (H W q hq) hg
      have he' : h ∘ p ∘ f = h ∘ q ∘ g := by rw [he]
      show generated D B V (h ∘ p ∘ f)
      rw [he']
      exact this
    · intro H U p hp
      exact H U p (OMA.mo405329_L1 D A hp)

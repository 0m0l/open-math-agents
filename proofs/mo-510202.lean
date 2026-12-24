import OMAStatements.S_mo_510202

open OMA.S_mo_510202

namespace EndAdjunction

private theorem identify {O : Type} {H : O → O → Type}
    {i : ∀ x, H x x} {k : ∀ {x y z}, H y z → H x y → H x z}
    {u c : O} {G : Type} {A : H u u → G → G}
    {T : {f : H u u → G // IsEndModHom (fun a b => k a b) A f} → H u c}
    {S : H u c → {f : H u u → G // IsEndModHom (fun a b => k a b) A f}}
    (C : IsCategory H i k) (M : IsEndModule H i k u A)
    (R : IsRightAdjointAt H k u c A T S) :
    ∃ (p : G → H u c) (q : H u c → G),
      (∀ g, q (p g) = g) ∧ (∀ h, p (q h) = h) ∧
      IsEndModHom A (homAct H k u c) p ∧ IsEndModHom (homAct H k u c) A q := by
  let L : G → {f : H u u → G // IsEndModHom (fun a b => k a b) A f} :=
    fun g => ⟨fun a => A a g, fun a b => M.2 a b g⟩
  let p := fun g => T (L g)
  let q := fun h => (S h).1 (i u)
  have left : ∀ g, q (p g) = g := by
    intro g
    change (S (T (L g))).1 (i u) = g
    rw [R.1]
    exact M.1 g
  have right : ∀ h, p (q h) = h := by
    intro h
    have eq : L (q h) = S h := by
      apply Subtype.ext
      funext a
      change A a ((S h).1 (i u)) = (S h).1 a
      exact ((S h).2 a (i u)).symm.trans (congrArg (S h).1 (C.2.1 a))
    change T (L (q h)) = h
    rw [eq, R.2.1]
  have equiv : IsEndModHom A (homAct H k u c) p := by
    intro a g
    have ha : IsEndModHom (fun r x => k r x) A
        (fun x => (L g).1 (rightMul H k u a x)) := by
      intro r x
      change A (k (k r x) a) g = A r (A (k x a) g)
      exact (congrArg (fun b => A b g) (C.2.2 r x a)).trans (M.2 r _ g)
    have eq : L (A a g) = ⟨fun x => (L g).1 (rightMul H k u a x), ha⟩ :=
      Subtype.ext (funext fun x => (M.2 x a g).symm)
    exact (congrArg T eq).trans (R.2.2 (L g) a ha)
  refine ⟨p, q, left, right, equiv, ?_⟩
  intro a h
  exact (congrArg q ((congrArg (homAct H k u c a) (right h).symm).trans
    (equiv a (q h)).symm)).trans (left _)

end EndAdjunction

theorem OMA.solution : type_of% @OMA.S_mo_510202.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro O H i k u C comm
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ⟨fun h => C.2.1 h, ?_⟩
      intro a b h
      change k h (k a b) = k (k h b) a
      rw [comm a b]
      exact (C.2.2 h b a).symm
    · intro x y f a h
      exact (C.2.2 f h a).symm
    · intro M A m
      refine ⟨fun g a b => m.2 a b g, ?_⟩
      intro f hf
      have ev : ∀ a, A a (f (i u)) = f a := by
        intro a
        exact (hf a (i u)).symm.trans (congrArg f (C.2.1 a))
      refine ⟨ev, ?_⟩
      intro a
      change f (k (i u) a) = A a (f (i u))
      exact (congrArg f (C.1 a)).trans (ev a).symm
  · intro O H i k u c G A T S C M R
    exact EndAdjunction.identify C M R
  · intro O H i k u c G₁ G₂ A B T S U V C M N R D
    obtain ⟨p, q, l, r, hp, hq⟩ := EndAdjunction.identify C M R
    obtain ⟨s, t, j, d, hs, ht⟩ := EndAdjunction.identify C N D
    refine ⟨fun g => t (p g), fun g => q (s g), ?_, ?_, ?_, ?_⟩
    · intro g
      exact (congrArg q (d (p g))).trans (l g)
    · intro g
      exact (congrArg t (r (s g))).trans (j g)
    · intro a g
      exact (congrArg t (hp a g)).trans (ht a (p g))
    · intro a g
      exact (congrArg q (hs a g)).trans (hq a (s g))
  · intro O H i k x y e v C l r he hv
    refine ⟨v y (i y), e x (i x), ?_, ?_⟩
    · rw [← hv]
      exact (congrArg (v x) (C.2.1 (e x (i x)))).trans (l x _)
    · rw [← he]
      exact (congrArg (e y) (C.2.1 (v y (i y)))).trans (r y _)
  · intro O H i k u C comm
    constructor
    · intro P F h
      refine ⟨h.1 u, ?_⟩
      intro a b s
      change F (k a b) s = F a (F b s)
      rw [comm a b]
      exact h.2 b a s
    · intro c
      refine ⟨⟨fun _ h => C.2.1 h, ?_⟩, ?_⟩
      · intro x y z g f h
        exact (C.2.2 h g f).symm
      · intro P F eta nat a h
        exact nat a h

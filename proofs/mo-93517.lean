import OMAStatements.S_mo_93517

open OMA.S_mo_93517

theorem OMA.solution : type_of% @OMA.S_mo_93517.main := by
  classical
  intro L T p
  constructor
  · intro d t
    by_contra miss
    obtain ⟨v, _, uniq⟩ := d.2 (fun _ => Unit) (fun _ => Bool) (fun _ _ => false)
      (by intros; simp)
    have a := uniq (fun _ _ => false) (fun _ => rfl)
    have b := uniq (fun s _ => decide (s = t)) (by
      intro i
      have ne : p i ≠ t := fun e => miss ⟨i, e⟩
      simp [ne])
    have eq := congrFun (congrFun (a.trans b.symm) t) ()
    simp at eq
  · intro surj
    choose r hr using surj
    constructor
    · intro D
      let e (i : L) : D.E i ≃ D.E (r (p i)) :=
        { toFun := D.tr i _ (hr _).symm
          invFun := D.tr _ i (hr _)
          left_inv := fun x => (D.comp _ _ _ _ _ x).trans (D.unit i x)
          right_inv := fun x => (D.comp _ _ _ _ _ x).trans (D.unit _ x) }
      refine ⟨fun t => D.E (r t), e, ?_⟩
      intro i j h x
      change D.tr j _ (hr _).symm (D.tr i j h x) = _
      rw [D.comp]
      have move (a b : T) (g : a = b) (k : p i = a) :
          D.tr i (r b) (k.trans (g.trans (hr b).symm)) x =
          g ▸ D.tr i (r a) (k.trans (hr a).symm) x := by
        cases g
        rfl
      exact move _ _ h rfl
    · intro F G u nat
      let push (a b : T) (h : a = b) (w : F a → G a) : F b → G b := h ▸ w
      have law (i j : L) (h : p i = p j) : push _ _ h (u i) = u j := by
        have aux (a b : T) (g : a = b) (v : F a → G a) (w : F b → G b)
            (H : ∀ x : F a, w (g ▸ x) = g ▸ v x) : push _ _ g v = w := by
          cases g
          exact (funext H).symm
        exact aux _ _ h _ _ (nat i j h)
      refine ⟨fun t => push _ _ (hr t) (u (r t)), fun i => law _ _ (hr _), ?_⟩
      intro w hw
      funext t
      change w t = push _ _ (hr t) (u (r t))
      rw [← hw]
      exact (show ∀ a b (g : a = b), w b = push a b g (w a) from
        fun a b g => by cases g; rfl) _ _ _

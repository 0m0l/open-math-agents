import OMAStatements.S_mo_484505

open OMA.S_mo_484505

theorem OMA.solution : type_of% @OMA.S_mo_484505.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Atom I φ
    exact ⟨fun h => IPrv.mp h (IPrv.mp (IPrv.ax_lob φ) (IPrv.nec h)),
      fun h => IPrv.mp h (IPrv.mp (IPrv.ax_lob .bot) (IPrv.nec h))⟩
  · intro Atom I φ
    exact IPrv.r_conj_intro _ _ fun i =>
      IPrv.mp (IPrv.ax_K _ _) (IPrv.nec (IPrv.ax_conj_elim φ i))
  · intro Atom I W R tr wf V φ w
    constructor
    · intro h
      induction h generalizing w with
      | ax_k p q =>
        simp only [eval]
        exact fun hp _ => hp
      | ax_s p q r =>
        simp only [eval]
        exact fun f g hp => f hp (g hp)
      | ax_dne p =>
        simp only [eval]
        exact Classical.byContradiction
      | ax_conj_elim p i =>
        simp only [eval]
        exact fun h => h i
      | r_conj_intro q p _ ih =>
        simp only [eval] at ih ⊢
        exact fun h i => ih i w h
      | ax_K p q =>
        simp only [eval]
        exact fun f g v hv => f v hv (g v hv)
      | ax_4 p =>
        simp only [eval]
        exact fun h v hv u hu => h u (tr w v u hv hu)
      | ax_lob p =>
        simp only [eval]
        intro h v hv
        revert hv
        refine wf.induction (C := fun x => R w x → eval V R p x) v ?_
        intro x ih hx
        exact h x hx fun y hy => ih y hy (tr w x y hx hy)
      | mp _ _ ih₁ ih₂ =>
        simp only [eval] at ih₁
        exact ih₁ w (ih₂ w)
      | nec _ ih =>
        simp only [eval]
        exact fun v _ => ih v
    · intro ψ
      simp only [eval]
      exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
  · intro Atom I W a R valid
    simp only [eval] at valid
    constructor
    · intro x y z hxy hyz
      apply Classical.byContradiction
      intro hxz
      have h := valid (fun _ t => t ≠ y ∧ t ≠ z) x
      apply (h ?_ y hxy).1 rfl
      intro t ht hall
      constructor
      · intro e
        subst t
        exact (hall z hyz).2 rfl
      · intro e
        exact hxz (e ▸ ht)
    · rintro ⟨f, hf⟩
      have h := valid (fun _ t => ∀ n, t ≠ f n) (f 0)
      apply h ?_ (f 1) (hf 0) 1 rfl
      intro t _ hall n e
      subst t
      exact hall (f (n + 1)) (hf n) (n + 1) rfl
  · intro L imp Pr Thm mp nec dist four s k diag φ h
    have comp : ∀ {p q r}, Thm (imp p q) → Thm (imp q r) → Thm (imp p r) := by
      intro p q r hpq hqr
      exact mp _ _ (s p q r (mp _ _ (k (imp q r) p) hqr)) hpq
    obtain ⟨ψ, f, g⟩ := diag φ
    have a := mp _ _ (dist ψ (imp (Pr ψ) φ)) (nec _ f)
    have b := comp a (dist (Pr ψ) φ)
    have c := mp _ _ (s _ _ _ b) (four ψ)
    have d := mp _ _ g (comp c h)
    exact mp _ _ h (mp _ _ c (nec _ d))

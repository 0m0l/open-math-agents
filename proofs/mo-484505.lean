import OMAStatements.S_mo_484505

namespace OMA.P_mo_484505
open OMA.S_mo_484505

/-- Soundness of the infinitary GL calculus on transitive converse well-founded frames. -/
theorem sound {Atom I W : Type*} (R : W → W → Prop) (ht : ∀ x y z, R x y → R y z → R x z)
    (hwf : WellFounded (fun y x => R x y)) (V : Atom → W → Prop) {φ : IForm Atom I}
    (h : IPrv φ) : ∀ w, eval V R φ w := by
  induction h with
  | ax_k φ ψ => exact fun w a _ => a
  | ax_s φ ψ χ => exact fun w a b c => a c (b c)
  | ax_dne φ =>
    exact fun w a => Classical.byContradiction (fun hn => a hn)
  | ax_conj_elim φ i => exact fun w a => a i
  | r_conj_intro ψ φ _ ih => exact fun w a i => ih i w a
  | ax_K φ ψ => exact fun w a b v hv => a v hv (b v hv)
  | ax_4 φ => exact fun w a v hv u hu => a u (ht _ _ _ hv hu)
  | ax_lob φ =>
    intro w a v
    refine hwf.induction (C := fun v => R w v → eval V R φ v) v ?_
    intro v ih hv
    exact a v hv (fun u hu => ih u hu (ht _ _ _ hv hu))
  | mp _ _ ih1 ih2 => exact fun w => ih1 w (ih2 w)
  | nec _ ih => exact fun w v _ => ih v

end OMA.P_mo_484505

open OMA.S_mo_484505 in
/-- Loeb's rule from necessitation plus the Loeb axiom, soundness by induction on derivations, the standard frame-correspondence valuations, and the usual diagonal-lemma derivation of Loeb's rule. -/
theorem OMA.solution : type_of% @OMA.S_mo_484505.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Atom I φ
    exact ⟨fun h => IPrv.mp h (IPrv.mp (IPrv.ax_lob φ) (IPrv.nec h)),
      fun h => IPrv.mp h (IPrv.mp (IPrv.ax_lob _) (IPrv.nec h))⟩
  · intro Atom I φ
    apply IPrv.r_conj_intro
    intro i
    exact IPrv.mp (IPrv.ax_K _ _) (IPrv.nec (IPrv.ax_conj_elim φ i))
  · intro Atom I W R ht hwf V φ w
    refine ⟨fun h => OMA.P_mo_484505.sound R ht hwf V h w, fun ψ => ?_⟩
    exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
  · intro Atom I W a R h
    have key : ∀ (P : W → Prop) (x : W),
        (∀ v, R x v → ((∀ u, R v u → P u) → P v)) → ∀ v, R x v → P v :=
      fun P x => h (fun _ => P) x
    constructor
    · intro x y z hxy hyz
      have := key (fun w => ∀ v, (v = w ∨ R w v) → R x v) x
        (fun w hw hb v hv => by
          rcases hv with rfl | hv
          · exact hw
          · exact hb v hv v (Or.inl rfl)) y hxy z (Or.inr hyz)
      exact this
    · rintro ⟨f, hf⟩
      have := key (fun w => ∀ n, f n ≠ w) (f 0)
        (fun v _ hb n hn => by
          subst hn
          exact hb (f (n + 1)) (hf n) (n + 1) rfl) (f 1) (hf 0) 1
      exact this rfl
  · intro L imp Pr Thm mp nec K four S Kax diag φ hφ
    obtain ⟨ψ, h1, h2⟩ := diag φ
    have comp : ∀ {A B C : L}, Thm (imp A B) → Thm (imp B C) → Thm (imp A C) :=
      fun hab hbc => mp _ _ (S _ _ _ (mp _ _ (Kax _ _) hbc)) hab
    have s3 : Thm (imp (Pr ψ) (Pr (imp (Pr ψ) φ))) := mp _ _ (K _ _) (nec _ h1)
    have s5 : Thm (imp (Pr ψ) (imp (Pr (Pr ψ)) (Pr φ))) := comp s3 (K _ _)
    have s6 : Thm (imp (Pr ψ) (Pr φ)) := mp _ _ (S _ _ _ s5) (four ψ)
    have s7 : Thm (imp (Pr ψ) φ) := comp s6 hφ
    have s8 : Thm ψ := mp _ _ h2 s7
    exact mp _ _ s7 (nec _ s8)

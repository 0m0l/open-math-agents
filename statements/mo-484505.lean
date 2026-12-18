import Mathlib.Logic.Basic

namespace OMA.S_mo_484505

/-- Infinitary modal formulas over atoms `Atom` and conjunction index type `I`. -/
inductive IForm (Atom : Type*) (I : Type*) : Type _
  | var : Atom → IForm Atom I
  | bot : IForm Atom I
  | imp : IForm Atom I → IForm Atom I → IForm Atom I
  | box : IForm Atom I → IForm Atom I
  | conj : (I → IForm Atom I) → IForm Atom I

/-- Infinitary Gödel-Löb provability calculus `GL_I`. -/
inductive IPrv {Atom : Type*} {I : Type*} : IForm Atom I → Prop
  | ax_k (φ ψ : IForm Atom I) : IPrv (.imp φ (.imp ψ φ))
  | ax_s (φ ψ χ : IForm Atom I) :
      IPrv (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | ax_dne (φ : IForm Atom I) :
      IPrv (.imp (.imp (.imp φ .bot) .bot) φ)
  | ax_conj_elim (φ : I → IForm Atom I) (i : I) :
      IPrv (.imp (.conj φ) (φ i))
  | r_conj_intro (ψ : IForm Atom I) (φ : I → IForm Atom I) :
      (∀ i : I, IPrv (.imp ψ (φ i))) → IPrv (.imp ψ (.conj φ))
  | ax_K (φ ψ : IForm Atom I) :
      IPrv (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | ax_4 (φ : IForm Atom I) :
      IPrv (.imp (.box φ) (.box (.box φ)))
  | ax_lob (φ : IForm Atom I) :
      IPrv (.imp (.box (.imp (.box φ) φ)) (.box φ))
  | mp {φ ψ : IForm Atom I} :
      IPrv (.imp φ ψ) → IPrv φ → IPrv ψ
  | nec {φ : IForm Atom I} :
      IPrv φ → IPrv (.box φ)

/-- Kripke semantics for infinitary modal formulas on frame `(W, R)` with valuation `V`. -/
def eval {Atom I W : Type*} (V : Atom → W → Prop) (R : W → W → Prop) :
    IForm Atom I → W → Prop
  | .var a, w => V a w
  | .bot, _ => False
  | .imp φ ψ, w => eval V R φ w → eval V R ψ w
  | .box φ, w => ∀ v, R w v → eval V R φ v
  | .conj φ, w => ∀ i, eval V R (φ i) w

/--
Infinitary provability logic `GL_I` (`mo-484505`):

1. **Infinitary Löb's rule, Second Incompleteness, and `□`-conjunction distribution**:
   In `IPrv`, `⊢ □φ → φ` implies `⊢ φ`; if `⊢ □⊥ → ⊥` then `⊢ ⊥`; and
   `⊢ □(⋀ i, φ i) → ⋀ i, □(φ i)`.
2. **Kripke soundness and converse well-foundedness**:
   On any transitive, converse well-founded frame `(W, R)` (`WellFounded (fun y x => R x y)`),
   every theorem of `IPrv` is valid, and `□(⋀ i, φ i) ↔ ⋀ i, □(φ i)` holds pointwise.
3. **Frame characterization of Löb's axiom**:
   If the atomic Löb scheme `□(□p → p) → □p` is valid on `(W, R)` for all valuations `V`,
   then `R` is transitive and admits no infinite ascending chain `f : Nat → W` with
   `∀ n, R (f n) (f (n + 1))`.
4. **Abstract Diagonal Lemma implies Löb's rule**:
   For any provability predicate `Pr` on an arbitrary derivability predicate `Thm`
   satisfying modus ponens, necessitation, distribution `K`, `4`, and the diagonal
   fixed-point property `∀ φ, ∃ ψ, Thm (ψ ↔ (Pr ψ → φ))`, Löb's rule holds.
-/
theorem main :
    (∀ {Atom I : Type*} (φ : IForm Atom I),
        (IPrv (.imp (.box φ) φ) → IPrv φ) ∧
        (IPrv (.imp (.box (.bot : IForm Atom I)) .bot) → IPrv (.bot : IForm Atom I))) ∧
    (∀ {Atom I : Type*} (φ : I → IForm Atom I),
        IPrv (.imp (.box (.conj φ)) (.conj (fun i => .box (φ i))))) ∧
    (∀ {Atom I W : Type*} (R : W → W → Prop)
        (_ : ∀ x y z, R x y → R y z → R x z)
        (_ : WellFounded (fun y x => R x y))
        (V : Atom → W → Prop) (φ : IForm Atom I) (w : W),
        (IPrv φ → eval V R φ w) ∧
        ∀ (ψ : I → IForm Atom I),
          eval V R (.box (.conj ψ)) w ↔ eval V R (.conj (fun i => .box (ψ i))) w) ∧
    (∀ {Atom I W : Type*} (a : Atom) (R : W → W → Prop),
        (∀ (V : Atom → W → Prop) (w : W),
          eval V R (.imp (.box (.imp (.box (.var a)) (.var a))) (.box (.var a)) : IForm Atom I) w) →
        (∀ x y z, R x y → R y z → R x z) ∧
        (¬ ∃ f : Nat → W, ∀ n, R (f n) (f (n + 1)))) ∧
    (∀ {L : Type*} (imp : L → L → L) (Pr : L → L) (Thm : L → Prop),
        (∀ p q, Thm (imp p q) → Thm p → Thm q) →
        (∀ p, Thm p → Thm (Pr p)) →
        (∀ p q, Thm (imp (Pr (imp p q)) (imp (Pr p) (Pr q)))) →
        (∀ p, Thm (imp (Pr p) (Pr (Pr p)))) →
        (∀ p q r, Thm (imp p (imp q r)) → Thm (imp (imp p q) (imp p r))) →
        (∀ p q, Thm (imp p (imp q p))) →
        (∀ φ, ∃ ψ, Thm (imp ψ (imp (Pr ψ) φ)) ∧ Thm (imp (imp (Pr ψ) φ) ψ)) →
        ∀ φ, Thm (imp (Pr φ) φ) → Thm φ) := by
  sorry

end OMA.S_mo_484505

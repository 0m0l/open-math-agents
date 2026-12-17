import OMAStatements.S_mo_226372
import Mathlib
open OMA.S_mo_226372
namespace Work
universe u
variable {A : Type u} {a : Ops A}
private def mk (t : Term A) : Free a := Quot.mk _ t
private def val (M : Model a) : Free a → M.C := Quot.lift (eval M.b M.f) (fun _ _ h => h M)
private theorem extn {x y : Free a} (h : ∀ M : Model a, val M x = val M y) : x = y := by
  induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y => exact Quot.sound h
private noncomputable def rep (x : Free a) := x.out
private theorem vr (M : Model a) (x : Free a) : eval M.b M.f (rep x) = val M x := congrArg (val M) (Quot.out_eq x)
private noncomputable def alg (a : Ops A) : Alg (Free a) where
  bot := mk .bot
  top := mk .top
  m x y := mk (.m (rep x) (rep y))
  j x y := mk (.j (rep x) (rep y))
  neg x := mk (.neg (rep x))
  s f := mk (.s (fun n => rep (f n)))
private theorem vh (M : Model a) : Hom (alg a).toOps M.b.toOps (val M) := by
  constructor
  · rfl
  · rfl
  · intro x y; exact congrArg₂ M.b.m (vr M x) (vr M y)
  · intro x y; exact congrArg₂ M.b.j (vr M x) (vr M y)
  · intro f; exact congrArg M.b.s (funext (fun n => vr M (f n)))
private theorem vn (M : Model a) (x : Free a) : val M ((alg a).neg x) = M.b.neg (val M x) := by
  change M.b.neg (eval _ _ (rep x)) = _
  rw [vr]
end Work
open Work
theorem OMA.solution : type_of% @OMA.S_mo_226372.main := by
  intro A a _
  refine ⟨alg a, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> intros <;> apply extn <;> intro M <;> simp only [(vh M).m, (vh M).s, (vh M).j, (vh M).bot, (vh M).top]
      · apply M.law.idem
      · apply M.law.comm
      · apply M.law.assoc
      · apply M.law.low
      · apply M.law.high
      · apply M.law.left
      · apply M.law.right
      · apply M.law.least <;> rw [← (vh M).m] <;> congr 1
      · rename_i f n; exact M.law.upper (fun i => val M (f i)) n
      · apply M.law.lub; intro n; rw [← (vh M).m]; congr 1; solve_by_elim
      · apply M.law.dist
    · intro x; apply extn; intro M; rw [(vh M).m, vn, (vh M).bot, M.law.disj]
    · intro x; apply extn; intro M; rw [(vh M).j, vn, (vh M).top, M.law.cover]
  · constructor <;> intros <;> apply extn <;> intro M
    · exact M.hom.bot
    · exact M.hom.top
    · rw [(vh M).m]; apply M.hom.m
    · rw [(vh M).j]; apply M.hom.j
    · rw [(vh M).s]; apply M.hom.s
  · intro M
    refine ⟨val M, ⟨⟨vh M, vn M⟩, fun _ => rfl⟩, ?_⟩
    intro g hg
    funext x
    induction x using Quot.inductionOn with | _ t =>
      induction t with
      | gen x => exact hg.2 x
      | bot => exact hg.1.1.bot
      | top => exact hg.1.1.top
      | m x y hx hy =>
        have e : mk (.m x y) = (alg a).m (mk x) (mk y) := by apply extn; intro N; rw [(vh N).m]; rfl
        change g (mk (.m x y)) = _
        rw [e, hg.1.1.m]; exact congrArg₂ M.b.m hx hy
      | j x y hx hy =>
        have e : mk (.j x y) = (alg a).j (mk x) (mk y) := by apply extn; intro N; rw [(vh N).j]; rfl
        change g (mk (.j x y)) = _
        rw [e, hg.1.1.j]; exact congrArg₂ M.b.j hx hy
      | neg x hx =>
        have e : mk (.neg x) = (alg a).neg (mk x) := by apply extn; intro N; rw [vn]; rfl
        change g (mk (.neg x)) = _
        rw [e, hg.1.2]; exact congrArg M.b.neg hx
      | s f ih =>
        have e : mk (.s f) = (alg a).s (fun n => mk (f n)) := by apply extn; intro N; rw [(vh N).s]; rfl
        change g (mk (.s f)) = _
        rw [e, hg.1.1.s]; exact congrArg M.b.s (funext ih)

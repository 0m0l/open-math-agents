import OMAStatements.S_mo_513029

/-!
Proof for MathOverflow 513029: a computable quandle whose left multiplication group has an
undecidable word problem.

The carrier is `q0 = Code × ℕ × Bool` (a program, a stage, a bit). The element `(c, m, b)` acts on
`(c', n, b')` by flipping the bit `b'` exactly when `evaln (n - m) c 0` succeeds, that is, when the
program `c` halts on input `0` within the step bound `n - m`; nothing else changes. The flip
condition depends only on the first two coordinates of the acting element and on the stage of the
target, which no action changes, so all left multiplications are commuting involutions and the
operation is self-distributive; an element fixes itself because `evaln 0 = none`. The operation
is primitive recursive, so the quandle is computable. The one-letter word for `(c, 0, false)`
represents the identity iff `c` never halts on input `0`, so a decision procedure for the word
problem of the left multiplication group would decide the halting problem.
-/

open Quandles

open Nat.Partrec (Code)

namespace OMA.MO513029Proof

/-- The carrier: a program, a stage and a bit. -/
abbrev q0 : Type := Code × ℕ × Bool

/-- `x` q1 the bit of `z` iff the program of `x` halts on input `0` within `z.2.1 - x.2.1`
steps. -/
def q1 (x z : q0) : Bool :=
  (Code.evaln (z.2.1 - x.2.1) x.1 0).isSome

/-- The quandle operation: `q2 x z` is `z` with its bit flipped when `q1 x z`. -/
def q2 (x z : q0) : q0 :=
  (z.1, z.2.1, xor z.2.2 (q1 x z))

/-- The quandle structure on `q0`. -/
instance kq : Quandle q0 where
  act := q2
  self_distrib {x y z} := by simp [q2, q1, Bool.xor_comm, Bool.xor_left_comm]
  invAct := q2
  left_inv _ _ := by simp [q2, q1]
  right_inv _ _ := by simp [q2, q1]
  fix := by simp [q2, q1, Code.evaln]

theorem q3 : Primrec₂ q1 := by
  have h : Primrec fun p : q0 × q0 => Code.evaln (p.2.2.1 - p.1.2.1) p.1.1 0 :=
    Code.primrec_evaln.comp
      (((Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.fst.comp Primrec.fst)).pair (Primrec.const 0))
  exact Primrec.option_isSome.comp h

theorem q4 : Primrec₂ q2 := by
  have hx : Primrec fun p : q0 × q0 => xor p.2.2.2 (q1 p.1 p.2) :=
    (Primrec.dom_bool₂ xor).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) q3
  exact (Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair hx)

theorem q5 (c : Code) :
    (∀ z : q0, q2 (c, 0, false) z = z) ↔ ¬ (Code.eval c 0).Dom := by
  constructor
  · intro h hd
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    have h1 := h (c, k, false)
    have hk' : Code.evaln k c 0 = some x := hk
    simp [q2, q1, hk'] at h1
  · rintro h ⟨c', n, b⟩
    have : Code.evaln n c 0 = none :=
      Option.eq_none_iff_forall_not_mem.2 fun x e => h (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound e⟩)
    simp [q2, q1, this]

theorem q6 (q : q0) :
    OMA.S_mo_513029.wordValue [(q, true)] = 1 ↔ ∀ z : q0, q2 q z = z := by
  simp only [OMA.S_mo_513029.wordValue, OMA.S_mo_513029.letter, OMA.S_mo_513029.leftMul,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true]
  rw [Subtype.ext_iff, Equiv.ext_iff]
  rfl

end OMA.MO513029Proof

theorem OMA.solution : type_of% @OMA.S_mo_513029.main := by
  refine ⟨OMA.MO513029Proof.q0, OMA.MO513029Proof.kq, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · exact OMA.MO513029Proof.q4.to_comp
  · exact OMA.MO513029Proof.q4.to_comp
  · intro h
    apply ComputablePred.halting_problem 0
    refine (ComputablePred.computable_of_manyOneReducible (p := fun c : Code => ¬ (Code.eval c 0).Dom)
      ⟨fun c => [((c, 0, false), true)], (Primrec.list_cons.comp
        ((Primrec.id.pair (Primrec.const ((0 : ℕ), false))).pair (Primrec.const true))
        (Primrec.const [])).to_comp, fun c => ?_⟩ h).not.of_eq fun c => not_not
    rw [OMA.MO513029Proof.q6, OMA.MO513029Proof.q5]

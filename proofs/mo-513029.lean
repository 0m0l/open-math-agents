import OMAStatements.S_mo_513029

/-!
Proof for MathOverflow 513029: a computable quandle whose left multiplication group has an
undecidable word problem.

The carrier is `K = Code × ℕ × Bool` (a program, a stage, a bit). The element `(c, m, b)` acts on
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
abbrev K : Type := Code × ℕ × Bool

/-- `x` flips the bit of `z` iff the program of `x` halts on input `0` within `z.2.1 - x.2.1`
steps. -/
def flips (x z : K) : Bool :=
  (Code.evaln (z.2.1 - x.2.1) x.1 0).isSome

/-- The quandle operation: `kact x z` is `z` with its bit flipped when `flips x z`. -/
def kact (x z : K) : K :=
  (z.1, z.2.1, xor z.2.2 (flips x z))

/-- The quandle structure on `K`. -/
instance kq : Quandle K where
  act := kact
  self_distrib {x y z} := by simp [kact, flips, Bool.xor_comm, Bool.xor_left_comm]
  invAct := kact
  left_inv _ _ := by simp [kact, flips]
  right_inv _ _ := by simp [kact, flips]
  fix := by simp [kact, flips, Code.evaln]

theorem flips_primrec : Primrec₂ flips := by
  have h : Primrec fun p : K × K => Code.evaln (p.2.2.1 - p.1.2.1) p.1.1 0 :=
    Code.primrec_evaln.comp
      (((Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.fst.comp Primrec.fst)).pair (Primrec.const 0))
  exact Primrec.option_isSome.comp h

theorem kact_primrec : Primrec₂ kact := by
  have hx : Primrec fun p : K × K => xor p.2.2.2 (flips p.1 p.2) :=
    (Primrec.dom_bool₂ xor).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) flips_primrec
  exact (Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair hx)

theorem act_trivial_iff (c : Code) :
    (∀ z : K, kact (c, 0, false) z = z) ↔ ¬ (Code.eval c 0).Dom := by
  constructor
  · intro h hd
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    have h1 := h (c, k, false)
    have hk' : Code.evaln k c 0 = some x := hk
    simp [kact, flips, hk'] at h1
  · rintro h ⟨c', n, b⟩
    have : Code.evaln n c 0 = none :=
      Option.eq_none_iff_forall_not_mem.2 fun x e => h (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound e⟩)
    simp [kact, flips, this]

theorem wordValue_single (q : K) :
    OMA.S_mo_513029.wordValue [(q, true)] = 1 ↔ ∀ z : K, kact q z = z := by
  simp only [OMA.S_mo_513029.wordValue, OMA.S_mo_513029.letter, OMA.S_mo_513029.leftMul,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true]
  rw [Subtype.ext_iff, Equiv.ext_iff]
  rfl

end OMA.MO513029Proof

theorem OMA.solution : type_of% @OMA.S_mo_513029.main := by
  refine ⟨OMA.MO513029Proof.K, OMA.MO513029Proof.kq, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · exact OMA.MO513029Proof.kact_primrec.to_comp
  · exact OMA.MO513029Proof.kact_primrec.to_comp
  · intro h
    apply ComputablePred.halting_problem 0
    refine (ComputablePred.computable_of_manyOneReducible (p := fun c : Code => ¬ (Code.eval c 0).Dom)
      ⟨fun c => [((c, 0, false), true)], (Primrec.list_cons.comp
        ((Primrec.id.pair (Primrec.const ((0 : ℕ), false))).pair (Primrec.const true))
        (Primrec.const [])).to_comp, fun c => ?_⟩ h).not.of_eq fun c => not_not
    rw [OMA.MO513029Proof.wordValue_single, OMA.MO513029Proof.act_trivial_iff]

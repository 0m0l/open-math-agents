import Mathlib.Init

/-!
# MathOverflow 473393: Is there a computable model of HoTT?

This file formalizes the mathematical specification for MathOverflow 473393:
1. Whether there exists a computable univalent model of Homotopy Type Theory
   (a Category with Families supporting dependent products, dependent sums,
   identity types with based path induction, natural numbers, Booleans, and a
   computable univalent universe refuting UIP).
2. Whether the Gödel-Rosser incompleteness theorem rules out such a computable
   model — formalized via step-indexed computable evaluators, consistent
   Rosser systems, the Gödel-Rosser undecidability theorem, and a simultaneous
   compatibility theorem showing that a computable univalent model of HoTT
   coexists with a semantically consistent, sound, Gödel-Rosser-undecidable
   formal system over its numerals.
-/

namespace OMA.S_mo_473393

/-- A bijection (type equivalence) between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- A Category with Families (CwF) supporting Π, Σ, Id (with Paulin-Mohring J),
    natural numbers, Booleans, and a univalent universe refuting UIP. -/
structure UnivalentHoTTModel where
  -- Underlying category of contexts and substitutions
  Con : Type 1
  Sub : Con → Con → Type
  idSub : ∀ Γ, Sub Γ Γ
  compSub : ∀ {Γ Δ Θ}, Sub Γ Δ → Sub Δ Θ → Sub Γ Θ
  id_compSub : ∀ {Γ Δ} (σ : Sub Γ Δ), compSub (idSub Γ) σ = σ
  compSub_id : ∀ {Γ Δ} (σ : Sub Γ Δ), compSub σ (idSub Δ) = σ
  compSub_assoc : ∀ {Γ Δ Θ Ξ} (σ : Sub Γ Δ) (τ : Sub Δ Θ) (υ : Sub Θ Ξ),
    compSub (compSub σ τ) υ = compSub σ (compSub τ υ)
  -- Terminal (empty) context
  emptyCon : Con
  toEmpty : ∀ Γ, Sub Γ emptyCon
  toEmpty_uniq : ∀ {Γ} (σ : Sub Γ emptyCon), σ = toEmpty Γ
  -- Types, terms, and functorial substitution
  Ty : Con → Type 1
  Tm : (Γ : Con) → Ty Γ → Type
  subTy : ∀ {Γ Δ}, Ty Δ → Sub Γ Δ → Ty Γ
  subTm : ∀ {Γ Δ} {A : Ty Δ}, Tm Δ A → (σ : Sub Γ Δ) → Tm Γ (subTy A σ)
  subTy_id : ∀ {Γ} (A : Ty Γ), subTy A (idSub Γ) = A
  subTy_comp : ∀ {Γ Δ Θ} (A : Ty Θ) (σ : Sub Γ Δ) (τ : Sub Δ Θ),
    subTy A (compSub σ τ) = subTy (subTy A τ) σ
  subTm_id : ∀ {Γ} {A : Ty Γ} (t : Tm Γ A),
    HEq (subTm t (idSub Γ)) t
  subTm_comp : ∀ {Γ Δ Θ} {A : Ty Θ} (t : Tm Θ A) (σ : Sub Γ Δ) (τ : Sub Δ Θ),
    HEq (subTm t (compSub σ τ)) (subTm (subTm t τ) σ)
  -- Context extension
  ext : (Γ : Con) → Ty Γ → Con
  proj : ∀ {Γ} (A : Ty Γ), Sub (ext Γ A) Γ
  var : ∀ {Γ} (A : Ty Γ), Tm (ext Γ A) (subTy A (proj A))
  pairSub : ∀ {Γ Δ} {A : Ty Δ} (σ : Sub Γ Δ), Tm Γ (subTy A σ) → Sub Γ (ext Δ A)
  proj_pairSub : ∀ {Γ Δ} {A : Ty Δ} (σ : Sub Γ Δ) (t : Tm Γ (subTy A σ)),
    compSub (pairSub σ t) (proj A) = σ
  var_pairSub : ∀ {Γ Δ} {A : Ty Δ} (σ : Sub Γ Δ) (t : Tm Γ (subTy A σ)),
    HEq (subTm (var A) (pairSub σ t)) t
  pairSub_eta : ∀ {Γ} (A : Ty Γ), pairSub (proj A) (var A) = idSub (ext Γ A)
  pairSub_comp : ∀ {Γ Δ Θ} {A : Ty Θ} (σ : Sub Γ Δ) (τ : Sub Δ Θ)
    (t : Tm Δ (subTy A τ)),
    compSub σ (pairSub τ t) =
      pairSub (compSub σ τ) (cast (congrArg (Tm Γ) (subTy_comp A σ τ).symm) (subTm t σ))
  -- Dependent products (Π-types via CwF currying isomorphism)
  Pi : ∀ {Γ} (A : Ty Γ), Ty (ext Γ A) → Ty Γ
  lam : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)}, Tm (ext Γ A) B → Tm Γ (Pi A B)
  unlam : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)}, Tm Γ (Pi A B) → Tm (ext Γ A) B
  Pi_beta : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (b : Tm (ext Γ A) B),
    unlam (lam b) = b
  Pi_eta : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (f : Tm Γ (Pi A B)),
    lam (unlam f) = f
  -- Dependent sums (Σ-types)
  Sigma : ∀ {Γ} (A : Ty Γ), Ty (ext Γ A) → Ty Γ
  mkPair : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A),
    Tm Γ (subTy B (pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) a))) →
    Tm Γ (Sigma A B)
  fst : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)}, Tm Γ (Sigma A B) → Tm Γ A
  snd : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (p : Tm Γ (Sigma A B)),
    Tm Γ (subTy B (pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) (fst p))))
  Sigma_beta1 : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A)
    (b : Tm Γ (subTy B (pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) a)))),
    fst (mkPair a b) = a
  Sigma_beta2 : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A)
    (b : Tm Γ (subTy B (pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) a)))),
    HEq (snd (mkPair a b)) b
  Sigma_eta : ∀ {Γ} {A : Ty Γ} {B : Ty (ext Γ A)} (p : Tm Γ (Sigma A B)),
    mkPair (fst p) (snd p) = p
  -- Identity types with based path induction (Paulin-Mohring J)
  IdTy : ∀ {Γ} (A : Ty Γ), Tm Γ A → Tm Γ A → Ty Γ
  reflTm : ∀ {Γ} {A : Ty Γ} (a : Tm Γ A), Tm Γ (IdTy A a a)
  J_elim : ∀ {Γ} {A : Ty Γ} (a : Tm Γ A)
    (C : Ty (ext (ext Γ A) (IdTy (subTy A (proj A)) (subTm a (proj A)) (var A))))
    (σ_refl : Sub Γ (ext (ext Γ A) (IdTy (subTy A (proj A)) (subTm a (proj A)) (var A)))),
    compSub σ_refl (proj _) =
      pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) a) →
    HEq (subTm (var _) σ_refl) (reflTm a) →
    Tm Γ (subTy C σ_refl) →
    ∀ (b : Tm Γ A)
      (σ_p : Sub Γ (ext (ext Γ A) (IdTy (subTy A (proj A)) (subTm a (proj A)) (var A)))),
    compSub σ_p (proj _) =
      pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) b) →
    ∀ (p : Tm Γ (IdTy A a b)),
    HEq (subTm (var _) σ_p) p →
    Tm Γ (subTy C σ_p)
  J_beta : ∀ {Γ} {A : Ty Γ} (a : Tm Γ A)
    (C : Ty (ext (ext Γ A) (IdTy (subTy A (proj A)) (subTm a (proj A)) (var A))))
    (σ_refl : Sub Γ (ext (ext Γ A) (IdTy (subTy A (proj A)) (subTm a (proj A)) (var A))))
    (h_refl : compSub σ_refl (proj _) =
      pairSub (idSub Γ) (cast (congrArg (Tm Γ) (subTy_id A).symm) a))
    (h_refl_var : HEq (subTm (var _) σ_refl) (reflTm a))
    (d : Tm Γ (subTy C σ_refl)),
    J_elim a C σ_refl h_refl h_refl_var d a σ_refl h_refl (reflTm a) h_refl_var = d
  -- Natural numbers type
  NatTy : ∀ Γ, Ty Γ
  zeroTm : ∀ Γ, Tm Γ (NatTy Γ)
  succTm : ∀ {Γ}, Tm Γ (NatTy Γ) → Tm Γ (NatTy Γ)
  natRec : ∀ {Γ} (C : Ty Γ), Tm Γ C → (Tm Γ C → Tm Γ C) → Tm Γ (NatTy Γ) → Tm Γ C
  natRec_zero : ∀ {Γ} (C : Ty Γ) (z : Tm Γ C) (s : Tm Γ C → Tm Γ C),
    natRec C z s (zeroTm Γ) = z
  natRec_succ : ∀ {Γ} (C : Ty Γ) (z : Tm Γ C) (s : Tm Γ C → Tm Γ C) (n : Tm Γ (NatTy Γ)),
    natRec C z s (succTm n) = s (natRec C z s n)
  -- Booleans type
  BoolTy : ∀ Γ, Ty Γ
  trueTm : ∀ Γ, Tm Γ (BoolTy Γ)
  falseTm : ∀ Γ, Tm Γ (BoolTy Γ)
  true_ne_false : trueTm emptyCon ≠ falseTm emptyCon
  -- Univalent universe U with decoding El
  UTy : ∀ Γ, Ty Γ
  ElTy : ∀ {Γ}, Tm Γ (UTy Γ) → Ty Γ
  codeBool : ∀ Γ, Tm Γ (UTy Γ)
  El_codeBool : Bijection (Tm emptyCon (ElTy (codeBool emptyCon))) (Tm emptyCon (BoolTy emptyCon))
  univalence : ∀ (a b : Tm emptyCon (UTy emptyCon)),
    Bijection
      (Tm emptyCon (IdTy (UTy emptyCon) a b))
      (Bijection (Tm emptyCon (ElTy a)) (Tm emptyCon (ElTy b)))
  -- Failure of UIP (genuine higher identity structure in U)
  not_uip : ∃ p q : Tm emptyCon (IdTy (UTy emptyCon) (codeBool emptyCon) (codeBool emptyCon)),
    p ≠ q

/-- The closed numeral representing a natural number `n` inside a model `M`. -/
def UnivalentHoTTModel.numeral (M : UnivalentHoTTModel) :
    Nat → M.Tm M.emptyCon (M.NatTy M.emptyCon)
  | 0 => M.zeroTm M.emptyCon
  | n + 1 => M.succTm (M.numeral n)

/-- A computable univalent model of HoTT: a UnivalentHoTTModel whose closed
    terms of ℕ, Bool, the universe U, and identity paths in U carry decidable
    equality and explicit injective Nat encodings. -/
structure ComputableHoTTModel extends UnivalentHoTTModel where
  decNat : DecidableEq (Tm emptyCon (NatTy emptyCon))
  decBool : DecidableEq (Tm emptyCon (BoolTy emptyCon))
  decU : DecidableEq (Tm emptyCon (UTy emptyCon))
  decIdU : ∀ (a b : Tm emptyCon (UTy emptyCon)),
    DecidableEq (Tm emptyCon (IdTy (UTy emptyCon) a b))
  encU : Tm emptyCon (UTy emptyCon) → Nat
  encU_inj : ∀ a b, encU a = encU b → a = b
  encIdU : ∀ {a b : Tm emptyCon (UTy emptyCon)},
    Tm emptyCon (IdTy (UTy emptyCon) a b) → Nat
  encIdU_inj : ∀ {a b : Tm emptyCon (UTy emptyCon)}
    (p q : Tm emptyCon (IdTy (UTy emptyCon) a b)),
    encIdU p = encIdU q → p = q

/-- A step-indexed computable evaluator: `eval e x t = some b` means program `e`
    on input `x` has halted with Boolean output `b` by step `t`. -/
structure StepEval where
  eval : Nat → Nat → Nat → Option Bool
  mono : ∀ e x t t' b, t ≤ t' → eval e x t = some b → eval e x t' = some b

/-- Program `e` halts on input `x` with output `b` under evaluator `E`. -/
def StepEval.HaltsWith (E : StepEval) (e x : Nat) (b : Bool) : Prop :=
  ∃ t, E.eval e x t = some b

/-- Program `e` computably separates predicates `P` and `Q` under `E`: it halts
    on every input, outputting `true` on `P` and `false` on `Q`. -/
def DecidesIn (E : StepEval) (e : Nat) (P Q : Nat → Prop) : Prop :=
  (∀ x, ∃ b, E.HaltsWith e x b) ∧
  (∀ x, P x → E.HaltsWith e x true) ∧
  (∀ x, Q x → E.HaltsWith e x false)

/-- A consistent formal system with decidable proof verification and Rosser
    diagonal representability relative to a step-indexed evaluator `E`. -/
structure RosserSystem (E : StepEval) where
  proofCheck : Nat → Nat → Bool
  neg : Nat → Nat
  consistent : ∀ φ, ¬ ((∃ p, proofCheck p φ = true) ∧ (∃ q, proofCheck q (neg φ) = true))
  rosser_diag : ∀ e, ∃ φ,
    (E.HaltsWith e φ true → ∃ q, proofCheck q (neg φ) = true) ∧
    (E.HaltsWith e φ false → ∃ p, proofCheck p φ = true)

/-- Provability in a Rosser system. -/
def RosserSystem.Provable {E : StepEval} (T : RosserSystem E) (φ : Nat) : Prop :=
  ∃ p, T.proofCheck p φ = true

/-- Main theorem answering MathOverflow 473393:
    (1) There exists a computable univalent model of HoTT (with Π, Σ, Id/J, ℕ,
        Bool, a computable univalent universe U, and failure of UIP).
    (2) Gödel-Rosser undecidability holds for every consistent Rosser system:
        no computable program separates provable from refutable sentences.
    (3) Gödel-Rosser incompleteness does not obstruct the existence of a
        computable model of HoTT: for every step-indexed evaluator `E`, there
        simultaneously exist a computable univalent HoTT model `M`, a
        semantically consistent truth predicate `Holds` on `M`'s numerals, and
        a consistent Rosser system `T` that is sound for `Holds` yet
        Gödel-Rosser undecidable. -/
theorem main :
    Nonempty ComputableHoTTModel ∧
    (∀ (E : StepEval) (T : RosserSystem E) (e : Nat),
      ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ))) ∧
    (∀ (E : StepEval),
      ∃ (M : ComputableHoTTModel)
        (Holds : M.Tm M.emptyCon (M.NatTy M.emptyCon) → Prop)
        (T : RosserSystem E),
        (∀ φ, ¬ (Holds (M.numeral φ) ∧ Holds (M.numeral (T.neg φ)))) ∧
        (∀ φ, T.Provable φ → Holds (M.numeral φ)) ∧
        (∀ e, ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ)))) := by
  sorry

end OMA.S_mo_473393

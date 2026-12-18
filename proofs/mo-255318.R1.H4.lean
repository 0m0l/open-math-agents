import OMAReductions.R_mo_255318_R1
import Mathlib

namespace OMA.P_mo_255318_R1_H4

open Computability StateTransition

section Enum

variable {A : Type} [Fintype A]

private def zeroA (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) : A :=
  eA.symm ⟨0, hk⟩

private def succA (eA : A ≃ Fin (Fintype.card A)) (a : A) : Option A :=
  if h : (eA a).val + 1 < Fintype.card A then
    some (eA.symm ⟨(eA a).val + 1, h⟩)
  else
    none

private def nextWord (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) : List A → List A
  | [] => [zeroA hk eA]
  | a :: w =>
    match succA eA a with
    | some a' => a' :: w
    | none => zeroA hk eA :: nextWord hk eA w

private def enumWord (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) (n : ℕ) : List A :=
  (nextWord hk eA)^[n] []

private def valWord (eA : A ≃ Fin (Fintype.card A)) : List A → ℕ
  | [] => 0
  | a :: w => ((eA a).val + 1) + Fintype.card A * valWord eA w

private lemma valWord_nextWord (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A))
    (u : List A) : valWord eA (nextWord hk eA u) = valWord eA u + 1 := by
  induction u with
  | nil =>
    simp [nextWord, valWord, zeroA]
  | cons a w ih =>
    simp only [nextWord, succA]
    split_ifs with h
    · simp only [valWord, Equiv.apply_symm_apply]
      omega
    · have ha : (eA a).val + 1 = Fintype.card A := by
        have hlt := (eA a).isLt
        omega
      simp only [valWord, zeroA, Equiv.apply_symm_apply, ih]
      rw [mul_add, mul_one]
      omega

private lemma enumWord_succ (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) (n : ℕ) :
    enumWord hk eA (n + 1) = nextWord hk eA (enumWord hk eA n) :=
  Function.iterate_succ_apply' (nextWord hk eA) n []

private lemma valWord_enumWord (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A))
    (n : ℕ) : valWord eA (enumWord hk eA n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enumWord_succ, valWord_nextWord, ih]

private lemma valWord_injective (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) :
    Function.Injective (valWord eA) := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v' =>
      simp only [valWord] at hv
      omega
  | cons a u' ih =>
    intro v hv
    cases v with
    | nil =>
      simp only [valWord] at hv
      omega
    | cons b v' =>
      simp only [valWord] at hv
      have ha : (eA a).val < Fintype.card A := (eA a).isLt
      have hb : (eA b).val < Fintype.card A := (eA b).isLt
      have h1 : (eA a).val + Fintype.card A * valWord eA u' =
          (eA b).val + Fintype.card A * valWord eA v' := by omega
      have hmod : (eA a).val = (eA b).val := by
        have hm := congrArg (· % Fintype.card A) h1
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hm
      have hab : a = b := eA.injective (Fin.ext hmod)
      have huv : valWord eA u' = valWord eA v' := by
        rw [hmod] at h1
        exact Nat.eq_of_mul_eq_mul_left hk (by omega)
      rw [hab, ih huv]

private lemma enumWord_valWord (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A))
    (u : List A) : enumWord hk eA (valWord eA u) = u :=
  valWord_injective hk eA (valWord_enumWord hk eA (valWord eA u))

end Enum

section GroupWord

private lemma prod_map_reverse_flip {A G : Type} [Group G] (letter : A → G) (invA : A → A)
    (hflip : ∀ a, letter (invA a) = (letter a)⁻¹) (v : List A) :
    ((v.reverse.map invA).map letter).prod = ((v.map letter).prod)⁻¹ := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih,
      List.map_singleton, List.map_singleton, List.prod_singleton, hflip,
      List.map_cons, List.prod_cons, mul_inv_rev]

private lemma prod_append_reverse_flip {A G : Type} [Group G] (letter : A → G) (invA : A → A)
    (hflip : ∀ a, letter (invA a) = (letter a)⁻¹) (u v : List A) :
    ((u ++ v.reverse.map invA).map letter).prod =
      (u.map letter).prod * ((v.map letter).prod)⁻¹ := by
  rw [List.map_append, List.prod_append, prod_map_reverse_flip letter invA hflip]

end GroupWord

section Machine

private inductive AuxK
  | sTmp
  | sInv
  | sCand
  deriving DecidableEq

private instance : Fintype AuxK where
  elems := {.sTmp, .sInv, .sCand}
  complete x := by cases x <;> simp

private inductive OuterL
  | initFlip
  | copyInv1
  | copyInv2
  | copyCand1
  | copyCand2
  | checkRes
  | incScan
  | incRestore
  | cleanInv
  deriving DecidableEq

private instance : Fintype OuterL where
  elems := {.initFlip, .copyInv1, .copyInv2, .copyCand1, .copyCand2,
    .checkRes, .incScan, .incRestore, .cleanInv}
  complete x := by cases x <;> simp

private abbrev NK (M : Turing.FinTM2) : Type := M.K ⊕ AuxK

private abbrev NΓ (M : Turing.FinTM2) (A : Type) : NK M → Type
  | .inl k => M.Γ k
  | .inr _ => A

private abbrev NΛ (M : Turing.FinTM2) : Type := M.Λ ⊕ OuterL

private abbrev Nσ (M : Turing.FinTM2) (A : Type) : Type := M.σ × Option A × Bool

private def liftStmt (M : Turing.FinTM2) (A : Type) :
    Turing.TM2.Stmt M.Γ M.Λ M.σ → Turing.TM2.Stmt (NΓ M A) (NΛ M) (Nσ M A)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt M A q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt M A q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt M A q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt M A q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt M A q₁) (liftStmt M A q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .checkRes)

private def mkAux {A : Type} (t inv c : List A) : AuxK → List A
  | .sTmp => t
  | .sInv => inv
  | .sCand => c

private def mkStk (M : Turing.FinTM2) {A : Type}
    (S : ∀ k : M.K, List (M.Γ k)) (t inv c : List A) : ∀ k : NK M, List (NΓ M A k) :=
  fun k =>
    match k with
    | .inl k' => S k'
    | .inr j => mkAux t inv c j

private lemma update_mkStk_inl (M : Turing.FinTM2) {A : Type}
    {instK : DecidableEq M.K} {instNK : DecidableEq (NK M)}
    (S : ∀ k : M.K, List (M.Γ k)) (t inv c : List A) (k : M.K) (x : List (M.Γ k)) :
    @Function.update (NK M) (fun y => List (NΓ M A y)) instNK (mkStk M S t inv c) (.inl k) x =
      mkStk M (@Function.update M.K (fun y => List (M.Γ y)) instK S k x) t inv c := by
  funext y
  cases y with
  | inl k' =>
    by_cases h : k' = k
    · subst h
      simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  | inr j =>
    simp [Function.update, mkStk]

private lemma update_mkStk_sTmp (M : Turing.FinTM2) {A : Type} {instNK : DecidableEq (NK M)}
    (S : ∀ k : M.K, List (M.Γ k)) (t inv c t' : List A) :
    @Function.update (NK M) (fun y => List (NΓ M A y)) instNK (mkStk M S t inv c) (.inr .sTmp) t' =
      mkStk M S t' inv c := by
  funext y
  cases y with
  | inl k' => simp [Function.update, mkStk]
  | inr j => cases j <;> simp [Function.update, mkStk, mkAux]

private lemma update_mkStk_sInv (M : Turing.FinTM2) {A : Type} {instNK : DecidableEq (NK M)}
    (S : ∀ k : M.K, List (M.Γ k)) (t inv c inv' : List A) :
    @Function.update (NK M) (fun y => List (NΓ M A y)) instNK (mkStk M S t inv c) (.inr .sInv) inv' =
      mkStk M S t inv' c := by
  funext y
  cases y with
  | inl k' => simp [Function.update, mkStk]
  | inr j => cases j <;> simp [Function.update, mkStk, mkAux]

private lemma update_mkStk_sCand (M : Turing.FinTM2) {A : Type} {instNK : DecidableEq (NK M)}
    (S : ∀ k : M.K, List (M.Γ k)) (t inv c c' : List A) :
    @Function.update (NK M) (fun y => List (NΓ M A y)) instNK (mkStk M S t inv c) (.inr .sCand) c' =
      mkStk M S t inv c' := by
  funext y
  cases y with
  | inl k' => simp [Function.update, mkStk]
  | inr j => cases j <;> simp [Function.update, mkStk, mkAux]

private abbrev buildTM {A : Type} [Fintype A]
    (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) (invA : A → A)
    (M : Turing.FinTM2) (eIn : M.Γ M.k₀ ≃ A) (eOut : M.Γ M.k₁ ≃ Bool) : Turing.FinTM2 where
  K := NK M
  kDecidableEq := @instDecidableEqSum M.K AuxK M.kDecidableEq inferInstance
  kFin := @instFintypeSum M.K AuxK M.kFin inferInstance
  k₀ := .inr .sTmp
  k₁ := .inr .sCand
  Γ := NΓ M A
  Λ := NΛ M
  main := .inr .initFlip
  ΛFin := @instFintypeSum M.Λ OuterL M.ΛFin inferInstance
  σ := Nσ M A
  initialState := (M.initialState, none, false)
  σFin := @instFintypeProd M.σ (Option A × Bool) M.σFin inferInstance
  Γk₀Fin := inferInstanceAs (Fintype A)
  m l :=
    match l with
    | .inl l' => liftStmt M A (M.m l')
    | .inr .initFlip =>
      .pop (.inr .sTmp) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .sInv) (fun s => invA (s.2.1.getD (zeroA hk eA)))
            (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .initFlip))))
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyInv1))))
    | .inr .copyInv1 =>
      .pop (.inr .sInv) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .sTmp) (fun s => s.2.1.getD (zeroA hk eA))
            (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyInv1))))
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyInv2))))
    | .inr .copyInv2 =>
      .pop (.inr .sTmp) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .sInv) (fun s => s.2.1.getD (zeroA hk eA))
            (.push (.inl M.k₀) (fun s => eIn.invFun (s.2.1.getD (zeroA hk eA)))
              (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyInv2)))))
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyCand1))))
    | .inr .copyCand1 =>
      .pop (.inr .sCand) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .sTmp) (fun s => s.2.1.getD (zeroA hk eA))
            (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyCand1))))
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyCand2))))
    | .inr .copyCand2 =>
      .pop (.inr .sTmp) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .sCand) (fun s => s.2.1.getD (zeroA hk eA))
            (.push (.inl M.k₀) (fun s => eIn.invFun (s.2.1.getD (zeroA hk eA)))
              (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyCand2)))))
          (.load (fun _ => (M.initialState, none, false)) (.goto (fun _ => .inl M.main))))
    | .inr .checkRes =>
      .pop (.inl M.k₁) (fun s o =>
        (s.1, none, match o with | some b => eOut b | none => false))
        (.branch (fun s => s.2.2)
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .cleanInv)))
          (.goto (fun _ => .inr .incScan)))
    | .inr .incScan =>
      .pop (.inr .sCand) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.branch (fun s => (s.2.1.bind (succA eA)).isSome)
            (.push (.inr .sCand) (fun s => (s.2.1.bind (succA eA)).getD (zeroA hk eA))
              (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .incRestore))))
            (.push (.inr .sTmp) (fun _ => zeroA hk eA)
              (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .incScan)))))
          (.push (.inr .sCand) (fun _ => zeroA hk eA)
            (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .incRestore)))))
    | .inr .incRestore =>
      .pop (.inr .sTmp) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .sCand) (fun s => s.2.1.getD (zeroA hk eA))
            (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .incRestore))))
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .copyInv1))))
    | .inr .cleanInv =>
      .pop (.inr .sInv) (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.2.1.isSome)
          (.load (fun s => (s.1, none, false)) (.goto (fun _ => .inr .cleanInv)))
          (.load (fun _ => (M.initialState, none, false)) .halt))

private def embedCfg (M : Turing.FinTM2) {A : Type} (t inv c : List A)
    (aux : Option A × Bool) (cfg : M.Cfg) : Turing.TM2.Cfg (NΓ M A) (NΛ M) (Nσ M A) where
  l := match cfg.l with
    | some l => some (.inl l)
    | none => some (.inr .checkRes)
  var := (cfg.var, aux)
  stk := mkStk M cfg.stk t inv c

private lemma stepAux_liftStmt (M : Turing.FinTM2) {A : Type}
    [DecidableEq (NK M)] (t inv c : List A)
    (aux : Option A × Bool) (q : Turing.TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k : M.K, List (M.Γ k)) :
    Turing.TM2.stepAux (liftStmt M A q) (v, aux) (mkStk M S t inv c) =
      embedCfg M t inv c aux (Turing.TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, Turing.TM2.stepAux, update_mkStk_inl, mkStk]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, Turing.TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, Turing.TM2.stepAux, update_mkStk_inl, mkStk]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, Turing.TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, Turing.TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma iterate_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private def evalsTo_step {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    (hstep : f a = some b) (hrest : EvalsTo f b c) : EvalsTo f a c :=
  EvalsTo.trans f a b c ⟨1, hstep⟩ hrest

private def evalsTo_single {α : Type*} {f : α → Option α} {a b : α}
    (hstep : f a = some b) : EvalsTo f a (some b) :=
  ⟨1, hstep⟩

section Proofs

variable {A : Type} [Fintype A]
variable (hk : 0 < Fintype.card A) (eA : A ≃ Fin (Fintype.card A)) (invA : A → A)
variable (M : Turing.FinTM2) (eIn : M.Γ M.k₀ ≃ A) (eOut : M.Γ M.k₁ ≃ Bool)

private abbrev N := buildTM hk eA invA M eIn eOut

private def emptyM : ∀ k : M.K, List (M.Γ k) := fun _ => []

private def mkCfg (l : Option (NΛ M)) (S : ∀ k : M.K, List (M.Γ k))
    (t inv c : List A) : (N hk eA invA M eIn eOut).Cfg :=
  ⟨l, (M.initialState, none, false), mkStk M S t inv c⟩

private def evals_lift (t inv c : List A) (cfg cfg' : M.Cfg)
    (h : EvalsTo M.step cfg (some cfg')) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (embedCfg M t inv c (none, false) cfg)
      (some (embedCfg M t inv c (none, false) cfg')) := by
  obtain ⟨steps, hsteps⟩ := h
  refine ⟨steps, ?_⟩
  induction steps generalizing cfg with
  | zero =>
    have heq : cfg = cfg' := Option.some.inj hsteps
    subst heq
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hsteps ⊢
    change (flip bind M.step)^[n] (M.step cfg) = some cfg' at hsteps
    rcases hmc : M.step cfg with _ | c₁
    · rw [hmc, iterate_bind_none] at hsteps
      cases hsteps
    · rw [hmc] at hsteps
      have hstepN : (N hk eA invA M eIn eOut).step
          (embedCfg M t inv c (none, false) cfg) =
          some (embedCfg M t inv c (none, false) c₁) := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none =>
            simp [Turing.FinTM2.step, Turing.TM2.step] at hmc
          | some l' =>
            simp only [Turing.FinTM2.step, Turing.TM2.step] at hmc
            injection hmc with hmc
            subst hmc
            change some (Turing.TM2.stepAux (liftStmt M A (M.m l')) (v, (none, false))
              (mkStk M S t inv c)) = some _
            congr 1
            exact stepAux_liftStmt M t inv c (none, false) (M.m l') v S
      change (flip bind (N hk eA invA M eIn eOut).step)^[n]
        ((N hk eA invA M eIn eOut).step (embedCfg M t inv c (none, false) cfg)) = _
      rw [hstepN]
      exact ih c₁ hsteps

private def evals_initFlip (w acc : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .initFlip)) (emptyM M) w acc [])
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) []
        (w.reverse.map invA ++ acc) [])) := by
  induction w generalizing acc with
  | nil =>
    apply evalsTo_single
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sTmp]
    rfl
  | cons a w ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .initFlip)) (emptyM M) (a :: w) acc []) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .initFlip)) (emptyM M) w
          (invA a :: acc) []) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sTmp, update_mkStk_sInv]
      rfl
    have hrest := ih (invA a :: acc)
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using evalsTo_step hstep hrest

private def evals_copyInv1 (xs acc u : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) acc xs u)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv2)) (emptyM M)
        (xs.reverse ++ acc) [] u)) := by
  induction xs generalizing acc with
  | nil =>
    apply evalsTo_single
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sInv]
    rfl
  | cons a xs ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) acc (a :: xs) u) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) (a :: acc) xs u) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sInv, update_mkStk_sTmp]
      rfl
    simpa [List.reverse_cons, List.append_assoc] using evalsTo_step hstep (ih (a :: acc))

private def evals_copyInv2 (S : ∀ k : M.K, List (M.Γ k)) (xs acc u : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv2)) S xs acc u)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand1))
        (Function.update S M.k₀ (xs.reverse.map eIn.invFun ++ S M.k₀)) [] (xs.reverse ++ acc) u)) := by
  induction xs generalizing S acc with
  | nil =>
    apply evalsTo_single
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sTmp]
    rfl
  | cons a xs ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv2)) S (a :: xs) acc u) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv2))
          (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) xs (a :: acc) u) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sTmp, update_mkStk_sInv, update_mkStk_inl]
      rfl
    have hrest := ih (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) (a :: acc)
    have hupd2 : Function.update (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) M.k₀
        (xs.reverse.map eIn.invFun ++ (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) M.k₀) =
        Function.update S M.k₀ ((a :: xs).reverse.map eIn.invFun ++ S M.k₀) := by
      simp [Function.update_idem, Function.update_self, List.reverse_cons, List.map_append,
        List.append_assoc]
    rw [hupd2] at hrest
    simpa [List.reverse_cons, List.append_assoc] using evalsTo_step hstep hrest

private def evals_copyCand1 (S : ∀ k : M.K, List (M.Γ k)) (xs acc vInv : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand1)) S acc vInv xs)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand2)) S
        (xs.reverse ++ acc) vInv [])) := by
  induction xs generalizing acc with
  | nil =>
    apply evalsTo_single
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sCand]
    rfl
  | cons a xs ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand1)) S acc vInv (a :: xs)) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand1)) S (a :: acc) vInv xs) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sCand, update_mkStk_sTmp]
      rfl
    simpa [List.reverse_cons, List.append_assoc] using evalsTo_step hstep (ih (a :: acc))

private def evals_copyCand2 (S : ∀ k : M.K, List (M.Γ k)) (xs acc vInv : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand2)) S xs vInv acc)
      (some (mkCfg hk eA invA M eIn eOut (some (.inl M.main))
        (Function.update S M.k₀ (xs.reverse.map eIn.invFun ++ S M.k₀)) [] vInv
        (xs.reverse ++ acc))) := by
  induction xs generalizing S acc with
  | nil =>
    apply evalsTo_single
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sTmp]
    rfl
  | cons a xs ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand2)) S (a :: xs) vInv acc) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand2))
          (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) xs vInv (a :: acc)) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sTmp, update_mkStk_sCand, update_mkStk_inl]
      rfl
    have hrest := ih (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) (a :: acc)
    have hupd2 : Function.update (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) M.k₀
        (xs.reverse.map eIn.invFun ++ (Function.update S M.k₀ (eIn.invFun a :: S M.k₀)) M.k₀) =
        Function.update S M.k₀ ((a :: xs).reverse.map eIn.invFun ++ S M.k₀) := by
      simp [Function.update_idem, Function.update_self, List.reverse_cons, List.map_append,
        List.append_assoc]
    rw [hupd2] at hrest
    simpa [List.reverse_cons, List.append_assoc] using evalsTo_step hstep hrest

private def evals_incRestore (t vInv c : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .incRestore)) (emptyM M) t vInv c)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) [] vInv
        (t.reverse ++ c))) := by
  induction t generalizing c with
  | nil =>
    apply evalsTo_single
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sTmp]
    rfl
  | cons a t ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .incRestore)) (emptyM M) (a :: t) vInv c) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .incRestore)) (emptyM M) t vInv (a :: c)) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sTmp, update_mkStk_sCand]
      rfl
    simpa [List.reverse_cons, List.append_assoc] using evalsTo_step hstep (ih (a :: c))

private def evals_incScan (u t vInv : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .incScan)) (emptyM M) t vInv u)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) [] vInv
        (t.reverse ++ nextWord hk eA u))) := by
  induction u generalizing t with
  | nil =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .incScan)) (emptyM M) t vInv []) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .incRestore)) (emptyM M) t vInv
          [zeroA hk eA]) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sCand]
      rfl
    exact evalsTo_step hstep (evals_incRestore hk eA invA M eIn eOut t vInv [zeroA hk eA])
  | cons a u ih =>
    rcases hs : succA eA a with _ | a'
    · have hstep : (N hk eA invA M eIn eOut).step
          (mkCfg hk eA invA M eIn eOut (some (.inr .incScan)) (emptyM M) t vInv (a :: u)) =
          some (mkCfg hk eA invA M eIn eOut (some (.inr .incScan)) (emptyM M)
            (zeroA hk eA :: t) vInv u) := by
        simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
          mkStk, mkAux, update_mkStk_sCand, update_mkStk_sTmp, hs]
        rfl
      have hrest := ih (zeroA hk eA :: t)
      simpa [nextWord, hs, List.reverse_cons, List.append_assoc] using evalsTo_step hstep hrest
    · have hstep : (N hk eA invA M eIn eOut).step
          (mkCfg hk eA invA M eIn eOut (some (.inr .incScan)) (emptyM M) t vInv (a :: u)) =
          some (mkCfg hk eA invA M eIn eOut (some (.inr .incRestore)) (emptyM M) t vInv
            (a' :: u)) := by
        simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
          mkStk, mkAux, update_mkStk_sCand, hs]
        rfl
      have hrest := evals_incRestore hk eA invA M eIn eOut t vInv (a' :: u)
      simpa [nextWord, hs] using evalsTo_step hstep hrest

private def evals_cleanInv (vInv u : List A) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .cleanInv)) (emptyM M) [] vInv u)
      (some (Turing.haltList (N hk eA invA M eIn eOut) u)) := by
  induction vInv with
  | nil =>
    apply evalsTo_single
    have hhalt : mkCfg hk eA invA M eIn eOut none (emptyM M) [] [] u =
        Turing.haltList (N hk eA invA M eIn eOut) u := by
      simp only [mkCfg, Turing.haltList, N, buildTM]
      congr 1
      funext k
      cases k with
      | inl k' => simp [mkStk, emptyM]
      | inr j => cases j <;> simp [mkStk, mkAux]
    rw [← hhalt]
    simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
      mkStk, mkAux, update_mkStk_sInv]
    rfl
  | cons a vInv ih =>
    have hstep : (N hk eA invA M eIn eOut).step
        (mkCfg hk eA invA M eIn eOut (some (.inr .cleanInv)) (emptyM M) [] (a :: vInv) u) =
        some (mkCfg hk eA invA M eIn eOut (some (.inr .cleanInv)) (emptyM M) [] vInv u) := by
      simp [N, buildTM, mkCfg, Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux,
        mkStk, mkAux, update_mkStk_sInv]
      rfl
    exact evalsTo_step hstep ih

private def evals_prepAndRun (u vInv : List A) (b : Bool)
    (hM : Turing.TM2Outputs M ((u ++ vInv).map eIn.invFun) (some [eOut.invFun b])) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) [] vInv u)
      (some (embedCfg M [] vInv u (none, false) (Turing.haltList M [eOut.invFun b]))) := by
  have h1 := evals_copyInv1 hk eA invA M eIn eOut vInv [] u
  simp only [List.append_nil] at h1
  have h2 := evals_copyInv2 hk eA invA M eIn eOut (emptyM M) vInv.reverse [] u
  simp only [List.reverse_reverse, List.append_nil] at h2
  have h2' : EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv2)) (emptyM M) vInv.reverse [] u)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyCand1))
        (Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun)) [] vInv u)) := by
    simpa [emptyM] using h2
  have h3 := evals_copyCand1 hk eA invA M eIn eOut
    (Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun)) u [] vInv
  simp only [List.append_nil] at h3
  have h4 := evals_copyCand2 hk eA invA M eIn eOut
    (Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun)) u.reverse [] vInv
  simp only [List.reverse_reverse, List.append_nil] at h4
  have hS : Function.update (Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun)) M.k₀
      (u.map eIn.invFun ++ Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun) M.k₀) =
      (Turing.initList M ((u ++ vInv).map eIn.invFun)).stk := by
    funext k
    by_cases h : k = M.k₀
    · subst h
      simp [Function.update, Turing.initList, List.map_append]
    · simp [Function.update, Turing.initList, emptyM, h]
  have hcfg : mkCfg hk eA invA M eIn eOut (some (.inl M.main))
      (Function.update (Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun)) M.k₀
        (u.map eIn.invFun ++ Function.update (emptyM M) M.k₀ (vInv.map eIn.invFun) M.k₀))
      [] vInv u =
      embedCfg M [] vInv u (none, false) (Turing.initList M ((u ++ vInv).map eIn.invFun)) := by
    rw [hS]
    rfl
  rw [hcfg] at h4
  have h5 := evals_lift hk eA invA M eIn eOut [] vInv u
    (Turing.initList M ((u ++ vInv).map eIn.invFun))
    (Turing.haltList M [eOut.invFun b]) hM
  exact EvalsTo.trans _ _ _ _ h1
    (EvalsTo.trans _ _ _ _ h2'
      (EvalsTo.trans _ _ _ _ h3
        (EvalsTo.trans _ _ _ _ h4 h5)))

private lemma step_checkRes (u vInv : List A) (b : Bool) :
    (N hk eA invA M eIn eOut).step
      (embedCfg M [] vInv u (none, false) (Turing.haltList M [eOut.invFun b])) =
      some (mkCfg hk eA invA M eIn eOut
        (some (.inr (if b then .cleanInv else .incScan))) (emptyM M) [] vInv u) := by
  have hupd : Function.update (Turing.haltList M [eOut.invFun b]).stk M.k₁
      ((Turing.haltList M [eOut.invFun b]).stk M.k₁).tail = emptyM M := by
    funext k
    by_cases h : k = M.k₁
    · subst h
      simp [Function.update, Turing.haltList, emptyM]
    · simp [Function.update, Turing.haltList, emptyM, h]
  have hhead : ((Turing.haltList M [eOut.invFun b]).stk M.k₁).head? = some (eOut.invFun b) := by
    simp [Turing.haltList]
  have hstep : (N hk eA invA M eIn eOut).step
      (embedCfg M [] vInv u (none, false) (Turing.haltList M [eOut.invFun b])) =
      some (Turing.TM2.stepAux ((N hk eA invA M eIn eOut).m (.inr .checkRes))
        (M.initialState, (none, false)) (mkStk M (Turing.haltList M [eOut.invFun b]).stk [] vInv u)) :=
    rfl
  rw [hstep]
  simp only [N, buildTM, Turing.TM2.stepAux, mkStk]
  rw [hhead, update_mkStk_inl, hupd]
  simp only [Equiv.invFun_as_coe, Equiv.apply_symm_apply]
  cases b <;> rfl

private def evals_iter_false (u vInv : List A)
    (hM : Turing.TM2Outputs M ((u ++ vInv).map eIn.invFun) (some [eOut.invFun false])) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) [] vInv u)
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) [] vInv
        (nextWord hk eA u))) := by
  have h1 := evals_prepAndRun hk eA invA M eIn eOut u vInv false hM
  have h2 : EvalsTo (N hk eA invA M eIn eOut).step
      (embedCfg M [] vInv u (none, false) (Turing.haltList M [eOut.invFun false]))
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .incScan)) (emptyM M) [] vInv u)) := by
    apply evalsTo_single
    simpa using step_checkRes hk eA invA M eIn eOut u vInv false
  have h3 := evals_incScan hk eA invA M eIn eOut u [] vInv
  simp only [List.reverse_nil, List.nil_append] at h3
  exact EvalsTo.trans _ _ _ _ h1 (EvalsTo.trans _ _ _ _ h2 h3)

private def evals_iter_true (u vInv : List A)
    (hM : Turing.TM2Outputs M ((u ++ vInv).map eIn.invFun) (some [eOut.invFun true])) :
    EvalsTo (N hk eA invA M eIn eOut).step
      (mkCfg hk eA invA M eIn eOut (some (.inr .copyInv1)) (emptyM M) [] vInv u)
      (some (Turing.haltList (N hk eA invA M eIn eOut) u)) := by
  have h1 := evals_prepAndRun hk eA invA M eIn eOut u vInv true hM
  have h2 : EvalsTo (N hk eA invA M eIn eOut).step
      (embedCfg M [] vInv u (none, false) (Turing.haltList M [eOut.invFun true]))
      (some (mkCfg hk eA invA M eIn eOut (some (.inr .cleanInv)) (emptyM M) [] vInv u)) := by
    apply evalsTo_single
    simpa using step_checkRes hk eA invA M eIn eOut u vInv true
  have h3 := evals_cleanInv hk eA invA M eIn eOut vInv u
  exact EvalsTo.trans _ _ _ _ h1 (EvalsTo.trans _ _ _ _ h2 h3)

end Proofs

end Machine

end OMA.P_mo_255318_R1_H4

theorem OMA.solution : OMA.R_mo_255318_R1.H4 := by
  intro A G _ _ letter invA hflip test hcomp htest
  by_cases hne : Nonempty A
  · classical
    obtain ⟨testTM⟩ := hcomp
    have hk : 0 < Fintype.card A := Fintype.card_pos
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let enum := OMA.P_mo_255318_R1_H4.enumWord hk eA
    have htest_iff : ∀ u v : List A,
        test (u ++ v.reverse.map invA) = true ↔ (u.map letter).prod = (v.map letter).prod := by
      intro u v
      rw [htest, OMA.P_mo_255318_R1_H4.prod_append_reverse_flip letter invA hflip, mul_inv_eq_one]
    have hexists : ∀ w : List A, ∃ n, test (enum n ++ w.reverse.map invA) = true := by
      intro w
      refine ⟨OMA.P_mo_255318_R1_H4.valWord eA w, ?_⟩
      rw [htest_iff]
      change ((OMA.P_mo_255318_R1_H4.enumWord hk eA
        (OMA.P_mo_255318_R1_H4.valWord eA w)).map letter).prod = (w.map letter).prod
      rw [OMA.P_mo_255318_R1_H4.enumWord_valWord hk eA w]
    let normalize : List A → List A := fun w => enum (Nat.find (hexists w))
    refine ⟨normalize, ⟨?_⟩, ?_, ?_⟩
    · let M := testTM.tm
      let eIn := testTM.inputAlphabet
      let eOut := testTM.outputAlphabet
      refine
        { tm := OMA.P_mo_255318_R1_H4.buildTM hk eA invA M eIn eOut
          inputAlphabet := Equiv.refl A
          outputAlphabet := Equiv.refl A
          outputsFun := ?_ }
      intro w
      have hmap : ∀ l : List A, List.map (Equiv.refl A).invFun l = l := fun l => List.map_id l
      rw [id_eq, id_eq, hmap w, hmap (normalize w)]
      let vInv := w.reverse.map invA
      let n := Nat.find (hexists w)
      have hinit : Turing.initList (OMA.P_mo_255318_R1_H4.buildTM hk eA invA M eIn eOut) w =
          OMA.P_mo_255318_R1_H4.mkCfg hk eA invA M eIn eOut
            (some (.inr .initFlip)) (OMA.P_mo_255318_R1_H4.emptyM M) w [] [] := by
        simp only [Turing.initList, OMA.P_mo_255318_R1_H4.buildTM, OMA.P_mo_255318_R1_H4.mkCfg]
        congr 1
        funext k
        cases k with
        | inl k' => simp [OMA.P_mo_255318_R1_H4.mkStk, OMA.P_mo_255318_R1_H4.emptyM]
        | inr j =>
          cases j <;>
            simp [OMA.P_mo_255318_R1_H4.mkStk, OMA.P_mo_255318_R1_H4.mkAux]
      have hstart := OMA.P_mo_255318_R1_H4.evals_initFlip hk eA invA M eIn eOut w []
      simp only [List.append_nil] at hstart
      have hloop : ∀ m ≤ n, StateTransition.EvalsTo
          (OMA.P_mo_255318_R1_H4.buildTM hk eA invA M eIn eOut).step
          (OMA.P_mo_255318_R1_H4.mkCfg hk eA invA M eIn eOut
            (some (.inr .copyInv1)) (OMA.P_mo_255318_R1_H4.emptyM M) [] vInv (enum 0))
          (some (OMA.P_mo_255318_R1_H4.mkCfg hk eA invA M eIn eOut
            (some (.inr .copyInv1)) (OMA.P_mo_255318_R1_H4.emptyM M) [] vInv (enum m))) := by
        intro m hm
        induction m with
        | zero => exact StateTransition.EvalsTo.refl _ _
        | succ m ih =>
          have hlt : m < n := Nat.lt_of_succ_le hm
          have hfalse : test (enum m ++ vInv) = false := by
            cases hb : test (enum m ++ vInv)
            · rfl
            · exact absurd hb (Nat.find_min (hexists w) hlt)
          have hM : Turing.TM2Outputs M ((enum m ++ vInv).map eIn.invFun)
              (some [eOut.invFun false]) := by
            have := testTM.outputsFun (enum m ++ vInv)
            simpa [Computability.encodeBool, hfalse] using this
          have hstep := OMA.P_mo_255318_R1_H4.evals_iter_false hk eA invA M eIn eOut
            (enum m) vInv hM
          have hsucc : OMA.P_mo_255318_R1_H4.nextWord hk eA (enum m) = enum (m + 1) :=
            (OMA.P_mo_255318_R1_H4.enumWord_succ hk eA m).symm
          rw [hsucc] at hstep
          exact StateTransition.EvalsTo.trans _ _ _ _ (ih (Nat.le_of_lt hlt)) hstep
      have htrue : test (enum n ++ vInv) = true := Nat.find_spec (hexists w)
      have hMtrue : Turing.TM2Outputs M ((enum n ++ vInv).map eIn.invFun)
          (some [eOut.invFun true]) := by
        have := testTM.outputsFun (enum n ++ vInv)
        simpa [Computability.encodeBool, htrue] using this
      have hend := OMA.P_mo_255318_R1_H4.evals_iter_true hk eA invA M eIn eOut
        (enum n) vInv hMtrue
      change StateTransition.EvalsTo
        (OMA.P_mo_255318_R1_H4.buildTM hk eA invA M eIn eOut).step
        (Turing.initList (OMA.P_mo_255318_R1_H4.buildTM hk eA invA M eIn eOut) w)
        (some (Turing.haltList (OMA.P_mo_255318_R1_H4.buildTM hk eA invA M eIn eOut) (enum n)))
      rw [hinit]
      exact StateTransition.EvalsTo.trans _ _ _ _ hstart
        (StateTransition.EvalsTo.trans _ _ _ _ (hloop n (le_refl n)) hend)
    · intro w
      exact (htest_iff (normalize w) w).mp (Nat.find_spec (hexists w))
    · intro u v
      constructor
      · intro huv
        have hu := (htest_iff (normalize u) u).mp (Nat.find_spec (hexists u))
        have hv := (htest_iff (normalize v) v).mp (Nat.find_spec (hexists v))
        rw [← hu, ← hv, huv]
      · intro huv
        have hfind : Nat.find (hexists u) = Nat.find (hexists v) := by
          apply le_antisymm
          · apply Nat.find_min'
            rw [htest_iff, huv, ← htest_iff]
            exact Nat.find_spec (hexists v)
          · apply Nat.find_min'
            rw [htest_iff, ← huv, ← htest_iff]
            exact Nat.find_spec (hexists u)
        exact congrArg enum hfind
  · have hempty : ∀ w : List A, w = [] := by
      intro w
      cases w with
      | nil => rfl
      | cons a _ => exact absurd ⟨a⟩ hne
    refine ⟨id, ⟨Turing.idComputable id⟩, fun _ => rfl, ?_⟩
    intro u v
    rw [hempty u, hempty v]
    exact iff_of_true rfl rfl

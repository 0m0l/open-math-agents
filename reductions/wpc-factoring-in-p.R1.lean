import OMAStatements.S_wpc_factoring_in_p

import Mathlib

namespace OMA.R_wpc_factoring_in_p_R1
open OMA.S_wpc_factoring_in_p
namespace LocalBitstring
open Computability Turing
private class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool
namespace BitstringEncoding
variable {α β : Type*}
private def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a
private def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a
theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective
private instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)
private instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl
private def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l
private def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none
@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]
@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega
private def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)
private def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input
theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega
private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]
theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)
@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]
private instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp
private instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l
end BitstringEncoding
namespace ComplexityTheory
private def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)
private def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩
end ComplexityTheory
end LocalBitstring
namespace PolyTimeLib
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool
private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ
private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg
private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt
private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)
private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt
private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩
private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)
@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []
private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)
private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []
private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)
private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl
private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval
private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]
private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]
theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩
private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool
private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ
private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf
private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)
private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)
private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt
private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩
private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)
@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other
private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)
private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]
private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]
private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]
private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]
private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]
theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩
private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)
private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)
private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))
private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select
private abbrev singletonTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)
private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl
private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl
private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval
@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []
private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)
private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]
private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]
private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]
private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]
private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]
private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]
private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]
private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]
private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]
private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _
private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]
private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp
theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1
private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]
theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul
private def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring
private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]
private lemma encodeNat_pos_decomp {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = List.replicate (padicValNat 2 n) false ++ encodeNat (n.divMaxPow 2) ∧
      ∃ tail, encodeNat (n.divMaxPow 2) = true :: tail := by
  let v := padicValNat 2 n
  let u := n.divMaxPow 2
  have hfac : 2 ^ v * u = n := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hn hfac.symm
  have hodd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hn
  have hne : encodeNat u ≠ [] := encodeNat_ne_nil_of_pos hu0
  cases hEu : encodeNat u with
  | nil => exact absurd hEu hne
  | cons b tail =>
    have hb_val : b.toNat + 2 * ofBitsLE tail = u := by
      rw [← ofBitsLE, ← hEu, ofBitsLE_encodeNat]
    have hb_true : b = true := by
      cases b
      · exfalso; apply hodd; refine ⟨ofBitsLE tail, ?_⟩; simp at hb_val; omega
      · rfl
    subst hb_true
    have hulast : (true :: tail).getLast? = some true := by
      have h1 := (encodeNat_canonical u).resolve_left hne
      rwa [hEu] at h1
    refine ⟨?_, tail, rfl⟩
    apply encodeNat_eq_of_ofBitsLE
    · right
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hulast
    · rw [ofBitsLE_replicate_false_append, ofBitsLE, hb_val]
      exact hfac
private lemma encodeNat_divMaxPow2 (n : ℕ) :
    encodeNat (n.divMaxPow 2) = (encodeNat n).dropWhile (!·) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeNat_zero]
  · obtain ⟨hdec, tail, htail⟩ := encodeNat_pos_decomp hn
    rw [hdec, htail]
    induction (padicValNat 2 n) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.dropWhile]
      exact ih
private lemma encodeNat_ones (m : ℕ) : encodeNat (2 ^ m - 1) = List.replicate m true := by
  apply encodeNat_eq_of_ofBitsLE
  · cases m with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, getLast?_cons_nonempty _ (by simp)]
        exact ih
  · induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ofBitsLE, Bool.toNat_true, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair hAcc2 hAddA) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega
theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
private def unaryBlocks : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: true :: false :: unaryBlocks m
private lemma bitEncode_replicate_true (m : ℕ) :
    bitEncode (List.replicate m true) = unaryBlocks m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bitEncode_cons, ih]
    rfl
private abbrev unarySuccTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) .halt)))))
private abbrev mkUSCfg (l : Option Unit) (s0 s1 : List Bool) : unarySuccTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma unarySucc_eval (xs : List Bool) (k : ℕ) :
    (flip bind unarySuccTM.step)^[xs.length + 1] (some (mkUSCfg (some ()) xs (unaryBlocks k))) =
      some (mkUSCfg none [] (unaryBlocks (xs.length + 1 + k))) := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Nat.add_comm 1 k, unaryBlocks, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : unarySuccTM.step (mkUSCfg (some ()) (b :: xs) (unaryBlocks k)) =
        some (mkUSCfg (some ()) xs (unaryBlocks (k + 1))) := by
      change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, unaryBlocks, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : xs.length + 1 + (k + 1) = xs.length + 1 + 1 + k := by omega
    rw [heq]
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  refine ⟨{
    tm := unarySuccTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x => ?_
  }⟩
  let L := bitEncode x
  change TM2OutputsInTime unarySuccTM (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate (L.length + 1) true))))
    ((Polynomial.X + Polynomial.C 1).eval L.length)
  rw [bitEncode_replicate_true]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unarySuccTM L = mkUSCfg (some ()) L (unaryBlocks 0) := rfl
  have hhalt : mkUSCfg none [] (unaryBlocks (L.length + 1)) =
      haltList unarySuccTM (unaryBlocks (L.length + 1)) := by
    dsimp [haltList, mkUSCfg, unarySuccTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := unarySucc_eval L 0
  rw [Nat.add_zero, ← hinit, hhalt] at hp
  refine ⟨⟨L.length + 1, hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]
private abbrev pow2LenTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 => .push 1 (fun _ => true) (.goto (fun _ => 1))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none)
            (.pop 0 (fun _ _ => none)
              (.push 1 (fun _ => false) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkPow2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : pow2LenTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma pow2Len_p1 (us : List Bool) (k : ℕ) :
    (flip bind pow2LenTM.step)^[us.length + 1]
      (some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate k false ++ [true]))) =
      some (mkPow2Cfg none [] (List.replicate (us.length + k) false ++ [true])) := by
  induction us generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [pow2LenTM, bitEncode_nil, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
      true_and]
    funext i; fin_cases i <;> simp
  | cons b us ih =>
    have hstep : pow2LenTM.step
        (mkPow2Cfg (some 1) (bitEncode (b :: us)) (List.replicate k false ++ [true])) =
        some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate (k + 1) false ++ [true])) := by
      change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      have hcons : bitEncode (b :: us) = true :: b :: false :: bitEncode us := rfl
      rw [hcons]
      simp only [pow2LenTM, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, List.replicate_succ,
        List.cons_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : us.length + (k + 1) = us.length + 1 + k := by omega
    rw [heq]
theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  refine ⟨{
    tm := pow2LenTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun us => ?_
  }⟩
  let U := bitEncode us
  change TM2OutputsInTime pow2LenTM (List.map (Equiv.refl Bool).invFun U)
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (2 ^ us.length))))
    ((Polynomial.X + Polynomial.C 2).eval U.length)
  rw [encodeNat_two_pow]
  simp only [Equiv.refl, List.map_id]
  have hp0 : (flip bind pow2LenTM.step)^[1] (some (initList pow2LenTM U)) =
      some (mkPow2Cfg (some 1) U (List.replicate 0 false ++ [true])) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m (initList pow2LenTM U) = _
    simp [pow2LenTM, initList, TM2.step, TM2.stepAux]
    dsimp [mkPow2Cfg]; congr 1; congr 1; funext i; fin_cases i <;> simp
  have hp1 := pow2Len_p1 us 0
  have hhalt : mkPow2Cfg none [] (List.replicate us.length false ++ [true]) =
      haltList pow2LenTM (List.replicate us.length false ++ [true]) := by
    dsimp [haltList, mkPow2Cfg, pow2LenTM]; congr 1; funext i; fin_cases i <;> rfl
  simp only [add_zero] at hp1
  rw [hhalt] at hp1
  let eAll := EvalsTo.trans pow2LenTM.step _ _ _ ⟨1, hp0⟩ ⟨us.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen : us.length ≤ U.length := list_length_le_bitEncode_length us
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private lemma replicate_flatMap_replicate (a b : ℕ) :
    (List.replicate a true).flatMap (fun _ => List.replicate b true) =
      List.replicate (a * b) true := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul,
      Nat.add_comm]
theorem isPolyTime_unaryPowSucc {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true) := by
  induction d with
  | zero =>
    simpa only [zero_add, pow_one] using (isPolyTime_unaryBitLenSucc (α := α))
  | succ d ih =>
    have hBase : IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) :=
      isPolyTime_unaryBitLenSucc
    have hMul := isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair ih hBase) isPolyTime_distribRight)
      (isPolyTime_flatMap isPolyTime_fst)
    have heq : (fun x : α =>
        ((List.replicate ((bitEncode x).length + 1) true).map (fun b =>
          (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true, b))).flatMap Prod.fst) =
        (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 2)) true) := by
      funext x
      rw [List.flatMap_map, replicate_flatMap_replicate]
      congr 1; ring
    exact heq ▸ hMul
theorem isPolyTime_pow2BitLenPow {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
  have h1 := isPolyTime_comp (isPolyTime_unaryPowSucc (α := α) d) isPolyTime_pow2Len
  have heq : (fun x : α =>
      2 ^ (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true).length) =
      (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
    funext x; rw [List.length_replicate]
  exact heq ▸ h1
private def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k
private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega
private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith
theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp
theorem tm2CompPoly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Bool := ea x
    let Y : List Bool := eb (f x)
    let Z : List Bool := ec (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩
end PolyTimeLib
namespace PolyTimeRatLib
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators
open PolyTimeLib
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    isPolyTime_comp h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3
theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).flatMap h) :=
    isPolyTime_comp h2 (isPolyTime_flatMap hh)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap h) =
      (fun x => (f x).flatMap fun b => h (x, b)) := by
    funext x; simp [List.flatMap_map]
  exact heq ▸ h3
theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leNat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega
private def subStep (ab : ℕ × ℕ) (r p : ℕ) : ℕ :=
  if decide (ab.2 + (r + p) ≤ ab.1) then r + p else r
private lemma foldl_subStep_le (ab : ℕ × ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ ab.1) :
    xs.foldl (subStep ab) r ≤ ab.1 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [subStep]
    by_cases h : ab.2 + (r + p) ≤ ab.1 <;> simp [h, hr]; omega
private lemma foldl_subStep_gt (ab : ℕ × ℕ) (xs : List ℕ) (hgt : ab.1 < ab.2) :
    xs.foldl (subStep ab) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons, subStep]
    have hnot : ¬ (ab.2 + (0 + p) ≤ ab.1) := by omega
    simp only [Nat.zero_add]
    have hnot' : ¬ (ab.2 + p ≤ ab.1) := by omega
    simp [hnot', ih]
private lemma foldl_subStep_le_spec (ab : ℕ × ℕ) (hle : ab.2 ≤ ab.1) (k r : ℕ)
    (hlo : r ≤ ab.1 - ab.2) (hhi : ab.1 - ab.2 < r + 2 ^ k) :
    (revPows k).foldl (subStep ab) r = ab.1 - ab.2 := by
  induction k generalizing r with
  | zero =>
    simp only [revPows, List.foldl_nil]
    omega
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    dsimp only [subStep]
    by_cases h : ab.2 + (r + 2 ^ k) ≤ ab.1
    · simp only [h, decide_true, ↓reduceIte]
      apply ih (r + 2 ^ k) (by omega)
      rw [Nat.pow_succ] at hhi
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih r hlo (by omega)
theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hCand : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 + (q.1.2 + q.2) ≤ q.1.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) hCand)
          isPolyTime_addNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst))
      isPolyTime_leNat
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => subStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hCond hCand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (subStep p.1) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => subStep ab b g) 0 = done.foldl (subStep ab) 0 := rfl
    rw [hfold_eq]
    have hle : done.foldl (subStep ab) 0 ≤ ab.1 := foldl_subStep_le ab done 0 (Nat.zero_le _)
    have hlen1 : (bitEncode (done.foldl (subStep ab) 0)).length ≤ (encodeNat ab.1).length := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_mono hle
    have hlen2 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
    have hlen3 : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (subStep ab) 0) =
      (fun ab : ℕ × ℕ => ab.1 - ab.2) := by
    funext ⟨a, b⟩
    by_cases h : b ≤ a
    · apply foldl_subStep_le_spec (a, b) h _ 0 (Nat.zero_le _)
      rw [zero_add]
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_le_of_lt (Nat.sub_le a b) hlt
    · have hgt : a < b := Nat.lt_of_not_ge h
      rw [foldl_subStep_gt (a, b) _ hgt, Nat.sub_eq_zero_of_le (le_of_lt hgt)]
  exact heq ▸ hComp
private def divModStep (b : ℕ) (qr : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if decide (b = 0) then qr else
    if decide (p * b ≤ qr.2) then (qr.1 + p, qr.2 - p * b) else qr
private lemma divModStep_zero (qr : ℕ × ℕ) (p : ℕ) : divModStep 0 qr p = qr := rfl
private lemma divModStep_pos {b : ℕ} (hb : b ≠ 0) (qr : ℕ × ℕ) (p : ℕ) :
    divModStep b qr p = if p * b ≤ qr.2 then (qr.1 + p, qr.2 - p * b) else qr := by
  simp [divModStep, hb]
private lemma foldl_divModStep_inv (a b : ℕ) (xs : List ℕ) (q r : ℕ)
    (hinv : b = 0 ∧ q = 0 ∧ r = a ∨ 0 < b ∧ q * b + r = a) :
    let res := xs.foldl (divModStep b) (q, r)
    b = 0 ∧ res.1 = 0 ∧ res.2 = a ∨ 0 < b ∧ res.1 * b + res.2 = a := by
  induction xs generalizing q r with
  | nil => exact hinv
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hb, heq⟩
    · rw [divModStep_zero]
      exact ih 0 r (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hbnz : b ≠ 0 := Nat.ne_of_gt hb
      rw [divModStep_pos hbnz]
      by_cases hle : p * b ≤ r
      · rw [if_pos hle]
        exact ih (q + p) (r - p * b) (Or.inr ⟨hb, by rw [Nat.add_mul]; omega⟩)
      · rw [if_neg hle]
        exact ih q r (Or.inr ⟨hb, heq⟩)
private lemma foldl_divModStep_spec (a b : ℕ) (hb : 0 < b) (k q r : ℕ)
    (heq : q * b + r = a) (hrem : r < 2 ^ k * b) :
    (revPows k).foldl (divModStep b) (q, r) = (a / b, a % b) := by
  induction k generalizing q r with
  | zero =>
    simp only [revPows, List.foldl_nil, Nat.pow_zero, one_mul] at hrem ⊢
    have hdiv : q = a / b ∧ r = a % b := by
      have h1 : a / b = q := by
        rw [← heq, mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
      have h2 : a % b = r := by
        rw [← heq, mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      exact ⟨h1.symm, h2.symm⟩
    exact Prod.ext hdiv.1 hdiv.2
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    have hbnz : b ≠ 0 := Nat.ne_of_gt hb
    by_cases hle : 2 ^ k * b ≤ r
    · have hstep : divModStep b (q, r) (2 ^ k) = (q + 2 ^ k, r - 2 ^ k * b) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      apply ih (q + 2 ^ k) (r - 2 ^ k * b)
      · rw [Nat.add_mul]; omega
      · have h2 : 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b := by rw [Nat.pow_succ]; ring
        rw [h2] at hrem
        omega
    · have hstep : divModStep b (q, r) (2 ^ k) = (q, r) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      exact ih q r heq (Nat.lt_of_not_ge hle)
theorem isPolyTime_divModNat : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hPb : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_snd
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_mulNat
  have hNewQ : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd)
      isPolyTime_addNat
  have hNewR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2 - q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        hPb)
      isPolyTime_subNat
  have hCondLe : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 * q.1.1.2 ≤ q.1.2.2)) :=
    isPolyTime_comp
      (isPolyTime_pair hPb
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_leNat
  have hCondB0 : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.1.1.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hQR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hInner : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (q.2 * q.1.1.2 ≤ q.1.2.2) then (q.1.2.1 + q.2, q.1.2.2 - q.2 * q.1.1.2) else q.1.2) :=
    isPolyTime_ite hCondLe (isPolyTime_pair hNewQ hNewR) hQR
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => divModStep q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCondB0 hQR hInner
  have hInit : IsPolyTime (fun ab : ℕ × ℕ => (0, ab.1)) :=
    isPolyTime_pair (isPolyTime_const 0) isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (divModStep p.1.2) (0, p.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => divModStep ab.2 b g) (0, ab.1) =
        done.foldl (divModStep ab.2) (0, ab.1) := rfl
    rw [hfold_eq]
    have hinit_inv : ab.2 = 0 ∧ 0 = 0 ∧ ab.1 = ab.1 ∨ 0 < ab.2 ∧ 0 * ab.2 + ab.1 = ab.1 := by
      rcases Nat.eq_zero_or_pos ab.2 with h0 | hb
      · exact Or.inl ⟨h0, rfl, rfl⟩
      · exact Or.inr ⟨hb, by ring⟩
    have hinv := foldl_divModStep_inv ab.1 ab.2 done 0 ab.1 hinit_inv
    have hq_le : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤ ab.1 := by
      rcases hinv with ⟨_, hq, _⟩ | ⟨hb, heq⟩
      · omega
      · have h1 : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤
            (done.foldl (divModStep ab.2) (0, ab.1)).1 * ab.2 := Nat.le_mul_of_pos_right _ hb
        omega
    have hr_le : (done.foldl (divModStep ab.2) (0, ab.1)).2 ≤ ab.1 := by
      rcases hinv with ⟨_, _, hr⟩ | ⟨_, heq⟩ <;> omega
    have hlen_a : (encodeNat ab.1).length ≤ N := by
      have h1 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
        rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
      have h2 : (bitEncode ab).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      omega
    have hq_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).1).length ≤ N :=
      le_trans (encodeNat_length_mono hq_le) hlen_a
    have hr_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).2).length ≤ N :=
      le_trans (encodeNat_length_mono hr_le) hlen_a
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (divModStep ab.2) (0, ab.1)) =
      (fun ab : ℕ × ℕ => (ab.1 / ab.2, ab.1 % ab.2)) := by
    funext ⟨a, b⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hinv := foldl_divModStep_inv a 0 (revPows (encodeNat a).length) 0 a (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases hinv with ⟨_, h1, h2⟩ | ⟨hc, _⟩
      · simp [Prod.ext_iff, h1, h2]
      · omega
    · apply foldl_divModStep_spec a b hb _ 0 a (by ring)
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hb)
  exact heq ▸ hComp
theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_fst
theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_snd
private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl
private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    isPolyTime_comp
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := isPolyTime_pair hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp
end PolyTimeRatLib
namespace RawBridge
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition
open PolyTimeLib
lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_listBool_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl
lemma bitEncode_listBool_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, bitEncode_listBool_cons, ih]
lemma bitEncode_listBool_len (xs : List Bool) :
    (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [bitEncode_listBool_cons, List.length_cons, ih]; omega
private abbrev wrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch Option.isSome
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto fun _ => 0)))
          (.load (fun _ => none) (.goto fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch Option.isSome
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto fun _ => 1)))))
          (.load (fun _ => none) .halt))
private abbrev mkWrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : wrapTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma wrap_p0 (xs acc : List Bool) :
    (flip bind wrapTM.step)^[xs.length + 1] (some (mkWrapCfg (some 0) xs acc)) =
      some (mkWrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc) =
        some (mkWrapCfg (some 0) xs (b :: acc)) := by
      change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[xs.length + 1] (wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma wrap_p1 (zs acc : List Bool) :
    (flip bind wrapTM.step)^[zs.length + 1] (some (mkWrapCfg (some 1) acc zs)) =
      some (mkWrapCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, bitEncode_listBool_nil,
      List.nil_append]
    change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 1) acc (b :: zs)) =
        some (mkWrapCfg (some 1) (true :: b :: false :: acc) zs) := by
      change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[zs.length + 1] (wrapTM.step (mkWrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc), List.reverse_cons, bitEncode_listBool_append,
      List.append_assoc]
    rfl
theorem wrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool → List Bool) id) := by
  refine ⟨{
    tm := wrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime wrapTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode xs)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList wrapTM xs = mkWrapCfg (some 0) xs [] := by
    dsimp [initList, mkWrapCfg, wrapTM]
  have hhalt : mkWrapCfg none (bitEncode xs) [] = haltList wrapTM (bitEncode xs) := by
    dsimp [haltList, mkWrapCfg, wrapTM]
  have hp0 := wrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := wrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans wrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev unwrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool × Option Bool
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o1 => (o1, v.2))
        (.pop 0 (fun v o2 => (v.1, o2))
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.1.isSome)
              (.push 1 (fun v => v.2.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => 0)))
              (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => 1)))
          (.load (fun _ => (none, none)) .halt))
private abbrev mkUnwrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : unwrapTM.Cfg :=
  ⟨l, (none, none), fun i => if i = 0 then s0 else s1⟩
private lemma unwrap_p0 (xs acc : List Bool) :
    (flip bind unwrapTM.step)^[xs.length + 1] (some (mkUnwrapCfg (some 0) (bitEncode xs) acc)) =
      some (mkUnwrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_listBool_nil]
    change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc) =
        some (mkUnwrapCfg (some 0) (bitEncode xs) (b :: acc)) := by
      rw [bitEncode_listBool_cons]
      change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[xs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma unwrap_p1 (zs acc : List Bool) :
    (flip bind unwrapTM.step)^[zs.length + 1] (some (mkUnwrapCfg (some 1) acc zs)) =
      some (mkUnwrapCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs)) =
        some (mkUnwrapCfg (some 1) (b :: acc) zs) := by
      change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[zs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
theorem unwrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (id : List Bool → List Bool) id) := by
  refine ⟨{
    tm := unwrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime unwrapTM (List.map (Equiv.refl Bool).invFun (bitEncode xs))
    (some (List.map (Equiv.refl Bool).invFun xs))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode xs).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unwrapTM (bitEncode xs) = mkUnwrapCfg (some 0) (bitEncode xs) [] := by
    dsimp [initList, mkUnwrapCfg, unwrapTM]
  have hhalt : mkUnwrapCfg none xs [] = haltList unwrapTM xs := by
    dsimp [haltList, mkUnwrapCfg, unwrapTM]
  have hp0 := unwrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := unwrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans unwrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen := bitEncode_listBool_len xs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
theorem isPolyTime_of_raw {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) : IsPolyTime f := by
  have h1 := tm2CompPoly unwrapTM_poly hf
  have h2 := tm2CompPoly h1 wrapTM_poly
  exact h2
theorem raw_of_isPolyTime {f : List Bool → List Bool}
    (hf : IsPolyTime f) : Nonempty (TM2ComputableInPolyTime id id f) := by
  have h1 := tm2CompPoly wrapTM_poly hf
  have h2 := tm2CompPoly h1 unwrapTM_poly
  exact h2
end RawBridge
namespace PolytimeMachines
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib RawBridge
open Computability Turing StateTransition
private lemma posNum_cast_pos (p : PosNum) : 0 < (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 q ih => change (0:ℕ) < (q:ℕ) + (q:ℕ); omega
  | bit1 q ih => change (0:ℕ) < (q:ℕ) + (q:ℕ) + 1; omega
private lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = (p : ℕ).bits := by
  induction p with
  | one =>
    have h1 : (PosNum.one : ℕ) = 1 := rfl
    rw [h1, Nat.one_bits]
    rfl
  | bit0 q ih =>
    have h0 : (PosNum.bit0 q : ℕ) = 2 * (q : ℕ) := by
      change (q : ℕ) + (q : ℕ) = 2 * (q : ℕ); omega
    have hq : (q : ℕ) ≠ 0 := by
      have h := posNum_cast_pos q; omega
    show false :: encodePosNum q = (PosNum.bit0 q : ℕ).bits
    rw [h0, Nat.bit0_bits q hq, ih]
  | bit1 q ih =>
    have h0 : (PosNum.bit1 q : ℕ) = 2 * (q : ℕ) + 1 := by
      change (q : ℕ) + (q : ℕ) + 1 = 2 * (q : ℕ) + 1; omega
    show true :: encodePosNum q = (PosNum.bit1 q : ℕ).bits
    rw [h0, Nat.bit1_bits, ih]
private lemma encodeNum_eq_bits (v : Num) : encodeNum v = (v : ℕ).bits := by
  cases v with
  | zero => have h0 : (Num.zero : ℕ) = 0 := rfl; rw [h0, Nat.zero_bits]; rfl
  | pos p => exact encodePosNum_eq_bits p
theorem encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  have h := encodeNum_eq_bits (n : Num)
  rw [Num.to_of_nat n] at h
  exact h
theorem digits_map_eq_encodeNat (m : ℕ) :
    (Nat.digits 2 m).map (fun d => d == 1) = encodeNat m := by
  rw [Nat.digits_two_eq_bits, List.map_map]
  show m.bits.map (fun x => (fun d => d == 1) (cond x 1 0)) = encodeNat m
  have hid : (fun x => (fun d => d == 1) (cond x 1 0)) = id := by
    funext x; cases x <;> rfl
  rw [hid, List.map_id, ← encodeNat_eq_bits]
private def valBE (x : List Bool) : ℕ :=
  x.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0
lemma valBE_foldl_lt (l : List Bool) (acc : ℕ) :
    l.foldl (fun (a : ℕ) (b : Bool) => 2 * a + (if b then (1 : ℕ) else 0)) acc <
      2 ^ l.length * (acc + 1) := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.pow_zero]; omega
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hle : (2 * acc + (if b then (1 : ℕ) else 0)) + 1 ≤ 2 * (acc + 1) := by
      cases b with
      | false => exact show 2 * acc + 0 + 1 ≤ 2 * (acc + 1) by omega
      | true => exact show 2 * acc + 1 + 1 ≤ 2 * (acc + 1) by omega
    have h := ih (2 * acc + (if b then (1 : ℕ) else 0))
    have h1 := Nat.mul_le_mul_left (2 ^ l.length) hle
    have h2 : 2 ^ l.length * (2 * (acc + 1)) = 2 ^ (l.length + 1) * (acc + 1) := by
      rw [Nat.pow_succ]; ring
    omega
lemma valBE_lt_two_pow (x : List Bool) : valBE x < 2 ^ x.length := by
  have h := valBE_foldl_lt x 0
  simpa [valBE] using h
private def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)
private def gcdStepD (p : ℕ × ℕ) : ℕ × ℕ :=
  if decide (p.2 = 0) then p else (p.2, p.1 % p.2)
lemma gcdStep_eq_gcdStepD (p : ℕ × ℕ) : gcdStep p = gcdStepD p := by
  rcases Nat.eq_zero_or_pos p.2 with h0 | hb
  · simp [gcdStep, gcdStepD, h0]
  · simp [gcdStep, gcdStepD, Nat.ne_of_gt hb]
lemma gcdStep_fixed (a : ℕ) : gcdStep (a, 0) = (a, 0) := by
  simp [gcdStep]
lemma gcdStep_iter_fixed (a k : ℕ) : gcdStep^[k] (a, 0) = (a, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, gcdStep_fixed]; exact ih
private lemma encodeNat_length_le_max (a b : ℕ) :
    (encodeNat (max a b)).length ≤ (encodeNat a).length + (encodeNat b).length + 1 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have h1 := encodeNat_length_mono h
    omega
  · rw [max_eq_left h]
    have h1 := encodeNat_length_mono h
    omega
theorem isPolyTime_valBE : IsPolyTime (valBE : List Bool → ℕ) := by
  have hInit : IsPolyTime (fun _ : Bool => (0 : ℕ)) := isPolyTime_const 0
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × Bool =>
      2 * q.1.2 + (if q.2 then (1 : ℕ) else 0)) := by
    have hA : IsPolyTime (fun q : (Bool × ℕ) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hMul : IsPolyTime (fun q : (Bool × ℕ) × Bool => 2 * q.1.2) :=
      isPolyTime_comp (f := fun q : (Bool × ℕ) × Bool => (2, q.1.2))
        (g := fun p : ℕ × ℕ => p.1 * p.2)
        (isPolyTime_pair (isPolyTime_const 2) hA) isPolyTime_mulNat
    have hBit : IsPolyTime (fun q : (Bool × ℕ) × Bool => if q.2 then (1 : ℕ) else 0) :=
      isPolyTime_ite isPolyTime_snd (isPolyTime_const 1) (isPolyTime_const 0)
    exact isPolyTime_comp (f := fun q : (Bool × ℕ) × Bool =>
        (2 * q.1.2, if q.2 then (1 : ℕ) else 0))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair hMul hBit) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    have hlt0 := valBE_foldl_lt done 0
    simp only [Nat.zero_add, Nat.mul_one] at hlt0
    have hlen : (encodeNat (done.foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0)).length
        ≤ done.length := encodeNat_length_le_of_lt_two_pow _ _ hlt0
    have hT : (bitEncode (a, done ++ rem)).length
        = 2 * 1 + 1 + 3 * (done.length + rem.length) := by
      simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_bool,
        List.length_cons, List.length_nil, bitEncode_listBool_len]
    show (bitEncode (done.foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0)).length ≤
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1).eval
        (bitEncode (a, done ++ rem)).length
    rw [bitEncode_nat_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun xs : List Bool => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun xs : List Bool =>
      (xs.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0)) = valBE := by
    funext xs; rfl
  exact heq ▸ hComp
theorem isPolyTime_gcdStepD : IsPolyTime (gcdStepD : ℕ × ℕ → ℕ × ℕ) := by
  have hCond : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd (isPolyTime_const 0)) isPolyTime_eqNat
  exact isPolyTime_ite hCond isPolyTime_id
    (isPolyTime_pair isPolyTime_snd
      (isPolyTime_comp (isPolyTime_pair isPolyTime_fst isPolyTime_snd) isPolyTime_modNat))
theorem isPolyTime_gcdStep : IsPolyTime (gcdStep : ℕ × ℕ → ℕ × ℕ) :=
  isPolyTime_of_bitEncode_eq_cod isPolyTime_gcdStepD
    (fun p => congrArg bitEncode (gcdStep_eq_gcdStepD p))
private lemma gcdStep_gcd (p : ℕ × ℕ) : Nat.gcd (gcdStep p).1 (gcdStep p).2 = Nat.gcd p.1 p.2 := by
  rcases Nat.eq_zero_or_pos p.2 with h0 | hb
  · simp [gcdStep, h0]
  · have hs : gcdStep p = (p.2, p.1 % p.2) := by simp [gcdStep, Nat.ne_of_gt hb]
    rw [hs]
    have hgc : Nat.gcd p.1 p.2 = Nat.gcd p.2 (p.1 % p.2) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgc]
private lemma gcd_iter_gcd (k m N : ℕ) : Nat.gcd (gcdStep^[k] (m, N)).1 (gcdStep^[k] (m, N)).2
    = Nat.gcd m N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', gcdStep_gcd (gcdStep^[k] (m, N))]
    exact ih
private lemma foldl_cons_append (l : List Bool) (acc : List Bool) :
    l.foldl (fun (acc : List Bool) (b : Bool) => b :: acc) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem isPolyTime_reverse : IsPolyTime (fun l : List Bool => l.reverse) := by
  have hInit : IsPolyTime (fun _ : Bool => ([] : List Bool)) := isPolyTime_const []
  have hStep : IsPolyTime (fun q : (Bool × List Bool) × Bool => q.2 :: q.1.2) := by
    have h1 : IsPolyTime (fun q : (Bool × List Bool) × Bool => [q.2]) :=
      isPolyTime_comp isPolyTime_snd isPolyTime_singleton
    have h2 : IsPolyTime (fun q : (Bool × List Bool) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    exact isPolyTime_comp (f := fun q : (Bool × List Bool) × Bool => ([q.2], q.1.2))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair h1 h2) isPolyTime_append
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun (acc : List Bool) (b : Bool) => b :: acc) []) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    have hlen : (bitEncode (done.foldl
        (fun (acc : List Bool) (b : Bool) => b :: acc) [])).length = 3 * done.length := by
      rw [foldl_cons_append, bitEncode_listBool_len, List.length_append, List.length_nil,
        List.length_reverse, Nat.add_zero]
    have hT : (bitEncode (a, done ++ rem)).length
        = 2 * 1 + 1 + 3 * (done.length + rem.length) := by
      simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_bool,
        List.length_cons, List.length_nil, bitEncode_listBool_len]
    show (bitEncode (done.foldl
        (fun (acc : List Bool) (b : Bool) => b :: acc) [])).length ≤
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 1).eval
        (bitEncode (a, done ++ rem)).length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun l : List Bool => (false, l)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun l : List Bool =>
      l.foldl (fun (acc : List Bool) (b : Bool) => b :: acc) []) =
      (fun l : List Bool => l.reverse) := by
    funext l; exact (foldl_cons_append l []).trans (List.append_nil _)
  exact heq ▸ hComp
theorem isPolyTime_encNat : IsPolyTime (fun n : ℕ => (Computability.encodeNat n : List Bool)) := by
  have h1 := isPolyTime_bitsMSB
  have h2 := isPolyTime_comp (f := fun n : ℕ => (Computability.encodeNat n).reverse)
    (g := fun l : List Bool => l.reverse) h1 isPolyTime_reverse
  have heq : (fun n : ℕ => (encodeNat n).reverse.reverse) =
      (fun n : ℕ => (Computability.encodeNat n : List Bool)) := by
    funext n; rw [List.reverse_reverse]
  exact heq ▸ h2
private lemma delimit_flatMap (l : List Bool) :
    (l.flatMap fun b => [true, b]) ++ [false] = delimit l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.append_assoc, ih]
    rfl
theorem isPolyTime_delimit : IsPolyTime (delimit : List Bool → List Bool) := by
  have hh : IsPolyTime (fun q : List Bool × Bool => [true] ++ [q.2]) :=
    isPolyTime_comp (f := fun q : List Bool × Bool => ([true], [q.2]))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair (isPolyTime_const [true])
        (isPolyTime_comp (f := fun q : List Bool × Bool => q.2)
          (g := fun b : Bool => [b]) isPolyTime_snd isPolyTime_singleton))
      isPolyTime_append
  have hFM : IsPolyTime (fun l : List Bool => l.flatMap fun b => [true, b]) :=
    isPolyTime_flatMapCtx isPolyTime_id hh
  have hFull : IsPolyTime (fun l : List Bool => (l.flatMap fun b => [true, b]) ++ [false]) :=
    isPolyTime_comp (f := fun l : List Bool => (l.flatMap fun b => [true, b], [false]))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair hFM (isPolyTime_const [false])) isPolyTime_append
  have heq : (fun l : List Bool => (l.flatMap fun b => [true, b]) ++ [false]) = delimit := by
    funext l; exact delimit_flatMap l
  exact heq ▸ hFull
end PolytimeMachines
namespace BitValLemmas
open PolytimeMachines
private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 2 ^ t.length else 0) + bitsVal t
theorem bitsVal_cons (b : Bool) (t : List Bool) :
    bitsVal (b :: t) = (if b then 2 ^ t.length else 0) + bitsVal t := rfl
theorem foldl_bitsVal (l : List Bool) (acc : ℕ) :
    l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) acc
      = acc * 2 ^ l.length + bitsVal l := by
  induction l generalizing acc with
  | nil => simp [bitsVal]
  | cons b l ih =>
    rw [List.foldl_cons, ih, bitsVal_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> ring
theorem valBE_eq (l : List Bool) : valBE l = bitsVal l := by
  unfold valBE
  rw [foldl_bitsVal, Nat.zero_mul, Nat.zero_add]
theorem bitsVal_append (l1 l2 : List Bool) :
    bitsVal (l1 ++ l2) = bitsVal l1 * 2 ^ l2.length + bitsVal l2 := by
  induction l1 with
  | nil => simp [bitsVal]
  | cons b l1 ih =>
    rw [List.cons_append]
    show (if b then 2 ^ (l1 ++ l2).length else 0) + bitsVal (l1 ++ l2) =
      ((if b then 2 ^ l1.length else 0) + bitsVal l1) * 2 ^ l2.length + bitsVal l2
    have hlen : (l1 ++ l2).length = l1.length + l2.length := by simp
    have hpow : 2 ^ (l1 ++ l2).length = 2 ^ l1.length * 2 ^ l2.length := by
      rw [hlen, Nat.pow_add]
    rw [hpow, ih]
    cases b <;> simp <;> ring
theorem valBE_append_left (l1 l2 : List Bool) :
    valBE (l1 ++ l2) = valBE l1 * 2 ^ l2.length + valBE l2 := by
  simp only [valBE_eq]
  exact bitsVal_append l1 l2
theorem bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bitsVal_cons]
    split
    · next h => simp at h
    · rw [Nat.zero_add]
      exact ih
theorem valBE_replicate_false (k : ℕ) : valBE (List.replicate k false) = 0 := by
  rw [valBE_eq]; exact bitsVal_replicate_false k
theorem bits_length_le : ∀ (n m : ℕ), m < 2 ^ n → m.bits.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.zero_bits, List.length_nil]
  | succ n ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, Nat.zero_bits, List.length_nil]
      omega
    · rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
      · have hk : m / 2 ≠ 0 := by
          by_contra hc; omega
        have hm2 : m = 2 * (m / 2) := by omega
        have hlt : m / 2 < 2 ^ n := by
          rw [Nat.pow_succ] at hm; omega
        rw [hm2, Nat.bit0_bits _ hk, List.length_cons]
        exact Nat.succ_le_succ (ih _ hlt)
      · have hm2 : m = 2 * (m / 2) + 1 := by omega
        have hlt : m / 2 < 2 ^ n := by
          rw [Nat.pow_succ] at hm; omega
        rw [hm2, Nat.bit1_bits, List.length_cons]
        exact Nat.succ_le_succ (ih _ hlt)
theorem valBE_bits_reverse (u : ℕ) : valBE (u.bits.reverse) = u := by
  rw [valBE_eq]
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0, Nat.zero_bits, List.reverse_nil]; rfl
    · rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with hmod | hmod
      · have hk : u / 2 ≠ 0 := by by_contra hc; omega
        have hm2 : u = 2 * (u / 2) := by omega
        have hlt : u / 2 < u := Nat.div_lt_self hpos (by omega)
        rw [hm2, Nat.bit0_bits _ hk, List.reverse_cons, bitsVal_append, ih _ hlt]
        have hz : bitsVal [false] = 0 := rfl
        have h2 : (2 : ℕ) ^ ([false] : List Bool).length = 2 := rfl
        rw [hz, h2]
        omega
      · have hm2 : u = 2 * (u / 2) + 1 := by omega
        have hlt : u / 2 < u := Nat.div_lt_self hpos (by omega)
        rw [hm2, Nat.bit1_bits, List.reverse_cons, bitsVal_append, ih _ hlt]
        have ho : bitsVal [true] = 1 := rfl
        have h2 : (2 : ℕ) ^ ([true] : List Bool).length = 2 := rfl
        rw [ho, h2]
        omega
theorem exists_bits_valBE {d : ℕ} (u : ℕ) (hu : u < 2 ^ d) :
    ∃ l : List Bool, l.length = d ∧ valBE l = u := by
  have hlen : u.bits.length ≤ d := bits_length_le d u hu
  refine ⟨List.replicate (d - u.bits.length) false ++ u.bits.reverse, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_reverse]
    omega
  · rw [valBE_append_left, valBE_replicate_false, Nat.zero_mul, Nat.zero_add]
    exact valBE_bits_reverse u
end BitValLemmas
namespace PolyTimeGen
open Computability Turing StateTransition BigOperators
local instance instKFinG (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFinG (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFinG (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀FinG (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private structure CompDataG (Γ : Type) [Fintype Γ] where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Γ
  inG : tmG.Γ tmG.k₀ ≃ Γ
  dflt : Γ
private abbrev CompDataG.CK {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompDataG.CΛ {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompDataG.Cσ {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : Type := Option Γ × C.tmF.σ × C.tmG.σ
private abbrev CompDataG.cΓ {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : C.CK → Type
  | Sum.inl _ => Γ
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg
private def CompDataG.liftF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def CompDataG.liftG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt
private def CompDataG.cStmt {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD C.dflt)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD C.dflt))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)
private abbrev CompDataG.cTM {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt
private abbrev CompDataG.mkCfg {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩
private abbrev CompDataG.initVar {Γ : Type} [Fintype Γ] (C : CompDataG Γ) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)
@[simp]
private def CompDataG.mergeF {Γ : Type} [Fintype Γ] (C : CompDataG Γ)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []
private def CompDataG.embedF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (next : C.CΛ) (v1 : Option Γ) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)
private lemma compG_stepAux_liftF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (next : C.CΛ) (v1 : Option Γ) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompDataG.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompDataG.liftF, TM2.stepAux, CompDataG.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompDataG.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompDataG.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompDataG.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma compG_sim_tmF {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, PolyTimeLib.flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [PolyTimeLib.iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (compG_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
@[simp]
private def CompDataG.mergeG {Γ : Type} [Fintype Γ] (C : CompDataG Γ)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []
private def CompDataG.embedG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)
private lemma compG_stepAux_liftG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompDataG.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompDataG.liftG, TM2.stepAux, CompDataG.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompDataG.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompDataG.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompDataG.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl
private lemma compG_sim_tmG {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (v1 : Option Γ) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, PolyTimeLib.flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [PolyTimeLib.iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (compG_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval
private lemma compG_phase0 {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (ws : List Γ)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, PolyTimeLib.flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompDataG.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompDataG.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, PolyTimeLib.flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]
private lemma compG_phase1 {Γ : Type} [Fintype Γ] (C : CompDataG Γ) (zs : List Γ)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, PolyTimeLib.flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompDataG.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompDataG.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, PolyTimeLib.flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]
private noncomputable def midBound {α β Γα Γ : Type} {ea : α → List Γα} {eb : β → List Γ} {f : α → β}
    (Mf : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Mf.time * Polynomial.C (PolyTimeLib.maxPushes Mf.tm)
private noncomputable def compPolyTime {α β γ Γα Γ Γγ : Type} {ea : α → List Γα} {eb : β → List Γ}
    {ec : γ → List Γγ} {f : α → β} {g : β → γ}
    (Mf : TM2ComputableInPolyTime ea eb f) (Mg : TM2ComputableInPolyTime eb ec g) :
    Polynomial ℕ :=
  Mf.time + Polynomial.C 2 * midBound Mf + Polynomial.C 2 + Mg.time.comp (midBound Mf)
theorem tm2CompPolyGen_time {α β γ Γα Γ Γγ : Type} [Fintype Γ]
    {ea : α → List Γα} {eb : β → List Γ} {ec : γ → List Γγ}
    {f : α → β} {g : β → γ} (hΓ : Nonempty Γ)
    (Mf : TM2ComputableInPolyTime ea eb f) (Mg : TM2ComputableInPolyTime eb ec g) :
    ∃ Mc : TM2ComputableInPolyTime ea ec (fun x => g (f x)),
      Mc.time = compPolyTime Mf Mg := by
  obtain ⟨d⟩ := hΓ
  let C : CompDataG Γ := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
    dflt := d
  }
  let Bf : ℕ := PolyTimeLib.maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Γα := ea x
    let Y : List Γ := eb (f x)
    let Z : List Γγ := ec (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := PolyTimeLib.evals_stk_length_le C.tmF hMf_out.steps _ _
        hMf_out.evals_in_steps C.tmF.k₁
      rw [PolyTimeLib.haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := PolyTimeLib.initList_stk_length_le C.tmF
        (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (PolyTimeLib.poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompDataG.embedF, CompDataG.mkCfg, initList, CompDataG.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := compG_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompDataG.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := compG_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := compG_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompDataG.embedG, CompDataG.mkCfg, CompDataG.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompDataG.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompDataG.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompDataG.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := compG_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompDataG.embedG, CompDataG.mkCfg, haltList, CompDataG.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  refine ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }, rfl⟩
theorem tm2CompPolyGen {α β γ Γα Γ Γγ : Type} [Fintype Γ]
    {ea : α → List Γα} {eb : β → List Γ} {ec : γ → List Γγ}
    {f : α → β} {g : β → γ} (hΓ : Nonempty Γ)
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  rcases tm2CompPolyGen_time hΓ Mf Mg with ⟨Mc, _⟩
  exact ⟨Mc⟩
end PolyTimeGen

/- LAYER 1: probability toolkit (uniform counting on Boolean function spaces). -/

namespace FipProb

private def splitL (E : Type) (a b : ℕ) (u : Fin (a + b) → E) : Fin a → E :=
  fun i => u (Fin.castAdd b i)
private def splitR (E : Type) (a b : ℕ) (u : Fin (a + b) → E) : Fin b → E :=
  fun j => u (Fin.natAdd a j)
private def joinFn (E : Type) (a b : ℕ) (u : Fin a → E) (v : Fin b → E) : Fin (a + b) → E :=
  Fin.append u v

private theorem append_splitL (E : Type) (a b : ℕ) (u : Fin a → E) (v : Fin b → E) :
    splitL E a b (joinFn E a b u v) = u := funext fun i => Fin.append_left u v i
private theorem append_splitR (E : Type) (a b : ℕ) (u : Fin a → E) (v : Fin b → E) :
    splitR E a b (joinFn E a b u v) = v := funext fun j => Fin.append_right u v j
private theorem split_joinFn (E : Type) (a b : ℕ) (u : Fin (a + b) → E) :
    joinFn E a b (splitL E a b u) (splitR E a b u) = u := by
  funext i
  by_cases h : (i : ℕ) < a
  · have hi : i = Fin.castAdd b ⟨(i : ℕ), by omega⟩ := by
      apply Fin.ext <;> simp <;> omega
    rw [hi]
    exact Fin.append_left _ _ _
  · have hi : i = Fin.natAdd a ⟨(i : ℕ) - a, by omega⟩ := by
      apply Fin.ext <;> simp <;> omega
    rw [hi]
    exact Fin.append_right _ _ _

private def splitFunEquiv (E : Type) (a b : ℕ) :
    (Fin (a + b) → E) ≃ ((Fin a → E) × (Fin b → E)) where
  toFun u := (splitL E a b u, splitR E a b u)
  invFun p := joinFn E a b p.1 p.2
  left_inv u := split_joinFn E a b u
  right_inv p := by
    obtain ⟨u, v⟩ := p
    exact congrArg₂ Prod.mk (append_splitL E a b u v) (append_splitR E a b u v)

private theorem card_pi_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

private theorem card_filter_bij {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun x => P (e x))).card := by
  have himage : (Finset.univ.filter P) = (Finset.univ.filter (fun x => P (e x))).image e := by
    ext y
    constructor
    · intro hmem
      obtain ⟨-, hP⟩ := Finset.mem_filter.mp hmem
      refine Finset.mem_image.mpr (Exists.intro (e.symm y)
        (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)) ?_))
      · rwa [Equiv.apply_symm_apply]
      · exact Equiv.apply_symm_apply e y
    · intro him
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp him
      obtain ⟨-, hPx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩
  rw [himage, Finset.card_image_of_injOn (fun a _ b _ hab => e.injective hab)]

private theorem card_filter_fst {A B : Type} [Fintype A] [Fintype B] (Q : A → Prop)
    [DecidablePred Q] [DecidableEq B] :
    (Finset.univ.filter (fun p : A × B => Q p.1)).card
      = ((Finset.univ.filter Q).card) * (Fintype.card B) := by
  have hset : (Finset.univ.filter (fun p : A × B => Q p.1))
      = (Finset.univ.filter Q) ×ˢ Finset.univ := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
  rw [hset, Finset.card_product, Finset.card_univ]

private theorem card_filter_graph {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : A → Prop) [DecidablePred P] (Q : A → B → Prop)
    [DecQ : ∀ a, DecidablePred (Q a)] :
    (Finset.univ.filter (fun p : A × B => P p.1 ∧ Q p.1 p.2)).card
      = ∑ a ∈ Finset.univ.filter P, ((Finset.univ.filter (Q a)).card) := by
  classical
  have hset : (Finset.univ.filter (fun p : A × B => P p.1 ∧ Q p.1 p.2))
      = ((Finset.univ.filter P).sigma (fun a => Finset.univ.filter (Q a))).image
        (fun q : Σ _ : A, B => (q.1, q.2)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨-, hP, hQ⟩ := Finset.mem_filter.mp hp
      have hmem : (⟨p.1, p.2⟩ : Σ _ : A, B) ∈
          (Finset.univ.filter P).sigma (fun a => Finset.univ.filter (Q a)) :=
        Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
      have hfun : (fun q : Σ _ : A, B => (q.1, q.2)) ⟨p.1, p.2⟩ = p := rfl
      exact Finset.mem_image.mpr (Exists.intro ⟨p.1, p.2⟩ (And.intro hmem hfun))
    · intro him
      obtain ⟨q, hq, hab⟩ := Finset.mem_image.mp him
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hq
      obtain ⟨-, hPraw⟩ := Finset.mem_filter.mp ha
      obtain ⟨-, hQ⟩ := Finset.mem_filter.mp hb
      cases p
      obtain ⟨rfl, rfl⟩ := hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hPraw, hQ⟩⟩
  rw [hset, Finset.card_image_of_injOn]
  · exact Finset.card_sigma _ _
  · intro a _ b _ hab
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    have h1 : a1 = b1 := congrArg Prod.fst hab
    have h2 : a2 = b2 := congrArg Prod.snd hab
    subst h1
    subst h2
    rfl

/-! Function families with all values in a fixed finite set. -/

/-- Decompose a function on `Fin (n+1)` into its restriction and its last value. -/
private def piLastEquiv (E : Type) (n : ℕ) : (Fin (n + 1) → E) ≃ ((Fin n → E) × E) where
  toFun g := (fun i => g i.castSucc, g (Fin.last n))
  invFun p := fun i =>
    if h : (i : ℕ) < n then p.1 ⟨(i : ℕ), h⟩ else p.2
  left_inv g := by
    funext i
    by_cases h : (i : ℕ) < n
    · have hi : (⟨(i : ℕ), h⟩ : Fin n).castSucc = i := by
        apply Fin.ext <;> simp <;> omega
      simp only [dif_pos h]
      exact congrArg g hi
    · have hi : i = Fin.last n := by apply Fin.ext <;> simp <;> omega
      simp only [dif_neg h]
      rw [hi]
  right_inv p := by
    obtain ⟨u, e⟩ := p
    have hfst : (fun i : Fin n => ((fun i : Fin (n + 1) =>
        if h : (i : ℕ) < n then u ⟨(i : ℕ), h⟩ else e) i.castSucc)) = u := by
      funext i
      have hc : ((i.castSucc : ℕ) < n) := by simp
      show (if h : (i.castSucc : ℕ) < n then u ⟨(i.castSucc : ℕ), h⟩ else e) = u i
      have hi : (⟨(i.castSucc : ℕ), hc⟩ : Fin n) = i := by
        apply Fin.ext <;> simp
      rw [dif_pos hc, hi]
    have hsnd : ((fun i : Fin (n + 1) =>
        if h : (i : ℕ) < n then u ⟨(i : ℕ), h⟩ else e) (Fin.last n)) = e := by
      have h : ¬((Fin.last n : ℕ) < n) := by simp
      simp only [dif_neg h]
    show (fun i : Fin n => _, _) = (u, e)
    exact Prod.ext hfst hsnd

private def fin1FunEquiv (E : Type) : (Fin 1 → E) ≃ E where
  toFun v := v 0
  invFun e := fun _ => e
  left_inv v := by
    funext i
    have hil := i.isLt
    have hi : i = 0 := by
      apply Fin.ext <;> simp
    rw [hi]
  right_inv _ := rfl

private theorem card_filter_graph_const {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : A → Prop) [DecidablePred P] (R : B → Prop) [DecidablePred R] :
    (Finset.univ.filter (fun p : A × B => P p.1 ∧ R p.2)).card
      = ((Finset.univ.filter P).card) * ((Finset.univ.filter R).card) := by
  have hset : (Finset.univ.filter (fun p : A × B => P p.1 ∧ R p.2))
      = (Finset.univ.filter P) ×ˢ (Finset.univ.filter R) := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product, Finset.mem_univ]
  rw [hset, Finset.card_product]

private theorem card_const_family {E : Type} [Fintype E] [DecidableEq E] (F : Finset E) (L : ℕ) :
    (Finset.univ.filter (fun g : Fin L → E => ∀ i, g i ∈ F)).card = F.card ^ L := by
  induction L with
  | zero =>
    have huniv : (Finset.univ.filter (fun g : Fin 0 → E => ∀ i, g i ∈ F)) = Finset.univ := by
      ext g
      exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => i.elim0⟩)
        (Finset.mem_univ g)
    rw [huniv, Finset.card_univ]
    simp
  | succ L ih =>
    have hsplit : ∀ g : Fin (L + 1) → E, (∀ i, g i ∈ F) ↔
        ((∀ i : Fin L, g (Fin.castAdd 1 i) ∈ F) ∧ (∀ j : Fin 1, g (Fin.natAdd L j) ∈ F)) := by
      intro g
      constructor
      · intro hall
        exact ⟨fun i => hall (Fin.castAdd 1 i), fun j => hall (Fin.natAdd L j)⟩
      · rintro ⟨h1, h2⟩ i
        by_cases hc : (i : ℕ) < L
        · have hcast : Fin.castAdd (1 : ℕ) ⟨(i : ℕ), hc⟩ = i := by
            apply Fin.ext <;> simp
          rw [← hcast]; exact h1 _
        · have hil := i.isLt
          have hlast : i = Fin.natAdd L ⟨0, by omega⟩ := by
            apply Fin.ext
            simp only [Fin.val_natAdd, Fin.val_zero]
            omega
          rw [hlast]; exact h2 _
    have hmemE : (Finset.univ.filter (fun e : E => e ∈ F)) = F := by
      ext e; simp
    have hF1 : (Finset.univ.filter (fun v : Fin 1 → E => ∀ j, v j ∈ F)).card
        = (Finset.univ.filter (fun e : E => e ∈ F)).card := by
      have h := @card_filter_bij (Fin 1 → E) E _ _ _ _ (fin1FunEquiv E) (fun e : E => e ∈ F)
      refine Eq.trans (congrArg Finset.card ?_) h.symm
      refine Finset.filter_congr fun v _ => ?_
      constructor
      · intro hall; exact hall 0
      · intro h0 j
        have hjlt := j.isLt
        have hj : j = 0 := by
          apply Fin.ext <;> simp
        rw [hj]; exact h0
    have h2 : (Finset.univ.filter (fun g : Fin (L + 1) → E =>
            (∀ i : Fin L, g (Fin.castAdd 1 i) ∈ F) ∧ (∀ j : Fin 1, g (Fin.natAdd L j) ∈ F))).card
        = (Finset.univ.filter (fun p : (Fin L → E) × (Fin 1 → E) =>
            (∀ i, p.1 i ∈ F) ∧ (∀ j, p.2 j ∈ F))).card := by
      have h := @card_filter_bij (Fin (L + 1) → E) ((Fin L → E) × (Fin 1 → E)) _ _ _ _
        (splitFunEquiv E L 1)
        (fun p : (Fin L → E) × (Fin 1 → E) => (∀ i, p.1 i ∈ F) ∧ (∀ j, p.2 j ∈ F))
      refine Eq.trans (congrArg Finset.card ?_) h.symm
      exact Finset.filter_congr fun g _ => Iff.rfl
    calc (Finset.univ.filter (fun g : Fin (L + 1) → E => ∀ i, g i ∈ F)).card
        = (Finset.univ.filter (fun g : Fin (L + 1) → E =>
            (∀ i : Fin L, g (Fin.castAdd 1 i) ∈ F) ∧ (∀ j : Fin 1, g (Fin.natAdd L j) ∈ F))).card :=
          congrArg Finset.card (Finset.filter_congr fun g _ => hsplit g)
      _ = (Finset.univ.filter (fun p : (Fin L → E) × (Fin 1 → E) =>
            (∀ i, p.1 i ∈ F) ∧ (∀ j, p.2 j ∈ F))).card := h2
      _ = (Finset.univ.filter (fun u : Fin L → E => ∀ i, u i ∈ F)).card
          * (Finset.univ.filter (fun v : Fin 1 → E => ∀ j, v j ∈ F)).card :=
          card_filter_graph_const (fun u : Fin L → E => ∀ i, u i ∈ F)
            (fun v : Fin 1 → E => ∀ j, v j ∈ F)
      _ = F.card ^ L * F.card := by rw [ih, hF1, hmemE]
      _ = F.card ^ (L + 1) := by rw [Nat.pow_succ]

end FipProb

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib PolytimeMachines RawBridge BitValLemmas
open Computability Turing StateTransition

namespace OMA.R_wpc_factoring_in_p_R1.FipMain

/-! ### Chunk B: enc parsing and value lemmas -/

private lemma len_flatMap_pair (bs : List Bool) :
    (bs.flatMap (fun b => [true, b])).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih,
      List.length_nil]
    omega

private theorem length_enc (k : ℕ) : (enc k).length = 2 * (Nat.bits k).length + 2 := by
  simp only [enc, List.length_append, len_flatMap_pair, List.length_cons,
    List.length_nil]

/-- Read the value of a leading `enc`-block (stops at the first `false`). -/
private def encValAux : List Bool → ℕ
  | true :: b :: rest => 2 * encValAux rest + (if b then 1 else 0)
  | _ => 0

private theorem encValAux_flatMap : ∀ (bs r : List Bool),
    encValAux ((bs.flatMap (fun b => [true, b])) ++ [false, false] ++ r) =
    bs.foldr (fun b m => 2 * m + (if b then 1 else 0)) 0 := by
  intro bs
  induction bs with
  | nil => intro r; rfl
  | cons b0 bs ih =>
    intro r
    have hap : (b0 :: bs).flatMap (fun b => [true, b]) ++ [false, false] ++ r
        = true :: b0 :: (bs.flatMap (fun b => [true, b]) ++ [false, false] ++ r) := by
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.nil_append]
    rw [hap]
    have hev : encValAux (true :: b0 :: (bs.flatMap (fun b => [true, b]) ++ [false, false] ++ r))
        = 2 * encValAux (bs.flatMap (fun b => [true, b]) ++ [false, false] ++ r)
          + (if b0 = true then (1 : ℕ) else 0) := rfl
    rw [hev, ih r, List.foldr_cons]

private theorem bits_foldr_val : ∀ k : ℕ,
    (Nat.bits k).foldr (fun b m => 2 * m + (if b then 1 else 0)) 0 = k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, Nat.zero_bits]; rfl
    · rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hm | hm
      · have hk : k = 2 * (k / 2) := by omega
        have h2 : k / 2 ≠ 0 := by omega
        have h3 := ih (k / 2) (by omega)
        rw [hk, Nat.bit0_bits _ h2, List.foldr_cons, h3]
        simp
      · have hk : k = 2 * (k / 2) + 1 := by omega
        have h3 := ih (k / 2) (by omega)
        rw [hk, Nat.bit1_bits, List.foldr_cons, h3]
        simp

private theorem encVal_enc (k : ℕ) (r : List Bool) : encValAux (enc k ++ r) = k := by
  have h1 : enc k ++ r = (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false] ++ r := by
    simp only [enc, List.append_assoc]
  rw [h1, encValAux_flatMap, bits_foldr_val]

/-! ### Chunk C: the verify-first factorer (processing-index coin blocks) -/

/-- The `s`-th coin block: `B` bits starting at bit `s * B`. -/
private def blockOf (coins : List Bool) (s B : ℕ) : List Bool :=
  (coins.drop (s * B)).take B

/-- Scan retries (from index `k` downward to 0) for a verified nontrivial divisor of `m`. -/
private def firstVer (S : List Bool → List Bool) (m : ℕ) (blk : ℕ → List Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
      let d := valBE (S (enc m ++ blk k))
      if 1 < d ∧ m % d = 0 ∧ d < m then some d else firstVer S m blk k

/-- Worklist recursion: plain node values; the node processed at step `c` reads
coin blocks `[c*L, (c+1)*L)`. Prime leaf → emit; composite → verified split. -/
private def facAux (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L : ℕ)
    (coins : List Bool) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, out => out.reverse
  | _ , _, [], out => out.reverse
  | fuel + 1, c, m :: rest, out =>
      if P (enc m) = [true] then
        facAux S P q₁ B L coins fuel (c + 1) rest (m :: out)
      else
        match firstVer S m (fun i => (blockOf coins (c * L + i) B).take
          (q₁.eval (enc m).length)) L with
        | none => []
        | some d => facAux S P q₁ B L coins fuel (c + 1) (d :: m / d :: rest) out

/-! ### Chunk D: correctness (fuel + 3*len invariant) -/

private lemma size_two_pow_le {m k : ℕ} (hk : 2 ^ k ≤ m) : k < m.size := Nat.lt_size.mpr hk
private lemma size_ge_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ m.size := size_two_pow_le (by omega)
private lemma two_pow_pred_le_size {m : ℕ} (hm : 1 ≤ m) : 2 ^ (m.size - 1) ≤ m := by
  have h1 : 0 < m := by omega
  have h2 : 0 < m.size := Nat.size_pos.mpr h1
  exact Nat.lt_size.mp (by omega)

/-- Total number of prime factors of `m`, counted with multiplicity. -/
private def Om (m : ℕ) : ℕ := m.factorization.sum (fun _ e => e)

private lemma Om_prime {p : ℕ} (hp : p.Prime) : Om p = 1 := by
  simp only [Om, hp.factorization]
  exact Finsupp.sum_single_index rfl

private lemma Om_mul {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    Om (d * e) = Om d + Om e := by
  simp only [Om, Nat.factorization_mul hd he]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma Om_pos {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Om m := by
  by_contra hc
  have hOm : Om m = 0 := by omega
  obtain ⟨p, hp, ⟨k, hk⟩⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  rw [hk] at hOm
  have hsplit := Om_mul hp.ne_zero hk0
  have hp1 : Om p = 1 := Om_prime hp
  omega

private theorem two_pow_Om_le : ∀ {m : ℕ}, 1 ≤ m → 2 ^ Om m ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | m
    · intro h; omega
    · intro hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]
        show 2 ^ Om 1 ≤ 1
        have hOm1 : Om 1 = 0 := by
          simp only [Om, Nat.factorization_one, Finsupp.sum_zero_index]
        rw [hOm1]
        norm_num
      · obtain ⟨p, hp, ⟨k, hk⟩⟩ := Nat.exists_prime_and_dvd (show m + 1 ≠ 1 by omega)
        have hp2 := hp.two_le
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hk
          omega
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have h5 : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
        have h6 : 2 * k ≤ m + 1 := by rw [hk]; exact h5
        have hrec : 2 ^ Om k ≤ k := ih k (by omega) hk1
        have hsplit := Om_mul hp.ne_zero hk0
        rw [hk, hsplit, show Om p = 1 from Om_prime hp,
          show 1 + Om k = Om k + 1 from Nat.add_comm 1 (Om k), Nat.pow_succ]
        have h2 : 2 * 2 ^ Om k ≤ 2 * k := Nat.mul_le_mul_left _ hrec
        omega

/-- The Ψ-weight of a worklist: sum of the Ω-weights of its nodes. -/
private def Psi (wl : List ℕ) : ℕ := (wl.map Om).sum

private lemma Psi_cons (q : ℕ) (wl : List ℕ) :
    Psi (q :: wl) = Om q + Psi wl := by
  simp [Psi]

private lemma Psi_ge_len (wl : List ℕ) (h2 : ∀ m ∈ wl, 2 ≤ m) : wl.length ≤ Psi wl := by
  induction wl with
  | nil => simp [Psi]
  | cons q wl ih =>
    have hq2 : 2 ≤ q := h2 q List.mem_cons_self
    have hq1 : 1 ≤ Om q := Om_pos hq2
    have hih : wl.length ≤ Psi wl := ih (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    rw [Psi_cons]
    simp only [List.length_cons]
    omega

private lemma Psi_split {d m : ℕ} (hd : d ≠ 0) (hm : m % d = 0) (hm2 : 2 ≤ m)
    (rest : List ℕ) : Psi (d :: m / d :: rest) = Psi (m :: rest) := by
  have hdmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
  have hmd0 : m / d ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hdmul
    omega
  have hsplit := Om_mul hd hmd0
  rw [hdmul] at hsplit
  simp only [Psi_cons]
  omega

private lemma enc_len_mono : ∀ {a b : ℕ}, a ≤ b → (enc a).length ≤ (enc b).length := by
  intro a b
  rcases a with _ | a
  · intro _
    simp only [length_enc, Nat.zero_bits, List.length_nil]
    omega
  · rcases b with _ | b
    · intro h; omega
    · intro h
      simp only [length_enc, Nat.size_eq_bits_len]
      by_contra hcon
      have hlt : (b + 1).size < (a + 1).size := by omega
      have h1 : 2 ^ (b + 1).size ≤ 2 ^ ((a + 1).size - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ ((a + 1).size - 1) ≤ a + 1 := two_pow_pred_le_size (by omega)
      have h3 : b + 1 < 2 ^ (b + 1).size := Nat.lt_size_self _
      omega

private lemma poly_eval_mono (p : Polynomial ℕ) :
    ∀ {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := by
  intro a b
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n c =>
    intro h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul (le_refl c) (Nat.pow_le_pow_left h n)

/-- First-verified divisors really verify. -/
private theorem firstVer_spec (S : List Bool → List Bool) (m : ℕ) (blk : ℕ → List Bool) :
    ∀ (k d : ℕ), firstVer S m blk k = some d → 1 < d ∧ m % d = 0 ∧ d < m := by
  intro k
  induction k with
  | zero => intro d h; exact absurd h (by simp [firstVer])
  | succ k ih =>
    intro d h
    simp only [firstVer] at h
    by_cases hc : 1 < valBE (S (enc m ++ blk k)) ∧ m % valBE (S (enc m ++ blk k)) = 0
        ∧ valBE (S (enc m ++ blk k)) < m
    · rw [if_pos hc] at h
      have hd : valBE (S (enc m ++ blk k)) = d := by
        simpa using h
      rw [hd] at hc
      exact hc
    · rw [if_neg hc] at h
      exact ih d h

/-- For `2 ≤ d`, `2 ≤ e`: children sizes fit the parent's size + 1. -/
private lemma size_children_le {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) :
    d.size + e.size ≤ (d * e).size + 1 := by
  have hd2 : 2 ≤ d.size := size_ge_two hd
  have he2 : 2 ≤ e.size := size_ge_two he
  have h1 : 2 ^ (d.size - 1) ≤ d := two_pow_pred_le_size (by omega)
  have h2 : 2 ^ (e.size - 1) ≤ e := two_pow_pred_le_size (by omega)
  have hx : 2 ^ (d.size - 1) * 2 ^ (e.size - 1) ≤ d * e := Nat.mul_le_mul h1 h2
  have hxe : 2 ^ (d.size - 1) * 2 ^ (e.size - 1) = 2 ^ (d.size + e.size - 2) := by
    rw [← Nat.pow_add, show (d.size - 1) + (e.size - 1) = d.size + e.size - 2 from by omega]
  rw [hxe] at hx
  have hlt : d.size + e.size - 2 < (d * e).size := Nat.lt_size.mpr hx
  omega

private def Inv (N fuel : ℕ) (q₁ : Polynomial ℕ) (B : ℕ) (wl : List ℕ) (out : List ℕ) : Prop :=
  out.prod * wl.prod = N ∧ (∀ p ∈ out, p.Prime) ∧
    (∀ m ∈ wl, 2 ≤ m) ∧ (∀ m ∈ wl, m ≤ N) ∧
    (∀ m ∈ wl, q₁.eval (enc m).length ≤ B) ∧ 2 * Psi wl ≤ fuel + wl.length

private lemma inv_prime_step {N fuel : ℕ} {q₁ : Polynomial ℕ} {B : ℕ} {m : ℕ}
    {rest out : List ℕ}
    (hinv : Inv N (fuel + 1) q₁ B (m :: rest) out) (hmpr : m.Prime) :
    Inv N fuel q₁ B rest (m :: out) := by
  obtain ⟨hprod, hout, hwl2, hwlN, hwlB, hw⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmp : (m :: out).prod = m * out.prod := by simp [List.prod_cons]
    have h2 : out.prod * (m * rest.prod) = N := by
      simpa only [List.prod_cons] using hprod
    show (m :: out).prod * rest.prod = N
    rw [hmp]
    linear_combination h2
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hmpr
    · exact hout q hq'
  · intro q hq
    exact hwl2 q (List.mem_cons_of_mem _ hq)
  · intro q hq
    exact hwlN q (List.mem_cons_of_mem _ hq)
  · intro q hq
    exact hwlB q (List.mem_cons_of_mem _ hq)
  · have hpsi : 2 * Psi (m :: rest) = 2 * Om m + 2 * Psi rest := by
      rw [Psi_cons]; omega
    have hms : 1 ≤ Om m := Om_pos hmpr.two_le
    have hlen : (m :: rest).length = rest.length + 1 := by
      simp only [List.length_cons]
    omega

private lemma inv_split_step {N fuel : ℕ} {q₁ : Polynomial ℕ} {B : ℕ} {m d : ℕ}
    {rest out : List ℕ}
    (hinv : Inv N (fuel + 1) q₁ B (m :: rest) out) (hd1 : 1 < d) (hdlt : d < m)
    (hdmod : m % d = 0) :
    Inv N fuel q₁ B (d :: m / d :: rest) out := by
  obtain ⟨hprod, hout, hwl2, hwlN, hwlB, hw⟩ := hinv
  have hm2 : 2 ≤ m := hwl2 m (List.mem_cons_self)
  have hddvd : d ∣ m := Nat.dvd_of_mod_eq_zero hdmod
  have hdmul : d * (m / d) = m := Nat.mul_div_cancel' hddvd
  have hdle : d ≤ m := Nat.le_of_lt hdlt
  have hkm : 2 ≤ m / d := by
    by_contra hc
    have hle : m / d ≤ 1 := by omega
    have h2 : d * (m / d) ≤ d * 1 := Nat.mul_le_mul_left _ hle
    rw [hdmul] at h2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (d :: m / d :: rest).prod = d * ((m / d) * rest.prod) := by
      simp [List.prod_cons]
    have h2 : out.prod * (m * rest.prod) = N := by
      simpa only [List.prod_cons] using hprod
    show out.prod * (d :: m / d :: rest).prod = N
    rw [h1]
    linear_combination (out.prod * rest.prod) * hdmul + h2
  · intro q hq
    exact hout q hq
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hd1
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · exact hkm
      · exact hwl2 q (List.mem_cons_of_mem _ hq'')
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact Nat.le_trans hdle (hwlN m (List.mem_cons_self))
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · exact Nat.le_trans (Nat.div_le_self m d) (hwlN m (List.mem_cons_self))
      · exact hwlN q (List.mem_cons_of_mem _ hq'')
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hle : q₁.eval (enc q).length ≤ q₁.eval (enc m).length :=
        poly_eval_mono q₁ (enc_len_mono hdle)
      have hBm := hwlB m (List.mem_cons_self)
      omega
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · have hle : q₁.eval (enc (m / d)).length ≤ q₁.eval (enc m).length :=
          poly_eval_mono q₁ (enc_len_mono (Nat.div_le_self m d))
        have := hwlB m (List.mem_cons_self)
        omega
      · exact hwlB q (List.mem_cons_of_mem _ hq'')
  · have hpsisplit : Psi (d :: m / d :: rest) = Psi (m :: rest) :=
      Psi_split (show d ≠ 0 by omega) hdmod hm2 rest
    have hlen : (d :: m / d :: rest).length = rest.length + 2 := by
      simp only [List.length_cons]
    have hlen2 : (m :: rest).length = rest.length + 1 := by
      simp only [List.length_cons]
    omega

private theorem facAux_ne_nil (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L : ℕ)
    (coins : List Bool) {N : ℕ} (hN : 2 ≤ N) :
    ∀ (fuel c : ℕ) (wl out : List ℕ), Inv N fuel q₁ B wl out →
      (fuel = 0 ∨ wl = []) → facAux S P q₁ B L coins fuel c wl out ≠ [] := by
  intro fuel c wl out hinv hor
  obtain ⟨hprod, hout, hwl2, hwlN, hwlB, hw⟩ := hinv
  have hwl0 : wl = [] := by
    rcases hor with hf | hwl0
    · have h1 := Psi_ge_len wl hwl2
      rw [hf] at hw
      cases wl with
      | nil => rfl
      | cons x xs =>
        simp only [List.length_cons] at h1 hw
        omega
    · exact hwl0
  subst hwl0
  have houtne : out ≠ [] := by
    intro h0
    rw [h0, List.prod_nil] at hprod
    omega
  rcases fuel with _ | fuel
  · simp only [facAux]
    simpa using houtne
  · simp only [facAux]
    simpa using houtne

private theorem facAux_correct (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L : ℕ)
    (coins : List Bool) (hP : ∀ m, P (enc m) = [decide m.Prime]) (N : ℕ) :
    ∀ (fuel : ℕ) (c : ℕ) (wl : List ℕ) (out : List ℕ),
      Inv N fuel q₁ B wl out →
      facAux S P q₁ B L coins fuel c wl out = [] ∨
        ∃ Lst : List ℕ, (∀ p ∈ Lst, p.Prime) ∧ Lst.prod = N ∧
          facAux S P q₁ B L coins fuel c wl out = Lst := by
  intro fuel
  induction fuel with
  | zero =>
    intro c wl out hinv
    obtain ⟨hprod, hout, hwl2, hwlN, hwlB, hw⟩ := hinv
    have hlen : wl.length = 0 := by
      have h1 := Psi_ge_len wl hwl2
      have h2 : 2 * Psi wl ≤ 0 + wl.length := hw
      omega
    have hwl0 : wl = [] := by
      cases wl with
      | nil => rfl
      | cons x xs => simp at hlen
    subst hwl0
    have hprod' : out.prod = N := by
      simpa using hprod
    right
    refine ⟨out.reverse, fun p hp => hout p (List.mem_reverse.mp hp), ?_, rfl⟩
    rwa [List.prod_reverse]
  | succ fuel ih =>
    intro c wl out hinv
    rcases wl with _ | ⟨m, rest⟩
    · obtain ⟨hprod, hout, hwl2, hwlN, hwlB, hw⟩ := hinv
      have hprod' : out.prod = N := by simpa using hprod
      right
      refine ⟨out.reverse, fun p hp => hout p (List.mem_reverse.mp hp), ?_, rfl⟩
      rwa [List.prod_reverse]
    · have hm2 : 2 ≤ m := hinv.2.2.1 m (List.mem_cons_self)
      by_cases hpv : P (enc m) = [true]
      · have hmpr : m.Prime := by
          have h := hP m
          have hd : (decide m.Prime : Bool) = true := by
            have h1 : [decide m.Prime] = [true] := by rw [← h, hpv]
            cases hgo : (decide m.Prime : Bool) with
            | false => rw [hgo] at h1; simp at h1
            | true => rfl
          exact of_decide_eq_true hd
        have hfac : facAux S P q₁ B L coins (fuel + 1) c (m :: rest) out
            = facAux S P q₁ B L coins fuel (c + 1) rest (m :: out) := by
          simp only [facAux]
          rw [if_pos hpv]
        rw [hfac]
        exact ih (c + 1) rest (m :: out) (inv_prime_step hinv hmpr)
      · have hfac1 : facAux S P q₁ B L coins (fuel + 1) c (m :: rest) out
            = (match firstVer S m (fun i => (blockOf coins (c * L + i) B).take
                (q₁.eval (enc m).length)) L with
                | none => []
                | some d => facAux S P q₁ B L coins fuel (c + 1) (d :: m / d :: rest) out) := by
          simp only [facAux]
          rw [if_neg hpv]
        cases hfv : firstVer S m (fun i => (blockOf coins (c * L + i) B).take
            (q₁.eval (enc m).length)) L with
        | none => rw [hfac1, hfv]; left; rfl
        | some d =>
          obtain ⟨hd1, hdmod, hdlt⟩ := firstVer_spec S m _ L d hfv
          rw [hfac1, hfv]
          exact ih (c + 1) (d :: m / d :: rest) out (inv_split_step hinv hd1 hdlt hdmod)


/-! ### Chunk E: probability (prefix independence + disjoint fail events) -/

private def dropBlocks (coins : List Bool) (k B : ℕ) : List Bool :=
  coins.drop (k * B)

private def takeBlocks (coins : List Bool) (k B : ℕ) : List Bool :=
  coins.take (k * B)

private lemma blockOf_split (coins : List Bool) (s B : ℕ) :
    blockOf coins s B = (dropBlocks coins s B).take B := rfl

/-- Two coin strings agreeing from block `k` onward give the same blocks >= k. -/
private lemma dropBlocks_mono {coins coins' : List Bool} {c : ℕ} (B : ℕ)
    (h : dropBlocks coins c B = dropBlocks coins' c B) {c' : ℕ} (hc : c ≤ c') :
    dropBlocks coins c' B = dropBlocks coins' c' B := by
  simp only [dropBlocks]
  have hsplit : c * B + (c' - c) * B = c' * B := by
    rw [Nat.mul_comm c B, Nat.mul_comm (c' - c) B, ← Nat.mul_add, Nat.mul_comm c' B]
    congr 1
    omega
  have h' : List.drop (c * B) coins = List.drop (c * B) coins' := h
  rw [← hsplit, ← List.drop_drop, h', List.drop_drop, hsplit]

private lemma blockOf_congr {coins coins' : List Bool} (k B : ℕ)
    (h : dropBlocks coins k B = dropBlocks coins' k B) :
    ∀ s ≥ k, blockOf coins s B = blockOf coins' s B := by
  intro s hs
  simp only [blockOf, dropBlocks]
  have hsplit : k * B + (s - k) * B = s * B := by
    rw [Nat.mul_comm k B, Nat.mul_comm (s - k) B, ← Nat.mul_add, Nat.mul_comm s B]
    congr 1
    omega
  have h' : List.drop (k * B) coins = List.drop (k * B) coins' := h
  rw [← hsplit, ← List.drop_drop, h', List.drop_drop, hsplit]

/-- `firstVer` only reads blocks via the supplied function. -/
private lemma firstVer_congr (S : List Bool → List Bool) (m : ℕ)
    {blk blk' : ℕ → List Bool} {k : ℕ} (h : ∀ i < k, blk i = blk' i) :
    firstVer S m blk k = firstVer S m blk' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [firstVer]
    have hk : blk k = blk' k := h k (by omega)
    rw [show blk k = blk' k from hk]
    split
    · rfl
    · exact ih (fun i hi => h i (by omega))

/-- The factorer's step-c call reads only blocks [c*L, (c+1)*L). -/
private lemma facAux_prefix (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L : ℕ)
    {coins coins' : List Bool} (c : ℕ)
    (h : dropBlocks coins c B = dropBlocks coins' c B) :
    ∀ (fuel : ℕ) (c' : ℕ) (wl out : List ℕ), c ≤ c' * L →
      facAux S P q₁ B L coins fuel c' wl out
        = facAux S P q₁ B L coins' fuel c' wl out := by
  intro fuel
  induction fuel with
  | zero => intro c' wl out _; rfl
  | succ fuel ih =>
    intro c' wl out hc'
    rcases wl with _ | ⟨m, rest⟩
    · rfl
    · have hblk : ∀ i, blockOf coins (c' * L + i) B = blockOf coins' (c' * L + i) B := by
        intro i
        exact blockOf_congr (c' * L) B (dropBlocks_mono B h hc') _ (by omega)
      have hstep : (c' + 1) * L = c' * L + L := by ring
      by_cases hpv : P (enc m) = [true]
      · simp only [facAux]
        rw [if_pos hpv, if_pos hpv]
        exact ih (c' + 1) rest (m :: out) (by omega)
      · simp only [facAux]
        rw [if_neg hpv, if_neg hpv]
        have hfv : firstVer S m (fun i => (blockOf coins (c' * L + i) B).take
              (q₁.eval (enc m).length)) L
            = firstVer S m (fun i => (blockOf coins' (c' * L + i) B).take
              (q₁.eval (enc m).length)) L := by
          exact firstVer_congr S m (fun i _ => by rw [hblk i])
        rw [hfv]
        split
        · rfl
        · exact ih (c' + 1) _ out (by omega)


/-- H1, nat form: among exactly-Bm-bit coin blocks, blocks failing to yield a
verified divisor of composite m number at most `2^Bm / 3`. -/
private theorem h1_fail_frac (S : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (h1 : ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ))
    (m : ℕ) (hm2 : 2 ≤ m) (hmp : ¬ m.Prime) :
    (Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3
      ≤ 2 ^ (q₁.eval (enc m).length) := by
  have h1' := h1 m hm2 hmp
  have hsplit : (Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
      + (Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          1 < d ∧ m % d = 0 ∧ d < m)).card
      = 2 ^ (q₁.eval (enc m).length) := by
    have hset : (Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m)))
        = Finset.univ \ (Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          1 < d ∧ m % d = 0 ∧ d < m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and, not_and]
    rw [hset, Finset.card_sdiff, Finset.inter_univ]
    have hle := Finset.card_le_card (Finset.subset_univ (Finset.univ.filter
      (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          1 < d ∧ m % d = 0 ∧ d < m)))
    have huniv : (Finset.univ : Finset (Fin (q₁.eval (enc m).length) → Bool)).card
        = 2 ^ (q₁.eval (enc m).length) := by simp
    rw [huniv] at hle ⊢
    rw [Nat.sub_add_cancel hle]
  have hq : ((Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          1 < d ∧ m % d = 0 ∧ d < m)).card : ℚ) * 3
      ≥ (2 : ℚ) * 2 ^ (q₁.eval (enc m).length) := by
    have h3 := mul_le_mul_of_nonneg_right h1' (show (0:ℚ) ≤ 3 by norm_num)
    have h5 : ((2/3:ℚ) * ((2:ℚ) ^ (q₁.eval (enc m).length))) * 3
        = (2:ℚ) * ((2:ℚ) ^ (q₁.eval (enc m).length)) := by
      field_simp
    rw [h5] at h3
    exact h3
  have h6 : (2 * 2 ^ (q₁.eval (enc m).length) : ℕ)
      ≤ (Finset.univ.filter (fun r : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn r));
          1 < d ∧ m % d = 0 ∧ d < m)).card * 3 := by
    exact_mod_cast hq
  omega


/-! ### General pair-filter counting (for the E fiber sums) -/

private theorem card_filter_graph {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : A → Prop) [DecidablePred P] (Q : A → B → Prop)
    [DecQ : ∀ a, DecidablePred (Q a)] :
    (Finset.univ.filter (fun p : A × B => P p.1 ∧ Q p.1 p.2)).card
      = ∑ a ∈ Finset.univ.filter P, ((Finset.univ.filter (Q a)).card) := by
  classical
  have hset : (Finset.univ.filter (fun p : A × B => P p.1 ∧ Q p.1 p.2))
      = ((Finset.univ.filter P).sigma (fun a => Finset.univ.filter (Q a))).image
        (fun q : Σ _ : A, B => (q.1, q.2)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨-, hP, hQ⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_image.mpr ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
    · intro him
      obtain ⟨q, hq, hab⟩ := Finset.mem_image.mp him
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hq
      obtain ⟨-, hP⟩ := Finset.mem_filter.mp ha
      obtain ⟨-, hQ⟩ := Finset.mem_filter.mp hb
      cases p
      obtain ⟨rfl, rfl⟩ := hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hP, hQ⟩⟩
  rw [hset, Finset.card_image_of_injOn]
  · exact Finset.card_sigma _ _
  · intro a _ b _ hab
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    have h1 : a1 = b1 := congrArg Prod.fst hab
    have h2 : a2 = b2 := congrArg Prod.snd hab
    subst h1
    subst h2
    rfl


/-
### Chunk E2: counting machinery

Function-space splits, `ofFn` index lemmas, the per-block and window fail
bounds (Batch 1), then the fuel induction and final assembly (Batch 2).
-/

/-- First `a` values of a `Fin B` function (`a + c = B`). -/
private def splitPtL (E : Type) (a c B : ℕ) (h : a + c = B) (σ : Fin B → E) : Fin a → E :=
  fun i => σ ⟨(i : ℕ), by omega⟩

/-- Values `a..a+c` of a `Fin B` function (`a + c = B`). -/
private def splitPtR (E : Type) (a c B : ℕ) (h : a + c = B) (σ : Fin B → E) : Fin c → E :=
  fun j => σ ⟨a + (j : ℕ), by omega⟩

/-- Interleave a `Fin a` and a `Fin c` function into a `Fin B` one (`a + c = B`). -/
private def splitPtJ (E : Type) (a c B : ℕ) (h : a + c = B) (u : Fin a → E)
    (v : Fin c → E) : Fin B → E :=
  fun i => if h' : (i : ℕ) < a then u ⟨(i : ℕ), h'⟩ else v ⟨(i : ℕ) - a, by omega⟩

private lemma splitPtJ_splitPtL (E : Type) (a c B : ℕ) (h : a + c = B)
    (u : Fin a → E) (v : Fin c → E) :
    splitPtL E a c B h (splitPtJ E a c B h u v) = u := by
  funext i
  simp only [splitPtL, splitPtJ]
  rw [dif_pos i.isLt]

private lemma splitPtJ_splitPtR (E : Type) (a c B : ℕ) (h : a + c = B)
    (u : Fin a → E) (v : Fin c → E) :
    splitPtR E a c B h (splitPtJ E a c B h u v) = v := by
  funext j
  simp only [splitPtR, splitPtJ]
  rw [dif_neg (by omega : ¬ (a + (j : ℕ) < a))]
  exact congrArg v (by apply Fin.ext <;> simp <;> omega)

private lemma splitPt_splitPtL (E : Type) (a c B : ℕ) (h : a + c = B) (σ : Fin B → E) :
    splitPtJ E a c B h (splitPtL E a c B h σ) (splitPtR E a c B h σ) = σ := by
  funext i
  by_cases hc : (i : ℕ) < a
  · simp only [splitPtL, splitPtR, splitPtJ, dif_pos hc]
  · simp only [splitPtL, splitPtR, splitPtJ, dif_neg hc]
    exact congrArg σ (by apply Fin.ext <;> simp <;> omega)

/-- Split a `Fin B` function space at `a` (with `a + c = B`). -/
private def splitPt (E : Type) (a c B : ℕ) (h : a + c = B) :
    (Fin B → E) ≃ ((Fin a → E) × (Fin c → E)) where
  toFun σ := (splitPtL E a c B h σ, splitPtR E a c B h σ)
  invFun p := splitPtJ E a c B h p.1 p.2
  left_inv σ := splitPt_splitPtL E a c B h σ
  right_inv p := by
    obtain ⟨u, v⟩ := p
    exact congrArg₂ Prod.mk (splitPtJ_splitPtL E a c B h u v)
      (splitPtJ_splitPtR E a c B h u v)

/-- Filtered counts are invariant under bijections. -/
private theorem card_filter_bij {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun x => P (e x))).card := by
  have himage : (Finset.univ.filter P) = (Finset.univ.filter (fun x => P (e x))).image e := by
    ext y
    constructor
    · intro hmem
      obtain ⟨-, hP⟩ := Finset.mem_filter.mp hmem
      refine Finset.mem_image.mpr ⟨e.symm y, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩
      · exact Equiv.apply_symm_apply e y
    · intro him
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp him
      obtain ⟨-, hPx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩
  rw [himage, Finset.card_image_of_injOn (fun a _ b _ hab => e.injective hab)]

/-- A first-factor predicate factors the count. -/
private theorem card_filter_fst {A B : Type} [Fintype A] [Fintype B] (Q : A → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter (fun p : A × B => Q p.1)).card
      = (Finset.univ.filter Q).card * Fintype.card B := by
  have hset : (Finset.univ.filter (fun p : A × B => Q p.1))
      = (Finset.univ.filter Q) ×ˢ Finset.univ := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
  rw [hset, Finset.card_product, Finset.card_univ]

/-- A second-factor predicate factors the count. -/
private theorem card_filter_snd {A B : Type} [Fintype A] [Fintype B] (R : B → Prop)
    [DecidablePred R] :
    (Finset.univ.filter (fun p : A × B => R p.2)).card
      = Fintype.card A * (Finset.univ.filter R).card := by
  have hset : (Finset.univ.filter (fun p : A × B => R p.2))
      = Finset.univ ×ˢ (Finset.univ.filter R) := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
  rw [hset, Finset.card_product, Finset.card_univ]

/-- Both factors filtered: the count is a product. -/
private theorem card_filter_both {A B : Type} [Fintype A] [Fintype B] (P : A → Prop)
    [DecidablePred P] (R : B → Prop) [DecidablePred R] :
    (Finset.univ.filter (fun p : A × B => P p.1 ∧ R p.2)).card
      = (Finset.univ.filter P).card * (Finset.univ.filter R).card := by
  have hset : (Finset.univ.filter (fun p : A × B => P p.1 ∧ R p.2))
      = (Finset.univ.filter P) ×ˢ (Finset.univ.filter R) := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
  rw [hset, Finset.card_product]

/-- The first `k` bits of an `ofFn` coin string are an `ofFn` again. -/
private lemma ofFn_take_split {n k : ℕ} (σ : Fin n → Bool) (hk : k ≤ n) :
    (List.ofFn σ).take k = List.ofFn (fun i : Fin k => σ ⟨(i : ℕ), by omega⟩) := by
  have hlen : ((List.ofFn σ).take k).length
      = (List.ofFn (fun i : Fin k => σ ⟨(i : ℕ), by omega⟩)).length := by
    rw [List.length_take, List.length_ofFn, List.length_ofFn]
    omega
  refine List.ext_getElem hlen ?_
  intro i h₁ h₂
  simp only [List.getElem_take, List.getElem_ofFn]

/-- The bits `k..k+c` of an `ofFn` coin string are an `ofFn` again. -/
private lemma ofFn_drop_split {n k c : ℕ} (σ : Fin n → Bool) (h : k + c = n) :
    (List.ofFn σ).drop k = List.ofFn (fun j : Fin c => σ ⟨k + (j : ℕ), by omega⟩) := by
  have hlen : ((List.ofFn σ).drop k).length
      = (List.ofFn (fun j : Fin c => σ ⟨k + (j : ℕ), by omega⟩)).length := by
    rw [List.length_drop, List.length_ofFn, List.length_ofFn]
    omega
  refine List.ext_getElem hlen ?_
  intro i h₁ h₂
  simp only [List.getElem_drop, List.getElem_ofFn]

/-- Coin blocks of an `ofFn` string read off the function directly. -/
private lemma blockOf_ofFn {T B s : ℕ} (σ : Fin T → Bool) (h : s * B + B ≤ T) :
    blockOf (List.ofFn σ) s B = List.ofFn (fun j : Fin B => σ ⟨s * B + (j : ℕ), by omega⟩) := by
  simp only [blockOf]
  have h1 : s * B + (T - s * B) = T := by omega
  rw [ofFn_drop_split σ h1]
  have hk : B ≤ T - s * B := by omega
  rw [ofFn_take_split (fun j : Fin (T - s * B) => σ ⟨s * B + (j : ℕ), by omega⟩) hk]

/-- Per-block fail count: among `B`-bit coin blocks, those failing to yield a
verified divisor of composite `m` number at most `2^B / 3`. -/
private theorem block_fail_card (S : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (h1 : ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ))
    (m : ℕ) (hm2 : 2 ≤ m) (hmp : ¬ m.Prime) (B : ℕ)
    (hBm : q₁.eval (enc m).length ≤ B) :
    (Finset.univ.filter (fun ω : Fin B → Bool =>
          let d := valBE (S (enc m ++ (List.ofFn ω).take (q₁.eval (enc m).length)));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3
      ≤ 2 ^ B := by
  classical
  have hab : q₁.eval (enc m).length + (B - q₁.eval (enc m).length) = B := by omega
  have hbr : ∀ σ : Fin B → Bool,
      (let d := valBE (S (enc m ++ (List.ofFn σ).take (q₁.eval (enc m).length)));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m)) ↔
      (let d := valBE (S (enc m ++ List.ofFn
            ((splitPt Bool (q₁.eval (enc m).length) (B - q₁.eval (enc m).length) B hab).toFun σ).1));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m)) := by
    intro σ
    have ht1 : (List.ofFn σ).take (q₁.eval (enc m).length)
        = List.ofFn ((splitPt Bool (q₁.eval (enc m).length)
            (B - q₁.eval (enc m).length) B hab).toFun σ).1 := by
      rw [ofFn_take_split σ hBm]
      rfl
    rw [ht1]
  have hcard : (Finset.univ.filter (fun ω : Fin B → Bool =>
          let d := valBE (S (enc m ++ (List.ofFn ω).take (q₁.eval (enc m).length)));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
      = (Finset.univ.filter (fun f : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn f));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
        * Fintype.card (Fin (B - q₁.eval (enc m).length) → Bool) := by
    have hbij := card_filter_bij (splitPt Bool (q₁.eval (enc m).length)
        (B - q₁.eval (enc m).length) B hab)
      (fun p : (Fin (q₁.eval (enc m).length) → Bool) × (Fin (B - q₁.eval (enc m).length) → Bool) =>
        let d := valBE (S (enc m ++ List.ofFn p.1));
        ¬ (1 < d ∧ m % d = 0 ∧ d < m))
    have s1 : (Finset.univ.filter (fun ω : Fin B → Bool =>
          let d := valBE (S (enc m ++ (List.ofFn ω).take (q₁.eval (enc m).length)));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m)))
        = (Finset.univ.filter (fun σ : Fin B → Bool =>
          let d := valBE (S (enc m ++ List.ofFn
            ((splitPt Bool (q₁.eval (enc m).length) (B - q₁.eval (enc m).length) B hab).toFun σ).1));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))) :=
      Finset.filter_congr fun σ _ => hbr σ
    have s2 : (Finset.univ.filter (fun σ : Fin B → Bool =>
          let d := valBE (S (enc m ++ List.ofFn
            ((splitPt Bool (q₁.eval (enc m).length) (B - q₁.eval (enc m).length) B hab).toFun σ).1));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
        = (Finset.univ.filter (fun p : (Fin (q₁.eval (enc m).length) → Bool) ×
              (Fin (B - q₁.eval (enc m).length) → Bool) =>
            let d := valBE (S (enc m ++ List.ofFn p.1));
            ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card := hbij.symm
    have s3 : (Finset.univ.filter (fun p : (Fin (q₁.eval (enc m).length) → Bool) ×
              (Fin (B - q₁.eval (enc m).length) → Bool) =>
            let d := valBE (S (enc m ++ List.ofFn p.1));
            ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
        = (Finset.univ.filter (fun f : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn f));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
          * Fintype.card (Fin (B - q₁.eval (enc m).length) → Bool) :=
      card_filter_fst (fun f : Fin (q₁.eval (enc m).length) → Bool =>
        let d := valBE (S (enc m ++ List.ofFn f));
        ¬ (1 < d ∧ m % d = 0 ∧ d < m))
    exact (congrArg Finset.card s1).trans (s2.trans s3)
  have h2 := h1_fail_frac S q₁ h1 m hm2 hmp
  have hcardrest : Fintype.card (Fin (B - q₁.eval (enc m).length) → Bool)
      = 2 ^ (B - q₁.eval (enc m).length) := by simp
  have hexp : 2 ^ (q₁.eval (enc m).length) * 2 ^ (B - q₁.eval (enc m).length) = 2 ^ B := by
    rw [← Nat.pow_add, hab]
  rw [hcard, hcardrest]
  have h3 : (Finset.univ.filter (fun f : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn f));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 2 ^ (B - q₁.eval (enc m).length) * 3
      ≤ 2 ^ (q₁.eval (enc m).length) * 2 ^ (B - q₁.eval (enc m).length) := by
    have h4 : (Finset.univ.filter (fun f : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn f));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 2 ^ (B - q₁.eval (enc m).length) * 3
        = ((Finset.univ.filter (fun f : Fin (q₁.eval (enc m).length) → Bool =>
          let d := valBE (S (enc m ++ List.ofFn f));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3) * 2 ^ (B - q₁.eval (enc m).length) := by
      ring
    rw [h4]
    exact Nat.mul_le_mul_right _ h2
  exact le_trans h3 (le_of_eq hexp)

/-- The `i`-th `B`-bit block of a flat window string. -/
private def winBits (L B : ℕ) (f : Fin (L * B) → Bool) (i : Fin L) : Fin B → Bool :=
  fun j => f ⟨(i : ℕ) * B + (j : ℕ), by
    have h1 : (i : ℕ) < L := i.isLt
    have h2 : (j : ℕ) < B := j.isLt
    have h3 : (i : ℕ) * B + B ≤ L * B := by
      have h4 : ((i : ℕ) + 1) * B ≤ L * B := Nat.mul_le_mul_right B (by omega)
      rwa [Nat.add_mul, Nat.one_mul] at h4
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 ((i : ℕ) * B)) h3⟩

/-- Power form: `L` independent blocks under one predicate count as `|P| ^ L`. -/
private theorem win_power {B : ℕ} {Pb : (Fin B → Bool) → Prop} [DecidablePred Pb] :
    ∀ L : ℕ, (Finset.univ.filter (fun f : Fin (L * B) → Bool =>
        ∀ i, Pb (winBits L B f i))).card
      = (Finset.univ.filter Pb).card ^ L := by
  intro L
  induction L with
  | zero =>
    have huniv : (Finset.univ.filter (fun f : Fin (0 * B) → Bool =>
        ∀ i, Pb (winBits 0 B f i))) = Finset.univ := by
      ext f
      exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => i.elim0⟩)
        (Finset.mem_univ f)
    rw [huniv, Finset.card_univ]
    simp
  | succ L ih =>
    have heq : L * B + B = (L + 1) * B := by ring
    have hsplit : ∀ f : Fin ((L + 1) * B) → Bool,
        (∀ i, Pb (winBits (L + 1) B f i)) ↔
        ((∀ i : Fin L, Pb (winBits L B
            ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun f).1 i))
          ∧ Pb (winBits (L + 1) B f ⟨L, by omega⟩)) := by
      intro f
      constructor
      · intro hall
        exact ⟨fun i => hall ⟨(i : ℕ), by have := i.isLt; omega⟩,
          hall ⟨L, by omega⟩⟩
      · rintro ⟨h1, h2⟩ i
        rcases Nat.lt_or_ge (i : ℕ) L with hc | hc
        · have hi : i = ⟨(i : ℕ), by omega⟩ := by apply Fin.ext <;> simp <;> omega
          rw [hi]
          exact h1 ⟨(i : ℕ), by omega⟩
        · have hi : i = ⟨L, by omega⟩ := by apply Fin.ext <;> simp <;> omega
          rw [hi]
          exact h2
    have hprod : (Finset.univ.filter (fun f : Fin ((L + 1) * B) → Bool =>
            (∀ i : Fin L, Pb (winBits L B
                ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun f).1 i))
          ∧ Pb (winBits (L + 1) B f ⟨L, by omega⟩))).card
        = (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin B → Bool) =>
            (∀ i : Fin L, Pb (winBits L B p.1 i)) ∧ Pb p.2)).card := by
      have hbij := card_filter_bij (splitPt Bool (L * B) B ((L + 1) * B) heq)
        (fun p : (Fin (L * B) → Bool) × (Fin B → Bool) =>
          (∀ i : Fin L, Pb (winBits L B p.1 i)) ∧ Pb p.2)
      have s1 : (Finset.univ.filter (fun f : Fin ((L + 1) * B) → Bool =>
            (∀ i : Fin L, Pb (winBits L B
                ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun f).1 i))
          ∧ Pb (winBits (L + 1) B f ⟨L, by omega⟩)))
        = (Finset.univ.filter (fun x : Fin ((L + 1) * B) → Bool =>
            (∀ i : Fin L, Pb (winBits L B
                ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun x).1 i))
          ∧ Pb ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun x).2)) :=
        Finset.filter_congr fun f _ => Iff.rfl
      have s2 : (Finset.univ.filter (fun x : Fin ((L + 1) * B) → Bool =>
            (∀ i : Fin L, Pb (winBits L B
                ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun x).1 i))
          ∧ Pb ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun x).2)).card
        = (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin B → Bool) =>
            (∀ i : Fin L, Pb (winBits L B p.1 i)) ∧ Pb p.2)).card := hbij.symm
      exact (congrArg Finset.card s1).trans s2
    calc (Finset.univ.filter (fun f : Fin ((L + 1) * B) → Bool =>
            ∀ i, Pb (winBits (L + 1) B f i))).card
        = (Finset.univ.filter (fun f : Fin ((L + 1) * B) → Bool =>
            (∀ i : Fin L, Pb (winBits L B
                ((splitPt Bool (L * B) B ((L + 1) * B) heq).toFun f).1 i))
          ∧ Pb (winBits (L + 1) B f ⟨L, by omega⟩))).card :=
          congrArg Finset.card (Finset.filter_congr fun f _ => hsplit f)
      _ = (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin B → Bool) =>
            (∀ i : Fin L, Pb (winBits L B p.1 i)) ∧ Pb p.2)).card := hprod
      _ = (Finset.univ.filter (fun f : Fin (L * B) → Bool =>
            ∀ i, Pb (winBits L B f i))).card * (Finset.univ.filter (fun ω : Fin B → Bool =>
            Pb ω)).card :=
          card_filter_both (fun f : Fin (L * B) → Bool => ∀ i, Pb (winBits L B f i))
            (fun ω : Fin B → Bool => Pb ω)
      _ = (Finset.univ.filter Pb).card ^ L * (Finset.univ.filter Pb).card := by
          rw [ih]
      _ = (Finset.univ.filter Pb).card ^ (L + 1) := by rw [Nat.pow_succ]

/-- Window fail count: `L` independent blocks all failing number at most
`(2 ^ B / 3) ^ L`, i.e. `count * 3 ^ L ≤ 2 ^ (L * B)`. -/
private theorem window_fail_card (S : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (h1 : ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ))
    (m : ℕ) (hm2 : 2 ≤ m) (hmp : ¬ m.Prime) (B L : ℕ)
    (hBm : q₁.eval (enc m).length ≤ B) :
    (Finset.univ.filter (fun f : Fin (L * B) → Bool =>
          ∀ i : Fin L, let d := valBE (S (enc m ++
              (List.ofFn (winBits L B f i)).take (q₁.eval (enc m).length)));
            ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3 ^ L
      ≤ 2 ^ (L * B) := by
  classical
  have hb := block_fail_card S q₁ h1 m hm2 hmp B hBm
  have hp := win_power (Pb := fun ω : Fin B → Bool =>
      let d := valBE (S (enc m ++ (List.ofFn ω).take (q₁.eval (enc m).length)));
      ¬ (1 < d ∧ m % d = 0 ∧ d < m)) L
  have h3 : (Finset.univ.filter (fun ω : Fin B → Bool =>
          let d := valBE (S (enc m ++ (List.ofFn ω).take (q₁.eval (enc m).length)));
          ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card ^ L * 3 ^ L
      ≤ 2 ^ (L * B) := by
    have h4 : ((Finset.univ.filter (fun ω : Fin B → Bool =>
            let d := valBE (S (enc m ++ (List.ofFn ω).take (q₁.eval (enc m).length)));
            ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3) ^ L
        ≤ (2 ^ B) ^ L := Nat.pow_le_pow_left hb L
    rw [mul_pow, ← pow_mul, Nat.mul_comm B L] at h4
    exact h4
  rw [← hp] at h3
  exact h3


/-
### Chunk E2 (Batch 2): the fuel induction (union bound) and assembly.
-/

/-- `firstVer = none` means every retry failed. -/
private lemma firstVer_none_fail (S : List Bool → List Bool) (m : ℕ) (blk : ℕ → List Bool) :
    ∀ k, firstVer S m blk k = none → ∀ i < k,
      ¬ (1 < valBE (S (enc m ++ blk i)) ∧ m % valBE (S (enc m ++ blk i)) = 0
        ∧ valBE (S (enc m ++ blk i)) < m) := by
  intro k
  induction k with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro hnone i hi
    rcases Nat.lt_or_ge i k with hik | hge
    · simp only [firstVer] at hnone
      by_cases hc : 1 < valBE (S (enc m ++ blk k)) ∧ m % valBE (S (enc m ++ blk k)) = 0
          ∧ valBE (S (enc m ++ blk k)) < m
      · rw [if_pos hc] at hnone; simp at hnone
      · rw [if_neg hc] at hnone
        exact ih hnone i hik
    · have hik : i = k := by omega
      rw [hik]
      simp only [firstVer] at hnone
      by_cases hc : 1 < valBE (S (enc m ++ blk k)) ∧ m % valBE (S (enc m ++ blk k)) = 0
          ∧ valBE (S (enc m ++ blk k)) < m
      · rw [if_pos hc] at hnone; simp at hnone
      · rw [if_neg hc] at hnone
        exact hc

/-- Drop-prefix re-indexing: the run on `coins` from block-index `c` agrees with
the run on the shifted string from `c - c₀`. -/
private lemma facAux_shift (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L : ℕ)
    (coins : List Bool) :
    ∀ (fuel c₀ c : ℕ) (wl out : List ℕ), c₀ ≤ c →
      facAux S P q₁ B L (coins.drop (c₀ * L * B)) fuel (c - c₀) wl out
        = facAux S P q₁ B L coins fuel c wl out := by
  intro fuel
  induction fuel with
  | zero => intro c₀ c wl out _; rfl
  | succ fuel ih =>
    intro c₀ c wl out hc0
    obtain ⟨k, rfl⟩ : ∃ k, c = c₀ + k := ⟨c - c₀, by omega⟩
    have hk : c₀ + k - c₀ = k := by omega
    rw [hk]
    rcases wl with _ | ⟨m, rest⟩
    · rfl
    · have hblk : ∀ i, blockOf (coins.drop (c₀ * L * B)) (k * L + i) B
            = blockOf coins ((c₀ + k) * L + i) B := by
        intro i
        simp only [blockOf]
        have hsum : c₀ * L * B + (k * L + i) * B = ((c₀ + k) * L + i) * B := by ring
        rw [List.drop_drop, hsum]
      by_cases hpv : P (enc m) = [true]
      · simp only [facAux]
        rw [if_pos hpv, if_pos hpv]
        have hIH := ih c₀ (c₀ + k + 1) rest (m :: out) (by omega)
        rw [show c₀ + k + 1 = c₀ + (k + 1) from by ring, Nat.add_sub_cancel_left] at hIH
        exact hIH
      · simp only [facAux]
        rw [if_neg hpv, if_neg hpv]
        have hfv : firstVer S m (fun i => (blockOf (coins.drop (c₀ * L * B)) (k * L + i) B).take
              (q₁.eval (enc m).length)) L
            = firstVer S m (fun i => (blockOf coins ((c₀ + k) * L + i) B).take
              (q₁.eval (enc m).length)) L :=
          firstVer_congr S m (fun i _ => by rw [hblk i])
        rw [hfv]
        cases hfvm : firstVer S m (fun i => (blockOf coins ((c₀ + k) * L + i) B).take
              (q₁.eval (enc m).length)) L with
        | none => rfl
        | some d =>
          have hIH := ih c₀ (c₀ + k + 1) (d :: m / d :: rest) out (by omega)
          rw [show c₀ + k + 1 = c₀ + (k + 1) from by ring, Nat.add_sub_cancel_left] at hIH
          exact hIH

/-- The `c = 1` instance: the continuation re-indexes to the dropped string. -/
private lemma facAux_shift1 (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L : ℕ)
    (coins : List Bool) (fuel : ℕ) (wl out : List ℕ) :
    facAux S P q₁ B L coins fuel 1 wl out
      = facAux S P q₁ B L (coins.drop (L * B)) fuel 0 wl out := by
  have h := facAux_shift S P q₁ B L coins fuel 1 1 wl out (Nat.le_refl 1)
  rw [Nat.one_mul] at h
  exact h.symm

/-- `blockOf` only reads the first `s * B + B` bits. -/
private lemma blockOf_take_eq {l : List Bool} {s B k : ℕ} (hk : s * B + B ≤ k) :
    blockOf (l.take k) s B = blockOf l s B := by
  simp only [blockOf]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- The first `a` bits of a split-joined string are the first factor. -/
private lemma take_ofFn_splitPtJ {a c B' : ℕ} (h : a + c = B') (f : Fin a → Bool)
    (g : Fin c → Bool) :
    (List.ofFn (splitPtJ Bool a c B' h f g)).take a = List.ofFn f := by
  rw [ofFn_take_split (splitPtJ Bool a c B' h f g) (show a ≤ B' by omega)]
  exact congrArg List.ofFn (splitPtJ_splitPtL Bool a c B' h f g)

/-- Dropping the first `a` bits of a split-joined string leaves the second factor. -/
private lemma drop_ofFn_splitPtJ {a c B' : ℕ} (h : a + c = B') (f : Fin a → Bool)
    (g : Fin c → Bool) :
    (List.ofFn (splitPtJ Bool a c B' h f g)).drop a = List.ofFn g := by
  rw [ofFn_drop_split (splitPtJ Bool a c B' h f g) h]
  exact congrArg List.ofFn (splitPtJ_splitPtR Bool a c B' h f g)

/-- The `i`-th window block of the split-joined string is the `i`-th block of the
window factor. -/
private lemma blockOf_ofFn_splitPtJ_win {L B fuel : ℕ}
    (heq : L * B + fuel * L * B = (fuel + 1) * L * B)
    (f : Fin (L * B) → Bool) (g : Fin (fuel * L * B) → Bool) (i : Fin L) :
    blockOf (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B) ((fuel + 1) * L * B) heq f g))
        (0 * L + (i : ℕ)) B = List.ofFn (winBits L B f i) := by
  have hii : 0 * L + (i : ℕ) = (i : ℕ) := by rw [Nat.zero_mul, Nat.zero_add]
  have hle : (i : ℕ) * B + B ≤ L * B := by
    have h4 : ((i : ℕ) + 1) * B ≤ L * B := Nat.mul_le_mul_right B (by omega)
    rwa [Nat.add_mul, Nat.one_mul] at h4
  rw [hii, ← blockOf_take_eq (k := L * B) hle, take_ofFn_splitPtJ heq f g]
  exact blockOf_ofFn f hle

/-- The step-`c = 0` run splits: prime branch or verified split; the continuation
is bad over the rest-factor iff the re-indexed run is. -/
private def RestBad (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L fuel : ℕ)
    (m : ℕ) (rest out : List ℕ) (f : Fin (L * B) → Bool) (g : Fin (fuel * L * B) → Bool) : Prop :=
  (P (enc m) = [true] ∧ facAux S P q₁ B L (List.ofFn g) fuel 0 rest (m :: out) = [])
    ∨ (¬ (P (enc m) = [true]) ∧ ∃ d, firstVer S m
        (fun i => (blockOf (List.ofFn f) i B).take (q₁.eval (enc m).length)) L
        = some d ∧ facAux S P q₁ B L (List.ofFn g) fuel 0 (d :: m / d :: rest) out = [])

/-- The union bound as a fuel induction: bad coin functions for a `fuel`-step run
number at most `fuel` windows' worth. -/
private theorem P_bad (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (B L N : ℕ)
    (hP : ∀ m, P (enc m) = [decide m.Prime])
    (h1 : ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ))
    (hN : 2 ≤ N) :
    ∀ (fuel : ℕ) (wl out : List ℕ), Inv N fuel q₁ B wl out →
      (Finset.univ.filter (fun σ : Fin (fuel * L * B) → Bool =>
          facAux S P q₁ B L (List.ofFn σ) fuel 0 wl out = [])).card * 3 ^ L
        ≤ fuel * 2 ^ (fuel * L * B) := by
  intro fuel
  induction fuel with
  | zero =>
    intro wl out hinv
    have hlen : wl.length = 0 := by
      have h1' := Psi_ge_len wl hinv.2.2.1
      have h2' : 2 * Psi wl ≤ 0 + wl.length := hinv.2.2.2.2.2
      omega
    have hwl0 : wl = [] := by
      cases wl with
      | nil => rfl
      | cons x xs => simp at hlen
    subst hwl0
    have houtne : out ≠ [] := by
      intro h0
      have hprod := hinv.1
      rw [h0, List.prod_nil] at hprod
      simp at hprod
      omega
    have hemp : (Finset.univ.filter (fun σ : Fin (0 * L * B) → Bool =>
        facAux S P q₁ B L (List.ofFn σ) 0 0 [] out = [])) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hhrun => absurd hhrun
          (facAux_ne_nil S P q₁ B L (List.ofFn σ) hN 0 0 [] out hinv (Or.inl rfl)),
        fun hmem => (Finset.notMem_empty σ hmem).elim⟩
    rw [hemp, Finset.card_empty]
    omega
  | succ fuel ih =>
    intro wl out hinv
    classical
    rcases wl with _ | ⟨m, rest⟩
    · have houtne : out ≠ [] := by
        intro h0
        have hprod := hinv.1
        rw [h0, List.prod_nil] at hprod
        simp at hprod
        omega
      have hemp : (Finset.univ.filter (fun σ : Fin ((fuel + 1) * L * B) → Bool =>
          facAux S P q₁ B L (List.ofFn σ) (fuel + 1) 0 [] out = [])) = ∅ := by
        ext σ
        simp [facAux_ne_nil S P q₁ B L (List.ofFn σ) hN (fuel + 1) 0 [] out hinv (Or.inr rfl)]
      rw [hemp, Finset.card_empty]
      omega
    · have hm2 : 2 ≤ m := hinv.2.2.1 m (List.mem_cons_self)
      have hBm : q₁.eval (enc m).length ≤ B := hinv.2.2.2.2.1 m (List.mem_cons_self)
      have heq : L * B + fuel * L * B = (fuel + 1) * L * B := by ring
      -- flat coin space ↔ window × rest:
      have hF1 : (Finset.univ.filter (fun σ : Fin ((fuel + 1) * L * B) → Bool =>
              facAux S P q₁ B L (List.ofFn σ) (fuel + 1) 0 (m :: rest) out = []))
          = (Finset.univ.filter (fun σ : Fin ((fuel + 1) * L * B) → Bool =>
              facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                ((fuel + 1) * L * B) heq
                (splitPtL Bool (L * B) (fuel * L * B) ((fuel + 1) * L * B) heq σ)
                (splitPtR Bool (L * B) (fuel * L * B) ((fuel + 1) * L * B) heq σ)))
                (fuel + 1) 0 (m :: rest) out = [])) :=
        Finset.filter_congr fun σ _ => by rw [splitPt_splitPtL]
      have hbij := card_filter_bij (splitPt Bool (L * B) (fuel * L * B) ((fuel + 1) * L * B) heq)
        (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
          facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
            ((fuel + 1) * L * B) heq p.1 p.2)) (fuel + 1) 0 (m :: rest) out = [])
      have hcardeq : (Finset.univ.filter (fun σ : Fin ((fuel + 1) * L * B) → Bool =>
              facAux S P q₁ B L (List.ofFn σ) (fuel + 1) 0 (m :: rest) out = [])).card
          = (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                ((fuel + 1) * L * B) heq p.1 p.2)) (fuel + 1) 0 (m :: rest) out = [])).card :=
        (congrArg Finset.card hF1).trans hbij.symm
      -- shared counting machinery (independent of primality of m):
      have hE : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              RestBad S P q₁ B L fuel m rest out p.1 p.2)).card
          = ∑ f ∈ Finset.univ, ((Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
              RestBad S P q₁ B L fuel m rest out f g)).card) := by
        have h1g := card_filter_graph (fun _ : Fin (L * B) → Bool => True)
          (fun (f : Fin (L * B) → Bool) (g : Fin (fuel * L * B) → Bool) =>
            RestBad S P q₁ B L fuel m rest out f g)
        rw [show (Finset.univ.filter (fun _ : Fin (L * B) → Bool => True)) = Finset.univ
            from by simp] at h1g
        have hcongr : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) ×
                  (Fin (fuel * L * B) → Bool) =>
                (fun _ : Fin (L * B) → Bool => True) p.1 ∧
                  (fun (f : Fin (L * B) → Bool) (g : Fin (fuel * L * B) → Bool) =>
                    RestBad S P q₁ B L fuel m rest out f g) p.1 p.2))
            = (Finset.univ.filter (fun p : (Fin (L * B) → Bool) ×
                  (Fin (fuel * L * B) → Bool) =>
                RestBad S P q₁ B L fuel m rest out p.1 p.2)) :=
          Finset.filter_congr fun p _ => by simp
        rw [hcongr] at h1g
        exact h1g
      have hkey : ∀ f : Fin (L * B) → Bool,
          ((Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
              RestBad S P q₁ B L fuel m rest out f g)).card) * 3 ^ L
            ≤ fuel * 2 ^ (fuel * L * B) := by
        intro f
        by_cases hpm : P (enc m) = [true]
        · have hrw : (Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                RestBad S P q₁ B L fuel m rest out f g))
              = (Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                facAux S P q₁ B L (List.ofFn g) fuel 0 rest (m :: out) = [])) := by
            ext g
            simp [RestBad, hpm]
          rw [hrw]
          have hmpr : m.Prime := by
            have h := hP m
            have hd : (decide m.Prime : Bool) = true := by
              have h1' : [decide m.Prime] = [true] := by rw [← h, hpm]
              cases hgo : (decide m.Prime : Bool) with
              | false => rw [hgo] at h1'; simp at h1'
              | true => rfl
            exact of_decide_eq_true hd
          exact ih rest (m :: out) (inv_prime_step hinv hmpr)
        · cases hfv : firstVer S m (fun i => (blockOf (List.ofFn f) i B).take
              (q₁.eval (enc m).length)) L with
          | none =>
            have hfalse : (Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                RestBad S P q₁ B L fuel m rest out f g)) = ∅ := by
              ext g
              simp [RestBad, hpm, hfv]
            rw [hfalse, Finset.card_empty]
            omega
          | some d =>
            obtain ⟨hd1, hdmod, hdlt⟩ := firstVer_spec S m (fun i =>
              (blockOf (List.ofFn f) i B).take (q₁.eval (enc m).length)) L d hfv
            have hinv2 := inv_split_step hinv hd1 hdlt hdmod
            have hsubg : (Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                  RestBad S P q₁ B L fuel m rest out f g))
                ⊆ (Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                  facAux S P q₁ B L (List.ofFn g) fuel 0 (d :: m / d :: rest) out = [])) := by
              intro g hg
              obtain ⟨-, hR⟩ := Finset.mem_filter.mp hg
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hR with ⟨hcon, -⟩ | ⟨-, ⟨d', hfv', hbad'⟩⟩
              · exact absurd hcon hpm
              · have hde : d' = d := by
                  rw [hfv] at hfv'
                  exact (Option.some.inj hfv').symm
                rw [hde] at hbad'
                exact hbad'
            calc ((Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                    RestBad S P q₁ B L fuel m rest out f g)).card) * 3 ^ L
                ≤ (Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                  facAux S P q₁ B L (List.ofFn g) fuel 0 (d :: m / d :: rest) out = [])).card
                    * 3 ^ L :=
                  Nat.mul_le_mul_right _ (Finset.card_le_card hsubg)
              _ ≤ fuel * 2 ^ (fuel * L * B) := ih (d :: m / d :: rest) out hinv2
      have hCE : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              RestBad S P q₁ B L fuel m rest out p.1 p.2)).card * 3 ^ L
          ≤ 2 ^ (L * B) * fuel * 2 ^ (fuel * L * B) := by
        have hcW : (Finset.univ : Finset (Fin (L * B) → Bool)).card = 2 ^ (L * B) := by simp
        calc (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                RestBad S P q₁ B L fuel m rest out p.1 p.2)).card * 3 ^ L
            = ∑ f ∈ Finset.univ, ((Finset.univ.filter (fun g : Fin (fuel * L * B) → Bool =>
                RestBad S P q₁ B L fuel m rest out f g)).card * 3 ^ L) := by
              rw [hE, Finset.sum_mul]
          _ ≤ ∑ f ∈ Finset.univ, (fuel * 2 ^ (fuel * L * B)) :=
              Finset.sum_le_sum fun f _ => hkey f
          _ = (Finset.univ : Finset (Fin (L * B) → Bool)).card * (fuel * 2 ^ (fuel * L * B)) := by
              rw [Finset.sum_const]; simp
          _ = 2 ^ (L * B) * fuel * 2 ^ (fuel * L * B) := by rw [hcW]; ring
      have hWRf : 2 ^ (L * B) * fuel * 2 ^ (fuel * L * B)
          = fuel * 2 ^ ((fuel + 1) * L * B) := by
        have h9 : 2 ^ (L * B) * fuel * 2 ^ (fuel * L * B)
            = (2 ^ (L * B) * 2 ^ (fuel * L * B)) * fuel := by ring
        rw [h9, ← Nat.pow_add, heq]
        ring
      by_cases hmpr : m.Prime
      · -- PRIME: every run takes the prime branch; only the rest-factor matters.
        have hpm : P (enc m) = [true] := by
          have h := hP m
          rw [h]
          simp [hmpr]
        have hsub : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                ((fuel + 1) * L * B) heq p.1 p.2)) (fuel + 1) 0 (m :: rest) out = []))
            ⊆ (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              RestBad S P q₁ B L fuel m rest out p.1 p.2)) := by
          intro p hp
          obtain ⟨-, hrun⟩ := Finset.mem_filter.mp hp
          obtain ⟨f, g⟩ := p
          have hstep : facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                  ((fuel + 1) * L * B) heq f g)) (fuel + 1) 0 (m :: rest) out
              = facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                  ((fuel + 1) * L * B) heq f g)) fuel 1 rest (m :: out) := by
            simp only [facAux]
            rw [if_pos hpm]
          rw [hstep, facAux_shift1 S P q₁ B L _ fuel rest (m :: out),
            drop_ofFn_splitPtJ heq f g] at hrun
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hpm, hrun⟩⟩
        rw [hcardeq]
        calc (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                  ((fuel + 1) * L * B) heq p.1 p.2)) (fuel + 1) 0 (m :: rest) out = [])).card
                * 3 ^ L
            ≤ (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                RestBad S P q₁ B L fuel m rest out p.1 p.2)).card * 3 ^ L :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
          _ ≤ 2 ^ (L * B) * fuel * 2 ^ (fuel * L * B) := hCE
          _ = fuel * 2 ^ ((fuel + 1) * L * B) := hWRf
          _ ≤ (fuel + 1) * 2 ^ ((fuel + 1) * L * B) :=
              Nat.mul_le_mul_right _ (Nat.le_succ fuel)
      · -- COMPOSITE: fail-window bound (item 5) + rest-bound.
        have hpm' : ¬ (P (enc m) = [true]) := by
          intro hcon
          have h := hP m
          rw [h] at hcon
          cases hgo : (decide m.Prime : Bool) with
          | false => rw [hgo] at hcon; simp at hcon
          | true => exact hmpr (of_decide_eq_true hgo)
        have hsub2 : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) ×
                (Fin (fuel * L * B) → Bool) =>
              facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                ((fuel + 1) * L * B) heq p.1 p.2)) (fuel + 1) 0 (m :: rest) out = []))
            ⊆ (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B p.1 i)).take
                (q₁.eval (enc m).length)));
                ¬ (1 < d ∧ m % d = 0 ∧ d < m))) ∪
              (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
              RestBad S P q₁ B L fuel m rest out p.1 p.2)) := by
          intro p hp
          obtain ⟨-, hrun⟩ := Finset.mem_filter.mp hp
          obtain ⟨f, g⟩ := p
          by_cases hpm : P (enc m) = [true]
          · exact absurd hpm hpm'
          · have hstep2 : facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                  ((fuel + 1) * L * B) heq f g)) (fuel + 1) 0 (m :: rest) out
                = (match firstVer S m (fun i => (blockOf (List.ofFn (splitPtJ Bool (L * B)
                      (fuel * L * B) ((fuel + 1) * L * B) heq f g)) (0 * L + i) B).take
                    (q₁.eval (enc m).length)) L with
                  | none => ([] : List ℕ)
                  | some d => facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B)
                      (fuel * L * B) ((fuel + 1) * L * B) heq f g)) fuel (0 + 1)
                      (d :: m / d :: rest) out) := by
              simp only [facAux]
              rw [if_neg hpm]
            rw [hstep2] at hrun
            cases hfv : firstVer S m (fun i => (blockOf (List.ofFn (splitPtJ Bool (L * B)
                  (fuel * L * B) ((fuel + 1) * L * B) heq f g)) (0 * L + i) B).take
                (q₁.eval (enc m).length)) L with
            | none =>
              refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
              intro i'
              have hin := firstVer_none_fail S m (fun i => (blockOf (List.ofFn (splitPtJ Bool
                  (L * B) (fuel * L * B) ((fuel + 1) * L * B) heq f g)) (0 * L + i) B).take
                (q₁.eval (enc m).length)) L hfv (i' : ℕ) (by have := i'.isLt; omega)
              have hb := blockOf_ofFn_splitPtJ_win heq f g i'
              rw [hb] at hin
              exact hin
            | some d =>
              rw [hfv] at hrun
              have hrun' : facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B)
                  (fuel * L * B) ((fuel + 1) * L * B) heq f g)) fuel 1 (d :: m / d :: rest) out
                  = [] := hrun
              rw [facAux_shift1 S P q₁ B L _ fuel (d :: m / d :: rest) out,
                drop_ofFn_splitPtJ heq f g] at hrun'
              refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
              refine Or.inr ⟨hpm', d, ?_, hrun'⟩
              have hbr : ∀ i (hi : i < L), blockOf (List.ofFn (splitPtJ Bool (L * B)
                  (fuel * L * B) ((fuel + 1) * L * B) heq f g)) (0 * L + i) B
                  = blockOf (List.ofFn f) i B := by
                intro i hi
                have hle : i * B + B ≤ L * B := by
                  have h4 : (i + 1) * B ≤ L * B := Nat.mul_le_mul_right B (by omega)
                  rwa [Nat.add_mul, Nat.one_mul] at h4
                rw [blockOf_ofFn_splitPtJ_win heq f g ⟨i, hi⟩]
                exact (blockOf_ofFn f hle).symm
              have hfvw : firstVer S m (fun i => (blockOf (List.ofFn f) i B).take
                  (q₁.eval (enc m).length)) L
                  = firstVer S m (fun i => (blockOf (List.ofFn (splitPtJ Bool (L * B)
                      (fuel * L * B) ((fuel + 1) * L * B) heq f g)) (0 * L + i) B).take
                    (q₁.eval (enc m).length)) L :=
                firstVer_congr S m (fun i hi => by rw [hbr i hi])
              rw [hfvw]
              exact hfv
        have hAcard : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) ×
                (Fin (fuel * L * B) → Bool) =>
              ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B p.1 i)).take
                (q₁.eval (enc m).length)));
                ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
            = (Finset.univ.filter (fun f : Fin (L * B) → Bool =>
              ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B f i)).take
                (q₁.eval (enc m).length)));
                ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
              * Fintype.card (Fin (fuel * L * B) → Bool) :=
          card_filter_fst (fun f : Fin (L * B) → Bool =>
            ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B f i)).take
              (q₁.eval (enc m).length)));
              ¬ (1 < d ∧ m % d = 0 ∧ d < m))
        have hcR : Fintype.card (Fin (fuel * L * B) → Bool) = 2 ^ (fuel * L * B) := by simp
        have hwf := window_fail_card S q₁ h1 m hm2 hmpr B L hBm
        have hCA : (Finset.univ.filter (fun p : (Fin (L * B) → Bool) ×
                (Fin (fuel * L * B) → Bool) =>
              ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B p.1 i)).take
                (q₁.eval (enc m).length)));
                ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3 ^ L
            ≤ 2 ^ (L * B) * 2 ^ (fuel * L * B) := by
          rw [hAcard, hcR]
          have hre : (Finset.univ.filter (fun f : Fin (L * B) → Bool =>
              ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B f i)).take
                (q₁.eval (enc m).length)));
                ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 2 ^ (fuel * L * B) * 3 ^ L
              = ((Finset.univ.filter (fun f : Fin (L * B) → Bool =>
              ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B f i)).take
                (q₁.eval (enc m).length)));
                ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3 ^ L) * 2 ^ (fuel * L * B) := by ring
          rw [hre]
          exact Nat.mul_le_mul_right _ hwf
        have hWR : 2 ^ (L * B) * 2 ^ (fuel * L * B) = 2 ^ ((fuel + 1) * L * B) := by
          rw [show 2 ^ (L * B) * 2 ^ (fuel * L * B) = 2 ^ (L * B + fuel * L * B)
              from (Nat.pow_add (2 : ℕ) (L * B) (fuel * L * B)).symm, heq]
        rw [hcardeq]
        calc (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                facAux S P q₁ B L (List.ofFn (splitPtJ Bool (L * B) (fuel * L * B)
                  ((fuel + 1) * L * B) heq p.1 p.2)) (fuel + 1) 0 (m :: rest) out = [])).card
                * 3 ^ L
            ≤ ((Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B p.1 i)).take
                  (q₁.eval (enc m).length)));
                  ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card
                  + (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                RestBad S P q₁ B L fuel m rest out p.1 p.2)).card) * 3 ^ L := by
              refine Nat.mul_le_mul_right _ ?_
              exact le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
          _ = (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                ∀ i : Fin L, let d := valBE (S (enc m ++ (List.ofFn (winBits L B p.1 i)).take
                  (q₁.eval (enc m).length)));
                  ¬ (1 < d ∧ m % d = 0 ∧ d < m))).card * 3 ^ L
                + (Finset.univ.filter (fun p : (Fin (L * B) → Bool) × (Fin (fuel * L * B) → Bool) =>
                RestBad S P q₁ B L fuel m rest out p.1 p.2)).card * 3 ^ L := by
              rw [Nat.add_mul]
          _ ≤ 2 ^ (L * B) * 2 ^ (fuel * L * B) + 2 ^ (L * B) * fuel * 2 ^ (fuel * L * B) :=
              Nat.add_le_add hCA hCE
          _ = 2 ^ ((fuel + 1) * L * B) + fuel * 2 ^ ((fuel + 1) * L * B) := by
              rw [hWR, hWRf]
          _ = (fuel + 1) * 2 ^ ((fuel + 1) * L * B) := by ring

/-- Numeric closer: the fuel budget is a third of a window-cube. -/
private lemma fuel_le_pow : ∀ n : ℕ, 2 ≤ n → (2 * n + 2) * 3 ≤ 3 ^ (n + 1) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rcases Nat.lt_or_ge n 1 with hn1 | hn1
      · omega
      · have hn1e : n = 1 := by omega
        subst hn1e
        decide
    · have ihn := ih (by omega)
      rw [Nat.pow_succ]
      have h2 : 3 * ((2 * n + 2) * 3) ≤ 3 * 3 ^ (n + 1) := Nat.mul_le_mul_left _ ihn
      have h3 : (2 * (n + 1) + 2) * 3 ≤ 3 * ((2 * n + 2) * 3) := by omega
      omega

/-- Final assembly: with `fuel := 2n+2`, `L := n+1`, `B := q₁.eval (enc N).length`,
the good coin functions are at least a third of the space. -/
private theorem fip_bound (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (hP : ∀ m, P (enc m) = [decide m.Prime])
    (h1 : ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ))
    (N n : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n) (hlen : (enc N).length ≤ 2 * n + 2) :
    2 * 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length)
      ≤ 3 * ((Finset.univ \ Finset.univ.filter (fun σ :
          Fin ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length) → Bool =>
          facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card) := by
  classical
  have hinv : Inv N (2 * n + 2) q₁ (q₁.eval (enc N).length) [N] [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.prod_cons, List.prod_nil]
    · intro p hp; simp at hp
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h0
      · exact hN
      · simp at h0
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h0
      · exact Nat.le_refl _
      · simp at h0
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h0
      · exact Nat.le_refl _
      · simp at h0
    · have hPsi : Psi [N] = Om N := by simp [Psi]
      have hOm : 2 ^ Om N ≤ N := two_pow_Om_le (by omega)
      have hOmsize : Om N < N.size := size_two_pow_le hOm
      have hsize : N.size ≤ n := by
        have h2 : (enc N).length ≤ 2 * n + 2 := hlen
        simp only [length_enc, Nat.size_eq_bits_len] at h2
        omega
      rw [hPsi]
      simp only [List.length_cons]
      omega
  have hpbad := P_bad S P q₁ (q₁.eval (enc N).length) (n + 1) N hP h1 hN (2 * n + 2) [N] [] hinv
  have hfuel : (2 * n + 2) * 3 ≤ 3 ^ (n + 1) := fuel_le_pow n hn2
  have hBad3 : (Finset.univ.filter (fun σ : Fin ((2 * n + 2) * (n + 1) *
          q₁.eval (enc N).length) → Bool =>
        facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card * 3
      ≤ 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length) := by
    have h5 : ((Finset.univ.filter (fun σ : Fin ((2 * n + 2) * (n + 1) *
            q₁.eval (enc N).length) → Bool =>
          facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card * 3)
          * 3 ^ (n + 1)
        ≤ ((2 * n + 2) * 3) * 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length) := by
      have h6 := Nat.mul_le_mul_left 3 hpbad
      have h8 : ((Finset.univ.filter (fun σ : Fin ((2 * n + 2) * (n + 1) *
              q₁.eval (enc N).length) → Bool =>
            facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card * 3)
            * 3 ^ (n + 1)
          = 3 * ((Finset.univ.filter (fun σ : Fin ((2 * n + 2) * (n + 1) *
              q₁.eval (enc N).length) → Bool =>
            facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card
            * 3 ^ (n + 1)) := by ring
      have h9 : ((2 * n + 2) * 3) * 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length)
          = 3 * ((2 * n + 2) * 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length)) := by ring
      rw [h8, h9]
      exact h6
    have h10 : ((2 * n + 2) * 3) * 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length)
        ≤ 3 ^ (n + 1) * 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length) :=
      Nat.mul_le_mul_right _ hfuel
    have h11 : ((Finset.univ.filter (fun σ : Fin ((2 * n + 2) * (n + 1) *
            q₁.eval (enc N).length) → Bool =>
          facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card * 3)
          * 3 ^ (n + 1)
        ≤ 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length) * 3 ^ (n + 1) :=
      le_trans (le_trans h5 h10) (by rw [Nat.mul_comm])
    exact Nat.le_of_mul_le_mul_right h11 (by positivity)
  -- the complement:
  have hcomp : ((Finset.univ \ Finset.univ.filter (fun σ :
          Fin ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length) → Bool =>
          facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card)
      = 2 ^ ((2 * n + 2) * (n + 1) * q₁.eval (enc N).length)
        - (Finset.univ.filter (fun σ : Fin ((2 * n + 2) * (n + 1) *
            q₁.eval (enc N).length) → Bool =>
          facAux S P q₁ (q₁.eval (enc N).length) (n + 1) (List.ofFn σ) (2 * n + 2) 0 [N] [] = [])).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    simp
  rw [hcomp]
  omega

/-! ### Chunk F: the machine (stage F) — facAux as a polytime TM2 computation

The outer fold runs over `w ++ w ++ w` (always at least `2 * parseM w + 2`
elements, so the fuel cap freezes the state before the list runs out);
the retry scan is a nested fold over the same triple with a window cap. -/

/-- The statement's `enc`, as a plain function we can machine-certify. -/
private def encW (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

private theorem encW_eq (n : ℕ) : encW n = enc n := rfl

private theorem isPolyTime_bits : IsPolyTime (fun n : ℕ => Nat.bits n) := by
  have h := isPolyTime_encNat
  have heq : (fun n : ℕ => Nat.bits n) =
      (fun n : ℕ => (Computability.encodeNat n : List Bool)) :=
    funext (fun n => (encodeNat_eq_bits n).symm)
  exact heq ▸ h

private theorem isPolyTime_encW : IsPolyTime (fun n : ℕ => encW n) := by
  have hStep : IsPolyTime (fun b : Bool => [true, b]) := by
    have h1 : IsPolyTime (fun b : Bool => ([true], [b])) :=
      isPolyTime_pair (isPolyTime_const [true]) isPolyTime_singleton
    exact isPolyTime_comp (f := fun b : Bool => ([true], [b]))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2) h1 isPolyTime_append
  have hFlat : IsPolyTime (fun n : ℕ => (Nat.bits n).flatMap (fun b => [true, b])) :=
    isPolyTime_comp isPolyTime_bits (isPolyTime_flatMap hStep)
  have hPair : IsPolyTime (fun n : ℕ =>
      ((Nat.bits n).flatMap (fun b => [true, b]), [false, false])) :=
    isPolyTime_pair hFlat (isPolyTime_const [false, false])
  exact isPolyTime_comp (f := fun n : ℕ =>
      ((Nat.bits n).flatMap (fun b => [true, b]), [false, false]))
    (g := fun p : List Bool × List Bool => p.1 ++ p.2) hPair isPolyTime_append

private theorem isPolyTime_pow : ∀ (k : ℕ), IsPolyTime (fun n : ℕ => n ^ k) := by
  intro k
  induction k with
  | zero =>
    have heq : (fun n : ℕ => n ^ 0) = (fun _ : ℕ => (1 : ℕ)) := funext (fun n => Nat.pow_zero n)
    exact heq ▸ isPolyTime_const 1
  | succ k ih =>
    have h1 : IsPolyTime (fun n : ℕ => (n ^ k, n)) := isPolyTime_pair ih isPolyTime_id
    have h2 := isPolyTime_comp h1 isPolyTime_mulNat
    have heq : (fun n : ℕ => n ^ k * n) = (fun n : ℕ => n ^ (k + 1)) :=
      funext (fun n => (Nat.pow_succ n k).symm)
    exact heq ▸ h2

private theorem isPolyTime_polyEval (p : Polynomial ℕ) :
    IsPolyTime (fun n : ℕ => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have h1 : IsPolyTime (fun n : ℕ => (p.eval n, q.eval n)) :=
      isPolyTime_pair ihp ihq
    have h2 := isPolyTime_comp h1 isPolyTime_addNat
    have heq : (fun n : ℕ => p.eval n + q.eval n) = (fun n : ℕ => (p + q).eval n) := by
      funext n; rw [Polynomial.eval_add]
    exact heq ▸ h2
  | monomial n c =>
    have h1 : IsPolyTime (fun m : ℕ => (c, m ^ n)) :=
      isPolyTime_pair (isPolyTime_const c) (isPolyTime_pow n)
    have h2 := isPolyTime_comp h1 isPolyTime_mulNat
    have heq : (fun m : ℕ => c * m ^ n) = (fun m : ℕ => (Polynomial.monomial n c).eval m) :=
      by funext m; rw [Polynomial.eval_monomial]
    exact heq ▸ h2

/-! #### F1: the `enc`-prefix parser (a foldl over the input word itself) -/

private def pStepC (st : List Bool × Bool × Bool) (b : Bool) : List Bool × Bool × Bool :=
  if st.2.2 then st
  else if st.2.1 then (b :: st.1, false, false)
  else if b then (st.1, true, false)
  else (st.1, true, true)

/-- Parser state: bits read so far (MSB-first, i.e. reversed), a phase flag
(`false` = expect the `true` marker, `true` = collect this bit), done flag. -/
private def pFold (w : List Bool) : List Bool × Bool × Bool :=
  w.foldl (fun st b => pStepC st b) ([], false, false)

private def parseLst (w : List Bool) : List Bool := (pFold w).1

/-- The number the leading `enc` block encodes. -/
private def parseN (w : List Bool) : ℕ := valBE (parseLst w)

/-- The length of the leading `enc` block. -/
private def parseM (w : List Bool) : ℕ := 2 * (parseLst w).length + 2

private lemma pStepC_len (st : List Bool × Bool × Bool) (b : Bool) :
    (pStepC st b).1.length ≤ st.1.length + 1 := by
  unfold pStepC
  split_ifs <;> simp_all <;> omega

/-- The parser's bit list never outgrows the consumed prefix. -/
private lemma pFold_lst_len : ∀ (l : List Bool) (st : List Bool × Bool × Bool),
    ((l.foldl (fun st b => pStepC st b) st).1).length
      ≤ st.1.length + l.length := by
  intro l
  induction l with
  | nil => intro st; simp
  | cons b l ih =>
    intro st
    simp only [List.foldl_cons]
    have h1 := pStepC_len st b
    have h2 := ih (pStepC st b)
    have h3 : (b :: l).length = l.length + 1 := rfl
    omega

/-! #### F3: indexed take/drop over `List Bool` (ported from R2 — not exported by OMAFipLib) -/

private def takeStep (j : ℕ) (acc : List Bool) (b : Bool) : ℕ × List Bool :=
  if decide (j = 0) then (0, acc) else (j - 1, acc ++ [b])
lemma takeStep_zero (acc : List Bool) (b : Bool) : takeStep 0 acc b = (0, acc) := by
  simp [takeStep]
lemma takeStep_succ (j : ℕ) (acc : List Bool) (b : Bool) :
    takeStep (j + 1) acc b = (j, acc ++ [b]) := by
  simp [takeStep]
private lemma foldl_take_acc : ∀ (t : List Bool) (j : ℕ) (acc : List Bool),
    (t.foldl (fun (st : ℕ × List Bool) (g : Bool) => takeStep st.1 st.2 g) (j, acc)).2
      = acc ++ t.take j := by
  intro t
  induction t with
  | nil => intro j acc; simp
  | cons b t' ih =>
    intro j acc
    show (t'.foldl (fun (st : ℕ × List Bool) (g : Bool) => takeStep st.1 st.2 g)
        (takeStep j acc b)).2 = acc ++ (b :: t').take j
    by_cases hj : j = 0
    · subst hj
      rw [takeStep_zero, ih 0 acc]
      simp
    · have hj1 : j - 1 + 1 = j := by omega
      rw [← hj1, takeStep_succ (j - 1) acc b, ih (j - 1) (acc ++ [b])]
      have htk : (b :: t').take (j - 1 + 1) = b :: t'.take (j - 1) := rfl
      rw [htk]
      simp
private lemma take_foldl_size (t : List Bool) : ∀ (j : ℕ) (acc : List Bool),
    (t.foldl (fun (st : ℕ × List Bool) (g : Bool) => takeStep st.1 st.2 g) (j, acc)).1 ≤ j ∧
    (t.foldl (fun (st : ℕ × List Bool) (g : Bool) => takeStep st.1 st.2 g) (j, acc)).2.length
      ≤ acc.length + t.length := by
  induction t with
  | nil => intro j acc; simp
  | cons b t' ih =>
    intro j acc
    show (t'.foldl (fun (st : ℕ × List Bool) (g : Bool) => takeStep st.1 st.2 g)
        (takeStep j acc b)).1 ≤ j ∧
      (t'.foldl (fun (st : ℕ × List Bool) (g : Bool) => takeStep st.1 st.2 g)
        (takeStep j acc b)).2.length ≤ acc.length + (b :: t').length
    by_cases hj : j = 0
    · subst hj
      rw [takeStep_zero]
      obtain ⟨h1, h2⟩ := ih 0 acc
      have hlen : (b :: t').length = t'.length + 1 := rfl
      exact ⟨h1, by omega⟩
    · have hj1 : j - 1 + 1 = j := by omega
      rw [← hj1, takeStep_succ (j - 1) acc b]
      obtain ⟨h1, h2⟩ := ih (j - 1) (acc ++ [b])
      have hacc : (acc ++ [b]).length = acc.length + 1 := by simp
      have hlen : (b :: t').length = t'.length + 1 := rfl
      exact ⟨by omega, by omega⟩
private theorem isPolyTime_listTake : IsPolyTime (fun p : ℕ × List Bool => p.2.take p.1) := by
  have hJ : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hOne : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => [q.2]) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_singleton
  have hApp : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.2 ++ [q.2]) :=
    isPolyTime_comp (isPolyTime_pair hAcc hOne) isPolyTime_append
  have hSub : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.1 - 1) :=
    isPolyTime_comp (isPolyTime_pair hJ (isPolyTime_const 1)) isPolyTime_subNat
  have hIsZ : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => decide (q.1.2.1 = 0)) :=
    isPolyTime_comp (isPolyTime_pair hJ (isPolyTime_const 0)) isPolyTime_eqNat
  have hStep : IsPolyTime (fun p : (ℕ × (ℕ × List Bool)) × Bool =>
      takeStep p.1.2.1 p.1.2.2 p.2) := by
    have heq : (fun p : (ℕ × (ℕ × List Bool)) × Bool =>
        takeStep p.1.2.1 p.1.2.2 p.2) =
        (fun p : (ℕ × (ℕ × List Bool)) × Bool =>
          if decide (p.1.2.1 = 0) then (0, p.1.2.2) else (p.1.2.1 - 1, p.1.2.2 ++ [p.2])) :=
      rfl
    exact heq ▸ isPolyTime_ite hIsZ
      (isPolyTime_pair (isPolyTime_const 0) hAcc) (isPolyTime_pair hSub hApp)
  have hInit : IsPolyTime (fun a : ℕ => (a, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun (b : ℕ × List Bool) (g : Bool) => takeStep b.1 b.2 g) (p.1, [])) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.C 5 * Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    show (bitEncode ((done.foldl (fun (b : ℕ × List Bool) (g : Bool) => takeStep b.1 b.2 g)
        (a, [])).1, (done.foldl (fun (b : ℕ × List Bool) (g : Bool) => takeStep b.1 b.2 g)
        (a, [])).2)).length ≤
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 1).eval
        (bitEncode (a, done ++ rem)).length
    obtain ⟨hle1, hle2⟩ := take_foldl_size done a []
    simp only [List.length_nil] at hle2
    have hmono := encodeNat_length_mono hle1
    simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_listBool_len,
      bitEncode_nat_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hProj := isPolyTime_comp hFold isPolyTime_snd
  have hEq : (fun p : ℕ × List Bool =>
      (p.2.foldl (fun (b : ℕ × List Bool) (g : Bool) => takeStep b.1 b.2 g) (p.1, [])).2) =
      (fun p : ℕ × List Bool => p.2.take p.1) := by
    funext p
    rw [foldl_take_acc p.2 p.1 [], List.nil_append]
  exact hEq ▸ hProj

private def dropStep (j : ℕ) (acc : List Bool) (b : Bool) : ℕ × List Bool :=
  if decide (j = 0) then (0, acc ++ [b]) else (j - 1, acc)
lemma dropStep_zero (acc : List Bool) (b : Bool) :
    dropStep 0 acc b = (0, acc ++ [b]) := by
  simp [dropStep]
lemma dropStep_succ (j : ℕ) (acc : List Bool) (b : Bool) :
    dropStep (j + 1) acc b = (j, acc) := by
  simp [dropStep]
private lemma foldl_drop_acc : ∀ (t : List Bool) (j : ℕ) (acc : List Bool),
    (t.foldl (fun (st : ℕ × List Bool) (g : Bool) => dropStep st.1 st.2 g) (j, acc)).2
      = acc ++ t.drop j := by
  intro t
  induction t with
  | nil => intro j acc; simp
  | cons b t' ih =>
    intro j acc
    show (t'.foldl (fun (st : ℕ × List Bool) (g : Bool) => dropStep st.1 st.2 g)
        (dropStep j acc b)).2 = acc ++ (b :: t').drop j
    by_cases hj : j = 0
    · subst hj
      rw [dropStep_zero, ih 0 (acc ++ [b]), List.drop_zero]
      simp
    · rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, hk⟩
      subst hk
      rw [dropStep_succ k acc b, ih k acc]
      rfl
private lemma drop_foldl_size (t : List Bool) : ∀ (j : ℕ) (acc : List Bool),
    (t.foldl (fun (st : ℕ × List Bool) (g : Bool) => dropStep st.1 st.2 g) (j, acc)).1 ≤ j ∧
    (t.foldl (fun (st : ℕ × List Bool) (g : Bool) => dropStep st.1 st.2 g) (j, acc)).2.length
      ≤ acc.length + t.length := by
  induction t with
  | nil => intro j acc; simp
  | cons b t' ih =>
    intro j acc
    show (t'.foldl (fun (st : ℕ × List Bool) (g : Bool) => dropStep st.1 st.2 g)
        (dropStep j acc b)).1 ≤ j ∧
      (t'.foldl (fun (st : ℕ × List Bool) (g : Bool) => dropStep st.1 st.2 g)
        (dropStep j acc b)).2.length ≤ acc.length + (b :: t').length
    by_cases hj : j = 0
    · subst hj
      rw [dropStep_zero]
      obtain ⟨h1, h2⟩ := ih 0 (acc ++ [b])
      have hacc : (acc ++ [b]).length = acc.length + 1 := by simp
      have hlen : (b :: t').length = t'.length + 1 := rfl
      exact ⟨h1, by omega⟩
    · have hj1 : j - 1 + 1 = j := by omega
      rw [← hj1, dropStep_succ (j - 1) acc b]
      obtain ⟨h1, h2⟩ := ih (j - 1) acc
      have hlen : (b :: t').length = t'.length + 1 := rfl
      exact ⟨by omega, by omega⟩
private theorem isPolyTime_listDrop : IsPolyTime (fun p : ℕ × List Bool => p.2.drop p.1) := by
  have hJ : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hOne : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => [q.2]) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_singleton
  have hApp : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.2 ++ [q.2]) :=
    isPolyTime_comp (isPolyTime_pair hAcc hOne) isPolyTime_append
  have hSub : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => q.1.2.1 - 1) :=
    isPolyTime_comp (isPolyTime_pair hJ (isPolyTime_const 1)) isPolyTime_subNat
  have hIsZ : IsPolyTime (fun q : (ℕ × (ℕ × List Bool)) × Bool => decide (q.1.2.1 = 0)) :=
    isPolyTime_comp (isPolyTime_pair hJ (isPolyTime_const 0)) isPolyTime_eqNat
  have hStep : IsPolyTime (fun p : (ℕ × (ℕ × List Bool)) × Bool =>
      dropStep p.1.2.1 p.1.2.2 p.2) := by
    have heq : (fun p : (ℕ × (ℕ × List Bool)) × Bool =>
        dropStep p.1.2.1 p.1.2.2 p.2) =
        (fun p : (ℕ × (ℕ × List Bool)) × Bool =>
          if decide (p.1.2.1 = 0) then (0, p.1.2.2 ++ [p.2]) else (p.1.2.1 - 1, p.1.2.2)) :=
      rfl
    exact heq ▸ isPolyTime_ite hIsZ
      (isPolyTime_pair (isPolyTime_const 0) hApp) (isPolyTime_pair hSub hAcc)
  have hInit : IsPolyTime (fun a : ℕ => (a, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun (b : ℕ × List Bool) (g : Bool) => dropStep b.1 b.2 g) (p.1, [])) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.C 5 * Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    show (bitEncode ((done.foldl (fun (b : ℕ × List Bool) (g : Bool) => dropStep b.1 b.2 g)
        (a, [])).1, (done.foldl (fun (b : ℕ × List Bool) (g : Bool) => dropStep b.1 b.2 g)
        (a, [])).2)).length ≤
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 1).eval
        (bitEncode (a, done ++ rem)).length
    obtain ⟨hle1, hle2⟩ := drop_foldl_size done a []
    simp only [List.length_nil] at hle2
    have hmono := encodeNat_length_mono hle1
    simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_listBool_len,
      bitEncode_nat_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hProj := isPolyTime_comp hFold isPolyTime_snd
  have hEq : (fun p : ℕ × List Bool =>
      (p.2.foldl (fun (b : ℕ × List Bool) (g : Bool) => dropStep b.1 b.2 g) (p.1, [])).2) =
      (fun p : ℕ × List Bool => p.2.drop p.1) := by
    funext p
    rw [foldl_drop_acc p.2 p.1 [], List.nil_append]
  exact hEq ▸ hProj

/-! #### F4: `drop` over `List ℕ` and `reverse` over `List ℕ` -/

private lemma bitEncN_len (n : ℕ) : (bitEncode n).length = n.size := by
  rw [bitEncode_nat_eq, encodeNat_eq_bits, Nat.size_eq_bits_len]

/-- Encoding length is additive over append. -/
private lemma bitEnc_append_len (l r : List ℕ) :
    (bitEncode (l ++ r)).length = (bitEncode l).length + (bitEncode r).length := by
  rw [bitEncode_append, List.length_append]

/-- The encoding of a dropped suffix never outgrows the encoding of the whole list. -/
private lemma bitEnc_drop_le (l r : List ℕ) (k : ℕ) :
    (bitEncode (l.drop k)).length ≤ (bitEncode (l ++ r)).length := by
  induction l generalizing k with
  | nil => simp [bitEncode_nil]
  | cons e t ih =>
    cases k with
    | zero =>
      rw [List.drop_zero, bitEnc_append_len]
      simp only [bitEncode_cons, List.length_append, length_delimit]
      omega
    | succ k =>
      have h1 : (e :: t).drop (k + 1) = t.drop k := rfl
      rw [h1, bitEnc_append_len]
      have h2 := ih k
      rw [bitEnc_append_len] at h2
      simp only [bitEncode_cons, List.length_append, length_delimit] at h2 ⊢
      omega

/-- Reversal preserves the encoding length. -/
private lemma bitEnc_reverse_len (l : List ℕ) :
    (bitEncode l.reverse).length = (bitEncode l).length := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rw [List.reverse_cons, bitEnc_append_len, ih, bitEncode_singleton,
      bitEncode_cons, List.length_append, length_delimit]
    omega

private def dropStepN (j : ℕ) (acc : List ℕ) (g : ℕ) : ℕ × List ℕ :=
  if decide (j = 0) then (0, acc ++ [g]) else (j - 1, acc)
private lemma dropStepN_zero (acc : List ℕ) (g : ℕ) :
    dropStepN 0 acc g = (0, acc ++ [g]) := by
  simp [dropStepN]
private lemma dropStepN_succ (j : ℕ) (acc : List ℕ) (g : ℕ) :
    dropStepN (j + 1) acc g = (j, acc) := by
  simp [dropStepN]
private lemma foldl_drop_accN : ∀ (t : List ℕ) (j : ℕ) (acc : List ℕ),
    (t.foldl (fun (st : ℕ × List ℕ) (g : ℕ) => dropStepN st.1 st.2 g) (j, acc)).2
      = acc ++ t.drop j := by
  intro t
  induction t with
  | nil => intro j acc; simp
  | cons b t' ih =>
    intro j acc
    show (t'.foldl (fun (st : ℕ × List ℕ) (g : ℕ) => dropStepN st.1 st.2 g)
        (dropStepN j acc b)).2 = acc ++ (b :: t').drop j
    by_cases hj : j = 0
    · subst hj
      rw [dropStepN_zero, ih 0 (acc ++ [b]), List.drop_zero]
      simp
    · rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, hk⟩
      subst hk
      rw [dropStepN_succ k acc b, ih k acc]
      rfl
private lemma drop_foldl_sizeN (t : List ℕ) : ∀ (j : ℕ) (acc : List ℕ),
    (t.foldl (fun (st : ℕ × List ℕ) (g : ℕ) => dropStepN st.1 st.2 g) (j, acc)).1 ≤ j ∧
    (t.foldl (fun (st : ℕ × List ℕ) (g : ℕ) => dropStepN st.1 st.2 g) (j, acc)).2.length
      ≤ acc.length + t.length := by
  induction t with
  | nil => intro j acc; simp
  | cons b t' ih =>
    intro j acc
    show (t'.foldl (fun (st : ℕ × List ℕ) (g : ℕ) => dropStepN st.1 st.2 g)
        (dropStepN j acc b)).1 ≤ j ∧
      (t'.foldl (fun (st : ℕ × List ℕ) (g : ℕ) => dropStepN st.1 st.2 g)
        (dropStepN j acc b)).2.length ≤ acc.length + (b :: t').length
    by_cases hj : j = 0
    · subst hj
      rw [dropStepN_zero]
      obtain ⟨h1, h2⟩ := ih 0 (acc ++ [b])
      have hacc : (acc ++ [b]).length = acc.length + 1 := by simp
      have hlen : (b :: t').length = t'.length + 1 := rfl
      exact ⟨h1, by omega⟩
    · have hj1 : j - 1 + 1 = j := by omega
      rw [← hj1, dropStepN_succ (j - 1) acc b]
      obtain ⟨h1, h2⟩ := ih (j - 1) acc
      have hlen : (b :: t').length = t'.length + 1 := rfl
      exact ⟨by omega, by omega⟩

private theorem isPolyTime_listDropN : IsPolyTime (fun p : ℕ × List ℕ => p.2.drop p.1) := by
  have hJ : IsPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => q.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hOne : IsPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => [q.2]) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_singleton
  have hApp : IsPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => q.1.2.2 ++ [q.2]) :=
    isPolyTime_comp (isPolyTime_pair hAcc hOne) isPolyTime_append
  have hSub : IsPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => q.1.2.1 - 1) :=
    isPolyTime_comp (isPolyTime_pair hJ (isPolyTime_const 1)) isPolyTime_subNat
  have hIsZ : IsPolyTime (fun q : (ℕ × (ℕ × List ℕ)) × ℕ => decide (q.1.2.1 = 0)) :=
    isPolyTime_comp (isPolyTime_pair hJ (isPolyTime_const 0)) isPolyTime_eqNat
  have hStep : IsPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ =>
      dropStepN p.1.2.1 p.1.2.2 p.2) := by
    have heq : (fun p : (ℕ × (ℕ × List ℕ)) × ℕ =>
        dropStepN p.1.2.1 p.1.2.2 p.2) =
        (fun p : (ℕ × (ℕ × List ℕ)) × ℕ =>
          if decide (p.1.2.1 = 0) then (0, p.1.2.2 ++ [p.2]) else (p.1.2.1 - 1, p.1.2.2)) :=
      rfl
    exact heq ▸ isPolyTime_ite hIsZ
      (isPolyTime_pair (isPolyTime_const 0) hApp) (isPolyTime_pair hSub hAcc)
  have hInit : IsPolyTime (fun a : ℕ => (a, ([] : List ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have hFold : IsPolyTime (fun p : ℕ × List ℕ =>
      p.2.foldl (fun (b : ℕ × List ℕ) (g : ℕ) => dropStepN b.1 b.2 g) (p.1, [])) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    show (bitEncode ((done.foldl (fun (b : ℕ × List ℕ) (g : ℕ) => dropStepN b.1 b.2 g)
        (a, [])).1, (done.foldl (fun (b : ℕ × List ℕ) (g : ℕ) => dropStepN b.1 b.2 g)
        (a, [])).2)).length ≤
      (Polynomial.X + Polynomial.C 1).eval (bitEncode (a, done ++ rem)).length
    obtain ⟨hle1, hle2⟩ := drop_foldl_sizeN done a []
    simp only [List.length_nil] at hle2
    have hmono := encodeNat_length_mono hle1
    have haccEq : (done.foldl (fun (b : ℕ × List ℕ) (g : ℕ) => dropStepN b.1 b.2 g)
        (a, [])).2 = done.drop a := by simpa using foldl_drop_accN done a []
    have hdrop := bitEnc_drop_le done rem a
    rw [haccEq]
    simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hProj := isPolyTime_comp hFold isPolyTime_snd
  have hEq : (fun p : ℕ × List ℕ =>
      (p.2.foldl (fun (b : ℕ × List ℕ) (g : ℕ) => dropStepN b.1 b.2 g) (p.1, [])).2) =
      (fun p : ℕ × List ℕ => p.2.drop p.1) := by
    funext p
    rw [foldl_drop_accN p.2 p.1 [], List.nil_append]
  exact hEq ▸ hProj

private lemma foldl_cons_appendN (l : List ℕ) (acc : List ℕ) :
    l.foldl (fun (acc : List ℕ) (b : ℕ) => b :: acc) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc,
    List.singleton_append]

private theorem isPolyTime_reverseN : IsPolyTime (fun l : List ℕ => l.reverse) := by
  have hInit : IsPolyTime (fun _ : Bool => ([] : List ℕ)) := isPolyTime_const []
  have hStep : IsPolyTime (fun q : (Bool × List ℕ) × ℕ => q.2 :: q.1.2) := by
    have h1 : IsPolyTime (fun q : (Bool × List ℕ) × ℕ => [q.2]) :=
      isPolyTime_comp isPolyTime_snd isPolyTime_singleton
    have h2 : IsPolyTime (fun q : (Bool × List ℕ) × ℕ => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    exact isPolyTime_comp (f := fun q : (Bool × List ℕ) × ℕ => ([q.2], q.1.2))
      (g := fun p : List ℕ × List ℕ => p.1 ++ p.2)
      (isPolyTime_pair h1 h2) isPolyTime_append
  have hFold : IsPolyTime (fun p : Bool × List ℕ =>
      p.2.foldl (fun (acc : List ℕ) (b : ℕ) => b :: acc) []) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    show (bitEncode (done.foldl (fun (acc : List ℕ) (b : ℕ) => b :: acc) [])).length ≤
      (Polynomial.X + Polynomial.C 1).eval (bitEncode (a, done ++ rem)).length
    have hspec : (done.foldl (fun (acc : List ℕ) (b : ℕ) => b :: acc) []) = done.reverse := by
      rw [foldl_cons_appendN, List.append_nil]
    have hrev := bitEnc_reverse_len done
    have hsplit : (bitEncode (done ++ rem)).length
        = (bitEncode done).length + (bitEncode rem).length := by
      rw [bitEncode_append, List.length_append]
    have hT : (bitEncode (a, done ++ rem)).length
        = 2 * 1 + 1 + (bitEncode (done ++ rem)).length := by
      simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_bool,
        List.length_cons, List.length_nil]
    rw [hspec, hrev]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun l : List ℕ => (false, l)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun l : List ℕ =>
      l.foldl (fun (acc : List ℕ) (b : ℕ) => b :: acc) []) =
      (fun l : List ℕ => l.reverse) := by
    funext l; exact (foldl_cons_appendN l []).trans (List.append_nil _)
  exact heq ▸ hComp

/-! #### F6: the folds (retry scan + worklist) and the final function -/

private abbrev FSt := List ℕ × ℕ × List ℕ

/-- The fold lists: five word copies always supply enough steps to reach the
fuel freeze (for `|w| ≥ 6`, which the spec instantiations assume). -/
private def fivCopy (w : List Bool) : List Bool := w ++ w ++ w ++ w ++ w

/-! The block term used by the machine cert (defeq to `blockOf`'s expansion). -/
private def fvBlk (q₁ : Polynomial ℕ) (w : List Bool) (m c kk Bv : ℕ) : List Bool :=
  (((w.drop (parseM w)).drop ((c * (parseM w + 1) + kk) * Bv)).take Bv).take
    (q₁.eval (encW m).length)

private theorem fvBlk_eq (q₁ : Polynomial ℕ) (w : List Bool) (m c kk Bv : ℕ) :
    fvBlk q₁ w m c kk Bv =
      ((blockOf (w.drop (parseM w)) (c * (parseM w + 1) + kk) Bv).take
        (q₁.eval (encW m).length)) := rfl

/-- One retry-scan step on state `(d, found, kk)`: with `found` set or `kk = 0`
the state is inert; otherwise index `kk - 1` is tried and the FIRST valid hit
freezes (so the fold performs exactly `firstVer`'s top-down scan). -/
private def fvStep (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) (st : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  if decide st.2.1 || decide (st.2.2 = 0) then st
  else
    if decide (1 < valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) ∧
        m % valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) = 0 ∧
        valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) < m)
    then (valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))), true, st.2.2 - 1)
    else (st.1, false, st.2.2 - 1)

private def fvRun (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) : ℕ × Bool × ℕ :=
  (fivCopy w).foldl (fun st _ => fvStep S q₁ w m c st) (0, false, parseM w + 1)

/-- The head of the worklist (0 if empty). -/
private def whead (wl : List ℕ) : ℕ := wl[0]?.getD 0

@[simp] private lemma whead_cons (m : ℕ) (rest : List ℕ) : whead (m :: rest) = m := rfl

/-- One worklist step on state `(wl, c, out)`: inert at the fuel cap or when
the worklist empties; prime leaves are emitted; composite nodes split via the
retry scan; a failed scan aborts (empty output, as `facAux` does). -/
private def fipStep (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (w : List Bool) (st : FSt) : FSt :=
  if decide (st.2.1 ≥ 2 * parseM w + 2) || decide (st.1.length = 0) then st
  else
    if decide ((P (encW (whead st.1))).length = 1 ∧
        (P (encW (whead st.1)))[0]?.getD false = true) then
      ((st.1).drop 1, st.2.1 + 1, whead st.1 :: st.2.2)
    else
      if (fvRun S q₁ w (whead st.1) st.2.1).2.1
      then ((fvRun S q₁ w (whead st.1) st.2.1).1 ::
              whead st.1 / (fvRun S q₁ w (whead st.1) st.2.1).1
              :: (st.1).drop 1, st.2.1 + 1, st.2.2)
      else ([], st.2.1 + 1, [])

private def fipFold (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (w : List Bool) : FSt :=
  (fivCopy w).foldl (fun st _ => fipStep S P q₁ w st) ([parseN w], 0, [])

/-- The certified machine: on `enc N ++ coins` it outputs the factorization of
`N` (via the folded `facAux` run) in the statement's output encoding. -/
private def fipF (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (w : List Bool) : List Bool :=
  (fipFold S P q₁ w).2.2.reverse.flatMap encW

/-! #### F2a: correctness of the machine (parser spec + retry-scan correspondence) -/

/-- Inert parser steps (past the terminator). -/
private lemma pStepC_done (st : List Bool × Bool × Bool) (b : Bool)
    (h : st.2.2 = true) : pStepC st b = st := by
  simp [pStepC, h]

/-- A closed parser state stays closed under further input. -/
private lemma pFold_inert : ∀ (l : List Bool) (s : List Bool × Bool × Bool),
    s.2.2 = true → l.foldl (fun x b => pStepC x b) s = s := by
  intro l
  induction l with
  | nil => intro s _; rfl
  | cons a l ih =>
    intro s h
    rw [List.foldl_cons, pStepC_done s a h]
    exact ih s h

/-- The parser, scanned over a `flatMap`-delimited block, returns the bits in
arrival order (reversed) and closes at the terminator. -/
private lemma pFold_scan : ∀ (bs : List Bool) (r : List Bool) (st : List Bool × Bool × Bool),
    st.2.2 = false → st.2.1 = false →
    (bs.flatMap (fun b => [true, b]) ++ [false, false] ++ r).foldl
        (fun s b => pStepC s b) st = (bs.reverse ++ st.1, true, true) := by
  intro bs
  induction bs with
  | nil =>
    intro r st h2 h1
    have hclose : pStepC st false = (st.1, true, true) := by
      simp [pStepC, h2, h1]
    show (false :: false :: r).foldl (fun s b => pStepC s b) st = ([] ++ st.1, true, true)
    rw [List.foldl_cons, hclose, List.foldl_cons]
    exact pFold_inert r (st.1, true, true) rfl
  | cons b bs ih =>
    intro r st h2 h1
    have hopen : pStepC st true = (st.1, true, false) := by
      simp [pStepC, h2, h1]
    have hpush : pStepC (st.1, true, false) b = (b :: st.1, false, false) := by
      simp [pStepC]
    show (true :: b :: (bs.flatMap (fun b => [true, b]) ++ [false, false] ++ r)).foldl
        (fun s b => pStepC s b) st = ((b :: bs).reverse ++ st.1, true, true)
    rw [List.foldl_cons, hopen, List.foldl_cons, hpush]
    have hrest := ih r (b :: st.1, false, false) rfl rfl
    rw [hrest]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The parser consumes exactly the leading `enc` block. -/
private theorem pFold_enc (k : ℕ) (r : List Bool) :
    pFold (enc k ++ r) = ((Nat.bits k).reverse, true, true) := by
  unfold pFold enc
  have h := pFold_scan (Nat.bits k) r ([], false, false) rfl rfl
  rw [h]
  simp

private theorem parseLst_enc (k : ℕ) (r : List Bool) :
    parseLst (enc k ++ r) = (Nat.bits k).reverse := by
  unfold parseLst
  rw [pFold_enc k r]

private theorem parseN_enc (k : ℕ) (r : List Bool) : parseN (enc k ++ r) = k := by
  unfold parseN parseLst
  rw [pFold_enc k r]
  exact valBE_bits_reverse k

private theorem parseM_enc (k : ℕ) (r : List Bool) :
    parseM (enc k ++ r) = (enc k).length := by
  unfold parseM parseLst
  rw [pFold_enc k r]
  simp [length_enc, List.length_reverse]

/-- A frozen retry-scan state (found) stays frozen. -/
private lemma fvStep_found (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) : ∀ st : ℕ × Bool × ℕ, st.2.1 = true → fvStep S q₁ w m c st = st := by
  intro st h
  simp [fvStep, h]

/-- An exhausted retry-scan state (index 0, nothing found) stays exhausted. -/
private lemma fvStep_zero (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) : ∀ st : ℕ × Bool × ℕ, st.2.1 = false → st.2.2 = 0 →
    fvStep S q₁ w m c st = st := by
  intro st h1 h2
  simp [fvStep, h1, h2]

private lemma fv_fold_found (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c d kk : ℕ) (l : List Bool) :
    l.foldl (fun st _ => fvStep S q₁ w m c st) (d, true, kk) = (d, true, kk) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, fvStep_found S q₁ w m c (d, true, kk) rfl, ih]

private lemma fv_fold_zero (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) (l : List Bool) :
    l.foldl (fun st _ => fvStep S q₁ w m c st) (0, false, 0) = (0, false, 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, fvStep_zero S q₁ w m c (0, false, 0) rfl rfl, ih]

/-- The first retry-scan step from index `j + 1` tries index `j`. -/
private lemma fvStep_start (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c j dd : ℕ)
    (hdd : dd = valBE (S (encW m ++ fvBlk q₁ w m c j (q₁.eval (encW (parseN w)).length)))) :
    fvStep S q₁ w m c (0, false, j + 1) =
      if decide (1 < dd ∧ m % dd = 0 ∧ dd < m) then (dd, true, j) else (0, false, j) := by
  simp only [fvStep, Nat.add_sub_cancel]
  rw [← hdd]
  simp

/-- `firstVer` at a valid index returns that index's divisor. -/
private lemma firstVer_valid (S : List Bool → List Bool) (m : ℕ) (blk : ℕ → List Bool)
    (k d : ℕ) (hdd : valBE (S (enc m ++ blk k)) = d)
    (hvalid : 1 < d ∧ m % d = 0 ∧ d < m) :
    firstVer S m blk (k + 1) = some d := by
  simp only [firstVer, hdd, if_pos hvalid]

/-- `firstVer` skips an invalid index. -/
private lemma firstVer_invalid (S : List Bool → List Bool) (m : ℕ) (blk : ℕ → List Bool)
    (k dd : ℕ) (hdd : valBE (S (enc m ++ blk k)) = dd)
    (hinvalid : ¬ (1 < dd ∧ m % dd = 0 ∧ dd < m)) :
    firstVer S m blk (k + 1) = firstVer S m blk k := by
  simp only [firstVer, hdd, if_neg hinvalid]

/-- The retry-scan fold from `(0, false, j)` over a list of length ≥ `j`
mirrors `firstVer S m blk j`. -/
private lemma fv_scan (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) (blk : ℕ → List Bool)
    (hblk : ∀ i, blk i = (blockOf (w.drop (parseM w)) (c * (parseM w + 1) + i)
        (q₁.eval (encW (parseN w)).length)).take (q₁.eval (encW m).length)) :
    ∀ (j : ℕ) (l : List Bool), j ≤ l.length →
      firstVer S m blk j = none ∧
        l.foldl (fun st _ => fvStep S q₁ w m c st) (0, false, j) = (0, false, 0)
      ∨ ∃ d kk, firstVer S m blk j = some d ∧
        l.foldl (fun st _ => fvStep S q₁ w m c st) (0, false, j) = (d, true, kk) := by
  intro j
  induction j with
  | zero =>
    intro l _
    exact Or.inl ⟨rfl, fv_fold_zero S q₁ w m c l⟩
  | succ k ih =>
    intro l hlen
    match l with
    | [] => simp at hlen
    | a :: l' =>
      rw [List.foldl_cons]
      set dd : ℕ := valBE (S (encW m ++ blk k))
      have hddfirst : valBE (S (enc m ++ blk k)) = dd := by
        rw [← encW_eq m]
      have hddblk : dd = valBE (S (encW m ++ fvBlk q₁ w m c k
          (q₁.eval (encW (parseN w)).length))) := by
        rw [← hddfirst, encW_eq m, hblk k, fvBlk_eq]
      rw [fvStep_start S q₁ w m c k dd hddblk]
      by_cases hvalid : 1 < dd ∧ m % dd = 0 ∧ dd < m
      · rw [if_pos (by simp [hvalid]), fv_fold_found S q₁ w m c dd k l']
        exact Or.inr ⟨dd, k, firstVer_valid S m blk k dd hddfirst hvalid, rfl⟩
      · rw [if_neg (by simp [hvalid])]
        have hlen' : k ≤ l'.length := by simp at hlen; omega
        rcases ih l' hlen' with ⟨hfv, hfld⟩ | ⟨d, kk, hfv, hfld⟩
        · exact Or.inl ⟨by rw [firstVer_invalid S m blk k dd hddfirst hvalid]; exact hfv, hfld⟩
        · exact Or.inr ⟨d, kk, by
            rw [firstVer_invalid S m blk k dd hddfirst hvalid]; exact hfv, hfld⟩

/-- The machine's retry scan IS `firstVer` at the machine's window width. -/
private theorem fvRun_spec (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) (hw : 1 ≤ w.length) (blk : ℕ → List Bool)
    (hblk : ∀ i, blk i = (blockOf (w.drop (parseM w)) (c * (parseM w + 1) + i)
        (q₁.eval (encW (parseN w)).length)).take (q₁.eval (encW m).length)) :
    firstVer S m blk (parseM w + 1) = none ∧ fvRun S q₁ w m c = (0, false, 0)
    ∨ ∃ d kk, firstVer S m blk (parseM w + 1) = some d ∧
      fvRun S q₁ w m c = (d, true, kk) := by
  have h1 : (parseLst w).length ≤ w.length := by
    unfold parseLst pFold
    simpa using pFold_lst_len w ([], false, false)
  have hlen : parseM w + 1 ≤ (fivCopy w).length := by
    unfold fivCopy parseM
    simp only [List.length_append]
    omega
  have h := fv_scan S q₁ w m c blk hblk (parseM w + 1) (fivCopy w) hlen
  unfold fvRun at h ⊢
  rcases h with ⟨hfv, hfld⟩ | ⟨d, kk, hfv, hfld⟩
  · exact Or.inl ⟨hfv, hfld⟩
  · exact Or.inr ⟨d, kk, hfv, hfld⟩

private lemma fipStep_live (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) (rest : List ℕ) (out : List ℕ) (hc : c < 2 * parseM w + 2) :
    fipStep S P q₁ w (m :: rest, c, out) =
      (if decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true) = true
        then (rest, c + 1, m :: out)
        else if (fvRun S q₁ w m c).2.1 = true
          then ((fvRun S q₁ w m c).1 :: m / (fvRun S q₁ w m c).1 :: rest, c + 1, out)
          else ([], c + 1, [])) := by
  have h1 : ¬ (c ≥ 2 * parseM w + 2) := by omega
  have h2 : ¬ ((m :: rest).length = 0) := by simp
  have hcond : (decide (c ≥ 2 * parseM w + 2) || decide ((m :: rest).length = 0)) = false := by
    simp [h1, h2]
  simp only [fipStep, hcond, whead_cons]
  rw [if_neg (by decide)]
  rfl

/-- The state-size invariant: every stored number is at most the initial value
(or 1, degenerately). -/
private def SizeIv (M : ℕ) (st : FSt) : Prop :=
  (∀ e ∈ st.1, e ≤ M) ∧ (∀ e ∈ st.2.2, e ≤ M)


/-! #### F2b: the fold ↔ `facAux` simulation -/

/-- At the fuel cap the worklist step is inert. -/
private lemma fipStep_cap (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ st : FSt, 2 * parseM w + 2 ≤ st.2.1 → fipStep S P q₁ w st = st := by
  intro st h
  simp only [fipStep]
  rw [if_pos (by simp [h])]

/-- On an empty worklist the step is inert. -/
private lemma fipStep_nil (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ st : FSt, st.1 = [] → fipStep S P q₁ w st = st := by
  intro st h
  simp only [fipStep]
  rw [if_pos (by simp [h])]

private lemma foldl_cap (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ (l : List Bool) (st : FSt), 2 * parseM w + 2 ≤ st.2.1 →
      l.foldl (fun st _ => fipStep S P q₁ w st) st = st := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons a l ih =>
    intro st h
    rw [List.foldl_cons, fipStep_cap S P q₁ w st h, ih st h]

private lemma foldl_nil (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ (l : List Bool) (st : FSt), st.1 = [] →
      l.foldl (fun st _ => fipStep S P q₁ w st) st = st := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons a l ih =>
    intro st h
    rw [List.foldl_cons, fipStep_nil S P q₁ w st h, ih st h]

/-- The machine's primality test is `P (enc m) = [true]`. -/
private lemma ptest_iff (P : List Bool → List Bool) (hP : ∀ m, P (enc m) = [decide m.Prime])
    (m : ℕ) :
    decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true) = true ↔
      P (enc m) = [true] := by
  rw [encW_eq m, hP m]
  simp

/-- The worklist fold simulates `facAux` exactly (output view). -/
private theorem fold_sim (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (hP : ∀ m, P (enc m) = [decide m.Prime]) (hw : 1 ≤ w.length) :
    ∀ (fuel : ℕ) (l : List Bool) (c : ℕ) (wl out : List ℕ),
      c + fuel = 2 * parseM w + 2 → fuel ≤ l.length →
      (l.foldl (fun st _ => fipStep S P q₁ w st) (wl, c, out)).2.2.reverse
        = facAux S P q₁ (q₁.eval (encW (parseN w)).length) (parseM w + 1)
            (w.drop (parseM w)) fuel c wl out := by
  intro fuel
  induction fuel with
  | zero =>
    intro l c wl out hcap _
    have hc : 2 * parseM w + 2 ≤ c := by omega
    rw [foldl_cap S P q₁ w l (wl, c, out) hc]
    rfl
  | succ fuel ih =>
    intro l c wl out hcap hlen
    rcases l with _ | ⟨a, l'⟩
    · exact absurd hlen (by simp)
    · rcases wl with _ | ⟨m, rest⟩
      · rw [foldl_nil S P q₁ w (a :: l') ([], c, out) rfl]
        rfl
      · have hl2 : fuel + 1 ≤ l'.length + 1 := by simpa using hlen
        rw [List.foldl_cons]
        have hcond : (decide (c ≥ 2 * parseM w + 2) || decide ((m :: rest).length = 0))
            = false := by
          have h1 : ¬ (c ≥ 2 * parseM w + 2) := by omega
          simp [h1]
        have hc' : c < 2 * parseM w + 2 := by omega
        have hstep : fipStep S P q₁ w (m :: rest, c, out) =
            (if decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true)
              then (rest, c + 1, m :: out)
              else if (fvRun S q₁ w m c).2.1
                then ((fvRun S q₁ w m c).1 :: m / (fvRun S q₁ w m c).1 :: rest, c + 1, out)
                else ([], c + 1, [])) :=
          fipStep_live S P q₁ w m c rest out hc'
        rw [hstep]
        by_cases hpt : decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true)
            = true
        · rw [if_pos hpt]
          have hPm : P (enc m) = [true] := (ptest_iff P hP m).mp hpt
          have hfac : facAux S P q₁ (q₁.eval (encW (parseN w)).length) (parseM w + 1)
              (w.drop (parseM w)) (fuel + 1) c (m :: rest) out
              = facAux S P q₁ (q₁.eval (encW (parseN w)).length) (parseM w + 1)
                  (w.drop (parseM w)) fuel (c + 1) rest (m :: out) := by
            simp only [facAux]
            rw [if_pos hPm]
          rw [hfac]
          exact ih l' (c + 1) rest (m :: out) (by omega) (by omega)
        · rw [if_neg hpt]
          have hPm : ¬ P (enc m) = [true] := fun h => hpt ((ptest_iff P hP m).mpr h)
          have hfac : facAux S P q₁ (q₁.eval (encW (parseN w)).length) (parseM w + 1)
              (w.drop (parseM w)) (fuel + 1) c (m :: rest) out
              = match firstVer S m (fun i => (blockOf (w.drop (parseM w))
                  (c * (parseM w + 1) + i) (q₁.eval (encW (parseN w)).length)).take
                  (q₁.eval (enc m).length)) (parseM w + 1) with
                | none => []
                | some d => facAux S P q₁ (q₁.eval (encW (parseN w)).length) (parseM w + 1)
                    (w.drop (parseM w)) fuel (c + 1) (d :: m / d :: rest) out := by
            simp only [facAux]
            rw [if_neg hPm]
          rw [hfac]
          have hblk : ∀ i, (blockOf (w.drop (parseM w)) (c * (parseM w + 1) + i)
              (q₁.eval (encW (parseN w)).length)).take (q₁.eval (enc m).length)
              = (blockOf (w.drop (parseM w)) (c * (parseM w + 1) + i)
                  (q₁.eval (encW (parseN w)).length)).take (q₁.eval (encW m).length) := by
            intro i
            rw [← encW_eq m]
          rcases fvRun_spec S q₁ w m c hw _ hblk with ⟨hfv, hfr⟩ | ⟨d, kk, hfv, hfr⟩
          · rw [hfr]
            rw [if_neg (by simp)]
            rw [foldl_nil S P q₁ w l' ([], c + 1, []) rfl]
            rw [hfv]
            rfl
          · rw [hfr, if_pos (by rfl), hfv]
            exact ih l' (c + 1) (d :: m / d :: rest) out (by omega) (by omega)

/-- The initial invariant, for the statement's fuel choice. -/
private lemma inv_init (q₁ : Polynomial ℕ) (N : ℕ) (hN : 2 ≤ N) :
    Inv N (2 * (enc N).length + 2) q₁ (q₁.eval (enc N).length) [N] [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.prod_cons, List.prod_nil]
  · intro p hp; simp at hp
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h0
    · exact hN
    · simp at h0
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h0
    · exact Nat.le_refl _
    · simp at h0
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h0
    · exact Nat.le_refl _
    · simp at h0
  · have hPsi : Psi [N] = Om N := by simp [Psi]
    have hOm : 2 ^ Om N ≤ N := two_pow_Om_le (by omega)
    have hOmsize : Om N < N.size := size_two_pow_le hOm
    have hsize : N.size ≤ (enc N).length := by
      simp only [length_enc, Nat.size_eq_bits_len]
      omega
    rw [hPsi]
    simp only [List.length_cons]
    omega

/-- The folded run's output equals the `facAux` run's output. -/
private theorem fipFold_result (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (hP : ∀ m, P (enc m) = [decide m.Prime]) (hw : parseM w ≤ w.length) :
    (fipFold S P q₁ w).2.2.reverse = facAux S P q₁ (q₁.eval (encW (parseN w)).length)
      (parseM w + 1) (w.drop (parseM w)) (2 * parseM w + 2) 0 [parseN w] [] := by
  have h1 : (parseLst w).length ≤ w.length := by
    unfold parseLst pFold
    simpa using pFold_lst_len w ([], false, false)
  have hw' : 2 * (parseLst w).length + 2 ≤ w.length := hw
  have hw1 : 1 ≤ w.length := by
    have := hw'
    omega
  have hlen : 2 * parseM w + 2 ≤ (fivCopy w).length := by
    unfold fivCopy parseM
    simp only [List.length_append]
    omega
  unfold fipFold
  exact fold_sim S P q₁ w hP hw1 (2 * parseM w + 2) (fivCopy w) 0 [parseN w] [] (by omega) hlen

/-- The machine outputs either nothing (bad coins) or a correct factorization. -/
private theorem fipF_correct (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (hP : ∀ m, P (enc m) = [decide m.Prime]) (N : ℕ) (r : List Bool) (hN : 2 ≤ N) :
    fipF S P q₁ (enc N ++ r) = [] ∨
      IsFactorizationOutput N (fipF S P q₁ (enc N ++ r)) := by
  have hw : parseM (enc N ++ r) ≤ (enc N ++ r).length := by
    rw [parseM_enc N r]
    simp only [List.length_append]
    omega
  have hres := fipFold_result S P q₁ (enc N ++ r) hP hw
  rw [parseN_enc N r, parseM_enc N r, encW_eq N] at hres
  have hdrop : (enc N ++ r).drop (enc N).length = r := by
    rw [List.drop_append]
    simp
  rw [hdrop] at hres
  have hcorr := facAux_correct S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) r hP N
    (2 * (enc N).length + 2) 0 [N] [] (inv_init q₁ N hN)
  unfold fipF
  rw [hres]
  rcases hcorr with h | ⟨Lst, hpr, hprod, heq⟩
  · left; rw [h]; rfl
  · right
    refine ⟨Lst, hpr, hprod, ?_⟩
    rw [heq]
    have hw2 : encW = enc := funext encW_eq
    rw [hw2]

/-! #### F3a: the outer-fold state-size facts (for the hB obligation) -/

/-- A found retry-scan result really verified its divisor. -/
private lemma fvStep_inv (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) : ∀ st : ℕ × Bool × ℕ,
    (st.2.1 = true → 1 < st.1 ∧ m % st.1 = 0 ∧ st.1 < m) →
    (fvStep S q₁ w m c st).2.1 = true →
      1 < (fvStep S q₁ w m c st).1 ∧ m % (fvStep S q₁ w m c st).1 = 0
        ∧ (fvStep S q₁ w m c st).1 < m := by
  intro st h1 h2
  simp only [fvStep] at h2 ⊢
  split_ifs at h2 ⊢
  · exact h1 h2
  · simp_all

private lemma fvRun_valid (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c d kk : ℕ) (h : fvRun S q₁ w m c = (d, true, kk)) :
    1 < d ∧ m % d = 0 ∧ d < m := by
  have key : ∀ (l : List Bool) (st : ℕ × Bool × ℕ),
      (st.2.1 = true → 1 < st.1 ∧ m % st.1 = 0 ∧ st.1 < m) →
      ((l.foldl (fun st _ => fvStep S q₁ w m c st) st).2.1 = true →
        1 < (l.foldl (fun st _ => fvStep S q₁ w m c st) st).1
          ∧ m % (l.foldl (fun st _ => fvStep S q₁ w m c st) st).1 = 0
          ∧ (l.foldl (fun st _ => fvStep S q₁ w m c st) st).1 < m) := by
    intro l
    induction l with
    | nil => intro st h1 h2; exact h1 h2
    | cons a l ih =>
      intro st h1 h2
      rw [List.foldl_cons] at h2 ⊢
      exact ih _ (fvStep_inv S q₁ w m c st h1) h2
  unfold fvRun at h
  have hfound : ((fivCopy w).foldl (fun st _ => fvStep S q₁ w m c st)
      (0, false, parseM w + 1)).2.1 = true := by rw [h]
  have hres := key (fivCopy w) (0, false, parseM w + 1) (by intro hf; simp at hf) hfound
  rw [h] at hres
  exact hres

/-- The live (non-frozen) worklist step, on a cons worklist. -/
private lemma fipStep_size (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (M : ℕ) : ∀ st : FSt, SizeIv M st → SizeIv M (fipStep S P q₁ w st) := by
  intro st h
  obtain ⟨hwl, hout⟩ := h
  rcases st with ⟨wl, c, out⟩
  rcases wl with _ | ⟨m, rest⟩
  · rw [fipStep_nil S P q₁ w ([], c, out) rfl]
    exact ⟨hwl, hout⟩
  · by_cases hc : c < 2 * parseM w + 2
    · rw [fipStep_live S P q₁ w m c rest out hc]
      by_cases hpt : decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true)
          = true
      · rw [if_pos hpt]
        refine ⟨fun e he => hwl e (List.mem_cons_of_mem _ he), ?_⟩
        intro e he
        rcases List.mem_cons.mp he with he1 | he'
        · rw [he1]; exact hwl m (List.mem_cons_self)
        · exact hout e he'
      · rw [if_neg hpt]
        rcases hF : fvRun S q₁ w m c with ⟨d, b, kk⟩
        cases b with
        | true =>
          have hval := fvRun_valid S q₁ w m c d kk hF
          obtain ⟨hv1, hv2, hv3⟩ := hval
          rw [if_pos (by rfl)]
          refine ⟨?_, hout⟩
          intro e he
          rcases List.mem_cons.mp he with he1 | he2
          · rw [he1]
            exact Nat.le_trans (Nat.le_of_lt hv3) (hwl m (List.mem_cons_self))
          · rcases List.mem_cons.mp he2 with he3 | he4
            · rw [he3]
              have hlt : m / d < m := Nat.div_lt_self (by omega) hv1
              exact Nat.le_trans (Nat.le_of_lt hlt) (hwl m (List.mem_cons_self))
            · exact hwl e (List.mem_cons_of_mem _ he4)
        | false =>
          rw [if_neg (by simp)]
          exact ⟨fun e he => absurd he (by simp), fun e he => absurd he (by simp)⟩
    · rw [fipStep_cap S P q₁ w (m :: rest, c, out)
        (by show 2 * parseM w + 2 ≤ c; omega)]
      exact ⟨hwl, hout⟩

private lemma fipStep_len_le (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ st : FSt, st.1.length + st.2.2.length ≤ 1 + st.2.1 →
      (fipStep S P q₁ w st).1.length + (fipStep S P q₁ w st).2.2.length
        ≤ 1 + (fipStep S P q₁ w st).2.1 := by
  intro st h
  rcases st with ⟨wl, c, out⟩
  rcases wl with _ | ⟨m, rest⟩
  · rw [fipStep_nil S P q₁ w ([], c, out) rfl]
    exact h
  · by_cases hc : c < 2 * parseM w + 2
    · rw [fipStep_live S P q₁ w m c rest out hc]
      by_cases hpt : decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true)
          = true
      · rw [if_pos hpt]
        show rest.length + (m :: out).length ≤ 1 + (c + 1)
        simp only [List.length_cons] at h ⊢
        omega
      · rw [if_neg hpt]
        rcases hF : fvRun S q₁ w m c with ⟨d, b, kk⟩
        cases b with
        | true =>
          obtain ⟨hv1, hv2, hv3⟩ := fvRun_valid S q₁ w m c d kk hF
          have hlt : m / d < m := Nat.div_lt_self (by omega) hv1
          rw [if_pos (by rfl)]
          show (d :: m / d :: rest).length + out.length ≤ 1 + (c + 1)
          simp only [List.length_cons] at h ⊢
          omega
        | false =>
          rw [if_neg (by simp)]
          show ([] : List ℕ).length + ([] : List ℕ).length ≤ 1 + (c + 1)
          simp only [List.length_nil]
          omega
    · rw [fipStep_cap S P q₁ w (m :: rest, c, out)
        (by show 2 * parseM w + 2 ≤ c; omega)]
      exact h

private lemma fipStep_cap_le (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ st : FSt, st.2.1 ≤ 2 * parseM w + 2 →
      (fipStep S P q₁ w st).2.1 ≤ 2 * parseM w + 2 := by
  intro st h
  rcases st with ⟨wl, c, out⟩
  rcases wl with _ | ⟨m, rest⟩
  · rw [fipStep_nil S P q₁ w ([], c, out) rfl]
    exact h
  · by_cases hc : c < 2 * parseM w + 2
    · rw [fipStep_live S P q₁ w m c rest out hc]
      by_cases hpt : decide ((P (encW m)).length = 1 ∧ (P (encW m))[0]?.getD false = true)
          = true
      · rw [if_pos hpt]
        show c + 1 ≤ 2 * parseM w + 2
        omega
      · rw [if_neg hpt]
        rcases hF : fvRun S q₁ w m c with ⟨d, b, kk⟩
        cases b with
        | true =>
          rw [if_pos (by rfl)]
          show c + 1 ≤ 2 * parseM w + 2
          omega
        | false =>
          rw [if_neg (by simp)]
          show c + 1 ≤ 2 * parseM w + 2
          omega
    · rw [fipStep_cap S P q₁ w (m :: rest, c, out)
        (by show 2 * parseM w + 2 ≤ c; omega)]
      exact h

/-- The initial value's encoding size fits the word length. -/
private lemma size_parseN (w : List Bool) : (parseN w).size ≤ w.length := by
  have h1 : (parseLst w).length ≤ w.length := by
    unfold parseLst pFold
    simpa using pFold_lst_len w ([], false, false)
  have h2 : parseN w < 2 ^ (parseLst w).length := by
    unfold parseN
    exact valBE_lt_two_pow (parseLst w)
  have h3 := bits_length_le (parseLst w).length (parseN w) h2
  rw [← Nat.size_eq_bits_len] at ⊢
  omega

/-- The word's parsed block length fits the word length. -/
private lemma parseLst_len (w : List Bool) : (parseLst w).length ≤ w.length := by
  unfold parseLst pFold
  simpa using pFold_lst_len w ([], false, false)

/-- All elements' encodings are short. -/
private lemma elem_enc_len (w : List Bool) (e : ℕ)
    (h : e ≤ max (parseN w) 1) : (bitEncode e).length ≤ w.length + 1 := by
  rw [bitEncN_len]
  by_cases h1 : e ≤ parseN w
  · have h2 : e.size ≤ (parseN w).size := Nat.size_le_size h1
    have h3 := size_parseN w
    omega
  · have h2 : e.size ≤ 1 := Nat.size_le_size (show e ≤ 1 by omega)
    omega

/-- List encoding length via per-element bounds. -/
private lemma bitEnc_listN_bound (l : List ℕ) (U : ℕ)
    (h : ∀ e ∈ l, (bitEncode e).length ≤ U) :
    (bitEncode l).length ≤ l.length * (2 * U + 1) := by
  induction l with
  | nil => simp [bitEncode_nil]
  | cons e t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    have h1 := h e (List.mem_cons_self)
    have h2 := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have h3 : (t.length + 1) * (2 * U + 1) = t.length * (2 * U + 1) + (2 * U + 1) := by ring
    omega

/-- The fold preserves the size fact. -/
private lemma fold_size (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (M : ℕ) : ∀ (l : List Bool) (st : FSt), SizeIv M st →
      SizeIv M (l.foldl (fun st _ => fipStep S P q₁ w st) st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons a l ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (fipStep_size S P q₁ w M st h)

/-- The fold preserves the length fact. -/
private lemma fold_len_le (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ (l : List Bool) (st : FSt), st.1.length + st.2.2.length ≤ 1 + st.2.1 →
      (l.foldl (fun st _ => fipStep S P q₁ w st) st).1.length
        + (l.foldl (fun st _ => fipStep S P q₁ w st) st).2.2.length
        ≤ 1 + (l.foldl (fun st _ => fipStep S P q₁ w st) st).2.1 := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons a l ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (fipStep_len_le S P q₁ w st h)

/-- The fold preserves the cap fact. -/
private lemma fold_cap_le (S P : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool) :
    ∀ (l : List Bool) (st : FSt), st.2.1 ≤ 2 * parseM w + 2 →
      (l.foldl (fun st _ => fipStep S P q₁ w st) st).2.1 ≤ 2 * parseM w + 2 := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons a l ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (fipStep_cap_le S P q₁ w st h)

/-- The counter fits in `|w| + 4` bits. -/
private lemma four_pow_lt_size (a c : ℕ) (h : c ≤ 4 * a + 6) : c < 2 ^ (a + 4) := by
  have key : ∀ n : ℕ, 4 * n + 6 < 2 ^ (n + 4) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have h2 : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by
        rw [show n + 1 + 4 = n + 4 + 1 from by omega, Nat.pow_succ]
        ring
      omega
  have hkey := key a
  omega

/-- The state encoding is quadratically bounded — the outer `hB` obligation. -/
private lemma fip_state_size (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (w : List Bool) (st : FSt)
    (hsize : SizeIv (max (parseN w) 1) st)
    (hlen : st.1.length + st.2.2.length ≤ 1 + st.2.1)
    (hcap : st.2.1 ≤ 2 * parseM w + 2) :
    (bitEncode st).length
      ≤ 2 * (8 * w.length * w.length) + 54 * w.length + 52 := by
  obtain ⟨hwl, hout⟩ := hsize
  set a := w.length with ha
  have hwlb := bitEnc_listN_bound st.1 (a + 1)
    (fun e he => elem_enc_len w e (hwl e he))
  have houtb := bitEnc_listN_bound st.2.2 (a + 1)
    (fun e he => elem_enc_len w e (hout e he))
  have hpm : parseM w ≤ 2 * a + 2 := by
    have h1 := parseLst_len w
    unfold parseM
    omega
  have hc2 : st.2.1 ≤ 4 * a + 6 := by omega
  have hcenc : (bitEncode (st.2.1 : ℕ)).length ≤ a + 4 := by
    rw [bitEncN_len]
    have h1 : st.2.1 < 2 ^ (a + 4) := four_pow_lt_size a st.2.1 hc2
    have h2 := bits_length_le (a + 4) st.2.1 h1
    rw [← Nat.size_eq_bits_len] at ⊢
    omega
  have hsplit : (bitEncode st).length
      = 2 * (bitEncode st.1).length + 2 * (bitEncode st.2.1).length
          + (bitEncode st.2.2).length + 2 := by
    rcases st with ⟨wl, c, out⟩
    simp only [bitEncode_pair, List.length_append, length_delimit]
    omega
  have hlen2 : st.1.length + st.2.2.length ≤ 4 * a + 7 := by omega
  have hmul : (st.1.length + st.2.2.length) * (2 * (a + 1) + 1)
      ≤ (4 * a + 7) * (2 * (a + 1) + 1) :=
    Nat.mul_le_mul_right _ hlen2
  have hsplit2 : st.1.length * (2 * (a + 1) + 1) + st.2.2.length * (2 * (a + 1) + 1)
      = (st.1.length + st.2.2.length) * (2 * (a + 1) + 1) := by ring
  have hexp : (4 * a + 7) * (2 * (a + 1) + 1) = 8 * a * a + 26 * a + 21 := by ring
  omega

/-! #### F3b: the machine certificates -/

/-- Projection helpers for deep pair paths. -/
private theorem ipt11 {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] : IsPolyTime (fun p : (α × β) × γ => p.1.1) :=
  isPolyTime_comp isPolyTime_fst isPolyTime_fst

private theorem ipt12 {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] : IsPolyTime (fun p : (α × β) × γ => p.1.2) :=
  isPolyTime_comp isPolyTime_fst isPolyTime_snd

private theorem ipt2 {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] : IsPolyTime (fun p : (α × β) × γ => p.2) :=
  isPolyTime_snd

/-- Polytime is invariant under pointwise equality. -/
private theorem isPolyTime_congr {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → β} (hf : IsPolyTime f) (h : ∀ x, f x = g x) : IsPolyTime g := by
  obtain ⟨M⟩ := hf
  exact ⟨{ M with outputsFun := fun a => h a ▸ M.outputsFun a }⟩

/-- The parser step is polytime. -/
private theorem isPolyTime_pStepC : IsPolyTime
    (fun q : (Bool × (List Bool × Bool × Bool)) × Bool =>
      pStepC q.1.2 q.2) := by
  have hLst : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => q.1.2.1) := isPolyTime_comp ipt12 isPolyTime_fst
  have hPh : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => q.1.2.2.1) :=
    isPolyTime_comp (f := fun q : (Bool × (List Bool × Bool × Bool)) × Bool => q.1.2)
      (g := fun s : List Bool × Bool × Bool => s.2.1) ipt12
      (isPolyTime_comp (f := fun s : List Bool × Bool × Bool => s.2)
        (g := fun p : Bool × Bool => p.1) isPolyTime_snd isPolyTime_fst)
  have hDone : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => q.1.2.2.2) := isPolyTime_comp (f := fun q : (Bool × (List Bool × Bool × Bool)) × Bool => q.1.2)
      (g := fun s : List Bool × Bool × Bool => s.2.2) ipt12
      (isPolyTime_comp (f := fun s : List Bool × Bool × Bool => s.2)
        (g := fun p : Bool × Bool => p.2) isPolyTime_snd isPolyTime_snd)
  have hBit : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => q.2) := ipt2
  have hCons : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => q.2 :: q.1.2.1) := by
    have h1 : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
          => ([q.2], q.1.2.1)) :=
      isPolyTime_pair (isPolyTime_comp ipt2 isPolyTime_singleton) hLst
    exact isPolyTime_comp (f := fun q : (Bool × (List Bool × Bool × Bool)) × Bool
          => ([q.2], q.1.2.1))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2) h1 isPolyTime_append
  have hE1 : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => (q.2 :: q.1.2.1, false, false)) :=
    isPolyTime_pair hCons
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_const false))
  have hE2 : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => (q.1.2.1, true, false)) :=
    isPolyTime_pair hLst
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_const false))
  have hE3 : IsPolyTime (fun q : (Bool × (List Bool × Bool × Bool)) × Bool
        => (q.1.2.1, true, true)) :=
    isPolyTime_pair hLst
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_const true))
  have hEq : (fun q : (Bool × (List Bool × Bool × Bool)) × Bool =>
      pStepC q.1.2 q.2) =
      (fun q : (Bool × (List Bool × Bool × Bool)) × Bool =>
        if q.1.2.2.2 then q.1.2
        else if q.1.2.2.1 then (q.2 :: q.1.2.1, false, false)
        else if q.2 then (q.1.2.1, true, false) else (q.1.2.1, true, true)) := by
    funext q
    unfold pStepC
    split_ifs <;> rfl
  exact hEq ▸ isPolyTime_ite hDone ipt12
    (isPolyTime_ite hPh hE1 (isPolyTime_ite hBit hE2 hE3))

/-- The parser fold is polytime. -/
private theorem isPolyTime_pFold : IsPolyTime (fun w : List Bool => pFold w) := by
  have hInit : IsPolyTime (fun _ : Bool => (([] : List Bool), false, false)) :=
    isPolyTime_const _
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st b => pStepC st b) ([], false, false)) := by
    refine isPolyTime_foldlCtx hInit isPolyTime_pStepC
      (Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    show (bitEncode (done.foldl (fun st b => pStepC st b) ([], false, false))).length ≤
      (Polynomial.C 10 * Polynomial.X + Polynomial.C 10).eval
        (bitEncode (a, done ++ rem)).length
    have h1 : (done.foldl (fun st b => pStepC st b) ([], false, false)).1.length ≤ done.length := by
      simpa using pFold_lst_len done ([], false, false)
    have h2 : (bitEncode (a, done ++ rem)).length
        = 2 * 1 + 1 + 3 * (done.length + rem.length) := by
      simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_bool,
        List.length_cons, List.length_nil, bitEncode_listBool_len]
    have h3 : ∀ st : List Bool × Bool × Bool,
        (bitEncode st).length = 6 * st.1.length + 5 := by
      intro st
      rcases st with ⟨lst, ph, dn⟩
      simp only [bitEncode_pair, bitEncode_pair, List.length_append, length_delimit,
        bitEncode_bool, List.length_cons, List.length_nil, bitEncode_listBool_len]
      omega
    have h3' := h3 (done.foldl (fun st b => pStepC st b) ([], false, false))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun w : List Bool => (false, w)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPrep hFold
  have hEq : (fun w : List Bool => (false, w).2.foldl (fun st b => pStepC st b)
      ([], false, false)) = (fun w : List Bool => pFold w) := by
    funext w
    rfl
  exact hEq ▸ hComp

/-- The parsed components are polytime. -/
private theorem isPolyTime_parseLst : IsPolyTime (fun w : List Bool => parseLst w) :=
  isPolyTime_comp (f := fun w : List Bool => pFold w)
    (g := fun p : List Bool × Bool × Bool => p.1) isPolyTime_pFold isPolyTime_fst

private theorem isPolyTime_parseN : IsPolyTime (fun w : List Bool => parseN w) :=
  isPolyTime_comp (f := fun w : List Bool => parseLst w)
    (g := fun l : List Bool => valBE l) isPolyTime_parseLst isPolyTime_valBE

private theorem isPolyTime_parseM : IsPolyTime (fun w : List Bool => parseM w) := by
  have h1 : IsPolyTime (fun w : List Bool => (2, (parseLst w).length)) :=
    isPolyTime_pair (isPolyTime_const 2)
      (isPolyTime_comp (f := fun w : List Bool => parseLst w)
        (g := fun xs : List Bool => xs.length) isPolyTime_parseLst isPolyTime_listLength)
  have h2 := isPolyTime_comp h1 isPolyTime_mulNat
  have h3 : IsPolyTime (fun w : List Bool => (2 * (parseLst w).length, 2)) :=
    isPolyTime_pair h2 (isPolyTime_const 2)
  have h4 := isPolyTime_comp h3 isPolyTime_addNat
  have hEq : (fun w : List Bool => 2 * (parseLst w).length + 2) =
      (fun w : List Bool => parseM w) := by
    funext w
    rfl
  exact hEq ▸ h4
/-! #### F3b piece 2: the retry-scan machine cert -/

private theorem isPolyTime_fvStep {S : List Bool → List Bool}
    (hS : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S)) (q₁ : Polynomial ℕ) :
    IsPolyTime (fun q : ((List Bool × ℕ × ℕ) × (ℕ × Bool × ℕ)) × Bool =>
      fvStep S q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2) := by
  have hS' : IsPolyTime S := isPolyTime_of_raw hS
  set T := ((List Bool × ℕ × ℕ) × (ℕ × Bool × ℕ)) × Bool with hT
  -- projections
  have hw : IsPolyTime (fun q : T => q.1.1.1) :=
    isPolyTime_comp (f := fun q : T => q.1.1)
      (g := fun p : List Bool × (ℕ × ℕ) => p.1) ipt11 isPolyTime_fst
  have hm : IsPolyTime (fun q : T => q.1.1.2.1) :=
    isPolyTime_comp (f := fun q : T => q.1.1.2)
      (g := fun p : ℕ × ℕ => p.1)
      (isPolyTime_comp (f := fun q : T => q.1.1)
        (g := fun p : List Bool × (ℕ × ℕ) => p.2) ipt11 isPolyTime_snd)
      isPolyTime_fst
  have hc : IsPolyTime (fun q : T => q.1.1.2.2) :=
    isPolyTime_comp (f := fun q : T => q.1.1.2)
      (g := fun p : ℕ × ℕ => p.2)
      (isPolyTime_comp (f := fun q : T => q.1.1)
        (g := fun p : List Bool × (ℕ × ℕ) => p.2) ipt11 isPolyTime_snd)
      isPolyTime_snd
  have hst : IsPolyTime (fun q : T => q.1.2) := ipt12
  have hd0 : IsPolyTime (fun q : T => q.1.2.1) :=
    isPolyTime_comp (f := fun q : T => q.1.2)
      (g := fun s : ℕ × Bool × ℕ => s.1) ipt12 isPolyTime_fst
  have hfound : IsPolyTime (fun q : T => q.1.2.2.1) :=
    isPolyTime_comp (f := fun q : T => q.1.2.2)
      (g := fun p : Bool × ℕ => p.1)
      (isPolyTime_comp (f := fun q : T => q.1.2)
        (g := fun s : ℕ × Bool × ℕ => s.2) ipt12 isPolyTime_snd)
      isPolyTime_fst
  have hkk0 : IsPolyTime (fun q : T => q.1.2.2.2) :=
    isPolyTime_comp (f := fun q : T => q.1.2.2)
      (g := fun p : Bool × ℕ => p.2)
      (isPolyTime_comp (f := fun q : T => q.1.2)
        (g := fun s : ℕ × Bool × ℕ => s.2) ipt12 isPolyTime_snd)
      isPolyTime_snd
  -- derived
  have hPMw : IsPolyTime (fun q : T => parseM q.1.1.1) :=
    isPolyTime_comp (f := fun q : T => q.1.1.1)
      (g := fun w : List Bool => parseM w) hw isPolyTime_parseM
  have hPNw : IsPolyTime (fun q : T => parseN q.1.1.1) :=
    isPolyTime_comp (f := fun q : T => q.1.1.1)
      (g := fun w : List Bool => parseN w) hw isPolyTime_parseN
  have hCoins : IsPolyTime (fun q : T => (q.1.1.1).drop (parseM q.1.1.1)) :=
    isPolyTime_comp (f := fun q : T => (parseM q.1.1.1, q.1.1.1))
      (g := fun p : ℕ × List Bool => p.2.drop p.1)
      (isPolyTime_pair hPMw hw) isPolyTime_listDrop
  have hLw : IsPolyTime (fun q : T => parseM q.1.1.1 + 1) :=
    isPolyTime_comp (f := fun q : T => parseM q.1.1.1)
      (g := fun pm : ℕ => pm + 1) hPMw
      (isPolyTime_comp (f := fun pm : ℕ => (pm, 1))
        (g := fun p : ℕ × ℕ => p.1 + p.2)
        (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_addNat)
  have hBv : IsPolyTime (fun q : T => q₁.eval (encW (parseN q.1.1.1)).length) := by
    have h1 : IsPolyTime (fun q : T => encW (parseN q.1.1.1)) :=
      isPolyTime_comp (f := fun q : T => parseN q.1.1.1)
        (g := fun n : ℕ => encW n) hPNw isPolyTime_encW
    have h2 : IsPolyTime (fun q : T => (encW (parseN q.1.1.1)).length) :=
      isPolyTime_comp (f := fun q : T => encW (parseN q.1.1.1))
        (g := fun l : List Bool => l.length) h1 isPolyTime_listLength
    exact isPolyTime_comp (f := fun q : T => (encW (parseN q.1.1.1)).length)
      (g := fun n : ℕ => q₁.eval n) h2 (isPolyTime_polyEval q₁)
  have hBm : IsPolyTime (fun q : T => q₁.eval (encW q.1.1.2.1).length) := by
    have h1 : IsPolyTime (fun q : T => encW q.1.1.2.1) :=
      isPolyTime_comp (f := fun q : T => q.1.1.2.1)
        (g := fun n : ℕ => encW n) hm isPolyTime_encW
    have h2 : IsPolyTime (fun q : T => (encW q.1.1.2.1).length) :=
      isPolyTime_comp (f := fun q : T => encW q.1.1.2.1)
        (g := fun l : List Bool => l.length) h1 isPolyTime_listLength
    exact isPolyTime_comp (f := fun q : T => (encW q.1.1.2.1).length)
      (g := fun n : ℕ => q₁.eval n) h2 (isPolyTime_polyEval q₁)
  have hkk : IsPolyTime (fun q : T => q.1.2.2.2 - 1) :=
    isPolyTime_comp (f := fun q : T => q.1.2.2.2)
      (g := fun k : ℕ => k - 1) hkk0
      (isPolyTime_comp (f := fun k : ℕ => (k, 1))
        (g := fun p : ℕ × ℕ => p.1 - p.2)
        (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_subNat)
  have hs0 : IsPolyTime (fun q : T => q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1)) := by
    have hcm : IsPolyTime (fun q : T => q.1.1.2.2 * (parseM q.1.1.1 + 1)) :=
      isPolyTime_comp (f := fun q : T => (q.1.1.2.2, parseM q.1.1.1 + 1))
        (g := fun p : ℕ × ℕ => p.1 * p.2)
        (isPolyTime_pair hc hLw) isPolyTime_mulNat
    exact isPolyTime_comp (f := fun q : T => (q.1.1.2.2 * (parseM q.1.1.1 + 1), q.1.2.2.2 - 1))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair hcm hkk) isPolyTime_addNat
  have hs0B : IsPolyTime (fun q : T =>
      (q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1))
        * q₁.eval (encW (parseN q.1.1.1)).length) :=
    isPolyTime_comp (f := fun q : T =>
        (q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1),
          q₁.eval (encW (parseN q.1.1.1)).length))
      (g := fun p : ℕ × ℕ => p.1 * p.2)
      (isPolyTime_pair hs0 hBv) isPolyTime_mulNat
  have hBlk0 : IsPolyTime (fun q : T =>
      (q.1.1.1).drop (parseM q.1.1.1) |>.drop
        ((q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1))
          * q₁.eval (encW (parseN q.1.1.1)).length)) :=
    isPolyTime_comp (f := fun q : T =>
        (((q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1))
            * q₁.eval (encW (parseN q.1.1.1)).length),
          (q.1.1.1).drop (parseM q.1.1.1)))
      (g := fun p : ℕ × List Bool => p.2.drop p.1)
      (isPolyTime_pair hs0B hCoins) isPolyTime_listDrop
  have hMid : IsPolyTime (fun q : T =>
      ((q.1.1.1).drop (parseM q.1.1.1) |>.drop
        ((q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1))
          * q₁.eval (encW (parseN q.1.1.1)).length)).take
        (q₁.eval (encW (parseN q.1.1.1)).length)) :=
    isPolyTime_comp (f := fun q : T =>
        (q₁.eval (encW (parseN q.1.1.1)).length,
          (q.1.1.1).drop (parseM q.1.1.1) |>.drop
            ((q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1))
              * q₁.eval (encW (parseN q.1.1.1)).length)))
      (g := fun p : ℕ × List Bool => p.2.take p.1)
      (isPolyTime_pair hBv hBlk0) isPolyTime_listTake
  have hBlk : IsPolyTime (fun q : T =>
      fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
        (q₁.eval (encW (parseN q.1.1.1)).length)) :=
    isPolyTime_comp (f := fun q : T =>
        (q₁.eval (encW q.1.1.2.1).length,
          ((q.1.1.1).drop (parseM q.1.1.1) |>.drop
            ((q.1.1.2.2 * (parseM q.1.1.1 + 1) + (q.1.2.2.2 - 1))
              * q₁.eval (encW (parseN q.1.1.1)).length)).take
            (q₁.eval (encW (parseN q.1.1.1)).length)))
      (g := fun p : ℕ × List Bool => p.2.take p.1)
      (isPolyTime_pair hBm hMid) isPolyTime_listTake
  have hWord : IsPolyTime (fun q : T =>
      encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
        (q₁.eval (encW (parseN q.1.1.1)).length)) :=
    isPolyTime_comp (f := fun q : T =>
        (encW q.1.1.2.1, fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
          (q₁.eval (encW (parseN q.1.1.1)).length)))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair
        (isPolyTime_comp (f := fun q : T => q.1.1.2.1)
          (g := fun n : ℕ => encW n) hm isPolyTime_encW)
        hBlk) isPolyTime_append
  have hSout : IsPolyTime (fun q : T =>
      S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
        (q₁.eval (encW (parseN q.1.1.1)).length))) :=
    isPolyTime_comp (f := fun q : T =>
        encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
          (q₁.eval (encW (parseN q.1.1.1)).length))
      (g := fun w : List Bool => S w) hWord hS'
  have hDd : IsPolyTime (fun q : T =>
      valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
        (q₁.eval (encW (parseN q.1.1.1)).length)))) :=
    isPolyTime_comp (f := fun q : T =>
        S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
          (q₁.eval (encW (parseN q.1.1.1)).length)))
      (g := fun l : List Bool => valBE l) hSout isPolyTime_valBE
  -- the three-branch state
  have hE1 : IsPolyTime (fun q : T =>
      (valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1)
        (q₁.eval (encW (parseN q.1.1.1)).length))), true, q.1.2.2.2 - 1)) :=
    isPolyTime_pair hDd
      (isPolyTime_pair (isPolyTime_const true) hkk)
  have hE2 : IsPolyTime (fun q : T => (q.1.2.1, false, q.1.2.2.2 - 1)) :=
    isPolyTime_pair hd0
      (isPolyTime_pair (isPolyTime_const false) hkk)
  -- the test: decide (1 < dd ∧ m % dd = 0 ∧ dd < m)
  have h2le := isPolyTime_comp (isPolyTime_pair (isPolyTime_const 2) hDd) isPolyTime_leNat
  have hmod := isPolyTime_comp (isPolyTime_pair hm hDd) isPolyTime_modNat
  have hmod0 := isPolyTime_comp (isPolyTime_pair hmod (isPolyTime_const 0)) isPolyTime_eqNat
  have hdp1 := isPolyTime_comp hDd
    (isPolyTime_comp (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_addNat)
  have hdle := isPolyTime_comp (isPolyTime_pair hdp1 hm) isPolyTime_leNat
  have hand1 := isPolyTime_comp (isPolyTime_pair hmod0 hdle) isPolyTime_and
  have hand0 := isPolyTime_comp (isPolyTime_pair h2le hand1) isPolyTime_and
  have hTest : IsPolyTime (fun q : T =>
      decide (1 < valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) ∧
        q.1.1.2.1 % valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) = 0 ∧
        valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) < q.1.1.2.1)) :=
    isPolyTime_congr hand0 (fun q => by
      by_cases c1 : 1 < valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length)))
      · have c1' : (2 : ℕ) ≤ valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) := by omega
        by_cases c2 : q.1.1.2.1 % valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) = 0
        · by_cases c3 : valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) < q.1.1.2.1
          · have c3' : valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) + 1 ≤ q.1.1.2.1 := by omega
            simp_all <;> rfl
          · have c3n' : ¬ (valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) + 1 ≤ q.1.1.2.1) := by omega
            simp_all <;> rfl
        · simp_all <;> rfl
      · have c1n : ¬ ((2 : ℕ) ≤ valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length)))) := by omega
        simp_all <;> rfl)
  have hGuard : IsPolyTime (fun q : T => decide q.1.2.2.1 || decide (q.1.2.2.2 = 0)) := by
    have hz : IsPolyTime (fun q : T => decide (q.1.2.2.2 = 0)) :=
      isPolyTime_comp (f := fun q : T => (q.1.2.2.2, 0))
        (g := fun p : ℕ × ℕ => decide (p.1 = p.2))
        (isPolyTime_pair hkk0 (isPolyTime_const 0)) isPolyTime_eqNat
    have hfound' : IsPolyTime (fun q : T => decide (q.1.2.2.1 = true)) :=
      isPolyTime_congr hfound (fun q => by cases q.1.2.2.1 <;> rfl)
    exact isPolyTime_comp (f := fun q : T =>
        (decide (q.1.2.2.1 = true), decide (q.1.2.2.2 = 0)))
      (g := fun p : Bool × Bool => p.1 || p.2)
      (isPolyTime_pair hfound' hz) isPolyTime_or
  -- assemble: the if-tree
  have hEq : (fun q : T => fvStep S q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2) =
      (fun q : T =>
        if decide (q.1.2.2.1 = true) || decide (q.1.2.2.2 = 0) then q.1.2
        else if decide (1 < valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) ∧
            q.1.1.2.1 % valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) = 0 ∧
            valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))) < q.1.1.2.1)
        then (valBE (S (encW q.1.1.2.1 ++ fvBlk q₁ q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2.2 - 1) (q₁.eval (encW (parseN q.1.1.1)).length))), true, q.1.2.2.2 - 1)
        else (q.1.2.1, false, q.1.2.2.2 - 1)) := by
    funext q
    rfl
  rw [hEq]
  exact isPolyTime_ite hGuard hst (isPolyTime_ite hTest hE1 hE2)

/-- The retry-scan fold-state invariant (for the size bound). -/
private def FvIv (w : List Bool) (m : ℕ) (st : ℕ × Bool × ℕ) : Prop :=
  (st.2.1 = false → st.1 = 0) ∧ (st.2.1 = true → st.1 < m) ∧ st.2.2 ≤ parseM w + 1

private lemma fvStep_iv (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) : ∀ st : ℕ × Bool × ℕ, FvIv w m st → FvIv w m (fvStep S q₁ w m c st) := by
  intro st h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [fvStep]
  by_cases hguard : (decide st.2.1 || decide (st.2.2 = 0)) = true
  · rw [if_pos hguard]
    exact ⟨h1, h2, h3⟩
  · rw [if_neg hguard]
    by_cases htest : (decide (1 < valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) ∧
        m % valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) = 0 ∧
        valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) < m)) = true
    · rw [if_pos htest]
      have hval : 1 < valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) ∧
        m % valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) = 0 ∧
        valBE (S (encW m ++ fvBlk q₁ w m c (st.2.2 - 1) (q₁.eval (encW (parseN w)).length))) < m := by
        simpa using htest
      refine ⟨fun hf => by simp at hf, fun hf => hval.2.2, ?_⟩
      simp only []
      omega
    · rw [if_neg htest]
      have hf' : st.2.1 = false := by
        cases hb : st.2.1 with
        | false => rfl
        | true =>
          rw [hb] at hguard
          simp at hguard
      refine ⟨fun hf => h1 hf', fun hf => by simp at hf, ?_⟩
      simp only []
      omega

private lemma fv_fold_iv (S : List Bool → List Bool) (q₁ : Polynomial ℕ) (w : List Bool)
    (m c : ℕ) : ∀ (l : List Bool) (st : ℕ × Bool × ℕ), FvIv w m st →
      FvIv w m (l.foldl (fun st _ => fvStep S q₁ w m c st) st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons a l ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (fvStep_iv S q₁ w m c st h)

set_option maxHeartbeats 2000000 in
/-- The retry-scan machine is polytime. -/
private theorem isPolyTime_fvRun {S : List Bool → List Bool}
    (hS : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S)) (q₁ : Polynomial ℕ) :
    IsPolyTime (fun a : List Bool × ℕ × ℕ => fvRun S q₁ a.1 a.2.1 a.2.2) := by
  have hInit : IsPolyTime (fun a : List Bool × ℕ × ℕ => (0, false, parseM a.1 + 1)) := by
    have h1 : IsPolyTime (fun a : List Bool × ℕ × ℕ => parseM a.1 + 1) :=
      isPolyTime_comp (f := fun a : List Bool × ℕ × ℕ => a.1)
        (g := fun w : List Bool => parseM w + 1) isPolyTime_fst
        (isPolyTime_comp (f := fun w : List Bool => parseM w)
          (g := fun pm : ℕ => pm + 1) isPolyTime_parseM
          (isPolyTime_comp (f := fun pm : ℕ => (pm, 1))
            (g := fun p : ℕ × ℕ => p.1 + p.2)
            (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_addNat))
    exact isPolyTime_pair (isPolyTime_const 0)
      (isPolyTime_pair (isPolyTime_const false) h1)
  have hStep := isPolyTime_fvStep hS q₁
  have hFold : IsPolyTime (fun p : (List Bool × ℕ × ℕ) × List Bool =>
      p.2.foldl (fun b g => fvStep S q₁ p.1.1 p.1.2.1 p.1.2.2 b)
        (0, false, parseM p.1.1 + 1)) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 8) ?_
    intro a done rem
    show (bitEncode (done.foldl (fun b g => fvStep S q₁ a.1 a.2.1 a.2.2 b)
        (0, false, parseM a.1 + 1))).length ≤
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 8).eval
        (bitEncode (a, done ++ rem)).length
    -- abstract the fold state
    obtain ⟨st, hfold⟩ : ∃ st, done.foldl (fun b g => fvStep S q₁ a.1 a.2.1 a.2.2 b)
        (0, false, parseM a.1 + 1) = st := ⟨_, rfl⟩
    rw [hfold]
    -- the invariant
    have hinit : FvIv a.1 a.2.1 (0, false, parseM a.1 + 1) :=
      ⟨fun hf => by simp at hf; rfl, fun hf => by simp at hf, le_refl _⟩
    have hiv : FvIv a.1 a.2.1 (done.foldl (fun b g => fvStep S q₁ a.1 a.2.1 a.2.2 b)
        (0, false, parseM a.1 + 1)) :=
      fv_fold_iv S q₁ a.1 a.2.1 a.2.2 done (0, false, parseM a.1 + 1) hinit
    rw [hfold] at hiv
    obtain ⟨hiv1, hiv2, hiv3⟩ := hiv
    -- the size facts
    have hdle : st.1 ≤ a.2.1 := by
      by_cases hf : st.2.1 = true
      · exact Nat.le_of_lt (hiv2 hf)
      · have hf' : st.2.1 = false := by cases hb : st.2.1 <;> simp_all
        have h0 : st.1 = 0 := hiv1 hf'
        omega
    have hkle : st.2.2 ≤ parseM a.1 + 1 := hiv3
    -- arithmetic facts about the input encoding (hoisted, no by-blocks)
    rcases a with ⟨w, m, c⟩
    have hX2 : 6 * w.length + 2 ≤ (bitEncode ((w, m, c), done ++ rem)).length := by
      have h1 : (bitEncode (w, m, c)).length
          ≤ (bitEncode ((w, m, c), done ++ rem)).length := by
        simp only [bitEncode_pair, List.length_append, length_delimit]
        omega
      have h2 : 6 * w.length + 2 ≤ (bitEncode (w, m, c)).length := by
        simp only [bitEncode_pair, bitEncode_pair, List.length_append, length_delimit,
          bitEncode_listBool_len]
        omega
      omega
    have hpm : parseM w ≤ 2 * w.length + 2 := by
      have h1 := parseLst_len w
      unfold parseM
      omega
    -- the state encoding split
    have hsplit : (bitEncode st).length = 2 * (bitEncode st.1).length
        + (bitEncode st.2.2).length + 4 := by
      rcases st with ⟨d, f, k⟩
      simp only [bitEncode_pair, bitEncode_pair, List.length_append, length_delimit,
        bitEncode_bool, List.length_cons, List.length_nil]
      omega
    -- st.2.2's encoding
    have hkle' : st.2.2 ≤ parseM w + 1 := hkle
    have hk4 : st.2.2 ≤ 4 * (bitEncode ((w, m, c), done ++ rem)).length + 6 := by
      omega
    have hkenc : (bitEncode st.2.2).length
        ≤ (bitEncode ((w, m, c), done ++ rem)).length + 4 := by
      have hlt := four_pow_lt_size ((bitEncode ((w, m, c), done ++ rem)).length) st.2.2 hk4
      have hbits := bits_length_le ((bitEncode ((w, m, c), done ++ rem)).length + 4) st.2.2 hlt
      rw [bitEncN_len, ← Nat.size_eq_bits_len]
      exact hbits
    -- st.1's encoding
    have hmenc : (bitEncode m).length ≤ (bitEncode ((w, m, c), done ++ rem)).length := by
      have h1 : (bitEncode (w, m, c)).length
          ≤ (bitEncode ((w, m, c), done ++ rem)).length := by
        simp only [bitEncode_pair, List.length_append, length_delimit]
        omega
      have h2 : (bitEncode m).length ≤ (bitEncode (w, m, c)).length := by
        simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_listBool_len]
        omega
      exact Nat.le_trans h2 h1
    have hdenc : (bitEncode st.1).length ≤ (bitEncode m).length := by
      rw [bitEncN_len, bitEncN_len]
      exact Nat.size_le_size hdle
    -- assemble
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  -- fvRun a = the fold over five copies
  have hFiv : IsPolyTime (fun w : List Bool => fivCopy w) := by
    have t1 : IsPolyTime (fun w : List Bool => w ++ w) :=
      isPolyTime_comp (f := fun w : List Bool => (w, w))
        (g := fun p : List Bool × List Bool => p.1 ++ p.2)
        (isPolyTime_pair isPolyTime_id isPolyTime_id) isPolyTime_append
    have t2 : IsPolyTime (fun w : List Bool => w ++ w ++ w) :=
      isPolyTime_comp (f := fun w : List Bool => (w ++ w, w))
        (g := fun p : List Bool × List Bool => p.1 ++ p.2)
        (isPolyTime_pair t1 isPolyTime_id) isPolyTime_append
    have t3 : IsPolyTime (fun w : List Bool => w ++ w ++ w ++ w) :=
      isPolyTime_comp (f := fun w : List Bool => (w ++ w ++ w, w))
        (g := fun p : List Bool × List Bool => p.1 ++ p.2)
        (isPolyTime_pair t2 isPolyTime_id) isPolyTime_append
    exact isPolyTime_comp (f := fun w : List Bool => (w ++ w ++ w ++ w, w))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair t3 isPolyTime_id) isPolyTime_append
  have hPrep : IsPolyTime (fun a : List Bool × ℕ × ℕ => (a, fivCopy a.1)) :=
    isPolyTime_pair isPolyTime_id
      (isPolyTime_comp (f := fun a : List Bool × ℕ × ℕ => a.1)
        (g := fun w : List Bool => fivCopy w) isPolyTime_fst hFiv)
  have hComp := isPolyTime_comp (f := fun a : List Bool × ℕ × ℕ => (a, fivCopy a.1))
    (g := fun p : (List Bool × ℕ × ℕ) × List Bool =>
      p.2.foldl (fun b g => fvStep S q₁ p.1.1 p.1.2.1 p.1.2.2 b)
        (0, false, parseM p.1.1 + 1)) hPrep hFold
  have hEq : (fun a : List Bool × ℕ × ℕ =>
      (fivCopy a.1).foldl (fun b g => fvStep S q₁ a.1 a.2.1 a.2.2 b)
        (0, false, parseM a.1 + 1)) = (fun a : List Bool × ℕ × ℕ =>
      fvRun S q₁ a.1 a.2.1 a.2.2) := by
    funext a
    unfold fvRun
    rfl
  exact hEq ▸ hComp

/-! #### F3b pieces 3-5: the worklist step, the outer fold, and the final machine -/

set_option maxHeartbeats 2000000 in
private theorem isPolyTime_fipStep {S P : List Bool → List Bool}
    (hS : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S))
    (hP : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) P)) (q₁ : Polynomial ℕ) :
    IsPolyTime (fun q : (List Bool × FSt) × Bool => fipStep S P q₁ q.1.1 q.1.2) := by
  have hS' : IsPolyTime S := isPolyTime_of_raw hS
  have hP' : IsPolyTime P := isPolyTime_of_raw hP
  set U := (List Bool × FSt) × Bool with hU
  -- projections
  have hw : IsPolyTime (fun q : U => q.1.1) := ipt11
  have hst : IsPolyTime (fun q : U => q.1.2) := ipt12
  have hwl : IsPolyTime (fun q : U => q.1.2.1) :=
    isPolyTime_comp ipt12 isPolyTime_fst
  have hc0 : IsPolyTime (fun q : U => q.1.2.2.1) :=
    isPolyTime_comp (f := fun q : U => q.1.2)
      (g := fun st : FSt => st.2.1) ipt12
      (isPolyTime_comp (f := fun st : FSt => st.2)
        (g := fun pr : ℕ × List ℕ => pr.1) isPolyTime_snd isPolyTime_fst)
  have hout : IsPolyTime (fun q : U => q.1.2.2.2) :=
    isPolyTime_comp (f := fun q : U => q.1.2)
      (g := fun st : FSt => st.2.2) ipt12
      (isPolyTime_comp (f := fun st : FSt => st.2)
        (g := fun pr : ℕ × List ℕ => pr.2) isPolyTime_snd isPolyTime_snd)
  -- m-head
  have hm : IsPolyTime (fun q : U => whead q.1.2.1) :=
    isPolyTime_comp (f := fun q : U => (q.1.2.1, 0))
      (g := fun pr : List ℕ × ℕ => pr.1[pr.2]?.getD 0)
      (isPolyTime_pair hwl (isPolyTime_const 0)) (isPolyTime_listGetD 0)
  -- derived
  have hPMw : IsPolyTime (fun q : U => parseM q.1.1) :=
    isPolyTime_comp hw isPolyTime_parseM
  have hwlen : IsPolyTime (fun q : U => q.1.2.1.length) :=
    isPolyTime_comp hwl isPolyTime_listLength
  -- the guard
  have h2a : IsPolyTime (fun q : U => 2 * parseM q.1.1) :=
    isPolyTime_comp (f := fun q : U => (2, parseM q.1.1))
      (g := fun pr : ℕ × ℕ => pr.1 * pr.2)
      (isPolyTime_pair (isPolyTime_const 2) hPMw) isPolyTime_mulNat
  have h2p : IsPolyTime (fun q : U => 2 * parseM q.1.1 + 2) :=
    isPolyTime_comp (f := fun q : U => (2 * parseM q.1.1, 2))
      (g := fun pr : ℕ × ℕ => pr.1 + pr.2)
      (isPolyTime_pair h2a (isPolyTime_const 2)) isPolyTime_addNat
  have hcge : IsPolyTime (fun q : U => decide (q.1.2.2.1 ≥ 2 * parseM q.1.1 + 2)) :=
    isPolyTime_comp (f := fun q : U => (2 * parseM q.1.1 + 2, q.1.2.2.1))
      (g := fun pr : ℕ × ℕ => decide (pr.1 ≤ pr.2))
      (isPolyTime_pair h2p hc0) isPolyTime_leNat
  have hnil : IsPolyTime (fun q : U => decide (q.1.2.1.length = 0)) :=
    isPolyTime_comp (isPolyTime_pair hwlen (isPolyTime_const 0)) isPolyTime_eqNat
  have hGuard : IsPolyTime (fun q : U =>
      decide (q.1.2.2.1 ≥ 2 * parseM q.1.1 + 2) || decide (q.1.2.1.length = 0)) :=
    isPolyTime_comp (isPolyTime_pair hcge hnil) isPolyTime_or
  -- the P-test
  have hPm : IsPolyTime (fun q : U => P (encW (whead q.1.2.1))) :=
    isPolyTime_comp (isPolyTime_comp hm isPolyTime_encW) hP'
  have hPmLen : IsPolyTime (fun q : U => (P (encW (whead q.1.2.1))).length) :=
    isPolyTime_comp hPm isPolyTime_listLength
  have hPm1 : IsPolyTime (fun q : U => decide ((P (encW (whead q.1.2.1))).length = 1)) :=
    isPolyTime_comp (isPolyTime_pair hPmLen (isPolyTime_const 1)) isPolyTime_eqNat
  have hPmHead : IsPolyTime (fun q : U => (P (encW (whead q.1.2.1)))[0]?.getD false) :=
    isPolyTime_comp (isPolyTime_pair hPm (isPolyTime_const 0)) (isPolyTime_listGetD false)
  have hPmT : IsPolyTime (fun q : U =>
      decide ((P (encW (whead q.1.2.1)))[0]?.getD false = true)) :=
    isPolyTime_congr hPmHead
      (fun q => by cases (P (encW (whead q.1.2.1)))[0]?.getD false <;> rfl)
  have hPtest : IsPolyTime (fun q : U =>
      decide ((P (encW (whead q.1.2.1))).length = 1 ∧ (P (encW (whead q.1.2.1)))[0]?.getD false = true)) :=
    isPolyTime_congr (isPolyTime_comp (isPolyTime_pair hPm1 hPmT) isPolyTime_and)
      (fun q => by
        by_cases c1 : (P (encW (whead q.1.2.1))).length = 1
        · by_cases c2 : (P (encW (whead q.1.2.1)))[0]?.getD false = true
          · simp_all <;> rfl
          · simp_all <;> rfl
        · simp_all <;> rfl)
  -- the fvRun call and its projections
  have hcall : IsPolyTime (fun q : U => fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_pair hw (isPolyTime_pair hm hc0)) (isPolyTime_fvRun hS q₁)
  have hfv1 : IsPolyTime (fun q : U => (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1) :=
    isPolyTime_comp hcall isPolyTime_fst
  have hfvb : IsPolyTime (fun q : U => (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).2.1) :=
    isPolyTime_comp (f := fun q : U => fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1)
      (g := fun st : ℕ × Bool × ℕ => st.2.1) hcall
      (isPolyTime_comp (f := fun st : ℕ × Bool × ℕ => st.2)
        (g := fun pr : Bool × ℕ => pr.1) isPolyTime_snd isPolyTime_fst)
  have hdiv : IsPolyTime (fun q : U => whead q.1.2.1 / (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1) :=
    isPolyTime_comp (isPolyTime_pair hm hfv1) isPolyTime_divNat
  -- branch components
  have hrest : IsPolyTime (fun q : U => (q.1.2.1).drop 1) :=
    isPolyTime_comp (f := fun q : U => (1, q.1.2.1))
      (g := fun pr : ℕ × List ℕ => pr.2.drop pr.1)
      (isPolyTime_pair (isPolyTime_const 1) hwl) isPolyTime_listDropN
  have hinc : IsPolyTime (fun q : U => q.1.2.2.1 + 1) :=
    isPolyTime_comp (f := fun q : U => (q.1.2.2.1, 1))
      (g := fun pr : ℕ × ℕ => pr.1 + pr.2)
      (isPolyTime_pair hc0 (isPolyTime_const 1)) isPolyTime_addNat
  have hE1 : IsPolyTime (fun q : U =>
      ((q.1.2.1).drop 1, q.1.2.2.1 + 1, whead q.1.2.1 :: q.1.2.2.2)) :=
    isPolyTime_pair hrest
      (isPolyTime_pair hinc
        (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hm isPolyTime_singleton) hout)
          isPolyTime_append))
  have hmid2 : IsPolyTime (fun q : U => whead q.1.2.1 / (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1 :: (q.1.2.1).drop 1) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hdiv isPolyTime_singleton) hrest)
      isPolyTime_append
  have hE2 : IsPolyTime (fun q : U =>
      ((fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1 :: whead q.1.2.1 / (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1 :: (q.1.2.1).drop 1, q.1.2.2.1 + 1, q.1.2.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hfv1 isPolyTime_singleton) hmid2)
        isPolyTime_append)
      (isPolyTime_pair hinc hout)
  have hE3 : IsPolyTime (fun q : U =>
      (([] : List ℕ), q.1.2.2.1 + 1, ([] : List ℕ))) :=
    isPolyTime_pair (isPolyTime_const [])
      (isPolyTime_pair hinc (isPolyTime_const []))
  -- assemble
  have hEq : (fun q : U => fipStep S P q₁ q.1.1 q.1.2) =
      (fun q : U =>
        if decide (q.1.2.2.1 ≥ 2 * parseM q.1.1 + 2) || decide (q.1.2.1.length = 0)
        then q.1.2
        else if decide ((P (encW (whead q.1.2.1))).length = 1 ∧ (P (encW (whead q.1.2.1)))[0]?.getD false = true)
        then ((q.1.2.1).drop 1, q.1.2.2.1 + 1, whead q.1.2.1 :: q.1.2.2.2)
        else if (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).2.1
        then ((fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1 :: whead q.1.2.1 / (fvRun S q₁ q.1.1 (whead q.1.2.1) q.1.2.2.1).1 :: (q.1.2.1).drop 1, q.1.2.2.1 + 1, q.1.2.2.2)
        else (([] : List ℕ), q.1.2.2.1 + 1, ([] : List ℕ))) := by
    funext q
    rfl
  rw [hEq]
  exact isPolyTime_ite hGuard hst
    (isPolyTime_ite hPtest hE1 (isPolyTime_ite hfvb hE2 hE3))

/-- The quadratic comparison for the outer-fold size bound. -/
private lemma quad_bound : ∀ X a : ℕ, 6 * a + 1 ≤ X →
    2 * (8 * a * a) + 54 * a + 52 ≤ X * X + 10 * X + 52 := by
  intro X a h
  have h1 : (6 * a + 1) * (6 * a + 1) ≤ X * X := Nat.mul_le_mul h h
  have h2 : (6 * a + 1) * (6 * a + 1) = 36 * a * a + 12 * a + 1 := by ring
  have h3 : 10 * (6 * a + 1) ≤ 10 * X := Nat.mul_le_mul_left _ h
  have h4 : 10 * (6 * a + 1) = 60 * a + 10 := by ring
  have h6 : 2 * (8 * a * a) ≤ 36 * a * a := by
    have h6a : 2 * (8 * a * a) = (16 * a) * a := by ring
    rw [h6a]
    exact Nat.mul_le_mul_right a (by omega)
  omega

set_option maxHeartbeats 2000000 in
private theorem isPolyTime_fipFold {S P : List Bool → List Bool}
    (hS : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S))
    (hP : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) P)) (q₁ : Polynomial ℕ) :
    IsPolyTime (fun w : List Bool => fipFold S P q₁ w) := by
  have hInit : IsPolyTime (fun w : List Bool =>
      ([parseN w], (0 : ℕ), ([] : List ℕ))) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_parseN isPolyTime_singleton)
      (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_const []))
  have hStep := isPolyTime_fipStep hS hP q₁
  have hFiv : IsPolyTime (fun w : List Bool => fivCopy w) := by
    have t1 : IsPolyTime (fun w : List Bool => w ++ w) :=
      isPolyTime_comp (f := fun w : List Bool => (w, w))
        (g := fun pr : List Bool × List Bool => pr.1 ++ pr.2)
        (isPolyTime_pair isPolyTime_id isPolyTime_id) isPolyTime_append
    have t2 : IsPolyTime (fun w : List Bool => w ++ w ++ w) :=
      isPolyTime_comp (f := fun w : List Bool => (w ++ w, w))
        (g := fun pr : List Bool × List Bool => pr.1 ++ pr.2)
        (isPolyTime_pair t1 isPolyTime_id) isPolyTime_append
    have t3 : IsPolyTime (fun w : List Bool => w ++ w ++ w ++ w) :=
      isPolyTime_comp (f := fun w : List Bool => (w ++ w ++ w, w))
        (g := fun pr : List Bool × List Bool => pr.1 ++ pr.2)
        (isPolyTime_pair t2 isPolyTime_id) isPolyTime_append
    exact isPolyTime_comp (f := fun w : List Bool => (w ++ w ++ w ++ w, w))
      (g := fun pr : List Bool × List Bool => pr.1 ++ pr.2)
      (isPolyTime_pair t3 isPolyTime_id) isPolyTime_append
  have hFold : IsPolyTime (fun p : List Bool × List Bool =>
      p.2.foldl (fun b g => fipStep S P q₁ p.1 b) ([parseN p.1], 0, [])) := by
    refine isPolyTime_foldlCtx hInit hStep
      (Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 52) ?_
    intro a done rem
    show (bitEncode (done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ)))).length ≤
      (Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 52).eval
        (bitEncode (a, done ++ rem)).length
    obtain ⟨st, hfold⟩ : ∃ st, done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ)) = st := ⟨_, rfl⟩
    rw [hfold]
    -- the fold facts
    have hsinit : SizeIv (max (parseN a) 1) ([parseN a], (0 : ℕ), ([] : List ℕ)) := by
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with he1 | he2
        · rw [he1]; exact Nat.le_max_left _ _
        · exact absurd he2 (by simp)
      · exact absurd he (by simp)
    have hslen : ([parseN a], (0 : ℕ), ([] : List ℕ)).1.length
        + ([parseN a], (0 : ℕ), ([] : List ℕ)).2.2.length
        ≤ 1 + ([parseN a], (0 : ℕ), ([] : List ℕ)).2.1 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have hscap : ([parseN a], (0 : ℕ), ([] : List ℕ)).2.1 ≤ 2 * parseM a + 2 := by simp
    have hs : SizeIv (max (parseN a) 1) (done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ))) :=
      fold_size S P q₁ a (max (parseN a) 1) done ([parseN a], (0 : ℕ), ([] : List ℕ)) hsinit
    have hlen : (done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ))).1.length
        + (done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ))).2.2.length
        ≤ 1 + (done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ))).2.1 :=
      fold_len_le S P q₁ a done ([parseN a], (0 : ℕ), ([] : List ℕ)) hslen
    have hcap : (done.foldl (fun b g => fipStep S P q₁ a b)
        ([parseN a], (0 : ℕ), ([] : List ℕ))).2.1 ≤ 2 * parseM a + 2 :=
      fold_cap_le S P q₁ a done ([parseN a], (0 : ℕ), ([] : List ℕ)) hscap
    rw [hfold] at hs hlen hcap
    -- the state size bound
    have hsz := fip_state_size S P q₁ a st hs hlen hcap
    -- X ≥ 6|a| + 1
    have hX : 6 * a.length + 1 ≤ (bitEncode (a, done ++ rem)).length := by
      simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_listBool_len,
        bitEncode_append]
      omega
    have hqb := quad_bound ((bitEncode (a, done ++ rem)).length) a.length hX
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun w : List Bool => (w, fivCopy w)) :=
    isPolyTime_pair isPolyTime_id hFiv
  have hComp := isPolyTime_comp hPrep hFold
  have hEq : (fun w : List Bool =>
      (fivCopy w).foldl (fun b g => fipStep S P q₁ w b)
        ([parseN w], (0 : ℕ), ([] : List ℕ))) =
      (fun w : List Bool => fipFold S P q₁ w) := by
    funext w
    rfl
  rw [← hEq]
  exact hComp

private theorem isPolyTime_fipF {S P : List Bool → List Bool}
    (hS : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S))
    (hP : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) P)) (q₁ : Polynomial ℕ) :
    IsPolyTime (fun w : List Bool => fipF S P q₁ w) := by
  have hFold := isPolyTime_fipFold hS hP q₁
  have h1 : IsPolyTime (fun w : List Bool => (fipFold S P q₁ w).2.2) :=
    isPolyTime_comp (f := fun w : List Bool => fipFold S P q₁ w)
      (g := fun st : FSt => st.2.2) hFold
      (isPolyTime_comp (f := fun st : FSt => st.2)
        (g := fun p : ℕ × List ℕ => p.2) isPolyTime_snd isPolyTime_snd)
  have h2 : IsPolyTime (fun w : List Bool => (fipFold S P q₁ w).2.2.reverse) :=
    isPolyTime_comp (f := fun w : List Bool => (fipFold S P q₁ w).2.2)
      (g := fun l : List ℕ => l.reverse) h1 isPolyTime_reverseN
  have h3 : IsPolyTime (fun w : List Bool =>
      ((fipFold S P q₁ w).2.2.reverse).flatMap encW) :=
    isPolyTime_comp (f := fun w : List Bool => (fipFold S P q₁ w).2.2.reverse)
      (g := fun l : List ℕ => l.flatMap encW) h2
      (isPolyTime_flatMap (h := fun n : ℕ => encW n) isPolyTime_encW)
  exact isPolyTime_congr h3 (fun w => rfl)

/-- The statement-side machine certificate. -/
private theorem fipF_raw_cert {S P : List Bool → List Bool}
    (hS : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S))
    (hP : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) P)) (q₁ : Polynomial ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) (fun w : List Bool => fipF S P q₁ w)) :=
  raw_of_isPolyTime (isPolyTime_fipF hS hP q₁)

/-! #### F4: the final ℚ-bound (statement form) -/

private lemma flatMap_encW_nil {l : List ℕ} (h : l.flatMap encW = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons e t =>
    exfalso
    simp only [List.flatMap_cons] at h
    have h1 := (List.append_eq_nil_iff.mp h).1
    rw [encW] at h1
    have h2 := (List.append_eq_nil_iff.mp h1).2
    exact absurd h2 (by decide)

/-- On the statement's input shape, the fold's output is `[]` only when the
`facAux` run aborted. -/
private lemma fipF_nil_iff_abort (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (hP : ∀ m, P (enc m) = [decide m.Prime]) (N : ℕ) (r : List Bool) (hN : 2 ≤ N) :
    fipF S P q₁ (enc N ++ r) = [] →
      facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) r
        (2 * (enc N).length + 2) 0 [N] [] = [] := by
  intro hf
  have hw : parseM (enc N ++ r) ≤ (enc N ++ r).length := by
    rw [parseM_enc N r, List.length_append]
    omega
  have hres := fipFold_result S P q₁ (enc N ++ r) hP hw
  rw [parseN_enc N r, parseM_enc N r, encW_eq N] at hres
  have hdrop : (enc N ++ r).drop (enc N).length = r := by
    rw [List.drop_append]
    simp
  rw [hdrop] at hres
  unfold fipF at hf
  have hnil : (fipFold S P q₁ (enc N ++ r)).2.2.reverse = [] :=
    flatMap_encW_nil hf
  exact (hnil ▸ hres).symm

open Classical in
/-- The machine's probability bound, in the statement's ℚ form. -/
private theorem fip_final (S P : List Bool → List Bool) (q₁ : Polynomial ℕ)
    (hP : ∀ m, P (enc m) = [decide m.Prime])
    (h1 : ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ))
    (N : ℕ) (hN : 2 ≤ N) :
    (2/3 : ℚ) * 2 ^ ((2 * (enc N).length + 2) * ((enc N).length + 1)
        * q₁.eval (enc N).length) ≤
      ((Finset.univ.filter (fun r : Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        IsFactorizationOutput N (fipF S P q₁ (enc N ++ List.ofFn r)))).card : ℚ) := by
  classical
  have hn2 : 2 ≤ (enc N).length := by
    have := length_enc N
    omega
  have hlen : (enc N).length ≤ 2 * (enc N).length + 2 := by omega
  have hfb := fip_bound S P q₁ hP h1 N (enc N).length hN hn2 hlen
  -- the good set contains the complement of Bad
  have hsub : (Finset.univ \ Finset.univ.filter (fun σ :
        Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) (List.ofFn σ)
          (2 * (enc N).length + 2) 0 [N] [] = [])) ⊆
      Finset.univ.filter (fun r :
        Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        IsFactorizationOutput N (fipF S P q₁ (enc N ++ List.ofFn r))) := by
    intro r hr
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr ⊢
    have hne : facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1)
        (List.ofFn r) (2 * (enc N).length + 2) 0 [N] [] ≠ [] := hr
    have hcorr := fipF_correct S P q₁ hP N (List.ofFn r) hN
    rcases hcorr with hf | hiso
    · exact absurd (fipF_nil_iff_abort S P q₁ hP N (List.ofFn r) hN hf) hne
    · exact hiso
  have hcard := Finset.card_le_card hsub
  -- the ℚ-cast
  have hq : (2/3 : ℚ) * 2 ^ ((2 * (enc N).length + 2) * ((enc N).length + 1)
      * q₁.eval (enc N).length) ≤
      ((Finset.univ \ Finset.univ.filter (fun σ :
        Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) (List.ofFn σ)
          (2 * (enc N).length + 2) 0 [N] [] = [])).card : ℚ) := by
    have hshape : ((2 : ℚ) / 3) * 2 ^ ((2 * (enc N).length + 2) * ((enc N).length + 1)
        * q₁.eval (enc N).length)
        = (2 * 2 ^ ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length)) / 3 := by
      field_simp
    rw [hshape, div_le_iff₀ (by norm_num : ((0:ℚ) < 3))]
    have hfb' : 2 * 2 ^ ((2 * (enc N).length + 2) * ((enc N).length + 1)
        * q₁.eval (enc N).length)
        ≤ ((Finset.univ \ Finset.univ.filter (fun σ :
        Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) (List.ofFn σ)
          (2 * (enc N).length + 2) 0 [N] [] = [])).card) * 3 := by
      have hc : (Finset.univ \ Finset.univ.filter (fun σ :
        Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) (List.ofFn σ)
          (2 * (enc N).length + 2) 0 [N] [] = [])).card * 3
          = 3 * (Finset.univ \ Finset.univ.filter (fun σ :
        Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
          * q₁.eval (enc N).length) → Bool =>
        facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) (List.ofFn σ)
          (2 * (enc N).length + 2) 0 [N] [] = [])).card :=
        Nat.mul_comm _ _
      rw [hc]
      exact hfb
    exact_mod_cast hfb'
  calc (2/3 : ℚ) * 2 ^ ((2 * (enc N).length + 2) * ((enc N).length + 1)
        * q₁.eval (enc N).length)
      ≤ ((Finset.univ \ Finset.univ.filter (fun σ :
          Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
            * q₁.eval (enc N).length) → Bool =>
          facAux S P q₁ (q₁.eval (enc N).length) ((enc N).length + 1) (List.ofFn σ)
            (2 * (enc N).length + 2) 0 [N] [] = [])).card : ℚ) := hq
    _ ≤ ((Finset.univ.filter (fun r :
          Fin ((2 * (enc N).length + 2) * ((enc N).length + 1)
            * q₁.eval (enc N).length) → Bool =>
          IsFactorizationOutput N (fipF S P q₁ (enc N ++ List.ofFn r)))).card : ℚ) :=
      by exact_mod_cast hcard

end OMA.R_wpc_factoring_in_p_R1.FipMain

open OMA.R_wpc_factoring_in_p_R1.FipMain

def H1 : Prop :=
  ∃ (S : List Bool → List Bool) (q₁ : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) S) ∧
    ∀ N : ℕ, 2 ≤ N → ¬ N.Prime →
      (2/3 : ℚ) * 2 ^ (q₁.eval (enc N).length) ≤
        ((Finset.univ.filter (fun r : Fin (q₁.eval (enc N).length) → Bool =>
          let d := valBE (S (enc N ++ List.ofFn r));
          1 < d ∧ N % d = 0 ∧ d < N)).card : ℚ)

def H2 : Prop :=
  ∃ (P : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) P) ∧
    ∀ N : ℕ, P (enc N) = [decide (N.Prime)]

theorem main : H1 → H2 → type_of% @OMA.S_wpc_factoring_in_p.main := by
  intro h1 h2
  obtain ⟨S, q₁, hS, h1spec⟩ := h1
  obtain ⟨P, hPraw, hPspec⟩ := h2
  refine ⟨fipF S P q₁, Polynomial.C 2 * (Polynomial.X + Polynomial.C 1)
      * (Polynomial.X + Polynomial.C 1) * q₁, fipF_raw_cert hS hPraw q₁, ?_⟩
  intro N hN
  have hqeval : (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1)
      * (Polynomial.X + Polynomial.C 1) * q₁).eval (enc N).length
      = (2 * (enc N).length + 2) * ((enc N).length + 1) * q₁.eval (enc N).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [hqeval]
  exact fip_final S P q₁ hPspec h1spec N hN

end OMA.R_wpc_factoring_in_p_R1

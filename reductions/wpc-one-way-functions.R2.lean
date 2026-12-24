import OMAStatements.S_wpc_one_way_functions

import Mathlib

-- Credit: @tempico
namespace OMA.R_wpc_one_way_functions_R2
open OMA.S_wpc_one_way_functions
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
namespace R2Witness
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib PolytimeMachines Computability Turing RawBridge
private def MillerRabinMachine : Prop :=
  IsPolyTime (fun c : ℕ => decide (Nat.Prime c))
private def SamplerMachine (sample : List Bool → ℕ) : Prop :=
  IsPolyTime sample
theorem isPolyTime_sqModVar : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.1 % p.2) := by
  have hsqr : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.1) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_fst isPolyTime_fst) isPolyTime_mulNat
  exact isPolyTime_comp (isPolyTime_pair hsqr isPolyTime_snd) isPolyTime_modNat
theorem isPolyTime_sqModVarVN : IsPolyTime (fun p : ℕ × ℕ => p.2 * p.2 % p.1) := by
  have hsqr : IsPolyTime (fun p : ℕ × ℕ => p.2 * p.2) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_snd) isPolyTime_mulNat
  exact isPolyTime_comp (isPolyTime_pair hsqr isPolyTime_fst) isPolyTime_modNat
theorem isPolyTime_outPairGlue :
    IsPolyTime (fun p : ℕ × ℕ => delimit (bitEncode p.1) ++ bitEncode p.2) := by
  have hL : IsPolyTime (fun p : ℕ × ℕ => delimit (bitEncode p.1)) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_encNat)
      isPolyTime_delimit
  have hR : IsPolyTime (fun p : ℕ × ℕ => bitEncode p.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_encNat
  exact isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_append
private def fGKval (parse : List Bool → List Bool × ℕ) (sample : List Bool → ℕ)
    (x : List Bool) : List Bool :=
  delimit (bitEncode (sample (parse x).1)) ++
    bitEncode ((parse x).2 * (parse x).2 % sample (parse x).1)
theorem fGK_polytime (parse : List Bool → List Bool × ℕ) (sample : List Bool → ℕ)
    (hparse : IsPolyTime parse) (hsamp : SamplerMachine sample) :
    IsPolyTime (fGKval parse sample) := by
  have hN : IsPolyTime (fun x => sample (parse x).1) :=
    isPolyTime_comp (isPolyTime_comp hparse isPolyTime_fst) hsamp
  have hv : IsPolyTime (fun x => (parse x).2) :=
    isPolyTime_comp hparse isPolyTime_snd
  have hNV : IsPolyTime (fun x => ((parse x).2, sample (parse x).1)) :=
    isPolyTime_pair hv hN
  have hy : IsPolyTime (fun x => (parse x).2 * (parse x).2 % sample (parse x).1) :=
    isPolyTime_comp hNV isPolyTime_sqModVar
  have hNY : IsPolyTime (fun x => (sample (parse x).1,
      (parse x).2 * (parse x).2 % sample (parse x).1)) :=
    isPolyTime_pair hN hy
  have hcomp : IsPolyTime (fun x => (fun p : ℕ × ℕ =>
      delimit (bitEncode p.1) ++ bitEncode p.2) (sample (parse x).1,
      (parse x).2 * (parse x).2 % sample (parse x).1)) :=
    isPolyTime_comp hNY isPolyTime_outPairGlue
  have heq : (fun x => (fun p : ℕ × ℕ =>
      delimit (bitEncode p.1) ++ bitEncode p.2) (sample (parse x).1,
      (parse x).2 * (parse x).2 % sample (parse x).1))
      = fGKval parse sample := by
    funext x; rfl
  exact heq ▸ hcomp
theorem fGK_tm2 (parse : List Bool → List Bool × ℕ) (sample : List Bool → ℕ)
    (hparse : IsPolyTime parse) (hsamp : SamplerMachine sample) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (fGKval parse sample)) :=
  raw_of_isPolyTime (fGK_polytime parse sample hparse hsamp)
private def lamDbl (n s : ℕ) : ℕ :=
  if decide (2 * (2 * s) ^ 3 ≤ n) then 2 * s else s
lemma lamDbl_ge (n s : ℕ) : s ≤ lamDbl n s := by
  unfold lamDbl; split <;> omega
lemma lamDbl_le (n s : ℕ) : lamDbl n s ≤ 2 * s := by
  unfold lamDbl; split <;> omega
lemma lamDbl_go (n s : ℕ) (h : 2 * (2 * s) ^ 3 ≤ n) : lamDbl n s = 2 * s := by
  unfold lamDbl; rw [if_pos (by simp [h])]
lemma lamDbl_stop (n s : ℕ) (h : ¬ 2 * (2 * s) ^ 3 ≤ n) : lamDbl n s = s := by
  unfold lamDbl; rw [if_neg (by simp [h])]
lemma lamDbl_Q (n s : ℕ) (h : 2 * s ^ 3 ≤ n) : 2 * (lamDbl n s) ^ 3 ≤ n := by
  by_cases hgo : 2 * (2 * s) ^ 3 ≤ n
  · rw [lamDbl_go n s hgo]; exact hgo
  · rw [lamDbl_stop n s hgo]; exact h
lemma foldl_lamDbl_le (n : ℕ) : ∀ (l : List ℕ) (s : ℕ),
    l.foldl (fun (st : ℕ) (_ : ℕ) => lamDbl n st) s ≤ 2 ^ l.length * s := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons w l ih =>
    intro s
    have hstep : lamDbl n s ≤ 2 * s := lamDbl_le n s
    calc (w :: l).foldl (fun (st : ℕ) (_ : ℕ) => lamDbl n st) s
        = l.foldl (fun (st : ℕ) (_ : ℕ) => lamDbl n st) (lamDbl n s) := rfl
      _ ≤ 2 ^ l.length * lamDbl n s := ih (lamDbl n s)
      _ ≤ 2 ^ l.length * (2 * s) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (l.length + 1) * s := by rw [Nat.pow_succ]; ring
lemma foldl_iterate {f : ℕ → ℕ} : ∀ (l : List ℕ) (s : ℕ),
    l.foldl (fun (st : ℕ) (_ : ℕ) => f st) s = f^[l.length] s := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons w l ih =>
    intro s
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    exact ih (f s)
lemma revPows_length (k : ℕ) : (revPows k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [revPows, List.length_cons, ih]
private def lamOf (n : ℕ) : ℕ :=
  (revPows (encodeNat n).length).foldl (fun (s : ℕ) (_ : ℕ) => lamDbl n s) 1
lemma lamOf_eq_iterate (n : ℕ) :
    lamOf n = (lamDbl n)^[((encodeNat n).length)] 1 := by
  unfold lamOf
  rw [foldl_iterate, revPows_length]
lemma iterate_lamDbl_ge (n k : ℕ) : 1 ≤ (lamDbl n)^[k] 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (lamDbl_ge n _)
lemma iterate_lamDbl_Q (n k : ℕ) (h2 : 2 ≤ n) :
    2 * ((lamDbl n)^[k] 1) ^ 3 ≤ n := by
  induction k with
  | zero => simpa using h2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact lamDbl_Q n _ ih
lemma iterate_lamDbl_disj (n k : ℕ) :
    (lamDbl n)^[k] 1 = 2 ^ k ∨ ¬ 2 * (2 * (lamDbl n)^[k] 1) ^ 3 ≤ n := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hcond : 2 * (2 * (lamDbl n)^[k] 1) ^ 3 ≤ n
    · rcases ih with h | h
      · left; rw [lamDbl_go n _ hcond, h, Nat.pow_succ]; ring
      · exact absurd hcond h
    · right; rw [lamDbl_stop n _ hcond]; exact hcond
lemma iterate_fix (f : ℕ → ℕ) (h : ∀ s : ℕ, 1 ≤ s → f s = s) (k : ℕ) :
    f^[k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', h _ (by rw [ih]), ih]
lemma nat_lt_two_pow_encodeNat_length (n : ℕ) :
    n < 2 ^ (encodeNat n).length := by
  have h := ofBitsLE_lt_two_pow (encodeNat n)
  rwa [ofBitsLE_encodeNat] at h
lemma lamDbl_stop_small (n : ℕ) (hn : n ≤ 1) (s : ℕ) (hs : 1 ≤ s) :
    lamDbl n s = s := by
  have h2s : (2 : ℕ) ≤ 2 * s := by omega
  have h8 : (2 : ℕ) ^ 3 ≤ (2 * s) ^ 3 := Nat.pow_le_pow_left h2s 3
  exact lamDbl_stop n s (by omega)
theorem lamOf_stop (n : ℕ) : ¬ 2 * (2 * lamOf n) ^ 3 ≤ n := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · rw [lamOf_eq_iterate,
      iterate_fix (lamDbl n) (fun s hs => lamDbl_stop_small n (by omega) s hs) _]
    have h8 : (2 * (1 : ℕ)) ^ 3 = 8 := rfl
    omega
  · rw [lamOf_eq_iterate]
    have hQ := iterate_lamDbl_Q n ((encodeNat n).length) hge
    rcases iterate_lamDbl_disj n ((encodeNat n).length) with h | h
    · exfalso
      rw [h] at hQ
      have hpm : (2 ^ ((encodeNat n).length)) ^ 3
          = 2 ^ ((encodeNat n).length * 3) := by rw [Nat.pow_mul]
      rw [hpm] at hQ
      have hlt := nat_lt_two_pow_encodeNat_length n
      have hle : 2 ^ ((encodeNat n).length)
          ≤ 2 ^ ((encodeNat n).length * 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · exact h
theorem lamOf_window (n : ℕ) (h2 : 2 ≤ n) :
    1 ≤ lamOf n ∧ 2 * lamOf n ^ 3 ≤ n ∧ 2 * (2 * lamOf n) ^ 3 > n := by
  have h1 := iterate_lamDbl_ge n ((encodeNat n).length)
  have h2' := iterate_lamDbl_Q n ((encodeNat n).length) h2
  have h3 := lamOf_stop n
  rw [lamOf_eq_iterate] at h3 ⊢
  exact ⟨h1, h2', by omega⟩
lemma bitEncode_listNat_length_ge (l : List ℕ) :
    l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have h : bitEncode (m :: l) = delimit (bitEncode m) ++ bitEncode l := rfl
    rw [h, List.length_append, List.length_cons]
    have h1 : (1 : ℕ) ≤ (delimit (bitEncode m)).length := by
      simp only [length_delimit]; omega
    omega
theorem isPolyTime_lamOf : IsPolyTime (lamOf : ℕ → ℕ) := by
  have hS : IsPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hN : IsPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have h2s : IsPolyTime (fun q : (ℕ × ℕ) × ℕ => 2 * q.1.2) :=
    isPolyTime_comp (f := fun q : (ℕ × ℕ) × ℕ => (2, q.1.2))
      (g := fun p : ℕ × ℕ => p.1 * p.2)
      (isPolyTime_pair (isPolyTime_const 2) hS) isPolyTime_mulNat
  have hC2 : IsPolyTime (fun q : (ℕ × ℕ) × ℕ => (2 * q.1.2, 2 * q.1.2)) :=
    isPolyTime_pair h2s h2s
  have hC3 : IsPolyTime (fun q : (ℕ × ℕ) × ℕ => (2 * q.1.2) * (2 * q.1.2)) :=
    isPolyTime_comp hC2 isPolyTime_mulNat
  have hC4 : IsPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      (2 * q.1.2, (2 * q.1.2) * (2 * q.1.2))) :=
    isPolyTime_pair h2s hC3
  have hCube : IsPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      (2 * q.1.2) * ((2 * q.1.2) * (2 * q.1.2))) :=
    isPolyTime_comp hC4 isPolyTime_mulNat
  have h2Cube : IsPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      2 * ((2 * q.1.2) * ((2 * q.1.2) * (2 * q.1.2)))) :=
    isPolyTime_comp (f := fun q : (ℕ × ℕ) × ℕ =>
        (2, (2 * q.1.2) * ((2 * q.1.2) * (2 * q.1.2))))
      (g := fun p : ℕ × ℕ => p.1 * p.2)
      (isPolyTime_pair (isPolyTime_const 2) hCube) isPolyTime_mulNat
  have hCond : IsPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      decide (2 * ((2 * q.1.2) * ((2 * q.1.2) * (2 * q.1.2))) ≤ q.1.1)) :=
    isPolyTime_comp (isPolyTime_pair h2Cube hN) isPolyTime_leNat
  have hStep : IsPolyTime (fun q : (ℕ × ℕ) × ℕ => lamDbl q.1.1 q.1.2) := by
    have hcub : ∀ s : ℕ, (2 * s) ^ 3 = 2 * s * ((2 * s) * (2 * s)) := by
      intro s
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
        Nat.pow_zero]
      ring
    have heq : (fun q : (ℕ × ℕ) × ℕ => lamDbl q.1.1 q.1.2) =
        (fun q : (ℕ × ℕ) × ℕ =>
          if decide (2 * ((2 * q.1.2) * ((2 * q.1.2) * (2 * q.1.2))) ≤ q.1.1)
          then 2 * q.1.2 else q.1.2) := by
      funext q
      unfold lamDbl
      rw [hcub]
    exact heq ▸ isPolyTime_ite hCond h2s hS
  have hInit : IsPolyTime (fun _ : ℕ => (1 : ℕ)) := isPolyTime_const 1
  have hB : ∀ (a : ℕ) (done rem : List ℕ),
      (bitEncode (done.foldl
        (fun (b : ℕ) (g : ℕ) => lamDbl ((a, b), g).1.1 ((a, b), g).1.2) 1)).length ≤
      (Polynomial.X + Polynomial.C 1).eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    show (bitEncode (done.foldl (fun (st : ℕ) (_ : ℕ) => lamDbl a st) 1)).length ≤
      (Polynomial.X + Polynomial.C 1).eval (bitEncode (a, done ++ rem)).length
    have hbd : done.foldl (fun (st : ℕ) (_ : ℕ) => lamDbl a st) 1 ≤ 2 ^ done.length := by
      simpa using foldl_lamDbl_le a done 1
    rw [bitEncode_nat_eq]
    have hlt2 : done.foldl (fun (st : ℕ) (_ : ℕ) => lamDbl a st) 1
        < 2 ^ (done.length + 1) := by
      have hp1 : (1 : ℕ) ≤ 2 ^ done.length := Nat.one_le_two_pow
      have hp2 : 2 ^ (done.length + 1) = 2 ^ done.length * 2 := Nat.pow_succ _ _
      omega
    have hmain := encodeNat_length_le_of_lt_two_pow _ _ hlt2
    have hD : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 :=
      length_delimit _
    have hlst := bitEncode_listNat_length_ge (done ++ rem)
    have hdl : done.length ≤ (done ++ rem).length := by
      simp [List.length_append]
    have hlen : done.length + 1
        ≤ 2 * (bitEncode a).length + 1 + (bitEncode (done ++ rem)).length := by
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [bitEncode_pair a (done ++ rem), List.length_append, length_delimit]
    omega
  have hFold : IsPolyTime (fun p : ℕ × List ℕ =>
      p.2.foldl (fun (b : ℕ) (g : ℕ) => lamDbl ((p.1, b), g).1.1 ((p.1, b), g).1.2) 1) :=
    isPolyTime_foldlCtx hInit hStep (Polynomial.X + Polynomial.C 1) hB
  have hPrep : IsPolyTime (fun n : ℕ => (n, revPows (encodeNat n).length)) :=
    isPolyTime_pair isPolyTime_id isPolyTime_powersDesc
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun n : ℕ => (revPows (encodeNat n).length).foldl
      (fun (s : ℕ) (_ : ℕ) => lamDbl n s) 1) = lamOf := rfl
  exact heq ▸ hComp
private def takeStep (j : ℕ) (acc : List Bool) (b : Bool) : ℕ × List Bool :=
  if decide (j = 0) then (0, acc) else (j - 1, acc ++ [b])
lemma takeStep_zero (acc : List Bool) (b : Bool) : takeStep 0 acc b = (0, acc) := by
  simp [takeStep]
lemma takeStep_succ (j : ℕ) (acc : List Bool) (b : Bool) :
    takeStep (j + 1) acc b = (j, acc ++ [b]) := by
  simp [takeStep]
lemma foldl_take_acc : ∀ (t : List Bool) (j : ℕ) (acc : List Bool),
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
lemma take_foldl_size (t : List Bool) : ∀ (j : ℕ) (acc : List Bool),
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
private def dropStep (j : ℕ) (acc : List Bool) (b : Bool) : ℕ × List Bool :=
  if decide (j = 0) then (0, acc ++ [b]) else (j - 1, acc)
lemma dropStep_zero (acc : List Bool) (b : Bool) :
    dropStep 0 acc b = (0, acc ++ [b]) := by
  simp [dropStep]
lemma dropStep_succ (j : ℕ) (acc : List Bool) (b : Bool) :
    dropStep (j + 1) acc b = (j, acc) := by
  simp [dropStep]
lemma foldl_drop_acc : ∀ (t : List Bool) (j : ℕ) (acc : List Bool),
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
lemma drop_foldl_size (t : List Bool) : ∀ (j : ℕ) (acc : List Bool),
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
theorem isPolyTime_listTake : IsPolyTime (fun p : ℕ × List Bool => p.2.take p.1) := by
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
theorem isPolyTime_listDrop : IsPolyTime (fun p : ℕ × List Bool => p.2.drop p.1) := by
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
private def parseGK (x : List Bool) : List Bool × ℕ :=
  (x.take (x.length - 4 * lamOf x.length),
   valBE (x.drop (x.length - 4 * lamOf x.length)))
theorem parseGK_polytime : IsPolyTime parseGK := by
  have hlen : IsPolyTime (fun x : List Bool => x.length) := isPolyTime_listLength
  have hlam : IsPolyTime (fun x : List Bool => lamOf x.length) :=
    isPolyTime_comp hlen isPolyTime_lamOf
  have h4l : IsPolyTime (fun x : List Bool => 4 * lamOf x.length) :=
    isPolyTime_comp (f := fun x : List Bool => (4, lamOf x.length))
      (g := fun p : ℕ × ℕ => p.1 * p.2)
      (isPolyTime_pair (isPolyTime_const 4) hlam) isPolyTime_mulNat
  have hk : IsPolyTime (fun x : List Bool => x.length - 4 * lamOf x.length) :=
    isPolyTime_comp (isPolyTime_pair hlen h4l) isPolyTime_subNat
  have h1 : IsPolyTime (fun x : List Bool =>
      x.take (x.length - 4 * lamOf x.length)) :=
    isPolyTime_comp (isPolyTime_pair hk isPolyTime_id) isPolyTime_listTake
  have h2 : IsPolyTime (fun x : List Bool =>
      x.drop (x.length - 4 * lamOf x.length)) :=
    isPolyTime_comp (isPolyTime_pair hk isPolyTime_id) isPolyTime_listDrop
  have h3 : IsPolyTime (fun x : List Bool =>
      valBE (x.drop (x.length - 4 * lamOf x.length))) :=
    isPolyTime_comp h2 isPolyTime_valBE
  have heq : (fun x : List Bool =>
      (x.take (x.length - 4 * lamOf x.length),
       valBE (x.drop (x.length - 4 * lamOf x.length)))) = parseGK := rfl
  exact heq ▸ isPolyTime_pair h1 h3
theorem fGK_polytime_parseGK (sample : List Bool → ℕ) (hsamp : SamplerMachine sample) :
    IsPolyTime (fGKval parseGK sample) :=
  fGK_polytime parseGK sample parseGK_polytime hsamp
theorem fGK_tm2_parseGK (sample : List Bool → ℕ) (hsamp : SamplerMachine sample) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (fGKval parseGK sample)) :=
  raw_of_isPolyTime (fGK_polytime_parseGK sample hsamp)
theorem lamOf_seedFit (n : ℕ) (hn : 16 ≤ n) : 4 * lamOf n ≤ n := by
  have hw := lamOf_window n (by omega)
  rcases Nat.lt_or_ge (lamOf n) 2 with h | h
  · omega
  · have h2 : (2 : ℕ) ≤ lamOf n ^ 2 := by nlinarith
    have h5 : lamOf n * 2 ≤ lamOf n ^ 3 := by
      rw [Nat.pow_succ]
      have h6 := Nat.mul_le_mul_left (lamOf n) h2
      rwa [Nat.mul_comm (lamOf n) (lamOf n ^ 2)] at h6
    have h3 : 4 * lamOf n ≤ 2 * lamOf n ^ 3 := by omega
    omega
theorem parseGK_droplen (x : List Bool) :
    (x.drop (x.length - 4 * lamOf x.length)).length = 4 * lamOf x.length
      ∨ 4 * lamOf x.length > x.length := by
  rw [List.length_drop]
  omega
theorem parseGK_valWindow (x : List Bool) (hfit : 4 * lamOf x.length ≤ x.length) :
    (parseGK x).2 < 2 ^ (4 * lamOf x.length) := by
  have hd : (x.drop (x.length - 4 * lamOf x.length)).length
      = 4 * lamOf x.length := by
    rcases parseGK_droplen x with h | h
    · exact h
    · omega
  have h := valBE_lt_two_pow (x.drop (x.length - 4 * lamOf x.length))
  rw [hd] at h
  show valBE (x.drop (x.length - 4 * lamOf x.length)) < 2 ^ (4 * lamOf x.length)
  exact h
theorem parseGK_splitlen (x : List Bool) (hfit : 4 * lamOf x.length ≤ x.length) :
    (parseGK x).1.length + 4 * lamOf x.length = x.length := by
  show (x.take (x.length - 4 * lamOf x.length)).length
      + 4 * lamOf x.length = x.length
  rw [List.length_take]
  omega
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
theorem fGK_out_parse (parse : List Bool → List Bool × ℕ) (sample : List Bool → ℕ)
    (z x : List Bool) :
    fGKval parse sample z = fGKval parse sample x ↔
      (sample (parse z).1 = sample (parse x).1 ∧
        (parse z).2 * (parse z).2 % sample (parse z).1
          = (parse x).2 * (parse x).2 % sample (parse x).1) := by
  constructor
  · intro h
    have hu : undelimit (fGKval parse sample z) = undelimit (fGKval parse sample x) := by
      rw [h]
    have hz : undelimit (fGKval parse sample z)
        = some (bitEncode (sample (parse z).1),
            bitEncode ((parse z).2 * (parse z).2 % sample (parse z).1)) :=
      undelimit_delimit _ _
    have hx : undelimit (fGKval parse sample x)
        = some (bitEncode (sample (parse x).1),
            bitEncode ((parse x).2 * (parse x).2 % sample (parse x).1)) :=
      undelimit_delimit _ _
    rw [hz, hx] at hu
    have hN := congrArg (Option.map Prod.fst) hu
    have hy := congrArg (Option.map Prod.snd) hu
    simp at hN hy
    exact ⟨bitEncode_injective hN, bitEncode_injective hy⟩
  · rintro ⟨hN, hy⟩
    show delimit (bitEncode (sample (parse z).1))
        ++ bitEncode ((parse z).2 * (parse z).2 % sample (parse z).1)
      = delimit (bitEncode (sample (parse x).1))
        ++ bitEncode ((parse x).2 * (parse x).2 % sample (parse x).1)
    rw [hN] at hy ⊢
    rw [hy]
private def InvQualW (N : ℕ) (g : ℕ → ℕ) (y : ℕ) : Prop :=
  Nat.gcd (g y) N = 1 ∧ g y * g y % N = y
private def InvSuccW (N : ℕ) (g : ℕ → ℕ) (v : ℕ) : Prop := InvQualW N g (v * v % N)
private def InvBadW (N : ℕ) (g : ℕ → ℕ) (v : ℕ) : Prop :=
  InvSuccW N g v ∧
    (v % N = g (v * v % N) % N ∨ v % N = (N - g (v * v % N) % N) % N)
private def invG (invert : ℕ × List Bool × List Bool → List Bool) (n : ℕ) (coins : List Bool)
    (N y : ℕ) : ℕ :=
  (parseGK (invert (n, delimit (bitEncode N) ++ bitEncode y, coins))).2
theorem fGK_bridge_succ (sample : List Bool → ℕ) (x : List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (coins : List Bool)
    (hsucc : fGKval parseGK sample
      (invert (x.length, fGKval parseGK sample x, coins)) = fGKval parseGK sample x) :
    (parseGK (invert (x.length, fGKval parseGK sample x, coins))).2
      * (parseGK (invert (x.length, fGKval parseGK sample x, coins))).2
      % sample (parseGK x).1
      = (parseGK x).2 * (parseGK x).2 % sample (parseGK x).1
    ∧ sample (parseGK (invert (x.length, fGKval parseGK sample x, coins))).1
      = sample (parseGK x).1 := by
  obtain ⟨hN, hy⟩ := (fGK_out_parse parseGK sample
    (invert (x.length, fGKval parseGK sample x, coins)) x).mp hsucc
  exact ⟨by rw [hN] at hy; exact hy, hN⟩
theorem fGK_bridge_event (sample : List Bool → ℕ) (x : List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (coins : List Bool)
    (hsucc : fGKval parseGK sample
      (invert (x.length, fGKval parseGK sample x, coins)) = fGKval parseGK sample x)
    (hunit : Nat.gcd
        (parseGK (invert (x.length, fGKval parseGK sample x, coins))).2
        (sample (parseGK x).1) = 1) :
    InvSuccW (sample (parseGK x).1)
      (invG invert x.length coins (sample (parseGK x).1))
      (parseGK x).2 := by
  obtain ⟨hroot, hN⟩ := fGK_bridge_succ sample x invert coins hsucc
  show Nat.gcd (parseGK (invert (x.length, fGKval parseGK sample x, coins))).2
      (sample (parseGK x).1) = 1 ∧
    (parseGK (invert (x.length, fGKval parseGK sample x, coins))).2
      * (parseGK (invert (x.length, fGKval parseGK sample x, coins))).2
      % sample (parseGK x).1
      = (parseGK x).2 * (parseGK x).2 % sample (parseGK x).1
  exact ⟨hunit, hroot⟩
end R2Witness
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
namespace R2InvCall
open Computability Turing PolyTimeGen
open LocalBitstring LocalBitstring.BitstringEncoding
theorem invCall_compose {α : Type} {ea : α → List Bool}
    {F : α → ℕ × List Bool × List Bool}
    (invert : ℕ × List Bool × List Bool → List Bool)
    (hpre : Nonempty (TM2ComputableInPolyTime ea
        OMA.S_wpc_one_way_functions.encodeInverterInput F))
    (hinv : Nonempty (TM2ComputableInPolyTime
        OMA.S_wpc_one_way_functions.encodeInverterInput id invert)) :
    Nonempty (TM2ComputableInPolyTime ea id (fun x => invert (F x))) :=
  tm2CompPolyGen ⟨none⟩ hpre hinv
theorem invCall_compose_post {α : Type} {ea : α → List Bool}
    {F : α → ℕ × List Bool × List Bool}
    (invert : ℕ × List Bool × List Bool → List Bool)
    {G : List Bool → List Bool}
    (hpre : Nonempty (TM2ComputableInPolyTime ea
        OMA.S_wpc_one_way_functions.encodeInverterInput F))
    (hinv : Nonempty (TM2ComputableInPolyTime
        OMA.S_wpc_one_way_functions.encodeInverterInput id invert))
    (hpost : Nonempty (TM2ComputableInPolyTime id id G)) :
    Nonempty (TM2ComputableInPolyTime ea id (fun x => G (invert (F x)))) :=
  tm2CompPolyGen ⟨false⟩ (invCall_compose invert hpre hinv) hpost
section Build1
private def emitOB3 : List Bool → List (Option Bool)
  | [] => []
  | false :: _ => []
  | true :: b :: r => some b :: emitOB3 r
  | true :: [] => []
private def emitOB2 : List Bool → List (Option Bool)
  | [] => []
  | false :: r => none :: emitOB3 r
  | true :: b :: r => some b :: emitOB2 r
  | true :: [] => []
private def emitOB1 : List Bool → List (Option Bool)
  | [] => []
  | false :: r => none :: emitOB2 r
  | true :: b :: r => some true :: emitOB1 r
  | true :: [] => []
private theorem emitOB3_blocks (v : List Bool) : emitOB3 (delimit v) = v.map some := by
  induction v with
  | nil => rfl
  | cons _b v ih => simp only [delimit, List.cons_append, emitOB3, ih, List.map_cons]
private theorem emitOB2_blocks (y : List Bool) (r : List Bool) :
    emitOB2 (delimit y ++ r) = y.map some ++ [none] ++ emitOB3 r := by
  induction y generalizing r with
  | nil => rfl
  | cons b y ih =>
    simp only [delimit, List.cons_append, emitOB2, ih, List.map_cons, List.cons_append]
private theorem emitOB1_blocks (x : List Bool) (r : List Bool) :
    emitOB1 (delimit x ++ r) = List.replicate x.length (some true) ++ [none] ++ emitOB2 r := by
  induction x generalizing r with
  | nil => rfl
  | cons b x ih =>
    simp only [delimit, List.cons_append, emitOB1, ih, List.length_cons, List.replicate_succ,
      List.cons_append]
private theorem emitOB_encodeInverterInput (x y v : List Bool) :
    emitOB1 (delimit x ++ delimit y ++ delimit v)
      = OMA.S_wpc_one_way_functions.encodeInverterInput (x.length, y, v) := by
  have h1 := emitOB1_blocks x (delimit y ++ delimit v)
  have h2 := emitOB2_blocks y (delimit v)
  have h3 := emitOB3_blocks v
  rw [List.append_assoc, h1, List.append_assoc, h2, h3]
  simp only [OMA.S_wpc_one_way_functions.encodeInverterInput, List.append_assoc]
private abbrev emitTM : Turing.FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun k => match k with
    | 0 => Bool
    | _ => Option Bool
  Λ := Fin 8
  main := 0
  σ := Option (Option Bool)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.branch (fun v => (v.getD none).getD false)
            (.goto (fun _ => 1))
            (.push 1 (fun _ => none) (.goto (fun _ => 2))))
          (.goto (fun _ => 6)))
    | 1 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.push 1 (fun _ => some true) (.goto (fun _ => 0)))
          (.goto (fun _ => 6)))
    | 2 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.branch (fun v => (v.getD none).getD false)
            (.goto (fun _ => 3))
            (.push 1 (fun _ => none) (.goto (fun _ => 4))))
          (.goto (fun _ => 6)))
    | 3 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.push 1 (fun v => some ((v.getD none).getD false)) (.goto (fun _ => 2)))
          (.goto (fun _ => 6)))
    | 4 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.branch (fun v => (v.getD none).getD false)
            (.goto (fun _ => 5))
            (.goto (fun _ => 6)))
          (.goto (fun _ => 6)))
    | 5 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.push 1 (fun v => some ((v.getD none).getD false)) (.goto (fun _ => 4)))
          (.goto (fun _ => 6)))
    | 6 =>
      .pop 0 (fun _ o => (some o : Option (Option Bool)))
        (.branch (fun v => (v.getD none).isSome)
          (.goto (fun _ => 6))
          (.goto (fun _ => 7)))
    | 7 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD none) (.goto (fun _ => 7)))
          (.load (fun _ => none) .halt))
private def obStk (t : List Bool) (w o : List (Option Bool)) (k : Fin 3) :
    List (emitTM.Γ k) :=
  match k with
  | 0 => t
  | 1 => w
  | 2 => o
private abbrev mkObCfg (l : Option (Fin 8)) (var : Option (Option Bool))
    (t : List Bool) (w o : List (Option Bool)) : emitTM.Cfg :=
  ⟨l, var, obStk t w o⟩
private lemma obUpd0 (t : List Bool) (w o : List (Option Bool)) (r : List Bool) :
    Function.update (obStk t w o) 0 r = obStk r w o := by
  funext k; fin_cases k <;> simp [obStk]
private lemma obUpd1 (t : List Bool) (w o w2 : List (Option Bool)) :
    Function.update (obStk t w o) 1 w2 = obStk t w2 o := by
  funext k; fin_cases k <;> simp [obStk]
private lemma obUpd2 (t : List Bool) (w o o2 : List (Option Bool)) :
    Function.update (obStk t w o) 2 o2 = obStk t w o2 := by
  funext k; fin_cases k <;> simp [obStk]
private lemma obStepEq {c c' : emitTM.Cfg} (h : emitTM.step c = some c') :
    (flip bind emitTM.step) (some c) = some c' := h
private lemma obChain1 {k : ℕ} {c c₁ c₂ : emitTM.Cfg} (h : emitTM.step c = some c₁)
    (hrest : (flip bind emitTM.step)^[k] (some c₁) = some c₂) :
    (flip bind emitTM.step)^[k + 1] (some c) = some c₂ := by
  rw [Function.iterate_add_apply, Function.iterate_one, obStepEq h, hrest]
private lemma obChain2 {k : ℕ} {c c₁ c₂ c₃ : emitTM.Cfg} (h1 : emitTM.step c = some c₁)
    (h2 : emitTM.step c₁ = some c₂) (hrest : (flip bind emitTM.step)^[k] (some c₂) = some c₃) :
    (flip bind emitTM.step)^[k + 2] (some c) = some c₃ := by
  rw [show k + 2 = (k + 1) + 1 from rfl, Function.iterate_add_apply, Function.iterate_one,
    obStepEq h1]
  exact obChain1 h2 hrest
private lemma obS1 (r : List Bool) (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 0) var (false :: r) w o) =
      some (mkObCfg (some 2) (some (some false)) r (none :: w) o) := by
  rw [show emitTM.step (mkObCfg (some 0) var (false :: r) w o) =
      some ⟨some 2, some (some false),
        Function.update (Function.update (obStk (false :: r) w o) 0 r) 1 (none :: w)⟩ from rfl,
    obUpd0, obUpd1]
private lemma obS2 (r : List Bool) (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 0) var (true :: r) w o) =
      some (mkObCfg (some 1) (some (some true)) r w o) := by
  rw [show emitTM.step (mkObCfg (some 0) var (true :: r) w o) =
      some ⟨some 1, some (some true), Function.update (obStk (true :: r) w o) 0 r⟩ from rfl,
    obUpd0]
private lemma obS3 (b : Bool) (r : List Bool) (w o : List (Option Bool))
    (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 1) var (b :: r) w o) =
      some (mkObCfg (some 0) (some (some b)) r (some true :: w) o) := by
  rw [show emitTM.step (mkObCfg (some 1) var (b :: r) w o) =
      some ⟨some 0, some (some b),
        Function.update (Function.update (obStk (b :: r) w o) 0 r) 1 (some true :: w)⟩ from rfl,
    obUpd0, obUpd1]
private lemma obS4 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 1) var [] w o) =
      some (mkObCfg (some 6) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 1) var [] w o) =
      some ⟨some 6, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS5 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 0) var [] w o) =
      some (mkObCfg (some 6) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 0) var [] w o) =
      some ⟨some 6, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS6 (r : List Bool) (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 2) var (false :: r) w o) =
      some (mkObCfg (some 4) (some (some false)) r (none :: w) o) := by
  rw [show emitTM.step (mkObCfg (some 2) var (false :: r) w o) =
      some ⟨some 4, some (some false),
        Function.update (Function.update (obStk (false :: r) w o) 0 r) 1 (none :: w)⟩ from rfl,
    obUpd0, obUpd1]
private lemma obS7 (r : List Bool) (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 2) var (true :: r) w o) =
      some (mkObCfg (some 3) (some (some true)) r w o) := by
  rw [show emitTM.step (mkObCfg (some 2) var (true :: r) w o) =
      some ⟨some 3, some (some true), Function.update (obStk (true :: r) w o) 0 r⟩ from rfl,
    obUpd0]
private lemma obS8 (b : Bool) (r : List Bool) (w o : List (Option Bool))
    (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 3) var (b :: r) w o) =
      some (mkObCfg (some 2) (some (some b)) r (some b :: w) o) := by
  rw [show emitTM.step (mkObCfg (some 3) var (b :: r) w o) =
      some ⟨some 2, some (some b),
        Function.update (Function.update (obStk (b :: r) w o) 0 r) 1 (some b :: w)⟩ from rfl,
    obUpd0, obUpd1]
private lemma obS9 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 3) var [] w o) =
      some (mkObCfg (some 6) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 3) var [] w o) =
      some ⟨some 6, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS10 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 2) var [] w o) =
      some (mkObCfg (some 6) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 2) var [] w o) =
      some ⟨some 6, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS11 (r : List Bool) (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 4) var (false :: r) w o) =
      some (mkObCfg (some 6) (some (some false)) r w o) := by
  rw [show emitTM.step (mkObCfg (some 4) var (false :: r) w o) =
      some ⟨some 6, some (some false), Function.update (obStk (false :: r) w o) 0 r⟩ from rfl,
    obUpd0]
private lemma obS12 (r : List Bool) (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 4) var (true :: r) w o) =
      some (mkObCfg (some 5) (some (some true)) r w o) := by
  rw [show emitTM.step (mkObCfg (some 4) var (true :: r) w o) =
      some ⟨some 5, some (some true), Function.update (obStk (true :: r) w o) 0 r⟩ from rfl,
    obUpd0]
private lemma obS13 (b : Bool) (r : List Bool) (w o : List (Option Bool))
    (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 5) var (b :: r) w o) =
      some (mkObCfg (some 4) (some (some b)) r (some b :: w) o) := by
  rw [show emitTM.step (mkObCfg (some 5) var (b :: r) w o) =
      some ⟨some 4, some (some b),
        Function.update (Function.update (obStk (b :: r) w o) 0 r) 1 (some b :: w)⟩ from rfl,
    obUpd0, obUpd1]
private lemma obS14 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 5) var [] w o) =
      some (mkObCfg (some 6) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 5) var [] w o) =
      some ⟨some 6, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS15 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 4) var [] w o) =
      some (mkObCfg (some 6) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 4) var [] w o) =
      some ⟨some 6, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS16 (b : Bool) (r : List Bool) (w o : List (Option Bool))
    (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 6) var (b :: r) w o) =
      some (mkObCfg (some 6) (some (some b)) r w o) := by
  rw [show emitTM.step (mkObCfg (some 6) var (b :: r) w o) =
      some ⟨some 6, some (some b), Function.update (obStk (b :: r) w o) 0 r⟩ from rfl,
    obUpd0]
private lemma obS17 (w o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 6) var [] w o) =
      some (mkObCfg (some 7) (some none) [] w o) := by
  rw [show emitTM.step (mkObCfg (some 6) var [] w o) =
      some ⟨some 7, some none, Function.update (obStk [] w o) 0 []⟩ from rfl, obUpd0]
private lemma obS18 (s : Option Bool) (ws o : List (Option Bool))
    (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 7) var [] (s :: ws) o) =
      some (mkObCfg (some 7) (some s) [] ws (s :: o)) := by
  rw [show emitTM.step (mkObCfg (some 7) var [] (s :: ws) o) =
      some ⟨some 7, some s,
        Function.update (Function.update (obStk [] (s :: ws) o) 1 ws) 2 (s :: o)⟩ from rfl,
    obUpd1, obUpd2]
private lemma obS19 (o : List (Option Bool)) (var : Option (Option Bool)) :
    emitTM.step (mkObCfg (some 7) var [] [] o) = some (mkObCfg none none [] [] o) := by
  rw [show emitTM.step (mkObCfg (some 7) var [] [] o) =
      some ⟨none, none, Function.update (obStk [] [] o) 1 []⟩ from rfl, obUpd1]
private lemma obFlush (ws o : List (Option Bool)) (var : Option (Option Bool)) :
    (flip bind emitTM.step)^[ws.length + 1] (some (mkObCfg (some 7) var [] ws o)) =
      some (mkObCfg none none [] [] (ws.reverse ++ o)) := by
  induction ws generalizing o var with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, obStepEq (obS19 o var),
      List.reverse_nil, List.nil_append]
  | cons s ws ih =>
    have hch : (flip bind emitTM.step)^[ws.length + 1 + 1]
        (some (mkObCfg (some 7) var [] (s :: ws) o)) =
        some (mkObCfg none none [] [] (ws.reverse ++ (s :: o))) :=
      obChain1 (obS18 s ws o var) (ih (s :: o) (some s))
    rw [List.length_cons, hch, List.reverse_cons, List.append_assoc,
      List.singleton_append]
private lemma obHaltEq (z : List (Option Bool)) :
    mkObCfg none none [] [] z = Turing.haltList emitTM z := by
  have hl : (mkObCfg none none [] [] z).l = Option.none := rfl
  have hv : (mkObCfg none none [] [] z).var = emitTM.initialState := rfl
  have hs : (mkObCfg none none [] [] z).stk = (Turing.haltList emitTM z).stk := by
    funext k
    fin_cases k <;> rfl
  rw [show mkObCfg none none [] [] z
        = ⟨(mkObCfg none none [] [] z).l, (mkObCfg none none [] [] z).var,
          (mkObCfg none none [] [] z).stk⟩ from rfl,
    hl, hv, hs]
  rfl
private lemma obFlushHalt (w o : List (Option Bool)) (var : Option (Option Bool)) :
    (flip bind emitTM.step)^[w.length + 1] (some (mkObCfg (some 7) var [] w o)) =
      some (Turing.haltList emitTM (w.reverse ++ o)) := by
  rw [obFlush w o var, obHaltEq]
private theorem obRun : ∀ (n : ℕ) (t : List Bool), t.length ≤ n →
    ∀ (var : Option (Option Bool)) (w o : List (Option Bool)),
    (∃ k, k ≤ 8 * t.length + 9 + w.length ∧
      (flip bind emitTM.step)^[k] (some (mkObCfg (some 0) var t w o)) =
        some (Turing.haltList emitTM (w.reverse ++ emitOB1 t ++ o))) ∧
    (∃ k, k ≤ 8 * t.length + 9 + w.length ∧
      (flip bind emitTM.step)^[k] (some (mkObCfg (some 2) var t w o)) =
        some (Turing.haltList emitTM (w.reverse ++ emitOB2 t ++ o))) ∧
    (∃ k, k ≤ 8 * t.length + 9 + w.length ∧
      (flip bind emitTM.step)^[k] (some (mkObCfg (some 4) var t w o)) =
        some (Turing.haltList emitTM (w.reverse ++ emitOB3 t ++ o))) ∧
    (∃ k, k ≤ 8 * t.length + 9 + w.length ∧
      (flip bind emitTM.step)^[k] (some (mkObCfg (some 6) var t w o)) =
        some (Turing.haltList emitTM (w.reverse ++ o))) := by
  intro n
  induction n with
  | zero =>
    intro t ht var w o
    cases t with
    | nil =>
      simp only [emitOB1, emitOB2, emitOB3, List.append_nil]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ⟨(w.length + 2) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS5 w o var)
            (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
      · exact ⟨(w.length + 2) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS10 w o var)
            (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
      · exact ⟨(w.length + 2) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS15 w o var)
            (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
      · exact ⟨(w.length + 1) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS17 w o var) (obFlushHalt w o (some none))⟩
    | cons a r => exact absurd ht (by simp)
  | succ n ih =>
    intro t ht var w o
    rcases t with _ | ⟨a, r⟩
    · simp only [emitOB1, emitOB2, emitOB3, List.append_nil]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ⟨(w.length + 2) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS5 w o var)
            (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
      · exact ⟨(w.length + 2) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS10 w o var)
            (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
      · exact ⟨(w.length + 2) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS15 w o var)
            (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
      · exact ⟨(w.length + 1) + 1, by simp only [List.length_nil]; omega,
          obChain1 (obS17 w o var) (obFlushHalt w o (some none))⟩
    · have hr : r.length ≤ n := by
        simp only [List.length_cons] at ht; omega
      cases a with
      | false =>
        obtain ⟨k2, hk2le, hk2ev⟩ := (ih r hr (some (some false)) (none :: w) o).2.1
        obtain ⟨k3, hk3le, hk3ev⟩ := (ih r hr (some (some false)) (none :: w) o).2.2.1
        obtain ⟨k4b, hk4ble, hk4bev⟩ := (ih r hr (some (some false)) w o).2.2.2
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine ⟨k2 + 1, ?_, ?_⟩
          · simp only [List.length_cons] at hk2le ⊢; omega
          · rw [obChain1 (obS1 r w o var) hk2ev]
            simp only [emitOB1, List.reverse_cons, List.append_assoc,
              List.cons_append, List.nil_append]
        · refine ⟨k3 + 1, ?_, ?_⟩
          · simp only [List.length_cons] at hk3le ⊢; omega
          · rw [obChain1 (obS6 r w o var) hk3ev]
            simp only [emitOB2, List.reverse_cons, List.append_assoc,
              List.cons_append, List.nil_append]
        · refine ⟨k4b + 1, ?_, ?_⟩
          · simp only [List.length_cons] at hk4ble ⊢; omega
          · rw [obChain1 (obS11 r w o var) hk4bev]
            simp only [emitOB3, List.append_nil]
        · refine ⟨k4b + 1, ?_, ?_⟩
          · simp only [List.length_cons] at hk4ble ⊢; omega
          · exact obChain1 (obS16 false r w o var) hk4bev
      | true =>
        rcases r with _ | ⟨b, r'⟩
        · simp only [emitOB1, emitOB2, emitOB3, List.append_nil]
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact ⟨w.length + 4, by simp only [List.length_cons, List.length_nil]; omega,
              obChain2 (obS2 ([] : List Bool) w o var) (obS4 w o (some (some true)))
                (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
          · exact ⟨w.length + 4, by simp only [List.length_cons, List.length_nil]; omega,
              obChain2 (obS7 ([] : List Bool) w o var) (obS9 w o (some (some true)))
                (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
          · exact ⟨w.length + 4, by simp only [List.length_cons, List.length_nil]; omega,
              obChain2 (obS12 ([] : List Bool) w o var) (obS14 w o (some (some true)))
                (obChain1 (obS17 w o (some none)) (obFlushHalt w o (some none)))⟩
          · exact ⟨(w.length + 1) + 2, by simp only [List.length_cons, List.length_nil]; omega,
              obChain1 (obS16 true ([] : List Bool) w o var)
                (obChain1 (obS17 w o (some (some true))) (obFlushHalt w o (some none)))⟩
        · have hr' : r'.length ≤ n := by
            simp only [List.length_cons] at ht; omega
          have hbr : (b :: r').length ≤ n := by
            simp only [List.length_cons] at ht; omega
          obtain ⟨j1, hj1le, hj1ev⟩ := (ih r' hr' (some (some b)) (some true :: w) o).1
          obtain ⟨j2, hj2le, hj2ev⟩ := (ih r' hr' (some (some b)) (some b :: w) o).2.1
          obtain ⟨j3, hj3le, hj3ev⟩ := (ih r' hr' (some (some b)) (some b :: w) o).2.2.1
          obtain ⟨j4, hj4le, hj4ev⟩ := (ih (b :: r') hbr (some (some true)) w o).2.2.2
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine ⟨j1 + 2, ?_, ?_⟩
            · simp only [List.length_cons] at hj1le ⊢; omega
            · rw [obChain2 (obS2 (b :: r') w o var) (obS3 b r' w o var) hj1ev]
              simp only [emitOB1, List.reverse_cons, List.append_assoc,
                List.cons_append, List.nil_append]
          · refine ⟨j2 + 2, ?_, ?_⟩
            · simp only [List.length_cons] at hj2le ⊢; omega
            · rw [obChain2 (obS7 (b :: r') w o var) (obS8 b r' w o var) hj2ev]
              simp only [emitOB2, List.reverse_cons, List.append_assoc,
                List.cons_append, List.nil_append]
          · refine ⟨j3 + 2, ?_, ?_⟩
            · simp only [List.length_cons] at hj3le ⊢; omega
            · rw [obChain2 (obS12 (b :: r') w o var) (obS13 b r' w o var) hj3ev]
              simp only [emitOB3, List.reverse_cons, List.append_assoc,
                List.cons_append, List.nil_append]
          · refine ⟨j4 + 1, ?_, ?_⟩
            · simp only [List.length_cons] at hj4le ⊢; omega
            · exact obChain1 (obS16 true (b :: r') w o var) hj4ev
private theorem emitOB_out (a : List Bool) :
    Nonempty (Turing.TM2OutputsInTime emitTM a (Option.some (emitOB1 a))
      ((Polynomial.C 8 * Polynomial.X + Polynomial.C 9).eval a.length)) := by
  have hinit : Turing.initList emitTM a = mkObCfg (some 0) none a [] [] := by
    have hl : (Turing.initList emitTM a).l = some 0 := rfl
    have hv : (Turing.initList emitTM a).var = none := rfl
    have hs : (Turing.initList emitTM a).stk = (mkObCfg (some 0) none a [] []).stk := by
      funext k
      fin_cases k <;> rfl
    rw [show Turing.initList emitTM a
          = ⟨(Turing.initList emitTM a).l, (Turing.initList emitTM a).var,
            (Turing.initList emitTM a).stk⟩ from rfl,
      hl, hv, hs]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := obRun a.length a (Nat.le_refl a.length) none [] []
  obtain ⟨k, hkle, hkev⟩ := hc1
  rw [List.reverse_nil, List.nil_append, List.append_nil, ← hinit] at hkev
  simp only [List.length_nil] at hkle
  refine ⟨⟨k, hkev⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private theorem emitOB_poly :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List (Option Bool) → List (Option Bool)) emitOB1) := by
  refine ⟨{
    tm := emitTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl (Option Bool)
    time := Polynomial.C 8 * Polynomial.X + Polynomial.C 9
    outputsFun := fun a => ?_
  }⟩
  change Turing.TM2OutputsInTime emitTM
    (List.map (Equiv.refl Bool).invFun (id a))
    (Option.some (List.map (Equiv.refl (Option Bool)).invFun (id (emitOB1 a))))
    ((Polynomial.C 8 * Polynomial.X + Polynomial.C 9).eval (id a).length)
  simp only [Equiv.refl, List.map_id, id_eq]
  exact Classical.choice (emitOB_out a)
end Build1
section Build3
open PolyTimeLib PolyTimeRatLib PolytimeMachines RawBridge
open LocalBitstring.ComplexityTheory
private lemma gcdStep_le {M : ℕ} {s : ℕ × ℕ} (h1 : s.1 ≤ M) (h2 : s.2 ≤ M) :
    (gcdStep s).1 ≤ M ∧ (gcdStep s).2 ≤ M := by
  rcases Nat.eq_zero_or_pos s.2 with h0 | hb
  · rw [show gcdStep s = s by simp [gcdStep, h0]]
    exact ⟨h1, h2⟩
  · rw [show gcdStep s = (s.2, s.1 % s.2) by simp [gcdStep, Nat.ne_of_gt hb]]
    exact ⟨h2, Nat.le_trans (Nat.mod_le _ _) h1⟩
private lemma gcd_two_step_half (a b : ℕ) (hb : 0 < b) (hab : 0 < a % b) :
    2 * (b % (a % b)) < b := by
  have hclt : a % b < b := Nat.mod_lt a hb
  rcases le_or_gt (a % b) (b / 2) with h1 | h2
  · have hmod : b % (a % b) < a % b := Nat.mod_lt b hab
    omega
  · have hb2 : b < 2 * (a % b) := by omega
    obtain ⟨d, hd⟩ : ∃ d, b / (a % b) = d := ⟨_, rfl⟩
    have hge : 0 < b / (a % b) := Nat.div_pos hclt.le hab
    rw [hd] at hge
    have hlt : d < 2 := by
      by_contra hc
      have hc2 : 2 ≤ d := by omega
      have h3 : 2 * (a % b) ≤ d * (a % b) := Nat.mul_le_mul_right _ hc2
      have h4 : b / (a % b) * (a % b) ≤ b := Nat.div_mul_le_self b (a % b)
      rw [hd] at h4
      exact absurd (h3.trans h4) (by omega)
    have hdm : (a % b) * d + b % (a % b) = b := by
      have h6 : (a % b) * (b / (a % b)) + b % (a % b) = b :=
        Nat.div_add_mod b (a % b)
      rw [hd] at h6
      exact h6
    have hd1 : d = 1 := by omega
    rw [hd1] at hdm
    simp only [Nat.mul_one] at hdm
    omega
private theorem exists_zero_fuel2 : ∀ (fuel a b : ℕ), b < 2 ^ fuel →
    ∃ k ≤ 2 * fuel, (gcdStep^[k] (a, b)).2 = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    refine ⟨0, by omega, ?_⟩
    show (gcdStep^[0] (a, b)).2 = 0
    rw [Function.iterate_zero_apply, hb0]
  | succ fuel ih =>
    intro a b hb
    rcases Nat.eq_zero_or_pos b with hb0 | hpos
    · refine ⟨0, by omega, ?_⟩
      show (gcdStep^[0] (a, b)).2 = 0
      rw [Function.iterate_zero_apply, hb0]
    · rcases Nat.eq_zero_or_pos (a % b) with hab0 | hab
      · refine ⟨1, by omega, ?_⟩
        rw [Function.iterate_one, gcdStep, if_neg (Nat.ne_of_gt hpos)]
        exact hab0
      · have hb2 : b < 2 ^ fuel * 2 := by rw [← Nat.pow_succ]; omega
        have hhalf := gcd_two_step_half a b hpos hab
        obtain ⟨m, hm⟩ : ∃ m, b % (a % b) = m := ⟨_, rfl⟩
        have hs1 : gcdStep (a, b) = (b, a % b) := by
          simp only [gcdStep, if_neg (Nat.ne_of_gt hpos)]
        have hs2 : gcdStep (b, a % b) = (a % b, m) := by
          simp only [gcdStep, if_neg (Nat.ne_of_gt hab), hm]
        have h2s : gcdStep^[2] (a, b) = (a % b, m) := by
          rw [Function.iterate_succ_apply, Function.iterate_one, hs1, hs2]
        have hmf : m < 2 ^ fuel := by omega
        obtain ⟨k, hkb, hk⟩ := ih (a % b) m hmf
        refine ⟨k + 2, by omega, ?_⟩
        rw [Function.iterate_add_apply, h2s]
        exact hk
private theorem gcd_iter_spec' (d K m N : ℕ) (hN : N < 2 ^ d) (hK : 2 * d ≤ K) :
    gcdStep^[K] (m, N) = (Nat.gcd m N, 0) := by
  rcases Nat.eq_zero_or_pos N with h0 | hb
  · rw [h0, gcdStep_iter_fixed, Nat.gcd_zero_right]
  · obtain ⟨k, hkb, hk⟩ := exists_zero_fuel2 d m N hN
    have hle : k ≤ K := Nat.le_trans hkb hK
    have hsplit : gcdStep^[K] (m, N) = gcdStep^[K - k] (gcdStep^[k] (m, N)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    have heta : gcdStep^[k] (m, N) = ((gcdStep^[k] (m, N)).1, 0) :=
      Prod.ext_iff.mpr ⟨rfl, hk⟩
    have hgcd := gcd_iter_gcd k m N
    rw [hk, Nat.gcd_zero_right] at hgcd
    have hfix : gcdStep^[K - k] ((gcdStep^[k] (m, N)).1, 0) = ((gcdStep^[k] (m, N)).1, 0) :=
      gcdStep_iter_fixed _ _
    rw [hsplit, heta, hfix, hgcd]
private lemma foldl_double_iterate (l : List Bool) (s : ℕ × ℕ) :
    l.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) s
      = gcdStep^[2 * l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    have h1 : (b :: l).foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) s
        = l.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st))
            (gcdStep (gcdStep s)) := by
      simp only [List.foldl_cons]
    have h2 : gcdStep (gcdStep s) = gcdStep^[2] s := rfl
    rw [h1, List.length_cons, ih (gcdStep (gcdStep s)), Nat.mul_add, Nat.mul_one,
      h2, ← Function.iterate_add_apply]
private lemma gcdFold2_state_le' (M : ℕ) (done : List Bool) :
    ∀ s : ℕ × ℕ, s.1 ≤ M → s.2 ≤ M →
    (done.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) s).1 ≤ M ∧
    (done.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) s).2 ≤ M := by
  induction done with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons b done ih =>
    intro s h1 h2
    obtain ⟨g1, g2⟩ := gcdStep_le h1 h2
    obtain ⟨g3, g4⟩ := gcdStep_le g1 g2
    exact ih (gcdStep (gcdStep s)) g3 g4
private lemma gcdFold2_state_le (a N : ℕ) (done : List Bool) :
    (done.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) (a, N)).1
      ≤ max a N ∧
    (done.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) (a, N)).2
      ≤ max a N :=
  gcdFold2_state_le' (max a N) done (a, N) (Nat.le_max_left a N) (Nat.le_max_right a N)
private lemma bitEncode_pair_len (a : ℕ × ℕ) :
    (bitEncode a).length = 2 * (encodeNat a.1).length + (encodeNat a.2).length + 1 := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
  omega
private lemma encodeNat_lt_two_pow (N : ℕ) :
    N < 2 ^ (encodeNat N).length := by
  have h1 := ofBitsLE_lt_two_pow (encodeNat N)
  rw [ofBitsLE_encodeNat] at h1
  exact h1
private theorem gcdFold2_spec' (d m N : ℕ) (done : List Bool) (hN : N < 2 ^ d)
    (hd : d ≤ done.length) :
    done.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) (m, N)
      = (Nat.gcd m N, 0) := by
  rw [foldl_double_iterate]
  exact gcd_iter_spec' d (2 * done.length) m N hN (by omega)
theorem isPolyTime_gcdStepD2 :
    IsPolyTime (fun p : ℕ × ℕ => gcdStep (gcdStep p)) := by
  have h1 : IsPolyTime (gcdStepD : ℕ × ℕ → ℕ × ℕ) := isPolyTime_gcdStepD
  have h2 : IsPolyTime (fun p : ℕ × ℕ => gcdStepD (gcdStepD p)) :=
    isPolyTime_comp h1 h1
  have heq : (fun p : ℕ × ℕ => gcdStepD (gcdStepD p))
      = (fun p : ℕ × ℕ => gcdStep (gcdStep p)) := by
    funext p
    rw [gcdStep_eq_gcdStepD, gcdStep_eq_gcdStepD]
  exact heq ▸ h2
theorem isPolyTime_gcdVar : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hInit : IsPolyTime (fun a : ℕ × ℕ => a) := isPolyTime_id
  have hStep : IsPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => gcdStep (gcdStep q.1.2)) := by
    have hP : IsPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    exact isPolyTime_comp (f := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2)
      (g := fun p : ℕ × ℕ => gcdStep (gcdStep p)) hP isPolyTime_gcdStepD2
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool =>
      p.2.foldl (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) p.1) := by
    refine isPolyTime_foldlCtx hInit hStep (Polynomial.C 3 * Polynomial.X
      + Polynomial.C 1) ?_
    intro a done rem
    obtain ⟨hu, hv⟩ := gcdFold2_state_le a.1 a.2 done
    have hX : (bitEncode a).length
        = 2 * (encodeNat a.1).length + (encodeNat a.2).length + 1 :=
      bitEncode_pair_len a
    have henc1 : (encodeNat (done.foldl
        (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) a).1).length
        ≤ (encodeNat a.1).length + (encodeNat a.2).length + 1 :=
      Nat.le_trans (encodeNat_length_mono hu) (encodeNat_length_le_max a.1 a.2)
    have henc2 : (encodeNat (done.foldl
        (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) a).2).length
        ≤ (encodeNat a.1).length + (encodeNat a.2).length + 1 :=
      Nat.le_trans (encodeNat_length_mono hv) (encodeNat_length_le_max a.1 a.2)
    have hinput : (bitEncode a).length
        ≤ (bitEncode (a, done ++ rem)).length := by
      have hR : (bitEncode (a, done ++ rem)).length
          = 2 * (bitEncode a).length + (bitEncode (done ++ rem)).length + 1 := by
        rw [bitEncode_pair, List.length_append, length_delimit]
        omega
      omega
    show (bitEncode (done.foldl
        (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) a)).length ≤
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1).eval
        (bitEncode (a, done ++ rem)).length
    rw [bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun a : ℕ × ℕ => (a, encodeNat a.2)) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_comp isPolyTime_snd isPolyTime_encNat)
  have hComp := isPolyTime_comp hPrep hFold
  have hComp1 : IsPolyTime (fun a : ℕ × ℕ =>
      ((encodeNat a.2).foldl
        (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) a).1) :=
    isPolyTime_comp hComp isPolyTime_fst
  have heq : (fun a : ℕ × ℕ =>
      ((encodeNat a.2).foldl
        (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) a).1)
      = (fun a : ℕ × ℕ => Nat.gcd a.1 a.2) := by
    funext a
    have h := gcdFold2_spec' ((encodeNat a.2).length) a.1 a.2 (encodeNat a.2)
      (encodeNat_lt_two_pow a.2) (Nat.le_refl _)
    show ((encodeNat a.2).foldl
      (fun (st : ℕ × ℕ) (_ : Bool) => gcdStep (gcdStep st)) (a.1, a.2)).1
      = Nat.gcd a.1 a.2
    rw [h]
  exact heq ▸ hComp1
end Build3
end R2InvCall
namespace R2Accounting
open PolytimeMachines Classical
private theorem gcd_mod_left' (a N : ℕ) : Nat.gcd (a % N) N = Nat.gcd a N := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (a % N) N ∣ a % N := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (a % N) N ∣ N := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd ((Nat.dvd_mod_iff h2).mp h1) h2
  · have h1 : Nat.gcd a N ∣ a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd a N ∣ N := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd ((Nat.dvd_mod_iff h2).mpr h1) h2
private theorem gcd_eq_zero_cases {x N : ℕ} (h : Nat.gcd x N = 0) : x = 0 ∧ N = 0 := by
  obtain ⟨k1, hk1⟩ := Nat.gcd_dvd_left x N
  obtain ⟨k2, hk2⟩ := Nat.gcd_dvd_right x N
  rw [h, Nat.zero_mul] at hk1 hk2
  exact ⟨hk1, hk2⟩
private theorem self_ne_neg_mod {m u : ℕ} (hm : 1 < m) (hodd : m % 2 = 1)
    (h0 : u % m ≠ 0) : u % m ≠ (m - u % m) % m := by
  intro h
  have hum : u % m < m := Nat.mod_lt _ (by omega)
  have h3 : (m - u % m) % m = m - u % m :=
    Nat.mod_eq_of_lt (by omega)
  rw [h3] at h
  have hmeven : m % 2 = 0 := by omega
  omega
private theorem sub_sq_mod_half {m a : ℕ} (h : 2 * a ≤ m) :
    (m - a) * (m - a) % m = a * a % m := by
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * a + t := ⟨m - 2 * a, by omega⟩
  have key : (a + t) * (a + t) = a * a + (2 * a + t) * t := by ring
  have hma : m - a = a + t := by omega
  rw [hma, ht]
  have hmod : (a + t) * (a + t) % (2 * a + t)
      = (a * a + (2 * a + t) * t) % (2 * a + t) := by rw [key]
  rw [hmod, Nat.add_mul_mod_self_left]
private theorem sub_sq_mod (m a : ℕ) (ha : a < m) :
    (m - a) * (m - a) % m = a * a % m := by
  rcases Nat.lt_or_ge (2 * a) m with h | h
  · exact sub_sq_mod_half h.le
  · have h2 : 2 * (m - a) ≤ m := by omega
    have h3 : m - (m - a) = a := by omega
    have hrec := sub_sq_mod_half (m := m) (a := m - a) h2
    rw [h3] at hrec
    exact hrec.symm
private theorem mod_sub_mod {N r p : ℕ} (hp : 0 < p) (hN : N % p = 0)
    (hrN : r ≤ N) (hr : r % p ≠ 0) : (N - r) % p = (p - r % p) % p := by
  have h1 : (N - r) % p < p := Nat.mod_lt _ hp
  have h2 : r % p < p := Nat.mod_lt _ hp
  have hsub : N - r + r = N := by omega
  have hmod : ((N - r) % p + r % p) % p = 0 := by
    rw [← Nat.add_mod, hsub, hN]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk2 : k < 2 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact h
    · exfalso
      have hge : p * 2 ≤ p * k := Nat.mul_le_mul_left p h
      omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · rw [hk0, Nat.mul_zero] at hk
    omega
  · have hk1' : k = 1 := by omega
    rw [hk1', Nat.mul_one] at hk
    have hval : (N - r) % p = p - r % p := by omega
    rw [hval, Nat.mod_eq_of_lt (show p - r % p < p by omega)]
private theorem gcd_sub_lt {N r : ℕ} (hr : r < N) (h : Nat.gcd r N = 1) :
    Nat.gcd (N - r) N = 1 := by
  by_contra hc
  have hpos : 1 < Nat.gcd (N - r) N := by
    rcases Nat.eq_zero_or_pos (Nat.gcd (N - r) N) with h0 | h1
    · exfalso
      obtain ⟨h1', hN0⟩ := gcd_eq_zero_cases h0
      rw [hN0, Nat.gcd_zero_right] at h
      have hr1 : r = 1 := h
      omega
    · omega
  obtain ⟨d, hd, hdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hpos)
  have h1 : d ∣ N - r := Nat.dvd_trans hdvd (Nat.gcd_dvd_left _ _)
  have h2 : d ∣ N := Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _)
  have h3 : d ∣ r := by
    have hdvd2 := Nat.dvd_sub h2 h1
    have hsub : N - (N - r) = r := by omega
    rwa [hsub] at hdvd2
  have hdvdg : d ∣ Nat.gcd r N := Nat.dvd_gcd h3 h2
  rw [h] at hdvdg
  exact hd.ne_one (Nat.dvd_one.mp hdvdg)
private theorem gcd_semiprime {N p q r : ℕ} (hN : p * q = N) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hrp : ¬ p ∣ r) (hrq : ¬ q ∣ r) :
    Nat.gcd r N = 1 := by
  by_contra hc
  have hpos : 1 < Nat.gcd r N := by
    rcases Nat.eq_zero_or_pos (Nat.gcd r N) with h0 | h1
    · exfalso
      obtain ⟨hr0, hN0⟩ := gcd_eq_zero_cases h0
      rw [← hN] at hN0
      rcases Nat.mul_eq_zero.mp hN0 with h' | h'
      · exact hp.ne_zero h'
      · exact hq.ne_zero h'
    · omega
  obtain ⟨d, hd, hdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hpos)
  have h1 : d ∣ r := Nat.dvd_trans hdvd (Nat.gcd_dvd_left _ _)
  have h2 : d ∣ N := Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _)
  rw [← hN] at h2
  rcases (Nat.Prime.dvd_mul hd).mp h2 with h4 | h4
  · rcases (Nat.dvd_prime hp).mp h4 with h5 | h5
    · exact hd.ne_one h5
    · exact hrp (h5 ▸ h1)
  · rcases (Nat.dvd_prime hq).mp h4 with h5 | h5
    · exact hd.ne_one h5
    · exact hrq (h5 ▸ h1)
private def Semiprime (N lam : ℕ) : Prop :=
  ∃ p q : ℕ, p * q = N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3
    ∧ 2 ^ (lam - 1) ≤ p ∧ p < 2 ^ lam ∧ 2 ^ (lam - 1) ≤ q ∧ q < 2 ^ lam
theorem Semiprime.one_lt {N lam : ℕ} (h : Semiprime N lam) : 1 < N := by
  obtain ⟨p, q, hN, hp, hq, -, -, -, -, -, -⟩ := h
  have h1 : 2 ≤ p := Nat.Prime.two_le hp
  have h2 : 2 ≤ q := Nat.Prime.two_le hq
  have h3 : 2 * 2 ≤ p * q := Nat.mul_le_mul h1 h2
  rw [hN] at h3
  omega
theorem Semiprime.odd {N lam : ℕ} (h : Semiprime N lam) : N % 2 = 1 := by
  obtain ⟨p, q, hN, -, -, -, hb4p, hb4q, -, -, -, -⟩ := h
  have hp2 : p % 2 = 1 := by omega
  have hq2 : q % 2 = 1 := by omega
  have m1 : p ≡ 1 [MOD 2] := by
    show p % 2 = 1 % 2
    rw [hp2, Nat.mod_eq_of_lt (by omega)]
  have m2 : q ≡ 1 [MOD 2] := by
    show q % 2 = 1 % 2
    rw [hq2, Nat.mod_eq_of_lt (by omega)]
  rw [← hN]
  exact m1.mul m2
theorem Semiprime.lt_two_pow {N lam : ℕ} (h : Semiprime N lam) :
    N < 2 ^ (2 * lam) := by
  obtain ⟨p, q, hN, hp, hq, -, -, -, -, hphi, -, hqhi⟩ := h
  have hple : p + 1 ≤ 2 ^ lam := by omega
  have hqle : q + 1 ≤ 2 ^ lam := by omega
  have h2 : (p + 1) * (q + 1) ≤ 2 ^ lam * 2 ^ lam := Nat.mul_le_mul hple hqle
  have h3 : p * q + p + q + 1 = (p + 1) * (q + 1) := by ring
  have hpow : 2 ^ (2 * lam) = 2 ^ lam * 2 ^ lam := by
    rw [show 2 * lam = lam + lam by omega, Nat.pow_add]
  omega
theorem Semiprime.ge_two_pow {N lam : ℕ} (hlam : 2 ≤ lam) (h : Semiprime N lam) :
    2 ^ (2 * lam - 2) ≤ N := by
  obtain ⟨p, q, hN, -, -, -, -, -, hplo, -, hqlo, -⟩ := h
  have hexp : (lam - 1) + (lam - 1) = 2 * lam - 2 := by omega
  rw [← hexp, ← hN, Nat.pow_add]
  exact Nat.mul_le_mul hplo hqlo
private def RootStructure (N : ℕ) : Prop :=
  ∀ v : ℕ, Nat.gcd v N = 1 →
    ∃ r0 r1 r2 r3 : ℕ,
      r0 < N ∧ r1 < N ∧ r2 < N ∧ r3 < N ∧
      r0 * r0 % N = v * v % N ∧ r1 * r1 % N = v * v % N ∧
      r2 * r2 % N = v * v % N ∧ r3 * r3 % N = v * v % N ∧
      Nat.gcd r0 N = 1 ∧ Nat.gcd r1 N = 1 ∧ Nat.gcd r2 N = 1 ∧
      Nat.gcd r3 N = 1 ∧
      r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3
theorem semiprime_rootStructure {N lam : ℕ} (hsp : Semiprime N lam) : RootStructure N := by
  have hNlt : 1 < N := hsp.one_lt
  have hNodd : N % 2 = 1 := hsp.odd
  obtain ⟨p, q, hN, hp, hq, hpq, hb4p, hb4q, hplo, hphi, hqlo, hqhi⟩ := hsp
  have hp1 : 0 < p := Nat.Prime.pos hp
  have hq1 : 0 < q := Nat.Prime.pos hq
  have hplt : 1 < p := Nat.Prime.one_lt hp
  have hqlt : 1 < q := Nat.Prime.one_lt hq
  have hNpos : 0 < N := by omega
  have hpodd : p % 2 = 1 := by omega
  have hqodd : q % 2 = 1 := by omega
  have hcop : Nat.Coprime p q := by
    refine Nat.coprime_of_dvd' fun k hk kp kq => ?_
    rcases (Nat.dvd_prime hp).mp kp with h1 | h1
    · subst h1
      exact Nat.dvd_refl 1
    · rcases (Nat.dvd_prime hq).mp kq with h2 | h2
      · subst h2
        exact absurd h1.symm hp.ne_one
      · exact absurd (h1 ▸ h2) hpq
  have hpN : p ∣ N := by rw [← hN]; exact Nat.dvd_mul_right p q
  have hqN : q ∣ N := by rw [← hN]; exact Nat.dvd_mul_left q p
  have hNp0 : N % p = 0 := by rw [← hN]; exact Nat.mul_mod_right p q
  have hNq0 : N % q = 0 := by rw [← hN]; exact Nat.mul_mod_left p q
  intro v hv
  have hvp0 : v % p ≠ 0 := by
    intro h
    have hdvdg : p ∣ Nat.gcd v N := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr h) hpN
    rw [hv] at hdvdg
    exact hp.ne_one (Nat.dvd_one.mp hdvdg)
  have hvq0 : v % q ≠ 0 := by
    intro h
    have hdvdg : q ∣ Nat.gcd v N := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr h) hqN
    rw [hv] at hdvdg
    exact hq.ne_one (Nat.dvd_one.mp hdvdg)
  have hvN : v % N < N := Nat.mod_lt _ hNpos
  have hvp : v % p < p := Nat.mod_lt _ hp1
  have hvq : v % q < q := Nat.mod_lt _ hq1
  have hmodp : (v % N) % p = v % p := Nat.mod_mod_of_dvd v hpN
  have hmodq : (v % N) % q = v % q := Nat.mod_mod_of_dvd v hqN
  have hex : ∃ s : ℕ, s < p * q ∧ s ≡ v % p [MOD p] ∧ s ≡ (q - v % q) % q [MOD q] := by
    refine ⟨(Nat.chineseRemainder hcop (v % p) ((q - v % q) % q) : ℕ), ?_, ?_, ?_⟩
    · exact Nat.chineseRemainder_lt_mul hcop (v % p) ((q - v % q) % q) hp1.ne' hq1.ne'
    · exact (Nat.chineseRemainder hcop (v % p) ((q - v % q) % q)).2.1
    · exact (Nat.chineseRemainder hcop (v % p) ((q - v % q) % q)).2.2
  obtain ⟨s, hsNpq, hs_p, hs_q⟩ := hex
  have hsN : s < N := by rw [← hN]; exact hsNpq
  have hs_p' : s % p = v % p % p := hs_p
  have hs_q' : s % q = ((q - v % q) % q) % q := hs_q
  have hs0 : 0 < s := by
    by_contra hs
    have hs' : s = 0 := by omega
    rw [hs', Nat.zero_mod] at hs_p'
    have hvpz := Nat.mod_mod v p
    omega
  have hsp_val : s % p = v % p := by
    have h := Nat.mod_mod v p
    omega
  have hsq_val : s % q = q - v % q := by
    have h1 := Nat.mod_mod (q - v % q) q
    have h2 : (q - v % q) % q = q - v % q := Nat.mod_eq_of_lt (by omega)
    omega
  have m0 : v % N ≡ v [MOD N] := Nat.mod_mod v N
  have hsq0 : (v % N) * (v % N) % N = v * v % N := m0.mul m0
  have hsq1 : (N - v % N) * (N - v % N) % N = v * v % N := by
    rw [sub_sq_mod N (v % N) hvN, hsq0]
  have mp0 : v % p ≡ v [MOD p] := Nat.mod_mod v p
  have mq0 : v % q ≡ v [MOD q] := Nat.mod_mod v q
  have hs_p_sq : s * s % p = v * v % p :=
    (hs_p.mul hs_p).trans (mp0.mul mp0)
  have mmq : (q - v % q) % q ≡ q - v % q [MOD q] := Nat.mod_mod (q - v % q) q
  have ms2 : (q - v % q) * (q - v % q) ≡ v * v [MOD q] :=
    (sub_sq_mod q (v % q) hvq).trans (mq0.mul mq0)
  have hs_q_sq : s * s % q = v * v % q :=
    ((hs_q.mul hs_q).trans (mmq.mul mmq)).trans ms2
  have hsq2 : s * s % N = v * v % N := by
    have h1 : s * s ≡ v * v [MOD p] := hs_p_sq
    have h2 : s * s ≡ v * v [MOD q] := hs_q_sq
    have h3 : s * s ≡ v * v [MOD p * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [hN] at h3
    exact h3
  have hsq3 : (N - s) * (N - s) % N = v * v % N := by
    rw [sub_sq_mod N s hsN, hsq2]
  have hunit0 : Nat.gcd (v % N) N = 1 := by rw [gcd_mod_left']; exact hv
  have hunit1 : Nat.gcd (N - v % N) N = 1 := gcd_sub_lt hvN hunit0
  have hunit2 : Nat.gcd s N = 1 := by
    refine gcd_semiprime hN hp hq ?_ ?_
    · intro hdvd
      have := Nat.dvd_iff_mod_eq_zero.mp hdvd
      omega
    · intro hdvd
      have := Nat.dvd_iff_mod_eq_zero.mp hdvd
      omega
  have hunit3 : Nat.gcd (N - s) N = 1 := gcd_sub_lt hsN hunit2
  have hb0 : v % N < N := hvN
  have hvN0 : v % N ≠ 0 := by
    intro h
    have hg0 : Nat.gcd (v % N) N = 1 := by rw [gcd_mod_left']; exact hv
    rw [h, Nat.gcd_zero_left] at hg0
    omega
  have hb1 : N - v % N < N := by omega
  have hb2 : s < N := hsN
  have hb3 : N - s < N := by omega
  have hr1p : (N - v % N) % p = (p - v % p) % p := by
    have h := mod_sub_mod hp1 hNp0 (Nat.le_of_lt hvN) (by rw [hmodp]; exact hvp0)
    rw [hmodp] at h
    exact h
  have hr1q : (N - v % N) % q = (q - v % q) % q := by
    have h := mod_sub_mod hq1 hNq0 (Nat.le_of_lt hvN) (by rw [hmodq]; exact hvq0)
    rw [hmodq] at h
    exact h
  have hr3p : (N - s) % p = (p - v % p) % p := by
    have h := mod_sub_mod hp1 hNp0 (Nat.le_of_lt hsN) (by rw [hsp_val]; exact hvp0)
    rw [hsp_val] at h
    exact h
  have hr3q : (N - s) % q = v % q := by
    have h := mod_sub_mod hq1 hNq0 (Nat.le_of_lt hsN) (by rw [hsq_val]; omega)
    rw [h, hsq_val, show q - (q - v % q) = v % q by omega]
    exact Nat.mod_mod v q
  have hne_vpv : v % p ≠ (p - v % p) % p :=
    self_ne_neg_mod hplt hpodd hvp0
  have hne_vqv : v % q ≠ (q - v % q) % q :=
    self_ne_neg_mod hqlt hqodd hvq0
  have hd01 : v % N ≠ N - v % N := by
    intro h
    have h2 : N = 2 * (v % N) := by omega
    have hNeven : N % 2 = 0 := by rw [h2, Nat.mul_mod_right]
    omega
  have hd02 : v % N ≠ s := by
    intro h
    have h1 : (v % N) % q = s % q := congrArg (· % q) h
    rw [hmodq, hsq_val] at h1
    have h2 : q = 2 * (v % q) := by omega
    have hqeven : q % 2 = 0 := by rw [h2, Nat.mul_mod_right]
    omega
  have hd03 : v % N ≠ N - s := by
    intro h
    have h1 : (v % N) % p = (N - s) % p := congrArg (· % p) h
    rw [hmodp, hr3p] at h1
    exact hne_vpv h1
  have hd12 : N - v % N ≠ s := by
    intro h
    have h1 : (N - v % N) % p = s % p := congrArg (· % p) h
    rw [hr1p, hsp_val] at h1
    exact hne_vpv h1.symm
  have hd13 : N - v % N ≠ N - s := by
    intro h
    have h1 : (N - v % N) % q = (N - s) % q := congrArg (· % q) h
    rw [hr1q, hr3q] at h1
    have hqmod : (q - v % q) % q = q - v % q := Nat.mod_eq_of_lt (by omega)
    rw [hqmod] at h1
    have h2 : q = 2 * (v % q) := by omega
    have hqeven : q % 2 = 0 := by rw [h2, Nat.mul_mod_right]
    omega
  have hd23 : s ≠ N - s := by
    intro h
    have h1 : s % p = (N - s) % p := congrArg (· % p) h
    rw [hsp_val, hr3p] at h1
    exact hne_vpv h1
  exact ⟨v % N, N - v % N, s, N - s, hb0, hb1, hb2, hb3, hsq0, hsq1, hsq2, hsq3,
    hunit0, hunit1, hunit2, hunit3, hd01, hd02, hd03, hd12, hd13, hd23⟩
theorem slicing {ι β : Type} [DecidableEq β] (T A B : Finset ι) (g : ι → β) (K C : ℕ)
    (hAB : A ⊆ B) (hB : B ⊆ T)
    (h : ∀ b ∈ T.image g, K * ((A.filter (fun i => g i = b)).card) ≤
        C * ((B.filter (fun i => g i = b)).card)) :
    K * A.card ≤ C * B.card := by
  have hAimg : A.image g ⊆ B.image g := Finset.image_subset_image hAB
  have h1 : A.image g ⊆ T.image g := hAimg.trans (Finset.image_subset_image hB)
  have hA : A.card = ∑ b ∈ A.image g, (A.filter (fun i => g i = b)).card :=
    Finset.card_eq_sum_card_image g A
  have hBc : B.card = ∑ b ∈ B.image g, (B.filter (fun i => g i = b)).card :=
    Finset.card_eq_sum_card_image g B
  rw [hA, hBc, Finset.mul_sum, Finset.mul_sum]
  calc ∑ b ∈ A.image g, K * (A.filter (fun i => g i = b)).card
      ≤ ∑ b ∈ A.image g, C * (B.filter (fun i => g i = b)).card :=
        Finset.sum_le_sum fun b hb => h b (h1 hb)
    _ ≤ ∑ b ∈ B.image g, C * (B.filter (fun i => g i = b)).card :=
        Finset.sum_le_sum_of_subset
          (f := fun b => C * (B.filter (fun i => g i = b)).card) hAimg
theorem rootStructure_fin4 {N : ℕ} (hroot : RootStructure N) (w : ℕ)
    (hw : Nat.gcd w N = 1) :
    ∃ r : Fin 4 → ℕ,
      (∀ i, r i < N ∧ r i * r i % N = w * w % N ∧ Nat.gcd (r i) N = 1) ∧
      (∀ i j : Fin 4, r i = r j → i = j) := by
  obtain ⟨r0, r1, r2, r3, hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3, hu0, hu1, hu2, hu3,
    hd01, hd02, hd03, hd12, hd13, hd23⟩ := hroot w hw
  refine ⟨![r0, r1, r2, r3], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
private def InvQual (N : ℕ) (g : ℕ → ℕ) (y : ℕ) : Prop :=
  Nat.gcd (g y) N = 1 ∧ g y * g y % N = y
private def InvSucc (N : ℕ) (g : ℕ → ℕ) (v : ℕ) : Prop := InvQual N g (v * v % N)
private def InvBad (N : ℕ) (g : ℕ → ℕ) (v : ℕ) : Prop :=
  InvSucc N g v ∧
    (v % N = g (v * v % N) % N ∨ v % N = (N - g (v * v % N) % N) % N)
private noncomputable def ImgGood (N : ℕ) (g : ℕ → ℕ) : Finset ℕ :=
  (Finset.range N).filter (InvQual N g)
private noncomputable def SuccSet (N : ℕ) (g : ℕ → ℕ) (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (InvSucc N g)
private noncomputable def BadSet (N : ℕ) (g : ℕ → ℕ) (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (InvBad N g)
theorem ImgGood.mem {N : ℕ} {g : ℕ → ℕ} {y : ℕ} (h : y ∈ ImgGood N g) :
    y < N ∧ InvQual N g y := by
  have h' := Finset.mem_filter.mp (show y ∈ (Finset.range N).filter (InvQual N g) from h)
  exact ⟨Finset.mem_range.mp h'.1, h'.2⟩
theorem SuccSet.mem {N : ℕ} {g : ℕ → ℕ} {W v : ℕ} (h : v ∈ SuccSet N g W) :
    v < W ∧ InvSucc N g v := by
  have h' := Finset.mem_filter.mp
    (show v ∈ (Finset.range W).filter (InvSucc N g) from h)
  exact ⟨Finset.mem_range.mp h'.1, h'.2⟩
theorem BadSet.mem {N : ℕ} {g : ℕ → ℕ} {W v : ℕ} (h : v ∈ BadSet N g W) :
    v < W ∧ InvBad N g v := by
  have h' := Finset.mem_filter.mp
    (show v ∈ (Finset.range W).filter (InvBad N g) from h)
  exact ⟨Finset.mem_range.mp h'.1, h'.2⟩
private def Pr (W : ℕ) (S : Finset ℕ) : ℚ := (S.card : ℚ) / W
theorem bad_le_Bside {N : ℕ} (hN : 1 < N) (g : ℕ → ℕ) (W : ℕ) :
    (BadSet N g W).card ≤ (ImgGood N g).card * 2 * (W / N + 1) := by
  classical
  have hN0 : 0 < N := by omega
  have hcard : ((ImgGood N g) ×ˢ (Finset.univ : Finset Bool) ×ˢ
      Finset.range (W / N + 1)).card
      = (ImgGood N g).card * 2 * (W / N + 1) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_bool, Finset.card_range]
    ring
  have h1 : (BadSet N g W).card ≤
      ((ImgGood N g) ×ˢ (Finset.univ : Finset Bool) ×ˢ
        Finset.range (W / N + 1)).card := by
    refine Finset.card_le_card_of_injOn
      (fun v : ℕ => (v * v % N, decide (v % N = g (v * v % N) % N), v / N)) ?_ ?_
    · intro v hv
      show (v * v % N, decide (v % N = g (v * v % N) % N), v / N) ∈
        (ImgGood N g) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
          Finset.range (W / N + 1))
      have hb := BadSet.mem hv
      have hib : InvSucc N g v ∧
          (v % N = g (v * v % N) % N ∨
            v % N = (N - g (v * v % N) % N) % N) := hb.2
      have hsucc : Nat.gcd (g (v * v % N)) N = 1 ∧
          g (v * v % N) * g (v * v % N) % N = v * v % N := hib.1
      have hm1 : (v * v % N) ∈ ImgGood N g :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ hN0), hsucc.1, hsucc.2⟩
      have hqbound : v / N < W / N + 1 := by
        have hvd : v = N * (v / N) + v % N := (Nat.div_add_mod v N).symm
        have hWd : W = N * (W / N) + W % N := (Nat.div_add_mod W N).symm
        have hvmod : v % N < N := Nat.mod_lt _ hN0
        have hWmod : W % N < N := Nat.mod_lt _ hN0
        have hkey : N * (v / N) < N * (W / N) + N := by omega
        have h2 : N * (W / N + 1) = N * (W / N) + N := by
          rw [Nat.mul_add, Nat.mul_one]
        by_contra hcon
        have hle : W / N + 1 ≤ v / N := by omega
        have hmul : N * (W / N + 1) ≤ N * (v / N) := Nat.mul_le_mul_left N hle
        rw [h2] at hmul
        omega
      exact Finset.mem_product.mpr
        ⟨hm1, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_range.mpr hqbound⟩⟩
    · intro v hv v' hv' heq
      have heq' : (v * v % N, decide (v % N = g (v * v % N) % N), v / N)
          = (v' * v' % N, decide (v' % N = g (v' * v' % N) % N), v' / N) :=
        heq
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨hy, hσ, hq⟩ := heq'
      have hb := BadSet.mem hv
      have hb' := BadSet.mem hv'
      have hsign : v % N = g (v * v % N) % N ∨
          v % N = (N - g (v * v % N) % N) % N := hb.2.2
      have hsign' : v' % N = g (v' * v' % N) % N ∨
          v' % N = (N - g (v' * v' % N) % N) % N := hb'.2.2
      have hres : v % N = v' % N := by
        cases hbσ : decide (v % N = g (v * v % N) % N) with
        | false =>
          rw [hbσ] at hσ
          have hn : v % N ≠ g (v * v % N) % N := by simpa using hbσ
          have hn' : v' % N ≠ g (v' * v' % N) % N := by simpa using hσ
          rcases hsign with h1 | h1
          · exact absurd h1 hn
          · rcases hsign' with h2 | h2
            · exact absurd h2 hn'
            · rw [← hy] at h2; omega
        | true =>
          rw [hbσ] at hσ
          have h1 : v % N = g (v * v % N) % N := by simpa using hbσ
          have h2 : v' % N = g (v' * v' % N) % N := by simpa using hσ
          rw [← hy] at h2; omega
      have hvd : v = N * (v / N) + v % N := (Nat.div_add_mod v N).symm
      have hvd' : v' = N * (v' / N) + v' % N := (Nat.div_add_mod v' N).symm
      have hNq : N * (v / N) = N * (v' / N) := by rw [hq]
      omega
  exact h1.trans (le_of_eq hcard)
theorem bad_le_Aside {N : ℕ} (hroot : RootStructure N) (hN0 : 0 < N)
    (g : ℕ → ℕ) (W : ℕ) :
    (ImgGood N g).card * 4 * (W / N) ≤ (SuccSet N g W).card := by
  classical
  have hch : ∀ y : ℕ, ∃ r : Fin 4 → ℕ,
      (y ∈ ImgGood N g →
        (∀ i, r i < N ∧ r i * r i % N = y ∧ Nat.gcd (r i) N = 1) ∧
        (∀ i j : Fin 4, r i = r j → i = j)) := by
    intro y
    by_cases hy : y ∈ ImgGood N g
    · have hyq : Nat.gcd (g y) N = 1 ∧ g y * g y % N = y := (ImgGood.mem hy).2
      obtain ⟨r, hr, hri⟩ := rootStructure_fin4 hroot (g y) hyq.1
      exact ⟨r, fun _ => ⟨fun i => ⟨(hr i).1,
        by rw [(hr i).2.1]; exact hyq.2, (hr i).2.2⟩, hri⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose r hr hri using hch
  have hkey : ∀ (y : ℕ) (hy : y ∈ ImgGood N g) (i : Fin 4) (j : ℕ),
      r y i < N ∧ (r y i + N * j) % N = r y i ∧
      (r y i + N * j) * (r y i + N * j) % N = y := by
    intro y hy i j
    have hrN : r y i < N := (hr y hy i).1
    have hvmod : (r y i + N * j) % N = r y i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrN]
    have hry : r y i * r y i % N = y := (hr y hy i).2.1
    have hyN : y < N := (ImgGood.mem hy).1
    have m1 : r y i * r y i ≡ y [MOD N] := by
      show r y i * r y i % N = y % N
      rw [hry, Nat.mod_eq_of_lt hyN]
    have m0 : r y i + N * j ≡ r y i [MOD N] := by
      show (r y i + N * j) % N = r y i % N
      rw [hvmod, Nat.mod_eq_of_lt hrN]
    exact ⟨hrN, hvmod, by
      have hmod : (r y i + N * j) * (r y i + N * j) % N = y % N :=
        (m0.mul m0).trans m1
      rw [hmod, Nat.mod_eq_of_lt hyN]⟩
  have hNa : N * (W / N) ≤ W := by
    have := Nat.div_add_mod W N
    omega
  have h1 : ((ImgGood N g) ×ˢ (Finset.univ : Finset (Fin 4)) ×ˢ
      Finset.range (W / N)).card ≤ (SuccSet N g W).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : ℕ × Fin 4 × ℕ => r p.1 (p.2.1) + N * p.2.2) ?_ ?_
    · intro p hp
      obtain ⟨hy, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨-, hj⟩ := Finset.mem_product.mp hp2
      have hK := hkey p.1 hy (p.2.1) (p.2.2)
      have hjr : p.2.2 < W / N := Finset.mem_range.mp hj
      have hvW : r p.1 (p.2.1) + N * p.2.2 < W := by
        have hNj : N * p.2.2 + N ≤ N * (W / N) := by
          have hj1 : p.2.2 + 1 ≤ W / N := by omega
          have heq : N * (p.2.2 + 1) = N * p.2.2 + N := by
            rw [Nat.mul_add, Nat.mul_one]
          have := Nat.mul_le_mul_left N hj1
          omega
        omega
      have hvy : (r p.1 (p.2.1) + N * p.2.2) * (r p.1 (p.2.1) + N * p.2.2) % N
          = p.1 := hK.2.2
      have hyq : Nat.gcd (g p.1) N = 1 ∧ g p.1 * g p.1 % N = p.1 :=
        (ImgGood.mem hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvW, ?_⟩
      show Nat.gcd
          (g ((r p.1 (p.2.1) + N * p.2.2) * (r p.1 (p.2.1) + N * p.2.2) % N)) N = 1 ∧
        g ((r p.1 (p.2.1) + N * p.2.2) * (r p.1 (p.2.1) + N * p.2.2) % N) *
          g ((r p.1 (p.2.1) + N * p.2.2) * (r p.1 (p.2.1) + N * p.2.2) % N) % N
          = (r p.1 (p.2.1) + N * p.2.2) * (r p.1 (p.2.1) + N * p.2.2) % N
      rw [hvy]
      exact ⟨hyq.1, hyq.2⟩
    · intro p hp p' hp' heq
      obtain ⟨hy, -⟩ := Finset.mem_product.mp hp
      obtain ⟨hy', -⟩ := Finset.mem_product.mp hp'
      have heq' : r p.1 (p.2.1) + N * p.2.2
          = r p'.1 (p'.2.1) + N * p'.2.2 := heq
      have hK := hkey p.1 hy (p.2.1) (p.2.2)
      have hK' := hkey p'.1 hy' (p'.2.1) (p'.2.2)
      have hres : r p.1 (p.2.1) = r p'.1 (p'.2.1) := by
        have hcongr := congrArg (fun x => x % N) heq'
        omega
      have hyy : p.1 = p'.1 := by
        have h1 := hK.2.2
        have h2 := hK'.2.2
        rw [heq'] at h1
        omega
      have hii : p.2.1 = p'.2.1 :=
        hri p.1 hy (p.2.1) (p'.2.1) (by rw [← hyy] at hres; exact hres)
      have hjj : p.2.2 = p'.2.2 := by
        have hNj : N * p.2.2 = N * p'.2.2 := by
          rw [hyy] at heq' hres
          omega
        exact Nat.eq_of_mul_eq_mul_left hN0 hNj
      exact Prod.ext hyy (Prod.ext hii hjj)
  have hcard : ((ImgGood N g) ×ˢ (Finset.univ : Finset (Fin 4)) ×ˢ
      Finset.range (W / N)).card
      = (ImgGood N g).card * 4 * (W / N) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Finset.card_range]
    ring
  exact hcard.symm.trans_le h1
theorem bad_le_convert {a K B S : ℕ} (h : 2 * a * B ≤ (a + 1) * S)
    (hKa : K ≤ a) (ha : 0 < a) : 2 * K * B ≤ (K + 1) * S := by
  have hKK : K * (a + 1) ≤ a * (K + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    have hcomm : K * a = a * K := Nat.mul_comm K a
    omega
  have h1 : K * (2 * a * B) ≤ K * ((a + 1) * S) := Nat.mul_le_mul_left K h
  have h2 : K * ((a + 1) * S) ≤ a * ((K + 1) * S) := by
    have hle : K * (a + 1) * S ≤ a * (K + 1) * S :=
      Nat.mul_le_mul_right S hKK
    calc K * ((a + 1) * S) = K * (a + 1) * S := by ring
      _ ≤ a * (K + 1) * S := hle
      _ = a * ((K + 1) * S) := by ring
  have h3 : a * (2 * K * B) ≤ a * ((K + 1) * S) := by
    calc a * (2 * K * B) = K * (2 * a * B) := by ring
      _ ≤ K * ((a + 1) * S) := h1
      _ ≤ a * ((K + 1) * S) := h2
  exact Nat.le_of_mul_le_mul_left h3 ha
theorem bad_le_card {N lam : ℕ} (hsp : Semiprime N lam) (g : ℕ → ℕ) :
    2 ^ (2 * lam + 1) * (BadSet N g (2 ^ (4 * lam))).card ≤
      (2 ^ (2 * lam) + 1) * (SuccSet N g (2 ^ (4 * lam))).card := by
  have hN1 : 1 < N := hsp.one_lt
  have hN0 : 0 < N := by omega
  have hroot : RootStructure N := semiprime_rootStructure hsp
  have hA : (ImgGood N g).card * 4 * (2 ^ (4 * lam) / N) ≤
      (SuccSet N g (2 ^ (4 * lam))).card :=
    bad_le_Aside hroot hN0 g (2 ^ (4 * lam))
  have hB : (BadSet N g (2 ^ (4 * lam))).card ≤
      (ImgGood N g).card * 2 * (2 ^ (4 * lam) / N + 1) :=
    bad_le_Bside hN1 g (2 ^ (4 * lam))
  have hstep1 : 4 * (2 ^ (4 * lam) / N) * (BadSet N g (2 ^ (4 * lam))).card ≤
      2 * (2 ^ (4 * lam) / N + 1) * (SuccSet N g (2 ^ (4 * lam))).card := by
    have h1 : 4 * (2 ^ (4 * lam) / N) * (BadSet N g (2 ^ (4 * lam))).card ≤
        4 * (2 ^ (4 * lam) / N) *
          ((ImgGood N g).card * 2 * (2 ^ (4 * lam) / N + 1)) :=
      Nat.mul_le_mul_left _ hB
    have h2 : 2 * (2 ^ (4 * lam) / N + 1) *
          ((ImgGood N g).card * 4 * (2 ^ (4 * lam) / N)) ≤
        2 * (2 ^ (4 * lam) / N + 1) * (SuccSet N g (2 ^ (4 * lam))).card :=
      Nat.mul_le_mul_left _ hA
    calc 4 * (2 ^ (4 * lam) / N) * (BadSet N g (2 ^ (4 * lam))).card
        ≤ 4 * (2 ^ (4 * lam) / N) *
            ((ImgGood N g).card * 2 * (2 ^ (4 * lam) / N + 1)) := h1
      _ = 2 * (2 ^ (4 * lam) / N + 1) *
            ((ImgGood N g).card * 4 * (2 ^ (4 * lam) / N)) := by ring
      _ ≤ 2 * (2 ^ (4 * lam) / N + 1) *
          (SuccSet N g (2 ^ (4 * lam))).card := h2
  have hstep2 : 2 * (2 ^ (4 * lam) / N) * (BadSet N g (2 ^ (4 * lam))).card ≤
      (2 ^ (4 * lam) / N + 1) * (SuccSet N g (2 ^ (4 * lam))).card := by
    have hdbl : 2 * (2 * (2 ^ (4 * lam) / N) *
        (BadSet N g (2 ^ (4 * lam))).card) ≤
        2 * ((2 ^ (4 * lam) / N + 1) *
          (SuccSet N g (2 ^ (4 * lam))).card) := by
      calc 2 * (2 * (2 ^ (4 * lam) / N) * (BadSet N g (2 ^ (4 * lam))).card)
          = 4 * (2 ^ (4 * lam) / N) * (BadSet N g (2 ^ (4 * lam))).card := by
              ring
        _ ≤ 2 * (2 ^ (4 * lam) / N + 1) *
            (SuccSet N g (2 ^ (4 * lam))).card := hstep1
        _ = 2 * ((2 ^ (4 * lam) / N + 1) *
            (SuccSet N g (2 ^ (4 * lam))).card) := by ring
    exact Nat.le_of_mul_le_mul_left hdbl (by omega)
  have hKle : 2 ^ (2 * lam) ≤ 2 ^ (4 * lam) / N := by
    have hNK : N < 2 ^ (2 * lam) := hsp.lt_two_pow
    have hW2 : 2 ^ (4 * lam) = 2 ^ (2 * lam) * 2 ^ (2 * lam) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    refine (Nat.le_div_iff_mul_le hN0).mpr ?_
    rw [hW2]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hNK)
  have hapos : 0 < 2 ^ (4 * lam) / N := by
    have h2K : 0 < 2 ^ (2 * lam) := by positivity
    omega
  have hfin : 2 * 2 ^ (2 * lam) * (BadSet N g (2 ^ (4 * lam))).card ≤
      (2 ^ (2 * lam) + 1) * (SuccSet N g (2 ^ (4 * lam))).card :=
    bad_le_convert hstep2 hKle hapos
  have hEq : 2 ^ (2 * lam + 1) = 2 * 2 ^ (2 * lam) := by
    have h1 := Nat.pow_add 2 (2 * lam) 1
    rw [h1]
    ring
  rw [hEq]
  exact hfin
private theorem mult_count_le {W p : ℕ} :
    ((Finset.range W).filter (fun v => p ∣ v)).card ≤ W / p + 1 := by
  classical
  have h1 : ((Finset.range W).filter (fun v => p ∣ v)).card ≤
      (Finset.range (W / p + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => v / p) ?_ ?_
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvW : v ≤ W := Nat.le_of_lt (Finset.mem_range.mp hv'.1)
      have hdiv := Nat.div_le_div_right (c := p) hvW
      have hlt : v / p < W / p + 1 := by omega
      exact Finset.mem_range.mpr hlt
    · intro v hv v' hv' heq
      have heq' : v / p = v' / p := heq
      have hdvd : p ∣ v := (Finset.mem_filter.mp hv).2
      have hdvd' : p ∣ v' := (Finset.mem_filter.mp hv').2
      calc v = p * (v / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (v' / p) := by rw [heq']
        _ = v' := Nat.mul_div_cancel' hdvd'
  have h2 := h1
  rwa [Finset.card_range] at h2
theorem unit_loss {N lam : ℕ} (hsp : Semiprime N lam) :
    ((Finset.range (2 ^ (4 * lam))).filter
      (fun v => Nat.gcd v N ≠ 1)).card ≤ 4 * 2 ^ (3 * lam) + 2 := by
  classical
  obtain ⟨p, q, hN, hp, hq, hpq, -, -, hplo, hphi, hqlo, hqhi⟩ := hsp
  have hp1 : 0 < p := Nat.Prime.pos hp
  have hq1 : 0 < q := Nat.Prime.pos hq
  have hlam : 2 ≤ lam := by
    by_contra hc
    have hc' : lam ≤ 1 := by omega
    have hp2 : 2 ≤ p := Nat.Prime.two_le hp
    have h2l : 2 ^ lam ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hc'
    omega
  have hkey : ∀ v ∈ Finset.range (2 ^ (4 * lam)), Nat.gcd v N ≠ 1 →
      (p ∣ v ∨ q ∣ v) := by
    intro v hvW hgcd
    have hdv : Nat.gcd v N ∣ v := Nat.gcd_dvd_left v N
    have hdN : Nat.gcd v N ∣ N := Nat.gcd_dvd_right v N
    rcases Nat.eq_zero_or_pos (Nat.gcd v N) with h0 | hpos
    · left
      rw [h0] at hdv
      obtain ⟨k, hk⟩ := hdv
      rw [Nat.zero_mul] at hk
      rw [hk]
      exact Nat.dvd_zero p
    · have hgt : 1 < Nat.gcd v N := by omega
      obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hgcd
      have hrv : r ∣ v := Nat.dvd_trans hrdvd hdv
      have hrN : r ∣ N := Nat.dvd_trans hrdvd hdN
      rw [← hN] at hrN
      rcases (Nat.Prime.dvd_mul hr).mp hrN with h | h
      · left
        have hrp : r = p :=
          ((Nat.dvd_prime hp).mp h).resolve_left (fun h1 => hr.ne_one h1)
        rw [← hrp]; exact hrv
      · right
        have hrq : r = q :=
          ((Nat.dvd_prime hq).mp h).resolve_left (fun h1 => hr.ne_one h1)
        rw [← hrq]; exact hrv
  have hpB : 2 ^ (4 * lam) / p ≤ 2 ^ (3 * lam + 1) := by
    have hW : 2 ^ (4 * lam) = 2 ^ (lam - 1) * 2 ^ (3 * lam + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hW]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hplo)
  have hqB : 2 ^ (4 * lam) / q ≤ 2 ^ (3 * lam + 1) := by
    have hW : 2 ^ (4 * lam) = 2 ^ (lam - 1) * 2 ^ (3 * lam + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hW]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hqlo)
  have hcp := mult_count_le (p := p) (W := 2 ^ (4 * lam))
  have hcq := mult_count_le (p := q) (W := 2 ^ (4 * lam))
  have hsub : ((Finset.range (2 ^ (4 * lam))).filter (fun v => Nat.gcd v N ≠ 1)) ⊆
      ((Finset.range (2 ^ (4 * lam))).filter (fun v => p ∣ v)) ∪
      ((Finset.range (2 ^ (4 * lam))).filter (fun v => q ∣ v)) := by
    intro v hv
    obtain ⟨hvW, hgcd⟩ := Finset.mem_filter.mp hv
    rcases hkey v hvW hgcd with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvW, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.range (2 ^ (4 * lam))).filter (fun v => p ∣ v))
    ((Finset.range (2 ^ (4 * lam))).filter (fun v => q ∣ v))
  have hexp : 2 * 2 ^ (3 * lam + 1) = 4 * 2 ^ (3 * lam) := by
    have h1' := Nat.pow_add 2 (3 * lam) 1
    rw [h1']
    ring
  omega
theorem rabin_gcd_split {N : ℕ} (hN : 1 < N) (z r : ℕ)
    (hsq : z * z % N = r * r % N)
    (hne : z % N ≠ r % N)
    (hsum : (z % N + r % N) % N ≠ 0) :
    1 < Nat.gcd (if z % N ≥ r % N then z % N - r % N else r % N - z % N) N ∧
      Nat.gcd (if z % N ≥ r % N then z % N - r % N else r % N - z % N) N < N := by
  have hN0 : 0 < N := by omega
  have hz : z % N < N := Nat.mod_lt z hN0
  have hr : r % N < N := Nat.mod_lt r hN0
  have h2 : z % N * (z % N) % N = r % N * (r % N) % N := by
    rw [Nat.mul_mod z z N, Nat.mul_mod r r N] at hsq; exact hsq
  have core : ∀ a b : ℕ, a < b → b < N → a * a % N = b * b % N → (a + b) % N ≠ 0 →
      1 < Nat.gcd (b - a) N ∧ Nat.gcd (b - a) N < N := by
    intro a b hab hbN hcong hsum'
    have hN0' : 0 < N := hN0
    obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    subst hd
    have hgoal : a + d - a = d := by omega
    rw [hgoal]
    have heq : (a + (a + d)) * d + a * a = (a + d) * (a + d) := by ring
    have key : N ∣ (a + (a + d)) * d := by
      have hm : a * a ≡ (a + d) * (a + d) [MOD N] := hcong
      rw [← heq] at hm
      have hm2 := (Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mp hm
      have hc : (a + (a + d)) * d + a * a - a * a = (a + (a + d)) * d := by omega
      rwa [hc] at hm2
    have hgd : Nat.gcd d N ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d N)
    have hgp : 0 < Nat.gcd d N := by
      rcases Nat.eq_zero_or_pos (Nat.gcd d N) with h0 | hpos
      · have hgd0 : Nat.gcd d N ∣ d := Nat.gcd_dvd_left d N
        rw [h0] at hgd0
        obtain ⟨kk, hk⟩ := hgd0
        simp at hk
        omega
      · exact hpos
    have h1g : 1 < Nat.gcd d N := by
      by_contra hc
      have hg1 : Nat.gcd d N = 1 := by omega
      have hc2 : Nat.Coprime d N := Nat.coprime_iff_gcd_eq_one.mpr hg1
      have hd2 : N ∣ a + (a + d) := (Nat.Coprime.symm hc2).dvd_of_dvd_mul_right key
      exact hsum' (Nat.dvd_iff_mod_eq_zero.mp hd2)
    exact ⟨h1g, by omega⟩
  rcases lt_trichotomy (z % N) (r % N) with h | h | h
  · have hc := core (z % N) (r % N) h hr h2 hsum
    rw [if_neg (by omega : ¬ (z % N ≥ r % N))]
    exact hc
  · exact absurd h hne
  · have hc := core (r % N) (z % N) h hz h2.symm
      (by rw [Nat.add_comm]; exact hsum)
    rw [if_pos (by omega : z % N ≥ r % N)]
    exact hc
theorem harvest_factor {N lam : ℕ} (hsp : Semiprime N lam) (g : ℕ → ℕ) (v : ℕ)
    (hroot : InvSucc N g v) (hbad : ¬ InvBad N g v) :
    1 < Nat.gcd
        (if g (v * v % N) % N ≥ v % N then
          g (v * v % N) % N - v % N else v % N - g (v * v % N) % N) N ∧
      Nat.gcd
        (if g (v * v % N) % N ≥ v % N then
          g (v * v % N) % N - v % N else v % N - g (v * v % N) % N) N < N := by
  have hN1 : 1 < N := hsp.one_lt
  have hN0 : 0 < N := by omega
  set w : ℕ := g (v * v % N) with hw
  have hgcd : Nat.gcd w N = 1 := hroot.1
  have hsq : w * w % N = v * v % N := hroot.2
  have hwlt : w % N < N := Nat.mod_lt _ hN0
  have hwpos : 0 < w % N := by
    rcases Nat.eq_zero_or_pos (w % N) with h0 | h1
    · exfalso
      have hNw : N ∣ w := by
        rw [Nat.dvd_iff_mod_eq_zero]
        exact h0
      have hN1' : N ∣ Nat.gcd w N := Nat.dvd_gcd hNw (Nat.dvd_refl N)
      rw [hgcd] at hN1'
      have hNeq : N = 1 := Nat.dvd_one.mp hN1'
      omega
    · exact h1
  have hvlt : v % N < N := Nat.mod_lt _ hN0
  have hne : w % N ≠ v % N := by
    intro h
    exact hbad ⟨hroot, by
      rw [hw] at h
      exact Or.inl h.symm⟩
  have hsum : (w % N + v % N) % N ≠ 0 := by
    intro h
    have hsumv : w % N + v % N = N := by
      have hDlt : (w % N + v % N) / N < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      have hD := Nat.div_add_mod (w % N + v % N) N
      have hne0 : w % N + v % N ≠ 0 := by omega
      rcases Nat.eq_zero_or_pos ((w % N + v % N) / N) with h0 | h1
      · rw [h0, Nat.mul_zero, Nat.zero_add] at hD
        omega
      · have hD1 : (w % N + v % N) / N = 1 := by omega
        rw [hD1] at hD
        omega
    have hneg : v % N = (N - w % N) % N := by
      rw [Nat.mod_eq_of_lt (show N - w % N < N by omega)]
      omega
    exact hbad ⟨hroot, by
      rw [hw] at hneg
      exact Or.inr hneg⟩
  exact rabin_gcd_split hN1 w v hsq hne hsum
theorem harvest_main {N lam : ℕ} (hsp : Semiprime N lam) (g : ℕ → ℕ) :
    (((SuccSet N g (2 ^ (4 * lam))) \ (BadSet N g (2 ^ (4 * lam)))).card : ℚ) /
        (2 ^ (4 * lam) : ℚ) ≥
      (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1)) *
        (((SuccSet N g (2 ^ (4 * lam))).card : ℚ) -
          (((Finset.range (2 ^ (4 * lam))).filter
            (fun v => Nat.gcd v N ≠ 1)).card : ℚ)) /
        (2 ^ (4 * lam) : ℚ) := by
  have hcard : 2 ^ (2 * lam + 1) * (BadSet N g (2 ^ (4 * lam))).card ≤
      (2 ^ (2 * lam) + 1) * (SuccSet N g (2 ^ (4 * lam))).card :=
    bad_le_card hsp g
  have hsub : (BadSet N g (2 ^ (4 * lam))) ⊆ (SuccSet N g (2 ^ (4 * lam))) := by
    intro v hv
    have hb := BadSet.mem hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.1, hb.2.1⟩
  have hint : (BadSet N g (2 ^ (4 * lam))) ∩ (SuccSet N g (2 ^ (4 * lam))) =
      (BadSet N g (2 ^ (4 * lam))) := by
    ext v
    simp only [Finset.mem_inter]
    exact ⟨fun h => h.1, fun h => ⟨h, hsub h⟩⟩
  have hSB := Finset.card_le_card hsub
  have hEB : ((SuccSet N g (2 ^ (4 * lam))) \ (BadSet N g (2 ^ (4 * lam)))).card +
      (BadSet N g (2 ^ (4 * lam))).card =
      (SuccSet N g (2 ^ (4 * lam))).card := by
    rw [Finset.card_sdiff, hint]
    omega
  set S := (SuccSet N g (2 ^ (4 * lam))).card with hS
  set B := (BadSet N g (2 ^ (4 * lam))).card with hB
  set E := ((SuccSet N g (2 ^ (4 * lam))) \ (BadSet N g (2 ^ (4 * lam)))).card
    with hE
  set U := ((Finset.range (2 ^ (4 * lam))).filter
    (fun v => Nat.gcd v N ≠ 1)).card with hU
  set K : ℕ := 2 ^ (2 * lam) with hKdef
  have hK : (1 : ℕ) ≤ K := by
    have := Nat.one_le_two_pow (n := 2 * lam)
    omega
  have hp2 : 2 ^ (2 * lam + 1) = 2 * K := by
    have h1 := Nat.pow_add 2 (2 * lam) 1
    rw [h1, ← hKdef, Nat.pow_one]
    ring
  rw [hp2] at hcard
  have hcard2 : 2 * K * B ≤ K * S + S := by
    have h := hcard
    rw [Nat.add_mul, Nat.one_mul] at h
    exact h
  have hNatA : K * S ≤ E * (2 * K) + S := by
    have heq1 : E * (2 * K) + B * (2 * K) = S * (2 * K) := by
      rw [← Nat.add_mul, hEB]
    have hc2 : B * (2 * K) ≤ K * S + S := by
      rw [Nat.mul_comm B (2 * K)]; exact hcard2
    have hA3 : S * (2 * K) = K * S + K * S := by ring
    omega
  have hW0 : (0 : ℕ) < 2 ^ (4 * lam) := by
    have := Nat.one_le_two_pow (n := 4 * lam)
    omega
  have hW : (0 : ℚ) < (2 ^ (4 * lam) : ℚ) := by exact_mod_cast hW0
  have hU0 : (0 : ℚ) ≤ (U : ℚ) := Nat.cast_nonneg _
  have hK1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hKp : (2 : ℚ) ^ (2 * lam + 1) = 2 * (K : ℚ) := by exact_mod_cast hp2
  have hc : (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1)) = ((K : ℚ) - 1) / (2 * (K : ℚ)) := by
    rw [hKp]; field_simp
  have hA' : (K : ℚ) * (S : ℚ) ≤ (E : ℚ) * (2 * (K : ℚ)) + (S : ℚ) := by
    exact_mod_cast hNatA
  have h3 : ((K : ℚ) - 1) * (S : ℚ) ≤ (E : ℚ) * (2 * (K : ℚ)) := by
    have h2 : ((K : ℚ) - 1) * (S : ℚ) = (K : ℚ) * (S : ℚ) - (S : ℚ) := by ring
    rw [h2]
    linarith
  have hMU : (0 : ℚ) ≤ ((K : ℚ) - 1) * (U : ℚ) :=
    mul_nonneg (by linarith) hU0
  have hkey : ((K : ℚ) - 1) * ((S : ℚ) - (U : ℚ)) ≤ (E : ℚ) * (2 * (K : ℚ)) := by
    have h1 : ((K : ℚ) - 1) * ((S : ℚ) - (U : ℚ))
        = ((K : ℚ) - 1) * (S : ℚ) - ((K : ℚ) - 1) * (U : ℚ) := by ring
    linarith
  have hWW : (0 : ℚ) ≤ (2 ^ (4 * lam) : ℚ) := hW.le
  have h2K : (0 : ℚ) < 2 * (K : ℚ) := by linarith
  have hsplit : (((K : ℚ) - 1) / (2 * (K : ℚ))) * ((S : ℚ) - (U : ℚ)) *
      (2 ^ (4 * lam) : ℚ)
      = (((K : ℚ) - 1) * ((S : ℚ) - (U : ℚ)) * (2 ^ (4 * lam) : ℚ)) /
        (2 * (K : ℚ)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hmulW := mul_le_mul_of_nonneg_right hkey hWW
  have hR : ((E : ℚ) * (2 * (K : ℚ))) * (2 ^ (4 * lam) : ℚ)
      = ((E : ℚ) * (2 ^ (4 * lam) : ℚ)) * (2 * (K : ℚ)) := by ring
  rw [hR] at hmulW
  rw [hc, ge_iff_le, div_le_div_iff_of_pos_right hW, div_mul_eq_mul_div,
    div_le_iff₀ h2K]
  exact hkey
end R2Accounting
namespace R2SeedLift
open PolytimeMachines R2Accounting R2Witness Classical
theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    rw [bitsVal_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega
theorem valBE_inj_len (l1 l2 : List Bool) (h : l1.length = l2.length)
    (hv : valBE l1 = valBE l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp at h
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.length_cons] at h
      have hL : l1.length = l2.length := by omega
      have h1 : bitsVal l1 < 2 ^ l1.length := bitsVal_lt l1
      have h2 : bitsVal l2 < 2 ^ l2.length := bitsVal_lt l2
      have hpow : 2 ^ l1.length = 2 ^ l2.length := by rw [hL]
      rw [valBE_eq, valBE_eq, bitsVal_cons, bitsVal_cons] at hv
      cases a
      · cases b
        · rw [if_neg (by simp), if_neg (by simp)] at hv
          simp only [Nat.zero_add] at hv
          exact congrArg (false :: ·)
            (ih l2 hL (by rw [valBE_eq, valBE_eq]; exact hv))
        · rw [if_neg (by simp), if_pos (by simp), Nat.zero_add] at hv
          omega
      · cases b
        · rw [if_pos (by simp), if_neg (by simp), Nat.zero_add] at hv
          omega
        · rw [if_pos (by simp), if_pos (by simp)] at hv
          have h3 : bitsVal l1 = bitsVal l2 := by omega
          exact congrArg (true :: ·) (ih l2 hL (by rw [valBE_eq, valBE_eq]; exact h3))
private def splitL (a b : ℕ) (u : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i => u (Fin.castAdd b i)
private def splitR (a b : ℕ) (u : Fin (a + b) → Bool) : Fin b → Bool :=
  fun j => u (Fin.natAdd a j)
private def joinFn (a b : ℕ) (u : Fin a → Bool) (v : Fin b → Bool) : Fin (a + b) → Bool :=
  Fin.append u v
theorem append_splitL (a b : ℕ) (u : Fin a → Bool) (v : Fin b → Bool) :
    splitL a b (joinFn a b u v) = u := by
  funext i
  exact Fin.append_left u v i
theorem append_splitR (a b : ℕ) (u : Fin a → Bool) (v : Fin b → Bool) :
    splitR a b (joinFn a b u v) = v := by
  funext j
  exact Fin.append_right u v j
theorem split_joinFn (a b : ℕ) (u : Fin (a + b) → Bool) :
    joinFn a b (splitL a b u) (splitR a b u) = u := by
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
theorem card_pi_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_fun]
theorem card_filter_bij {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β)
    (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun x => P (e x))).card := by
  have himage : (Finset.univ.filter P) = (Finset.univ.filter (fun x => P (e x))).image e := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hP
      refine ⟨e.symm y, ?_, by simp⟩
      rwa [Equiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [himage, Finset.card_image_of_injOn (fun a _ b _ hab => e.injective hab)]
theorem card_platform_space (k m c : ℕ) :
    Fintype.card ((Fin (k + m) → Bool) × (Fin c → Bool)) = 2 ^ ((k + m) + c) := by
  simp [Fintype.card_prod, card_pi_bool, Nat.pow_add]
theorem card_lift_space (k m c : ℕ) :
    Fintype.card ((Fin k → Bool) × (Fin (m + c) → Bool)) = 2 ^ (k + (m + c)) := by
  simp [Fintype.card_prod, card_pi_bool, Nat.pow_add]
private def platE (k m c : ℕ) (q : ((Fin (k + m) → Bool) × (Fin c → Bool))) :
    (Fin k → Bool) × (Fin (m + c) → Bool) :=
  (splitL k m q.1, joinFn m c (splitR k m q.1) q.2)
private def platEi (k m c : ℕ) (p : (Fin k → Bool) × (Fin (m + c) → Bool)) :
    ((Fin (k + m) → Bool) × (Fin c → Bool)) :=
  (joinFn k m p.1 (splitL m c p.2), splitR m c p.2)
theorem platEi_platE (k m c : ℕ) (q : ((Fin (k + m) → Bool) × (Fin c → Bool))) :
    platEi k m c (platE k m c q) = q := by
  obtain ⟨x, r⟩ := q
  simp only [platEi, platE, append_splitL, append_splitR, split_joinFn]
theorem platE_platEi (k m c : ℕ) (p : (Fin k → Bool) × (Fin (m + c) → Bool)) :
    platE k m c (platEi k m c p) = p := by
  obtain ⟨s, r'⟩ := p
  simp only [platEi, platE, append_splitL, append_splitR, split_joinFn]
theorem platE_injective (k m c : ℕ) : Function.Injective (platE k m c) := by
  intro a b h
  have h1 := platEi_platE k m c a
  have h2 := platEi_platE k m c b
  rw [← h1, ← h2]
  exact congrArg _ h
theorem platE_surjective (k m c : ℕ) : Function.Surjective (platE k m c) :=
  fun b => ⟨platEi k m c b, platE_platEi k m c b⟩
private noncomputable def platEquiv (k m c : ℕ) :
    ((Fin (k + m) → Bool) × (Fin c → Bool)) ≃
      ((Fin k → Bool) × (Fin (m + c) → Bool)) :=
  Equiv.ofBijective (platE k m c)
    ⟨platE_injective k m c, platE_surjective k m c⟩
theorem uniformity_transport (k m c : ℕ)
    (Q : (Fin k → Bool) → (Fin m → Bool) → (Fin c → Bool) → Prop)
    :
    (((Finset.univ.filter (fun q : ((Fin (k + m) → Bool) × (Fin c → Bool)) =>
        Q (splitL k m q.1) (splitR k m q.1) q.2)).card : ℚ) / (2 : ℚ) ^ ((k + m) + c))
      = (((Finset.univ.filter (fun p : (Fin k → Bool) × (Fin (m + c) → Bool) =>
          Q p.1 (splitL m c p.2) (splitR m c p.2))).card : ℚ) /
        (2 : ℚ) ^ (k + (m + c))) := by
  have hcard := card_filter_bij (platEquiv k m c)
    (fun p : (Fin k → Bool) × (Fin (m + c) → Bool) =>
      Q p.1 (splitL m c p.2) (splitR m c p.2))
  have hEq : (Finset.univ.filter (fun q : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        Q (splitL k m q.1) (splitR k m q.1) q.2))
      = (Finset.univ.filter (fun q : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        Q ((platEquiv k m c q).1) (splitL m c (platEquiv k m c q).2)
          (splitR m c (platEquiv k m c q).2))) := by
    ext q
    obtain ⟨x, r⟩ := q
    have h1 : ((platEquiv k m c) (x, r)).1 = splitL k m x := rfl
    have h2 : splitL m c ((platEquiv k m c) (x, r)).2 = splitR k m x :=
      append_splitL m c (splitR k m x) r
    have h3 : splitR m c ((platEquiv k m c) (x, r)).2 = r :=
      append_splitR m c (splitR k m x) r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, h3]
  have hden : (2 : ℚ) ^ ((k + m) + c) = (2 : ℚ) ^ (k + (m + c)) := by
    congr 1
    omega
  rw [hEq, hden]
  exact congrArg (fun n : ℚ => n / (2 : ℚ) ^ (k + (m + c)))
    (congrArg (fun n : ℕ => (n : ℚ)) hcard.symm)
theorem valBE_ofFn_inj {m : ℕ} (t₁ t₂ : Fin m → Bool)
    (h : valBE (List.ofFn t₁) = valBE (List.ofFn t₂)) : t₁ = t₂ := by
  have hl : (List.ofFn t₁).length = (List.ofFn t₂).length := by simp
  exact List.ofFn_injective (valBE_inj_len _ _ hl h)
theorem exists_ofFn_eq {m : ℕ} (l : List Bool) (hl : l.length = m) :
    ∃ t : Fin m → Bool, List.ofFn t = l := by
  refine ⟨fun i => l[i.val], ?_⟩
  have hlen : (List.ofFn (fun i : Fin m => l[i.val])).length = l.length := by
    rw [List.length_ofFn]; omega
  have hget : ∀ i (h₁ : i < (List.ofFn (fun i : Fin m => l[i.val])).length)
      (h₂ : i < l.length),
      (List.ofFn (fun i : Fin m => l[i.val])).get ⟨i, h₁⟩ = l.get ⟨i, h₂⟩ := by
    intro i h₁ h₂
    simp [List.getElem_ofFn]
  exact List.ext_get hlen (fun i h₁ h₂ => hget i h₁ h₂)
theorem card_filter_valBE {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun t : Fin m → Bool => P (valBE (List.ofFn t)))).card
      = ((Finset.range (2 ^ m)).filter P).card := by
  classical
  have hval : ∀ t : Fin m → Bool, valBE (List.ofFn t) < 2 ^ m := by
    intro t
    have := valBE_lt_two_pow (List.ofFn t)
    rw [List.length_ofFn] at this
    exact this
  have hsurj : ∀ u ∈ Finset.range (2 ^ m),
      ∃ t : Fin m → Bool, valBE (List.ofFn t) = u := by
    intro u hu
    obtain ⟨l, hlen, hval'⟩ := exists_bits_valBE u (Finset.mem_range.mp hu)
    obtain ⟨t, ht⟩ := exists_ofFn_eq l hlen
    exact ⟨t, by rw [ht]; exact hval'⟩
  have himage : Finset.image (fun t : Fin m → Bool => valBE (List.ofFn t))
      (Finset.univ.filter (fun t : Fin m → Bool => P (valBE (List.ofFn t))))
      = (Finset.range (2 ^ m)).filter P := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨t, hPt, rfl⟩
      exact ⟨hval t, hPt⟩
    · rintro ⟨hu, hPu⟩
      obtain ⟨t, rfl⟩ := hsurj u (Finset.mem_range.mpr hu)
      exact ⟨t, hPu, rfl⟩
  rw [← himage]
  refine (Finset.card_image_of_injOn
    (f := fun t : Fin m → Bool => valBE (List.ofFn t)) ?_).symm
  intro a _ b _
  exact valBE_ofFn_inj a b
theorem card_filter_fst {A B : Type} [Fintype A] [Fintype B] (Q : A → Prop)
    [DecidablePred Q] [DecidableEq B] :
    (Finset.univ.filter (fun p : A × B => Q p.1)).card
      = ((Finset.univ.filter Q).card) * (Fintype.card B) := by
  have hset : (Finset.univ.filter (fun p : A × B => Q p.1))
      = (Finset.univ.filter Q) ×ˢ Finset.univ := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
  rw [hset, Finset.card_product, Finset.card_univ]
section Lift
variable (k m c : ℕ)
private def lphi (w : (Fin (k + m) → Bool) × (Fin c → Bool)) :
    (Fin k → Bool) × (Fin c → Bool) := (splitL k m w.1, w.2)
private def lKey (sample : List Bool → ℕ) (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : ℕ :=
  sample (List.ofFn (splitL k m w.1))
private def lV (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : ℕ :=
  valBE (List.ofFn (splitR k m w.1))
private def lSucc (sample : List Bool → ℕ) (g : (Fin c → Bool) → ℕ → ℕ)
    (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  InvSucc (lKey k m c sample w) (g w.2) (lV k m c w)
private def lBad (sample : List Bool → ℕ) (g : (Fin c → Bool) → ℕ → ℕ)
    (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  InvBad (lKey k m c sample w) (g w.2) (lV k m c w)
private def lEvh (sample : List Bool → ℕ) (g : (Fin c → Bool) → ℕ → ℕ)
    (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  lSucc k m c sample g w ∧ ¬ lBad k m c sample g w
private def lUnit (sample : List Bool → ℕ)
    (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  Nat.gcd (lV k m c w) (lKey k m c sample w) ≠ 1
private def lFail (sample : List Bool → ℕ) (good : List Bool → Bool) (lam : ℕ)
    (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  ¬ (good (List.ofFn (splitL k m w.1)) ∧ Semiprime (lKey k m c sample w) lam)
end Lift
theorem slice_card (k m c : ℕ) (z : (Fin k → Bool) × (Fin c → Bool))
    (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ P (lV k m c w))).card
      = ((Finset.range (2 ^ m)).filter P).card := by
  classical
  set injW : ((Fin m → Bool) → (Fin (k + m) → Bool) × (Fin c → Bool)) :=
    fun t => (joinFn k m z.1 t, z.2) with hinjW
  have hphiW : ∀ t : Fin m → Bool, lphi k m c (injW t) = z := by
    intro t
    simp only [lphi, hinjW, append_splitL]
  have hvW : ∀ t : Fin m → Bool, lV k m c (injW t) = valBE (List.ofFn t) := by
    intro t
    simp only [lV, hinjW, append_splitR]
  have himg : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ P (lV k m c w)))
      = (Finset.univ.filter (fun t : Fin m → Bool => P (valBE (List.ofFn t)))).image injW := by
    ext w
    constructor
    · intro hw
      obtain ⟨-, hphiw, hP⟩ := Finset.mem_filter.mp hw
      have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hphiw
      have h2 : w.2 = z.2 := congrArg Prod.snd hphiw
      have hs := split_joinFn k m w.1
      rw [h1] at hs
      have h3 : injW (splitR k m w.1) = w := by
        rw [Prod.ext_iff]
        exact ⟨hs, h2.symm⟩
      have h4 : lV k m c w = valBE (List.ofFn (splitR k m w.1)) := by
        have hv := hvW (splitR k m w.1)
        rw [h3] at hv
        exact hv
      rw [h4] at hP
      exact Finset.mem_image.mpr ⟨splitR k m w.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, h3⟩
    · intro hw2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw2
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, hphiW t, by rw [hvW t]; exact ht.2⟩
  rw [himg]
  refine (Finset.card_image_of_injOn (f := injW) ?_).trans (card_filter_valBE (m := m) P)
  intro a _ b _ hab
  rw [hinjW] at hab
  have hf : joinFn k m z.1 a = joinFn k m z.1 b := congrArg Prod.fst hab
  have hsr := congrArg (splitR k m) hf
  rwa [append_splitR, append_splitR] at hsr
private theorem fiber_filter_comm (k m c : ℕ)
    (E : (Fin (k + m) → Bool) × (Fin c → Bool) → Prop) [DecidablePred E]
    (z : (Fin k → Bool) × (Fin c → Bool)) :
    (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ E w)).card
      = ((Finset.univ.filter E).filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z)).card := by
  rw [Finset.filter_filter]
  refine congrArg Finset.card ?_
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [and_comm]
theorem fiber_partition_sum (k m c : ℕ)
    (E : (Fin (k + m) → Bool) × (Fin c → Bool) → Prop) [DecidablePred E] :
    ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
      (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ E w)).card
      = (Finset.univ.filter E).card := by
  classical
  have h1 := Finset.card_eq_sum_card_image (lphi k m c) (Finset.univ.filter E)
  rw [Finset.sum_congr rfl (fun z _ => fiber_filter_comm k m c E z)]
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro z _ hz
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  intro w hw hphiw
  exact hz (Finset.mem_image.mpr ⟨w, hw, hphiw⟩)
theorem slice_ineq (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (g : (Fin c → Bool) → ℕ → ℕ) (lam : ℕ)
    (hHarvest : ∀ (N : ℕ) (gc : ℕ → ℕ), Semiprime N lam →
      2 * 2 ^ (2 * lam) * ((Finset.range (2 ^ m)).filter
          (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card ≥
        (2 ^ (2 * lam) - 1) * (((Finset.range (2 ^ m)).filter
            (fun v => InvSucc N gc v)).card -
          ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card))
    (z : (Fin k → Bool) × (Fin c → Bool)) :
    (2 ^ (2 * lam) - 1) *
      (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lSucc k m c sample g w)).card
      ≤ 2 * 2 ^ (2 * lam) *
          (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ lEvh k m c sample g w)).card
        + (2 ^ (2 * lam) - 1) *
            ((Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lUnit k m c sample w)).card +
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lFail k m c sample good lam w)).card) := by
  classical
  have hK1 : 1 ≤ 2 ^ (2 * lam) := Nat.one_le_two_pow
  set N := sample (List.ofFn z.1) with hN
  have hphi : ∀ w : (Fin (k + m) → Bool) × (Fin c → Bool),
      lphi k m c w = z → lKey k m c sample w = N ∧ w.2 = z.2 := by
    intro w hw
    have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hw
    have h2 : w.2 = z.2 := congrArg Prod.snd hw
    refine ⟨by rw [lKey, h1], h2⟩
  have hsucc : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lSucc k m c sample g w)).card
      = ((Finset.range (2 ^ m)).filter (fun v => InvSucc N (g z.2) v)).card := by
    have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lSucc k m c sample g w))
        = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ InvSucc N (g z.2) (lV k m c w))) := by
      refine Finset.filter_congr fun w _ => ?_
      by_cases hw : lphi k m c w = z
      · obtain ⟨hkey, hcoins⟩ := hphi w hw
        simp only [lSucc]
        rw [hkey, hcoins]
      · simp [hw]
    rw [hEq]
    exact slice_card k m c z _
  have hevh : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lEvh k m c sample g w)).card
      = ((Finset.range (2 ^ m)).filter
          (fun v => InvSucc N (g z.2) v ∧ ¬ InvBad N (g z.2) v)).card := by
    have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lEvh k m c sample g w))
        = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ InvSucc N (g z.2) (lV k m c w) ∧
            ¬ InvBad N (g z.2) (lV k m c w))) := by
      refine Finset.filter_congr fun w _ => ?_
      by_cases hw : lphi k m c w = z
      · obtain ⟨hkey, hcoins⟩ := hphi w hw
        simp only [lEvh, lSucc, lBad]
        rw [hkey, hcoins]
      · simp [hw]
    rw [hEq]
    exact slice_card k m c z (fun v => InvSucc N (g z.2) v ∧ ¬ InvBad N (g z.2) v)
  have hunit : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lUnit k m c sample w)).card
      = ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card := by
    have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w))
        = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ Nat.gcd (lV k m c w) N ≠ 1)) := by
      refine Finset.filter_congr fun w _ => ?_
      by_cases hw : lphi k m c w = z
      · obtain ⟨hkey, _⟩ := hphi w hw
        simp only [lUnit]
        rw [hkey]
      · simp [hw]
    rw [hEq]
    exact slice_card k m c z (fun v => Nat.gcd v N ≠ 1)
  rcases Classical.em (good (List.ofFn z.1) ∧ Semiprime N lam) with hgood | hbad
  · -- GOOD FIBER: the Nat form of harvest_main
    have hH := hHarvest N (g z.2) hgood.2
    have hfailempty : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lFail k m c sample good lam w)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro w _
      intro hcon
      obtain ⟨hphiw, hfail⟩ := hcon
      obtain ⟨hkey, -⟩ := hphi w hphiw
      have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hphiw
      refine hfail ⟨?_, ?_⟩
      · rw [h1]; exact hgood.1
      · rw [hkey]; exact hgood.2
    rw [hsucc, hevh, hunit, hfailempty, Nat.add_zero]
    set Su := ((Finset.range (2 ^ m)).filter (fun v => InvSucc N (g z.2) v)).card with hSu
    set U := ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card with hU
    set E := ((Finset.range (2 ^ m)).filter
      (fun v => InvSucc N (g z.2) v ∧ ¬ InvBad N (g z.2) v)).card with hE
    rcases Nat.lt_or_ge U Su with hlt | hle
    · have hmulsub : (2 ^ (2 * lam) - 1) * (Su - U)
          = (2 ^ (2 * lam) - 1) * Su - (2 ^ (2 * lam) - 1) * U :=
        Nat.mul_sub _ _ _
      have hKU : (2 ^ (2 * lam) - 1) * U ≤ (2 ^ (2 * lam) - 1) * Su :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * 2 ^ (2 * lam) * E = 2 ^ (2 * lam) * E + 2 ^ (2 * lam) * E := by ring
      omega
    · have h1 : (2 ^ (2 * lam) - 1) * Su ≤ (2 ^ (2 * lam) - 1) * U :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * 2 ^ (2 * lam) * E = 2 ^ (2 * lam) * E + 2 ^ (2 * lam) * E := by ring
      omega
  · -- FAILURE FIBER: the trivial window bound
    have hfull : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lFail k m c sample good lam w)).card = 2 ^ m := by
      have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lFail k m c sample good lam w))
          = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ True)) := by
        refine Finset.filter_congr fun w _ => ?_
        by_cases hw : lphi k m c w = z
        · obtain ⟨hkey, -⟩ := hphi w hw
          have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hw
          simp only [lFail]
          rw [hkey, h1]
          simp [hbad]
        · simp [hw]
      rw [hEq]
      have hs := slice_card k m c z (fun _ => True)
      simpa using hs
    have hsub : ((Finset.range (2 ^ m)).filter (fun v => InvSucc N (g z.2) v)).card
        ≤ 2 ^ m := by
      have := Finset.card_filter_le (s := Finset.range (2 ^ m))
        (p := fun v => InvSucc N (g z.2) v)
      rwa [Finset.card_range] at this
    rw [hsucc, hfull]
    have hE0 : 0 ≤ 2 * 2 ^ (2 * lam) *
        (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lEvh k m c sample g w)).card := Nat.zero_le _
    have hU0 : 0 ≤ (2 ^ (2 * lam) - 1) *
        (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w)).card := Nat.zero_le _
    have h1 : (2 ^ (2 * lam) - 1) *
        ((Finset.range (2 ^ m)).filter (fun v => InvSucc N (g z.2) v)).card
        ≤ (2 ^ (2 * lam) - 1) * 2 ^ m := Nat.mul_le_mul_left _ hsub
    have h4 : (2 ^ (2 * lam) - 1) *
        ((Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w)).card + 2 ^ m)
        = (2 ^ (2 * lam) - 1) *
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lUnit k m c sample w)).card
          + (2 ^ (2 * lam) - 1) * 2 ^ m := Nat.mul_add _ _ _
    omega
theorem harvest_lift (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (g : (Fin c → Bool) → ℕ → ℕ) (lam : ℕ)
    (hHarvest : ∀ (N : ℕ) (gc : ℕ → ℕ), Semiprime N lam →
      2 * 2 ^ (2 * lam) * ((Finset.range (2 ^ m)).filter
          (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card ≥
        (2 ^ (2 * lam) - 1) * (((Finset.range (2 ^ m)).filter
            (fun v => InvSucc N gc v)).card -
          ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card)) :
    (((Finset.univ.filter (lEvh k m c sample g)).card : ℚ) /
        (2 : ℚ) ^ ((k + m) + c))
      ≥ (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1)) *
        ((((Finset.univ.filter (lSucc k m c sample g)).card : ℚ) -
          ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
          ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)) /
          (2 : ℚ) ^ ((k + m) + c)) := by
  classical
  have hcore : (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lSucc k m c sample g)).card
      ≤ 2 * 2 ^ (2 * lam) * (Finset.univ.filter (lEvh k m c sample g)).card
        + (2 ^ (2 * lam) - 1) * ((Finset.univ.filter (lUnit k m c sample)).card +
          (Finset.univ.filter (lFail k m c sample good lam)).card) := by
    have hEsum := fiber_partition_sum k m c (lEvh k m c sample g)
    have hUsum := fiber_partition_sum k m c (lUnit k m c sample)
    have hDsum := fiber_partition_sum k m c (lFail k m c sample good lam)
    have hSle : (Finset.univ.filter (lSucc k m c sample g)).card
        ≤ ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
          (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ lSucc k m c sample g w)).card := by
      have h1 := Finset.card_eq_sum_card_image (lphi k m c)
        (Finset.univ.filter (lSucc k m c sample g))
      rw [h1, Finset.sum_congr rfl
        (fun z _ => (fiber_filter_comm k m c (lSucc k m c sample g) z).symm)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h1 : (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lSucc k m c sample g)).card
        ≤ ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
          (2 ^ (2 * lam) - 1) * (Finset.univ.filter
            (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lSucc k m c sample g w)).card := by
      calc (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lSucc k m c sample g)).card
          ≤ (2 ^ (2 * lam) - 1) * ∑ z ∈ (Finset.univ :
              Finset ((Fin k → Bool) × (Fin c → Bool))),
              (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ lSucc k m c sample g w)).card :=
            Nat.mul_le_mul_left _ hSle
        _ = ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
              (2 ^ (2 * lam) - 1) * (Finset.univ.filter
                (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                  lphi k m c w = z ∧ lSucc k m c sample g w)).card :=
            Finset.mul_sum _ _ _
    have h2 := Finset.sum_le_sum
      (s := (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))))
      (f := fun z : (Fin k → Bool) × (Fin c → Bool) =>
        (2 ^ (2 * lam) - 1) * (Finset.univ.filter
          (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ lSucc k m c sample g w)).card)
      (g := fun z : (Fin k → Bool) × (Fin c → Bool) =>
        2 * 2 ^ (2 * lam) * (Finset.univ.filter
            (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lEvh k m c sample g w)).card
          + (2 ^ (2 * lam) - 1) * ((Finset.univ.filter
              (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ lUnit k m c sample w)).card +
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lFail k m c sample good lam w)).card))
      (fun z _ => slice_ineq k m c sample good g lam hHarvest z)
    have h3 : ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
        (2 * 2 ^ (2 * lam) * (Finset.univ.filter
            (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lEvh k m c sample g w)).card
          + (2 ^ (2 * lam) - 1) * ((Finset.univ.filter
              (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ lUnit k m c sample w)).card +
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lFail k m c sample good lam w)).card))
        = 2 * 2 ^ (2 * lam) * (Finset.univ.filter (lEvh k m c sample g)).card
          + (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lUnit k m c sample)).card
          + (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lFail k m c sample good lam)).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, Nat.mul_add, hEsum, hUsum, hDsum]
      ring
    have h4 : (2 ^ (2 * lam) - 1) * ((Finset.univ.filter (lUnit k m c sample)).card +
        (Finset.univ.filter (lFail k m c sample good lam)).card)
        = (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lUnit k m c sample)).card
          + (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lFail k m c sample good lam)).card :=
      Nat.mul_add _ _ _
    omega
  have hK1 : (1 : ℕ) ≤ 2 ^ (2 * lam) := Nat.one_le_two_pow
  have hp2 : (2 : ℕ) ^ (2 * lam + 1) = 2 * 2 ^ (2 * lam) := by
    have h1 := Nat.pow_add 2 (2 * lam) 1
    rw [h1, Nat.pow_one]
    ring
  have hn0 : (0 : ℕ) < 2 ^ ((k + m) + c) := by positivity
  have hn : (0 : ℚ) < (2 : ℚ) ^ ((k + m) + c) := by exact_mod_cast hn0
  have hKp : (0 : ℚ) < 2 * (2 ^ (2 * lam) : ℚ) := by positivity
  have hc : (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
      = ((2 ^ (2 * lam) : ℚ) - 1) / (2 * (2 ^ (2 * lam) : ℚ)) := by
    rw [show (2 : ℚ) ^ (2 * lam + 1) = 2 * (2 ^ (2 * lam) : ℚ) from by exact_mod_cast hp2]
    field_simp
  have hNatQ : ((2 ^ (2 * lam) : ℚ) - 1) * ((Finset.univ.filter (lSucc k m c sample g)).card : ℚ)
      ≤ 2 * (2 ^ (2 * lam) : ℚ) * ((Finset.univ.filter (lEvh k m c sample g)).card : ℚ)
      + ((2 ^ (2 * lam) : ℚ) - 1) *
          (((Finset.univ.filter (lUnit k m c sample)).card : ℚ) +
            ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)) := by
    exact_mod_cast hcore
  have hkey : ((2 ^ (2 * lam) : ℚ) - 1) *
      (((Finset.univ.filter (lSucc k m c sample g)).card : ℚ) -
        ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
        ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ))
      ≤ ((Finset.univ.filter (lEvh k m c sample g)).card : ℚ) *
        (2 * (2 ^ (2 * lam) : ℚ)) := by
    have h1 : ((2 ^ (2 * lam) : ℚ) - 1) *
        (((Finset.univ.filter (lSucc k m c sample g)).card : ℚ) -
          ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
          ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ))
        = ((2 ^ (2 * lam) : ℚ) - 1) * ((Finset.univ.filter (lSucc k m c sample g)).card : ℚ)
          - ((2 ^ (2 * lam) : ℚ) - 1) * ((Finset.univ.filter (lUnit k m c sample)).card : ℚ)
          - ((2 ^ (2 * lam) : ℚ) - 1) *
            ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ) := by ring
    have h2 : ((2 ^ (2 * lam) : ℚ) - 1) *
        (((Finset.univ.filter (lUnit k m c sample)).card : ℚ) +
          ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ))
        = ((2 ^ (2 * lam) : ℚ) - 1) * ((Finset.univ.filter (lUnit k m c sample)).card : ℚ)
          + ((2 ^ (2 * lam) : ℚ) - 1) *
            ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ) := by ring
    linarith
  rw [hc, ge_iff_le]
  have hne : ((2 : ℚ) ^ ((k + m) + c)) ≠ 0 := ne_of_gt hn
  have h2Kne : (2 * (2 ^ (2 * lam) : ℚ)) ≠ 0 := ne_of_gt hKp
  have hsplit : (((2 ^ (2 * lam) : ℚ) - 1) / (2 * (2 ^ (2 * lam) : ℚ))) *
      ((((Finset.univ.filter (lSucc k m c sample g)).card : ℚ) -
        ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
        ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)) /
        (2 : ℚ) ^ ((k + m) + c))
      = (((2 ^ (2 * lam) : ℚ) - 1) *
          ((((Finset.univ.filter (lSucc k m c sample g)).card : ℚ) -
            ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
            ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)))) /
        (2 * (2 ^ (2 * lam) : ℚ) * (2 : ℚ) ^ ((k + m) + c)) := by
    field_simp
  rw [hsplit, div_le_iff₀ (mul_pos hKp hn)]
  have hErw : ((((Finset.univ.filter (lEvh k m c sample g)).card : ℚ) /
        (2 : ℚ) ^ ((k + m) + c)) *
      (2 * (2 ^ (2 * lam) : ℚ) * (2 : ℚ) ^ ((k + m) + c)))
      = (((Finset.univ.filter (lEvh k m c sample g)).card : ℚ)) *
          (2 * (2 ^ (2 * lam) : ℚ)) := by
    field_simp
  rw [hErw]
  exact hkey
theorem two_pow_lt_of_lt (a m : ℕ) (ha : 0 < a) (h : a < 2 ^ m) :
    Nat.log 2 a < m :=
  (Nat.log_lt_iff_lt_pow (show (1 : ℕ) < 2 by decide)
      (Nat.pos_iff_ne_zero.mp ha)).mpr h
theorem two_step (t : ℕ) (h4 : 4 ≤ t) : 2 * t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h4' : 4 ≤ t
    · have ih' := ih h4'
      have e : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
      have h2 : (2 : ℕ) ≤ 2 ^ t := by
        have := Nat.one_le_two_pow (n := t)
        omega
      omega
    · have ht4 : t + 1 = 4 := by omega
      rw [ht4]
      decide
theorem two_sq (t : ℕ) (h4 : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h4' : 4 ≤ t
    · have ih' := ih h4'
      have hstep' := two_step t h4'
      have e : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
      have ex : (t + 1) * (t + 1) = t * t + (2 * t + 1) := by ring
      omega
    · have ht4 : t + 1 = 4 := by omega
      rw [ht4]
      decide
theorem two_lin (t : ℕ) (h4 : 4 ≤ t) : t + 6 < 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h4' : 4 ≤ t
    · have ih' := ih h4'
      have e : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
      have h1 : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    · have ht4 : t + 1 = 4 := by omega
      rw [ht4]
      decide
theorem two_pow_gt_pow : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ t : ℕ, N₀ ≤ t →
    t + 6 < 2 ^ t ∧ t * t ≤ 2 ^ t :=
  ⟨4, by omega, fun t ht => ⟨two_lin t ht, two_sq t ht⟩⟩
theorem unit_loss_negl (lam : ℕ → ℕ)
    (hstop : ∀ n : ℕ, ¬ 2 * (2 * lam n) ^ 3 ≤ n)
    (hdyad : ∀ n : ℕ, ∃ i : ℕ, lam n = 2 ^ i) (k : ℕ) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (4 * 2 ^ (3 * lam n) + 2 : ℚ) / 2 ^ (4 * lam n) < 1 / (n : ℚ) ^ k := by
  have hNat : ∀ n : ℕ, 2 ^ (12 * k + 16) ≤ n →
      (4 * 2 ^ (3 * lam n) + 2) * n ^ k < 2 ^ (4 * lam n) := by
    intro n hn
    obtain ⟨i, hi⟩ := hdyad n
    have hlt : n < 16 * lam n ^ 3 := by
      have h1 := hstop n
      have e : 2 * (2 * lam n) ^ 3 = 16 * lam n ^ 3 := by ring
      omega
    have hlbig : 2 ^ (4 * k + 4) < lam n := by
      have he : 2 ^ (12 * k + 16) = 16 * (2 ^ (4 * k + 4)) ^ 3 := by
        have e2 : 2 ^ (12 * k + 16) = 2 ^ (3 * (4 * k + 4) + 4) := by
          rw [show 3 * (4 * k + 4) + 4 = 12 * k + 16 from by ring]
        have e3 : 2 ^ (3 * (4 * k + 4) + 4)
            = 2 ^ (3 * (4 * k + 4)) * 2 ^ 4 := Nat.pow_add 2 (3 * (4 * k + 4)) 4
        have e45 : 2 ^ (3 * (4 * k + 4)) = 2 ^ ((4 * k + 4) * 3) := by
          rw [show 3 * (4 * k + 4) = (4 * k + 4) * 3 from by ring]
        have e4 : 2 ^ ((4 * k + 4) * 3) = (2 ^ (4 * k + 4)) ^ 3 :=
          Nat.pow_mul 2 (4 * k + 4) 3
        have e5 : (2 : ℕ) ^ 4 = 16 := rfl
        rw [e2, e3, e45, e4, e5]
        ring
      rw [hi]
      by_contra hcon
      have hle : 2 ^ i ≤ 2 ^ (4 * k + 4) := by omega
      have hmono : (2 ^ i) ^ 3 ≤ (2 ^ (4 * k + 4)) ^ 3 :=
        Nat.pow_le_pow_left hle 3
      rw [hi] at hlt
      omega
    have hi5 : 4 * k + 4 < i := by
      rw [hi] at hlbig
      by_contra hcon
      have hle : 2 ^ i ≤ 2 ^ (4 * k + 4) :=
        Nat.pow_le_pow_right (show (2 : ℕ) > 0 by decide) (by omega)
      omega
    have hi4 : 4 ≤ i := by omega
    have h3k1 : 3 * k + 1 ≤ i := by omega
    have h4k4 : 4 * k + 4 ≤ i := by omega
    have hii := two_sq i hi4
    have hcore : 3 * k * i + 4 * k + 4 ≤ 2 ^ i := by
      have h1 : (3 * k + 1) * i ≤ i * i := Nat.mul_le_mul h3k1 (le_refl i)
      rw [Nat.add_mul] at h1
      omega
    have hnk : n ^ k ≤ 2 ^ (4 * k + 3 * k * i) := by
      have hc : 3 * i = i * 3 := Nat.mul_comm 3 i
      have ha : 2 ^ (4 + 3 * i) = 2 ^ 4 * 2 ^ (3 * i) := Nat.pow_add 2 4 (3 * i)
      have hb : 2 ^ (3 * i) = 2 ^ (i * 3) := by rw [hc]
      have hd : 2 ^ (i * 3) = (2 ^ i) ^ 3 := Nat.pow_mul 2 i 3
      have h16 : (2 : ℕ) ^ 4 = 16 := rfl
      have e1 : 16 * (2 ^ i) ^ 3 = 2 ^ (4 + 3 * i) := by
        rw [ha, hb, hd, h16]
      rw [hi] at hlt
      rw [e1] at hlt
      have h2 : n ^ k ≤ (2 ^ (4 + 3 * i)) ^ k :=
        Nat.pow_le_pow_left hlt.le k
      have h3 : (2 ^ (4 + 3 * i)) ^ k = 2 ^ (4 * k + 3 * k * i) := by
        rw [← Nat.pow_mul,
          show (4 + 3 * i) * k = 4 * k + 3 * k * i from by ring]
      exact h2.trans h3.le
    have hnum : 4 * 2 ^ (3 * lam n) + 2 ≤ 2 ^ (3 * lam n + 3) := by
      have h1 : (1 : ℕ) ≤ 2 ^ (3 * lam n) := Nat.one_le_two_pow
      have ha : 2 ^ (3 * lam n + 3) = 2 ^ (3 * lam n) * 2 ^ 3 :=
        Nat.pow_add 2 (3 * lam n) 3
      have h8 : (2 : ℕ) ^ 3 = 8 := rfl
      have e1 : 2 ^ (3 * lam n + 3) = 8 * 2 ^ (3 * lam n) := by
        rw [ha, h8]
        ring
      rw [e1]
      omega
    have hprod : (4 * 2 ^ (3 * lam n) + 2) * n ^ k
        ≤ 2 ^ (3 * lam n + 3 + (4 * k + 3 * k * i)) := by
      have h1 : 2 ^ (3 * lam n + 3) * 2 ^ (4 * k + 3 * k * i)
          = 2 ^ (3 * lam n + 3 + (4 * k + 3 * k * i)) :=
        (Nat.pow_add 2 (3 * lam n + 3) (4 * k + 3 * k * i)).symm
      calc (4 * 2 ^ (3 * lam n) + 2) * n ^ k
          ≤ 2 ^ (3 * lam n + 3) * n ^ k := Nat.mul_le_mul hnum (le_refl _)
        _ ≤ 2 ^ (3 * lam n + 3) * 2 ^ (4 * k + 3 * k * i) :=
            Nat.mul_le_mul (le_refl _) hnk
        _ = 2 ^ (3 * lam n + 3 + (4 * k + 3 * k * i)) := h1
    have hexp : 3 * lam n + 3 + (4 * k + 3 * k * i) < 4 * lam n := by
      have hcore' : 3 * k * i + 4 * k + 4 ≤ lam n := by
        rw [hi]; exact hcore
      omega
    have hpowlt : 2 ^ (3 * lam n + 3 + (4 * k + 3 * k * i)) < 2 ^ (4 * lam n) :=
      Nat.pow_lt_pow_right (show (1 : ℕ) < 2 by decide) hexp
    exact lt_of_le_of_lt hprod hpowlt
  refine ⟨2 ^ (12 * k + 16), by positivity, fun n hn => ?_⟩
  have hN := hNat n hn
  have hn0 : 0 < n := by
    have h1 : (1 : ℕ) ≤ 2 ^ (12 * k + 16) := Nat.one_le_two_pow
    omega
  have hn0' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn0
  have h1 : (0 : ℚ) < 2 ^ (4 * lam n) := by positivity
  have h2 : (0 : ℚ) < (n : ℚ) ^ k := pow_pos hn0' k
  have hnk0 : ((n : ℚ) ^ k) ≠ 0 := pow_ne_zero k (ne_of_gt hn0')
  rw [div_lt_iff₀ h1]
  have hE : (1 / (n : ℚ) ^ k) * 2 ^ (4 * lam n) = 2 ^ (4 * lam n) / (n : ℚ) ^ k := by
    field_simp
  rw [hE, lt_div_iff₀ h2]
  exact_mod_cast hN
theorem contraposition_all (p : ℕ → ℚ)
    (h : ¬ ∀ k : ℕ, ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → p n < 1 / (n : ℚ) ^ k) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ N₀ : ℕ,
      ∃ n : ℕ, N₀ ≤ n ∧ 1 / (n : ℚ) ^ k ≤ p n := by
  push_neg at h
  obtain ⟨k₀, h⟩ := h
  refine ⟨k₀, fun k hk N₀ => ?_⟩
  obtain ⟨n, hn, hnle⟩ := h (max N₀ 1) (by omega)
  refine ⟨n, by omega, ?_⟩
  have hn0 : (0 : ℕ) < n := by omega
  have hn0' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn0
  have hpowN : (n : ℕ) ^ k₀ ≤ (n : ℕ) ^ k := Nat.pow_le_pow_right hn0 hk
  have hpow : (n : ℚ) ^ k₀ ≤ (n : ℚ) ^ k := by exact_mod_cast hpowN
  have hd0 : (0 : ℚ) < (n : ℚ) ^ k₀ := pow_pos hn0' k₀
  calc (1 : ℚ) / (n : ℚ) ^ k ≤ 1 / (n : ℚ) ^ k₀ :=
        one_div_le_one_div_of_le hd0 hpow
    _ ≤ p n := hnle
theorem lift_contraposition (p q : ℕ → ℚ) (c : ℚ) (k N₁ N₂ N₃ : ℕ)
    (h1 : ∀ n : ℕ, N₁ ≤ n → p n ≥ c * q n)
    (h2 : ∀ n : ℕ, N₂ ≤ n → q n ≥ 1 / (n : ℚ) ^ k)
    (h3 : ∀ n : ℕ, N₃ ≤ n → c ≥ 1 / (n : ℚ))
    (hc : 0 < c) :
    ∀ n : ℕ, max (max N₁ N₂) N₃ ≤ n → p n ≥ 1 / (n : ℚ) ^ (k + 1) := by
  intro n hn
  have hA : N₁ ≤ n := by omega
  have hB : N₂ ≤ n := by omega
  have hC : N₃ ≤ n := by omega
  have h1n := h1 n hA
  have h2n := h2 n hB
  have h3n := h3 n hC
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- n = 0 (possible only when all three thresholds are 0)
    have hz : (1 : ℚ) / ((0 : ℕ) : ℚ) ^ (k + 1) = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega), div_zero]
    rw [hz]
    have hq : (0 : ℚ) ≤ q 0 := by
      cases k with
      | zero => norm_num at h2n; linarith
      | succ k =>
        rw [Nat.cast_zero, zero_pow (by omega), div_zero] at h2n
        linarith
    have hprod : (0 : ℚ) ≤ c * q 0 := mul_nonneg hc.le hq
    linarith
  · -- n ≥ 1: the clean chain
    have hn0' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn0
    have hpk : (0 : ℚ) < (n : ℚ) ^ k := pow_pos hn0' k
    have hdpk : (0 : ℚ) < 1 / (n : ℚ) ^ k := one_div_pos.mpr hpk
    have key : (1 / (n : ℚ)) * (1 / (n : ℚ) ^ k) ≤ c * q n :=
      mul_le_mul h3n.le h2n.le (by positivity) (by linarith)
    have hmul : (1 / (n : ℚ)) * (1 / (n : ℚ) ^ k)
        = 1 / (n : ℚ) ^ (k + 1) := by
      have e1 : (n : ℚ) * (n : ℚ) ^ k = (n : ℚ) ^ (k + 1) := by
        rw [pow_succ (n : ℚ) k]
        ring
      rw [one_div_mul_one_div, e1]
    calc p n ≥ c * q n := h1n
      _ ≥ (1 / (n : ℚ)) * (1 / (n : ℚ) ^ k) := key.ge
      _ = 1 / (n : ℚ) ^ (k + 1) := hmul
theorem harvest_main_nat {N lam : ℕ} (g : ℕ → ℕ)
    (h : (2 : ℚ) * 2 ^ (2 * lam) *
        ((Finset.range (2 ^ (4 * lam))).filter
          (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card ≥
      ((2 ^ (2 * lam) : ℚ) - 1) *
        ((((Finset.range (2 ^ (4 * lam))).filter
            (fun v => InvSucc N g v)).card : ℚ) -
          (((Finset.range (2 ^ (4 * lam))).filter
            (fun v => Nat.gcd v N ≠ 1)).card : ℚ))) :
    2 * 2 ^ (2 * lam) *
        ((Finset.range (2 ^ (4 * lam))).filter
          (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card ≥
      (2 ^ (2 * lam) - 1) *
        (((Finset.range (2 ^ (4 * lam))).filter
            (fun v => InvSucc N g v)).card -
          ((Finset.range (2 ^ (4 * lam))).filter
            (fun v => Nat.gcd v N ≠ 1)).card) := by
  set E := ((Finset.range (2 ^ (4 * lam))).filter
      (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card with hE
  set S := ((Finset.range (2 ^ (4 * lam))).filter
      (fun v => InvSucc N g v)).card with hS
  set U := ((Finset.range (2 ^ (4 * lam))).filter
      (fun v => Nat.gcd v N ≠ 1)).card with hU
  rcases Nat.lt_or_ge S U with hlt | hle
  · -- S < U: the truncated subtraction is 0; the goal is trivial
    have h0 : S - U = 0 := by omega
    rw [h0, Nat.mul_zero]
    omega
  · -- U ≤ S: no truncation; the ℚ hypothesis is the cast of the goal
    have hK : ((2 ^ (2 * lam) - 1 : ℕ) : ℚ) = (2 ^ (2 * lam) : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow (n := 2 * lam))]
      norm_num
    have hSU : ((S - U : ℕ) : ℚ) = (S : ℚ) - (U : ℚ) := Nat.cast_sub hle
    rw [← hK, ← hSU] at h
    exact_mod_cast h
theorem unit_answer_of_succ (N : ℕ) (g : ℕ → ℕ) (v w : ℕ)
    (hgy : g (v * v % N) = w)
    (hw : Nat.gcd w N = 1) (hroot : w * w % N = v * v % N) :
    InvQual N g (v * v % N) := by
  show Nat.gcd (g (v * v % N)) N = 1 ∧
    g (v * v % N) * g (v * v % N) % N = v * v % N
  rw [hgy]
  exact ⟨hw, hroot⟩
end R2SeedLift
namespace R2Machine
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib PolytimeMachines RawBridge PolyTimeGen
open Computability Turing StateTransition
open R2Witness R2Accounting R2SeedLift
theorem root_unit_of_unit {N lam : ℕ} (hsp : Semiprime N lam) {v w : ℕ}
    (hv : Nat.gcd v N = 1) (hsq : w * w % N = v * v % N) :
    Nat.gcd w N = 1 := by
  by_contra hcon
  have hN1 : 1 < N := hsp.one_lt
  have hN0 : 0 < N := by omega
  have hgcdpos : 0 < Nat.gcd w N := by
    have hdN : Nat.gcd w N ∣ N := Nat.gcd_dvd_right w N
    rcases Nat.eq_zero_or_pos (Nat.gcd w N) with h0 | hpos
    · exfalso
      rw [h0, Nat.zero_dvd] at hdN
      omega
    · exact hpos
  have hwN : 1 < Nat.gcd w N := by omega
  have hne : (Nat.gcd w N) ≠ 1 := hcon
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpw : p ∣ w := Nat.dvd_trans hpg (Nat.gcd_dvd_left w N)
  have hpN : p ∣ N := Nat.dvd_trans hpg (Nat.gcd_dvd_right w N)
  have hpv2 : p ∣ v * v := by
    have hpw2 : p ∣ w * w := dvd_mul_of_dvd_left hpw _
    have hkey : ∀ a b : ℕ, a % N = b % N → b ≤ a → N ∣ a - b := by
      intro a b hab hle
      have ha : N * (a / N) + a % N = a := Nat.div_add_mod a N
      have hb : N * (b / N) + b % N = b := Nat.div_add_mod b N
      rw [hab] at ha
      have hd : a - b = N * (a / N) - N * (b / N) := by omega
      rw [hd]
      rw [← Nat.mul_sub]
      exact dvd_mul_right N (a / N - b / N)
    rcases le_or_gt (w * w) (v * v) with hle | hlt
    · -- w * w ≤ v * v: N ∣ v * v - w * w
      have hd : N ∣ v * v - w * w := hkey (v * v) (w * w) hsq.symm hle
      have hpdiff : p ∣ v * v - w * w := Nat.dvd_trans hpN hd
      have hfin : v * v - w * w + w * w = v * v := by omega
      exact hfin ▸ Nat.dvd_add hpdiff hpw2
    · -- v * v < w * w: N ∣ w * w - v * v
      have hd : N ∣ w * w - v * v := hkey (w * w) (v * v) hsq (le_of_lt hlt)
      have hpdiff : p ∣ w * w - v * v := Nat.dvd_trans hpN hd
      have hfin : w * w - (w * w - v * v) = v * v := by omega
      exact hfin ▸ Nat.dvd_sub hpw2 hpdiff
  have hpv : p ∣ v := by
    rcases (hp.dvd_mul).mp hpv2 with h | h
    · exact h
    · exact h
  have hpgcd : p ∣ Nat.gcd v N := Nat.dvd_gcd hpv hpN
  rw [hv] at hpgcd
  exact hp.ne_one (Nat.dvd_one.mp hpgcd)
private def benc (u : ℕ) : List Bool := (Computability.encodeNat u).reverse
private theorem valBE_benc (u : ℕ) : valBE (benc u) = u := by
  rw [benc, encodeNat_eq_bits]
  exact valBE_bits_reverse u
private theorem benc_inj {u u' : ℕ} (h : benc u = benc u') : u = u' := by
  have h2 : (Computability.encodeNat u).reverse.reverse
      = (Computability.encodeNat u').reverse.reverse := by
    unfold benc at h
    exact congrArg List.reverse h
  rw [List.reverse_reverse, List.reverse_reverse] at h2
  exact bitEncode_injective h2
private theorem benc_length (u : ℕ) :
    (benc u).length = (Computability.encodeNat u).length := by
  rw [benc, List.length_reverse]
private lemma foldl_app {β : Type} (f : β → Bool → β) (a : β) (l r : List Bool) :
    (l ++ r).foldl f a = r.foldl f (l.foldl f a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.cons_append, List.foldl_cons, List.foldl_cons, ih]
private lemma drop_app_len {α : Type} (l r : List α) :
    (l ++ r).drop l.length = r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, Nat.add_one]
    exact congrArg (fun k => List.drop k (l ++ r)) (by omega) |>.trans ih
private abbrev PSt : Type := (Bool × ℕ) × (List Bool × ℕ)
private def parseStep (st : PSt) (b : Bool) : PSt :=
  if st.1.1 then
    (if b then ((false, st.1.2), st.2)
     else ((true, st.1.2 + 1), st.2))
  else
    if st.1.2 = 0 then ((true, st.1.2), (b :: st.2.1, st.2.2))
    else if st.1.2 = 1 then
      ((true, st.1.2), (st.2.1, 2 * st.2.2 + (if b then (1 : ℕ) else 0)))
    else ((true, st.1.2), st.2)
private def parseInit : PSt := ((true, 0), ([], 0))
private def parseFold (x : List Bool) : PSt := x.foldl parseStep parseInit
private lemma parseFold_delimitA : ∀ (A : List Bool) (st : PSt),
    st.1.1 = true → st.1.2 = 0 →
    (delimit A).foldl parseStep st = ((true, 1), (A.reverse ++ st.2.1, st.2.2)) := by
  intro A
  induction A with
  | nil =>
    intro st hpar hblk
    obtain ⟨⟨p, blk⟩, arev, nacc⟩ := st
    subst hpar
    subst hblk
    simp only [delimit, List.foldl_cons, List.foldl_nil, parseStep]
    simp
  | cons a A ih =>
    intro st hpar hblk
    obtain ⟨⟨p, blk⟩, arev, nacc⟩ := st
    subst hpar
    subst hblk
    have e1 : parseStep ((true, 0), (arev, nacc)) true = ((false, 0), (arev, nacc)) := rfl
    have e2 : parseStep ((false, 0), (arev, nacc)) a = ((true, 0), (a :: arev, nacc)) := rfl
    have e3 : parseStep ((true, 0), (a :: arev, nacc)) false = ((true, 1), (a :: arev, nacc)) :=
      rfl
    show (delimit (a :: A)).foldl parseStep ((true, 0), (arev, nacc))
      = ((true, 1), ((a :: A).reverse ++ arev, nacc))
    have key : (true :: a :: delimit A).foldl parseStep ((true, 0), (arev, nacc))
        = (delimit A).foldl parseStep ((true, 0), (a :: arev, nacc)) := by
      rw [List.foldl_cons, e1, List.foldl_cons, e2]
    rw [delimit, key, ih _ rfl rfl, List.reverse_cons, List.append_assoc, List.cons_append]
    rfl
private lemma parseFold_delimitN : ∀ (l : List Bool) (st : PSt),
    st.1.1 = true → st.1.2 = 1 →
    (delimit l).foldl parseStep st
      = ((true, 2), (st.2.1, st.2.2 * 2 ^ l.length + bitsVal l)) := by
  intro l
  induction l with
  | nil =>
    intro st hpar hblk
    obtain ⟨⟨p, blk⟩, arev, nacc⟩ := st
    subst hpar
    subst hblk
    simp only [delimit, List.foldl_cons, List.foldl_nil, parseStep]
    simp [Nat.add_zero, bitsVal]
  | cons b l ih =>
    intro st hpar hblk
    obtain ⟨⟨p, blk⟩, arev, nacc⟩ := st
    subst hpar
    subst hblk
    have hs1 : parseStep ((true, 1), (arev, nacc)) true = ((false, 1), (arev, nacc)) := by
      simp [parseStep]
    have hs2 : parseStep ((false, 1), (arev, nacc)) b
        = ((true, 1), (arev, 2 * nacc + (if b then (1 : ℕ) else 0))) := by
      simp [parseStep]
    show (delimit (b :: l)).foldl parseStep ((true, 1), (arev, nacc)) = _
    have key : (true :: b :: delimit l).foldl parseStep ((true, 1), (arev, nacc))
        = (delimit l).foldl parseStep ((true, 1),
          (arev, 2 * nacc + (if b then (1 : ℕ) else 0))) := by
      rw [List.foldl_cons, hs1, List.foldl_cons, hs2]
    rw [delimit, key, ih _ rfl rfl, List.length_cons, Nat.pow_succ, bitsVal_cons]
    cases b <;> simp <;> ring
private lemma parseFold_tail : ∀ (r : List Bool) (st : PSt), 2 ≤ st.1.2 →
    (r.foldl parseStep st).2 = st.2 := by
  intro r
  induction r with
  | nil => intro st _; rfl
  | cons b r ih =>
    intro st hblk
    rw [List.foldl_cons]
    obtain ⟨⟨p, blk⟩, arev, nacc⟩ := st
    have hb2 : 2 ≤ blk := by simpa using hblk
    cases hp : p with
    | false =>
      have h0 : blk ≠ 0 := by omega
      have h1 : blk ≠ 1 := by omega
      have hd : parseStep ((false, blk), (arev, nacc)) b
          = ((true, blk), (arev, nacc)) := by
        simp [parseStep, h0, h1]
      rw [hd]
      exact ih _ (by simpa using hblk)
    | true =>
      cases hb : b with
      | false =>
        have hd : parseStep ((true, blk), (arev, nacc)) false
            = ((true, blk + 1), (arev, nacc)) := by
          simp [parseStep, hb]
        rw [hd]
        exact ih _ (by
          show 2 ≤ ((true, blk + 1), (arev, nacc)).1.2
          simp only []
          omega)
      | true =>
        have hd : parseStep ((true, blk), (arev, nacc)) true
            = ((false, blk), (arev, nacc)) := by
          simp [parseStep, hb]
        rw [hd]
        exact ih _ (by simpa using hblk)
private theorem parseFold_spec (A : List Bool) (N : ℕ) (r : List Bool) :
    (parseFold (delimit A ++ delimit (benc N) ++ r)).2 = (A.reverse, N) := by
  have h1 : (delimit A ++ delimit (benc N) ++ r).foldl parseStep parseInit
      = r.foldl parseStep ((delimit A ++ delimit (benc N)).foldl parseStep parseInit) :=
    foldl_app _ _ (delimit A ++ delimit (benc N)) r
  have h2 : (delimit A ++ delimit (benc N)).foldl parseStep parseInit
      = ((true, 2), (A.reverse, N)) := by
    rw [foldl_app, parseFold_delimitA A parseInit rfl rfl]
    show (delimit (benc N)).foldl parseStep ((true, 1), (A.reverse ++ [], 0)) = _
    rw [List.append_nil]
    have h3 := parseFold_delimitN (benc N) ((true, 1), (A.reverse, 0)) rfl rfl
    rw [h3, show 0 * 2 ^ (benc N).length + bitsVal (benc N) = N from by
      rw [Nat.zero_mul, Nat.zero_add, ← valBE_eq, valBE_benc]]
  rw [parseFold, h1, h2]
  have h4 := parseFold_tail r ((true, 2), (A.reverse, N)) (by norm_num)
  exact h4
private def parseCore (x : List Bool) : List Bool × ℕ :=
  ((parseFold x).2.1.reverse, (parseFold x).2.2)
private theorem parseCore_spec (A : List Bool) (N : ℕ) (r : List Bool) :
    parseCore (delimit A ++ delimit (benc N) ++ r) = (A, N) := by
  have h := parseFold_spec A N r
  unfold parseCore
  rw [h]
  simp
private def parseFull (x : List Bool) : (List Bool × ℕ) × List Bool :=
  (parseCore x, x.drop
    (2 * (parseCore x).1.length + 2 * (Computability.encodeNat (parseCore x).2).length + 2))
private theorem parseFull_spec (A : List Bool) (N : ℕ) (r : List Bool) :
    parseFull (delimit A ++ delimit (benc N) ++ r) = ((A, N), r) := by
  have hc : parseCore (delimit A ++ delimit (benc N) ++ r) = (A, N) :=
    parseCore_spec A N r
  unfold parseFull
  rw [hc]
  have hidx : 2 * (A, N).1.length + 2 * (Computability.encodeNat (A, N).2).length + 2
      = (delimit A).length + (delimit (benc N)).length := by
    rw [length_delimit, length_delimit, benc_length]
    simp only [Prod.fst, Prod.snd]
    omega
  rw [hidx, List.append_assoc]
  have hA : (delimit A).drop
      ((delimit A).length + (delimit (benc N)).length) = [] := by
    rw [List.drop_eq_nil_iff]
    omega
  rw [List.drop_append, Nat.add_sub_self_left, List.drop_append,
    List.drop_length, hA, Nat.sub_self, List.drop]
  simp
end R2Machine
-- glue (B), the H definitions and main (C).
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib PolytimeMachines RawBridge PolyTimeGen
open Computability Turing StateTransition
open R2Witness R2Accounting R2SeedLift R2InvCall R2Machine
namespace AsmA
private lemma lamDbl_iterate_pow (n k : ℕ) : ∃ i : ℕ, (lamDbl n)^[k] 1 = 2 ^ i := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases h : 2 * (2 * (lamDbl n)^[k] 1) ^ 3 ≤ n
      · rw [lamDbl_go n _ h, hi]
        exact ⟨i + 1, by rw [Nat.pow_succ]; ring⟩
      · rw [lamDbl_stop n _ h]
        exact ⟨i, hi⟩
private theorem lamOf_dyad (n : ℕ) : ∃ i : ℕ, lamOf n = 2 ^ i := by
  obtain ⟨i, hi⟩ := lamDbl_iterate_pow n (Computability.encodeNat n).length
  exact ⟨i, by rw [lamOf_eq_iterate]; exact hi⟩
private def asmY (p : List Bool × (List Bool × List Bool)) : List Bool :=
  delimit (bitEncode (valBE p.2.1)) ++
    bitEncode ((parseGK p.1).2 * (parseGK p.1).2 % valBE p.2.1)
private def asmMid (p : List Bool × (List Bool × List Bool)) : List Bool :=
  delimit p.1 ++ delimit (asmY p) ++ delimit p.2.2
private def asmF (p : List Bool × (List Bool × List Bool)) : ℕ × List Bool × List Bool :=
  (p.1.length, asmY p, p.2.2)
private theorem asmY_poly : IsPolyTime asmY := by
  have hP21 : IsPolyTime
      (fun p : List Bool × (List Bool × List Bool) => p.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hP1 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => parseGK p.1) :=
    isPolyTime_comp isPolyTime_fst parseGK_polytime
  have hN : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => valBE p.2.1) :=
    isPolyTime_comp hP21 isPolyTime_valBE
  have hv : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      (parseGK p.1).2) :=
    isPolyTime_comp hP1 isPolyTime_snd
  have hsqr : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      (parseGK p.1).2 * (parseGK p.1).2 % valBE p.2.1) :=
    isPolyTime_comp (isPolyTime_pair hv hN) isPolyTime_sqModVar
  have hL : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      delimit (bitEncode (valBE p.2.1))) := by
    exact isPolyTime_comp (isPolyTime_comp hN isPolyTime_encNat) isPolyTime_delimit
  have hR : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      bitEncode ((parseGK p.1).2 * (parseGK p.1).2 % valBE p.2.1)) := by
    exact isPolyTime_comp hsqr isPolyTime_encNat
  have hBoth : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      (delimit (bitEncode (valBE p.2.1)),
        bitEncode ((parseGK p.1).2 * (parseGK p.1).2 % valBE p.2.1))) := by
    exact isPolyTime_pair hL hR
  have hFin : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => asmY p) := by
    exact isPolyTime_comp (f := fun p : List Bool × (List Bool × List Bool) =>
        (delimit (bitEncode (valBE p.2.1)),
          bitEncode ((parseGK p.1).2 * (parseGK p.1).2 % valBE p.2.1)))
      (g := fun q : List Bool × List Bool => q.1 ++ q.2) hBoth isPolyTime_append
  exact hFin
private theorem asmMid_poly : IsPolyTime asmMid := by
  have hP2 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2) :=
    isPolyTime_snd
  have hP22 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have h1 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => delimit p.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_delimit
  have h2 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      delimit (asmY p)) :=
    isPolyTime_comp asmY_poly isPolyTime_delimit
  have h3 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      delimit p.2.2) :=
    isPolyTime_comp hP22 isPolyTime_delimit
  have hBoth : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      (delimit p.1, delimit (asmY p))) := by
    exact isPolyTime_pair h1 h2
  have h12 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      delimit p.1 ++ delimit (asmY p)) := by
    exact isPolyTime_comp hBoth isPolyTime_append
  have hBoth2 : IsPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      (delimit p.1 ++ delimit (asmY p), delimit p.2.2)) := by
    exact isPolyTime_pair h12 h3
  have hFin : IsPolyTime (fun p : List Bool × (List Bool × List Bool) => asmMid p) := by
    exact isPolyTime_comp (f := fun p : List Bool × (List Bool × List Bool) =>
        (delimit p.1 ++ delimit (asmY p), delimit p.2.2))
      (g := fun q : List Bool × List Bool => q.1 ++ q.2) hBoth2 isPolyTime_append
  exact hFin
private theorem emitOB1_asmMid (p : List Bool × (List Bool × List Bool)) :
    emitOB1 (asmMid p) = OMA.S_wpc_one_way_functions.encodeInverterInput (asmF p) :=
  emitOB_encodeInverterInput p.1 (asmY p) p.2.2
private theorem tm2_retape {α : Type} {ea : α → List Bool}
    {G : α → List (Option Bool)} {F : α → ℕ × List Bool × List Bool}
    (hEq : ∀ p, G p = OMA.S_wpc_one_way_functions.encodeInverterInput (F p))
    (hf : Nonempty (TM2ComputableInPolyTime ea
      (id : List (Option Bool) → List (Option Bool)) G)) :
    Nonempty (TM2ComputableInPolyTime ea
      OMA.S_wpc_one_way_functions.encodeInverterInput F) := by
  rcases hf with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have h := M.outputsFun a
  rw [hEq a] at h
  exact h
private theorem asmPre :
    Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      OMA.S_wpc_one_way_functions.encodeInverterInput asmF) := by
  have hMid : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (id : List Bool → List Bool) asmMid) :=
    by
      have hMid0 : Nonempty (TM2ComputableInPolyTime
        (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
        (bitEncode : List Bool → List Bool) asmMid) := asmMid_poly
      have hMidId : Nonempty (TM2ComputableInPolyTime
        (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
        (id : List Bool → List Bool) (fun p => id (asmMid p))) :=
        tm2CompPoly (f := asmMid) (g := id) hMid0 unwrapTM_poly
      exact hMidId
  have hEm : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (id : List (Option Bool) → List (Option Bool))
      (fun p => emitOB1 (asmMid p))) :=
    tm2CompPolyGen (Γ := Bool) (f := asmMid) (g := emitOB1) ⟨false⟩ hMid emitOB_poly
  exact tm2_retape emitOB1_asmMid hEm
private def asmSplit (p : List Bool × (List Bool × List Bool)) (ans : List Bool) : ℕ :=
  Nat.gcd
    (if decide ((parseGK p.1).2 % valBE p.2.1 ≤ (parseGK ans).2 % valBE p.2.1) then
      (parseGK ans).2 % valBE p.2.1 - (parseGK p.1).2 % valBE p.2.1
    else (parseGK p.1).2 % valBE p.2.1 - (parseGK ans).2 % valBE p.2.1)
    (valBE p.2.1)
private def asmFac (invert : ℕ × List Bool × List Bool → List Bool)
    (p : List Bool × (List Bool × List Bool)) : List Bool :=
  benc (asmSplit p (invert (asmF p)))
private theorem asmSplit_poly :
    IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      benc (asmSplit q.1 q.2)) := by
  have hA : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      q.1) :=
    isPolyTime_fst
  have hB : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      q.2) :=
    isPolyTime_snd
  have hPGa : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      parseGK q.1.1) := by
    exact isPolyTime_comp (isPolyTime_comp hA isPolyTime_fst) parseGK_polytime
  have hPGb : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      parseGK q.2) := by
    exact isPolyTime_comp hB parseGK_polytime
  have hP21q : IsPolyTime
      (fun q : (List Bool × (List Bool × List Bool)) × List Bool => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hw : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      (parseGK q.2).2) :=
    isPolyTime_comp hPGb isPolyTime_snd
  have hv : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      (parseGK q.1.1).2) :=
    isPolyTime_comp hPGa isPolyTime_snd
  have hN : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      valBE q.1.2.1) :=
    isPolyTime_comp hP21q isPolyTime_valBE
  have hwN : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      (parseGK q.2).2 % valBE q.1.2.1) :=
    by exact isPolyTime_comp (isPolyTime_pair hw hN) isPolyTime_modNat
  have hvN : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      (parseGK q.1.1).2 % valBE q.1.2.1) :=
    by exact isPolyTime_comp (isPolyTime_pair hv hN) isPolyTime_modNat
  have hcmp : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      decide ((parseGK q.1.1).2 % valBE q.1.2.1 ≤ (parseGK q.2).2 % valBE q.1.2.1)) :=
    by exact isPolyTime_comp (isPolyTime_pair hvN hwN) isPolyTime_leNat
  have hsub1 : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      (parseGK q.2).2 % valBE q.1.2.1 - (parseGK q.1.1).2 % valBE q.1.2.1) :=
    by exact isPolyTime_comp (isPolyTime_pair hwN hvN) isPolyTime_subNat
  have hsub2 : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      (parseGK q.1.1).2 % valBE q.1.2.1 - (parseGK q.2).2 % valBE q.1.2.1) :=
    by exact isPolyTime_comp (isPolyTime_pair hvN hwN) isPolyTime_subNat
  have hdif : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      if decide ((parseGK q.1.1).2 % valBE q.1.2.1 ≤ (parseGK q.2).2 % valBE q.1.2.1) then
        (parseGK q.2).2 % valBE q.1.2.1 - (parseGK q.1.1).2 % valBE q.1.2.1
      else (parseGK q.1.1).2 % valBE q.1.2.1 - (parseGK q.2).2 % valBE q.1.2.1) :=
    by exact isPolyTime_ite hcmp hsub1 hsub2
  have hgcd : IsPolyTime (fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
      Nat.gcd (if decide ((parseGK q.1.1).2 % valBE q.1.2.1 ≤ (parseGK q.2).2 % valBE q.1.2.1) then
          (parseGK q.2).2 % valBE q.1.2.1 - (parseGK q.1.1).2 % valBE q.1.2.1
        else (parseGK q.1.1).2 % valBE q.1.2.1 - (parseGK q.2).2 % valBE q.1.2.1)
      (valBE q.1.2.1)) :=
    by exact isPolyTime_comp (isPolyTime_pair hdif hN) isPolyTime_gcdVar
  exact isPolyTime_comp hgcd isPolyTime_bitsMSB
private theorem asmFac_poly (invert : ℕ × List Bool × List Bool → List Bool)
    (hinv : Nonempty (TM2ComputableInPolyTime
      OMA.S_wpc_one_way_functions.encodeInverterInput (id : List Bool → List Bool) invert)) :
    Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (id : List Bool → List Bool) (asmFac invert)) := by
  have hCall : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (id : List Bool → List Bool) (fun p => invert (asmF p))) :=
    invCall_compose invert asmPre hinv
  have hWrap : Nonempty (TM2ComputableInPolyTime
      (id : List Bool → List Bool) (bitEncode : List Bool → List Bool)
      (id : List Bool → List Bool)) := wrapTM_poly
  have hCall2 : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (bitEncode : List Bool → List Bool) (fun p => invert (asmF p))) :=
    by
      have hCallId : Nonempty (TM2ComputableInPolyTime
        (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
        (bitEncode : List Bool → List Bool) (fun p => id (invert (asmF p)))) :=
        tm2CompPoly (f := fun p => invert (asmF p)) (g := id) hCall hWrap
      exact hCallId
  have hPair : IsPolyTime
      (fun p : List Bool × (List Bool × List Bool) => (p, invert (asmF p))) :=
    isPolyTime_pairId hCall2
  have hComp : IsPolyTime (fun p => asmFac invert p) :=
    isPolyTime_comp
      (f := fun p : List Bool × (List Bool × List Bool) => (p, invert (asmF p)))
      (g := fun q : (List Bool × (List Bool × List Bool)) × List Bool =>
        benc (asmSplit q.1 q.2)) hPair asmSplit_poly
  have hUnwrap : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool → List Bool) (id : List Bool → List Bool)
      (id : List Bool → List Bool)) := unwrapTM_poly
  have hRaw : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (id : List Bool → List Bool) (fun p => asmFac invert p)) := by
    have hRaw0 : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (bitEncode : List Bool → List Bool) (fun p => asmFac invert p)) := hComp
    have hRawId : Nonempty (TM2ComputableInPolyTime
      (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
      (id : List Bool → List Bool) (fun p => id (asmFac invert p))) :=
      tm2CompPoly (f := asmFac invert) (g := id) hRaw0 hUnwrap
    exact hRawId
  exact hRaw
end AsmA
namespace AsmB1
open AsmA
private theorem split_dec_eq (w v N : ℕ) :
    (if decide (v % N ≤ w % N) then w % N - v % N else v % N - w % N)
      = (if w % N ≥ v % N then w % N - v % N else v % N - w % N) := by
  by_cases h : v % N ≤ w % N
  · rw [if_pos (by simp [h] : decide (v % N ≤ w % N) = true),
      if_pos (by omega : w % N ≥ v % N)]
  · rw [if_neg (by simp [h] : ¬ (decide (v % N ≤ w % N) = true)),
      if_neg (by omega : ¬ (w % N ≥ v % N))]
end AsmB1
namespace AsmB2
open AsmA AsmB1
private def mG (sample : List Bool → ℕ) (invert : ℕ × List Bool × List Bool → List Bool)
    (k m c : ℕ) (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : ℕ → ℕ :=
  invG invert (k + m) (List.ofFn w.2) (lKey k m c sample w)
private def mSucc (sample : List Bool → ℕ) (invert : ℕ × List Bool × List Bool → List Bool)
    (k m c : ℕ) (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  InvSucc (lKey k m c sample w) (mG sample invert k m c w) (lV k m c w)
private def mBad (sample : List Bool → ℕ) (invert : ℕ × List Bool × List Bool → List Bool)
    (k m c : ℕ) (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  InvBad (lKey k m c sample w) (mG sample invert k m c w) (lV k m c w)
private def mEvh (sample : List Bool → ℕ) (invert : ℕ × List Bool × List Bool → List Bool)
    (k m c : ℕ) (w : (Fin (k + m) → Bool) × (Fin c → Bool)) : Prop :=
  mSucc sample invert k m c w ∧ ¬ mBad sample invert k m c w
private theorem parseGK_ofFn (k m c : ℕ) (hfit : 4 * lamOf (k + m) ≤ k + m)
    (hu : m = 4 * lamOf (k + m)) (w : (Fin (k + m) → Bool) × (Fin c → Bool)) :
    parseGK (List.ofFn w.1) = (List.ofFn (splitL k m w.1), lV k m c w) := by
  have hx : List.ofFn w.1 = List.ofFn (splitL k m w.1) ++ List.ofFn (splitR k m w.1) := by
    have h1 := split_joinFn k m w.1
    have h2 : List.ofFn w.1
        = List.ofFn (joinFn k m (splitL k m w.1) (splitR k m w.1)) :=
      (congrArg List.ofFn h1).symm
    rw [h2]
    unfold joinFn
    rw [List.ofFn_fin_append]
  have hkl : (List.ofFn (splitL k m w.1)).length = k := by simp
  unfold parseGK
  rw [hx]
  have hl : (List.ofFn (splitL k m w.1) ++ List.ofFn (splitR k m w.1)).length = k + m := by
    simp
  have harg : (List.ofFn (splitL k m w.1) ++ List.ofFn (splitR k m w.1)).length
      - 4 * lamOf ((List.ofFn (splitL k m w.1) ++ List.ofFn (splitR k m w.1)).length)
      = k := by rw [hl]; omega
  rw [harg, List.take_append, List.drop_append, hkl,
    show k - k = 0 from Nat.sub_self k, List.take_zero, List.drop_zero,
    show (List.ofFn (splitL k m w.1)).take k = List.ofFn (splitL k m w.1) from by
      exact (List.take_eq_self_iff _).mpr (by rw [hkl]),
    show (List.ofFn (splitL k m w.1)).drop k = [] from by
      rw [List.drop_eq_nil_iff, hkl]]
  simp only [List.append_nil, lV]
  rfl
private theorem success_mSucc (sample : List Bool → ℕ)
    (invert : ℕ × List Bool × List Bool → List Bool) (k m c : ℕ)
    (hfit : 4 * lamOf (k + m) ≤ k + m) (hu : m = 4 * lamOf (k + m))
    (w : (Fin (k + m) → Bool) × (Fin c → Bool))
    (hsp : Semiprime (lKey k m c sample w) (lamOf (k + m)))
    (hv : Nat.gcd (lV k m c w) (lKey k m c sample w) = 1)
    (hsucc : fGKval parseGK sample (invert ((List.ofFn w.1).length,
      fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
      = fGKval parseGK sample (List.ofFn w.1)) :
    mSucc sample invert k m c w := by
  have hlen : (List.ofFn w.1).length = k + m := by simp
  have hpg := parseGK_ofFn k m c hfit hu w
  have hN : sample (parseGK (List.ofFn w.1)).1 = lKey k m c sample w := by
    rw [hpg]; rfl
  have hv' : Nat.gcd (parseGK (List.ofFn w.1)).2
      (sample (parseGK (List.ofFn w.1)).1) = 1 := by
    rw [hpg]; simp only [Prod.fst, Prod.snd]; exact hv
  have hsp' : Semiprime (sample (parseGK (List.ofFn w.1)).1) (lamOf (k + m)) := by
    rw [hN]; exact hsp
  obtain ⟨hroot, hNans⟩ := fGK_bridge_succ sample (List.ofFn w.1) invert
    (List.ofFn w.2) hsucc
  have hunit : Nat.gcd
      (parseGK (invert ((List.ofFn w.1).length,
        fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))).2
      (sample (parseGK (List.ofFn w.1)).1) = 1 := by
    exact root_unit_of_unit hsp' hv' hroot
  have hfin := fGK_bridge_event sample (List.ofFn w.1) invert
    (List.ofFn w.2) hsucc hunit
  rw [show (List.ofFn w.1).length = k + m from hlen] at hfin
  rw [hpg] at hfin
  exact hfin
private theorem mEvh_machine (sample : List Bool → ℕ)
    (invert : ℕ × List Bool × List Bool → List Bool) (k m c : ℕ)
    (hfit : 4 * lamOf (k + m) ≤ k + m) (hu : m = 4 * lamOf (k + m))
    (w : (Fin (k + m) → Bool) × (Fin c → Bool))
    (hsp : Semiprime (lKey k m c sample w) (lamOf (k + m)))
    (hevh : mEvh sample invert k m c w) :
    1 < (asmFac invert (List.ofFn w.1,
        (benc (lKey k m c sample w), List.ofFn w.2))).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0
    ∧ (lKey k m c sample w) % (asmFac invert (List.ofFn w.1,
        (benc (lKey k m c sample w), List.ofFn w.2))).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 = 0
    ∧ (asmFac invert (List.ofFn w.1,
        (benc (lKey k m c sample w), List.ofFn w.2))).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0
      < lKey k m c sample w := by
  have hpg := parseGK_ofFn k m c hfit hu w
  have hvBE : valBE (benc (lKey k m c sample w)) = lKey k m c sample w := valBE_benc _
  have hcall : asmF (List.ofFn w.1,
      (benc (lKey k m c sample w), List.ofFn w.2)) =
      ((List.ofFn w.1).length, fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2) := by
    unfold asmF asmY fGKval
    rw [hpg, hvBE]
    simp only [Prod.fst, Prod.snd]
    rfl
  obtain ⟨h1, h2⟩ := hevh
  have hcore := harvest_factor hsp (mG sample invert k m c w) (lV k m c w) h1 h2
  have hsplit : asmSplit (List.ofFn w.1,
      (benc (lKey k m c sample w), List.ofFn w.2))
      (invert (asmF (List.ofFn w.1,
        (benc (lKey k m c sample w), List.ofFn w.2)))) = Nat.gcd
      (if (mG sample invert k m c w) ((lV k m c w * lV k m c w)
          % lKey k m c sample w) % lKey k m c sample w ≥ lV k m c w
          % lKey k m c sample w then
        (mG sample invert k m c w) ((lV k m c w * lV k m c w) % lKey k m c sample w)
          % lKey k m c sample w - lV k m c w % lKey k m c sample w
      else lV k m c w % lKey k m c sample w
          - (mG sample invert k m c w) ((lV k m c w * lV k m c w)
            % lKey k m c sample w) % lKey k m c sample w)
      (lKey k m c sample w) := by
    unfold asmSplit mG invG
    rw [split_dec_eq, hcall]
    unfold fGKval
    rw [show (List.ofFn w.1).length = k + m from by simp, hpg, hvBE]
    simp only [Prod.fst, Prod.snd]
    rfl
  have hdec : ∀ l : List Bool, l.foldl
      (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0
      = valBE l := fun l => by
    rw [foldl_bitsVal, Nat.zero_mul, Nat.zero_add, valBE_eq]
  unfold asmFac
  rw [hsplit, hdec, valBE_benc]
  exact ⟨hcore.1, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), hcore.2⟩
end AsmB2
namespace AsmB3
open AsmA AsmB1 AsmB2 BigOperators Classical
private theorem mSlice (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (lam : ℕ)
    (hH : ∀ (N : ℕ) (gc : ℕ → ℕ), Semiprime N lam →
      2 * 2 ^ (2 * lam) * ((Finset.range (2 ^ m)).filter
          (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card ≥
        (2 ^ (2 * lam) - 1) * (((Finset.range (2 ^ m)).filter
            (fun v => InvSucc N gc v)).card -
          ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card))
    (z : (Fin k → Bool) × (Fin c → Bool)) :
    (2 ^ (2 * lam) - 1) *
      (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ mSucc sample invert k m c w)).card
      ≤ 2 * 2 ^ (2 * lam) *
          (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ mEvh sample invert k m c w)).card
        + (2 ^ (2 * lam) - 1) *
            ((Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lUnit k m c sample w)).card +
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lFail k m c sample good lam w)).card) := by
  classical
  have hK1 : 1 ≤ 2 ^ (2 * lam) := Nat.one_le_two_pow
  set N := sample (List.ofFn z.1) with hN
  set gc := invG invert (k + m) (List.ofFn z.2) N with hgc
  have hphi : ∀ w : (Fin (k + m) → Bool) × (Fin c → Bool),
      lphi k m c w = z → lKey k m c sample w = N ∧ w.2 = z.2 := by
    intro w hw
    have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hw
    have h2 : w.2 = z.2 := congrArg Prod.snd hw
    exact ⟨by rw [lKey, h1], h2⟩
  have hS : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ mSucc sample invert k m c w)).card
      = ((Finset.range (2 ^ m)).filter (fun v => InvSucc N gc v)).card := by
    have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ mSucc sample invert k m c w))
        = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ InvSucc N gc (lV k m c w))) := by
      refine Finset.filter_congr fun w _ => ?_
      by_cases hw : lphi k m c w = z
      · obtain ⟨hkey, hcoins⟩ := hphi w hw
        simp only [mSucc, mG]
        rw [hkey, hcoins]
      · simp [hw]
    rw [hEq]
    exact slice_card k m c z _
  have hE : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ mEvh sample invert k m c w)).card
      = ((Finset.range (2 ^ m)).filter
          (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card := by
    have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ mEvh sample invert k m c w))
        = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ InvSucc N gc (lV k m c w) ∧
            ¬ InvBad N gc (lV k m c w))) := by
      refine Finset.filter_congr fun w _ => ?_
      by_cases hw : lphi k m c w = z
      · obtain ⟨hkey, hcoins⟩ := hphi w hw
        simp only [mEvh, mSucc, mBad, mG]
        rw [hkey, hcoins]
      · simp [hw]
    rw [hEq]
    exact slice_card k m c z (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)
  have hU : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lUnit k m c sample w)).card
      = ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card := by
    have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w))
        = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ Nat.gcd (lV k m c w) N ≠ 1)) := by
      refine Finset.filter_congr fun w _ => ?_
      by_cases hw : lphi k m c w = z
      · obtain ⟨hkey, -⟩ := hphi w hw
        simp only [lUnit]
        rw [hkey]
      · simp [hw]
    rw [hEq]
    exact slice_card k m c z (fun v => Nat.gcd v N ≠ 1)
  rcases Classical.em (good (List.ofFn z.1) ∧ Semiprime N lam) with hgood | hbad
  · have hF0 : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lFail k m c sample good lam w)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro w _
      intro hcon
      obtain ⟨hphiw, hfail⟩ := hcon
      obtain ⟨hkey, -⟩ := hphi w hphiw
      have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hphiw
      refine hfail ⟨?_, ?_⟩
      · rw [h1]; exact hgood.1
      · rw [hkey]; exact hgood.2
    rw [hS, hE, hU, hF0, Nat.add_zero]
    have hHw := hH N gc hgood.2
    set Su := ((Finset.range (2 ^ m)).filter (fun v => InvSucc N gc v)).card with hSu
    set U := ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card with hUd
    set E := ((Finset.range (2 ^ m)).filter
      (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card with hEd
    rcases Nat.lt_or_ge U Su with hlt | hle
    · have hmulsub : (2 ^ (2 * lam) - 1) * (Su - U)
          = (2 ^ (2 * lam) - 1) * Su - (2 ^ (2 * lam) - 1) * U := Nat.mul_sub _ _ _
      have hKU : (2 ^ (2 * lam) - 1) * U ≤ (2 ^ (2 * lam) - 1) * Su :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * 2 ^ (2 * lam) * E = 2 ^ (2 * lam) * E + 2 ^ (2 * lam) * E := by ring
      omega
    · have h1 : (2 ^ (2 * lam) - 1) * Su ≤ (2 ^ (2 * lam) - 1) * U :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * 2 ^ (2 * lam) * E = 2 ^ (2 * lam) * E + 2 ^ (2 * lam) * E := by ring
      omega
  · have hfull : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lphi k m c w = z ∧ lFail k m c sample good lam w)).card = 2 ^ m := by
      have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lFail k m c sample good lam w))
          = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ True)) := by
        refine Finset.filter_congr fun w _ => ?_
        by_cases hw : lphi k m c w = z
        · obtain ⟨hkey, -⟩ := hphi w hw
          have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hw
          simp only [lFail]
          rw [hkey, h1]
          simp [hbad]
        · simp [hw]
      rw [hEq]
      have hs := slice_card k m c z (fun _ => True)
      simpa using hs
    have hsub : ((Finset.range (2 ^ m)).filter (fun v => InvSucc N gc v)).card ≤ 2 ^ m := by
      have := Finset.card_filter_le (s := Finset.range (2 ^ m))
        (p := fun v => InvSucc N gc v)
      rwa [Finset.card_range] at this
    rw [hS, hfull]
    have hE0 : 0 ≤ 2 * 2 ^ (2 * lam) *
        (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ mEvh sample invert k m c w)).card := Nat.zero_le _
    have hU0 : 0 ≤ (2 ^ (2 * lam) - 1) *
        (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w)).card := Nat.zero_le _
    have h1 : (2 ^ (2 * lam) - 1) *
        ((Finset.range (2 ^ m)).filter (fun v => InvSucc N gc v)).card
        ≤ (2 ^ (2 * lam) - 1) * 2 ^ m := Nat.mul_le_mul_left _ hsub
    have h4 : (2 ^ (2 * lam) - 1) *
        ((Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w)).card + 2 ^ m)
        = (2 ^ (2 * lam) - 1) *
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lUnit k m c sample w)).card
          + (2 ^ (2 * lam) - 1) * 2 ^ m := Nat.mul_add _ _ _
    omega
private theorem machine_lift (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (lam : ℕ)
    (hH : ∀ (N : ℕ) (gc : ℕ → ℕ), Semiprime N lam →
      2 * 2 ^ (2 * lam) * ((Finset.range (2 ^ m)).filter
          (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card ≥
        (2 ^ (2 * lam) - 1) * (((Finset.range (2 ^ m)).filter
            (fun v => InvSucc N gc v)).card -
          ((Finset.range (2 ^ m)).filter (fun v => Nat.gcd v N ≠ 1)).card)) :
    (((Finset.univ.filter (mEvh sample invert k m c)).card : ℚ) /
        (2 : ℚ) ^ ((k + m) + c))
      ≥ (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1)) *
        ((((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ) -
          ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
          ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)) /
          (2 : ℚ) ^ ((k + m) + c)) := by
  classical
  have hcore : (2 ^ (2 * lam) - 1) * (Finset.univ.filter (mSucc sample invert k m c)).card
      ≤ 2 * 2 ^ (2 * lam) * (Finset.univ.filter (mEvh sample invert k m c)).card
        + (2 ^ (2 * lam) - 1) * ((Finset.univ.filter (lUnit k m c sample)).card +
          (Finset.univ.filter (lFail k m c sample good lam)).card) := by
    have hEsum := fiber_partition_sum k m c (mEvh sample invert k m c)
    have hUsum := fiber_partition_sum k m c (lUnit k m c sample)
    have hDsum := fiber_partition_sum k m c (lFail k m c sample good lam)
    have hSle : (Finset.univ.filter (mSucc sample invert k m c)).card
        ≤ ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
          (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ mSucc sample invert k m c w)).card := by
      have h1 := Finset.card_eq_sum_card_image (lphi k m c)
        (Finset.univ.filter (mSucc sample invert k m c))
      rw [h1, Finset.sum_congr rfl
        (fun z _ => (fiber_filter_comm k m c (mSucc sample invert k m c) z).symm)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h1 : (2 ^ (2 * lam) - 1) * (Finset.univ.filter (mSucc sample invert k m c)).card
        ≤ ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
          (2 ^ (2 * lam) - 1) * (Finset.univ.filter
            (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ mSucc sample invert k m c w)).card := by
      calc (2 ^ (2 * lam) - 1) * (Finset.univ.filter (mSucc sample invert k m c)).card
          ≤ (2 ^ (2 * lam) - 1) * ∑ z ∈ (Finset.univ :
              Finset ((Fin k → Bool) × (Fin c → Bool))),
              (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ mSucc sample invert k m c w)).card :=
            Nat.mul_le_mul_left _ hSle
        _ = ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
              (2 ^ (2 * lam) - 1) * (Finset.univ.filter
                (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                  lphi k m c w = z ∧ mSucc sample invert k m c w)).card :=
            Finset.mul_sum _ _ _
    have h2 := Finset.sum_le_sum
      (s := (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))))
      (f := fun z : (Fin k → Bool) × (Fin c → Bool) =>
        (2 ^ (2 * lam) - 1) * (Finset.univ.filter
          (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ mSucc sample invert k m c w)).card)
      (g := fun z : (Fin k → Bool) × (Fin c → Bool) =>
        2 * 2 ^ (2 * lam) * (Finset.univ.filter
            (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ mEvh sample invert k m c w)).card
          + (2 ^ (2 * lam) - 1) * ((Finset.univ.filter
              (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ lUnit k m c sample w)).card +
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lFail k m c sample good lam w)).card))
      (fun z _ => mSlice k m c sample good invert lam hH z)
    have h3 : ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
        (2 * 2 ^ (2 * lam) * (Finset.univ.filter
            (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ mEvh sample invert k m c w)).card
          + (2 ^ (2 * lam) - 1) * ((Finset.univ.filter
              (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ lUnit k m c sample w)).card +
            (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
              lphi k m c w = z ∧ lFail k m c sample good lam w)).card))
        = 2 * 2 ^ (2 * lam) * (Finset.univ.filter (mEvh sample invert k m c)).card
          + (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lUnit k m c sample)).card
          + (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lFail k m c sample good lam)).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, Nat.mul_add, hEsum, hUsum, hDsum]
      ring
    have h4 : (2 ^ (2 * lam) - 1) * ((Finset.univ.filter (lUnit k m c sample)).card +
        (Finset.univ.filter (lFail k m c sample good lam)).card)
        = (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lUnit k m c sample)).card
          + (2 ^ (2 * lam) - 1) * (Finset.univ.filter (lFail k m c sample good lam)).card :=
      Nat.mul_add _ _ _
    omega
  have hK1 : (1 : ℕ) ≤ 2 ^ (2 * lam) := Nat.one_le_two_pow
  have hp2 : (2 : ℕ) ^ (2 * lam + 1) = 2 * 2 ^ (2 * lam) := by
    have h1 := Nat.pow_add 2 (2 * lam) 1
    rw [h1, Nat.pow_one]
    ring
  have hn0 : (0 : ℕ) < 2 ^ ((k + m) + c) := by positivity
  have hn : (0 : ℚ) < (2 : ℚ) ^ ((k + m) + c) := by exact_mod_cast hn0
  have hKp : (0 : ℚ) < 2 * (2 ^ (2 * lam) : ℚ) := by positivity
  have hc : (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
      = ((2 ^ (2 * lam) : ℚ) - 1) / (2 * (2 ^ (2 * lam) : ℚ)) := by
    rw [show (2 : ℚ) ^ (2 * lam + 1) = 2 * (2 ^ (2 * lam) : ℚ) from by exact_mod_cast hp2]
    field_simp
  have hNatQ : ((2 ^ (2 * lam) : ℚ) - 1) *
      ((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ)
      ≤ 2 * (2 ^ (2 * lam) : ℚ) * ((Finset.univ.filter (mEvh sample invert k m c)).card : ℚ)
      + ((2 ^ (2 * lam) : ℚ) - 1) *
          (((Finset.univ.filter (lUnit k m c sample)).card : ℚ) +
            ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)) := by
    exact_mod_cast hcore
  have hkey : ((2 ^ (2 * lam) : ℚ) - 1) *
      (((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ) -
        ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
        ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ))
      ≤ ((Finset.univ.filter (mEvh sample invert k m c)).card : ℚ) *
        (2 * (2 ^ (2 * lam) : ℚ)) := by
    have h1 : ((2 ^ (2 * lam) : ℚ) - 1) *
        (((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ) -
          ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
          ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ))
        = ((2 ^ (2 * lam) : ℚ) - 1) *
            ((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ)
          - ((2 ^ (2 * lam) : ℚ) - 1) *
              ((Finset.univ.filter (lUnit k m c sample)).card : ℚ)
          - ((2 ^ (2 * lam) : ℚ) - 1) *
              ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ) := by ring
    have h2 : ((2 ^ (2 * lam) : ℚ) - 1) *
        (((Finset.univ.filter (lUnit k m c sample)).card : ℚ) +
          ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ))
        = ((2 ^ (2 * lam) : ℚ) - 1) *
            ((Finset.univ.filter (lUnit k m c sample)).card : ℚ)
          + ((2 ^ (2 * lam) : ℚ) - 1) *
              ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ) := by ring
    linarith
  rw [hc, ge_iff_le]
  have hne : ((2 : ℚ) ^ ((k + m) + c)) ≠ 0 := ne_of_gt hn
  have h2Kne : (2 * (2 ^ (2 * lam) : ℚ)) ≠ 0 := ne_of_gt hKp
  have hsplit : (((2 ^ (2 * lam) : ℚ) - 1) / (2 * (2 ^ (2 * lam) : ℚ))) *
      ((((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ) -
        ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
        ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)) /
        (2 : ℚ) ^ ((k + m) + c))
      = (((2 ^ (2 * lam) : ℚ) - 1) *
          ((((Finset.univ.filter (mSucc sample invert k m c)).card : ℚ) -
            ((Finset.univ.filter (lUnit k m c sample)).card : ℚ) -
            ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)))) /
        (2 * (2 ^ (2 * lam) : ℚ) * (2 : ℚ) ^ ((k + m) + c)) := by
    field_simp
  rw [hsplit, div_le_iff₀ (mul_pos hKp hn)]
  have hErw : ((((Finset.univ.filter (mEvh sample invert k m c)).card : ℚ) /
        (2 : ℚ) ^ ((k + m) + c)) *
      (2 * (2 ^ (2 * lam) : ℚ) * (2 : ℚ) ^ ((k + m) + c)))
      = (((Finset.univ.filter (mEvh sample invert k m c)).card : ℚ)) *
          (2 * (2 ^ (2 * lam) : ℚ)) := by
    field_simp
  rw [hErw]
  exact hkey
end AsmB3
namespace AsmC
open AsmA AsmB1 AsmB2 AsmB3 BigOperators Classical
private theorem invProb_eq (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n c : ℕ) :
    inversionProbability f invert n c =
      ((Finset.univ.filter (fun w : (Fin n → Bool) × (Fin c → Bool) =>
        f (invert (n, f (List.ofFn w.1), List.ofFn w.2)) = f (List.ofFn w.1))).card : ℚ)
        / (2 : ℚ) ^ (n + c) := by
  classical
  unfold inversionProbability
  refine congrArg (fun s : Finset ((Fin n → Bool) × (Fin c → Bool)) =>
      ((s.card : ℚ) / (2 : ℚ) ^ (n + c))) ?_
  exact Finset.filter_congr fun w _ => Iff.rfl
private theorem succ_card_le (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (invert : ℕ × List Bool × List Bool → List Bool)
    (hfit : 4 * lamOf (k + m) ≤ k + m) (hu : m = 4 * lamOf (k + m)) :
    (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        fGKval parseGK sample (invert ((List.ofFn w.1).length,
          fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
        = fGKval parseGK sample (List.ofFn w.1))).card
      ≤ (Finset.univ.filter (mSucc sample invert k m c)).card
        + (Finset.univ.filter (lUnit k m c sample)).card
        + (Finset.univ.filter (lFail k m c sample good (lamOf (k + m)))).card := by
  classical
  have hsub : ∀ w : (Fin (k + m) → Bool) × (Fin c → Bool),
      (fGKval parseGK sample (invert ((List.ofFn w.1).length,
          fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
          = fGKval parseGK sample (List.ofFn w.1)) →
        mSucc sample invert k m c w ∨ lUnit k m c sample w
          ∨ lFail k m c sample good (lamOf (k + m)) w := by
    intro w hw
    by_cases hfa : lFail k m c sample good (lamOf (k + m)) w
    · exact Or.inr (Or.inr hfa)
    · have hgood : good (List.ofFn (splitL k m w.1))
          ∧ Semiprime (lKey k m c sample w) (lamOf (k + m)) := by
        by_cases hgc : good (List.ofFn (splitL k m w.1))
          ∧ Semiprime (lKey k m c sample w) (lamOf (k + m))
        · exact hgc
        · exact absurd (by simpa [lFail] using hgc) hfa
      by_cases hv : Nat.gcd (lV k m c w) (lKey k m c sample w) = 1
      · exact Or.inl (success_mSucc sample invert k m c hfit hu w hgood.2 hv hw)
      · exact Or.inr (Or.inl hv)
  have h1 : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        fGKval parseGK sample (invert ((List.ofFn w.1).length,
          fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
        = fGKval parseGK sample (List.ofFn w.1)))
      ⊆ (Finset.univ.filter (mSucc sample invert k m c))
        ∪ ((Finset.univ.filter (lUnit k m c sample))
          ∪ (Finset.univ.filter (lFail k m c sample good (lamOf (k + m))))) := by
    intro w hw
    have hw2 : fGKval parseGK sample (invert ((List.ofFn w.1).length,
        fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
        = fGKval parseGK sample (List.ofFn w.1) := (Finset.mem_filter.mp hw).2
    rcases hsub w hw2 with h | h | h
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  have h2 := Finset.card_union_le (Finset.univ.filter (mSucc sample invert k m c))
    ((Finset.univ.filter (lUnit k m c sample))
      ∪ (Finset.univ.filter (lFail k m c sample good (lamOf (k + m)))))
  have h3 := Finset.card_union_le (Finset.univ.filter (lUnit k m c sample))
    (Finset.univ.filter (lFail k m c sample good (lamOf (k + m))))
  have h4 := Finset.card_le_card h1
  omega
private theorem fail_mass_eq (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (lam : ℕ) :
    ((Finset.univ.filter (lFail k m c sample good lam)).card : ℚ)
        / (2 : ℚ) ^ ((k + m) + c)
      = ((Finset.univ.filter (fun s : Fin k → Bool =>
          ¬ (good (List.ofFn s) ∧ Semiprime (sample (List.ofFn s)) lam))).card : ℚ)
        / (2 : ℚ) ^ k := by
  classical
  have h1 : ((Finset.univ.filter (fun q : (Fin (k + m) → Bool) × (Fin c → Bool) =>
      (fun p : (Fin k → Bool) × (Fin (m + c) → Bool) =>
        ¬ (good (List.ofFn p.1) ∧ Semiprime (sample (List.ofFn p.1)) lam))
        (platEquiv k m c q))).card)
      = (Finset.univ.filter (lFail k m c sample good lam)).card :=
    congrArg Finset.card (Finset.filter_congr fun q _ => Iff.rfl)
  have h2 := card_filter_bij (platEquiv k m c)
    (fun p : (Fin k → Bool) × (Fin (m + c) → Bool) =>
      ¬ (good (List.ofFn p.1) ∧ Semiprime (sample (List.ofFn p.1)) lam))
  have hCard := card_filter_fst (A := (Fin k → Bool)) (B := (Fin (m + c) → Bool))
    (Q := fun s : Fin k → Bool =>
      ¬ (good (List.ofFn s) ∧ Semiprime (sample (List.ofFn s)) lam))
  have hP : (2 : ℚ) ^ ((k + m) + c) = (2 : ℚ) ^ k * (2 : ℚ) ^ (m + c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [← h1, ← h2, hCard, Nat.cast_mul, hP]
  push_cast
  field_simp
  rw [show Fintype.card ((Fin (m + c) → Bool)) = 2 ^ (m + c) from by
      simp [Fintype.card_fun, card_pi_bool]]
  push_cast
  ring
private theorem unit_card_le (k m c : ℕ) (sample : List Bool → ℕ) (good : List Bool → Bool)
    (lam : ℕ) (hu : m = 4 * lam) :
    (Finset.univ.filter (lUnit k m c sample)).card
      ≤ (4 * 2 ^ (3 * lam) + 2) * 2 ^ (k + c)
        + (Finset.univ.filter (lFail k m c sample good lam)).card := by
  classical
  have hsub : (Finset.univ.filter (lUnit k m c sample))
      ⊆ (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lUnit k m c sample w ∧ ¬ lFail k m c sample good lam w))
        ∪ (Finset.univ.filter (lFail k m c sample good lam)) := by
    intro w hw
    have hw2 : lUnit k m c sample w := (Finset.mem_filter.mp hw).2
    by_cases hfa : lFail k m c sample good lam w
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hw2, hfa⟩⟩))
  have hU : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lUnit k m c sample w ∧ ¬ lFail k m c sample good lam w)).card
      ≤ (4 * 2 ^ (3 * lam) + 2) * 2 ^ (k + c) := by
    have hpart := fiber_partition_sum k m c
      (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lUnit k m c sample w ∧ ¬ lFail k m c sample good lam w)
    have hfb : ∀ z : (Fin k → Bool) × (Fin c → Bool),
        (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w
            ∧ ¬ lFail k m c sample good lam w)).card ≤ 4 * 2 ^ (3 * lam) + 2 := by
      intro z
      rcases Finset.eq_empty_or_nonempty (Finset.univ.filter
        (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w
            ∧ ¬ lFail k m c sample good lam w)) with h0 | hne
      · rw [h0]; simp
      · obtain ⟨w0, hw0⟩ := hne
        have hw0f := Finset.mem_filter.mp hw0
        have hz0 : lphi k m c w0 = z := hw0f.2.1
        have hnF : ¬ lFail k m c sample good lam w0 := hw0f.2.2.2
        have hgood : good (List.ofFn (splitL k m w0.1))
            ∧ Semiprime (lKey k m c sample w0) lam := by
          by_cases hgc : good (List.ofFn (splitL k m w0.1))
            ∧ Semiprime (lKey k m c sample w0) lam
          · exact hgc
          · exact absurd (by simpa [lFail] using hgc) hnF
        have hEq : (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ lUnit k m c sample w
              ∧ ¬ lFail k m c sample good lam w))
            = (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ Nat.gcd (lV k m c w) (lKey k m c sample w0) ≠ 1)) := by
          refine Finset.filter_congr fun w _ => ?_
          by_cases hw : lphi k m c w = z
          · have hkey : lKey k m c sample w = lKey k m c sample w0 := by
              have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hw
              have h2 : splitL k m w0.1 = z.1 := congrArg Prod.fst hz0
              rw [lKey, lKey, h1, h2]
            have hnFw : ¬ lFail k m c sample good lam w := by
              have h1 : splitL k m w.1 = z.1 := congrArg Prod.fst hw
              have h2 : splitL k m w0.1 = z.1 := congrArg Prod.fst hz0
              rw [lKey] at hgood
              rw [h2] at hgood
              refine fun hc => hc ⟨by rw [h1]; exact hgood.1, ?_⟩
              rw [lKey, h1]
              exact hgood.2
            simp only [lUnit, hkey, and_true]
            simp [hnFw]
          · simp [hw]
        rw [hEq]
        have hsc := slice_card k m c z (fun v => Nat.gcd v (lKey k m c sample w0) ≠ 1)
        rw [hsc]
        have h2m : 2 ^ m = 2 ^ (4 * lam) := by rw [hu]
        rw [h2m]
        exact unit_loss hgood.2
    have hsum : ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
        (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
          lphi k m c w = z ∧ lUnit k m c sample w
            ∧ ¬ lFail k m c sample good lam w)).card
        ≤ (4 * 2 ^ (3 * lam) + 2) * 2 ^ (k + c) := by
      have h1 := Finset.sum_le_sum
        (s := (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))))
        (f := fun z : (Fin k → Bool) × (Fin c → Bool) =>
          (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lphi k m c w = z ∧ lUnit k m c sample w
              ∧ ¬ lFail k m c sample good lam w)).card)
        (g := fun _ : (Fin k → Bool) × (Fin c → Bool) => 4 * 2 ^ (3 * lam) + 2)
        (fun z _ => hfb z)
      have h2 : ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
          (4 * 2 ^ (3 * lam) + 2) = (4 * 2 ^ (3 * lam) + 2) * 2 ^ (k + c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_pi_bool, card_pi_bool]
        simp [Nat.pow_add]
        ring
      rw [h2] at h1
      exact h1
    calc (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
            lUnit k m c sample w ∧ ¬ lFail k m c sample good lam w)).card
          = ∑ z ∈ (Finset.univ : Finset ((Fin k → Bool) × (Fin c → Bool))),
              (Finset.univ.filter (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
                lphi k m c w = z ∧ lUnit k m c sample w
                  ∧ ¬ lFail k m c sample good lam w)).card := hpart.symm
        _ ≤ (4 * 2 ^ (3 * lam) + 2) * 2 ^ (k + c) := hsum
  have hu2 := Finset.card_union_le (Finset.univ.filter
      (fun w : (Fin (k + m) → Bool) × (Fin c → Bool) =>
        lUnit k m c sample w ∧ ¬ lFail k m c sample good lam w))
    (Finset.univ.filter (lFail k m c sample good lam))
  have hu3 := Finset.card_le_card hsub
  omega
private theorem ofFn_fin_cast {M N : ℕ} (h : M = N) (u : Fin M → Bool) :
    List.ofFn (fun i : Fin N => u (Fin.cast h.symm i)) = List.ofFn u :=
  (List.ofFn_congr h u).symm
end AsmC
namespace AsmZ
open Classical
private theorem harvest_raw {N lam : ℕ} (hsp : Semiprime N lam) (g : ℕ → ℕ) :
  (2 : ℚ) * 2 ^ (2 * lam) * ((Finset.range (2 ^ (4 * lam))).filter
   (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card ≥
   ((2 ^ (2 * lam : ℕ) : ℚ) - 1) *
    ((((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v)).card : ℚ) -
     (((Finset.range (2 ^ (4 * lam))).filter
      (fun v => Nat.gcd v N ≠ 1)).card : ℚ)) := by
 have hW : (0 : ℚ) < (2 : ℚ) ^ (4 * lam) := by positivity
 have hmain := harvest_main hsp g
 have hE : ((Finset.range (2 ^ (4 * lam))).filter
   (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card
   = ((SuccSet N g (2 ^ (4 * lam))) \ (BadSet N g (2 ^ (4 * lam)))).card := by
  have hsd : (Finset.range (2 ^ (4 * lam))).filter
    (fun v => InvSucc N g v ∧ ¬ InvBad N g v)
    = (Finset.range (2 ^ (4 * lam))).filter (InvSucc N g) \
     (Finset.range (2 ^ (4 * lam))).filter (InvBad N g) := by
   ext v
   simp only [Finset.mem_filter, Finset.mem_sdiff]
   tauto
  rw [hsd]
  rfl
 have hS : ((Finset.range (2 ^ (4 * lam))).filter
   (fun v => InvSucc N g v)).card
   = (SuccSet N g (2 ^ (4 * lam))).card := rfl
 rw [hE.symm] at hmain
 rw [hS.symm] at hmain
 have hstep1 : (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
   * ((((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v)).card : ℚ)
    - (((Finset.range (2 ^ (4 * lam))).filter
     (fun v => Nat.gcd v N ≠ 1)).card : ℚ))
   / (2 ^ (4 * lam) : ℚ) * (2 ^ (4 * lam) : ℚ)
   ≤ ((((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card : ℚ)
    / (2 ^ (4 * lam) : ℚ)) * (2 ^ (4 * lam) : ℚ) :=
  mul_le_mul_of_nonneg_right hmain hW.le
 have hstep2 : (((Finset.range (2 ^ (4 * lam))).filter
   (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card : ℚ)
   / (2 ^ (4 * lam) : ℚ) * (2 ^ (4 * lam) : ℚ)
   = ((Finset.range (2 ^ (4 * lam))).filter
    (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card :=
  div_mul_cancel₀ _ (ne_of_gt hW)
 have hstep3 : (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
   * ((((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v)).card : ℚ)
    - (((Finset.range (2 ^ (4 * lam))).filter
     (fun v => Nat.gcd v N ≠ 1)).card : ℚ))
   / (2 ^ (4 * lam) : ℚ) * (2 ^ (4 * lam) : ℚ)
   = (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
    * ((((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v)).card : ℚ)
     - (((Finset.range (2 ^ (4 * lam))).filter
      (fun v => Nat.gcd v N ≠ 1)).card : ℚ)) := by
  exact div_mul_cancel₀ _ (ne_of_gt hW)
 have hstep4 : (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
   * ((((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v)).card : ℚ)
    - (((Finset.range (2 ^ (4 * lam))).filter
     (fun v => Nat.gcd v N ≠ 1)).card : ℚ))
   ≤ ((Finset.range (2 ^ (4 * lam))).filter
    (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card := by
  linarith
 rw [show (2 : ℚ) * (2 : ℚ) ^ (2 * lam) = (2 : ℚ) ^ (2 * lam + 1) from by
  rw [pow_succ]; ring]
 calc (2 : ℚ) ^ (2 * lam + 1) * ((Finset.range (2 ^ (4 * lam))).filter
     (fun v => InvSucc N g v ∧ ¬ InvBad N g v)).card
   ≥ (2 : ℚ) ^ (2 * lam + 1) * ((1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1))
    * ((((Finset.range (2 ^ (4 * lam))).filter (fun v => InvSucc N g v)).card : ℚ)
     - ((Finset.range (2 ^ (4 * lam))).filter (fun v => Nat.gcd v N ≠ 1)).card : ℚ)) :=
    mul_le_mul_of_nonneg_left hstep4 (by positivity)
   _ = ((2 ^ (2 * lam : ℕ) : ℚ) - 1) * (((((Finset.range (2 ^ (4 * lam))).filter
      (fun v => InvSucc N g v)).card : ℚ)
      - ((Finset.range (2 ^ (4 * lam))).filter (fun v => Nat.gcd v N ≠ 1)).card : ℚ)) := by
    rw [show (2 ^ (2 * lam : ℕ) : ℚ) - 1
     = (2 : ℚ) ^ (2 * lam + 1) * (1 / 2 - 1 / (2 : ℚ) ^ (2 * lam + 1)) from by
     rw [show (2 : ℚ) ^ (2 * lam + 1) = 2 * (2 : ℚ) ^ (2 * lam) from by
      rw [pow_succ]; ring]
     push_cast
     field_simp]
    ring
private theorem qcore (t P S U F E D A c : ℚ) (k₀ : ℕ)
  (hP : 0 < P) (ht : 0 < t) (h16 : (16 : ℚ) ≤ t)
  (hsucc : 1 / t ^ k₀ ≤ D / P) (hDle : D ≤ S + U + F)
  (hUle : U / P ≤ A + F / P) (hA : A < 1 / t ^ (k₀ + 3))
  (hF : F / P < 1 / t ^ (k₀ + 3))
  (hE : c * ((S - U - F) / P) ≤ E / P) (hc : (3 / 8 : ℚ) ≤ c) :
  (1 : ℚ) / t ^ (k₀ + 3) ≤ E / P - F / P := by
 have htk : (0 : ℚ) < t ^ k₀ := pow_pos ht k₀
 have ht2 : (0 : ℚ) < t ^ 2 := pow_pos ht 2
 have ht3 : (0 : ℚ) < t ^ 3 := pow_pos ht 3
 have h4096 : (4096 : ℚ) ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h16 3
 have h256 : (256 : ℚ) ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) h16 2
 have hp3 : t ^ (k₀ + 3) = t ^ k₀ * t ^ 3 := by
  rw [pow_succ, pow_succ, pow_succ]; ring
 rw [hp3] at hA hF
 have hsplit : (S - U - F) / P = S / P - U / P - F / P := by ring
 have hDm : D / P ≤ S / P + U / P + F / P := by
  have e : S / P + U / P + F / P = (S + U + F) / P := by ring
  rw [e, div_le_div_iff₀ hP hP]
  exact mul_le_mul_of_nonneg_right hDle hP.le
 have hq : 1 / t ^ k₀ - 6 * (1 / (t ^ k₀ * t ^ 3)) < (S - U - F) / P := by
  rw [hsplit]; linarith
 have h6 : 6 * (1 / (t ^ k₀ * t ^ 3)) ≤ 1 / 16 * (1 / t ^ k₀) := by
  have e : (1 : ℚ) / (t ^ k₀ * t ^ 3) = (1 / t ^ k₀) * (1 / t ^ 3) := by ring
  have h1 : (6 : ℚ) * (1 / t ^ 3) ≤ 1 / 16 := by
   rw [show (6 : ℚ) * (1 / t ^ 3) = 6 / t ^ 3 from by ring,
    div_le_div_iff₀ ht3 (by norm_num : (0 : ℚ) < 16)]
   linarith
  rw [e]
  calc (6 : ℚ) * ((1 / t ^ k₀) * (1 / t ^ 3))
    = (6 * (1 / t ^ 3)) * (1 / t ^ k₀) := by ring
    _ ≤ (1 / 16) * (1 / t ^ k₀) :=
     mul_le_mul_of_nonneg_right h1 (one_div_pos.mpr htk).le
 have hq15 : (15 / 16 : ℚ) * (1 / t ^ k₀) < (S - U - F) / P := by
  linarith
 have h45 : (3 / 8 : ℚ) * ((15 / 16 : ℚ) * (1 / t ^ k₀))
   = (45 / 128 : ℚ) * (1 / t ^ k₀) := by ring
 have hc0 : (0 : ℚ) < c := by linarith
 have hEpos : (0 : ℚ) < (15 / 16 : ℚ) * (1 / t ^ k₀) :=
  mul_pos (by norm_num) (one_div_pos.mpr htk)
 have h1' : (3 / 8 : ℚ) * ((15 / 16 : ℚ) * (1 / t ^ k₀))
   ≤ c * ((15 / 16 : ℚ) * (1 / t ^ k₀)) :=
  mul_le_mul_of_nonneg_right hc hEpos.le
 have h2' : c * ((15 / 16 : ℚ) * (1 / t ^ k₀))
   < c * ((S - U - F) / P) :=
  mul_lt_mul_of_pos_left hq15 hc0
 have hq' : (3 / 8 : ℚ) * ((15 / 16 : ℚ) * (1 / t ^ k₀)) < E / P := by
  linarith
 have hfin : 1 / (t ^ k₀ * t ^ 2) ≤ (45 / 128 : ℚ) * (1 / t ^ k₀) := by
  have e : (1 : ℚ) / (t ^ k₀ * t ^ 2) = (1 / t ^ k₀) * (1 / t ^ 2) := by ring
  have h1 : (1 : ℚ) / t ^ 2 ≤ 45 / 128 := by
   rw [div_le_div_iff₀ ht2 (by norm_num : (0 : ℚ) < 128)]
   linarith
  rw [e]
  calc (1 : ℚ) / t ^ k₀ * (1 / t ^ 2)
    ≤ (1 / t ^ k₀) * (45 / 128) :=
     mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr htk).le
    _ = (45 / 128 : ℚ) * (1 / t ^ k₀) := by ring
 have hE2 : 1 / (t ^ k₀ * t ^ 2) ≤ E / P := by linarith
 have h2t : (2 : ℚ) ≤ t := by linarith
 have hX3 : (0 : ℚ) < 1 / (t ^ k₀ * t ^ 3) := by positivity
 have hlast : (2 : ℚ) * (1 / (t ^ k₀ * t ^ 3)) ≤ 1 / (t ^ k₀ * t ^ 2) := by
  have e : (1 : ℚ) / (t ^ k₀ * t ^ 2) = (1 / (t ^ k₀ * t ^ 3)) * t := by
   field_simp
  rw [e]
  have hkey : (2 : ℚ) * (1 / (t ^ k₀ * t ^ 3))
    ≤ t * (1 / (t ^ k₀ * t ^ 3)) :=
   mul_le_mul_of_nonneg_right h2t hX3.le
  have hkey2 : 1 / (t ^ k₀ * t ^ 3) * t = t * (1 / (t ^ k₀ * t ^ 3)) := by ring
  have hkey3 : (2 : ℚ) * (1 / (t ^ k₀ * t ^ 3))
    = 1 / (t ^ k₀ * t ^ 3) * 2 := by ring
  linarith [hkey, hkey2, hkey3]
 have hfin2 : (1 : ℚ) / (t ^ k₀ * t ^ 3) ≤ E / P - F / P := by
  linarith
 rw [hp3]
 exact hfin2
end AsmZ
open Classical
def H1 : Prop :=
 ∀ (sample : List Bool → ℕ), SamplerMachine sample →
  ∀ (factor : List Bool × (List Bool × List Bool) → List Bool) (coins : Polynomial ℕ),
   Nonempty (Turing.TM2ComputableInPolyTime
     (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
     (id : List Bool → List Bool) factor) →
    ∀ k : ℕ, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
     ((Finset.univ.filter (fun s : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
       let x := List.ofFn s.1
       let N := sample (parseGK x).1
       let m := (factor (x, (benc N, List.ofFn s.2))).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0
       1 < m ∧ N % m = 0 ∧ m < N)).card : ℚ)
      / (2 : ℚ) ^ (n + coins.eval n) < 1 / (n : ℚ) ^ k
def H2 : Prop :=
 ∃ (sample : List Bool → ℕ) (good : List Bool → Bool), SamplerMachine sample ∧
  ∀ k : ℕ, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
   ((Finset.univ.filter (fun s : Fin (n - 4 * lamOf n) → Bool =>
     ¬ (good (List.ofFn s)
      ∧ Semiprime (sample (List.ofFn s)) (lamOf n)))).card : ℚ)
    / (2 : ℚ) ^ (n - 4 * lamOf n) < 1 / (n : ℚ) ^ k
open AsmA AsmB1 AsmB2 AsmB3 AsmC
open Classical in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_wpc_one_way_functions.main := by
 intro h1 h2
 obtain ⟨sample, good, hsamp, hgood⟩ := h2
 refine ⟨fGKval parseGK sample, fGK_tm2_parseGK sample hsamp, ?_⟩
 intro invert coins hinv k
 by_contra hcon
 have hfull : ¬ ∀ k' : ℕ, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
   inversionProbability (fGKval parseGK sample) invert n (coins.eval n)
    < 1 / (n : ℚ) ^ k' := by
  intro hc
  exact hcon (hc k)
 obtain ⟨k₀, hk₀⟩ := contraposition_all
  (fun n => inversionProbability (fGKval parseGK sample) invert n (coins.eval n)) hfull
 have hmach : Nonempty (Turing.TM2ComputableInPolyTime
   (bitEncode : List Bool × (List Bool × List Bool) → List Bool)
   (id : List Bool → List Bool) (asmFac invert)) := asmFac_poly invert hinv
 obtain ⟨N₁, hN₁pos, hN₁⟩ := h1 sample hsamp (asmFac invert) coins hmach (k₀ + 3)
 obtain ⟨N₂, hN₂pos, hN₂⟩ := unit_loss_negl lamOf lamOf_stop lamOf_dyad (k₀ + 3)
 obtain ⟨N₃, hN₃pos, hN₃⟩ := hgood (k₀ + 3)
 obtain ⟨n, hn, hsucc⟩ := hk₀ k₀ (Nat.le_refl k₀) (max (max (max N₁ N₂) N₃) 16)
 have hn16 : 16 ≤ n := by omega
 have hfit : 4 * lamOf n ≤ n := lamOf_seedFit n hn16
 obtain ⟨kk, mm, hkm, hmm⟩ : ∃ kk mm : ℕ, kk + mm = n ∧ mm = 4 * lamOf n :=
  ⟨n - 4 * lamOf n, 4 * lamOf n, by omega, rfl⟩
 have hIE := invProb_eq (fGKval parseGK sample) invert n (coins.eval n)
 rw [hIE] at hsucc
 rw [hkm.symm] at hsucc
 rw [show coins.eval (kk + mm) = coins.eval n from by rw [hkm]] at hsucc
 have hfit' : 4 * lamOf (kk + mm) ≤ kk + mm := by rw [hkm]; exact hfit
 have hlam1 : 1 ≤ lamOf n := by
  rw [lamOf_eq_iterate]
  exact iterate_lamDbl_ge n _
 have hmmX : mm = 4 * lamOf (kk + mm) := by rw [hkm]; exact hmm
 have hlam1' : 1 ≤ lamOf (kk + mm) := by rw [hkm]; exact hlam1
 have hsucc2 := succ_card_le kk mm (coins.eval n) sample good invert hfit' hmmX
 have hunit := unit_card_le kk mm (coins.eval n) sample good (lamOf (kk + mm)) hmmX
 have hfailE := fail_mass_eq kk mm (coins.eval n) sample good (lamOf (kk + mm))
 set P := (2 : ℚ) ^ ((kk + mm) + coins.eval n) with hPd
 set Sset := Finset.univ.filter (mSucc sample invert kk mm (coins.eval n)) with hSd
 set Uset := Finset.univ.filter (lUnit kk mm (coins.eval n) sample) with hUd
 set Fset := Finset.univ.filter
  (lFail kk mm (coins.eval n) sample good (lamOf (kk + mm))) with hFd
 set Eset := Finset.univ.filter (mEvh sample invert kk mm (coins.eval n)) with hEd
 set E1set := Finset.univ.filter (fun w : (Fin (kk + mm) → Bool) ×
  (Fin (coins.eval n) → Bool) =>
  mEvh sample invert kk mm (coins.eval n) w ∧
   ¬ lFail kk mm (coins.eval n) sample good (lamOf (kk + mm)) w) with hE1d
 set Mset := Finset.univ.filter (fun s : (Fin (kk + mm) → Bool) ×
  (Fin (coins.eval n) → Bool) =>
  let x := List.ofFn s.1
  let N := sample (parseGK x).1
  let m := (asmFac invert (x, (benc N, List.ofFn s.2))).foldl
   (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0
  1 < m ∧ N % m = 0 ∧ m < N) with hMd
 set Dset := Finset.univ.filter (fun w : (Fin (kk + mm) → Bool) ×
  (Fin (coins.eval n) → Bool) =>
  fGKval parseGK sample (invert ((List.ofFn w.1).length,
   fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
  = fGKval parseGK sample (List.ofFn w.1)) with hDd
 set Ac := (((4 * 2 ^ (3 * lamOf (kk + mm)) + 2 : ℕ)
  * 2 ^ (kk + coins.eval n) : ℕ) : ℚ) / P with hAd
 have hP : (0 : ℚ) < P := by rw [hPd]; positivity
 have hkm16 : 16 ≤ kk + mm := by omega
 have hkm0 : (0 : ℚ) < ((kk + mm : ℕ) : ℚ) := by
  have h1 : 0 < kk + mm := by omega
  exact_mod_cast h1
 have hkm16Q : (16 : ℚ) ≤ ((kk + mm : ℕ) : ℚ) := by exact_mod_cast hkm16
 have hM1 := hN₁ n (by omega)
 rw [hkm.symm] at hM1
 rw [show coins.eval (kk + mm) = coins.eval n from by rw [hkm]] at hM1
 rw [← hMd, ← hPd] at hM1
 have hH : ∀ (N : ℕ) (gc : ℕ → ℕ), Semiprime N (lamOf (kk + mm)) →
   2 * 2 ^ (2 * lamOf (kk + mm)) * ((Finset.range (2 ^ mm)).filter
    (fun v => InvSucc N gc v ∧ ¬ InvBad N gc v)).card ≥
    (2 ^ (2 * lamOf (kk + mm) : ℕ) - 1) *
     (((Finset.range (2 ^ mm)).filter (fun v => InvSucc N gc v)).card -
      ((Finset.range (2 ^ mm)).filter
       (fun v => Nat.gcd v N ≠ 1)).card) := by
  intro N gc hsp
  rw [congrArg (fun x : ℕ => 2 ^ x) hmmX]
  exact harvest_main_nat gc (AsmZ.harvest_raw hsp gc)
 have hlift := machine_lift kk mm (coins.eval n) sample good invert
  (lamOf (kk + mm)) hH
 rw [← hEd, ← hSd, ← hUd, ← hFd, ← hPd] at hlift
 have hDeq : (Finset.univ.filter (fun w : (Fin (kk + mm) → Bool) ×
    (Fin (coins.eval n) → Bool) =>
    fGKval parseGK sample (invert (kk + mm,
     fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
    = fGKval parseGK sample (List.ofFn w.1))).card
   = (Finset.univ.filter (fun w : (Fin (kk + mm) → Bool) ×
     (Fin (coins.eval n) → Bool) =>
     fGKval parseGK sample (invert ((List.ofFn w.1).length,
      fGKval parseGK sample (List.ofFn w.1), List.ofFn w.2))
     = fGKval parseGK sample (List.ofFn w.1))).card := by
  refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
  have hlen : (List.ofFn w.1).length = kk + mm := by simp
  rw [hlen]
 have hsucc' : 1 / ((kk + mm : ℕ) : ℚ) ^ k₀ ≤ (Dset.card : ℚ) / P := by
  rw [hDd, hDeq.symm]
  exact hsucc
 have hDle : (Dset.card : ℚ) ≤ (Sset.card : ℚ) + (Uset.card : ℚ)
   + (Fset.card : ℚ) := by
  rw [hDd, hSd, hUd, hFd]
  exact_mod_cast hsucc2
 have hUle : (Uset.card : ℚ) / P ≤ Ac + (Fset.card : ℚ) / P := by
  have hcast : (Uset.card : ℚ) ≤ (((4 * 2 ^ (3 * lamOf (kk + mm)) + 2 : ℕ)
    * 2 ^ (kk + coins.eval n) : ℕ) : ℚ) + (Fset.card : ℚ) := by
   rw [hUd, hFd]
   exact_mod_cast hunit
  rw [hAd, ← add_div]
  rw [div_le_div_iff₀ hP hP]
  exact mul_le_mul_of_nonneg_right hcast hP.le
 have hA : Ac < 1 / ((kk + mm : ℕ) : ℚ) ^ (k₀ + 3) := by
  rw [hAd]
  rw [show (((4 * 2 ^ (3 * lamOf (kk + mm)) + 2 : ℕ)
    * 2 ^ (kk + coins.eval n) : ℕ) : ℚ) / P
    = ((4 * 2 ^ (3 * lamOf (kk + mm)) + 2 : ℚ)) / (2 : ℚ) ^ mm from by
   have h1 : P = (2 : ℚ) ^ (kk + coins.eval n) * (2 : ℚ) ^ mm := by
    rw [hPd, ← pow_add]; congr 1; omega
   have h2 : (0 : ℚ) < (2 : ℚ) ^ mm := by positivity
   have hprod : (0 : ℚ) < (2 : ℚ) ^ (kk + coins.eval n) * (2 : ℚ) ^ mm := by
    rw [← h1]; exact hP
   rw [h1, div_eq_div_iff (ne_of_gt hprod) (ne_of_gt h2)]
   rw [show (((4 * 2 ^ (3 * lamOf (kk + mm)) + 2 : ℕ)
     * 2 ^ (kk + coins.eval n) : ℕ) : ℚ)
     = ((4 * 2 ^ (3 * lamOf (kk + mm)) + 2 : ℚ))
       * (2 : ℚ) ^ (kk + coins.eval n) from by
    push_cast; ring]
   ring]
  have hN2n := hN₂ n (by omega)
  rw [hkm.symm, hmmX.symm] at hN2n
  exact hN2n
 have hF : (Fset.card : ℚ) / P < 1 / ((kk + mm : ℕ) : ℚ) ^ (k₀ + 3) := by
  have hN3n := hN₃ n (by omega)
  rw [hkm.symm, hmmX.symm, Nat.add_sub_cancel_right] at hN3n
  rw [hFd, hfailE]
  exact hN3n
 have hlamQ : (3 / 8 : ℚ)
   ≤ 1 / 2 - 1 / (2 : ℚ) ^ (2 * lamOf (kk + mm) + 1) := by
  have h1 : (3 : ℕ) ≤ 2 * lamOf (kk + mm) + 1 := by omega
  have h2 : (2 : ℕ) ^ 3 ≤ 2 ^ (2 * lamOf (kk + mm) + 1) :=
   Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) h1
  have h4 : (8 : ℚ) ≤ (2 : ℚ) ^ (2 * lamOf (kk + mm) + 1) := by
   exact_mod_cast h2
  have h5 : (1 : ℚ) / (2 : ℚ) ^ (2 * lamOf (kk + mm) + 1) ≤ 1 / 8 :=
   one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 8) h4
  linarith
 have hE : (3 / 8 : ℚ) * (((Sset.card : ℚ) - (Uset.card : ℚ) - (Fset.card : ℚ)) / P) ≤ (Eset.card : ℚ) / P := by
  by_cases hQ : (0 : ℚ) ≤ ((Sset.card : ℚ) - (Uset.card : ℚ) - (Fset.card : ℚ)) / P
  case pos =>
   have h2 := hlift
   linarith [mul_le_mul_of_nonneg_right hlamQ hQ, h2]
  case neg =>
   push_neg at hQ
   have h38 : (0 : ℚ) ≤ 3 / 8 := by norm_num
   have h1 : (3 / 8 : ℚ) * (((Sset.card : ℚ) - (Uset.card : ℚ) - (Fset.card : ℚ)) / P) ≤ 0 := by
    nlinarith [hQ, h38]
   have h2 : (0 : ℚ) ≤ (Eset.card : ℚ) / P := div_nonneg (Nat.cast_nonneg _) hP.le
   linarith [h1, h2]
 have hsubE : E1set ⊆ Mset := by
  intro w hw
  rw [hE1d] at hw
  obtain ⟨hevh, hnF⟩ := (Finset.mem_filter.mp hw).2
  rw [hMd]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hgs : good (List.ofFn (splitL kk mm w.1))
   ∧ Semiprime (lKey kk mm (coins.eval n) sample w) (lamOf (kk + mm)) := by
   by_cases hgc : good (List.ofFn (splitL kk mm w.1))
    ∧ Semiprime (lKey kk mm (coins.eval n) sample w) (lamOf (kk + mm))
   · exact hgc
   · exact absurd (show lFail kk mm (coins.eval n) sample good (lamOf (kk + mm)) w from hgc) hnF
  have hpg := parseGK_ofFn kk mm (coins.eval n) hfit' hmmX w
  have hNw : sample (parseGK (List.ofFn w.1)).1
   = lKey kk mm (coins.eval n) sample w := by
   rw [hpg]; rfl
  have hmach := mEvh_machine sample invert kk mm (coins.eval n) hfit' hmmX w
   hgs.2 hevh
  rw [hNw.symm] at hmach
  exact hmach
 have hEU1 : Eset.card ≤ E1set.card + Fset.card := by
  have hsub : Eset ⊆ E1set ∪ Fset := by
   intro w hw
   rw [hEd] at hw
   rw [hE1d, hFd]
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
   by_cases hfa : lFail kk mm (coins.eval n) sample good (lamOf (kk + mm)) w
   · exact Or.inr hfa
   · exact Or.inl ⟨hw, hfa⟩
  have h1 := Finset.card_union_le E1set Fset
  have h2 := Finset.card_le_card hsub
  omega
 have hMachE : (Mset.card : ℚ) / P
   ≥ (Eset.card : ℚ) / P - (Fset.card : ℚ) / P := by
  have hc1 : (E1set.card : ℚ) ≥ (Eset.card : ℚ) - (Fset.card : ℚ) := by
   have h' : (Eset.card : ℚ) ≤ (E1set.card : ℚ) + (Fset.card : ℚ) := by
    exact_mod_cast hEU1
   linarith
  have hc2 : (Mset.card : ℚ) ≥ (E1set.card : ℚ) := by
   exact_mod_cast Finset.card_le_card hsubE
  have hc3 : (Mset.card : ℚ) ≥ (Eset.card : ℚ) - (Fset.card : ℚ) := by
   linarith
  have e : (Eset.card : ℚ) / P - (Fset.card : ℚ) / P
   = ((Eset.card : ℚ) - (Fset.card : ℚ)) / P := (div_sub_div_same _ _ _)
  rw [e, ge_iff_le, div_le_div_iff₀ hP hP]
  exact mul_le_mul_of_nonneg_right hc3 hP.le
 have hqC := AsmZ.qcore ((kk + mm : ℕ) : ℚ) P
  (Sset.card : ℚ) (Uset.card : ℚ) (Fset.card : ℚ) (Eset.card : ℚ)
  (Dset.card : ℚ) Ac (3 / 8 : ℚ) k₀
  hP hkm0 hkm16Q hsucc' hDle hUle hA hF hE (le_refl _)
 linarith

end OMA.R_wpc_one_way_functions_R2

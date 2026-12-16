-- Credit: @GusEllerm
import OMAReductions.R_wpc_berman_hartmanis_conjecture_R2

namespace OMA.P_wpc_berman_hartmanis_conjecture_R2_H2

open Computability Turing OMA.S_wpc_berman_hartmanis_conjecture
open OMA.R_wpc_berman_hartmanis_conjecture_R2

/-! ### Part 1: Pure mathematical back-and-forth bijection (Myhill / Berman–Hartmanis) -/

private def chainEndFuel (f gf h gh : Bits → Bits) : ℕ → Bool → Bits → Bool
  | 0, side, _ => side
  | n + 1, false, u =>
    if h (gh u) = u then chainEndFuel f gf h gh n true (gh u) else false
  | n + 1, true, u =>
    if f (gf u) = u then chainEndFuel f gf h gh n false (gf u) else true

private lemma chainEndFuel_indep {f gf h gh : Bits → Bits}
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length) :
    ∀ (n m : ℕ) (side : Bool) (u : Bits),
      u.length ≤ n → u.length ≤ m →
      chainEndFuel f gf h gh n side u = chainEndFuel f gf h gh m side u := by
  intro n
  induction n with
  | zero =>
    intro m side u hun _
    have hu0 : u.length = 0 := by omega
    have hnf : f (gf u) ≠ u := by
      intro heq; have := hflen (gf u); rw [heq] at this; omega
    have hnh : h (gh u) ≠ u := by
      intro heq; have := hhlen (gh u); rw [heq] at this; omega
    cases m with
    | zero => rfl
    | succ m => cases side <;> simp [chainEndFuel, hnf, hnh]
  | succ n ih =>
    intro m side u hun hum
    cases m with
    | zero =>
      have hu0 : u.length = 0 := by omega
      have hnf : f (gf u) ≠ u := by
        intro heq; have := hflen (gf u); rw [heq] at this; omega
      have hnh : h (gh u) ≠ u := by
        intro heq; have := hhlen (gh u); rw [heq] at this; omega
      cases side <;> simp [chainEndFuel, hnf, hnh]
    | succ m =>
      cases side with
      | false =>
        simp only [chainEndFuel]
        split_ifs with hh
        · have hlt : (gh u).length < u.length := by
            have := hhlen (gh u); rwa [hh] at this
          exact ih m true (gh u) (by omega) (by omega)
        · rfl
      | true =>
        simp only [chainEndFuel]
        split_ifs with hf
        · have hlt : (gf u).length < u.length := by
            have := hflen (gf u); rwa [hf] at this
          exact ih m false (gf u) (by omega) (by omega)
        · rfl

private def endSideA (f gf h gh : Bits → Bits) (x : Bits) : Bool :=
  chainEndFuel f gf h gh x.length false x

private def endSideB (f gf h gh : Bits → Bits) (y : Bits) : Bool :=
  chainEndFuel f gf h gh y.length true y

private def eFun (f gf h gh : Bits → Bits) (x : Bits) : Bits :=
  if endSideA f gf h gh x = false then f x else gh x

private def eInv (f gf h gh : Bits → Bits) (y : Bits) : Bits :=
  if endSideB f gf h gh y = false then gf y else h y

private lemma endSideB_f {f gf h gh : Bits → Bits}
    (hgf : ∀ x, gf (f x) = x)
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length)
    (x : Bits) :
    endSideB f gf h gh (f x) = endSideA f gf h gh x := by
  unfold endSideB endSideA
  have hpos : 0 < (f x).length := by have := hflen x; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f x).length ≠ 0)
  rw [hm]
  simp only [chainEndFuel, hgf x, ↓reduceIte]
  have hle : x.length ≤ m := by have := hflen x; omega
  exact chainEndFuel_indep hflen hhlen m x.length false x hle le_rfl

private lemma endSideA_h {f gf h gh : Bits → Bits}
    (hgh : ∀ y, gh (h y) = y)
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length)
    (y : Bits) :
    endSideA f gf h gh (h y) = endSideB f gf h gh y := by
  unfold endSideA endSideB
  have hpos : 0 < (h y).length := by have := hhlen y; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (h y).length ≠ 0)
  rw [hm]
  simp only [chainEndFuel, hgh y, ↓reduceIte]
  have hle : y.length ≤ m := by have := hhlen y; omega
  exact chainEndFuel_indep hflen hhlen m y.length true y hle le_rfl

private lemma h_gh_of_endSideA_true {f gf h gh : Bits → Bits}
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length)
    (x : Bits) (hx : endSideA f gf h gh x = true) :
    h (gh x) = x := by
  by_contra hne
  have h1 : endSideA f gf h gh x = chainEndFuel f gf h gh (x.length + 1) false x :=
    chainEndFuel_indep hflen hhlen x.length (x.length + 1) false x le_rfl (by omega)
  simp only [chainEndFuel, hne, ↓reduceIte] at h1
  rw [hx] at h1
  exact Bool.noConfusion h1

private lemma f_gf_of_endSideB_false {f gf h gh : Bits → Bits}
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length)
    (y : Bits) (hy : endSideB f gf h gh y = false) :
    f (gf y) = y := by
  by_contra hne
  have h1 : endSideB f gf h gh y = chainEndFuel f gf h gh (y.length + 1) true y :=
    chainEndFuel_indep hflen hhlen y.length (y.length + 1) true y le_rfl (by omega)
  simp only [chainEndFuel, hne, ↓reduceIte] at h1
  rw [hy] at h1
  exact Bool.noConfusion h1

private lemma eInv_eFun {f gf h gh : Bits → Bits}
    (hgf : ∀ x, gf (f x) = x) (hgh : ∀ y, gh (h y) = y)
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length)
    (x : Bits) :
    eInv f gf h gh (eFun f gf h gh x) = x := by
  unfold eFun eInv
  cases hx : endSideA f gf h gh x
  · simp only [↓reduceIte, endSideB_f hgf hflen hhlen x, hx, hgf x]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hh : h (gh x) = x := h_gh_of_endSideA_true hflen hhlen x hx
    have hb : endSideB f gf h gh (gh x) = true := by
      rw [← endSideA_h hgh hflen hhlen (gh x), hh, hx]
    simp only [hb, Bool.true_eq_false, ↓reduceIte, hh]

private lemma eFun_eInv {f gf h gh : Bits → Bits}
    (hgf : ∀ x, gf (f x) = x) (hgh : ∀ y, gh (h y) = y)
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length)
    (y : Bits) :
    eFun f gf h gh (eInv f gf h gh y) = y := by
  unfold eFun eInv
  cases hy : endSideB f gf h gh y
  · simp only [↓reduceIte]
    have hf : f (gf y) = y := f_gf_of_endSideB_false hflen hhlen y hy
    have ha : endSideA f gf h gh (gf y) = false := by
      rw [← endSideB_f hgf hflen hhlen (gf y), hf, hy]
    simp only [ha, ↓reduceIte, hf]
  · simp only [Bool.true_eq_false, ↓reduceIte, endSideA_h hgh hflen hhlen y, hy, hgh y]

private lemma chainEndFuel_swap (f gf h gh : Bits → Bits) :
    ∀ (n : ℕ) (side : Bool) (u : Bits),
      chainEndFuel h gh f gf n side u = !(chainEndFuel f gf h gh n (!side) u) := by
  intro n
  induction n with
  | zero => intro side u; cases side <;> rfl
  | succ n ih =>
    intro side u
    cases side with
    | false => simp only [Bool.not_false, chainEndFuel]; split_ifs <;> simp [ih]
    | true => simp only [Bool.not_true, chainEndFuel]; split_ifs <;> simp [ih]

private lemma eInv_eq_eFun_swap (f gf h gh : Bits → Bits) (y : Bits) :
    eInv f gf h gh y = eFun h gh f gf y := by
  unfold eInv eFun endSideA endSideB
  rw [chainEndFuel_swap f gf h gh y.length false y]
  simp only [Bool.not_false]
  cases chainEndFuel f gf h gh y.length true y <;> rfl

/-! ### Part 2: Polynomial-time FinTM2 implementation of `eFun f gf h gh` -/

inductive HostK : Type
  | orig | curr | cand | chk | out | aux
  deriving DecidableEq

instance : Fintype HostK where
  elems := {.orig, .curr, .cand, .chk, .out, .aux}
  complete x := by cases x <;> decide

inductive HostL : Type
  | init1 | init2
  | clearDst | copyIn1 | copyIn2
  | copyOut1 | copyOut2
  | afterCall | cmpLoop | moveCand1 | moveCand2
  | cleanOrig | cleanCurr | cleanCand | cleanChk
  deriving DecidableEq

instance : Fintype HostL where
  elems := {.init1, .init2, .clearDst, .copyIn1, .copyIn2, .copyOut1, .copyOut2,
    .afterCall, .cmpLoop, .moveCand1, .moveCand2, .cleanOrig, .cleanCurr, .cleanCand, .cleanChk}
  complete x := by cases x <;> decide

noncomputable section Machine

private def siteSub : Fin 6 → Fin 4
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 3

private def siteSrc : Fin 6 → HostK
  | ⟨0, _⟩ => .curr
  | ⟨1, _⟩ => .cand
  | ⟨2, _⟩ => .curr
  | ⟨3, _⟩ => .cand
  | ⟨4, _⟩ => .orig
  | ⟨5, _⟩ => .orig

private def siteDst : Fin 6 → HostK
  | ⟨0, _⟩ => .cand
  | ⟨1, _⟩ => .chk
  | ⟨2, _⟩ => .cand
  | ⟨3, _⟩ => .chk
  | ⟨4, _⟩ => .out
  | ⟨5, _⟩ => .out

private lemma siteSrc_ne_aux (site : Fin 6) : siteSrc site ≠ .aux := by
  fin_cases site <;> decide

private lemma siteDst_ne_aux (site : Fin 6) : siteDst site ≠ .aux := by
  fin_cases site <;> decide

private lemma siteSrc_ne_dst (site : Fin 6) : siteSrc site ≠ siteDst site := by
  fin_cases site <;> decide

private def stmtMaxPush {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtMaxPush q + 1
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0
  | .load _ q => stmtMaxPush q

private def totalLen {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k : K, List (Γ k)) : ℕ :=
  ∑ k : K, (S k).length

private lemma totalLen_update {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k : K, List (Γ k)) (k : K) (v : List (Γ k)) :
    totalLen (Function.update S k v) + (S k).length = totalLen S + v.length := by
  unfold totalLen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun j => (S j).length) (Finset.mem_univ k)]
  simp only [Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase k, (Function.update S k v j).length =
      ∑ j ∈ Finset.univ.erase k, (S j).length := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    simp [Function.update, hne]
  rw [hrest]; omega

private lemma totalLen_stepAux_le {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k : K, List (Γ k)) :
    totalLen (TM2.stepAux q v S).stk ≤ totalLen S + stmtMaxPush q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := totalLen_update S k (f v :: S k)
    simp only [List.length_cons] at h2
    omega
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := totalLen_update S k (S k).tail
    have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
    omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPush]
    cases p v
    · have := ih₂ v S; simp only [cond_false]; omega
    · have := ih₁ v S; simp only [cond_true]; omega
  | goto l => simp [TM2.stepAux, stmtMaxPush]
  | halt => simp [TM2.stepAux, stmtMaxPush]
  | load f q ih => exact ih (f v) S

variable {funcs : Fin 4 → Bits → Bits}
  (Ms : ∀ i : Fin 4, TM2ComputableInPolyTime (id : Bits → Bits) (id : Bits → Bits) (funcs i))

private def subMaxPush (i : Fin 4) : ℕ :=
  letI : Fintype (Ms i).tm.Λ := (Ms i).tm.ΛFin
  Finset.univ.sup (fun l => stmtMaxPush ((Ms i).tm.m l))

private lemma totalLen_sub_iter (i : Fin 4) (t : ℕ) (c c' : (Ms i).tm.Cfg)
    (h : (flip Option.bind (Ms i).tm.step)^[t] (some c) = some c') :
    letI : Fintype (Ms i).tm.K := (Ms i).tm.kFin
    totalLen c'.stk ≤ totalLen c.stk + t * subMaxPush Ms i := by
  let : Fintype (Ms i).tm.K := (Ms i).tm.kFin
  let : Fintype (Ms i).tm.Λ := (Ms i).tm.ΛFin
  classical
  induction t generalizing c' with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hmid : (flip Option.bind (Ms i).tm.step)^[t] (some c) with
    | none => rw [hmid] at h; simp [flip, Option.bind] at h
    | some mid =>
      rw [hmid] at h
      have h1 := ih mid hmid
      rcases mid with ⟨l, v, S⟩
      dsimp only at h1
      cases l with
      | none => simp [flip, Option.bind, FinTM2.step, TM2.step] at h
      | some l =>
        simp only [flip, Option.bind, FinTM2.step, TM2.step] at h
        injection h with h'
        subst h'
        have h2 := totalLen_stepAux_le ((Ms i).tm.m l) v S
        have h3 : stmtMaxPush ((Ms i).tm.m l) ≤ subMaxPush Ms i :=
          Finset.le_sup (f := fun l => stmtMaxPush ((Ms i).tm.m l)) (Finset.mem_univ l)
        rw [Nat.add_mul, Nat.one_mul]
        omega

private lemma output_len_le (i : Fin 4) (w : Bits) :
    (funcs i w).length ≤ w.length + (Ms i).time.eval w.length * subMaxPush Ms i := by
  let : Fintype (Ms i).tm.K := (Ms i).tm.kFin
  classical
  have hM := (Ms i).outputsFun w
  unfold TM2OutputsInTime at hM
  simp only [Option.map_some] at hM
  obtain ⟨⟨steps, hsteps⟩, hle⟩ := hM
  have htot := totalLen_sub_iter Ms i steps
    (initList (Ms i).tm (w.map (Ms i).inputAlphabet.symm))
    (haltList (Ms i).tm ((funcs i w).map (Ms i).outputAlphabet.symm)) hsteps
  have hinit_tot : totalLen (initList (Ms i).tm (w.map (Ms i).inputAlphabet.symm)).stk = w.length := by
    unfold totalLen initList
    rw [Finset.sum_eq_single (Ms i).tm.k₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hhalt_tot : totalLen (haltList (Ms i).tm ((funcs i w).map (Ms i).outputAlphabet.symm)).stk =
      (funcs i w).length := by
    unfold totalLen haltList
    rw [Finset.sum_eq_single (Ms i).tm.k₁]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinit_tot, hhalt_tot] at htot
  have hmul : steps * subMaxPush Ms i ≤ (Ms i).time.eval w.length * subMaxPush Ms i :=
    Nat.mul_le_mul_right _ hle
  omega

private abbrev K' := (Σ i : Fin 4, (Ms i).tm.K) ⊕ HostK

private abbrev Γ' : K' Ms → Type
  | .inl ⟨i, k⟩ => (Ms i).tm.Γ k
  | .inr _ => Bool

private abbrev Λ' := (Σ i : Fin 4, (Ms i).tm.Λ) ⊕ HostL

private abbrev σ' := (∀ i : Fin 4, (Ms i).tm.σ) × Fin 6 × Option Bool × Option Bool

private def branchFin6 (g : Fin 6 → TM2.Stmt (Γ' Ms) (Λ' Ms) (σ' Ms)) :
    TM2.Stmt (Γ' Ms) (Λ' Ms) (σ' Ms) :=
  .branch (fun s => s.2.1 == 0) (g 0)
    (.branch (fun s => s.2.1 == 1) (g 1)
      (.branch (fun s => s.2.1 == 2) (g 2)
        (.branch (fun s => s.2.1 == 3) (g 3)
          (.branch (fun s => s.2.1 == 4) (g 4) (g 5)))))

private lemma stepAux_branchFin6 (g : Fin 6 → TM2.Stmt (Γ' Ms) (Λ' Ms) (σ' Ms))
    (s : σ' Ms) (S : ∀ k : K' Ms, List (Γ' Ms k)) :
    TM2.stepAux (branchFin6 Ms g) s S = TM2.stepAux (g s.2.1) s S := by
  rcases s with ⟨sub, site, t1, t2⟩
  fin_cases site <;> rfl

private def liftStmt (i : Fin 4) :
    TM2.Stmt (Ms i).tm.Γ (Ms i).tm.Λ (Ms i).tm.σ → TM2.Stmt (Γ' Ms) (Λ' Ms) (σ' Ms)
  | .push k f q => .push (.inl ⟨i, k⟩) (fun s => f (s.1 i)) (liftStmt i q)
  | .peek k f q =>
      .peek (.inl ⟨i, k⟩) (fun s v => (Function.update s.1 i (f (s.1 i) v), s.2)) (liftStmt i q)
  | .pop k f q =>
      .pop (.inl ⟨i, k⟩) (fun s v => (Function.update s.1 i (f (s.1 i) v), s.2)) (liftStmt i q)
  | .branch p q₁ q₂ => .branch (fun s => p (s.1 i)) (liftStmt i q₁) (liftStmt i q₂)
  | .goto l => .goto (fun s => .inl ⟨i, l (s.1 i)⟩)
  | .halt => .goto (fun _ => .inr .copyOut1)
  | .load f q => .load (fun s => (Function.update s.1 i (f (s.1 i)), s.2)) (liftStmt i q)

private def prog : Λ' Ms → TM2.Stmt (Γ' Ms) (Λ' Ms) (σ' Ms)
  | .inl ⟨i, l⟩ => liftStmt Ms i ((Ms i).tm.m l)
  | .inr .init1 =>
    .pop (.inr .orig) (fun s v => (s.1, s.2.1, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .init2)))
        (.push (.inr .aux) (fun s => s.2.2.1.getD false)
          (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .init1)))))
  | .inr .init2 =>
    .pop (.inr .aux) (fun s v => (s.1, s.2.1, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .clearDst)))
        (.push (.inr .orig) (fun s => s.2.2.1.getD false)
          (.push (.inr .curr) (fun s => s.2.2.1.getD false)
            (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .init2))))))
  | .inr .clearDst =>
    branchFin6 Ms fun site =>
      .pop (.inr (siteDst site)) (fun s v => (s.1, s.2.1, v, none))
        (.branch (fun s => s.2.2.1.isNone)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyIn1)))
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .clearDst))))
  | .inr .copyIn1 =>
    branchFin6 Ms fun site =>
      .pop (.inr (siteSrc site)) (fun s v => (s.1, s.2.1, v, none))
        (.branch (fun s => s.2.2.1.isNone)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyIn2)))
          (.push (.inr .aux) (fun s => s.2.2.1.getD false)
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyIn1)))))
  | .inr .copyIn2 =>
    branchFin6 Ms fun site =>
      let i := siteSub site
      .pop (.inr .aux) (fun s v => (s.1, s.2.1, v, none))
        (.branch (fun s => s.2.2.1.isNone)
          (.load (fun s => (s.1, s.2.1, none, none))
            (.goto (fun _ => .inl ⟨i, (Ms i).tm.main⟩)))
          (.push (.inr (siteSrc site)) (fun s => s.2.2.1.getD false)
            (.push (.inl ⟨i, (Ms i).tm.k₀⟩) (fun s => (Ms i).inputAlphabet.symm (s.2.2.1.getD false))
              (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyIn2))))))
  | .inr .copyOut1 =>
    branchFin6 Ms fun site =>
      let i := siteSub site
      .pop (.inl ⟨i, (Ms i).tm.k₁⟩)
        (fun s v => (s.1, s.2.1, v.map (fun g => (Ms i).outputAlphabet g), none))
        (.branch (fun s => s.2.2.1.isNone)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyOut2)))
          (.push (.inr .aux) (fun s => s.2.2.1.getD false)
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyOut1)))))
  | .inr .copyOut2 =>
    branchFin6 Ms fun site =>
      .pop (.inr .aux) (fun s v => (s.1, s.2.1, v, none))
        (.branch (fun s => s.2.2.1.isNone)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .afterCall)))
          (.push (.inr (siteDst site)) (fun s => s.2.2.1.getD false)
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .copyOut2)))))
  | .inr .afterCall =>
    branchFin6 Ms fun site =>
      match site with
      | ⟨0, _⟩ => .load (fun s => (s.1, 1, none, none)) (.goto (fun _ => .inr .clearDst))
      | ⟨1, _⟩ => .goto (fun _ => .inr .cmpLoop)
      | ⟨2, _⟩ => .load (fun s => (s.1, 3, none, none)) (.goto (fun _ => .inr .clearDst))
      | ⟨3, _⟩ => .goto (fun _ => .inr .cmpLoop)
      | ⟨4, _⟩ => .load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanOrig))
      | ⟨5, _⟩ => .load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanOrig))
  | .inr .cmpLoop =>
    .pop (.inr .chk) (fun s v => (s.1, s.2.1, v, none))
      (.pop (.inr .curr) (fun s v => (s.1, s.2.1, s.2.2.1, v))
        (.branch (fun s => s.2.2.1 == s.2.2.2)
          (.branch (fun s => s.2.2.1.isNone)
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .moveCand1)))
            (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .cmpLoop))))
          (.branch (fun s => s.2.1 == 1)
            (.load (fun s => (s.1, 4, none, none)) (.goto (fun _ => .inr .clearDst)))
            (.load (fun s => (s.1, 5, none, none)) (.goto (fun _ => .inr .clearDst))))))
  | .inr .moveCand1 =>
    .pop (.inr .cand) (fun s v => (s.1, s.2.1, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .moveCand2)))
        (.push (.inr .aux) (fun s => s.2.2.1.getD false)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .moveCand1)))))
  | .inr .moveCand2 =>
    .pop (.inr .aux) (fun s v => (s.1, s.2.1, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.branch (fun s => s.2.1 == 1)
          (.load (fun s => (s.1, 2, none, none)) (.goto (fun _ => .inr .clearDst)))
          (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .clearDst))))
        (.push (.inr .curr) (fun s => s.2.2.1.getD false)
          (.load (fun s => (s.1, s.2.1, none, none)) (.goto (fun _ => .inr .moveCand2)))))
  | .inr .cleanOrig =>
    .pop (.inr .orig) (fun s v => (s.1, 0, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanCurr)))
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanOrig))))
  | .inr .cleanCurr =>
    .pop (.inr .curr) (fun s v => (s.1, 0, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanCand)))
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanCurr))))
  | .inr .cleanCand =>
    .pop (.inr .cand) (fun s v => (s.1, 0, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanChk)))
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanCand))))
  | .inr .cleanChk =>
    .pop (.inr .chk) (fun s v => (s.1, 0, v, none))
      (.branch (fun s => s.2.2.1.isNone)
        (.load (fun s => (s.1, 0, none, none)) .halt)
        (.load (fun s => (s.1, 0, none, none)) (.goto (fun _ => .inr .cleanChk))))

private def initSubV : ∀ i : Fin 4, (Ms i).tm.σ := fun i => (Ms i).tm.initialState

private def tm : FinTM2 :=
  letI : ∀ i : Fin 4, Fintype (Ms i).tm.K := fun i => (Ms i).tm.kFin
  letI : ∀ i : Fin 4, Fintype (Ms i).tm.Λ := fun i => (Ms i).tm.ΛFin
  letI : ∀ i : Fin 4, Fintype (Ms i).tm.σ := fun i => (Ms i).tm.σFin
  { K := K' Ms
    k₀ := .inr .orig
    k₁ := .inr .out
    Γ := Γ' Ms
    Λ := Λ' Ms
    main := .inr .init1
    σ := σ' Ms
    initialState := (initSubV Ms, 0, none, none)
    m := prog Ms }

private def mkStk (subS : ∀ i : Fin 4, ∀ k : (Ms i).tm.K, List ((Ms i).tm.Γ k))
    (hostS : HostK → List Bool) : ∀ k : K' Ms, List (Γ' Ms k)
  | .inl ⟨i, k⟩ => subS i k
  | .inr hk => hostS hk

private def emptySubS : ∀ i : Fin 4, ∀ k : (Ms i).tm.K, List ((Ms i).tm.Γ k) :=
  fun _ _ => []

private def mkHost (orig curr cand chk out aux : List Bool) : HostK → List Bool
  | .orig => orig
  | .curr => curr
  | .cand => cand
  | .chk => chk
  | .out => out
  | .aux => aux

private lemma mkStk_update_inl (subS : ∀ i : Fin 4, ∀ k : (Ms i).tm.K, List ((Ms i).tm.Γ k))
    (hostS : HostK → List Bool) (i : Fin 4) (k : (Ms i).tm.K) (v : List ((Ms i).tm.Γ k)) :
    mkStk Ms (Function.update subS i (Function.update (subS i) k v)) hostS =
      Function.update (mkStk Ms subS hostS) (.inl ⟨i, k⟩) v := by
  funext k'
  cases k' with
  | inr hk => rfl
  | inl p =>
    rcases p with ⟨i', k'⟩
    by_cases hi : i' = i
    · subst hi
      by_cases hk : k' = k
      · subst hk; simp [mkStk]
      · simp [mkStk, Function.update, hk]
    · simp [mkStk, Function.update, hi]

private lemma mkStk_update_inr (subS : ∀ i : Fin 4, ∀ k : (Ms i).tm.K, List ((Ms i).tm.Γ k))
    (hostS : HostK → List Bool) (hk : HostK) (v : List Bool) :
    mkStk Ms subS (Function.update hostS hk v) =
      Function.update (mkStk Ms subS hostS) (.inr hk) v := by
  funext k'
  cases k' with
  | inl p => rfl
  | inr hk' =>
    by_cases h : hk' = hk
    · subst h; simp [mkStk]
    · simp [mkStk, Function.update, h]

private def step1 {c₁ c₂ : (tm Ms).Cfg} (hstep : (tm Ms).step c₁ = some c₂) :
    StateTransition.EvalsToInTime (tm Ms).step c₁ (some c₂) 1 :=
  ⟨⟨1, hstep⟩, le_rfl⟩

private def evalMono {c : (tm Ms).Cfg} {c' : Option (tm Ms).Cfg} {m₁ m₂ : ℕ}
    (h : StateTransition.EvalsToInTime (tm Ms).step c c' m₁) (hle : m₁ ≤ m₂) :
    StateTransition.EvalsToInTime (tm Ms).step c c' m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evalTrans {c₁ c₂ : (tm Ms).Cfg} {c₃ : Option (tm Ms).Cfg} {m₁ m₂ : ℕ}
    (h₁ : StateTransition.EvalsToInTime (tm Ms).step c₁ (some c₂) m₁)
    (h₂ : StateTransition.EvalsToInTime (tm Ms).step c₂ c₃ m₂) :
    StateTransition.EvalsToInTime (tm Ms).step c₁ c₃ (m₁ + m₂) :=
  ⟨⟨h₁.steps + h₂.steps, by
    rw [Nat.add_comm, Function.iterate_add_apply, h₁.toEvalsTo.2]
    exact h₂.toEvalsTo.2⟩, Nat.add_le_add h₁.steps_le_m h₂.steps_le_m⟩

private lemma step_eq (l : Λ' Ms) (v : σ' Ms) (S : ∀ k : K' Ms, List (Γ' Ms k)) :
    (tm Ms).step ⟨some l, v, S⟩ = some (TM2.stepAux (prog Ms l) v S) := rfl

/-! ### Submachine lifting -/

private def liftCfg (site : Fin 6) (hostS : HostK → List Bool) (i : Fin 4) (c : (Ms i).tm.Cfg) :
    (tm Ms).Cfg where
  l := match c.l with
    | some l => some (.inl ⟨i, l⟩)
    | none => some (.inr .copyOut1)
  var := (Function.update (initSubV Ms) i c.var, site, none, none)
  stk := mkStk Ms (Function.update (emptySubS Ms) i c.stk) hostS

private lemma stepAux_liftStmt (site : Fin 6) (hostS : HostK → List Bool) (i : Fin 4)
    (q : TM2.Stmt (Ms i).tm.Γ (Ms i).tm.Λ (Ms i).tm.σ) (v : (Ms i).tm.σ)
    (S : ∀ k : (Ms i).tm.K, List ((Ms i).tm.Γ k)) :
    TM2.stepAux (liftStmt Ms i q) (Function.update (initSubV Ms) i v, site, none, none)
        (mkStk Ms (Function.update (emptySubS Ms) i S) hostS) =
      liftCfg Ms site hostS i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, Function.update_self]
    have hupd : Function.update (mkStk Ms (Function.update (emptySubS Ms) i S) hostS)
        (.inl ⟨i, k⟩) (f v :: S k) =
        mkStk Ms (Function.update (emptySubS Ms) i (Function.update S k (f v :: S k))) hostS := by
      have h1 := mkStk_update_inl Ms (Function.update (emptySubS Ms) i S) hostS i k (f v :: S k)
      simp only [Function.update_self, Function.update_idem] at h1
      exact h1.symm
    rw [hupd]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, Function.update_self, Function.update_idem]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, Function.update_self, Function.update_idem]
    have hupd : Function.update (mkStk Ms (Function.update (emptySubS Ms) i S) hostS)
        (.inl ⟨i, k⟩) (S k).tail =
        mkStk Ms (Function.update (emptySubS Ms) i (Function.update S k (S k).tail)) hostS := by
      have h1 := mkStk_update_inl Ms (Function.update (emptySubS Ms) i S) hostS i k (S k).tail
      simp only [Function.update_self, Function.update_idem] at h1
      exact h1.symm
    rw [hupd]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, Function.update_self]
    cases h : p v
    · simpa [h] using ih₂ v S
    · simpa [h] using ih₁ v S
  | goto l =>
    simp only [liftStmt, TM2.stepAux, liftCfg, Function.update_self]; rfl
  | halt => rfl
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux, Function.update_self, Function.update_idem]
    exact ih (f v) S

private lemma step_liftCfg (site : Fin 6) (hostS : HostK → List Bool) (i : Fin 4)
    (c c' : (Ms i).tm.Cfg) (h : (Ms i).tm.step c = some c') :
    (tm Ms).step (liftCfg Ms site hostS i c) = some (liftCfg Ms site hostS i c') := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    injection h with h'
    subst h'
    simp only [FinTM2.step, TM2.step, liftCfg, tm, prog]
    exact congrArg some (stepAux_liftStmt Ms site hostS i ((Ms i).tm.m l) v S)

private lemma iter_lift (site : Fin 6) (hostS : HostK → List Bool) (i : Fin 4) (t : ℕ)
    (c c' : (Ms i).tm.Cfg) (h : (flip Option.bind (Ms i).tm.step)^[t] (some c) = some c') :
    (flip Option.bind (tm Ms).step)^[t] (some (liftCfg Ms site hostS i c)) =
      some (liftCfg Ms site hostS i c') := by
  induction t generalizing c' with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg Ms site hostS i) h
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hmid : (flip Option.bind (Ms i).tm.step)^[t] (some c) with
    | none => rw [hmid] at h; simp [flip, Option.bind] at h
    | some mid =>
      rw [hmid] at h
      rw [ih mid hmid]
      exact step_liftCfg Ms site hostS i mid c' h

private def eval_lift (site : Fin 6) (hostS : HostK → List Bool) (i : Fin 4) {m : ℕ}
    {c c' : (Ms i).tm.Cfg}
    (h : StateTransition.EvalsToInTime (Ms i).tm.step c (some c') m) :
    StateTransition.EvalsToInTime (tm Ms).step
      (liftCfg Ms site hostS i c) (some (liftCfg Ms site hostS i c')) m :=
  ⟨⟨h.steps, iter_lift Ms site hostS i h.steps c c' h.toEvalsTo.2⟩, h.steps_le_m⟩

/-! ### Host loop executions -/

private def runInit1 (xs aux : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .init1), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost xs [] [] [] [] aux)⟩
      (some ⟨some (.inr .init2), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] [] [] [] (xs.reverse ++ aux))⟩)
      (xs.length + 1) := by
  induction xs generalizing aux with
  | nil =>
    simpa using step1 Ms (c₁ := ⟨some (.inr .init1), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] [] [] [] aux)⟩)
      (c₂ := ⟨some (.inr .init2), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] [] [] [] aux)⟩) (by
        rw [step_eq]
        simp [prog, TM2.stepAux, mkStk, mkHost]
        congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl)
  | cons b xs ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .init1), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost (b :: xs) [] [] [] [] aux)⟩ =
        some ⟨some (.inr .init1), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost xs [] [] [] [] (b :: aux))⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    have hnext := ih (b :: aux)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runInit2 (aux orig curr : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .init2), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] [] aux)⟩
      (some ⟨some (.inr .clearDst), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost (aux.reverse ++ orig) (aux.reverse ++ curr) [] [] [] [])⟩)
      (aux.length + 1) := by
  induction aux generalizing orig curr with
  | nil =>
    simpa using step1 Ms (c₁ := ⟨some (.inr .init2), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] [] [])⟩)
      (c₂ := ⟨some (.inr .clearDst), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] [] [])⟩) (by
        rw [step_eq]
        simp [prog, TM2.stepAux, mkStk, mkHost]
        congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl)
  | cons b aux ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .init2), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] [] (b :: aux))⟩ =
        some ⟨some (.inr .init2), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost (b :: orig) (b :: curr) [] [] [] aux)⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    have hnext := ih (b :: orig) (b :: curr)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runClearDst (site : Fin 6) (hostS : HostK → List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .clearDst), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩
      (some ⟨some (.inr .copyIn1), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (Function.update hostS (siteDst site) [])⟩)
      ((hostS (siteDst site)).length + 1) := by
  generalize hL : hostS (siteDst site) = L
  induction L generalizing hostS with
  | nil =>
    have hstep : (tm Ms).step
        ⟨some (.inr .clearDst), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩ =
        some ⟨some (.inr .copyIn1), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (Function.update hostS (siteDst site) [])⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_nil, Option.isNone_none, cond_true, List.tail_nil]
      congr 2; rw [← mkStk_update_inr]
    exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons b L ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .clearDst), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩ =
        some ⟨some (.inr .clearDst), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (Function.update hostS (siteDst site) L)⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_cons, Option.isNone_some, cond_false, List.tail_cons]
      congr 2; rw [← mkStk_update_inr]
    have hnext := ih (Function.update hostS (siteDst site) L) (by simp)
    simp only [Function.update_idem] at hnext
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runCopyIn1 (site : Fin 6) (hostS : HostK → List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .copyIn1), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩
      (some ⟨some (.inr .copyIn2), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms)
          (Function.update (Function.update hostS (siteSrc site) []) .aux
            ((hostS (siteSrc site)).reverse ++ hostS .aux))⟩)
      ((hostS (siteSrc site)).length + 1) := by
  have hne : siteSrc site ≠ .aux := siteSrc_ne_aux site
  generalize hL : hostS (siteSrc site) = L
  induction L generalizing hostS with
  | nil =>
    have hstep : (tm Ms).step
        ⟨some (.inr .copyIn1), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩ =
        some ⟨some (.inr .copyIn2), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms)
            (Function.update (Function.update hostS (siteSrc site) []) .aux ([] ++ hostS .aux))⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_nil, Option.isNone_none, cond_true, List.tail_nil, List.nil_append]
      congr 2; rw [← mkStk_update_inr]
      congr 1; funext hk
      by_cases h1 : hk = .aux
      · subst h1; simp [Function.update, Ne.symm hne]
      · simp [Function.update, h1]
    exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons b L ih =>
    let hostS' := Function.update (Function.update hostS (siteSrc site) L) .aux (b :: hostS .aux)
    have hstep : (tm Ms).step
        ⟨some (.inr .copyIn1), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩ =
        some ⟨some (.inr .copyIn1), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) hostS'⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_cons, Option.isNone_some, cond_false, List.tail_cons,
        Option.getD_some]
      congr 2; rw [← mkStk_update_inr, ← mkStk_update_inr]
      congr 1; funext hk
      by_cases h1 : hk = .aux
      · subst h1; simp [hostS', mkStk, Function.update, Ne.symm hne]
      · simp [hostS', Function.update, h1]
    have hnext := ih hostS' (by simp [hostS', Function.update, hne])
    have heq : Function.update (Function.update hostS' (siteSrc site) []) .aux
        (L.reverse ++ hostS' .aux) =
        Function.update (Function.update hostS (siteSrc site) []) .aux
          ((b :: L).reverse ++ hostS .aux) := by
      funext hk
      by_cases h1 : hk = .aux
      · subst h1; simp [hostS', Function.update, List.reverse_cons, List.append_assoc]
      · by_cases h2 : hk = siteSrc site
        · subst h2; simp [hostS', Function.update, h1]
        · simp [hostS', Function.update, h1, h2]
    rw [heq] at hnext
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runCopyIn2 (site : Fin 6) (hostS : HostK → List Bool)
    (accK0 : List ((Ms (siteSub site)).tm.Γ (Ms (siteSub site)).tm.k₀)) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .copyIn2), (initSubV Ms, site, none, none),
        mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
          (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₀ accK0)) hostS⟩
      (some ⟨some (.inl ⟨siteSub site, (Ms (siteSub site)).tm.main⟩),
        (initSubV Ms, site, none, none),
        mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
          (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₀
            ((hostS .aux).reverse.map (Ms (siteSub site)).inputAlphabet.symm ++ accK0)))
          (Function.update (Function.update hostS .aux []) (siteSrc site)
            ((hostS .aux).reverse ++ hostS (siteSrc site)))⟩)
      ((hostS .aux).length + 1) := by
  have hne : siteSrc site ≠ .aux := siteSrc_ne_aux site
  generalize hL : hostS .aux = L
  induction L generalizing hostS accK0 with
  | nil =>
    have hstep : (tm Ms).step
        ⟨some (.inr .copyIn2), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₀ accK0)) hostS⟩ =
        some ⟨some (.inl ⟨siteSub site, (Ms (siteSub site)).tm.main⟩), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₀ ([] ++ accK0)))
            (Function.update (Function.update hostS .aux []) (siteSrc site)
              ([] ++ hostS (siteSrc site)))⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_nil, Option.isNone_none, cond_true, List.tail_nil, List.nil_append]
      congr 2; rw [← mkStk_update_inr]
      congr 1; funext hk
      by_cases h1 : hk = siteSrc site
      · subst h1; simp [Function.update, hne]
      · by_cases h2 : hk = .aux
        · subst h2; simp [Function.update, h1]
        · simp [Function.update, h1, h2]
    exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons b L ih =>
    let hostS' := Function.update (Function.update hostS .aux L) (siteSrc site) (b :: hostS (siteSrc site))
    let accK0' := (Ms (siteSub site)).inputAlphabet.symm b :: accK0
    have hstep : (tm Ms).step
        ⟨some (.inr .copyIn2), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₀ accK0)) hostS⟩ =
        some ⟨some (.inr .copyIn2), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₀ accK0')) hostS'⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_cons, Option.isNone_some, cond_false, List.tail_cons,
        Option.getD_some]
      congr 2
      funext k
      cases k with
      | inr hk =>
        by_cases h1 : hk = siteSrc site
        · subst h1; simp [hostS', mkStk, Function.update, hne]
        · by_cases h2 : hk = .aux
          · subst h2; simp [hostS', mkStk, Function.update, h1]
          · simp [hostS', mkStk, Function.update, h1, h2]
      | inl p =>
        rcases p with ⟨j, k⟩
        by_cases hj : j = siteSub site
        · subst hj
          by_cases hk : k = (Ms (siteSub site)).tm.k₀
          · subst hk; simp [mkStk, Function.update, accK0']
          · simp [mkStk, Function.update, hk]
        · simp [mkStk, Function.update, hj]
    have hnext := ih hostS' accK0' (by simp [hostS', Function.update, Ne.symm hne])
    have heq1 : (L.reverse.map (Ms (siteSub site)).inputAlphabet.symm ++ accK0') =
        ((b :: L).reverse.map (Ms (siteSub site)).inputAlphabet.symm ++ accK0) := by
      simp [accK0', List.reverse_cons, List.map_append, List.append_assoc]
    have heq2 : Function.update (Function.update hostS' .aux []) (siteSrc site)
        (L.reverse ++ hostS' (siteSrc site)) =
        Function.update (Function.update hostS .aux []) (siteSrc site)
          ((b :: L).reverse ++ hostS (siteSrc site)) := by
      funext hk
      by_cases h1 : hk = siteSrc site
      · subst h1; simp [hostS', Function.update, List.reverse_cons, List.append_assoc]
      · by_cases h2 : hk = .aux
        · subst h2; simp [hostS', Function.update, h1]
        · simp [hostS', Function.update, h1, h2]
    rw [heq1, heq2] at hnext
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runCopyOut1 (site : Fin 6)
    (outL : List ((Ms (siteSub site)).tm.Γ (Ms (siteSub site)).tm.k₁))
    (hostS : HostK → List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .copyOut1), (initSubV Ms, site, none, none),
        mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
          (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ outL)) hostS⟩
      (some ⟨some (.inr .copyOut2), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms)
          (Function.update hostS .aux ((outL.map (Ms (siteSub site)).outputAlphabet).reverse ++ hostS .aux))⟩)
      (outL.length + 1) := by
  induction outL generalizing hostS with
  | nil =>
    have hempty : Function.update (emptySubS Ms) (siteSub site)
        (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ []) = emptySubS Ms := by
      funext j
      by_cases hj : j = siteSub site
      · subst hj
        simp only [Function.update_self]
        funext k
        by_cases hk : k = (Ms (siteSub site)).tm.k₁
        · subst hk; simp [emptySubS]
        · simp [Function.update, hk, emptySubS]
      · simp [Function.update, hj]
    have hstep : (tm Ms).step
        ⟨some (.inr .copyOut1), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ [])) hostS⟩ =
        some ⟨some (.inr .copyOut2), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (Function.update hostS .aux ([] ++ hostS .aux))⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk,
        Function.update_self, List.head?_nil, Option.map_none, Option.isNone_none, cond_true,
        List.tail_nil, List.nil_append]
      congr 2
      have h1 := mkStk_update_inl Ms (Function.update (emptySubS Ms) (siteSub site)
        (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ [])) hostS (siteSub site) (Ms (siteSub site)).tm.k₁ []
      simp only [Function.update_self, Function.update_idem] at h1
      rw [← h1, hempty]
      congr 1; funext hk
      by_cases h2 : hk = .aux
      · subst h2; simp [Function.update]
      · simp [Function.update, h2]
    exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons g L ih =>
    let hostS' := Function.update hostS .aux ((Ms (siteSub site)).outputAlphabet g :: hostS .aux)
    have hstep : (tm Ms).step
        ⟨some (.inr .copyOut1), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ (g :: L))) hostS⟩ =
        some ⟨some (.inr .copyOut1), (initSubV Ms, site, none, none),
          mkStk Ms (Function.update (emptySubS Ms) (siteSub site)
            (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ L)) hostS'⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk,
        Function.update_self, List.head?_cons, Option.map_some, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, Option.getD_some]
      congr 2
      have h1 := mkStk_update_inl Ms (Function.update (emptySubS Ms) (siteSub site)
        (Function.update (fun _ => []) (Ms (siteSub site)).tm.k₁ (g :: L))) hostS (siteSub site) (Ms (siteSub site)).tm.k₁ L
      simp only [Function.update_self, Function.update_idem] at h1
      rw [← h1, ← mkStk_update_inr]
      rfl
    have hnext := ih hostS'
    have heq : Function.update hostS' .aux ((L.map (Ms (siteSub site)).outputAlphabet).reverse ++ hostS' .aux) =
        Function.update hostS .aux (((g :: L).map (Ms (siteSub site)).outputAlphabet).reverse ++ hostS .aux) := by
      funext hk
      by_cases h1 : hk = .aux
      · subst h1; simp [hostS', Function.update, List.reverse_cons, List.append_assoc]
      · simp [hostS', Function.update, h1]
    rw [heq] at hnext
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runCopyOut2 (site : Fin 6) (hostS : HostK → List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .copyOut2), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩
      (some ⟨some (.inr .afterCall), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (Function.update (Function.update hostS .aux []) (siteDst site)
          ((hostS .aux).reverse ++ hostS (siteDst site)))⟩)
      ((hostS .aux).length + 1) := by
  have hne : siteDst site ≠ .aux := siteDst_ne_aux site
  generalize hL : hostS .aux = L
  induction L generalizing hostS with
  | nil =>
    have hstep : (tm Ms).step
        ⟨some (.inr .copyOut2), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩ =
        some ⟨some (.inr .afterCall), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (Function.update (Function.update hostS .aux []) (siteDst site)
            ([] ++ hostS (siteDst site)))⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_nil, Option.isNone_none, cond_true, List.tail_nil, List.nil_append]
      congr 2; rw [← mkStk_update_inr]
      congr 1; funext hk
      by_cases h1 : hk = siteDst site
      · subst h1; simp [Function.update, hne]
      · by_cases h2 : hk = .aux
        · subst h2; simp [Function.update, h1]
        · simp [Function.update, h1, h2]
    exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons b L ih =>
    let hostS' := Function.update (Function.update hostS .aux L) (siteDst site) (b :: hostS (siteDst site))
    have hstep : (tm Ms).step
        ⟨some (.inr .copyOut2), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩ =
        some ⟨some (.inr .copyOut2), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS'⟩ := by
      rw [step_eq]
      simp only [prog, stepAux_branchFin6, TM2.stepAux, mkStk, hL,
        List.head?_cons, Option.isNone_some, cond_false, List.tail_cons,
        Option.getD_some]
      congr 2; rw [← mkStk_update_inr, ← mkStk_update_inr]
      congr 1; funext hk
      by_cases h1 : hk = siteDst site
      · subst h1; simp [hostS', mkStk, Function.update, hne]
      · simp [hostS', Function.update, h1]
    have hnext := ih hostS' (by simp [hostS', Function.update, Ne.symm hne])
    have heq : Function.update (Function.update hostS' .aux []) (siteDst site)
        (L.reverse ++ hostS' (siteDst site)) =
        Function.update (Function.update hostS .aux []) (siteDst site)
          ((b :: L).reverse ++ hostS (siteDst site)) := by
      funext hk
      by_cases h1 : hk = siteDst site
      · subst h1; simp [hostS', Function.update, List.reverse_cons, List.append_assoc]
      · by_cases h2 : hk = .aux
        · subst h2; simp [hostS', Function.update, h1]
        · simp [hostS', Function.update, h1, h2]
    rw [heq] at hnext
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

/-! ### Complete single call `runCallSub` -/

private def runCallSub (site : Fin 6) (hostS : HostK → List Bool) (haux : hostS .aux = []) :
    let i := siteSub site
    let src := hostS (siteSrc site)
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .clearDst), (initSubV Ms, site, none, none), mkStk Ms (emptySubS Ms) hostS⟩
      (some ⟨some (.inr .afterCall), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (Function.update hostS (siteDst site) (funcs i src))⟩)
      ((hostS (siteDst site)).length + 2 * src.length + (Ms i).time.eval src.length +
        2 * (funcs i src).length + 5) := by
  set i := siteSub site
  set src := hostS (siteSrc site)
  have h1 := runClearDst Ms site hostS
  let hostS1 := Function.update hostS (siteDst site) []
  have hsrc1 : hostS1 (siteSrc site) = src := by
    simp [hostS1, Function.update, siteSrc_ne_dst site, src]
  have haux1 : hostS1 .aux = [] := by
    simp [hostS1, Function.update, (siteDst_ne_aux site).symm, haux]
  have h2 := runCopyIn1 Ms site hostS1
  let hostS2 := Function.update (Function.update hostS1 (siteSrc site) []) .aux src.reverse
  have hhostS2 : Function.update (Function.update hostS1 (siteSrc site) []) .aux
      ((hostS1 (siteSrc site)).reverse ++ hostS1 .aux) = hostS2 := by
    simp [hostS2, hsrc1, haux1]
  rw [hhostS2, hsrc1] at h2
  have h3 := runCopyIn2 Ms site hostS2 []
  have haux2 : hostS2 .aux = src.reverse := by simp [hostS2]
  have hsrc2 : hostS2 (siteSrc site) = [] := by
    simp [hostS2, Function.update, siteSrc_ne_aux site]
  have hhostS3 : Function.update (Function.update hostS2 .aux []) (siteSrc site)
      ((hostS2 .aux).reverse ++ hostS2 (siteSrc site)) = hostS1 := by
    funext hk
    by_cases h_src : hk = siteSrc site
    · subst h_src; simp [hostS2, haux2, hsrc2, hsrc1]
    · by_cases h_aux : hk = .aux
      · subst h_aux; simp [hostS2, Function.update, h_src, haux1]
      · simp [hostS2, Function.update, h_src, h_aux]
  have hinit_stk : Function.update (emptySubS Ms) i (Function.update (fun _ => []) (Ms i).tm.k₀ []) =
      emptySubS Ms := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      funext k
      by_cases hk : k = (Ms i).tm.k₀
      · subst hk; simp [emptySubS]
      · simp [Function.update, hk, emptySubS]
    · simp [Function.update, hj]
  rw [hinit_stk, hhostS3, haux2, List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have hmid_eq : (⟨some (.inl ⟨i, (Ms i).tm.main⟩), (initSubV Ms, site, none, none),
      mkStk Ms (Function.update (emptySubS Ms) i
        (Function.update (fun _ => []) (Ms i).tm.k₀ (src.map (Ms i).inputAlphabet.symm))) hostS1⟩ :
      (tm Ms).Cfg) = liftCfg Ms site hostS1 i (initList (Ms i).tm (src.map (Ms i).inputAlphabet.symm)) := by
    simp only [liftCfg, initList]
    congr 1
    · refine Prod.ext ?_ rfl
      funext j
      by_cases hj : j = i
      · subst hj; simp [initSubV]
      · simp [Function.update, hj, initSubV]
    · funext k
      cases k with
      | inr hk => rfl
      | inl p =>
        rcases p with ⟨j, k⟩
        by_cases hj : j = i
        · subst hj
          simp only [mkStk, Function.update_self]
          by_cases hk : k = (Ms i).tm.k₀
          · subst hk; simp
          · simp [Function.update, hk]
        · simp [mkStk, Function.update, hj]
  rw [hmid_eq] at h3
  have hM := (Ms i).outputsFun src
  unfold TM2OutputsInTime at hM
  simp only [Option.map_some] at hM
  have h4 : StateTransition.EvalsToInTime (tm Ms).step
      (liftCfg Ms site hostS1 i (initList (Ms i).tm (src.map (Ms i).inputAlphabet.symm)))
      (some (liftCfg Ms site hostS1 i
        (haltList (Ms i).tm ((funcs i src).map (Ms i).outputAlphabet.symm))))
      ((Ms i).time.eval src.length) := eval_lift Ms site hostS1 i hM
  have hhalt_eq : liftCfg Ms site hostS1 i
      (haltList (Ms i).tm ((funcs i src).map (Ms i).outputAlphabet.symm)) =
      ⟨some (.inr .copyOut1), (initSubV Ms, site, none, none),
        mkStk Ms (Function.update (emptySubS Ms) i
          (Function.update (fun _ => []) (Ms i).tm.k₁ ((funcs i src).map (Ms i).outputAlphabet.symm)))
          hostS1⟩ := by
    simp only [liftCfg, haltList]
    congr 1
    · refine Prod.ext ?_ rfl
      funext j
      by_cases hj : j = i
      · subst hj; simp [initSubV]
      · simp [Function.update, hj, initSubV]
    · funext k
      cases k with
      | inr hk => rfl
      | inl p =>
        rcases p with ⟨j, k⟩
        by_cases hj : j = i
        · subst hj
          simp only [mkStk, Function.update_self]
          by_cases hk : k = (Ms i).tm.k₁
          · subst hk; simp
          · simp [Function.update, hk]
        · simp [mkStk, Function.update, hj]
  rw [hhalt_eq] at h4
  have h5 := runCopyOut1 Ms site ((funcs i src).map (Ms i).outputAlphabet.symm) hostS1
  have hmap_cancel : ((funcs i src).map (Ms i).outputAlphabet.symm).map (Ms i).outputAlphabet =
      funcs i src := by
    rw [List.map_map]
    have : (Ms i).outputAlphabet ∘ (Ms i).outputAlphabet.symm = id := by
      funext b; simp
    rw [this, List.map_id]
  rw [hmap_cancel, haux1, List.append_nil, List.length_map] at h5
  have h6 := runCopyOut2 Ms site (Function.update hostS1 .aux (funcs i src).reverse)
  have hhostS6 : Function.update (Function.update (Function.update hostS1 .aux (funcs i src).reverse) .aux [])
      (siteDst site) (((Function.update hostS1 .aux (funcs i src).reverse) .aux).reverse ++
        (Function.update hostS1 .aux (funcs i src).reverse) (siteDst site)) =
      Function.update hostS (siteDst site) (funcs i src) := by
    funext hk
    by_cases h_dst : hk = siteDst site
    · subst h_dst; simp [hostS1, Function.update, siteDst_ne_aux site]
    · by_cases h_aux : hk = .aux
      · subst h_aux; simp [hostS1, Function.update, h_dst, haux]
      · simp [hostS1, Function.update, h_dst, h_aux]
  have hlen6 : (Function.update hostS1 .aux (funcs i src).reverse .aux).length = (funcs i src).length := by
    simp
  rw [hhostS6, hlen6] at h6
  have hall := evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms h1 h2) h3) h4) h5) h6
  exact evalMono Ms hall (by omega)

/-! ### Comparison, moveCand, and cleanup loops -/

private def runCmpEq (site : Fin 6) (orig cand out u : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig u cand u out [])⟩
      (some ⟨some (.inr .moveCand1), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig [] cand [] out [])⟩)
      (u.length + 1) := by
  induction u with
  | nil =>
    have hstep : (tm Ms).step
        ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig [] cand [] out [])⟩ =
        some ⟨some (.inr .moveCand1), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig [] cand [] out [])⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact step1 Ms hstep
  | cons b u ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig (b :: u) cand (b :: u) out [])⟩ =
        some ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u cand u out [])⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) ih) (by simp; omega)

private def cmpRem : List Bool → List Bool → List Bool × List Bool
  | [], [] => ([], [])
  | [], _ :: bs => ([], bs)
  | _ :: as, [] => (as, [])
  | a :: as, b :: bs => if a = b then cmpRem as bs else (as, bs)

private lemma cmpRem_len (chk curr : List Bool) :
    (cmpRem chk curr).1.length ≤ chk.length ∧ (cmpRem chk curr).2.length ≤ curr.length := by
  induction chk generalizing curr with
  | nil => cases curr <;> simp [cmpRem]
  | cons a as ih =>
    cases curr with
    | nil => simp [cmpRem]
    | cons b bs =>
      simp only [cmpRem]
      split_ifs
      · have := ih bs; simp; omega
      · simp

private def runCmpNeq (site : Fin 6) (orig cand out : List Bool)
    (chk curr : List Bool) (hne : chk ≠ curr) :
    let nextSite : Fin 6 := if site == 1 then 4 else 5
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr cand chk out [])⟩
      (some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig (cmpRem chk curr).2 cand (cmpRem chk curr).1 out [])⟩)
      (curr.length + 1) := by
  intro nextSite
  induction chk generalizing curr with
  | nil =>
    cases curr with
    | nil => exact absurd rfl hne
    | cons b bs =>
      have hstep : (tm Ms).step
          ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
            mkStk Ms (emptySubS Ms) (mkHost orig (b :: bs) cand [] out [])⟩ =
          some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
            mkStk Ms (emptySubS Ms) (mkHost orig bs cand [] out [])⟩ := by
        rw [step_eq]
        cases h1 : (site == 1) <;>
        · simp [prog, TM2.stepAux, mkStk, mkHost, nextSite, h1]
          congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
      exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons a as ih =>
    cases curr with
    | nil =>
      have hstep : (tm Ms).step
          ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
            mkStk Ms (emptySubS Ms) (mkHost orig [] cand (a :: as) out [])⟩ =
          some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
            mkStk Ms (emptySubS Ms) (mkHost orig [] cand as out [])⟩ := by
        rw [step_eq]
        cases h1 : (site == 1) <;>
        · simp [prog, TM2.stepAux, mkStk, mkHost, nextSite, h1]
          congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
      exact evalMono Ms (step1 Ms hstep) (by simp)
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        have hne' : as ≠ bs := fun h => hne (by rw [h])
        have hstep : (tm Ms).step
            ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
              mkStk Ms (emptySubS Ms) (mkHost orig (a :: bs) cand (a :: as) out [])⟩ =
            some ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
              mkStk Ms (emptySubS Ms) (mkHost orig bs cand as out [])⟩ := by
          rw [step_eq]
          simp [prog, TM2.stepAux, mkStk, mkHost]
          congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
        have hnext := ih bs hne'
        simp only [cmpRem, ↓reduceIte]
        exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)
      · have hbeq : (some a == some b) = false := by
          cases a <;> cases b <;> simp_all
        have hstep : (tm Ms).step
            ⟨some (.inr .cmpLoop), (initSubV Ms, site, none, none),
              mkStk Ms (emptySubS Ms) (mkHost orig (b :: bs) cand (a :: as) out [])⟩ =
            some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
              mkStk Ms (emptySubS Ms) (mkHost orig bs cand as out [])⟩ := by
          rw [step_eq]
          cases h1 : (site == 1) <;>
          · simp [prog, TM2.stepAux, mkStk, mkHost, hbeq, nextSite, h1]
            congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
        simp only [cmpRem, hab, ↓reduceIte]
        exact evalMono Ms (step1 Ms hstep) (by simp)

private def runMoveCand1 (site : Fin 6) (orig cand out aux : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .moveCand1), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig [] cand [] out aux)⟩
      (some ⟨some (.inr .moveCand2), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig [] [] [] out (cand.reverse ++ aux))⟩)
      (cand.length + 1) := by
  induction cand generalizing aux with
  | nil =>
    simpa using step1 Ms (c₁ := ⟨some (.inr .moveCand1), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig [] [] [] out aux)⟩)
      (c₂ := ⟨some (.inr .moveCand2), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig [] [] [] out aux)⟩) (by
        rw [step_eq]
        simp [prog, TM2.stepAux, mkStk, mkHost]
        congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl)
  | cons b cand ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .moveCand1), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig [] (b :: cand) [] out aux)⟩ =
        some ⟨some (.inr .moveCand1), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig [] cand [] out (b :: aux))⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    have hnext := ih (b :: aux)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runMoveCand2 (site : Fin 6) (orig curr out aux : List Bool) :
    let nextSite : Fin 6 := if site == 1 then 2 else 0
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .moveCand2), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] out aux)⟩
      (some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig (aux.reverse ++ curr) [] [] out [])⟩)
      (aux.length + 1) := by
  intro nextSite
  induction aux generalizing curr with
  | nil =>
    have hstep : (tm Ms).step
        ⟨some (.inr .moveCand2), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] out [])⟩ =
        some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] out [])⟩ := by
      rw [step_eq]
      simp only [prog, TM2.stepAux, mkStk, mkHost, List.head?_nil,
        List.tail_nil, Option.isNone_none, cond_true, nextSite]
      cases h1 : (site == 1)
      · simp only [cond_false, Bool.false_eq_true, ↓reduceIte]
        congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
      · simp only [cond_true, ↓reduceIte]
        congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact evalMono Ms (step1 Ms hstep) (by simp)
  | cons b aux ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .moveCand2), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig curr [] [] out (b :: aux))⟩ =
        some ⟨some (.inr .moveCand2), (initSubV Ms, site, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig (b :: curr) [] [] out aux)⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    have hnext := ih (b :: curr)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) hnext) (by simp; omega)

private def runCleanOrig (orig curr cand chk out : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .cleanOrig), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr cand chk out [])⟩
      (some ⟨some (.inr .cleanCurr), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] curr cand chk out [])⟩)
      (orig.length + 1) := by
  induction orig with
  | nil =>
    exact step1 Ms (by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl)
  | cons b orig ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .cleanOrig), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost (b :: orig) curr cand chk out [])⟩ =
        some ⟨some (.inr .cleanOrig), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig curr cand chk out [])⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) ih) (by simp; omega)

private def runCleanCurr (curr cand chk out : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .cleanCurr), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] curr cand chk out [])⟩
      (some ⟨some (.inr .cleanCand), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] cand chk out [])⟩)
      (curr.length + 1) := by
  induction curr with
  | nil =>
    exact step1 Ms (by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl)
  | cons b curr ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .cleanCurr), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost [] (b :: curr) cand chk out [])⟩ =
        some ⟨some (.inr .cleanCurr), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost [] curr cand chk out [])⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) ih) (by simp; omega)

private def runCleanCand (cand chk out : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .cleanCand), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] cand chk out [])⟩
      (some ⟨some (.inr .cleanChk), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] [] chk out [])⟩)
      (cand.length + 1) := by
  induction cand with
  | nil =>
    exact step1 Ms (by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl)
  | cons b cand ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .cleanCand), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost [] [] (b :: cand) chk out [])⟩ =
        some ⟨some (.inr .cleanCand), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost [] [] cand chk out [])⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) ih) (by simp; omega)

private def runCleanChk (chk out : List Bool) :
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .cleanChk), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost [] [] [] chk out [])⟩
      (some (haltList (tm Ms) out))
      (chk.length + 1) := by
  induction chk with
  | nil =>
    exact step1 Ms (by
      rw [step_eq]
      simp only [prog, TM2.stepAux, mkStk, mkHost, List.head?_nil,
        List.tail_nil, Option.isNone_none, cond_true, haltList]
      congr 2; funext k
      cases k with
      | inl p => simp [tm, mkStk, emptySubS]
      | inr hk => cases hk <;> (simp [tm, mkStk, mkHost]; try rfl))
  | cons b chk ih =>
    have hstep : (tm Ms).step
        ⟨some (.inr .cleanChk), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost [] [] [] (b :: chk) out [])⟩ =
        some ⟨some (.inr .cleanChk), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost [] [] [] chk out [])⟩ := by
      rw [step_eq]
      simp [prog, TM2.stepAux, mkStk, mkHost]
      congr 2; funext k; cases k with | inl p => rfl | inr hk => cases hk <;> rfl
    exact evalMono Ms (evalTrans Ms (step1 Ms hstep) ih) (by simp; omega)

/-! ### Polynomial bounds and main back-and-forth loop -/

private def Pmax : Polynomial ℕ :=
  (Ms 0).time + (Ms 1).time + (Ms 2).time + (Ms 3).time

private def Bpush : ℕ :=
  1 + subMaxPush Ms 0 + subMaxPush Ms 1 + subMaxPush Ms 2 + subMaxPush Ms 3

private def Qpoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (Bpush Ms) * Pmax Ms

private def Rpoly : Polynomial ℕ :=
  Polynomial.C 5 * (Qpoly Ms).comp (Qpoly Ms) +
  Polynomial.C 8 * Qpoly Ms +
  (Pmax Ms).comp (Qpoly Ms) +
  Polynomial.C 2 * Pmax Ms +
  Polynomial.C 8 * Polynomial.X +
  Polynomial.C 30

private def totalTimePoly : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 3) * Rpoly Ms

private lemma poly_nat_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

private lemma time_le_Pmax (i : Fin 4) {m n : ℕ} (h : m ≤ n) :
    (Ms i).time.eval m ≤ (Pmax Ms).eval n := by
  have h1 : (Ms i).time.eval m ≤ (Ms i).time.eval n := poly_nat_mono _ h
  have h2 : (Ms i).time.eval n ≤ (Pmax Ms).eval n := by
    unfold Pmax
    simp only [Polynomial.eval_add]
    fin_cases i <;> simp <;> omega
  omega

private lemma subMaxPush_le_Bpush (i : Fin 4) : subMaxPush Ms i ≤ Bpush Ms := by
  unfold Bpush; fin_cases i <;> simp <;> omega

private lemma funcs_len_le_Q (i : Fin 4) {w : Bits} {m : ℕ} (hw : w.length ≤ m) :
    (funcs i w).length ≤ (Qpoly Ms).eval m := by
  have h1 := output_len_le Ms i w
  have h2 := time_le_Pmax Ms i hw
  have h3 := subMaxPush_le_Bpush Ms i
  have hmul : (Ms i).time.eval w.length * subMaxPush Ms i ≤ Bpush Ms * (Pmax Ms).eval m := by
    calc (Ms i).time.eval w.length * subMaxPush Ms i
        ≤ (Pmax Ms).eval m * Bpush Ms := Nat.mul_le_mul h2 h3
      _ = Bpush Ms * (Pmax Ms).eval m := Nat.mul_comm _ _
  have hQ : (Qpoly Ms).eval m = m + Bpush Ms * (Pmax Ms).eval m := by
    simp [Qpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

private def runFinish (orig curr cand chk : List Bool) (exitSide : Bool)
    (hcurr : curr.length ≤ orig.length)
    (hcand : cand.length ≤ (Qpoly Ms).eval orig.length)
    (hchk : chk.length ≤ (Qpoly Ms).eval ((Qpoly Ms).eval orig.length)) :
    let site : Fin 6 := if exitSide = false then 4 else 5
    let outStr : Bits := if exitSide = false then funcs 0 orig else funcs 3 orig
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .clearDst), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr cand chk [] [])⟩
      (some (haltList (tm Ms) outStr))
      ((Rpoly Ms).eval orig.length) := by
  intro site outStr
  have hcall := runCallSub Ms site (mkHost orig curr cand chk [] []) rfl
  have hsrc : mkHost orig curr cand chk [] [] (siteSrc site) = orig := by
    cases exitSide <;> rfl
  have hdst : mkHost orig curr cand chk [] [] (siteDst site) = [] := by
    cases exitSide <;> rfl
  have hout_eq : funcs (siteSub site) orig = outStr := by
    cases exitSide <;> rfl
  have hupd : Function.update (mkHost orig curr cand chk [] []) (siteDst site) outStr =
      mkHost orig curr cand chk outStr [] := by
    cases exitSide <;> (funext hk; cases hk <;> rfl)
  dsimp only at hcall
  rw [hsrc, hdst, hout_eq, hupd] at hcall
  have hafter : (tm Ms).step
      ⟨some (.inr .afterCall), (initSubV Ms, site, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr cand chk outStr [])⟩ =
      some ⟨some (.inr .cleanOrig), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig curr cand chk outStr [])⟩ := by
    cases exitSide <;> (rw [step_eq]; simp [site, prog, stepAux_branchFin6, TM2.stepAux]; rfl)
  have hc1 := runCleanOrig Ms orig curr cand chk outStr
  have hc2 := runCleanCurr Ms curr cand chk outStr
  have hc3 := runCleanCand Ms cand chk outStr
  have hc4 := runCleanChk Ms chk outStr
  have hall := evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms
    (evalTrans Ms hcall (step1 Ms hafter)) hc1) hc2) hc3) hc4
  refine evalMono Ms hall ?_
  have ht : (Ms (siteSub site)).time.eval orig.length ≤ (Pmax Ms).eval orig.length :=
    time_le_Pmax Ms (siteSub site) le_rfl
  have houtLen : outStr.length ≤ (Qpoly Ms).eval orig.length := by
    rw [← hout_eq]; exact funcs_len_le_Q Ms (siteSub site) le_rfl
  have hR : (Rpoly Ms).eval orig.length =
      5 * (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) +
      8 * (Qpoly Ms).eval orig.length +
      (Pmax Ms).eval ((Qpoly Ms).eval orig.length) +
      2 * (Pmax Ms).eval orig.length +
      8 * orig.length + 30 := by
    simp [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
  simp only [List.length_nil]
  omega

private def runIterNeq (orig u : Bits) (side : Bool) (huorig : u.length ≤ orig.length)
    (hne : (if side = false then funcs 2 (funcs 3 u) else funcs 0 (funcs 1 u)) ≠ u) :
    let startSite : Fin 6 := if side = false then 0 else 2
    let outStr : Bits := if side = false then funcs 0 orig else funcs 3 orig
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .clearDst), (initSubV Ms, startSite, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig u [] [] [] [])⟩
      (some (haltList (tm Ms) outStr))
      (2 * (Rpoly Ms).eval orig.length) := by
  intro startSite outStr
  cases side with
  | false =>
    simp only [↓reduceIte] at hne
    have hcall0 := runCallSub Ms 0 (mkHost orig u [] [] [] []) rfl
    have hupd0 : Function.update (mkHost orig u [] [] [] []) HostK.cand (funcs 3 u) =
        mkHost orig u (funcs 3 u) [] [] [] := by funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall0
    rw [hupd0] at hcall0
    have hafter0 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) [] [] [])⟩ =
        some ⟨some (.inr .clearDst), (initSubV Ms, 1, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) [] [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcall1 := runCallSub Ms 1 (mkHost orig u (funcs 3 u) [] [] []) rfl
    have hupd1 : Function.update (mkHost orig u (funcs 3 u) [] [] []) HostK.chk
        (funcs 2 (funcs 3 u)) = mkHost orig u (funcs 3 u) (funcs 2 (funcs 3 u)) [] [] := by
      funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall1
    rw [hupd1] at hcall1
    have hafter1 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 1, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) (funcs 2 (funcs 3 u)) [] [])⟩ =
        some ⟨some (.inr .cmpLoop), (initSubV Ms, 1, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) (funcs 2 (funcs 3 u)) [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcmp := runCmpNeq Ms 1 orig (funcs 3 u) [] (funcs 2 (funcs 3 u)) u hne
    simp only [beq_self_eq_true, ↓reduceIte] at hcmp
    have hcandLen : (funcs 3 u).length ≤ (Qpoly Ms).eval orig.length := funcs_len_le_Q Ms 3 huorig
    have hchkLen : (funcs 2 (funcs 3 u)).length ≤ (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) :=
      funcs_len_le_Q Ms 2 hcandLen
    have hremLen := cmpRem_len (funcs 2 (funcs 3 u)) u
    have hfin := runFinish Ms orig (cmpRem (funcs 2 (funcs 3 u)) u).2 (funcs 3 u)
      (cmpRem (funcs 2 (funcs 3 u)) u).1 false
      (le_trans hremLen.2 huorig) hcandLen (le_trans hremLen.1 hchkLen)
    have hall := evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms
      (evalTrans Ms hcall0 (step1 Ms hafter0)) hcall1) (step1 Ms hafter1)) hcmp) hfin
    refine evalMono Ms (by simpa [startSite, outStr] using hall) ?_
    have ht0 : (Ms 3).time.eval u.length ≤ (Pmax Ms).eval orig.length := time_le_Pmax Ms 3 huorig
    have ht1 : (Ms 2).time.eval (funcs 3 u).length ≤ (Pmax Ms).eval ((Qpoly Ms).eval orig.length) :=
      time_le_Pmax Ms 2 hcandLen
    have hR : (Rpoly Ms).eval orig.length =
        5 * (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) +
        8 * (Qpoly Ms).eval orig.length +
        (Pmax Ms).eval ((Qpoly Ms).eval orig.length) +
        2 * (Pmax Ms).eval orig.length +
        8 * orig.length + 30 := by
      simp [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_comp]
    omega
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte] at hne
    have hcall2 := runCallSub Ms 2 (mkHost orig u [] [] [] []) rfl
    have hupd2 : Function.update (mkHost orig u [] [] [] []) HostK.cand (funcs 1 u) =
        mkHost orig u (funcs 1 u) [] [] [] := by funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall2
    rw [hupd2] at hcall2
    have hafter2 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 2, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) [] [] [])⟩ =
        some ⟨some (.inr .clearDst), (initSubV Ms, 3, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) [] [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcall3 := runCallSub Ms 3 (mkHost orig u (funcs 1 u) [] [] []) rfl
    have hupd3 : Function.update (mkHost orig u (funcs 1 u) [] [] []) HostK.chk
        (funcs 0 (funcs 1 u)) = mkHost orig u (funcs 1 u) (funcs 0 (funcs 1 u)) [] [] := by
      funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall3
    rw [hupd3] at hcall3
    have hafter3 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 3, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) (funcs 0 (funcs 1 u)) [] [])⟩ =
        some ⟨some (.inr .cmpLoop), (initSubV Ms, 3, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) (funcs 0 (funcs 1 u)) [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcmp := runCmpNeq Ms 3 orig (funcs 1 u) [] (funcs 0 (funcs 1 u)) u hne
    have hbeq3 : ((3 : Fin 6) == 1) = false := by decide
    simp only [hbeq3, Bool.false_eq_true, ↓reduceIte] at hcmp
    have hcandLen : (funcs 1 u).length ≤ (Qpoly Ms).eval orig.length := funcs_len_le_Q Ms 1 huorig
    have hchkLen : (funcs 0 (funcs 1 u)).length ≤ (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) :=
      funcs_len_le_Q Ms 0 hcandLen
    have hremLen := cmpRem_len (funcs 0 (funcs 1 u)) u
    have hfin := runFinish Ms orig (cmpRem (funcs 0 (funcs 1 u)) u).2 (funcs 1 u)
      (cmpRem (funcs 0 (funcs 1 u)) u).1 true
      (le_trans hremLen.2 huorig) hcandLen (le_trans hremLen.1 hchkLen)
    have hall := evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms
      (evalTrans Ms hcall2 (step1 Ms hafter2)) hcall3) (step1 Ms hafter3)) hcmp) hfin
    refine evalMono Ms (by simpa [startSite, outStr] using hall) ?_
    have ht2 : (Ms 1).time.eval u.length ≤ (Pmax Ms).eval orig.length := time_le_Pmax Ms 1 huorig
    have ht3 : (Ms 0).time.eval (funcs 1 u).length ≤ (Pmax Ms).eval ((Qpoly Ms).eval orig.length) :=
      time_le_Pmax Ms 0 hcandLen
    have hR : (Rpoly Ms).eval orig.length =
        5 * (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) +
        8 * (Qpoly Ms).eval orig.length +
        (Pmax Ms).eval ((Qpoly Ms).eval orig.length) +
        2 * (Pmax Ms).eval orig.length +
        8 * orig.length + 30 := by
      simp [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_comp]
    omega

private def runIterEq (orig u : Bits) (side : Bool) (huorig : u.length ≤ orig.length)
    (heq : (if side = false then funcs 2 (funcs 3 u) else funcs 0 (funcs 1 u)) = u) :
    let startSite : Fin 6 := if side = false then 0 else 2
    let nextSite : Fin 6 := if side = false then 2 else 0
    let nextU : Bits := if side = false then funcs 3 u else funcs 1 u
    StateTransition.EvalsToInTime (tm Ms).step
      ⟨some (.inr .clearDst), (initSubV Ms, startSite, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig u [] [] [] [])⟩
      (some ⟨some (.inr .clearDst), (initSubV Ms, nextSite, none, none),
        mkStk Ms (emptySubS Ms) (mkHost orig nextU [] [] [] [])⟩)
      ((Rpoly Ms).eval orig.length) := by
  intro startSite nextSite nextU
  cases side with
  | false =>
    simp only [↓reduceIte] at heq
    have hcall0 := runCallSub Ms 0 (mkHost orig u [] [] [] []) rfl
    have hupd0 : Function.update (mkHost orig u [] [] [] []) HostK.cand (funcs 3 u) =
        mkHost orig u (funcs 3 u) [] [] [] := by funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall0
    rw [hupd0] at hcall0
    have hafter0 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 0, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) [] [] [])⟩ =
        some ⟨some (.inr .clearDst), (initSubV Ms, 1, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) [] [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcall1 := runCallSub Ms 1 (mkHost orig u (funcs 3 u) [] [] []) rfl
    have hupd1 : Function.update (mkHost orig u (funcs 3 u) [] [] []) HostK.chk
        (funcs 2 (funcs 3 u)) = mkHost orig u (funcs 3 u) (funcs 2 (funcs 3 u)) [] [] := by
      funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall1
    rw [hupd1, heq] at hcall1
    have hafter1 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 1, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) u [] [])⟩ =
        some ⟨some (.inr .cmpLoop), (initSubV Ms, 1, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 3 u) u [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcmp := runCmpEq Ms 1 orig (funcs 3 u) [] u
    have hm1 := runMoveCand1 Ms 1 orig (funcs 3 u) [] []
    simp only [List.append_nil] at hm1
    have hm2 := runMoveCand2 Ms 1 orig [] [] (funcs 3 u).reverse
    simp only [beq_self_eq_true, ↓reduceIte, List.reverse_reverse, List.append_nil,
      List.length_reverse] at hm2
    have hall := evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms
      (evalTrans Ms hcall0 (step1 Ms hafter0)) hcall1) (step1 Ms hafter1)) hcmp) hm1) hm2
    refine evalMono Ms (by simpa [startSite, nextSite, nextU] using hall) ?_
    have hcandLen : (funcs 3 u).length ≤ (Qpoly Ms).eval orig.length := funcs_len_le_Q Ms 3 huorig
    have ht0 : (Ms 3).time.eval u.length ≤ (Pmax Ms).eval orig.length := time_le_Pmax Ms 3 huorig
    have ht1 : (Ms 2).time.eval (funcs 3 u).length ≤ (Pmax Ms).eval ((Qpoly Ms).eval orig.length) :=
      time_le_Pmax Ms 2 hcandLen
    have hR : (Rpoly Ms).eval orig.length =
        5 * (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) +
        8 * (Qpoly Ms).eval orig.length +
        (Pmax Ms).eval ((Qpoly Ms).eval orig.length) +
        2 * (Pmax Ms).eval orig.length +
        8 * orig.length + 30 := by
      simp [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_comp]
    omega
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte] at heq
    have hcall2 := runCallSub Ms 2 (mkHost orig u [] [] [] []) rfl
    have hupd2 : Function.update (mkHost orig u [] [] [] []) HostK.cand (funcs 1 u) =
        mkHost orig u (funcs 1 u) [] [] [] := by funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall2
    rw [hupd2] at hcall2
    have hafter2 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 2, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) [] [] [])⟩ =
        some ⟨some (.inr .clearDst), (initSubV Ms, 3, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) [] [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcall3 := runCallSub Ms 3 (mkHost orig u (funcs 1 u) [] [] []) rfl
    have hupd3 : Function.update (mkHost orig u (funcs 1 u) [] [] []) HostK.chk
        (funcs 0 (funcs 1 u)) = mkHost orig u (funcs 1 u) (funcs 0 (funcs 1 u)) [] [] := by
      funext hk; cases hk <;> rfl
    simp only [siteSrc, siteDst, siteSub, mkHost, List.length_nil] at hcall3
    rw [hupd3, heq] at hcall3
    have hafter3 : (tm Ms).step
        ⟨some (.inr .afterCall), (initSubV Ms, 3, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) u [] [])⟩ =
        some ⟨some (.inr .cmpLoop), (initSubV Ms, 3, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u (funcs 1 u) u [] [])⟩ := by
      rw [step_eq]; simp [prog, stepAux_branchFin6, TM2.stepAux]; rfl
    have hcmp := runCmpEq Ms 3 orig (funcs 1 u) [] u
    have hm1 := runMoveCand1 Ms 3 orig (funcs 1 u) [] []
    simp only [List.append_nil] at hm1
    have hm2 := runMoveCand2 Ms 3 orig [] [] (funcs 1 u).reverse
    have hbeq3 : ((3 : Fin 6) == 1) = false := by decide
    simp only [hbeq3, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse, List.append_nil,
      List.length_reverse] at hm2
    have hall := evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms (evalTrans Ms
      (evalTrans Ms hcall2 (step1 Ms hafter2)) hcall3) (step1 Ms hafter3)) hcmp) hm1) hm2
    refine evalMono Ms (by simpa [startSite, nextSite, nextU] using hall) ?_
    have hcandLen : (funcs 1 u).length ≤ (Qpoly Ms).eval orig.length := funcs_len_le_Q Ms 1 huorig
    have ht2 : (Ms 1).time.eval u.length ≤ (Pmax Ms).eval orig.length := time_le_Pmax Ms 1 huorig
    have ht3 : (Ms 0).time.eval (funcs 1 u).length ≤ (Pmax Ms).eval ((Qpoly Ms).eval orig.length) :=
      time_le_Pmax Ms 0 hcandLen
    have hR : (Rpoly Ms).eval orig.length =
        5 * (Qpoly Ms).eval ((Qpoly Ms).eval orig.length) +
        8 * (Qpoly Ms).eval orig.length +
        (Pmax Ms).eval ((Qpoly Ms).eval orig.length) +
        2 * (Pmax Ms).eval orig.length +
        8 * orig.length + 30 := by
      simp [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_comp]
    omega

private def runLoop (hflen : ∀ x, x.length < (funcs 0 x).length)
    (hhlen : ∀ y, y.length < (funcs 2 y).length)
    (orig : Bits) :
    ∀ (fuel : ℕ) (side : Bool) (u : Bits),
      u.length ≤ fuel → u.length ≤ orig.length →
      let startSite : Fin 6 := if side = false then 0 else 2
      let resSide : Bool := chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) fuel side u
      let outStr : Bits := if resSide = false then funcs 0 orig else funcs 3 orig
      StateTransition.EvalsToInTime (tm Ms).step
        ⟨some (.inr .clearDst), (initSubV Ms, startSite, none, none),
          mkStk Ms (emptySubS Ms) (mkHost orig u [] [] [] [])⟩
        (some (haltList (tm Ms) outStr))
        ((fuel + 2) * (Rpoly Ms).eval orig.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro side u hu0 huorig
    have hne : (if side = false then funcs 2 (funcs 3 u) else funcs 0 (funcs 1 u)) ≠ u := by
      cases side with
      | false =>
        simp only [↓reduceIte]; intro heq; have := hhlen (funcs 3 u); rw [heq] at this; omega
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]; intro heq; have := hflen (funcs 1 u); rw [heq] at this; omega
    cases side
    · exact runIterNeq Ms orig u false huorig hne
    · exact runIterNeq Ms orig u true huorig hne
  | succ fuel ih =>
    intro side u hufuel huorig
    by_cases hchk : (if side = false then funcs 2 (funcs 3 u) else funcs 0 (funcs 1 u)) = u
    · have hstep := runIterEq Ms orig u side huorig hchk
      cases side with
      | false =>
        simp only [↓reduceIte] at hchk
        have hlt : (funcs 3 u).length < u.length := by
          have := hhlen (funcs 3 u); rwa [hchk] at this
        have hrest := ih true (funcs 3 u) (by omega) (by omega)
        have hres : chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) (fuel + 1) false u =
            chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) fuel true (funcs 3 u) := by
          simp [chainEndFuel, hchk]
        have hcomb := evalTrans Ms (by simpa using hstep) (by simpa using hrest)
        exact evalMono Ms (by simpa [hres] using hcomb) (by ring_nf; omega)
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte] at hchk
        have hlt : (funcs 1 u).length < u.length := by
          have := hflen (funcs 1 u); rwa [hchk] at this
        have hrest := ih false (funcs 1 u) (by omega) (by omega)
        have hres : chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) (fuel + 1) true u =
            chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) fuel false (funcs 1 u) := by
          simp [chainEndFuel, hchk]
        have hcomb := evalTrans Ms (by simpa using hstep) (by simpa using hrest)
        exact evalMono Ms (by simpa [hres] using hcomb) (by ring_nf; omega)
    · have hfin := runIterNeq Ms orig u side huorig hchk
      have hres : chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) (fuel + 1) side u = side := by
        cases side with
        | false => simp only [↓reduceIte] at hchk; simp [chainEndFuel, hchk]
        | true => simp only [Bool.true_eq_false, ↓reduceIte] at hchk; simp [chainEndFuel, hchk]
      refine evalMono Ms (by simpa [hres] using hfin) ?_
      exact Nat.mul_le_mul_right _ (by omega)

private def main_run (hflen : ∀ x, x.length < (funcs 0 x).length)
    (hhlen : ∀ y, y.length < (funcs 2 y).length)
    (x : Bits) :
    TM2OutputsInTime (tm Ms) (List.map (Equiv.refl Bool).invFun x)
      (some (List.map (Equiv.refl Bool).invFun (eFun (funcs 0) (funcs 1) (funcs 2) (funcs 3) x)))
      ((totalTimePoly Ms).eval x.length) := by
  have hmap_in : (List.map (Equiv.refl Bool).invFun x : List ((tm Ms).Γ (tm Ms).k₀)) =
      (x : List ((tm Ms).Γ (tm Ms).k₀)) := List.map_id _
  have hmap_out : (List.map (Equiv.refl Bool).invFun (eFun (funcs 0) (funcs 1) (funcs 2) (funcs 3) x) :
      List ((tm Ms).Γ (tm Ms).k₁)) =
      ((eFun (funcs 0) (funcs 1) (funcs 2) (funcs 3) x) : List ((tm Ms).Γ (tm Ms).k₁)) := List.map_id _
  unfold TM2OutputsInTime
  simp only [Option.map_some]
  rw [hmap_in, hmap_out]
  have hinit : initList (tm Ms) x =
      ⟨some (.inr .init1), (initSubV Ms, 0, none, none),
        mkStk Ms (emptySubS Ms) (mkHost x [] [] [] [] [])⟩ := by
    simp only [initList, tm]
    congr 1; funext k
    cases k with
    | inl p => simp [mkStk, emptySubS, Function.update]
    | inr hk => cases hk <;> (simp [mkStk, mkHost, Function.update]; try rfl)
  rw [hinit]
  have hi1 := runInit1 Ms x []
  simp only [List.append_nil] at hi1
  have hi2 := runInit2 Ms x.reverse [] []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hi2
  have hloop := runLoop Ms hflen hhlen x x.length false x le_rfl le_rfl
  simp only [↓reduceIte] at hloop
  have hall := evalTrans Ms (evalTrans Ms hi1 hi2) hloop
  have heq_out : (if chainEndFuel (funcs 0) (funcs 1) (funcs 2) (funcs 3) x.length false x = false then funcs 0 x else funcs 3 x) = eFun (funcs 0) (funcs 1) (funcs 2) (funcs 3) x := rfl
  rw [heq_out] at hall
  refine evalMono Ms hall ?_
  have hT : (totalTimePoly Ms).eval x.length = (x.length + 3) * (Rpoly Ms).eval x.length := by
    simp [totalTimePoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hR_ge : 8 * x.length + 30 ≤ (Rpoly Ms).eval x.length := by
    simp only [Rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  rw [hT]
  have : (x.length + 3) * (Rpoly Ms).eval x.length =
      (Rpoly Ms).eval x.length + (x.length + 2) * (Rpoly Ms).eval x.length := by ring
  omega

private lemma poly_eFun {f gf h gh : Bits → Bits}
    (hf : poly id id f) (hgf : poly id id gf) (hh : poly id id h) (hgh : poly id id gh)
    (hflen : ∀ x, x.length < (f x).length) (hhlen : ∀ y, y.length < (h y).length) :
    poly id id (eFun f gf h gh) := by
  rcases hf with ⟨Mf⟩
  rcases hgf with ⟨Mgf⟩
  rcases hh with ⟨Mh⟩
  rcases hgh with ⟨Mgh⟩
  let funcs : Fin 4 → Bits → Bits := fun i =>
    match i with
    | ⟨0, _⟩ => f
    | ⟨1, _⟩ => gf
    | ⟨2, _⟩ => h
    | ⟨3, _⟩ => gh
  let Ms : ∀ i : Fin 4, TM2ComputableInPolyTime (id : Bits → Bits) (id : Bits → Bits) (funcs i) :=
    fun i =>
      match i with
      | ⟨0, _⟩ => Mf
      | ⟨1, _⟩ => Mgf
      | ⟨2, _⟩ => Mh
      | ⟨3, _⟩ => Mgh
  exact ⟨{
    tm := tm Ms
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTimePoly Ms
    outputsFun := fun x => main_run Ms hflen hhlen x
  }⟩

end Machine

theorem target : H2 := by
  intro A B ⟨f, gf, hf_p, hgf_p, hgf_inv, hflen, hf_red⟩ ⟨h, gh, hh_p, hgh_p, hgh_inv, hhlen, hh_red⟩
  let e : Bits ≃ Bits :=
    { toFun := eFun f gf h gh
      invFun := eInv f gf h gh
      left_inv := eInv_eFun hgf_inv hgh_inv hflen hhlen
      right_inv := eFun_eInv hgf_inv hgh_inv hflen hhlen }
  refine ⟨e, ?_, ?_, ?_⟩
  · exact poly_eFun hf_p hgf_p hh_p hgh_p hflen hhlen
  · have hsymm : (e.symm : Bits → Bits) = eFun h gh f gf := by
      funext y; exact eInv_eq_eFun_swap f gf h gh y
    rw [hsymm]
    exact poly_eFun hh_p hgh_p hf_p hgf_p hhlen hflen
  · intro x
    change x ∈ A ↔ eFun f gf h gh x ∈ B
    unfold eFun
    cases hx : endSideA f gf h gh x
    · simp only [↓reduceIte]; exact hf_red x
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hh : h (gh x) = x := h_gh_of_endSideA_true hflen hhlen x hx
      rw [hh_red (gh x), hh]

end OMA.P_wpc_berman_hartmanis_conjecture_R2_H2

theorem OMA.solution : OMA.R_wpc_berman_hartmanis_conjecture_R2.H2 :=
  OMA.P_wpc_berman_hartmanis_conjecture_R2_H2.target


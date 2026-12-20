import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1
import Mathlib

/-!
Proof of `OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H2`:
1. Every `IsPolyTime` function `List Bool × List Bool → Bool` is `Computable`.
2. Polynomial-time functions are closed under the union-pullback verifier construction.
-/

open ComplexityTheory DisjointNPPairs Computability Turing StateTransition

namespace DisjCoNPH2

/- ### Part 1: Every `IsPolyTime` function is `Computable` -/

private lemma primrec_of_bdd {β : Type*} [Primcodable β] [Inhabited β]
    (B : ℕ) (f : ℕ → β) (hf : ∀ n ≥ B, f n = default) : Primrec f := by
  let L : List β := (List.range B).map f
  have heq : f = fun n => (L[n]?).getD default := by
    funext n
    by_cases hn : n < B
    · simp [L, hn]
    · have hge : n ≥ B := by omega
      rw [hf n hge]
      have hlen : L.length ≤ n := by simp [L]; omega
      rw [List.getElem?_eq_none hlen, Option.getD_none]
  rw [heq]
  exact Primrec.option_getD.comp (Primrec.list_getElem?₁ L) (Primrec.const default)

private lemma primrec_dispatch {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    (n : ℕ) (fs : ℕ → α → β) (hfs : ∀ i < n, Primrec (fs i)) :
    Primrec (fun p : ℕ × α => if p.1 < n then fs p.1 p.2 else default) := by
  induction n with
  | zero =>
    simpa using (Primrec.const (default : β) : Primrec (fun _ : ℕ × α => default))
  | succ k ih =>
    have hih := ih (fun i hi => hfs i (Nat.lt_succ_of_lt hi))
    have hfk : Primrec (fun p : ℕ × α => fs k p.2) := (hfs k (Nat.lt_succ_self k)).comp Primrec.snd
    have heq : (fun p : ℕ × α => if p.1 < k + 1 then fs p.1 p.2 else default) =
        (fun p : ℕ × α => if p.1 = k then fs k p.2 else if p.1 < k then fs p.1 p.2 else default) := by
      funext ⟨i, a⟩
      by_cases h1 : i = k
      · subst h1; simp
      · by_cases h2 : i < k
        · have h3 : i < k + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ i < k + 1 := by omega
          simp [h1, h2, h3]
    rw [heq]
    exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const k)) hfk hih

private def setAt {α : Type*} (L : List α) (idx : ℕ) (val : α) : List α :=
  L.take idx ++ val :: L.drop (idx + 1)

private lemma primrec_setAt {α β : Type*} [Primcodable α] [Primcodable β]
    {fL : α → List β} {fi : α → ℕ} {fv : α → β}
    (hL : Primrec fL) (hi : Primrec fi) (hv : Primrec fv) :
    Primrec (fun a => setAt (fL a) (fi a) (fv a)) := by
  unfold setAt
  exact Primrec.list_append.comp (Primrec.list_take.comp hi hL)
    (Primrec.list_cons.comp hv (Primrec.list_drop.comp (Primrec.succ.comp hi) hL))

private lemma length_setAt {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length) (val : α) :
    (setAt L idx val).length = L.length := by
  unfold setAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

private lemma getElem?_setAt {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length)
    (val : α) (j : ℕ) :
    (setAt L idx val)[j]? = if j = idx then some val else L[j]? := by
  unfold setAt
  have htake : (L.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  by_cases hlt : j < idx
  · have hne : j ≠ idx := Nat.ne_of_lt hlt
    rw [if_neg hne, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · by_cases heq : j = idx
    · subst heq
      rw [if_pos rfl, List.getElem?_append_right (by omega), htake, Nat.sub_self]
      rfl
    · have hgt : idx < j := by omega
      rw [if_neg heq, List.getElem?_append_right (by omega), htake]
      obtain ⟨r, hr⟩ : ∃ r, j - idx = r + 1 := ⟨j - idx - 1, by omega⟩
      rw [hr, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1
      omega

private lemma primrec_poly_eval (p : Polynomial ℕ) : Primrec (fun m : ℕ => p.eval m) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa [Polynomial.eval_add] using Primrec.nat_add.comp hf hg
  | monomial n c =>
    have hpow : Primrec (fun m : ℕ => m ^ n) :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp .id (Primrec.const n)
    simpa [Polynomial.eval_monomial] using Primrec.nat_mul.comp (Primrec.const c) hpow

private lemma primrec_delimit : Primrec BitstringEncoding.delimit := by
  have heq : BitstringEncoding.delimit =
      fun l => l.foldr (fun b acc => true :: b :: acc) [false] := by
    funext l
    induction l with
    | nil => rfl
    | cons b t ih => simp [BitstringEncoding.delimit, ih]
  rw [heq]
  have hf : Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool) => true :: p.1 :: p.2) :=
    (Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldr (Primrec.id : Primrec (fun l : List Bool => l))
    (Primrec.const ([false] : List Bool)) hf).of_eq fun _ => rfl

private lemma primrec_bitEncode_listBool :
    Primrec (BitstringEncoding.bitEncode : List Bool → List Bool) := by
  have heq : (BitstringEncoding.bitEncode : List Bool → List Bool) =
      fun l => l.flatMap (fun b => [true, b, false]) := by
    funext l
    induction l with
    | nil => rfl
    | cons b t ih =>
      change BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t =
        [true, b, false] ++ t.flatMap (fun b => [true, b, false])
      rw [ih]
      rfl
  rw [heq]
  refine Primrec.list_flatMap .id ?_
  exact (Primrec.list_cons.comp (Primrec.const true)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [false]))).to₂

private lemma primrec_bitEncode_pair :
    Primrec (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool) := by
  have heq : (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool) =
      fun p => BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
        BitstringEncoding.bitEncode p.2 := funext fun _ => rfl
  rw [heq]
  exact Primrec.list_append.comp
    (primrec_delimit.comp (primrec_bitEncode_listBool.comp Primrec.fst))
    (primrec_bitEncode_listBool.comp Primrec.snd)

private noncomputable def stmtSyms {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} [Fintype σ] : TM2.Stmt Γ Λ σ → ∀ k, Finset (Γ k)
  | .push k' f q, k => by
      classical
      exact if h : k' = k then (h ▸ Finset.univ.image f) ∪ stmtSyms q k else stmtSyms q k
  | .peek _ _ q, k => stmtSyms q k
  | .pop _ _ q, k => stmtSyms q k
  | .load _ q, k => stmtSyms q k
  | .branch _ q₁ q₂, k => by
      classical
      exact stmtSyms q₁ k ∪ stmtSyms q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

private noncomputable def codeStepAux {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (encSym : ∀ k : K, Γ k → ℕ) (decSym : ∀ k : K, ℕ → Option (Γ k)) :
    TM2.Stmt Γ Λ σ → ℕ × List (List ℕ) → Option ℕ × ℕ × List (List ℕ)
  | .push k f q, (v, stks) =>
    let sym := if hs : v < nσ then encSym k (f (eσ.symm ⟨v, hs⟩)) else 0
    codeStepAux eK eΛ eσ encSym decSym q (v, setAt stks (eK k).val (sym :: stks.getD (eK k).val []))
  | .peek k f q, (v, stks) =>
    let v' := if hs : v < nσ then
      (eσ (f (eσ.symm ⟨v, hs⟩) ((stks.getD (eK k).val []).head?.bind (decSym k)))).val else 0
    codeStepAux eK eΛ eσ encSym decSym q (v', stks)
  | .pop k f q, (v, stks) =>
    let stk := stks.getD (eK k).val []
    let v' := if hs : v < nσ then
      (eσ (f (eσ.symm ⟨v, hs⟩) (stk.head?.bind (decSym k)))).val else 0
    codeStepAux eK eΛ eσ encSym decSym q (v', setAt stks (eK k).val stk.tail)
  | .load a q, (v, stks) =>
    let v' := if hs : v < nσ then (eσ (a (eσ.symm ⟨v, hs⟩))).val else 0
    codeStepAux eK eΛ eσ encSym decSym q (v', stks)
  | .branch f q₁ q₂, (v, stks) =>
    let b := if hs : v < nσ then f (eσ.symm ⟨v, hs⟩) else false
    if b then codeStepAux eK eΛ eσ encSym decSym q₁ (v, stks)
    else codeStepAux eK eΛ eσ encSym decSym q₂ (v, stks)
  | .goto f, (v, stks) =>
    let l' := if hs : v < nσ then (eΛ (f (eσ.symm ⟨v, hs⟩))).val else 0
    (some l', v, stks)
  | .halt, (v, stks) => (none, v, stks)

private lemma isPolyTime_computable
    (R : List Bool × List Bool → Bool) (hR : IsPolyTime R) : Computable R := by
  classical
  obtain ⟨M⟩ := hR
  let tm := M.tm
  let : DecidableEq tm.K := tm.kDecidableEq
  let : Fintype tm.K := tm.kFin
  let : Fintype tm.Λ := tm.ΛFin
  let : Fintype tm.σ := tm.σFin
  let : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  let reachSyms : ∀ k : tm.K, Finset (tm.Γ k) := fun k =>
    (Finset.univ.biUnion fun l => stmtSyms (tm.m l) k) ∪
    (if h : k = tm.k₀ then h ▸ (Finset.univ : Finset (tm.Γ tm.k₀)) else ∅) ∪
    (if h : k = tm.k₁ then h ▸ ((Finset.univ : Finset Bool).image M.outputAlphabet.symm) else ∅)
  let InReach (S : ∀ k : tm.K, List (tm.Γ k)) : Prop :=
    ∀ k x, x ∈ S k → x ∈ reachSyms k
  have hstmt_sub : ∀ l k, stmtSyms (tm.m l) k ⊆ reachSyms k := by
    intro l k x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩))
  let nK := Fintype.card tm.K
  let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ
  let eK : tm.K ≃ Fin nK := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin nΛ := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin nσ := Fintype.equivFin tm.σ
  let nG : tm.K → ℕ := fun k => (reachSyms k).card
  let eΓ : ∀ k : tm.K, ↥(reachSyms k) ≃ Fin (nG k) := fun k =>
    (Fintype.equivFin ↥(reachSyms k)).trans (finCongr (Fintype.card_coe (reachSyms k)))
  let encSym : ∀ k : tm.K, tm.Γ k → ℕ := fun k x =>
    if h : x ∈ reachSyms k then (eΓ k ⟨x, h⟩).val else 0
  let decSym : ∀ k : tm.K, ℕ → Option (tm.Γ k) := fun k i =>
    if h : i < nG k then some ((eΓ k).symm ⟨i, h⟩).val else none
  have hdec_enc : ∀ k x, x ∈ reachSyms k → decSym k (encSym k x) = some x := by
    intro k x hx
    dsimp only [encSym, decSym]
    rw [dif_pos hx, dif_pos (eΓ k ⟨x, hx⟩).isLt]
    simp
  let encStks : (∀ k : tm.K, List (tm.Γ k)) → List (List ℕ) := fun S =>
    List.ofFn (fun i : Fin nK => (S (eK.symm i)).map (encSym (eK.symm i)))
  let encCfg : tm.Cfg → Option ℕ × ℕ × List (List ℕ) := fun c =>
    (c.l.map (fun l => (eΛ l).val), (eσ c.var).val, encStks c.stk)
  have hencStks_getD : ∀ S k, (encStks S).getD (eK k).val [] = (S k).map (encSym k) := by
    intro S k
    rw [List.getD_eq_getElem?_getD]
    dsimp only [encStks]
    rw [List.getElem?_ofFn, dif_pos (eK k).isLt]
    simp only [Option.getD_some]
    have hdep : ∀ k' : tm.K, k' = k → (S k').map (encSym k') = (S k).map (encSym k) := by
      rintro _ rfl; rfl
    exact hdep _ (eK.symm_apply_apply k)
  have hencStks_update : ∀ S k xs,
      encStks (Function.update S k xs) = setAt (encStks S) (eK k).val (xs.map (encSym k)) := by
    intro S k xs
    have hlen1 : (encStks (Function.update S k xs)).length = nK := List.length_ofFn
    have hlen2 : (setAt (encStks S) (eK k).val (xs.map (encSym k))).length = nK := by
      rw [length_setAt _ (by simp [encStks]), List.length_ofFn]
    apply List.ext_getElem?
    intro j
    rw [getElem?_setAt _ (by simp [encStks])]
    by_cases hj : j < nK
    · dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_pos hj, List.getElem?_ofFn, dif_pos hj]
      by_cases hjk : j = (eK k).val
      · rw [if_pos hjk]
        have heqk : eK.symm ⟨j, hj⟩ = k := by
          have : (⟨j, hj⟩ : Fin nK) = eK k := Fin.ext hjk
          rw [this, Equiv.symm_apply_apply]
        subst heqk
        simp
      · rw [if_neg hjk]
        have hnek : eK.symm ⟨j, hj⟩ ≠ k := by
          intro h
          apply hjk
          have := congrArg eK h
          simpa using congrArg Fin.val this
        simp [Function.update, hnek]
    · have hne : j ≠ (eK k).val := fun h => hj (h ▸ (eK k).isLt)
      rw [if_neg hne]
      dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_neg hj, List.getElem?_ofFn, dif_neg hj]
  let stepAuxCode := codeStepAux eK eΛ eσ encSym decSym
  have hcodeStepAux_primrec : ∀ q, Primrec (stepAuxCode q) := by
    intro q
    induction q with
    | push k f q ih =>
      have hf : Primrec (fun v : ℕ => if hs : v < nσ then encSym k (f (eσ.symm ⟨v, hs⟩)) else 0) :=
        primrec_of_bdd nσ _ (fun n hn => dif_neg (by omega))
      have hstk : Primrec (fun p : ℕ × List (List ℕ) => p.2.getD (eK k).val []) :=
        (Primrec.list_getD ([] : List ℕ)).comp Primrec.snd (Primrec.const (eK k).val)
      have hupd : Primrec (fun p : ℕ × List (List ℕ) =>
          setAt p.2 (eK k).val ((if hs : p.1 < nσ then encSym k (f (eσ.symm ⟨p.1, hs⟩)) else 0) ::
            p.2.getD (eK k).val [])) :=
        primrec_setAt Primrec.snd (Primrec.const (eK k).val)
          (Primrec.list_cons.comp (hf.comp Primrec.fst) hstk)
      exact (ih.comp (Primrec.pair Primrec.fst hupd)).of_eq fun ⟨v, stks⟩ => rfl
    | peek k f q ih =>
      let B := nσ * (nG k + 1)
      let g : ℕ → ℕ := fun code =>
        let s := code / (nG k + 1)
        let r := code % (nG k + 1)
        if hs : s < nσ then
          let o : Option (tm.Γ k) := if r = 0 then none else decSym k (r - 1)
          (eσ (f (eσ.symm ⟨s, hs⟩) o)).val
        else 0
      have hg : Primrec g := primrec_of_bdd B g (fun n hn => by
        dsimp only [g]
        have hs : ¬ n / (nG k + 1) < nσ := by
          intro hlt
          have := Nat.div_add_mod n (nG k + 1)
          have := Nat.mod_lt n (Nat.succ_pos (nG k))
          have : n < nσ * (nG k + 1) := by nlinarith
          omega
        exact dif_neg hs)
      have hidx : Primrec (fun p : ℕ × List (List ℕ) =>
          p.1 * (nG k + 1) +
            Option.casesOn (motive := fun _ => ℕ) ((p.2.getD (eK k).val []).head?) 0
              (fun i => if i < nG k then i + 1 else 0)) := by
        have hhead : Primrec (fun p : ℕ × List (List ℕ) => (p.2.getD (eK k).val []).head?) :=
          Primrec.list_head?.comp ((Primrec.list_getD []).comp Primrec.snd (Primrec.const (eK k).val))
        have hopt : Primrec (fun p : ℕ × List (List ℕ) =>
            Option.casesOn (motive := fun _ => ℕ) ((p.2.getD (eK k).val []).head?) 0
              (fun i => if i < nG k then i + 1 else 0)) := by
          refine Primrec.option_casesOn hhead (Primrec.const 0) ?_
          exact (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const (nG k)))
            (Primrec.succ.comp Primrec.snd) (Primrec.const 0)).to₂
        exact Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const (nG k + 1))) hopt
      have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
          if hs : p.1 < nσ then
            (eσ (f (eσ.symm ⟨p.1, hs⟩) (((p.2.getD (eK k).val []).head?).bind (decSym k)))).val
          else 0) := by
        have heq : (fun p : ℕ × List (List ℕ) =>
            if hs : p.1 < nσ then
              (eσ (f (eσ.symm ⟨p.1, hs⟩) (((p.2.getD (eK k).val []).head?).bind (decSym k)))).val
            else 0) = fun p => g (p.1 * (nG k + 1) +
              Option.casesOn (motive := fun _ => ℕ) ((p.2.getD (eK k).val []).head?) 0
                (fun i => if i < nG k then i + 1 else 0)) := by
          funext ⟨v, stks⟩
          let r : ℕ := Option.casesOn (motive := fun _ => ℕ) ((stks.getD (eK k).val []).head?) 0
            (fun i => if i < nG k then i + 1 else 0)
          have hr : r < nG k + 1 := by
            dsimp only [r]
            cases (stks.getD (eK k).val []).head? with
            | none => dsimp only; omega
            | some i => dsimp only; split_ifs <;> omega
          have hdiv : (v * (nG k + 1) + r) / (nG k + 1) = v := by
            rw [mul_comm v, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hr, add_zero]
          have hmod : (v * (nG k + 1) + r) % (nG k + 1) = r := by
            rw [mul_comm v, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          dsimp only [g]
          rw [hdiv, hmod]
          by_cases hs : v < nσ
          · rw [dif_pos hs, dif_pos hs]
            congr 3
            have hopt_eq : ∀ o : Option ℕ, o.bind (decSym k) =
                if Option.casesOn (motive := fun _ => ℕ) o 0 (fun i => if i < nG k then i + 1 else 0) = 0
                then none
                else decSym k (Option.casesOn (motive := fun _ => ℕ) o 0
                  (fun i => if i < nG k then i + 1 else 0) - 1) := by
              intro o
              cases o with
              | none => rfl
              | some i =>
                dsimp only
                by_cases hi : i < nG k
                · simp [hi]
                · simp [hi, decSym]
            exact hopt_eq _
          · rw [dif_neg hs, dif_neg hs]
        rw [heq]
        exact hg.comp hidx
      exact (ih.comp (Primrec.pair hv' Primrec.snd)).of_eq fun ⟨v, stks⟩ => rfl
    | pop k f q ih =>
      let B := nσ * (nG k + 1)
      let g : ℕ → ℕ := fun code =>
        let s := code / (nG k + 1)
        let r := code % (nG k + 1)
        if hs : s < nσ then
          let o : Option (tm.Γ k) := if r = 0 then none else decSym k (r - 1)
          (eσ (f (eσ.symm ⟨s, hs⟩) o)).val
        else 0
      have hg : Primrec g := primrec_of_bdd B g (fun n hn => by
        dsimp only [g]
        have hs : ¬ n / (nG k + 1) < nσ := by
          intro hlt
          have := Nat.div_add_mod n (nG k + 1)
          have := Nat.mod_lt n (Nat.succ_pos (nG k))
          have : n < nσ * (nG k + 1) := by nlinarith
          omega
        exact dif_neg hs)
      have hstk : Primrec (fun p : ℕ × List (List ℕ) => p.2.getD (eK k).val []) :=
        (Primrec.list_getD []).comp Primrec.snd (Primrec.const (eK k).val)
      have hhead : Primrec (fun p : ℕ × List (List ℕ) => (p.2.getD (eK k).val []).head?) :=
        Primrec.list_head?.comp hstk
      have hidx : Primrec (fun p : ℕ × List (List ℕ) =>
          p.1 * (nG k + 1) +
            Option.casesOn (motive := fun _ => ℕ) ((p.2.getD (eK k).val []).head?) 0
              (fun i => if i < nG k then i + 1 else 0)) := by
        have hopt : Primrec (fun p : ℕ × List (List ℕ) =>
            Option.casesOn (motive := fun _ => ℕ) ((p.2.getD (eK k).val []).head?) 0
              (fun i => if i < nG k then i + 1 else 0)) := by
          refine Primrec.option_casesOn hhead (Primrec.const 0) ?_
          exact (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const (nG k)))
            (Primrec.succ.comp Primrec.snd) (Primrec.const 0)).to₂
        exact Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const (nG k + 1))) hopt
      have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
          if hs : p.1 < nσ then
            (eσ (f (eσ.symm ⟨p.1, hs⟩) (((p.2.getD (eK k).val []).head?).bind (decSym k)))).val
          else 0) := by
        have heq : (fun p : ℕ × List (List ℕ) =>
            if hs : p.1 < nσ then
              (eσ (f (eσ.symm ⟨p.1, hs⟩) (((p.2.getD (eK k).val []).head?).bind (decSym k)))).val
            else 0) = fun p => g (p.1 * (nG k + 1) +
              Option.casesOn (motive := fun _ => ℕ) ((p.2.getD (eK k).val []).head?) 0
                (fun i => if i < nG k then i + 1 else 0)) := by
          funext ⟨v, stks⟩
          let r : ℕ := Option.casesOn (motive := fun _ => ℕ) ((stks.getD (eK k).val []).head?) 0
            (fun i => if i < nG k then i + 1 else 0)
          have hr : r < nG k + 1 := by
            dsimp only [r]
            cases (stks.getD (eK k).val []).head? with
            | none => dsimp only; omega
            | some i => dsimp only; split_ifs <;> omega
          have hdiv : (v * (nG k + 1) + r) / (nG k + 1) = v := by
            rw [mul_comm v, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hr, add_zero]
          have hmod : (v * (nG k + 1) + r) % (nG k + 1) = r := by
            rw [mul_comm v, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          dsimp only [g]
          rw [hdiv, hmod]
          by_cases hs : v < nσ
          · rw [dif_pos hs, dif_pos hs]
            congr 3
            have hopt_eq : ∀ o : Option ℕ, o.bind (decSym k) =
                if Option.casesOn (motive := fun _ => ℕ) o 0 (fun i => if i < nG k then i + 1 else 0) = 0
                then none
                else decSym k (Option.casesOn (motive := fun _ => ℕ) o 0
                  (fun i => if i < nG k then i + 1 else 0) - 1) := by
              intro o
              cases o with
              | none => rfl
              | some i =>
                dsimp only
                by_cases hi : i < nG k
                · simp [hi]
                · simp [hi, decSym]
            exact hopt_eq _
          · rw [dif_neg hs, dif_neg hs]
        rw [heq]
        exact hg.comp hidx
      have hupd : Primrec (fun p : ℕ × List (List ℕ) =>
          setAt p.2 (eK k).val (p.2.getD (eK k).val []).tail) :=
        primrec_setAt Primrec.snd (Primrec.const (eK k).val) (Primrec.list_tail.comp hstk)
      exact (ih.comp (Primrec.pair hv' hupd)).of_eq fun ⟨v, stks⟩ => rfl
    | load a q ih =>
      have ha : Primrec (fun v : ℕ => if hs : v < nσ then (eσ (a (eσ.symm ⟨v, hs⟩))).val else 0) :=
        primrec_of_bdd nσ _ (fun n hn => dif_neg (by omega))
      exact (ih.comp (Primrec.pair (ha.comp Primrec.fst) Primrec.snd)).of_eq fun ⟨v, stks⟩ => rfl
    | branch f q₁ q₂ ih₁ ih₂ =>
      have hf : Primrec (fun v : ℕ => if hs : v < nσ then f (eσ.symm ⟨v, hs⟩) else false) :=
        primrec_of_bdd nσ _ (fun n hn => dif_neg (by omega))
      exact (Primrec.cond (hf.comp Primrec.fst) ih₁ ih₂).of_eq fun ⟨v, stks⟩ => by
        dsimp only [stepAuxCode, codeStepAux]
        split_ifs <;> simp_all
    | goto f =>
      have hf : Primrec (fun v : ℕ => if hs : v < nσ then (eΛ (f (eσ.symm ⟨v, hs⟩))).val else 0) :=
        primrec_of_bdd nσ _ (fun n hn => dif_neg (by omega))
      exact (Primrec.pair (Primrec.option_some.comp (hf.comp Primrec.fst))
        (Primrec.pair Primrec.fst Primrec.snd)).of_eq fun ⟨v, stks⟩ => rfl
    | halt =>
      exact (Primrec.pair (Primrec.const none) (Primrec.pair Primrec.fst Primrec.snd)).of_eq
        fun ⟨v, stks⟩ => rfl
  have hcodeStepAux_sound : ∀ q (hq : ∀ k, stmtSyms q k ⊆ reachSyms k) (v : tm.σ)
      (S : ∀ k : tm.K, List (tm.Γ k)), InReach S →
      stepAuxCode q ((eσ v).val, encStks S) = encCfg (TM2.stepAux q v S) ∧
        InReach (TM2.stepAux q v S).stk := by
    intro q
    induction q with
    | push k f q ih =>
      intro hq v S hS
      have hfk : f v ∈ reachSyms k := by
        apply hq k
        simp only [stmtSyms, dite_true]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      have hq' : ∀ k', stmtSyms q k' ⊆ reachSyms k' := by
        intro k' x hx
        apply hq k'
        simp only [stmtSyms]
        split_ifs
        · exact Finset.mem_union_right _ hx
        · exact hx
      have hS' : InReach (Function.update S k (f v :: S k)) := by
        intro k' x hx
        by_cases hk : k' = k
        · subst hk
          simp only [Function.update_self, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hfk
          · exact hS k' x hx
        · simp only [Function.update_of_ne hk] at hx
          exact hS k' x hx
      have heq_stks : setAt (encStks S) (eK k).val
          ((if hs : (eσ v).val < nσ then encSym k (f (eσ.symm ⟨(eσ v).val, hs⟩)) else 0) ::
            (encStks S).getD (eK k).val []) =
          encStks (Function.update S k (f v :: S k)) := by
        rw [dif_pos (eσ v).isLt, Equiv.symm_apply_apply, hencStks_getD, hencStks_update]
        rfl
      dsimp only [stepAuxCode, codeStepAux, TM2.stepAux]
      rw [heq_stks]
      exact ih hq' v _ hS'
    | peek k f q ih =>
      intro hq v S hS
      have hhead : ((encStks S).getD (eK k).val []).head?.bind (decSym k) = (S k).head? := by
        rw [hencStks_getD]
        cases hSk : S k with
        | nil => rfl
        | cons x xs =>
          simp only [List.map_cons, List.head?_cons, Option.bind_some]
          exact hdec_enc k x (hS k x (by simp [hSk]))
      dsimp only [stepAuxCode, codeStepAux, TM2.stepAux]
      rw [dif_pos (eσ v).isLt, Equiv.symm_apply_apply, hhead]
      exact ih hq (f v (S k).head?) S hS
    | pop k f q ih =>
      intro hq v S hS
      have hhead : ((encStks S).getD (eK k).val []).head?.bind (decSym k) = (S k).head? := by
        rw [hencStks_getD]
        cases hSk : S k with
        | nil => rfl
        | cons x xs =>
          simp only [List.map_cons, List.head?_cons, Option.bind_some]
          exact hdec_enc k x (hS k x (by simp [hSk]))
      have hS' : InReach (Function.update S k (S k).tail) := by
        intro k' x hx
        by_cases hk : k' = k
        · subst hk
          simp only [Function.update_self] at hx
          exact hS k' x (List.mem_of_mem_tail hx)
        · simp only [Function.update_of_ne hk] at hx
          exact hS k' x hx
      have htail : setAt (encStks S) (eK k).val ((encStks S).getD (eK k).val []).tail =
          encStks (Function.update S k (S k).tail) := by
        rw [hencStks_getD, ← List.map_tail, hencStks_update]
      dsimp only [stepAuxCode, codeStepAux, TM2.stepAux]
      rw [dif_pos (eσ v).isLt, Equiv.symm_apply_apply, hhead, htail]
      exact ih hq (f v (S k).head?) _ hS'
    | load a q ih =>
      intro hq v S hS
      dsimp only [stepAuxCode, codeStepAux, TM2.stepAux]
      rw [dif_pos (eσ v).isLt, Equiv.symm_apply_apply]
      exact ih hq (a v) S hS
    | branch f q₁ q₂ ih₁ ih₂ =>
      intro hq v S hS
      have hq₁ : ∀ k, stmtSyms q₁ k ⊆ reachSyms k :=
        fun k x hx => hq k (Finset.mem_union_left _ hx)
      have hq₂ : ∀ k, stmtSyms q₂ k ⊆ reachSyms k :=
        fun k x hx => hq k (Finset.mem_union_right _ hx)
      dsimp only [stepAuxCode, codeStepAux, TM2.stepAux]
      rw [dif_pos (eσ v).isLt, Equiv.symm_apply_apply]
      cases hfv : f v
      · simpa [hfv] using ih₂ hq₂ v S hS
      · simpa [hfv] using ih₁ hq₁ v S hS
    | goto f =>
      intro _ v S hS
      dsimp only [stepAuxCode, codeStepAux, TM2.stepAux, encCfg]
      rw [dif_pos (eσ v).isLt, Equiv.symm_apply_apply]
      exact ⟨rfl, hS⟩
    | halt =>
      intro _ v S hS
      exact ⟨rfl, hS⟩
  let stickyStep : Option ℕ × ℕ × List (List ℕ) → Option ℕ × ℕ × List (List ℕ) := fun c =>
    match c.1 with
    | none => c
    | some l => if hl : l < nΛ then stepAuxCode (tm.m (eΛ.symm ⟨l, hl⟩)) c.2 else c
  have hsticky_primrec : Primrec stickyStep := by
    let fs : ℕ → ℕ × List (List ℕ) → Option ℕ × ℕ × List (List ℕ) := fun i x =>
      if hi : i < nΛ then stepAuxCode (tm.m (eΛ.symm ⟨i, hi⟩)) x else (none, 0, [])
    have hdisp : Primrec (fun p : ℕ × (ℕ × List (List ℕ)) =>
        if p.1 < nΛ then fs p.1 p.2 else (none, 0, [])) := by
      refine primrec_dispatch nΛ fs (fun i hi => ?_)
      have heq : fs i = stepAuxCode (tm.m (eΛ.symm ⟨i, hi⟩)) := by
        funext x; exact dif_pos hi
      rw [heq]
      exact hcodeStepAux_primrec _
    have hbody : Primrec₂ (fun (c : Option ℕ × ℕ × List (List ℕ)) (l : ℕ) =>
        if l < nΛ then (if l < nΛ then fs l c.2 else (none, 0, [])) else c) := by
      refine (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const nΛ))
        (hdisp.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
        Primrec.fst).to₂
    refine (Primrec.option_casesOn Primrec.fst .id hbody).of_eq ?_
    rintro ⟨_ | l, st⟩
    · rfl
    · dsimp only [stickyStep, fs]
      by_cases hl : l < nΛ
      · simp [hl]
      · simp [hl]
  have hsticky_step : ∀ c : tm.Cfg, InReach c.stk →
      match tm.step c with
      | none => stickyStep (encCfg c) = encCfg c
      | some c' => stickyStep (encCfg c) = encCfg c' ∧ InReach c'.stk := by
    intro c hc
    cases hl : c.l with
    | none =>
      have hstep : tm.step c = none := by cases c; simp only at hl; subst hl; rfl
      rw [hstep]
      simp [stickyStep, encCfg, hl]
    | some l =>
      have hstep : tm.step c = some (TM2.stepAux (tm.m l) c.var c.stk) := by
        cases c; simp only at hl; subst hl; rfl
      rw [hstep]
      dsimp only [stickyStep, encCfg]
      rw [hl, Option.map_some]
      dsimp only
      rw [dif_pos (eΛ l).isLt, Equiv.symm_apply_apply]
      exact hcodeStepAux_sound (tm.m l) (hstmt_sub l) c.var c.stk hc
  have hsticky_evals : ∀ (steps T : ℕ) (c haltC : tm.Cfg),
      InReach c.stk → haltC.l = none →
      (flip Option.bind tm.step)^[steps] (some c) = some haltC →
      steps ≤ T →
      stickyStep^[T] (encCfg c) = encCfg haltC := by
    intro steps
    induction steps with
    | zero =>
      intro T c haltC _ hhalt heq hle
      clear hle
      simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
      subst heq
      induction T with
      | zero => rfl
      | succ t iht =>
        rw [Function.iterate_succ_apply', iht]
        dsimp only [stickyStep, encCfg]
        rw [hhalt]
        rfl
    | succ s ih =>
      intro T c haltC hc hhalt heq hle
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      rw [Function.iterate_succ_apply] at heq
      change (flip Option.bind tm.step)^[s] (tm.step c) = some haltC at heq
      have hspec := hsticky_step c hc
      cases htc : tm.step c with
      | none =>
        rw [htc] at heq
        have hnone : ∀ m, (flip Option.bind tm.step)^[m] (none : Option tm.Cfg) = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
        rw [hnone] at heq
        cases heq
      | some c' =>
        rw [htc] at heq hspec
        rw [Function.iterate_succ_apply, hspec.1]
        exact ih T' c' haltC hspec.2 hhalt heq (by omega)
  let encInit : List Bool × List Bool → Option ℕ × ℕ × List (List ℕ) := fun p =>
    let bits := BitstringEncoding.bitEncode p
    let syms := bits.map (fun b => encSym tm.k₀ (M.inputAlphabet.symm b))
    (some (eΛ tm.main).val, (eσ tm.initialState).val,
      setAt (List.replicate nK []) (eK tm.k₀).val syms)
  have hencInit_eq : ∀ p, encInit p = encCfg (initList tm
      ((BitstringEncoding.bitEncode p).map M.inputAlphabet.symm)) := by
    intro p
    dsimp only [encInit, encCfg, initList]
    simp only [Option.map_some, Prod.mk.injEq, true_and]
    apply List.ext_getElem?
    intro j
    rw [getElem?_setAt _ (by simp)]
    by_cases hj : j < nK
    · dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_pos hj]
      by_cases hjk : j = (eK tm.k₀).val
      · rw [if_pos hjk]
        have heqk : eK.symm ⟨j, hj⟩ = tm.k₀ := by
          have : (⟨j, hj⟩ : Fin nK) = eK tm.k₀ := Fin.ext hjk
          rw [this, Equiv.symm_apply_apply]
        have hdep : ∀ k' : tm.K, k' = tm.k₀ →
            List.map (encSym k') ((initList tm ((BitstringEncoding.bitEncode p).map M.inputAlphabet.symm)).stk k') =
            List.map (fun b => encSym tm.k₀ (M.inputAlphabet.symm b)) (BitstringEncoding.bitEncode p) := by
          rintro _ rfl
          simp [initList, List.map_map]
        exact congrArg some (hdep _ heqk).symm
      · rw [if_neg hjk]
        have hnek : eK.symm ⟨j, hj⟩ ≠ tm.k₀ := by
          intro h
          apply hjk
          have := congrArg eK h
          simpa using congrArg Fin.val this
        simp [hj, hnek]
    · have hne : j ≠ (eK tm.k₀).val := fun h => hj (h ▸ (eK tm.k₀).isLt)
      rw [if_neg hne, List.getElem?_replicate, if_neg hj]
      dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_neg hj]
  have hencInit_primrec : Primrec encInit := by
    have hmap : Primrec (fun p : List Bool × List Bool =>
        (BitstringEncoding.bitEncode p).map (fun b => encSym tm.k₀ (M.inputAlphabet.symm b))) := by
      refine Primrec.list_map primrec_bitEncode_pair ?_
      have hbool : Primrec (fun b : Bool => encSym tm.k₀ (M.inputAlphabet.symm b)) := by
        have heq : (fun b : Bool => encSym tm.k₀ (M.inputAlphabet.symm b)) =
            fun b => cond b (encSym tm.k₀ (M.inputAlphabet.symm true))
              (encSym tm.k₀ (M.inputAlphabet.symm false)) := by
          funext b; cases b <;> rfl
        rw [heq]
        exact Primrec.cond .id (Primrec.const _) (Primrec.const _)
      exact (hbool.comp Primrec.snd).to₂
    exact Primrec.pair (Primrec.const (some (eΛ tm.main).val))
      (Primrec.pair (Primrec.const (eσ tm.initialState).val)
        (primrec_setAt (Primrec.const (List.replicate nK [])) (Primrec.const (eK tm.k₀).val) hmap))
  let decOut : ℕ → Bool := fun i =>
    ((decSym tm.k₁ i).map M.outputAlphabet).getD false
  have hdecOut_primrec : Primrec decOut :=
    primrec_of_bdd (nG tm.k₁) decOut (fun n hn => by
      dsimp only [decOut, decSym]
      rw [dif_neg (by omega)]
      rfl)
  let runR : List Bool × List Bool → Bool := fun p =>
    let T := M.time.eval (BitstringEncoding.bitEncode p).length
    let final := stickyStep^[T] (encInit p)
    ((final.2.2.getD (eK tm.k₁).val []).head?.map decOut).getD false
  have hrunR_primrec : Primrec runR := by
    have hT : Primrec (fun p : List Bool × List Bool =>
        M.time.eval (BitstringEncoding.bitEncode p).length) :=
      (primrec_poly_eval M.time).comp (Primrec.list_length.comp primrec_bitEncode_pair)
    have hfinal : Primrec (fun p : List Bool × List Bool =>
        stickyStep^[M.time.eval (BitstringEncoding.bitEncode p).length] (encInit p)) :=
      Primrec.nat_iterate hT hencInit_primrec (hsticky_primrec.comp Primrec.snd).to₂
    have hhead : Primrec (fun p : List Bool × List Bool =>
        ((stickyStep^[M.time.eval (BitstringEncoding.bitEncode p).length] (encInit p)).2.2.getD
          (eK tm.k₁).val []).head?) :=
      Primrec.list_head?.comp
        ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp hfinal))
          (Primrec.const (eK tm.k₁).val))
    exact Primrec.option_getD.comp (Primrec.option_map₁ hdecOut_primrec |>.comp hhead)
      (Primrec.const false)
  have hrunR_eq : runR = R := by
    funext p
    have hout := M.outputsFun p
    have hinitReach : InReach (initList tm
        ((BitstringEncoding.bitEncode p).map M.inputAlphabet.symm)).stk := by
      intro k x hx
      dsimp only [initList] at hx
      split_ifs at hx with hk
      · subst hk
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
      · cases hx
    have hfinal := hsticky_evals hout.steps (M.time.eval (BitstringEncoding.bitEncode p).length)
      (initList tm ((BitstringEncoding.bitEncode p).map M.inputAlphabet.symm))
      (haltList tm ([R p].map M.outputAlphabet.symm))
      hinitReach rfl hout.evals_in_steps hout.steps_le_m
    dsimp only [runR]
    rw [hencInit_eq p, hfinal]
    dsimp only [encCfg]
    rw [hencStks_getD]
    have hhaltStk : (haltList tm ([R p].map M.outputAlphabet.symm)).stk tm.k₁ =
        [M.outputAlphabet.symm (R p)] := by
      simp [haltList]
    rw [hhaltStk]
    simp only [List.map_cons, List.map_nil, List.head?_cons, Option.map_some, Option.getD_some]
    dsimp only [decOut]
    have hmem : M.outputAlphabet.symm (R p) ∈ reachSyms tm.k₁ := by
      refine Finset.mem_union_right _ ?_
      rw [dif_pos rfl]
      exact Finset.mem_image.mpr ⟨R p, Finset.mem_univ _, rfl⟩
    rw [hdec_enc tm.k₁ _ hmem]
    simp
  rw [← hrunR_eq]
  exact hrunR_primrec.to_comp

/- ### Part 2: Generic `TM2` stack, embedding, and polynomial-time helpers -/

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evalsToInTime_step {tm : FinTM2} (c : tm.Cfg) (l : tm.Λ) (hl : c.l = some l) :
    EvalsToInTime tm.step c (some (TM2.stepAux (tm.m l) c.var c.stk)) 1 :=
  ⟨⟨1, by cases c; simp only at hl; subst hl; rfl⟩, le_rfl⟩

private def stmtMaxPush {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPush q
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stack_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update, hk]
    dsimp only [TM2.stepAux, stmtMaxPush]
    omega
  | peek k' f q ih => exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update, hk]
    dsimp only [TM2.stepAux, stmtMaxPush]
    omega
  | load a q ih => exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [TM2.stepAux, stmtMaxPush]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, stmtMaxPush]
  | halt => simp [TM2.stepAux, stmtMaxPush]

private def tmMaxPush (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l => stmtMaxPush (tm.m l))

private lemma evalsTo_stack_len {tm : FinTM2} (steps : ℕ) (c c' : tm.Cfg)
    (heq : (flip Option.bind tm.step)^[steps] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm * steps := by
  induction steps generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
    subst heq
    simp
  | succ s ih =>
    rw [Function.iterate_succ_apply] at heq
    change (flip Option.bind tm.step)^[s] (tm.step c) = some c' at heq
    cases hl : c.l with
    | none =>
      have hnone : tm.step c = none := by cases c; simp only at hl; subst hl; rfl
      rw [hnone] at heq
      have hbot : ∀ m, (flip Option.bind tm.step)^[m] (none : Option tm.Cfg) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
      rw [hbot] at heq
      cases heq
    | some l =>
      have hst : tm.step c = some (TM2.stepAux (tm.m l) c.var c.stk) := by
        cases c; simp only at hl; subst hl; rfl
      rw [hst] at heq
      have hih := ih _ heq
      have h1 := stepAux_stack_len (tm.m l) c.var c.stk k
      have h2 : stmtMaxPush (tm.m l) ≤ tmMaxPush tm := by
        let : Fintype tm.Λ := tm.ΛFin
        exact Finset.le_sup (f := fun l => stmtMaxPush (tm.m l)) (Finset.mem_univ l)
      have hmul : tmMaxPush tm * (s + 1) = tmMaxPush tm * s + tmMaxPush tm := by ring
      omega

private lemma bitEncode_listBool_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, ih]
    have h3 : (BitstringEncoding.delimit [b]).length = 3 := rfl
    omega

private lemma initList_stk_length (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  dsimp only [initList]
  split_ifs with hk
  · subst hk; rfl
  · simp

private lemma polyTime_output_length_bound {f : List Bool → List Bool}
    (Mf : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode f) :
    ∀ x : List Bool,
      3 * (f x).length ≤ 3 * x.length + tmMaxPush Mf.tm * Mf.time.eval (3 * x.length) := by
  intro x
  have hout := Mf.outputsFun x
  have hlen := evalsTo_stack_len hout.steps _ _ hout.evals_in_steps Mf.tm.k₁
  have hinit_le : ((initList Mf.tm ((BitstringEncoding.bitEncode x).map Mf.inputAlphabet.invFun)).stk
      Mf.tm.k₁).length ≤ 3 * x.length := by
    have h1 := initList_stk_length Mf.tm ((BitstringEncoding.bitEncode x).map Mf.inputAlphabet.invFun) Mf.tm.k₁
    simpa [bitEncode_listBool_length] using h1
  have hhalt : ((haltList Mf.tm ((BitstringEncoding.bitEncode (f x)).map Mf.outputAlphabet.invFun)).stk
      Mf.tm.k₁).length = 3 * (f x).length := by
    simp [haltList, bitEncode_listBool_length]
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ Mf.time.eval (3 * x.length) := by
    simpa [bitEncode_listBool_length] using hout.steps_le_m
  have hmul := Nat.mul_le_mul_left (tmMaxPush Mf.tm) hsteps
  omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/- ### Generic `TM2` sub-machine embedding -/

private def embedStmt
    {K K' : Type} {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (ιK : K → K') (hΓ : ∀ k, Γ k = Γ' (ιK k))
    (ιΛ : Λ → Λ') (lExit : Λ')
    (getS : σ' → σ) (setS : σ' → σ → σ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q =>
    .push (ιK k) (fun s' => cast (hΓ k) (f (getS s'))) (embedStmt ιK hΓ ιΛ lExit getS setS q)
  | .peek k f q =>
    .peek (ιK k) (fun s' o => setS s' (f (getS s') (o.map (cast (hΓ k).symm))))
      (embedStmt ιK hΓ ιΛ lExit getS setS q)
  | .pop k f q =>
    .pop (ιK k) (fun s' o => setS s' (f (getS s') (o.map (cast (hΓ k).symm))))
      (embedStmt ιK hΓ ιΛ lExit getS setS q)
  | .load a q =>
    .load (fun s' => setS s' (a (getS s'))) (embedStmt ιK hΓ ιΛ lExit getS setS q)
  | .branch f q₁ q₂ =>
    .branch (fun s' => f (getS s'))
      (embedStmt ιK hΓ ιΛ lExit getS setS q₁)
      (embedStmt ιK hΓ ιΛ lExit getS setS q₂)
  | .goto f => .goto (fun s' => ιΛ (f (getS s')))
  | .halt => .goto (fun _ => lExit)

private def matchStks
    {K K' : Type} {Γ : K → Type} {Γ' : K' → Type}
    (ιK : K → K') (hΓ : ∀ k, Γ k = Γ' (ιK k))
    (S : ∀ k, List (Γ k)) (S' : ∀ k', List (Γ' k')) : Prop :=
  ∀ k, S' (ιK k) = (S k).map (cast (hΓ k))

private def eqOutside
    {K K' : Type} {Γ' : K' → Type} (ιK : K → K')
    (S₁ S₂ : ∀ k', List (Γ' k')) : Prop :=
  ∀ k', (∀ k, ιK k ≠ k') → S₁ k' = S₂ k'

private lemma stepAux_embedStmt
    {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (ιK : K → K') (hιK : Function.Injective ιK) (hΓ : ∀ k, Γ k = Γ' (ιK k))
    (ιΛ : Λ → Λ') (lExit : Λ')
    (getS : σ' → σ) (setS : σ' → σ → σ')
    (hgs : ∀ s' v, getS (setS s' v) = v)
    (hss : ∀ s' v₁ v₂, setS (setS s' v₁) v₂ = setS s' v₂)
    (hsg : ∀ s', setS s' (getS s') = s')
    (q : TM2.Stmt Γ Λ σ) (v : σ) (s₀' : σ') (hv : getS s₀' = v)
    (S : ∀ k, List (Γ k)) (S' : ∀ k', List (Γ' k'))
    (hmatch : matchStks ιK hΓ S S') :
    let r := TM2.stepAux q v S
    let r' := TM2.stepAux (embedStmt ιK hΓ ιΛ lExit getS setS q) s₀' S'
    r'.l = some (r.l.elim lExit ιΛ) ∧
    r'.var = setS s₀' r.var ∧
    matchStks ιK hΓ r.stk r'.stk ∧
    eqOutside ιK S' r'.stk := by
  induction q generalizing v s₀' S S' with
  | push k f q ih =>
    have hmatch' : matchStks ιK hΓ (Function.update S k (f v :: S k))
        (Function.update S' (ιK k) (cast (hΓ k) (f (getS s₀')) :: S' (ιK k))) := by
      intro k₁
      by_cases hk : k₁ = k
      · subst hk
        simp only [Function.update_self, List.map_cons, hv, hmatch k₁]
      · have hne : ιK k₁ ≠ ιK k := fun h => hk (hιK h)
        simp only [Function.update_of_ne hk, Function.update_of_ne hne, hmatch k₁]
    have hres := ih v s₀' hv _ _ hmatch'
    refine ⟨hres.1, hres.2.1, hres.2.2.1, fun k' hk' => ?_⟩
    have h1 := hres.2.2.2 k' hk'
    rw [Function.update_of_ne (Ne.symm (hk' k))] at h1
    exact h1
  | peek k f q ih =>
    have hhead : (S' (ιK k)).head?.map (cast (hΓ k).symm) = (S k).head? := by
      rw [hmatch k]
      cases S k with
      | nil => rfl
      | cons a l =>
        simp only [List.map_cons, List.head?_cons, Option.map_some]
        congr 1
        exact cast_cast _ _ _
    have hres := ih (f v (S k).head?)
      (setS s₀' (f (getS s₀') ((S' (ιK k)).head?.map (cast (hΓ k).symm))))
      (by rw [hgs, hv, hhead]) S S' hmatch
    refine ⟨hres.1, ?_, hres.2.2.1, hres.2.2.2⟩
    dsimp only [embedStmt, TM2.stepAux]
    rw [hres.2.1, hss]
  | pop k f q ih =>
    have hhead : (S' (ιK k)).head?.map (cast (hΓ k).symm) = (S k).head? := by
      rw [hmatch k]
      cases S k with
      | nil => rfl
      | cons a l =>
        simp only [List.map_cons, List.head?_cons, Option.map_some]
        congr 1
        exact cast_cast _ _ _
    have hmatch' : matchStks ιK hΓ (Function.update S k (S k).tail)
        (Function.update S' (ιK k) (S' (ιK k)).tail) := by
      intro k₁
      by_cases hk : k₁ = k
      · subst hk
        simp only [Function.update_self, hmatch k₁, List.map_tail]
      · have hne : ιK k₁ ≠ ιK k := fun h => hk (hιK h)
        simp only [Function.update_of_ne hk, Function.update_of_ne hne, hmatch k₁]
    have hres := ih (f v (S k).head?)
      (setS s₀' (f (getS s₀') ((S' (ιK k)).head?.map (cast (hΓ k).symm))))
      (by rw [hgs, hv, hhead]) _ _ hmatch'
    refine ⟨hres.1, ?_, hres.2.2.1, fun k' hk' => ?_⟩
    · dsimp only [embedStmt, TM2.stepAux]
      rw [hres.2.1, hss]
    · have h1 := hres.2.2.2 k' hk'
      rw [Function.update_of_ne (Ne.symm (hk' k))] at h1
      exact h1
  | load a q ih =>
    have hres := ih (a v) (setS s₀' (a (getS s₀'))) (by rw [hgs, hv]) S S' hmatch
    refine ⟨hres.1, ?_, hres.2.2.1, hres.2.2.2⟩
    dsimp only [embedStmt, TM2.stepAux]
    rw [hres.2.1, hss]
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [embedStmt, TM2.stepAux]
    rw [hv]
    cases hfv : f v
    · simpa [hfv] using ih₂ v s₀' hv S S' hmatch
    · simpa [hfv] using ih₁ v s₀' hv S S' hmatch
  | goto f =>
    dsimp only [embedStmt, TM2.stepAux]
    rw [hv]
    exact ⟨rfl, by rw [← hv, hsg], hmatch, fun _ _ => rfl⟩
  | halt =>
    dsimp only [embedStmt, TM2.stepAux]
    exact ⟨rfl, by rw [← hv, hsg], hmatch, fun _ _ => rfl⟩

private lemma step_eq_none {tm : FinTM2} (c : tm.Cfg) (hc : c.l = none) : tm.step c = none := by
  cases c; simp only at hc; subst hc; rfl

private lemma cfg_ext {tm : FinTM2} {a b : tm.Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; simp only at hl hv hs; subst hl; subst hv; subst hs; rfl

private lemma evalsTo_embed
    {tm tm' : FinTM2}
    (ιK : tm.K → tm'.K) (hιK : Function.Injective ιK) (hΓ : ∀ k, tm.Γ k = tm'.Γ (ιK k))
    (ιΛ : tm.Λ → tm'.Λ) (lExit : tm'.Λ)
    (getS : tm'.σ → tm.σ) (setS : tm'.σ → tm.σ → tm'.σ)
    (hgs : ∀ s' v, getS (setS s' v) = v)
    (hss : ∀ s' v₁ v₂, setS (setS s' v₁) v₂ = setS s' v₂)
    (hsg : ∀ s', setS s' (getS s') = s')
    (hm : ∀ l, tm'.m (ιΛ l) = embedStmt ιK hΓ ιΛ lExit getS setS (tm.m l))
    (steps : ℕ) (c haltC : tm.Cfg) (s₀' : tm'.σ) (S₀' : ∀ k', List (tm'.Γ k'))
    (hl : c.l.isSome) (hhalt : haltC.l = none)
    (heq : (flip Option.bind tm.step)^[steps] (some c) = some haltC)
    (hv : getS s₀' = c.var) (hmatch : matchStks ιK hΓ c.stk S₀') :
    ∃ S₁' : ∀ k', List (tm'.Γ k'),
      matchStks ιK hΓ haltC.stk S₁' ∧
      eqOutside ιK S₀' S₁' ∧
      Nonempty (EvalsToInTime tm'.step
        ⟨some (c.l.elim lExit ιΛ), s₀', S₀'⟩
        (some ⟨some lExit, setS s₀' haltC.var, S₁'⟩) steps) := by
  induction steps generalizing c s₀' S₀' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
    subst heq
    simp [hhalt] at hl
  | succ s ih =>
    cases hcl : c.l with
    | none => simp [hcl] at hl
    | some l =>
      rw [Function.iterate_succ_apply] at heq
      have hst : tm.step c = some (TM2.stepAux (tm.m l) c.var c.stk) := by
        cases c; simp only at hcl; subst hcl; rfl
      change (flip Option.bind tm.step)^[s] (tm.step c) = some haltC at heq
      rw [hst] at heq
      let : DecidableEq tm.K := tm.kDecidableEq
      let : DecidableEq tm'.K := tm'.kDecidableEq
      have h1 := stepAux_embedStmt ιK hιK hΓ ιΛ lExit getS setS hgs hss hsg
        (tm.m l) c.var s₀' hv c.stk S₀' hmatch
      let r : tm.Cfg := TM2.stepAux (tm.m l) c.var c.stk
      let r' : tm'.Cfg := TM2.stepAux (embedStmt ιK hΓ ιΛ lExit getS setS (tm.m l)) s₀' S₀'
      have hstep1 : EvalsToInTime tm'.step ⟨some (ιΛ l), s₀', S₀'⟩ (some r') 1 := by
        have := evalsToInTime_step (tm := tm') ⟨some (ιΛ l), s₀', S₀'⟩ (ιΛ l) rfl
        rw [hm l] at this
        exact this
      cases hrl : r.l with
      | none =>
        have hs0 : s = 0 := by
          cases s with
          | zero => rfl
          | succ s' =>
            have hrnone : tm.step r = none := step_eq_none r hrl
            change (flip Option.bind tm.step)^[s'] (tm.step r) = some haltC at heq
            rw [hrnone] at heq
            have hbot : ∀ m, (flip Option.bind tm.step)^[m] (none : Option tm.Cfg) = none := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
            rw [hbot] at heq
            cases heq
        subst hs0
        have heq_r : r = haltC := Option.some.inj heq
        subst heq_r
        refine ⟨r'.stk, h1.2.2.1, h1.2.2.2, ⟨?_⟩⟩
        have hr'_eq : r' = ⟨some lExit, setS s₀' r.var, r'.stk⟩ :=
          cfg_ext (by rw [h1.1, hrl]; rfl) h1.2.1 rfl
        rw [← hr'_eq]
        exact hstep1
      | some l₂ =>
        obtain ⟨S₁', hm₁, hout₁, ⟨hev₂⟩⟩ := ih r r'.var r'.stk (by simp [hrl]) heq
          (by rw [h1.2.1, hgs]) h1.2.2.1
        refine ⟨S₁', hm₁, fun k' hk' => (h1.2.2.2 k' hk').trans (hout₁ k' hk'), ⟨?_⟩⟩
        have hr'_eq : r' = ⟨some (r.l.elim lExit ιΛ), r'.var, r'.stk⟩ :=
          cfg_ext h1.1 rfl rfl
        have htr := EvalsToInTime.trans tm'.step 1 s
          ⟨some (ιΛ l), s₀', S₀'⟩ r' (some ⟨some lExit, setS r'.var haltC.var, S₁'⟩)
          hstep1 (by rw [hr'_eq]; exact hev₂)
        have hvar : setS r'.var haltC.var = setS s₀' haltC.var := by rw [h1.2.1, hss]
        rw [hvar] at htr
        exact evalsToInTime_mono (by simpa [hcl] using htr) (by omega)

/- ### Part 2: Building the combined poly-time `FinTM2` -/

private def pushUnits {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (hk : Γ k = Unit) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | c + 1, q => .push k (fun _ => cast hk.symm ()) (pushUnits k hk c q)

private lemma stepAux_pushUnits {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (hk : Γ k = Unit) (c : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k', List (Γ k')) :
    TM2.stepAux (pushUnits k hk c q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate c (cast hk.symm ()) ++ S k)) := by
  induction c generalizing S with
  | zero =>
    simp [pushUnits]
  | succ c ih =>
    dsimp only [pushUnits, TM2.stepAux]
    rw [ih]
    congr 1
    funext k'
    by_cases heq : k' = k
    · subst heq
      simp only [Function.update_self, List.replicate_succ, List.cons_append]
      have hrep : List.replicate c (cast hk.symm ()) ++ [cast hk.symm ()] =
          cast hk.symm () :: List.replicate c (cast hk.symm ()) := by
        rw [← List.replicate_succ', List.replicate_succ]
      calc List.replicate c (cast hk.symm ()) ++ cast hk.symm () :: S k'
          = (List.replicate c (cast hk.symm ()) ++ [cast hk.symm ()]) ++ S k' := by simp
        _ = (cast hk.symm () :: List.replicate c (cast hk.symm ())) ++ S k' := by rw [hrep]
        _ = cast hk.symm () :: (List.replicate c (cast hk.symm ()) ++ S k') := rfl
    · simp [Function.update, heq]

private inductive MainK
  | io | xRev | x | wRev | uN | uW | uAcc | uCur | uNext | uTmp
  deriving DecidableEq

private def mainKEquiv : MainK ≃ Fin 10 where
  toFun
    | .io => 0 | .xRev => 1 | .x => 2 | .wRev => 3 | .uN => 4
    | .uW => 5 | .uAcc => 6 | .uCur => 7 | .uNext => 8 | .uTmp => 9
  invFun
    | ⟨0, _⟩ => .io | ⟨1, _⟩ => .xRev | ⟨2, _⟩ => .x | ⟨3, _⟩ => .wRev | ⟨4, _⟩ => .uN
    | ⟨5, _⟩ => .uW | ⟨6, _⟩ => .uAcc | ⟨7, _⟩ => .uCur | ⟨8, _⟩ => .uNext | ⟨9, _⟩ => .uTmp
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype MainK := Fintype.ofEquiv (Fin 10) mainKEquiv.symm

private abbrev mainΓ : MainK → Type
  | .io | .xRev | .x | .wRev => Bool
  | .uN | .uW | .uAcc | .uCur | .uNext | .uTmp => Unit

private inductive PolyPhase
  | termInit | mulPop | copyN | restoreN | mulBack | addAcc
  deriving DecidableEq

private def polyPhaseEquiv : PolyPhase ≃ Fin 6 where
  toFun
    | .termInit => 0 | .mulPop => 1 | .copyN => 2
    | .restoreN => 3 | .mulBack => 4 | .addAcc => 5
  invFun
    | ⟨0, _⟩ => .termInit | ⟨1, _⟩ => .mulPop | ⟨2, _⟩ => .copyN
    | ⟨3, _⟩ => .restoreN | ⟨4, _⟩ => .mulBack | ⟨5, _⟩ => .addAcc
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype PolyPhase := Fintype.ofEquiv (Fin 6) polyPhaseEquiv.symm

private abbrev PolyLab (D : ℕ) := Fin D × Fin D × PolyPhase

private inductive MainLab
  | parseX | checkY
  | copyWT | countXT | cmpT | clearAccT | clearNT | revXT | loadW1 | loadX1 | finish1
  | failW_T | failN_T | failX_T | failWRev_T
  | copyWF | loadMf | readMf | cmpF | clearAccF | clearNF | loadW2 | loadX2 | finish2
  | failW_F | failN_F | failXRev_F | failWRev_F
  deriving DecidableEq

private def mainLabEquiv : MainLab ≃ Fin 28 where
  toFun
    | .parseX => 0 | .checkY => 1 | .copyWT => 2 | .countXT => 3 | .cmpT => 4
    | .clearAccT => 5 | .clearNT => 6 | .revXT => 7 | .loadW1 => 8 | .loadX1 => 9
    | .finish1 => 10 | .failW_T => 11 | .failN_T => 12 | .failX_T => 13 | .failWRev_T => 14
    | .copyWF => 15 | .loadMf => 16 | .readMf => 17 | .cmpF => 18 | .clearAccF => 19
    | .clearNF => 20 | .loadW2 => 21 | .loadX2 => 22 | .finish2 => 23 | .failW_F => 24
    | .failN_F => 25 | .failXRev_F => 26 | .failWRev_F => 27
  invFun
    | ⟨0, _⟩ => .parseX | ⟨1, _⟩ => .checkY | ⟨2, _⟩ => .copyWT | ⟨3, _⟩ => .countXT
    | ⟨4, _⟩ => .cmpT | ⟨5, _⟩ => .clearAccT | ⟨6, _⟩ => .clearNT | ⟨7, _⟩ => .revXT
    | ⟨8, _⟩ => .loadW1 | ⟨9, _⟩ => .loadX1 | ⟨10, _⟩ => .finish1 | ⟨11, _⟩ => .failW_T
    | ⟨12, _⟩ => .failN_T | ⟨13, _⟩ => .failX_T | ⟨14, _⟩ => .failWRev_T | ⟨15, _⟩ => .copyWF
    | ⟨16, _⟩ => .loadMf | ⟨17, _⟩ => .readMf | ⟨18, _⟩ => .cmpF | ⟨19, _⟩ => .clearAccF
    | ⟨20, _⟩ => .clearNF | ⟨21, _⟩ => .loadW2 | ⟨22, _⟩ => .loadX2 | ⟨23, _⟩ => .finish2
    | ⟨24, _⟩ => .failW_F | ⟨25, _⟩ => .failN_F | ⟨26, _⟩ => .failXRev_F | ⟨27, _⟩ => .failWRev_F
    | ⟨_ + 28, h⟩ => absurd h (by omega)
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype MainLab := Fintype.ofEquiv (Fin 28) mainLabEquiv.symm

section CombinedMachine

variable {R₁ R₂ : List Bool × List Bool → Bool} {f : List Bool → List Bool}
variable (M₁ : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode R₁)
variable (M₂ : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode R₂)
variable (Mf : TM2ComputableInPolyTime BitstringEncoding.bitEncode BitstringEncoding.bitEncode f)
variable (p₁ p₂ : Polynomial ℕ)

private abbrev CK := MainK ⊕ Mf.tm.K ⊕ M₁.tm.K ⊕ M₂.tm.K

local instance : DecidableEq Mf.tm.K := Mf.tm.kDecidableEq
local instance : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
local instance : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
local instance : Fintype Mf.tm.K := Mf.tm.kFin
local instance : Fintype M₁.tm.K := M₁.tm.kFin
local instance : Fintype M₂.tm.K := M₂.tm.kFin
local instance : Fintype Mf.tm.Λ := Mf.tm.ΛFin
local instance : Fintype M₁.tm.Λ := M₁.tm.ΛFin
local instance : Fintype M₂.tm.Λ := M₂.tm.ΛFin
local instance : Fintype Mf.tm.σ := Mf.tm.σFin
local instance : Fintype M₁.tm.σ := M₁.tm.σFin
local instance : Fintype M₂.tm.σ := M₂.tm.σFin

private abbrev cΓ : CK M₁ M₂ Mf → Type
  | .inl k => mainΓ k
  | .inr (.inl k) => Mf.tm.Γ k
  | .inr (.inr (.inl k)) => M₁.tm.Γ k
  | .inr (.inr (.inr k)) => M₂.tm.Γ k

private abbrev CS := Option Bool × Mf.tm.σ × M₁.tm.σ × M₂.tm.σ

private abbrev D1 := p₁.natDegree + 1
private abbrev D2 := p₂.natDegree + 1

private abbrev CL :=
  MainLab ⊕ PolyLab (D1 p₁) ⊕ PolyLab (D2 p₂) ⊕ Mf.tm.Λ ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ

private def initCS : CS M₁ M₂ Mf :=
  (none, Mf.tm.initialState, M₁.tm.initialState, M₂.tm.initialState)

private abbrev kIO : CK M₁ M₂ Mf := .inl .io
private abbrev kXRev : CK M₁ M₂ Mf := .inl .xRev
private abbrev kX : CK M₁ M₂ Mf := .inl .x
private abbrev kWRev : CK M₁ M₂ Mf := .inl .wRev
private abbrev kUN : CK M₁ M₂ Mf := .inl .uN
private abbrev kUW : CK M₁ M₂ Mf := .inl .uW
private abbrev kUAcc : CK M₁ M₂ Mf := .inl .uAcc
private abbrev kUCur : CK M₁ M₂ Mf := .inl .uCur
private abbrev kUNext : CK M₁ M₂ Mf := .inl .uNext
private abbrev kUTmp : CK M₁ M₂ Mf := .inl .uTmp
private abbrev kSubf (k : Mf.tm.K) : CK M₁ M₂ Mf := .inr (.inl k)
private abbrev kSub1 (k : M₁.tm.K) : CK M₁ M₂ Mf := .inr (.inr (.inl k))
private abbrev kSub2 (k : M₂.tm.K) : CK M₁ M₂ Mf := .inr (.inr (.inr k))

private def clearStmt {K : Type} {Γ : K → Type} {Λ R : Type}
    (k : K) (lLoop lNext : Λ) : TM2.Stmt Γ Λ (Option Bool × R) :=
  .pop k (fun s o => (o.map fun _ => true, s.2))
    (.branch (fun s => s.1.isSome)
      (.load (fun s => (none, s.2)) (.goto fun _ => lLoop))
      (.load (fun s => (none, s.2)) (.goto fun _ => lNext)))

private def moveBoolStmt {K : Type} {Γ : K → Type} {Λ R : Type}
    (kSrc kDst : K) (hSrc : Γ kSrc = Bool) (g : Bool → Γ kDst)
    (lLoop lNext : Λ) : TM2.Stmt Γ Λ (Option Bool × R) :=
  .pop kSrc (fun s o => (o.map (cast hSrc), s.2))
    (.branch (fun s => s.1.isSome)
      (.push kDst (fun s => g (s.1.getD false))
        (.load (fun s => (none, s.2)) (.goto fun _ => lLoop)))
      (.load (fun s => (none, s.2)) (.goto fun _ => lNext)))

private def delimitBoolStmt {K : Type} {Γ : K → Type} {Λ R : Type}
    (kSrc kDst : K) (hSrc : Γ kSrc = Bool) (g : Bool → Γ kDst)
    (lLoop lNext : Λ) : TM2.Stmt Γ Λ (Option Bool × R) :=
  .pop kSrc (fun s o => (o.map (cast hSrc), s.2))
    (.branch (fun s => s.1.isSome)
      (.push kDst (fun s => g (s.1.getD false))
        (.push kDst (fun _ => g true)
          (.load (fun s => (none, s.2)) (.goto fun _ => lLoop))))
      (.load (fun s => (none, s.2)) (.goto fun _ => lNext)))

private def polyStmt (p : Polynomial ℕ) (D : ℕ)
    (wrap : PolyLab D → CL M₁ M₂ Mf p₁ p₂) (lExit : CL M₁ M₂ Mf p₁ p₂) :
    PolyLab D → TM2.Stmt (cΓ M₁ M₂ Mf) (CL M₁ M₂ Mf p₁ p₂) (CS M₁ M₂ Mf)
  | (i, j, .termInit) =>
    pushUnits (kUCur M₁ M₂ Mf) rfl (p.coeff i.val)
      (if h0 : i.val = 0 then
        .goto (fun _ => wrap (i, ⟨0, i.pos⟩, .addAcc))
      else
        .goto (fun _ => wrap (i, ⟨i.val - 1, by omega⟩, .mulPop)))
  | (i, j, .mulPop) =>
    .pop (kUCur M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .copyN)))
        (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .mulBack))))
  | (i, j, .copyN) =>
    .pop (kUN M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (kUNext M₁ M₂ Mf) (fun _ => ())
          (.push (kUTmp M₁ M₂ Mf) (fun _ => ())
            (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .copyN)))))
        (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .restoreN))))
  | (i, j, .restoreN) =>
    .pop (kUTmp M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (kUN M₁ M₂ Mf) (fun _ => ())
          (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .restoreN))))
        (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .mulPop))))
  | (i, j, .mulBack) =>
    .pop (kUNext M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (kUCur M₁ M₂ Mf) (fun _ => ())
          (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, j, .mulBack))))
        (.load (fun s => (none, s.2))
          (if h0 : j.val = 0 then
            .goto (fun _ => wrap (i, ⟨0, i.pos⟩, .addAcc))
          else
            .goto (fun _ => wrap (i, ⟨j.val - 1, by omega⟩, .mulPop)))))
  | (i, _, .addAcc) =>
    .pop (kUCur M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (kUAcc M₁ M₂ Mf) (fun _ => ())
          (.load (fun s => (none, s.2)) (.goto fun _ => wrap (i, ⟨0, i.pos⟩, .addAcc))))
        (.load (fun s => (none, s.2))
          (if h : i.val + 1 < D then
            .goto (fun _ => wrap (⟨i.val + 1, h⟩, ⟨0, i.pos⟩, .termInit))
          else
            .goto (fun _ => lExit))))

private def combProgram :
    CL M₁ M₂ Mf p₁ p₂ → TM2.Stmt (cΓ M₁ M₂ Mf) (CL M₁ M₂ Mf p₁ p₂) (CS M₁ M₂ Mf)
  | .inl .parseX =>
    .pop (kIO M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1 == some true)
        (.pop (kIO M₁ M₂ Mf) (fun s o => (o, s.2))
          (.push (kXRev M₁ M₂ Mf) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseX))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .checkY)))
  | .inl .checkY =>
    .pop (kIO M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1 == some true)
        (.pop (kIO M₁ M₂ Mf) (fun s o => (o, s.2))
          (.pop (kIO M₁ M₂ Mf) (fun s _ => s)
            (.branch (fun s => s.1 == some true)
              (.load (fun s => (none, s.2)) (.goto fun _ => .inl .copyWT))
              (.load (fun s => (none, s.2)) (.goto fun _ => .inl .copyWF)))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .failXRev_F)))
  | .inl .copyWT =>
    .pop (kIO M₁ M₂ Mf) (fun s o => (o.map id, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (kIO M₁ M₂ Mf) (fun s o => (o.map id, s.2))
          (.pop (kIO M₁ M₂ Mf) (fun s _ => s)
            (.push (kWRev M₁ M₂ Mf) (fun _ => true)
              (.push (kWRev M₁ M₂ Mf) (fun s => s.1.getD false)
                (.push (kWRev M₁ M₂ Mf) (fun _ => false)
                  (.push (kUW M₁ M₂ Mf) (fun _ => ())
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .copyWT))))))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .countXT)))
  | .inl .countXT =>
    .pop (kXRev M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (kXRev M₁ M₂ Mf) (fun s o => (o, s.2))
          (.pop (kXRev M₁ M₂ Mf) (fun s _ => s)
            (.push (kX M₁ M₂ Mf) (fun _ => false)
              (.push (kX M₁ M₂ Mf) (fun s => s.1.getD false)
                (.push (kX M₁ M₂ Mf) (fun _ => true)
                  (.push (kUN M₁ M₂ Mf) (fun _ => ())
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .countXT))))))))
        (.load (fun s => (none, s.2))
          (.goto fun _ => .inr (.inl (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit)))))
  | .inl .cmpT =>
    .pop (kUW M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (kUAcc M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
          (.branch (fun s => s.1.isSome)
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cmpT))
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .failW_T))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clearAccT)))
  | .inl .clearAccT => clearStmt (kUAcc M₁ M₂ Mf) (.inl .clearAccT) (.inl .clearNT)
  | .inl .clearNT => clearStmt (kUN M₁ M₂ Mf) (.inl .clearNT) (.inl .revXT)
  | .inl .revXT => moveBoolStmt (kX M₁ M₂ Mf) (kXRev M₁ M₂ Mf) rfl id (.inl .revXT) (.inl .loadW1)
  | .inl .loadW1 =>
    .pop (kWRev M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (kSub1 M₁ M₂ Mf M₁.tm.k₀) (fun s => M₁.inputAlphabet.symm (s.1.getD false))
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadW1)))
        (.push (kSub1 M₁ M₂ Mf M₁.tm.k₀) (fun _ => M₁.inputAlphabet.symm false)
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadX1))))
  | .inl .loadX1 =>
    delimitBoolStmt (kXRev M₁ M₂ Mf) (kSub1 M₁ M₂ Mf M₁.tm.k₀) rfl
      M₁.inputAlphabet.symm (.inl .loadX1) (.inr (.inr (.inr (.inr (.inl M₁.tm.main)))))
  | .inl .finish1 =>
    .pop (kSub1 M₁ M₂ Mf M₁.tm.k₁) (fun s o => (o.map M₁.outputAlphabet, s.2))
      (.push (kIO M₁ M₂ Mf) (fun s => s.1.getD false)
        (.load (fun s => (none, s.2)) .halt))
  | .inl .failW_T => clearStmt (kUW M₁ M₂ Mf) (.inl .failW_T) (.inl .failN_T)
  | .inl .failN_T => clearStmt (kUN M₁ M₂ Mf) (.inl .failN_T) (.inl .failX_T)
  | .inl .failX_T => clearStmt (kX M₁ M₂ Mf) (.inl .failX_T) (.inl .failWRev_T)
  | .inl .failWRev_T =>
    .pop (kWRev M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .failWRev_T))
        (.push (kIO M₁ M₂ Mf) (fun _ => false)
          (.load (fun s => (none, s.2)) .halt)))
  | .inl .copyWF =>
    .pop (kIO M₁ M₂ Mf) (fun s o => (o.map id, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (kIO M₁ M₂ Mf) (fun s o => (o.map id, s.2))
          (.pop (kIO M₁ M₂ Mf) (fun s _ => s)
            (.push (kWRev M₁ M₂ Mf) (fun _ => true)
              (.push (kWRev M₁ M₂ Mf) (fun s => s.1.getD false)
                (.push (kWRev M₁ M₂ Mf) (fun _ => false)
                  (.push (kUW M₁ M₂ Mf) (fun _ => ())
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .copyWF))))))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadMf)))
  | .inl .loadMf =>
    moveBoolStmt (kXRev M₁ M₂ Mf) (kSubf M₁ M₂ Mf Mf.tm.k₀) rfl
      Mf.inputAlphabet.symm (.inl .loadMf) (.inr (.inr (.inr (.inl Mf.tm.main))))
  | .inl .readMf =>
    .pop (kSubf M₁ M₂ Mf Mf.tm.k₁) (fun s o => (o.map Mf.outputAlphabet, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (kSubf M₁ M₂ Mf Mf.tm.k₁) (fun s o => (o.map Mf.outputAlphabet, s.2))
          (.pop (kSubf M₁ M₂ Mf Mf.tm.k₁) (fun s _ => s)
            (.push (kXRev M₁ M₂ Mf) (fun _ => true)
              (.push (kXRev M₁ M₂ Mf) (fun s => s.1.getD false)
                (.push (kXRev M₁ M₂ Mf) (fun _ => false)
                  (.push (kUN M₁ M₂ Mf) (fun _ => ())
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readMf))))))))
        (.load (fun s => (none, s.2))
          (.goto fun _ => .inr (.inr (.inl (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))))))
  | .inl .cmpF =>
    .pop (kUW M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop (kUAcc M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
          (.branch (fun s => s.1.isSome)
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cmpF))
            (.load (fun s => (none, s.2)) (.goto fun _ => .inl .failW_F))))
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clearAccF)))
  | .inl .clearAccF => clearStmt (kUAcc M₁ M₂ Mf) (.inl .clearAccF) (.inl .clearNF)
  | .inl .clearNF => clearStmt (kUN M₁ M₂ Mf) (.inl .clearNF) (.inl .loadW2)
  | .inl .loadW2 =>
    .pop (kWRev M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (kSub2 M₁ M₂ Mf M₂.tm.k₀) (fun s => M₂.inputAlphabet.symm (s.1.getD false))
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadW2)))
        (.push (kSub2 M₁ M₂ Mf M₂.tm.k₀) (fun _ => M₂.inputAlphabet.symm false)
          (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadX2))))
  | .inl .loadX2 =>
    delimitBoolStmt (kXRev M₁ M₂ Mf) (kSub2 M₁ M₂ Mf M₂.tm.k₀) rfl
      M₂.inputAlphabet.symm (.inl .loadX2) (.inr (.inr (.inr (.inr (.inr M₂.tm.main)))))
  | .inl .finish2 =>
    .pop (kSub2 M₁ M₂ Mf M₂.tm.k₁) (fun s o => (o.map M₂.outputAlphabet, s.2))
      (.push (kIO M₁ M₂ Mf) (fun s => s.1.getD false)
        (.load (fun s => (none, s.2)) .halt))
  | .inl .failW_F => clearStmt (kUW M₁ M₂ Mf) (.inl .failW_F) (.inl .failN_F)
  | .inl .failN_F => clearStmt (kUN M₁ M₂ Mf) (.inl .failN_F) (.inl .failXRev_F)
  | .inl .failXRev_F => clearStmt (kXRev M₁ M₂ Mf) (.inl .failXRev_F) (.inl .failWRev_F)
  | .inl .failWRev_F =>
    .pop (kWRev M₁ M₂ Mf) (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .failWRev_F))
        (.push (kIO M₁ M₂ Mf) (fun _ => false)
          (.load (fun s => (none, s.2)) .halt)))
  | .inr (.inl pl) =>
    polyStmt M₁ M₂ Mf p₁ p₂ p₁ (D1 p₁) (fun q => .inr (.inl q)) (.inl .cmpT) pl
  | .inr (.inr (.inl pl)) =>
    polyStmt M₁ M₂ Mf p₁ p₂ p₂ (D2 p₂) (fun q => .inr (.inr (.inl q))) (.inl .cmpF) pl
  | .inr (.inr (.inr (.inl lf))) =>
    embedStmt (kSubf M₁ M₂ Mf) (fun _ => rfl)
      (fun l => .inr (.inr (.inr (.inl l)))) (.inl .readMf)
      (fun s => s.2.1) (fun s v => (s.1, v, s.2.2.1, s.2.2.2)) (Mf.tm.m lf)
  | .inr (.inr (.inr (.inr (.inl l1)))) =>
    embedStmt (kSub1 M₁ M₂ Mf) (fun _ => rfl)
      (fun l => .inr (.inr (.inr (.inr (.inl l))))) (.inl .finish1)
      (fun s => s.2.2.1) (fun s v => (s.1, s.2.1, v, s.2.2.2)) (M₁.tm.m l1)
  | .inr (.inr (.inr (.inr (.inr l2)))) =>
    embedStmt (kSub2 M₁ M₂ Mf) (fun _ => rfl)
      (fun l => .inr (.inr (.inr (.inr (.inr l))))) (.inl .finish2)
      (fun s => s.2.2.2) (fun s v => (s.1, s.2.1, s.2.2.1, v)) (M₂.tm.m l2)

private noncomputable abbrev combTM : FinTM2 :=
  { K := CK M₁ M₂ Mf
    k₀ := kIO M₁ M₂ Mf
    k₁ := kIO M₁ M₂ Mf
    Γ := cΓ M₁ M₂ Mf
    Γk₀Fin := show Fintype Bool from inferInstance
    Λ := CL M₁ M₂ Mf p₁ p₂
    main := .inl .parseX
    σ := CS M₁ M₂ Mf
    initialState := initCS M₁ M₂ Mf
    m := combProgram M₁ M₂ Mf p₁ p₂ }

/- ### Reusable execution lemmas for `combTM` -/

private noncomputable def clear_loop_eval
    (k : CK M₁ M₂ Mf) (lLoop lNext : CL M₁ M₂ Mf p₁ p₂)
    (hm : (combTM M₁ M₂ Mf p₁ p₂).m lLoop = clearStmt k lLoop lNext)
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k', List (cΓ M₁ M₂ Mf k')) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r), Function.update S k []⟩)
      ((S k).length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  generalize hL : S k = L
  induction L generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [clearStmt, TM2.stepAux, hL, List.head?_nil, Option.map_none, Option.isSome_none,
      Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update S k [] = S := Function.update_eq_self_iff.mpr hL.symm
    simpa [hupd] using h1
  | cons a t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [clearStmt, TM2.stepAux, hL, List.head?_cons, Option.map_some, Option.isSome_some,
      Bool.cond_true, List.tail_cons] at h1
    have h2 := ih (Function.update S k t) (by simp)
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    simp only [Function.update_idem] at htr
    exact evalsToInTime_mono htr (by simp)

private noncomputable def moveBool_loop_eval
    (kSrc kDst : CK M₁ M₂ Mf) (hne : kSrc ≠ kDst) (hSrc : cΓ M₁ M₂ Mf kSrc = Bool)
    (g : Bool → cΓ M₁ M₂ Mf kDst) (lLoop lNext : CL M₁ M₂ Mf p₁ p₂)
    (hm : (combTM M₁ M₂ Mf p₁ p₂).m lLoop = moveBoolStmt kSrc kDst hSrc g lLoop lNext)
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k', List (cΓ M₁ M₂ Mf k'))
    (xs : List Bool) (hS : S kSrc = xs.map (cast hSrc.symm)) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r),
        Function.update (Function.update S kSrc []) kDst (xs.reverse.map g ++ S kDst)⟩)
      (xs.length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  induction xs generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [moveBoolStmt, TM2.stepAux, hS, List.map_nil, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update (Function.update S kSrc []) kDst ([] ++ S kDst) =
        Function.update S kSrc [] := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'; simp [Function.update_of_ne hne.symm]
      · simp [Function.update_of_ne h1']
    change EvalsToInTime tm.step _ (some ⟨some lNext, (none, r),
      Function.update (Function.update S kSrc []) kDst ([] ++ S kDst)⟩) 1
    rw [hupd]
    exact h1
  | cons b t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    have hcast : cast hSrc (cast hSrc.symm b) = b := cast_cast _ _ _
    simp only [moveBoolStmt, TM2.stepAux, hS, List.map_cons, List.head?_cons, Option.map_some,
      hcast, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
      Function.update_of_ne hne.symm] at h1
    let S1 := Function.update (Function.update S kSrc (t.map (cast hSrc.symm))) kDst (g b :: S kDst)
    have hS1 : S1 kSrc = t.map (cast hSrc.symm) := by
      dsimp [S1]; rw [Function.update_of_ne hne, Function.update_self]
    have h2 := ih S1 hS1
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    have hfin : Function.update (Function.update S1 kSrc []) kDst (t.reverse.map g ++ S1 kDst) =
        Function.update (Function.update S kSrc []) kDst ((b :: t).reverse.map g ++ S kDst) := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'
        simp [S1, List.reverse_cons, List.map_append, List.append_assoc]
      · by_cases h2' : k' = kSrc
        · subst h2'; simp [Function.update_of_ne h1']
        · simp [S1, Function.update_of_ne h1', Function.update_of_ne h2']
    rw [hfin] at htr
    exact evalsToInTime_mono htr (by simp)

private lemma delimit_rev_step (g : Bool → β) (xs : List Bool) (acc : List β) :
    xs.foldl (fun a b => g true :: g b :: a) (g false :: acc) =
      (BitstringEncoding.delimit xs.reverse).map g ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b t ih =>
    have hrec : ∀ (l : List Bool) (u : List β),
        l.foldl (fun a c => g true :: g c :: a) u =
          ((l.reverse.flatMap fun c => [true, c]).map g) ++ u := by
      intro l
      induction l with
      | nil => intro u; rfl
      | cons c r ihr =>
        intro u
        simp only [List.foldl_cons, ihr, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
          List.map_cons, List.map_nil, List.append_assoc]
        rfl
    have hdel : ∀ l : List Bool, BitstringEncoding.delimit l =
        (l.flatMap fun c => [true, c]) ++ [false] := by
      intro l; induction l with
      | nil => rfl
      | cons c r ihr => simp [BitstringEncoding.delimit, ihr]
    rw [hrec, hdel, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl

private noncomputable def delimitBool_loop_eval
    (kSrc kDst : CK M₁ M₂ Mf) (hne : kSrc ≠ kDst) (hSrc : cΓ M₁ M₂ Mf kSrc = Bool)
    (g : Bool → cΓ M₁ M₂ Mf kDst) (lLoop lNext : CL M₁ M₂ Mf p₁ p₂)
    (hm : (combTM M₁ M₂ Mf p₁ p₂).m lLoop = delimitBoolStmt kSrc kDst hSrc g lLoop lNext)
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k', List (cΓ M₁ M₂ Mf k'))
    (xs : List Bool) (hS : S kSrc = xs.map (cast hSrc.symm)) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r),
        Function.update (Function.update S kSrc []) kDst
          (xs.foldl (fun a b => g true :: g b :: a) (S kDst))⟩)
      (xs.length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  induction xs generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [delimitBoolStmt, TM2.stepAux, hS, List.map_nil, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update (Function.update S kSrc []) kDst (S kDst) =
        Function.update S kSrc [] := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'; simp [Function.update_of_ne hne.symm]
      · simp [Function.update_of_ne h1']
    simpa [hupd] using h1
  | cons b t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    have hcast : cast hSrc (cast hSrc.symm b) = b := cast_cast _ _ _
    simp only [delimitBoolStmt, TM2.stepAux, hS, List.map_cons, List.head?_cons, Option.map_some,
      hcast, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
      Function.update_of_ne hne.symm, Function.update_self, Function.update_idem] at h1
    let S1 := Function.update (Function.update S kSrc (t.map (cast hSrc.symm))) kDst
      (g true :: g b :: S kDst)
    have hS1 : S1 kSrc = t.map (cast hSrc.symm) := by
      dsimp [S1]; rw [Function.update_of_ne hne, Function.update_self]
    have h2 := ih S1 hS1
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    have hfin : Function.update (Function.update S1 kSrc []) kDst
          (t.foldl (fun a c => g true :: g c :: a) (S1 kDst)) =
        Function.update (Function.update S kSrc []) kDst
          ((b :: t).foldl (fun a c => g true :: g c :: a) (S kDst)) := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'; simp [S1]
      · by_cases h2' : k' = kSrc
        · subst h2'; simp [Function.update_of_ne h1']
        · simp [S1, Function.update_of_ne h1', Function.update_of_ne h2']
    rw [hfin] at htr
    exact evalsToInTime_mono htr (by simp)

/- ### `polyEval` correctness and polynomial step bound -/

private lemma poly_coeff_le_eval (p : Polynomial ℕ) (n i : ℕ) :
    p.coeff i * (n + 1) ^ i ≤ p.eval (n + 1) := by
  by_cases hi : i < p.natDegree + 1
  · rw [Polynomial.eval_eq_sum_range]
    exact Finset.single_le_sum (f := fun j => p.coeff j * (n + 1) ^ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  · have hc : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc, zero_mul]
    exact Nat.zero_le _

private def polyEvalBound (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  let D := p.natDegree + 1
  D * (D * (p.eval (n + 1) * (3 * n + 4) + 3) + 3)

private noncomputable def polyEval_eval
    (p : Polynomial ℕ) (D : ℕ) (hD : D = p.natDegree + 1)
    (wrap : PolyLab D → CL M₁ M₂ Mf p₁ p₂) (lExit : CL M₁ M₂ Mf p₁ p₂)
    (hm : ∀ pl, (combTM M₁ M₂ Mf p₁ p₂).m (wrap pl) =
      polyStmt M₁ M₂ Mf p₁ p₂ p D wrap lExit pl)
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k, List (cΓ M₁ M₂ Mf k))
    (n : ℕ)
    (hN : S (kUN M₁ M₂ Mf) = List.replicate n ())
    (hAcc : S (kUAcc M₁ M₂ Mf) = [])
    (hCur : S (kUCur M₁ M₂ Mf) = [])
    (hNext : S (kUNext M₁ M₂ Mf) = [])
    (hTmp : S (kUTmp M₁ M₂ Mf) = []) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some (wrap (⟨0, by omega⟩, ⟨0, by omega⟩, .termInit)), (none, r), S⟩
      (some ⟨some lExit, (none, r),
        Function.update S (kUAcc M₁ M₂ Mf) (List.replicate (p.eval n) ())⟩)
      (polyEvalBound p n) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  have hcopyN : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)) (m a b : ℕ),
      S₀ (kUN M₁ M₂ Mf) = List.replicate m () →
      S₀ (kUNext M₁ M₂ Mf) = List.replicate a () →
      S₀ (kUTmp M₁ M₂ Mf) = List.replicate b () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩
        (some ⟨some (wrap (i, j, .restoreN)), (none, r),
          Function.update (Function.update (Function.update S₀ (kUN M₁ M₂ Mf) [])
            (kUNext M₁ M₂ Mf) (List.replicate (m + a) ()))
            (kUTmp M₁ M₂ Mf) (List.replicate (m + b) ())⟩)
        (m + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a b h0 ha hb
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update (Function.update S₀ (kUN M₁ M₂ Mf) [])
          (kUNext M₁ M₂ Mf) (List.replicate (0 + a) ()))
          (kUTmp M₁ M₂ Mf) (List.replicate (0 + b) ()) = Function.update S₀ (kUN M₁ M₂ Mf) [] := by
        funext k'
        by_cases hk1 : k' = kUTmp M₁ M₂ Mf
        · subst hk1; simp [hb]
        · by_cases hk2 : k' = kUNext M₁ M₂ Mf
          · subst hk2; simp [hk1, ha]
          · simp [hk1, hk2]
      rw [hupd]
      exact h1
    | succ m ih =>
      intro a b h0 ha hb
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update (Function.update S₀ (kUN M₁ M₂ Mf) (List.replicate m ()))
        (kUNext M₁ M₂ Mf) (() :: S₀ (kUNext M₁ M₂ Mf)))
        (kUTmp M₁ M₂ Mf) (() :: S₀ (kUTmp M₁ M₂ Mf))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩
          (some ⟨some (wrap (i, j, .copyN)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (b + 1) (by simp [S1])
        (by simp [S1, ha, List.replicate_succ]) (by simp [S1, hb, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update (Function.update S1 (kUN M₁ M₂ Mf) [])
            (kUNext M₁ M₂ Mf) (List.replicate (m + (a + 1)) ()))
            (kUTmp M₁ M₂ Mf) (List.replicate (m + (b + 1)) ()) =
          Function.update (Function.update (Function.update S₀ (kUN M₁ M₂ Mf) [])
            (kUNext M₁ M₂ Mf) (List.replicate (m + 1 + a) ()))
            (kUTmp M₁ M₂ Mf) (List.replicate (m + 1 + b) ()) := by
        funext k'
        by_cases hk1 : k' = kUTmp M₁ M₂ Mf
        · subst hk1; simp [show m + (b + 1) = m + 1 + b by omega]
        · by_cases hk2 : k' = kUNext M₁ M₂ Mf
          · subst hk2; simp [hk1, show m + (a + 1) = m + 1 + a by omega]
          · by_cases hk3 : k' = kUN M₁ M₂ Mf
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hrestoreN : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)) (m a : ℕ),
      S₀ (kUTmp M₁ M₂ Mf) = List.replicate m () →
      S₀ (kUN M₁ M₂ Mf) = List.replicate a () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩
        (some ⟨some (wrap (i, j, .mulPop)), (none, r),
          Function.update (Function.update S₀ (kUTmp M₁ M₂ Mf) [])
            (kUN M₁ M₂ Mf) (List.replicate (m + a) ())⟩)
        (m + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUTmp M₁ M₂ Mf) [])
          (kUN M₁ M₂ Mf) (List.replicate (0 + a) ()) = Function.update S₀ (kUTmp M₁ M₂ Mf) [] := by
        funext k'
        by_cases hk1 : k' = kUN M₁ M₂ Mf
        · subst hk1; simp [ha]
        · simp [hk1]
      rw [hupd]
      exact h1
    | succ m ih =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update S₀ (kUTmp M₁ M₂ Mf) (List.replicate m ()))
        (kUN M₁ M₂ Mf) (() :: S₀ (kUN M₁ M₂ Mf))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩
          (some ⟨some (wrap (i, j, .restoreN)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (by simp [S1]) (by simp [S1, ha, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update S1 (kUTmp M₁ M₂ Mf) [])
            (kUN M₁ M₂ Mf) (List.replicate (m + (a + 1)) ()) =
          Function.update (Function.update S₀ (kUTmp M₁ M₂ Mf) [])
            (kUN M₁ M₂ Mf) (List.replicate (m + 1 + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUN M₁ M₂ Mf
        · subst hk1; simp [show m + (a + 1) = m + 1 + a by omega]
        · by_cases hk2 : k' = kUTmp M₁ M₂ Mf
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hmulPop : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)) (m a : ℕ),
      S₀ (kUCur M₁ M₂ Mf) = List.replicate m () →
      S₀ (kUN M₁ M₂ Mf) = List.replicate n () →
      S₀ (kUNext M₁ M₂ Mf) = List.replicate a () →
      S₀ (kUTmp M₁ M₂ Mf) = [] →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .mulPop)), (none, r), S₀⟩
        (some ⟨some (wrap (i, j, .mulBack)), (none, r),
          Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
            (kUNext M₁ M₂ Mf) (List.replicate (m * n + a) ())⟩)
        (m * (2 * n + 3) + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 _ ha _
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulPop)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
          (kUNext M₁ M₂ Mf) (List.replicate (0 * n + a) ()) = Function.update S₀ (kUCur M₁ M₂ Mf) [] := by
        funext k'
        by_cases hk1 : k' = kUNext M₁ M₂ Mf
        · subst hk1; simp [ha]
        · simp [hk1]
      rw [hupd]
      exact evalsToInTime_mono h1 (by omega)
    | succ m ih =>
      intro a h0 hN0 ha hTmp0
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulPop)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate m ())
      have h2 := hcopyN i j S1 n a 0 (by simp [S1, hN0]) (by simp [S1, ha]) (by simp [S1, hTmp0])
      let S2 := Function.update (Function.update (Function.update S1 (kUN M₁ M₂ Mf) [])
        (kUNext M₁ M₂ Mf) (List.replicate (n + a) ())) (kUTmp M₁ M₂ Mf) (List.replicate (n + 0) ())
      have h3 := hrestoreN i j S2 n 0 (by simp [S2]) (by simp [S2])
      let S3 := Function.update (Function.update S2 (kUTmp M₁ M₂ Mf) [])
        (kUN M₁ M₂ Mf) (List.replicate (n + 0) ())
      have hS3_eq : S3 = Function.update S1 (kUNext M₁ M₂ Mf) (List.replicate (n + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUN M₁ M₂ Mf
        · subst hk1; simp [S3, S1, hN0]
        · by_cases hk2 : k' = kUTmp M₁ M₂ Mf
          · subst hk2; simp [S3, S1, hk1, hTmp0]
          · by_cases hk3 : k' = kUNext M₁ M₂ Mf
            · subst hk3; simp [S3, S2, hk1, hk2]
            · simp [S3, S2, hk1, hk2, hk3]
      have h4 := ih S3 (n + a) (by rw [hS3_eq]; simp [S1])
        (by rw [hS3_eq]; simp [S1, hN0]) (by rw [hS3_eq]; simp) (by rw [hS3_eq]; simp [S1, hTmp0])
      have h12 := EvalsToInTime.trans tm.step 1 (n + 1) _ _ _ h1 h2
      have h123 := EvalsToInTime.trans tm.step _ (n + 1) _ _ _ h12 h3
      have h1234 := EvalsToInTime.trans tm.step _ _ _ _ _ h123 h4
      have hfin : Function.update (Function.update S3 (kUCur M₁ M₂ Mf) [])
            (kUNext M₁ M₂ Mf) (List.replicate (m * n + (n + a)) ()) =
          Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
            (kUNext M₁ M₂ Mf) (List.replicate ((m + 1) * n + a) ()) := by
        rw [hS3_eq]
        funext k'
        by_cases hk1 : k' = kUNext M₁ M₂ Mf
        · subst hk1; simp [show m * n + (n + a) = (m + 1) * n + a by ring]
        · by_cases hk2 : k' = kUCur M₁ M₂ Mf
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at h1234
      exact evalsToInTime_mono h1234 (by ring_nf; omega)
  have hmulBack : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)) (m a : ℕ),
      S₀ (kUNext M₁ M₂ Mf) = List.replicate m () →
      S₀ (kUCur M₁ M₂ Mf) = List.replicate a () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩
        (some ⟨some (if h0 : j.val = 0 then wrap (i, ⟨0, i.pos⟩, .addAcc)
          else wrap (i, ⟨j.val - 1, by omega⟩, .mulPop)), (none, r),
          Function.update (Function.update S₀ (kUNext M₁ M₂ Mf) [])
            (kUCur M₁ M₂ Mf) (List.replicate (m + a) ())⟩)
        (m + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUNext M₁ M₂ Mf) [])
          (kUCur M₁ M₂ Mf) (List.replicate (0 + a) ()) = Function.update S₀ (kUNext M₁ M₂ Mf) [] := by
        funext k'
        by_cases hk1 : k' = kUCur M₁ M₂ Mf
        · subst hk1; simp [ha]
        · simp [hk1]
      by_cases h0j : j.val = 0
      · simp only [dif_pos h0j, TM2.stepAux, hupd] at h1 ⊢; exact h1
      · simp only [dif_neg h0j, TM2.stepAux, hupd] at h1 ⊢; exact h1
    | succ m ih =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update S₀ (kUNext M₁ M₂ Mf) (List.replicate m ()))
        (kUCur M₁ M₂ Mf) (() :: S₀ (kUCur M₁ M₂ Mf))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩
          (some ⟨some (wrap (i, j, .mulBack)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (by simp [S1]) (by simp [S1, ha, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update S1 (kUNext M₁ M₂ Mf) [])
            (kUCur M₁ M₂ Mf) (List.replicate (m + (a + 1)) ()) =
          Function.update (Function.update S₀ (kUNext M₁ M₂ Mf) [])
            (kUCur M₁ M₂ Mf) (List.replicate (m + 1 + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUCur M₁ M₂ Mf
        · subst hk1; simp [show m + (a + 1) = m + 1 + a by omega]
        · by_cases hk2 : k' = kUNext M₁ M₂ Mf
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hmulChain : ∀ (i : Fin D) (k : ℕ) (hk : k < D) (S₀ : ∀ k', List (cΓ M₁ M₂ Mf k')) (c : ℕ),
      S₀ (kUCur M₁ M₂ Mf) = List.replicate c () →
      S₀ (kUN M₁ M₂ Mf) = List.replicate n () →
      S₀ (kUNext M₁ M₂ Mf) = [] →
      S₀ (kUTmp M₁ M₂ Mf) = [] →
      EvalsToInTime tm.step
        ⟨some (wrap (i, ⟨k, hk⟩, .mulPop)), (none, r), S₀⟩
        (some ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r),
          Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate (c * n ^ (k + 1)) ())⟩)
        ((k + 1) * (c * (n + 1) ^ (k + 1) * (3 * n + 4) + 2)) := by
    intro i k
    induction k with
    | zero =>
      intro hk S₀ c hCur0 hN0 hNext0 hTmp0
      have h1 := hmulPop i ⟨0, hk⟩ S₀ c 0 hCur0 hN0 hNext0 hTmp0
      let S1 := Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
        (kUNext M₁ M₂ Mf) (List.replicate (c * n + 0) ())
      have h2 := hmulBack i ⟨0, hk⟩ S1 (c * n) 0 (by simp [S1]) (by simp [S1])
      simp only [↓reduceDIte] at h2
      have htr := EvalsToInTime.trans tm.step _ _ _ _ _ h1 h2
      have hfin : Function.update (Function.update S1 (kUNext M₁ M₂ Mf) [])
            (kUCur M₁ M₂ Mf) (List.replicate (c * n + 0) ()) =
          Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate (c * n ^ 1) ()) := by
        funext k'
        by_cases hk1 : k' = kUCur M₁ M₂ Mf
        · subst hk1; simp
        · by_cases hk2 : k' = kUNext M₁ M₂ Mf
          · subst hk2; simp [hk1, hNext0]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      have hbd : c * n + 1 + (c * (2 * n + 3) + 1) ≤
          (0 + 1) * (c * (n + 1) ^ (0 + 1) * (3 * n + 4) + 2) := by
        simp only [zero_add, pow_one, one_mul]
        have h1' : c * (3 * n + 4) ≤ c * (n + 1) * (3 * n + 4) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c (by omega))
        have h2' : c * (2 * n + 3) + c * n ≤ c * (3 * n + 4) := by
          have : c * (2 * n + 3) + c * n = c * (3 * n + 3) := by ring
          rw [this]
          exact Nat.mul_le_mul_left c (by omega)
        omega
      exact evalsToInTime_mono htr hbd
    | succ k ih =>
      intro hk S₀ c hCur0 hN0 hNext0 hTmp0
      have h1 := hmulPop i ⟨k + 1, hk⟩ S₀ c 0 hCur0 hN0 hNext0 hTmp0
      let S1 := Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
        (kUNext M₁ M₂ Mf) (List.replicate (c * n + 0) ())
      have h2 := hmulBack i ⟨k + 1, hk⟩ S1 (c * n) 0 (by simp [S1]) (by simp [S1])
      have hne0 : (⟨k + 1, hk⟩ : Fin D).val ≠ 0 := Nat.succ_ne_zero k
      simp only [dif_neg hne0, Nat.add_sub_cancel] at h2
      let S2 := Function.update (Function.update S1 (kUNext M₁ M₂ Mf) [])
        (kUCur M₁ M₂ Mf) (List.replicate (c * n + 0) ())
      have hS2_eq : S2 = Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate (c * n) ()) := by
        funext k'
        by_cases hk1 : k' = kUCur M₁ M₂ Mf
        · subst hk1; simp [S2]
        · by_cases hk2 : k' = kUNext M₁ M₂ Mf
          · subst hk2; simp [S2, hk1, hNext0]
          · simp [S2, S1, hk1, hk2]
      have h3 := ih (by omega) S2 (c * n) (by rw [hS2_eq]; simp)
        (by rw [hS2_eq]; simp [hN0]) (by rw [hS2_eq]; simp [hNext0]) (by rw [hS2_eq]; simp [hTmp0])
      have h12 := EvalsToInTime.trans tm.step _ _ _ _ _ h1 h2
      have h123 := EvalsToInTime.trans tm.step _ _ _ _ _ h12 h3
      have hfin : Function.update S2 (kUCur M₁ M₂ Mf) (List.replicate (c * n * n ^ (k + 1)) ()) =
          Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate (c * n ^ (k + 1 + 1)) ()) := by
        rw [hS2_eq]
        funext k'
        by_cases hk1 : k' = kUCur M₁ M₂ Mf
        · subst hk1; simp [show c * n * n ^ (k + 1) = c * n ^ (k + 1 + 1) by rw [pow_succ']; ring]
        · simp [hk1]
      rw [hfin] at h123
      have hpow_le : (n + 1) ^ (k + 1) ≤ (n + 1) ^ (k + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hstep_le : c * (2 * n + 3) + 1 + (c * n + 1) ≤
          c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2 := by
        have h1le : 1 ≤ (n + 1) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
        have hcle : c ≤ c * (n + 1) ^ (k + 2) := Nat.le_mul_of_pos_right c h1le
        nlinarith
      have hrec_le : (k + 1) * (c * n * (n + 1) ^ (k + 1) * (3 * n + 4) + 2) ≤
          (k + 1) * (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) := by
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_right
        have : n * (n + 1) ^ (k + 1) ≤ (n + 1) * (n + 1) ^ (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [← pow_succ'] at this
        have : c * (n * (n + 1) ^ (k + 1)) ≤ c * (n + 1) ^ (k + 2) :=
          Nat.mul_le_mul_left c this
        linarith [mul_assoc c n ((n + 1) ^ (k + 1))]
      have htot : (k + 1) * (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) +
          (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) =
          (k + 2) * (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) := by ring
      exact evalsToInTime_mono h123 (by linarith [hstep_le, hrec_le, htot])
  have haddAcc : ∀ (i : Fin D) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)) (m a : ℕ),
      S₀ (kUCur M₁ M₂ Mf) = List.replicate m () →
      S₀ (kUAcc M₁ M₂ Mf) = List.replicate a () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩
        (some ⟨some (if h : i.val + 1 < D then wrap (⟨i.val + 1, h⟩, ⟨0, i.pos⟩, .termInit)
          else lExit), (none, r),
          Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
            (kUAcc M₁ M₂ Mf) (List.replicate (m + a) ())⟩)
        (m + 1) := by
    intro i S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
          (kUAcc M₁ M₂ Mf) (List.replicate (0 + a) ()) = Function.update S₀ (kUCur M₁ M₂ Mf) [] := by
        funext k'
        by_cases hk1 : k' = kUAcc M₁ M₂ Mf
        · subst hk1; simp [ha]
        · simp [hk1]
      by_cases hi : i.val + 1 < D
      · simp only [dif_pos hi, TM2.stepAux, hupd] at h1 ⊢; exact h1
      · simp only [dif_neg hi, TM2.stepAux, hupd] at h1 ⊢; exact h1
    | succ m ih =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate m ()))
        (kUAcc M₁ M₂ Mf) (() :: S₀ (kUAcc M₁ M₂ Mf))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩
          (some ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (by simp [S1]) (by simp [S1, ha, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update S1 (kUCur M₁ M₂ Mf) [])
            (kUAcc M₁ M₂ Mf) (List.replicate (m + (a + 1)) ()) =
          Function.update (Function.update S₀ (kUCur M₁ M₂ Mf) [])
            (kUAcc M₁ M₂ Mf) (List.replicate (m + 1 + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUAcc M₁ M₂ Mf
        · subst hk1; simp [show m + (a + 1) = m + 1 + a by omega]
        · by_cases hk2 : k' = kUCur M₁ M₂ Mf
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hterm : ∀ (i : Fin D) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)) (a : ℕ),
      S₀ (kUN M₁ M₂ Mf) = List.replicate n () →
      S₀ (kUAcc M₁ M₂ Mf) = List.replicate a () →
      S₀ (kUCur M₁ M₂ Mf) = [] →
      S₀ (kUNext M₁ M₂ Mf) = [] →
      S₀ (kUTmp M₁ M₂ Mf) = [] →
      EvalsToInTime tm.step
        ⟨some (wrap (i, ⟨0, i.pos⟩, .termInit)), (none, r), S₀⟩
        (some ⟨some (if h : i.val + 1 < D then wrap (⟨i.val + 1, h⟩, ⟨0, i.pos⟩, .termInit)
          else lExit), (none, r),
          Function.update S₀ (kUAcc M₁ M₂ Mf) (List.replicate (p.coeff i.val * n ^ i.val + a) ())⟩)
        (D * (p.eval (n + 1) * (3 * n + 4) + 3) + 3) := by
    intro i S₀ a hN0 hAcc0 hCur0 hNext0 hTmp0
    have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, ⟨0, i.pos⟩, .termInit)), (none, r), S₀⟩ _ rfl
    rw [hm] at h1
    dsimp only [polyStmt] at h1
    rw [stepAux_pushUnits] at h1
    simp only [hCur0, List.append_nil, cast_eq] at h1
    let S1 := Function.update S₀ (kUCur M₁ M₂ Mf) (List.replicate (p.coeff i.val) ())
    have hcle : p.coeff i.val * (n + 1) ^ i.val ≤ p.eval (n + 1) := poly_coeff_le_eval p n i.val
    have hcle_n : p.coeff i.val * n ^ i.val ≤ p.eval (n + 1) :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans hcle
    by_cases h0 : i.val = 0
    · simp only [dif_pos h0, TM2.stepAux] at h1
      have h2 := haddAcc i S1 (p.coeff i.val) a (by simp [S1]) (by simp [S1, hAcc0])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ h1 h2
      have hfin : Function.update (Function.update S1 (kUCur M₁ M₂ Mf) [])
            (kUAcc M₁ M₂ Mf) (List.replicate (p.coeff i.val + a) ()) =
          Function.update S₀ (kUAcc M₁ M₂ Mf) (List.replicate (p.coeff i.val * n ^ i.val + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUAcc M₁ M₂ Mf
        · subst hk1; simp [h0]
        · by_cases hk2 : k' = kUCur M₁ M₂ Mf
          · subst hk2; simp [hk1, hCur0]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      have hD1 : 1 ≤ D := by omega
      have hcoeff_le : p.coeff i.val ≤ p.eval (n + 1) := by simpa [h0] using hcle_n
      have hmul1 : p.eval (n + 1) ≤ p.eval (n + 1) * (3 * n + 4) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul2 : p.eval (n + 1) * (3 * n + 4) + 3 ≤ D * (p.eval (n + 1) * (3 * n + 4) + 3) :=
        Nat.le_mul_of_pos_left _ hD1
      exact evalsToInTime_mono htr (by omega)
    · simp only [dif_neg h0, TM2.stepAux] at h1
      have h2 := hmulChain i (i.val - 1) (by omega) S1 (p.coeff i.val)
        (by simp [S1]) (by simp [S1, hN0]) (by simp [S1, hNext0]) (by simp [S1, hTmp0])
      have hi1 : i.val - 1 + 1 = i.val := by omega
      rw [hi1] at h2
      let S2 := Function.update S1 (kUCur M₁ M₂ Mf) (List.replicate (p.coeff i.val * n ^ i.val) ())
      have h3 := haddAcc i S2 (p.coeff i.val * n ^ i.val) a (by simp [S2]) (by simp [S2, S1, hAcc0])
      have h12 := EvalsToInTime.trans tm.step 1 _ _ _ _ h1 h2
      have h123 := EvalsToInTime.trans tm.step _ _ _ _ _ h12 h3
      have hfin : Function.update (Function.update S2 (kUCur M₁ M₂ Mf) [])
            (kUAcc M₁ M₂ Mf) (List.replicate (p.coeff i.val * n ^ i.val + a) ()) =
          Function.update S₀ (kUAcc M₁ M₂ Mf) (List.replicate (p.coeff i.val * n ^ i.val + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUAcc M₁ M₂ Mf
        · subst hk1; simp
        · by_cases hk2 : k' = kUCur M₁ M₂ Mf
          · subst hk2; simp [hk1, hCur0]
          · simp [S2, S1, hk1, hk2]
      rw [hfin] at h123
      have hbd_clean : p.coeff i.val * n ^ i.val + 1 +
          (i.val * (p.coeff i.val * (n + 1) ^ i.val * (3 * n + 4) + 2) + 1) ≤
          D * (p.eval (n + 1) * (3 * n + 4) + 3) + 3 := by
        have hstep1 : i.val * (p.coeff i.val * (n + 1) ^ i.val * (3 * n + 4) + 2) ≤
            i.val * (p.eval (n + 1) * (3 * n + 4) + 2) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcle) _)
        have hstep2 : p.eval (n + 1) ≤ p.eval (n + 1) * (3 * n + 4) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hstep3 : (i.val + 1) * (p.eval (n + 1) * (3 * n + 4) + 2) ≤
            D * (p.eval (n + 1) * (3 * n + 4) + 3) :=
          Nat.mul_le_mul i.isLt (by omega)
        have hstep4 : (i.val + 1) * (p.eval (n + 1) * (3 * n + 4) + 2) =
            i.val * (p.eval (n + 1) * (3 * n + 4) + 2) + (p.eval (n + 1) * (3 * n + 4) + 2) := by ring
        omega
      exact evalsToInTime_mono h123 hbd_clean
  -- Chain `i = 0, 1, ..., D - 1`:
  have hchain : ∀ (k : ℕ) (hk : k ≤ D),
      EvalsToInTime tm.step
        ⟨some (wrap (⟨0, by omega⟩, ⟨0, by omega⟩, .termInit)), (none, r), S⟩
        (some ⟨some (if h : k < D then wrap (⟨k, h⟩, ⟨0, by omega⟩, .termInit) else lExit),
          (none, r),
          Function.update S (kUAcc M₁ M₂ Mf)
            (List.replicate (∑ j ∈ Finset.range k, p.coeff j * n ^ j) ())⟩)
        (k * (D * (p.eval (n + 1) * (3 * n + 4) + 3) + 3)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : 0 < D := by omega
      simp only [dif_pos h0, Finset.range_zero, Finset.sum_empty, List.replicate_zero, zero_mul]
      have hupd : Function.update S (kUAcc M₁ M₂ Mf) [] = S :=
        Function.update_eq_self_iff.mpr hAcc.symm
      rw [hupd]
      exact EvalsToInTime.refl _ _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hklt : k < D := by omega
      simp only [dif_pos hklt] at h1
      let Sk := Function.update S (kUAcc M₁ M₂ Mf)
        (List.replicate (∑ j ∈ Finset.range k, p.coeff j * n ^ j) ())
      have h2 := hterm ⟨k, hklt⟩ Sk (∑ j ∈ Finset.range k, p.coeff j * n ^ j)
        (by simp [Sk, hN]) (by simp [Sk]) (by simp [Sk, hCur])
        (by simp [Sk, hNext]) (by simp [Sk, hTmp])
      have htr := EvalsToInTime.trans tm.step _ _ _ _ _ h1 h2
      have hsum : p.coeff k * n ^ k + ∑ j ∈ Finset.range k, p.coeff j * n ^ j =
          ∑ j ∈ Finset.range (k + 1), p.coeff j * n ^ j := by
        rw [Finset.sum_range_succ, add_comm]
      have hupd : Function.update Sk (kUAcc M₁ M₂ Mf)
            (List.replicate (p.coeff k * n ^ k + ∑ j ∈ Finset.range k, p.coeff j * n ^ j) ()) =
          Function.update S (kUAcc M₁ M₂ Mf)
            (List.replicate (∑ j ∈ Finset.range (k + 1), p.coeff j * n ^ j) ()) := by
        simp [Sk, hsum]
      rw [hupd] at htr
      exact evalsToInTime_mono htr (by ring_nf; omega)
  have hfull := hchain D le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at hfull
  have heval : ∑ j ∈ Finset.range D, p.coeff j * n ^ j = p.eval n := by
    rw [hD, Polynomial.eval_eq_sum_range]
  rw [heval] at hfull
  exact evalsToInTime_mono hfull (by dsimp [polyEvalBound]; rw [hD])

/- ### Parsing, triple-counting, and comparing loops for `combTM` -/

private noncomputable def parseX_eval (xs rest : List Bool)
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k, List (cΓ M₁ M₂ Mf k))
    (hIO : S (kIO M₁ M₂ Mf) = BitstringEncoding.delimit xs ++ rest)
    (hXRev : S (kXRev M₁ M₂ Mf) = []) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some (.inl .parseX), (none, r), S⟩
      (some ⟨some (.inl .checkY), (none, r),
        Function.update (Function.update S (kIO M₁ M₂ Mf) rest)
          (kXRev M₁ M₂ Mf) xs.reverse⟩)
      (xs.length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  have hgen : ∀ (xs' acc : List Bool) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)),
      S₀ (kIO M₁ M₂ Mf) = BitstringEncoding.delimit xs' ++ rest →
      S₀ (kXRev M₁ M₂ Mf) = acc →
      EvalsToInTime tm.step
        ⟨some (.inl .parseX), (none, r), S₀⟩
        (some ⟨some (.inl .checkY), (none, r),
          Function.update (Function.update S₀ (kIO M₁ M₂ Mf) rest)
            (kXRev M₁ M₂ Mf) (xs'.reverse ++ acc)⟩)
        (xs'.length + 1) := by
    intro xs'
    induction xs' with
    | nil =>
      intro acc S₀ h0 h1
      have hst := evalsToInTime_step (tm := tm) ⟨some (.inl .parseX), (none, r), S₀⟩ _ rfl
      simp only [tm, combTM, combProgram, TM2.stepAux, h0, BitstringEncoding.delimit,
        List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
        show (some false == some true) = false from rfl, Bool.cond_false] at hst
      have hupd : Function.update (Function.update S₀ (kIO M₁ M₂ Mf) rest)
          (kXRev M₁ M₂ Mf) ([] ++ acc) = Function.update S₀ (kIO M₁ M₂ Mf) rest := by
        funext k'
        by_cases hk : k' = kXRev M₁ M₂ Mf
        · subst hk; simp [h1]
        · simp [hk]
      change EvalsToInTime tm.step _ (some ⟨some (.inl .checkY), (none, r),
        Function.update (Function.update S₀ (kIO M₁ M₂ Mf) rest) (kXRev M₁ M₂ Mf) ([] ++ acc)⟩) 1
      rw [hupd]
      exact hst
    | cons b t ih =>
      intro acc S₀ h0 h1
      have hst := evalsToInTime_step (tm := tm) ⟨some (.inl .parseX), (none, r), S₀⟩ _ rfl
      simp only [tm, combTM, combProgram, TM2.stepAux, h0, BitstringEncoding.delimit,
        List.cons_append, List.head?_cons, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some, beq_self_eq_true, Bool.cond_true] at hst
      let S1 := Function.update (Function.update S₀ (kIO M₁ M₂ Mf)
        (BitstringEncoding.delimit t ++ rest)) (kXRev M₁ M₂ Mf) (b :: acc)
      have hst' : EvalsToInTime tm.step ⟨some (.inl .parseX), (none, r), S₀⟩
          (some ⟨some (.inl .parseX), (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]
        by_cases hk : k' = kXRev M₁ M₂ Mf
        · subst hk; simp [h1]
        · simp [hk]
      have h2 := ih (b :: acc) S1 (by simp [S1]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' h2
      have hfin : Function.update (Function.update S1 (kIO M₁ M₂ Mf) rest)
            (kXRev M₁ M₂ Mf) (t.reverse ++ b :: acc) =
          Function.update (Function.update S₀ (kIO M₁ M₂ Mf) rest)
            (kXRev M₁ M₂ Mf) ((b :: t).reverse ++ acc) := by
        funext k'
        by_cases hk1 : k' = kXRev M₁ M₂ Mf
        · subst hk1; simp [List.reverse_cons, List.append_assoc]
        · by_cases hk2 : k' = kIO M₁ M₂ Mf
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen xs [] S hIO hXRev

private lemma bitEncode_cons_bool (b : Bool) (w : List Bool) :
    BitstringEncoding.bitEncode (b :: w) = true :: b :: false :: BitstringEncoding.bitEncode w := rfl

private noncomputable def copyTriple_eval
    (kSrc kDst kU : CK M₁ M₂ Mf)
    (hne1 : kSrc ≠ kDst) (hne2 : kSrc ≠ kU) (hne3 : kDst ≠ kU)
    (hDst : cΓ M₁ M₂ Mf kDst = Bool) (hU : cΓ M₁ M₂ Mf kU = Unit)
    (gSrc : cΓ M₁ M₂ Mf kSrc → Bool) (gSrcInv : Bool → cΓ M₁ M₂ Mf kSrc)
    (hg : ∀ b, gSrc (gSrcInv b) = b)
    (lLoop lNext : CL M₁ M₂ Mf p₁ p₂)
    (hm : (combTM M₁ M₂ Mf p₁ p₂).m lLoop =
      .pop kSrc (fun s o => (o.map gSrc, s.2))
        (.branch (fun s => s.1.isSome)
          (.pop kSrc (fun s o => (o.map gSrc, s.2))
            (.pop kSrc (fun s _ => s)
              (.push kDst (fun _ => cast hDst.symm true)
                (.push kDst (fun s => cast hDst.symm (s.1.getD false))
                  (.push kDst (fun _ => cast hDst.symm false)
                    (.push kU (fun _ => cast hU.symm ())
                      (.load (fun s => (none, s.2)) (.goto fun _ => lLoop))))))))
          (.load (fun s => (none, s.2)) (.goto fun _ => lNext))))
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k, List (cΓ M₁ M₂ Mf k))
    (ws : List Bool)
    (hSrc : S kSrc = (BitstringEncoding.bitEncode ws).map gSrcInv)
    (hDst0 : S kDst = []) (hU0 : S kU = []) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r),
        Function.update (Function.update (Function.update S kSrc [])
          kDst ((BitstringEncoding.bitEncode ws).reverse.map (cast hDst.symm)))
          kU (List.replicate ws.length (cast hU.symm ()))⟩)
      (ws.length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  have hgen : ∀ (ws' acc : List Bool) (u : ℕ) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)),
      S₀ kSrc = (BitstringEncoding.bitEncode ws').map gSrcInv →
      S₀ kDst = acc.map (cast hDst.symm) →
      S₀ kU = List.replicate u (cast hU.symm ()) →
      EvalsToInTime tm.step
        ⟨some lLoop, (none, r), S₀⟩
        (some ⟨some lNext, (none, r),
          Function.update (Function.update (Function.update S₀ kSrc [])
            kDst (((BitstringEncoding.bitEncode ws').reverse ++ acc).map (cast hDst.symm)))
            kU (List.replicate (ws'.length + u) (cast hU.symm ()))⟩)
        (ws'.length + 1) := by
    intro ws'
    induction ws' with
    | nil =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S₀⟩ lLoop rfl
      rw [hm] at hst
      simp only [TM2.stepAux, h0, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
        List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
        List.tail_nil] at hst
      have hupd : Function.update (Function.update (Function.update S₀ kSrc [])
          kDst (([] ++ acc).map (cast hDst.symm)))
          kU (List.replicate (0 + u) (cast hU.symm ())) = Function.update S₀ kSrc [] := by
        funext k'
        by_cases hk1 : k' = kU
        · subst hk1; simp [h2, hne2.symm]
        · by_cases hk2 : k' = kDst
          · subst hk2; simp [hk1, h1, hne1.symm]
          · simp [hk1, hk2]
      change EvalsToInTime tm.step _ (some ⟨some lNext, (none, r),
        Function.update (Function.update (Function.update S₀ kSrc [])
          kDst (([] ++ acc).map (cast hDst.symm)))
          kU (List.replicate (0 + u) (cast hU.symm ()))⟩) 1
      rw [hupd]
      exact hst
    | cons b t ih =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S₀⟩ lLoop rfl
      rw [hm] at hst
      rw [bitEncode_cons_bool] at h0
      simp only [TM2.stepAux, h0, List.map_cons, List.head?_cons, Option.map_some, hg,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some, Function.update_of_ne hne1.symm,
        Function.update_of_ne hne2.symm, Function.update_of_ne hne3.symm] at hst
      let S1 := Function.update (Function.update (Function.update S₀ kSrc
          ((BitstringEncoding.bitEncode t).map gSrcInv))
        kDst ((false :: b :: true :: acc).map (cast hDst.symm)))
        kU (List.replicate (u + 1) (cast hU.symm ()))
      have hst' : EvalsToInTime tm.step ⟨some lLoop, (none, r), S₀⟩
          (some ⟨some lLoop, (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]
        by_cases hk1 : k' = kU
        · subst hk1; simp [h2, List.replicate_succ]
        · by_cases hk2 : k' = kDst
          · subst hk2; simp [hk1, h1]
          · by_cases hk3 : k' = kSrc
            · subst hk3; simp [hk1, hk2]
            · simp [hk1, hk2, hk3]
      have hrec := ih (false :: b :: true :: acc) (u + 1) S1
        (by simp [S1, hne1, hne2]) (by simp [S1, hne3]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' hrec
      have hfin : Function.update (Function.update (Function.update S1 kSrc [])
            kDst (((BitstringEncoding.bitEncode t).reverse ++ false :: b :: true :: acc).map (cast hDst.symm)))
            kU (List.replicate (t.length + (u + 1)) (cast hU.symm ())) =
          Function.update (Function.update (Function.update S₀ kSrc [])
            kDst (((BitstringEncoding.bitEncode (b :: t)).reverse ++ acc).map (cast hDst.symm)))
            kU (List.replicate ((b :: t).length + u) (cast hU.symm ())) := by
        funext k'
        by_cases hk1 : k' = kU
        · subst hk1; simp [show t.length + (u + 1) = t.length + 1 + u by omega]
        · by_cases hk2 : k' = kDst
          · subst hk2
            simp [hk1, bitEncode_cons_bool, List.reverse_cons, List.append_assoc]
          · by_cases hk3 : k' = kSrc
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen ws [] 0 S hSrc (by simp [hDst0]) (by simp [hU0])

private noncomputable def countXT_eval
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k, List (cΓ M₁ M₂ Mf k))
    (xs : List Bool)
    (hXRev : S (kXRev M₁ M₂ Mf) = (BitstringEncoding.bitEncode xs).reverse)
    (hX : S (kX M₁ M₂ Mf) = []) (hUN : S (kUN M₁ M₂ Mf) = []) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some (.inl .countXT), (none, r), S⟩
      (some ⟨some (.inr (.inl (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))),
        (none, r),
        Function.update (Function.update (Function.update S (kXRev M₁ M₂ Mf) [])
          (kX M₁ M₂ Mf) (BitstringEncoding.bitEncode xs))
          (kUN M₁ M₂ Mf) (List.replicate xs.length ())⟩)
      (xs.length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  have hrev_append : ∀ (l₁ l₂ : List Bool),
      BitstringEncoding.bitEncode (l₁ ++ l₂) =
        BitstringEncoding.bitEncode l₁ ++ BitstringEncoding.bitEncode l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => rfl
    | cons b t ih => simp [bitEncode_cons_bool, ih]
  have hgen : ∀ (ys : List Bool) (acc : List Bool) (u : ℕ) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)),
      S₀ (kXRev M₁ M₂ Mf) = (BitstringEncoding.bitEncode ys).reverse →
      S₀ (kX M₁ M₂ Mf) = acc →
      S₀ (kUN M₁ M₂ Mf) = List.replicate u () →
      EvalsToInTime tm.step
        ⟨some (.inl .countXT), (none, r), S₀⟩
        (some ⟨some (.inr (.inl (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))),
          (none, r),
          Function.update (Function.update (Function.update S₀ (kXRev M₁ M₂ Mf) [])
            (kX M₁ M₂ Mf) (BitstringEncoding.bitEncode ys ++ acc))
            (kUN M₁ M₂ Mf) (List.replicate (ys.length + u) ())⟩)
        (ys.length + 1) := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (.inl .countXT), (none, r), S₀⟩ _ rfl
      simp only [tm, combTM, combProgram, TM2.stepAux, h0,
        show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
        List.reverse_nil, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil] at hst
      have hupd : Function.update (Function.update (Function.update S₀ (kXRev M₁ M₂ Mf) [])
          (kX M₁ M₂ Mf) ([] ++ acc))
          (kUN M₁ M₂ Mf) (List.replicate (0 + u) ()) = Function.update S₀ (kXRev M₁ M₂ Mf) [] := by
        funext k'
        by_cases hk1 : k' = kUN M₁ M₂ Mf
        · subst hk1; simp [h2]
        · by_cases hk2 : k' = kX M₁ M₂ Mf
          · subst hk2; simp [hk1, h1]
          · simp [hk1, hk2]
      change EvalsToInTime tm.step _ (some ⟨some (.inr (.inl (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))),
        (none, r),
        Function.update (Function.update (Function.update S₀ (kXRev M₁ M₂ Mf) [])
          (kX M₁ M₂ Mf) ([] ++ acc))
          (kUN M₁ M₂ Mf) (List.replicate (0 + u) ())⟩) 1
      rw [hupd]
      exact hst
    | append_singleton t b ih =>
      intro acc u S₀ h0 h1 h2
      have hrev : (BitstringEncoding.bitEncode (t ++ [b])).reverse =
          false :: b :: true :: (BitstringEncoding.bitEncode t).reverse := by
        rw [hrev_append, List.reverse_append]
        rfl
      have hst := evalsToInTime_step (tm := tm) ⟨some (.inl .countXT), (none, r), S₀⟩ _ rfl
      simp only [tm, combTM, combProgram, TM2.stepAux, h0, hrev, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some] at hst
      let S1 := Function.update (Function.update (Function.update S₀ (kXRev M₁ M₂ Mf)
          (BitstringEncoding.bitEncode t).reverse)
        (kX M₁ M₂ Mf) (true :: b :: false :: acc))
        (kUN M₁ M₂ Mf) (List.replicate (u + 1) ())
      have hst' : EvalsToInTime tm.step ⟨some (.inl .countXT), (none, r), S₀⟩
          (some ⟨some (.inl .countXT), (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]
        by_cases hk1 : k' = kUN M₁ M₂ Mf
        · subst hk1; simp [h2, List.replicate_succ]
        · by_cases hk2 : k' = kX M₁ M₂ Mf
          · subst hk2; simp [hk1, h1]
          · by_cases hk3 : k' = kXRev M₁ M₂ Mf
            · subst hk3; simp [hk1, hk2]
            · simp [hk1, hk2, hk3]
      have hrec := ih (true :: b :: false :: acc) (u + 1) S1
        (by simp [S1]) (by simp [S1]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' hrec
      have hfin : Function.update (Function.update (Function.update S1 (kXRev M₁ M₂ Mf) [])
            (kX M₁ M₂ Mf) (BitstringEncoding.bitEncode t ++ true :: b :: false :: acc))
            (kUN M₁ M₂ Mf) (List.replicate (t.length + (u + 1)) ()) =
          Function.update (Function.update (Function.update S₀ (kXRev M₁ M₂ Mf) [])
            (kX M₁ M₂ Mf) (BitstringEncoding.bitEncode (t ++ [b]) ++ acc))
            (kUN M₁ M₂ Mf) (List.replicate ((t ++ [b]).length + u) ()) := by
        funext k'
        by_cases hk1 : k' = kUN M₁ M₂ Mf
        · subst hk1; simp [show t.length + (u + 1) = t.length + 1 + u by omega]
        · by_cases hk2 : k' = kX M₁ M₂ Mf
          · subst hk2
            rw [hrev_append]
            simp [hk1, bitEncode_cons_bool, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
              List.append_assoc]
          · by_cases hk3 : k' = kXRev M₁ M₂ Mf
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen xs [] 0 S hXRev hX hUN

private noncomputable def cmp_loop_eval
    (lCmp lLe lGt : CL M₁ M₂ Mf p₁ p₂)
    (hm : (combTM M₁ M₂ Mf p₁ p₂).m lCmp =
      .pop (kUW M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
        (.branch (fun s => s.1.isSome)
          (.pop (kUAcc M₁ M₂ Mf) (fun s o => (o.map fun _ => true, s.2))
            (.branch (fun s => s.1.isSome)
              (.load (fun s => (none, s.2)) (.goto fun _ => lCmp))
              (.load (fun s => (none, s.2)) (.goto fun _ => lGt))))
          (.load (fun s => (none, s.2)) (.goto fun _ => lLe))))
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k, List (cΓ M₁ M₂ Mf k)) (a b : ℕ)
    (ha : S (kUW M₁ M₂ Mf) = List.replicate a ())
    (hb : S (kUAcc M₁ M₂ Mf) = List.replicate b ()) :
    if a ≤ b then
      EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
        ⟨some lCmp, (none, r), S⟩
        (some ⟨some lLe, (none, r),
          Function.update (Function.update S (kUW M₁ M₂ Mf) [])
            (kUAcc M₁ M₂ Mf) (List.replicate (b - a) ())⟩)
        (a + 1)
    else
      EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
        ⟨some lCmp, (none, r), S⟩
        (some ⟨some lGt, (none, r),
          Function.update (Function.update S (kUW M₁ M₂ Mf) (List.replicate (a - b - 1) ()))
            (kUAcc M₁ M₂ Mf) []⟩)
        (b + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  induction a generalizing b S with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h1 := evalsToInTime_step (tm := tm) ⟨some lCmp, (none, r), S⟩ lCmp rfl
    rw [hm] at h1
    simp only [TM2.stepAux, ha, List.replicate_zero, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update (Function.update S (kUW M₁ M₂ Mf) [])
        (kUAcc M₁ M₂ Mf) (List.replicate b ()) = Function.update S (kUW M₁ M₂ Mf) [] := by
      funext k'
      by_cases hk1 : k' = kUAcc M₁ M₂ Mf
      · subst hk1; simp [hb]
      · simp [hk1]
    simpa [hupd] using h1
  | succ a ih =>
    have hneUW : kUAcc M₁ M₂ Mf ≠ kUW M₁ M₂ Mf := fun h => by cases h
    cases b with
    | zero =>
      simp only [show ¬ a + 1 ≤ 0 by omega, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
      have h1 := evalsToInTime_step (tm := tm) ⟨some lCmp, (none, r), S⟩ lCmp rfl
      rw [hm] at h1
      simp only [TM2.stepAux, ha, hb, List.replicate_succ, List.replicate_zero,
        List.head?_cons, List.head?_nil, Option.map_some, Option.map_none,
        Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false,
        List.tail_cons, List.tail_nil, Function.update_of_ne hneUW] at h1
      exact h1
    | succ b =>
      have h1 := evalsToInTime_step (tm := tm) ⟨some lCmp, (none, r), S⟩ lCmp rfl
      rw [hm] at h1
      simp only [TM2.stepAux, ha, hb, List.replicate_succ, List.head?_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_of_ne hneUW] at h1
      let S1 := Function.update (Function.update S (kUW M₁ M₂ Mf) (List.replicate a ()))
        (kUAcc M₁ M₂ Mf) (List.replicate b ())
      have hrec := ih S1 b (by simp [S1]) (by simp [S1])
      by_cases hab : a ≤ b
      · have hab' : a + 1 ≤ b + 1 := by omega
        simp only [hab, hab', ↓reduceIte] at hrec ⊢
        have htr := EvalsToInTime.trans tm.step 1 (a + 1) _ _ _ h1 hrec
        have hfin : Function.update (Function.update S1 (kUW M₁ M₂ Mf) [])
              (kUAcc M₁ M₂ Mf) (List.replicate (b - a) ()) =
            Function.update (Function.update S (kUW M₁ M₂ Mf) [])
              (kUAcc M₁ M₂ Mf) (List.replicate (b + 1 - (a + 1)) ()) := by
          funext k'
          by_cases hk1 : k' = kUAcc M₁ M₂ Mf
          · subst hk1; simp
          · by_cases hk2 : k' = kUW M₁ M₂ Mf
            · subst hk2; simp [hk1]
            · simp [S1, hk1, hk2]
        rw [hfin] at htr
        exact evalsToInTime_mono htr (by omega)
      · have hab' : ¬ a + 1 ≤ b + 1 := by omega
        simp only [hab, hab', ↓reduceIte] at hrec ⊢
        have htr := EvalsToInTime.trans tm.step 1 (b + 1) _ _ _ h1 hrec
        have hfin : Function.update (Function.update S1 (kUW M₁ M₂ Mf) (List.replicate (a - b - 1) ()))
              (kUAcc M₁ M₂ Mf) [] =
            Function.update (Function.update S (kUW M₁ M₂ Mf) (List.replicate (a + 1 - (b + 1) - 1) ()))
              (kUAcc M₁ M₂ Mf) [] := by
          funext k'
          by_cases hk1 : k' = kUAcc M₁ M₂ Mf
          · subst hk1; simp
          · by_cases hk2 : k' = kUW M₁ M₂ Mf
            · subst hk2; simp [hk1]
            · simp [S1, hk1, hk2]
        rw [hfin] at htr
        exact evalsToInTime_mono htr (by omega)

private noncomputable def failWRev_eval
    (lFail : CL M₁ M₂ Mf p₁ p₂)
    (hm : (combTM M₁ M₂ Mf p₁ p₂).m lFail =
      .pop (kWRev M₁ M₂ Mf) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2)) (.goto fun _ => lFail))
          (.push (kIO M₁ M₂ Mf) (fun _ => false)
            (.load (fun s => (none, s.2)) .halt))))
    (r : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ) (S : ∀ k, List (cΓ M₁ M₂ Mf k))
    (hAll : ∀ k, k ≠ kWRev M₁ M₂ Mf → S k = []) :
    EvalsToInTime (combTM M₁ M₂ Mf p₁ p₂).step
      ⟨some lFail, (none, r), S⟩
      (some ⟨none, (none, r),
        Function.update (fun _ => []) (kIO M₁ M₂ Mf) [false]⟩)
      ((S (kWRev M₁ M₂ Mf)).length + 1) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  generalize hL : S (kWRev M₁ M₂ Mf) = L
  induction L generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lFail, (none, r), S⟩ lFail rfl
    rw [hm] at h1
    simp only [TM2.stepAux, hL, List.head?_nil, Option.isSome_none, Bool.cond_false,
      List.tail_nil] at h1
    have hfin : Function.update (Function.update S (kWRev M₁ M₂ Mf) [])
        (kIO M₁ M₂ Mf) (false :: Function.update S (kWRev M₁ M₂ Mf) [] (kIO M₁ M₂ Mf)) =
        Function.update (fun k => ([] : List (cΓ M₁ M₂ Mf k))) (kIO M₁ M₂ Mf) [false] := by
      funext k'
      by_cases hk : k' = kIO M₁ M₂ Mf
      · subst hk; simp [hAll (kIO M₁ M₂ Mf) (fun h => by cases h)]
      · by_cases hk2 : k' = kWRev M₁ M₂ Mf
        · subst hk2; simp [hk]
        · simp [hk, hk2, hAll k' hk2]
    simpa [hfin] using h1
  | cons b t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lFail, (none, r), S⟩ lFail rfl
    rw [hm] at h1
    simp only [TM2.stepAux, hL, List.head?_cons, Option.isSome_some, Bool.cond_true,
      List.tail_cons] at h1
    let S1 := Function.update S (kWRev M₁ M₂ Mf) t
    have h2 := ih S1 (fun k hk => by simp [S1, hk, hAll k hk]) (by simp [S1])
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    exact evalsToInTime_mono htr (by simp)

/- ### Putting the combined poly-time proof together -/

private noncomputable def combPolyTime : Polynomial ℕ :=
  let cF := tmMaxPush Mf.tm + 1
  let qF : Polynomial ℕ := Polynomial.X + Polynomial.C cF * Mf.time
  let polyP1 : Polynomial ℕ :=
    Polynomial.C (D1 p₁) *
      (Polynomial.C (D1 p₁) * (p₁.comp (Polynomial.X + 1) * (3 * Polynomial.X + 4) + 3) + 3)
  let polyP2 : Polynomial ℕ :=
    Polynomial.C (D2 p₂) *
      (Polynomial.C (D2 p₂) * (p₂.comp (qF + 1) * (3 * qF + 4) + 3) + 3)
  let qIn2 : Polynomial ℕ := 6 * qF + Polynomial.X + 1
  100 + 20 * Polynomial.X + 10 * qF +
    2 * polyP1 + 2 * polyP2 + Mf.time + M₁.time + M₂.time.comp qIn2

private lemma list_map_cast_rfl {α : Type} (h : α = α) (l : List α) :
    l.map (cast h) = l := by
  induction l <;> simp [*]

private lemma list_map_cast_comp {α β : Type} (h : β = β) (g : α → β) (l : List α) :
    l.map (cast h ∘ g) = l.map g := by
  induction l <;> simp [*]

private lemma poly_eval_succ_le_bound (p : Polynomial ℕ) (m : ℕ) :
    p.eval (m + 1) ≤ polyEvalBound p m := by
  dsimp only [polyEvalBound]
  have hD : 1 ≤ p.natDegree + 1 := Nat.succ_pos _
  have h1 : p.eval (m + 1) ≤ p.eval (m + 1) * (3 * m + 4) + 3 := by
    have := Nat.le_mul_of_pos_right (p.eval (m + 1)) (by omega : 0 < 3 * m + 4)
    omega
  have h2 : p.eval (m + 1) * (3 * m + 4) + 3 ≤
      (p.natDegree + 1) * (p.eval (m + 1) * (3 * m + 4) + 3) + 3 := by
    have := Nat.le_mul_of_pos_left (p.eval (m + 1) * (3 * m + 4) + 3) hD
    omega
  have h3 : (p.natDegree + 1) * (p.eval (m + 1) * (3 * m + 4) + 3) + 3 ≤
      (p.natDegree + 1) * ((p.natDegree + 1) * (p.eval (m + 1) * (3 * m + 4) + 3) + 3) :=
    Nat.le_mul_of_pos_left _ hD
  omega

private lemma poly_eval_polyP (p : Polynomial ℕ) (n : ℕ) :
    polyEvalBound p n =
      (Polynomial.C (p.natDegree + 1) *
        (Polynomial.C (p.natDegree + 1) *
          (p.comp (Polynomial.X + 1) * (3 * Polynomial.X + 4) + 3) + 3)).eval n := by
  simp [polyEvalBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp]

include M₁ M₂ Mf in
private lemma isPolyTime_comb :
    IsPolyTime (fun p : List Bool × List Bool => match p.2 with
      | [] => false
      | true :: w => decide (w.length ≤ p₁.eval p.1.length) && R₁ (p.1, w)
      | false :: w => decide (w.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, w)) := by
  let tm := combTM M₁ M₂ Mf p₁ p₂
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := combPolyTime M₁ M₂ Mf p₁ p₂
    outputsFun := fun p => Classical.choice ?_ }⟩
  rcases p with ⟨x, y⟩
  let r0 : Mf.tm.σ × M₁.tm.σ × M₂.tm.σ :=
    (Mf.tm.initialState, M₁.tm.initialState, M₂.tm.initialState)
  let inLen : ℕ := (BitstringEncoding.bitEncode (x, y)).length
  have hinLen : inLen = 2 * (3 * x.length) + 1 + 3 * y.length := by
    change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
      BitstringEncoding.bitEncode y).length = _
    rw [List.length_append, BitstringEncoding.length_delimit,
      bitEncode_listBool_length, bitEncode_listBool_length]
  have hx_le : 3 * x.length ≤ inLen := by omega
  have hy_le : 3 * y.length ≤ inLen := by omega
  have hSinit : (initList tm (BitstringEncoding.bitEncode (x, y))) =
      ⟨some (.inl .parseX), (none, r0),
        Function.update (fun _ => []) (kIO M₁ M₂ Mf)
          (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
            BitstringEncoding.bitEncode y)⟩ := by
    dsimp only [initList, tm, combTM]
    congr 1
    funext k
    by_cases hk : k = kIO M₁ M₂ Mf
    · subst hk; rfl
    · simp [hk]
  have hShalt : ∀ b : Bool,
      haltList tm [b] =
        ⟨none, (none, r0), Function.update (fun _ => []) (kIO M₁ M₂ Mf) [b]⟩ := by
    intro b
    dsimp only [haltList, tm, combTM]
    congr 1
    funext k
    by_cases hk : k = kIO M₁ M₂ Mf
    · subst hk; simp
    · simp [hk]
  have hcomb_eval : (combPolyTime M₁ M₂ Mf p₁ p₂).eval inLen =
      100 + 20 * inLen +
      10 * (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) +
      2 * polyEvalBound p₁ inLen +
      2 * polyEvalBound p₂ (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) +
      Mf.time.eval inLen + M₁.time.eval inLen +
      M₂.time.eval (6 * (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) + inLen + 1) := by
    dsimp only [combPolyTime, D1, D2]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_one, polyEvalBound]
  have hmap_refl : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := List.map_id
  have hbool_enc : ∀ b : Bool, BitstringEncoding.instBool.encode b = [b] := fun _ => rfl
  have hbool_enc' : ∀ b : Bool, BitstringEncoding.bitEncode b = [b] := fun _ => rfl
  simp only [TM2OutputsInTime, hmap_refl, hbool_enc, Option.map_some]
  change Nonempty (EvalsToInTime tm.step (initList tm (BitstringEncoding.bitEncode (x, y)))
    (some (haltList tm [match (generalizing := false) y with
      | [] => false
      | true :: w => decide (w.length ≤ p₁.eval x.length) && R₁ (x, w)
      | false :: w => decide (w.length ≤ p₂.eval (f x).length) && R₂ (f x, w)]))
    ((combPolyTime M₁ M₂ Mf p₁ p₂).eval inLen))
  rw [hSinit]
  -- Phase 1: parseX
  let S0 : ∀ k, List (cΓ M₁ M₂ Mf k) :=
    Function.update (fun _ => []) (kIO M₁ M₂ Mf)
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
        BitstringEncoding.bitEncode y)
  have hp1 := parseX_eval M₁ M₂ Mf p₁ p₂ (BitstringEncoding.bitEncode x)
    (BitstringEncoding.bitEncode y) r0 S0 (by simp [S0]) (by simp [S0])
  let S1 := Function.update (Function.update S0 (kIO M₁ M₂ Mf) (BitstringEncoding.bitEncode y))
    (kXRev M₁ M₂ Mf) (BitstringEncoding.bitEncode x).reverse
  -- Phase 2: checkY
  cases y with
  | nil =>
    rw [hShalt false]
    have hchk := evalsToInTime_step (tm := tm) ⟨some (.inl .checkY), (none, r0), S1⟩ _ rfl
    simp only [tm, combTM, combProgram, TM2.stepAux, S1,
      show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
      Function.update_of_ne ((fun h => by cases h) : kIO M₁ M₂ Mf ≠ kXRev M₁ M₂ Mf),
      Function.update_self, List.head?_nil, List.tail_nil] at hchk
    let S2 := Function.update S1 (kIO M₁ M₂ Mf) []
    have hcl := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kXRev M₁ M₂ Mf) (.inl .failXRev_F)
      (.inl .failWRev_F) rfl r0 S2
    let S3 := Function.update S2 (kXRev M₁ M₂ Mf) []
    have hfail := failWRev_eval M₁ M₂ Mf p₁ p₂ (.inl .failWRev_F) rfl r0 S3
      (fun k hk => by
        by_cases hk1 : k = kXRev M₁ M₂ Mf
        · subst hk1; simp [S3]
        · by_cases hk2 : k = kIO M₁ M₂ Mf
          · subst hk2; simp [S3, S2, hk1]
          · simp [S3, S2, S1, S0, hk1, hk2])
    have htot := EvalsToInTime.trans tm.step _ _ _ _ _
      (EvalsToInTime.trans tm.step _ _ _ _ _
        (EvalsToInTime.trans tm.step _ _ _ _ _ hp1 hchk) hcl) hfail
    have hS2len : (S2 (kXRev M₁ M₂ Mf)).length = 3 * x.length := by
      simp [S2, S1, bitEncode_listBool_length]
    have hS3len : (S3 (kWRev M₁ M₂ Mf)).length = 0 := by
      simp [S3, S2, S1, S0]
    rw [hS2len, hS3len, bitEncode_listBool_length] at htot
    rw [hcomb_eval]
    exact ⟨evalsToInTime_mono htot (by omega)⟩
  | cons b yTail =>
    have hchk := evalsToInTime_step (tm := tm) ⟨some (.inl .checkY), (none, r0), S1⟩ _ rfl
    simp only [tm, combTM, combProgram, TM2.stepAux, S1, bitEncode_cons_bool,
      Function.update_of_ne ((fun h => by cases h) : kIO M₁ M₂ Mf ≠ kXRev M₁ M₂ Mf),
      Function.update_self, Function.update_idem, List.head?_cons, List.tail_cons,
      beq_self_eq_true, Bool.cond_true] at hchk
    let S2 := Function.update S1 (kIO M₁ M₂ Mf) (BitstringEncoding.bitEncode yTail)
    have hS2_eq : S2 = Function.update (Function.update (fun k => ([] : List (cΓ M₁ M₂ Mf k)))
        (kIO M₁ M₂ Mf) (BitstringEncoding.bitEncode yTail))
        (kXRev M₁ M₂ Mf) (BitstringEncoding.bitEncode x).reverse := by
      funext k
      by_cases hk1 : k = kXRev M₁ M₂ Mf
      · subst hk1; simp [S2, S1]
      · by_cases hk2 : k = kIO M₁ M₂ Mf
        · subst hk2; simp [S2, hk1]
        · simp [S2, S1, S0, hk1, hk2]
    cases b with
    | true =>
      -- Branch `true :: yTail`
      simp only [beq_self_eq_true, Bool.cond_true] at hchk
      have hcpW := copyTriple_eval M₁ M₂ Mf p₁ p₂
        (kIO M₁ M₂ Mf) (kWRev M₁ M₂ Mf) (kUW M₁ M₂ Mf)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl rfl id id (fun _ => rfl)
        (.inl .copyWT) (.inl .countXT) rfl r0 S2 yTail
        (by simp [hS2_eq]) (by simp [hS2_eq]) (by simp [hS2_eq])
      simp only [list_map_cast_rfl, cast_eq] at hcpW
      let S3 := Function.update (Function.update (Function.update S2 (kIO M₁ M₂ Mf) [])
        (kWRev M₁ M₂ Mf) (BitstringEncoding.bitEncode yTail).reverse)
        (kUW M₁ M₂ Mf) (List.replicate yTail.length ())
      have hcntX := countXT_eval M₁ M₂ Mf p₁ p₂ r0 S3 x
        (by simp [S3, hS2_eq]) (by simp [S3, hS2_eq]) (by simp [S3, hS2_eq])
      let S4 := Function.update (Function.update (Function.update S3 (kXRev M₁ M₂ Mf) [])
        (kX M₁ M₂ Mf) (BitstringEncoding.bitEncode x))
        (kUN M₁ M₂ Mf) (List.replicate x.length ())
      have hpoly1 := polyEval_eval M₁ M₂ Mf p₁ p₂ p₁ (D1 p₁) rfl
        (fun q => .inr (.inl q)) (.inl .cmpT) (fun _ => rfl) r0 S4 x.length
        (by simp [S4]) (by simp [S4, S3, hS2_eq]) (by simp [S4, S3, hS2_eq])
        (by simp [S4, S3, hS2_eq]) (by simp [S4, S3, hS2_eq])
      let S5 := Function.update S4 (kUAcc M₁ M₂ Mf) (List.replicate (p₁.eval x.length) ())
      have hcmp := cmp_loop_eval M₁ M₂ Mf p₁ p₂
        (.inl .cmpT) (.inl .clearAccT) (.inl .failW_T) rfl r0 S5
        yTail.length (p₁.eval x.length) (by simp [S5, S4, S3]) (by simp [S5])
      have hpre := EvalsToInTime.trans tm.step _ _ _ _ _
        (EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _ hp1 hchk) hcpW) hcntX) hpoly1
      by_cases hle : yTail.length ≤ p₁.eval x.length
      · simp only [hle, decide_true, Bool.true_and, ↓reduceIte] at hcmp ⊢
        rw [hShalt (R₁ (x, yTail))]
        let S6 := Function.update (Function.update S5 (kUW M₁ M₂ Mf) [])
          (kUAcc M₁ M₂ Mf) (List.replicate (p₁.eval x.length - yTail.length) ())
        have hclAcc := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUAcc M₁ M₂ Mf)
          (.inl .clearAccT) (.inl .clearNT) rfl r0 S6
        let S7 := Function.update S6 (kUAcc M₁ M₂ Mf) []
        have hclN := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUN M₁ M₂ Mf)
          (.inl .clearNT) (.inl .revXT) rfl r0 S7
        let S8 := Function.update S7 (kUN M₁ M₂ Mf) []
        have hrevX := moveBool_loop_eval M₁ M₂ Mf p₁ p₂ (kX M₁ M₂ Mf) (kXRev M₁ M₂ Mf)
          (fun h => by cases h) rfl id (.inl .revXT) (.inl .loadW1) rfl r0 S8
          (BitstringEncoding.bitEncode x) (by simp [S8, S7, S6, S5, S4, list_map_cast_rfl])
        simp only [List.map_id] at hrevX
        let S9 := Function.update (Function.update S8 (kX M₁ M₂ Mf) [])
          (kXRev M₁ M₂ Mf) ((BitstringEncoding.bitEncode x).reverse ++ S8 (kXRev M₁ M₂ Mf))
        have hS9_xrev : S9 (kXRev M₁ M₂ Mf) = (BitstringEncoding.bitEncode x).reverse := by
          simp [S9, S8, S7, S6, S5, S4]
        have hS9_wrev : S9 (kWRev M₁ M₂ Mf) = (BitstringEncoding.bitEncode yTail).reverse := by
          simp [S9, S8, S7, S6, S5, S4, S3]
        -- Load W onto sub1.k₀, then push false
        have hloadW1 : ∀ (ws : List Bool) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)),
            S₀ (kWRev M₁ M₂ Mf) = ws →
            EvalsToInTime tm.step ⟨some (.inl .loadW1), (none, r0), S₀⟩
              (some ⟨some (.inl .loadX1), (none, r0),
                Function.update (Function.update S₀ (kWRev M₁ M₂ Mf) [])
                  (kSub1 M₁ M₂ Mf M₁.tm.k₀)
                  (M₁.inputAlphabet.symm false :: (ws.reverse.map M₁.inputAlphabet.symm ++
                    S₀ (kSub1 M₁ M₂ Mf M₁.tm.k₀)))⟩)
              (ws.length + 1) := by
          intro ws
          induction ws with
          | nil =>
            intro S₀ h0
            have h1 := evalsToInTime_step (tm := tm) ⟨some (.inl .loadW1), (none, r0), S₀⟩ _ rfl
            simp only [tm, combTM, combProgram, TM2.stepAux, h0, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_nil,
              Function.update_of_ne ((fun h => by cases h) : kSub1 M₁ M₂ Mf M₁.tm.k₀ ≠ kWRev M₁ M₂ Mf)] at h1
            simpa using h1
          | cons c t ih =>
            intro S₀ h0
            have h1 := evalsToInTime_step (tm := tm) ⟨some (.inl .loadW1), (none, r0), S₀⟩ _ rfl
            simp only [tm, combTM, combProgram, TM2.stepAux, h0, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
              Function.update_of_ne ((fun h => by cases h) : kSub1 M₁ M₂ Mf M₁.tm.k₀ ≠ kWRev M₁ M₂ Mf)] at h1
            let Sa := Function.update (Function.update S₀ (kWRev M₁ M₂ Mf) t)
              (kSub1 M₁ M₂ Mf M₁.tm.k₀) (M₁.inputAlphabet.symm c :: S₀ (kSub1 M₁ M₂ Mf M₁.tm.k₀))
            have h2 := ih Sa (by simp [Sa])
            have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
            have hfin : Function.update (Function.update Sa (kWRev M₁ M₂ Mf) [])
                  (kSub1 M₁ M₂ Mf M₁.tm.k₀)
                  (M₁.inputAlphabet.symm false :: (t.reverse.map M₁.inputAlphabet.symm ++
                    Sa (kSub1 M₁ M₂ Mf M₁.tm.k₀))) =
                Function.update (Function.update S₀ (kWRev M₁ M₂ Mf) [])
                  (kSub1 M₁ M₂ Mf M₁.tm.k₀)
                  (M₁.inputAlphabet.symm false :: ((c :: t).reverse.map M₁.inputAlphabet.symm ++
                    S₀ (kSub1 M₁ M₂ Mf M₁.tm.k₀))) := by
              funext k'
              by_cases hk1 : k' = kSub1 M₁ M₂ Mf M₁.tm.k₀
              · subst hk1; simp [Sa, List.reverse_cons, List.map_append, List.append_assoc]
              · by_cases hk2 : k' = kWRev M₁ M₂ Mf
                · subst hk2; simp [hk1]
                · simp [Sa, hk1, hk2]
            rw [hfin] at htr
            exact evalsToInTime_mono htr (by simp)
        have hlw1 := hloadW1 (BitstringEncoding.bitEncode yTail).reverse S9 hS9_wrev
        let S10 := Function.update (Function.update S9 (kWRev M₁ M₂ Mf) [])
          (kSub1 M₁ M₂ Mf M₁.tm.k₀)
          (M₁.inputAlphabet.symm false ::
            ((BitstringEncoding.bitEncode yTail).reverse.reverse.map M₁.inputAlphabet.symm ++
              S9 (kSub1 M₁ M₂ Mf M₁.tm.k₀)))
        have hS10_k0 : S10 (kSub1 M₁ M₂ Mf M₁.tm.k₀) =
            M₁.inputAlphabet.symm false ::
              (BitstringEncoding.bitEncode yTail).map M₁.inputAlphabet.symm := by
          simp [S10, S9, S8, S7, S6, S5, S4, S3, hS2_eq]
        have hlx1 := delimitBool_loop_eval M₁ M₂ Mf p₁ p₂ (kXRev M₁ M₂ Mf)
          (kSub1 M₁ M₂ Mf M₁.tm.k₀) (fun h => by cases h) rfl M₁.inputAlphabet.symm
          (.inl .loadX1) (.inr (.inr (.inr (.inr (.inl M₁.tm.main))))) rfl r0 S10
          (BitstringEncoding.bitEncode x).reverse (by simp [S10, hS9_xrev, list_map_cast_rfl])
        let S11 := Function.update (Function.update S10 (kXRev M₁ M₂ Mf) [])
          (kSub1 M₁ M₂ Mf M₁.tm.k₀)
          ((BitstringEncoding.bitEncode x).reverse.foldl
            (fun a c => M₁.inputAlphabet.symm true :: M₁.inputAlphabet.symm c :: a)
            (S10 (kSub1 M₁ M₂ Mf M₁.tm.k₀)))
        have hS11_k0 : S11 (kSub1 M₁ M₂ Mf M₁.tm.k₀) =
            (BitstringEncoding.bitEncode (x, yTail)).map M₁.inputAlphabet.symm := by
          simp only [S11, Function.update_self, hS10_k0]
          rw [delimit_rev_step, List.reverse_reverse, ← List.map_append]
          rfl
        have hS11_empty : ∀ k', k' ≠ kSub1 M₁ M₂ Mf M₁.tm.k₀ → S11 k' = [] := by
          intro k' hk'
          by_cases h1' : k' = kXRev M₁ M₂ Mf
          · subst h1'; simp [S11, hk']
          · by_cases h2' : k' = kWRev M₁ M₂ Mf
            · subst h2'; simp [S11, S10, hk', h1']
            · by_cases h3' : k' = kX M₁ M₂ Mf
              · subst h3'; simp [S11, S10, S9, hk', h1', h2']
              · by_cases h4' : k' = kUN M₁ M₂ Mf
                · subst h4'; simp [S11, S10, S9, S8, hk', h1', h2', h3']
                · by_cases h5' : k' = kUAcc M₁ M₂ Mf
                  · subst h5'; simp [S11, S10, S9, S8, S7, hk', h1', h2', h3', h4']
                  · by_cases h6' : k' = kUW M₁ M₂ Mf
                    · subst h6'; simp [S11, S10, S9, S8, S7, S6, hk', h1', h2', h3', h4', h5']
                    · by_cases h7' : k' = kIO M₁ M₂ Mf
                      · subst h7'; simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, hk', h1', h2', h3', h4', h5', h6']
                      · simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, hS2_eq, hk', h1', h2', h3', h4', h5', h6', h7']
        -- Run M₁ via evalsTo_embed
        have hM1 := M₁.outputsFun (x, yTail)
        have hmatch1 : matchStks (kSub1 M₁ M₂ Mf) (fun _ => rfl)
            (initList M₁.tm ((BitstringEncoding.bitEncode (x, yTail)).map M₁.inputAlphabet.symm)).stk
            S11 := by
          intro k
          dsimp only [initList]
          split_ifs with hk
          · subst hk; simpa [list_map_cast_comp, list_map_cast_rfl] using hS11_k0
          · have hne : kSub1 M₁ M₂ Mf k ≠ kSub1 M₁ M₂ Mf M₁.tm.k₀ := fun h => hk (by injection h with h'; injection h' with h''; injection h'')
            simpa using hS11_empty _ hne
        obtain ⟨S12, hmatch12, hout12, ⟨hev1⟩⟩ := evalsTo_embed
          (tm := M₁.tm) (tm' := combTM M₁ M₂ Mf p₁ p₂)
          (kSub1 M₁ M₂ Mf) (fun _ _ h => by injection h with h'; injection h' with h''; injection h'')
          (fun _ => rfl)
          (fun l => .inr (.inr (.inr (.inr (.inl l))))) (.inl .finish1)
          (fun s => s.2.2.1) (fun s v => (s.1, s.2.1, v, s.2.2.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _⟩ => rfl)
          (fun _ => rfl) hM1.steps _ _ (none, r0) S11 rfl rfl hM1.evals_in_steps rfl hmatch1
        have hfin1 := evalsToInTime_step (tm := tm)
          ⟨some (.inl .finish1), (none, r0), S12⟩ _ rfl
        have hS12_k1 : S12 (kSub1 M₁ M₂ Mf M₁.tm.k₁) = [M₁.outputAlphabet.symm (R₁ (x, yTail))] := by
          have := hmatch12 M₁.tm.k₁
          simpa [haltList, list_map_cast_comp, list_map_cast_rfl, hbool_enc'] using this
        have hS12_empty : ∀ k', k' ≠ kSub1 M₁ M₂ Mf M₁.tm.k₁ → S12 k' = [] := by
          intro k' hk'
          rcases k' with k | k | k | k
          · rw [← hout12 (.inl k) (fun _ h => by cases h)]
            exact hS11_empty _ (fun h => by cases h)
          · rw [← hout12 (.inr (.inl k)) (fun _ h => by cases h)]
            exact hS11_empty _ (fun h => by cases h)
          · have hne : k ≠ M₁.tm.k₁ := fun h => hk' (congrArg (kSub1 M₁ M₂ Mf) h)
            have := hmatch12 k
            simpa [haltList, hne] using this
          · rw [← hout12 (.inr (.inr (.inr k))) (fun _ h => by cases h)]
            exact hS11_empty _ (fun h => by cases h)
        simp only [tm, combTM, combProgram, TM2.stepAux, hS12_k1, List.head?_cons,
          Option.map_some, Equiv.apply_symm_apply, Option.getD_some, List.tail_cons] at hfin1
        have hfin1_eq : Function.update (Function.update S12 (kSub1 M₁ M₂ Mf M₁.tm.k₁) [])
            (kIO M₁ M₂ Mf) (R₁ (x, yTail) :: Function.update S12 (kSub1 M₁ M₂ Mf M₁.tm.k₁) []
              (kIO M₁ M₂ Mf)) =
            Function.update (fun k => ([] : List (cΓ M₁ M₂ Mf k))) (kIO M₁ M₂ Mf) [R₁ (x, yTail)] := by
          funext k'
          by_cases hk1 : k' = kIO M₁ M₂ Mf
          · subst hk1; simp [hS12_empty (kIO M₁ M₂ Mf) (fun h => by cases h)]
          · by_cases hk2 : k' = kSub1 M₁ M₂ Mf M₁.tm.k₁
            · subst hk2; simp [hk1]
            · simp [hk1, hk2, hS12_empty k' hk2]
        rw [hfin1_eq] at hfin1
        have htot := EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _
              (EvalsToInTime.trans tm.step _ _ _ _ _
                (EvalsToInTime.trans tm.step _ _ _ _ _
                  (EvalsToInTime.trans tm.step _ _ _ _ _
                    (EvalsToInTime.trans tm.step _ _ _ _ _
                      (EvalsToInTime.trans tm.step _ _ _ _ _ hpre hcmp)
                      hclAcc) hclN) hrevX) hlw1) hlx1) hev1) hfin1
        have hM1_le : hM1.steps ≤ M₁.time.eval inLen := by
          have hlen_le : (BitstringEncoding.bitEncode (x, yTail)).length ≤ inLen := by
            change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
              BitstringEncoding.bitEncode yTail).length ≤ inLen
            rw [List.length_append, BitstringEncoding.length_delimit,
              bitEncode_listBool_length, bitEncode_listBool_length, hinLen, List.length_cons]
            omega
          exact hM1.steps_le_m.trans (poly_eval_mono M₁.time hlen_le)
        have hp1_le : polyEvalBound p₁ x.length ≤ polyEvalBound p₁ inLen := by
          dsimp [polyEvalBound]
          have h1' : p₁.eval (x.length + 1) ≤ p₁.eval (inLen + 1) :=
            poly_eval_mono p₁ (by omega)
          have h2' : 3 * x.length + 4 ≤ 3 * inLen + 4 := by omega
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul h1' h2') _)) _)
        have hpe1_le : p₁.eval x.length ≤ polyEvalBound p₁ inLen := by
          have h1' : p₁.eval x.length ≤ p₁.eval (inLen + 1) := poly_eval_mono p₁ (by omega)
          exact h1'.trans (poly_eval_succ_le_bound p₁ inLen)
        have hlen_S6 : (S6 (kUAcc M₁ M₂ Mf)).length = p₁.eval x.length - yTail.length := by simp [S6]
        have hlen_S7 : (S7 (kUN M₁ M₂ Mf)).length = x.length := by simp [S7, S6, S5, S4]
        refine ⟨evalsToInTime_mono htot ?_⟩
        rw [hlen_S6, hlen_S7, hcomb_eval]
        simp only [List.length_reverse, bitEncode_listBool_length]
        have hyt : yTail.length ≤ inLen := by
          have hlen := hinLen
          rw [List.length_cons] at hlen
          linarith only [hlen]
        have hsub : p₁.eval x.length - yTail.length ≤ p₁.eval x.length := Nat.sub_le _ _
        have hstep : 1 + (hM1.steps + (3 * x.length + 1 + (3 * yTail.length + 1 +
            (3 * x.length + 1 + (x.length + 1 + (p₁.eval x.length - yTail.length + 1 +
            (yTail.length + 1 + (polyEvalBound p₁ x.length + (x.length + 1 +
            (yTail.length + 1 + (1 + (3 * x.length + 1)))))))))))) ≤
            100 + 20 * inLen + 2 * polyEvalBound p₁ inLen + M₁.time.eval inLen := by
          linarith only [hx_le, hyt, hM1_le, hp1_le, hpe1_le, hsub]
        refine hstep.trans ?_
        generalize (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen = z
        omega
      · -- `yTail.length > p₁.eval x.length`
        simp only [hle, decide_false, Bool.false_and, ↓reduceIte] at hcmp ⊢
        rw [hShalt false]
        let S6 := Function.update (Function.update S5 (kUW M₁ M₂ Mf)
          (List.replicate (yTail.length - p₁.eval x.length - 1) ())) (kUAcc M₁ M₂ Mf) []
        have hclW := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUW M₁ M₂ Mf) (.inl .failW_T) (.inl .failN_T) rfl r0 S6
        let S7 := Function.update S6 (kUW M₁ M₂ Mf) []
        have hclN := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUN M₁ M₂ Mf) (.inl .failN_T) (.inl .failX_T) rfl r0 S7
        let S8 := Function.update S7 (kUN M₁ M₂ Mf) []
        have hclX := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kX M₁ M₂ Mf) (.inl .failX_T) (.inl .failWRev_T) rfl r0 S8
        let S9 := Function.update S8 (kX M₁ M₂ Mf) []
        have hfail := failWRev_eval M₁ M₂ Mf p₁ p₂ (.inl .failWRev_T) rfl r0 S9
          (fun k hk => by
            by_cases h1' : k = kX M₁ M₂ Mf
            · subst h1'; simp [S9]
            · by_cases h2' : k = kUN M₁ M₂ Mf
              · subst h2'; simp [S9, S8, h1']
              · by_cases h3' : k = kUW M₁ M₂ Mf
                · subst h3'; simp [S9, S8, S7, h1', h2']
                · by_cases h4' : k = kUAcc M₁ M₂ Mf
                  · subst h4'; simp [S9, S8, S7, S6, h1', h2', h3']
                  · by_cases h5' : k = kXRev M₁ M₂ Mf
                    · subst h5'; simp [S9, S8, S7, S6, S5, S4, h1', h2', h3', h4']
                    · by_cases h6' : k = kIO M₁ M₂ Mf
                      · subst h6'; simp [S9, S8, S7, S6, S5, S4, S3, h1', h2', h3', h4', h5']
                      · simp [S9, S8, S7, S6, S5, S4, S3, hS2_eq, hk, h1', h2', h3', h4', h5', h6'])
        have htot := EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _
              (EvalsToInTime.trans tm.step _ _ _ _ _
                (EvalsToInTime.trans tm.step _ _ _ _ _ hpre hcmp)
                hclW) hclN) hclX) hfail
        have hp1_le : polyEvalBound p₁ x.length ≤ polyEvalBound p₁ inLen := by
          dsimp [polyEvalBound]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right
              (Nat.mul_le_mul (poly_eval_mono p₁ (by omega)) (by omega)) _)) _)
        have hS6w : (S6 (kUW M₁ M₂ Mf)).length = yTail.length - p₁.eval x.length - 1 := by simp [S6]
        have hS7n : (S7 (kUN M₁ M₂ Mf)).length = x.length := by simp [S7, S6, S5, S4]
        have hS8x : (S8 (kX M₁ M₂ Mf)).length = 3 * x.length := by simp [S8, S7, S6, S5, S4, bitEncode_listBool_length]
        have hS9w : (S9 (kWRev M₁ M₂ Mf)).length = 3 * yTail.length := by
          simp [S9, S8, S7, S6, S5, S4, S3, bitEncode_listBool_length]
        rw [hS6w, hS7n, hS8x, hS9w, bitEncode_listBool_length] at htot
        rw [hcomb_eval]
        have hyt : yTail.length ≤ inLen := by simp only [List.length_cons] at hinLen; omega
        exact ⟨evalsToInTime_mono htot (by omega)⟩
    | false =>
      -- Branch `false :: yTail`
      simp only [show (some false == some true) = false from rfl, Bool.cond_false] at hchk
      have hcpW := copyTriple_eval M₁ M₂ Mf p₁ p₂
        (kIO M₁ M₂ Mf) (kWRev M₁ M₂ Mf) (kUW M₁ M₂ Mf)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl rfl id id (fun _ => rfl)
        (.inl .copyWF) (.inl .loadMf) rfl r0 S2 yTail
        (by simp [hS2_eq]) (by simp [hS2_eq]) (by simp [hS2_eq])
      simp only [list_map_cast_rfl, cast_eq] at hcpW
      let S3 := Function.update (Function.update (Function.update S2 (kIO M₁ M₂ Mf) [])
        (kWRev M₁ M₂ Mf) (BitstringEncoding.bitEncode yTail).reverse)
        (kUW M₁ M₂ Mf) (List.replicate yTail.length ())
      have hlmf := moveBool_loop_eval M₁ M₂ Mf p₁ p₂ (kXRev M₁ M₂ Mf) (kSubf M₁ M₂ Mf Mf.tm.k₀)
        (fun h => by cases h) rfl Mf.inputAlphabet.symm (.inl .loadMf) (.inr (.inr (.inr (.inl Mf.tm.main))))
        rfl r0 S3 (BitstringEncoding.bitEncode x).reverse (by simp [S3, hS2_eq, list_map_cast_rfl])
      let S4 := Function.update (Function.update S3 (kXRev M₁ M₂ Mf) [])
        (kSubf M₁ M₂ Mf Mf.tm.k₀)
        ((BitstringEncoding.bitEncode x).reverse.reverse.map Mf.inputAlphabet.symm ++
          S3 (kSubf M₁ M₂ Mf Mf.tm.k₀))
      have hS4_k0 : S4 (kSubf M₁ M₂ Mf Mf.tm.k₀) =
          (BitstringEncoding.bitEncode x).map Mf.inputAlphabet.symm := by
        simp [S4, S3, hS2_eq]
      -- Run Mf via evalsTo_embed
      have hMf := Mf.outputsFun x
      have hmatchf : matchStks (kSubf M₁ M₂ Mf) (fun _ => rfl)
          (initList Mf.tm ((BitstringEncoding.bitEncode x).map Mf.inputAlphabet.symm)).stk S4 := by
        intro k
        dsimp only [initList]
        split_ifs with hk
        · subst hk; simpa [list_map_cast_comp, list_map_cast_rfl] using hS4_k0
        · have hne : kSubf M₁ M₂ Mf k ≠ kSubf M₁ M₂ Mf Mf.tm.k₀ :=
            fun h => hk (by injection h with h'; injection h')
          simp [S4, S3, hS2_eq, hne]
      obtain ⟨S5, hmatch5, hout5, ⟨hevf⟩⟩ := evalsTo_embed
        (tm := Mf.tm) (tm' := combTM M₁ M₂ Mf p₁ p₂)
        (kSubf M₁ M₂ Mf) (fun _ _ h => by injection h with h'; injection h')
        (fun _ => rfl)
        (fun l => .inr (.inr (.inr (.inl l)))) (.inl .readMf)
        (fun s => s.2.1) (fun s v => (s.1, v, s.2.2.1, s.2.2.2))
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _⟩ => rfl)
        (fun _ => rfl) hMf.steps _ _ (none, r0) S4 rfl rfl hMf.evals_in_steps rfl hmatchf
      have hS5_k1 : S5 (kSubf M₁ M₂ Mf Mf.tm.k₁) =
          (BitstringEncoding.bitEncode (f x)).map Mf.outputAlphabet.symm := by
        have := hmatch5 Mf.tm.k₁
        simpa [haltList, list_map_cast_comp, list_map_cast_rfl] using this
      have hS5_subf_other : ∀ k, k ≠ Mf.tm.k₁ → S5 (kSubf M₁ M₂ Mf k) = [] := by
        intro k hk
        have := hmatch5 k
        simpa [haltList, hk] using this
      have hS5_out : ∀ k, S5 (.inl k) = S4 (.inl k) :=
        fun k => (hout5 (.inl k) (fun _ h => by cases h)).symm
      have hS5_sub1 : ∀ k, S5 (kSub1 M₁ M₂ Mf k) = [] := by
        intro k
        rw [← hout5 (kSub1 M₁ M₂ Mf k) (fun _ h => by cases h)]
        simp [S4, S3, hS2_eq]
      have hS5_sub2 : ∀ k, S5 (kSub2 M₁ M₂ Mf k) = [] := by
        intro k
        rw [← hout5 (kSub2 M₁ M₂ Mf k) (fun _ h => by cases h)]
        simp [S4, S3, hS2_eq]
      -- Read Mf output onto kXRev and count length in kUN
      have hreadMf := copyTriple_eval M₁ M₂ Mf p₁ p₂
        (kSubf M₁ M₂ Mf Mf.tm.k₁) (kXRev M₁ M₂ Mf) (kUN M₁ M₂ Mf)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) rfl rfl
        Mf.outputAlphabet Mf.outputAlphabet.symm (fun b => Equiv.apply_symm_apply _ b)
        (.inl .readMf)
        (.inr (.inr (.inl (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))))
        rfl r0 S5 (f x) hS5_k1 (by rw [hS5_out]; simp [S4]) (by rw [hS5_out]; simp [S4, S3, hS2_eq])
      simp only [list_map_cast_rfl, cast_eq] at hreadMf
      let S6 := Function.update (Function.update (Function.update S5 (kSubf M₁ M₂ Mf Mf.tm.k₁) [])
        (kXRev M₁ M₂ Mf) (BitstringEncoding.bitEncode (f x)).reverse)
        (kUN M₁ M₂ Mf) (List.replicate (f x).length ())
      have hS6_inl : ∀ k : MainK, k ≠ .xRev → k ≠ .uN → S6 (.inl k) = S4 (.inl k) := by
        intro k h1 h2
        have hne1 : (.inl k : CK M₁ M₂ Mf) ≠ kUN M₁ M₂ Mf := fun h => h2 (by injection h)
        have hne2 : (.inl k : CK M₁ M₂ Mf) ≠ kXRev M₁ M₂ Mf := fun h => h1 (by injection h)
        have hne3 : (.inl k : CK M₁ M₂ Mf) ≠ kSubf M₁ M₂ Mf Mf.tm.k₁ := fun h => by cases h
        simp only [S6, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, hS5_out]
      have hpoly2 := polyEval_eval M₁ M₂ Mf p₁ p₂ p₂ (D2 p₂) rfl
        (fun q => .inr (.inr (.inl q))) (.inl .cmpF) (fun _ => rfl) r0 S6 (f x).length
        (by simp [S6])
        (by rw [hS6_inl .uAcc (by decide) (by decide)]; simp [S4, S3, hS2_eq])
        (by rw [hS6_inl .uCur (by decide) (by decide)]; simp [S4, S3, hS2_eq])
        (by rw [hS6_inl .uNext (by decide) (by decide)]; simp [S4, S3, hS2_eq])
        (by rw [hS6_inl .uTmp (by decide) (by decide)]; simp [S4, S3, hS2_eq])
      let S7 := Function.update S6 (kUAcc M₁ M₂ Mf) (List.replicate (p₂.eval (f x).length) ())
      have hcmp := cmp_loop_eval M₁ M₂ Mf p₁ p₂
        (.inl .cmpF) (.inl .clearAccF) (.inl .failW_F) rfl r0 S7
        yTail.length (p₂.eval (f x).length)
        (by
          have hne : kUW M₁ M₂ Mf ≠ kUAcc M₁ M₂ Mf := fun h => by cases h
          rw [show S7 (kUW M₁ M₂ Mf) = S6 (kUW M₁ M₂ Mf) from Function.update_of_ne hne _ _,
            hS6_inl .uW (by decide) (by decide)]
          simp [S4, S3]) (by simp [S7])
      have hpre := EvalsToInTime.trans tm.step _ _ _ _ _
        (EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _
              (EvalsToInTime.trans tm.step _ _ _ _ _
                (EvalsToInTime.trans tm.step _ _ _ _ _ hp1 hchk) hcpW) hlmf) hevf) hreadMf) hpoly2
      have hfx_len : 3 * (f x).length ≤ inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen := by
        have h1 := polyTime_output_length_bound Mf x
        have h2 : Mf.time.eval (3 * x.length) ≤ Mf.time.eval inLen := poly_eval_mono Mf.time hx_le
        have h3 : tmMaxPush Mf.tm * Mf.time.eval (3 * x.length) ≤
            (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen :=
          Nat.mul_le_mul (by omega) h2
        omega
      have hfx_le : (f x).length ≤ inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen := by omega
      have hMf_le : hMf.steps ≤ Mf.time.eval inLen := by
        have h1 : hMf.steps ≤ Mf.time.eval (3 * x.length) := by
          simpa [bitEncode_listBool_length] using hMf.steps_le_m
        exact h1.trans (poly_eval_mono Mf.time hx_le)
      have hp2_le : polyEvalBound p₂ (f x).length ≤
          polyEvalBound p₂ (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) := by
        dsimp [polyEvalBound]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul (poly_eval_mono p₂ (by omega)) (by omega)) _)) _)
      have hpe2_le : p₂.eval (f x).length ≤
          polyEvalBound p₂ (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) := by
        have h1' : p₂.eval (f x).length ≤
            p₂.eval (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen + 1) :=
          poly_eval_mono p₂ (by omega)
        exact h1'.trans (poly_eval_succ_le_bound p₂ _)
      by_cases hle : yTail.length ≤ p₂.eval (f x).length
      · simp only [hle, decide_true, Bool.true_and, ↓reduceIte] at hcmp ⊢
        rw [hShalt (R₂ (f x, yTail))]
        let S8 := Function.update (Function.update S7 (kUW M₁ M₂ Mf) [])
          (kUAcc M₁ M₂ Mf) (List.replicate (p₂.eval (f x).length - yTail.length) ())
        have hclAcc := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUAcc M₁ M₂ Mf)
          (.inl .clearAccF) (.inl .clearNF) rfl r0 S8
        let S9 := Function.update S8 (kUAcc M₁ M₂ Mf) []
        have hclN := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUN M₁ M₂ Mf)
          (.inl .clearNF) (.inl .loadW2) rfl r0 S9
        let S10 := Function.update S9 (kUN M₁ M₂ Mf) []
        -- Load W onto sub2.k₀, then push false
        have hloadW2 : ∀ (ws : List Bool) (S₀ : ∀ k, List (cΓ M₁ M₂ Mf k)),
            S₀ (kWRev M₁ M₂ Mf) = ws →
            EvalsToInTime tm.step ⟨some (.inl .loadW2), (none, r0), S₀⟩
              (some ⟨some (.inl .loadX2), (none, r0),
                Function.update (Function.update S₀ (kWRev M₁ M₂ Mf) [])
                  (kSub2 M₁ M₂ Mf M₂.tm.k₀)
                  (M₂.inputAlphabet.symm false :: (ws.reverse.map M₂.inputAlphabet.symm ++
                    S₀ (kSub2 M₁ M₂ Mf M₂.tm.k₀)))⟩)
              (ws.length + 1) := by
          intro ws
          induction ws with
          | nil =>
            intro S₀ h0
            have h1 := evalsToInTime_step (tm := tm) ⟨some (.inl .loadW2), (none, r0), S₀⟩ _ rfl
            simp only [tm, combTM, combProgram, TM2.stepAux, h0, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_nil,
              Function.update_of_ne ((fun h => by cases h) : kSub2 M₁ M₂ Mf M₂.tm.k₀ ≠ kWRev M₁ M₂ Mf)] at h1
            simpa using h1
          | cons c t ih =>
            intro S₀ h0
            have h1 := evalsToInTime_step (tm := tm) ⟨some (.inl .loadW2), (none, r0), S₀⟩ _ rfl
            simp only [tm, combTM, combProgram, TM2.stepAux, h0, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
              Function.update_of_ne ((fun h => by cases h) : kSub2 M₁ M₂ Mf M₂.tm.k₀ ≠ kWRev M₁ M₂ Mf)] at h1
            let Sa := Function.update (Function.update S₀ (kWRev M₁ M₂ Mf) t)
              (kSub2 M₁ M₂ Mf M₂.tm.k₀) (M₂.inputAlphabet.symm c :: S₀ (kSub2 M₁ M₂ Mf M₂.tm.k₀))
            have h2 := ih Sa (by simp [Sa])
            have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
            have hfin : Function.update (Function.update Sa (kWRev M₁ M₂ Mf) [])
                  (kSub2 M₁ M₂ Mf M₂.tm.k₀)
                  (M₂.inputAlphabet.symm false :: (t.reverse.map M₂.inputAlphabet.symm ++
                    Sa (kSub2 M₁ M₂ Mf M₂.tm.k₀))) =
                Function.update (Function.update S₀ (kWRev M₁ M₂ Mf) [])
                  (kSub2 M₁ M₂ Mf M₂.tm.k₀)
                  (M₂.inputAlphabet.symm false :: ((c :: t).reverse.map M₂.inputAlphabet.symm ++
                    S₀ (kSub2 M₁ M₂ Mf M₂.tm.k₀))) := by
              funext k'
              by_cases hk1 : k' = kSub2 M₁ M₂ Mf M₂.tm.k₀
              · subst hk1; simp [Sa, List.reverse_cons, List.map_append, List.append_assoc]
              · by_cases hk2 : k' = kWRev M₁ M₂ Mf
                · subst hk2; simp [hk1]
                · simp [Sa, hk1, hk2]
            rw [hfin] at htr
            exact evalsToInTime_mono htr (by simp)
        have hlw2 := hloadW2 (BitstringEncoding.bitEncode yTail).reverse S10
          (by simp [S10, S9, S8, S7, S6, hS5_out, S4, S3])
        let S11 := Function.update (Function.update S10 (kWRev M₁ M₂ Mf) [])
          (kSub2 M₁ M₂ Mf M₂.tm.k₀)
          (M₂.inputAlphabet.symm false ::
            ((BitstringEncoding.bitEncode yTail).reverse.reverse.map M₂.inputAlphabet.symm ++
              S10 (kSub2 M₁ M₂ Mf M₂.tm.k₀)))
        have hS11_k0 : S11 (kSub2 M₁ M₂ Mf M₂.tm.k₀) =
            M₂.inputAlphabet.symm false ::
              (BitstringEncoding.bitEncode yTail).map M₂.inputAlphabet.symm := by
          simp [S11, S10, S9, S8, S7, S6, hS5_sub2]
        have hlx2 := delimitBool_loop_eval M₁ M₂ Mf p₁ p₂ (kXRev M₁ M₂ Mf)
          (kSub2 M₁ M₂ Mf M₂.tm.k₀) (fun h => by cases h) rfl M₂.inputAlphabet.symm
          (.inl .loadX2) (.inr (.inr (.inr (.inr (.inr M₂.tm.main))))) rfl r0 S11
          (BitstringEncoding.bitEncode (f x)).reverse (by simp [S11, S10, S9, S8, S7, S6, list_map_cast_rfl])
        let S12 := Function.update (Function.update S11 (kXRev M₁ M₂ Mf) [])
          (kSub2 M₁ M₂ Mf M₂.tm.k₀)
          ((BitstringEncoding.bitEncode (f x)).reverse.foldl
            (fun a c => M₂.inputAlphabet.symm true :: M₂.inputAlphabet.symm c :: a)
            (S11 (kSub2 M₁ M₂ Mf M₂.tm.k₀)))
        have hS12_k0 : S12 (kSub2 M₁ M₂ Mf M₂.tm.k₀) =
            (BitstringEncoding.bitEncode (f x, yTail)).map M₂.inputAlphabet.symm := by
          simp only [S12, Function.update_self, hS11_k0]
          rw [delimit_rev_step, List.reverse_reverse, ← List.map_append]
          rfl
        have hS12_empty : ∀ k', k' ≠ kSub2 M₁ M₂ Mf M₂.tm.k₀ → S12 k' = [] := by
          intro k' hk'
          rcases k' with k | k | k | k
          · cases k <;> simp [S12, S11, S10, S9, S8, S7, S6, hS5_out, S4, S3, hS2_eq]
          · by_cases hkf : k = Mf.tm.k₁
            · subst hkf; simp [S12, S11, S10, S9, S8, S7, S6]
            · simp [S12, S11, S10, S9, S8, S7, S6, hkf, hS5_subf_other k hkf]
          · simp [S12, S11, S10, S9, S8, S7, S6, hS5_sub1]
          · simp [S12, S11, S10, S9, S8, S7, S6, hk', hS5_sub2]
        -- Run M₂ via evalsTo_embed
        have hM2 := M₂.outputsFun (f x, yTail)
        have hmatch2 : matchStks (kSub2 M₁ M₂ Mf) (fun _ => rfl)
            (initList M₂.tm ((BitstringEncoding.bitEncode (f x, yTail)).map M₂.inputAlphabet.symm)).stk
            S12 := by
          intro k
          dsimp only [initList]
          split_ifs with hk
          · subst hk; simpa [list_map_cast_comp, list_map_cast_rfl] using hS12_k0
          · have hne : kSub2 M₁ M₂ Mf k ≠ kSub2 M₁ M₂ Mf M₂.tm.k₀ :=
              fun h => hk (by injection h with h'; injection h' with h''; injection h'')
            simpa using hS12_empty _ hne
        obtain ⟨S13, hmatch13, hout13, ⟨hev2⟩⟩ := evalsTo_embed
          (tm := M₂.tm) (tm' := combTM M₁ M₂ Mf p₁ p₂)
          (kSub2 M₁ M₂ Mf) (fun _ _ h => by injection h with h'; injection h' with h''; injection h'')
          (fun _ => rfl)
          (fun l => .inr (.inr (.inr (.inr (.inr l))))) (.inl .finish2)
          (fun s => s.2.2.2) (fun s v => (s.1, s.2.1, s.2.2.1, v))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _⟩ => rfl)
          (fun _ => rfl) hM2.steps _ _ (none, r0) S12 rfl rfl hM2.evals_in_steps rfl hmatch2
        have hfin2 := evalsToInTime_step (tm := tm)
          ⟨some (.inl .finish2), (none, r0), S13⟩ _ rfl
        have hS13_k1 : S13 (kSub2 M₁ M₂ Mf M₂.tm.k₁) = [M₂.outputAlphabet.symm (R₂ (f x, yTail))] := by
          have := hmatch13 M₂.tm.k₁
          simpa [haltList, list_map_cast_comp, list_map_cast_rfl, hbool_enc'] using this
        have hS13_empty : ∀ k', k' ≠ kSub2 M₁ M₂ Mf M₂.tm.k₁ → S13 k' = [] := by
          intro k' hk'
          rcases k' with k | k | k | k
          · rw [← hout13 (.inl k) (fun _ h => by cases h)]
            exact hS12_empty _ (fun h => by cases h)
          · rw [← hout13 (.inr (.inl k)) (fun _ h => by cases h)]
            exact hS12_empty _ (fun h => by cases h)
          · rw [← hout13 (.inr (.inr (.inl k))) (fun _ h => by cases h)]
            exact hS12_empty _ (fun h => by cases h)
          · have hne : k ≠ M₂.tm.k₁ := fun h => hk' (congrArg (kSub2 M₁ M₂ Mf) h)
            have := hmatch13 k
            simpa [haltList, hne] using this
        simp only [tm, combTM, combProgram, TM2.stepAux, hS13_k1, List.head?_cons,
          Option.map_some, Equiv.apply_symm_apply, Option.getD_some, List.tail_cons] at hfin2
        have hfin2_eq : Function.update (Function.update S13 (kSub2 M₁ M₂ Mf M₂.tm.k₁) [])
            (kIO M₁ M₂ Mf) (R₂ (f x, yTail) :: Function.update S13 (kSub2 M₁ M₂ Mf M₂.tm.k₁) []
              (kIO M₁ M₂ Mf)) =
            Function.update (fun k => ([] : List (cΓ M₁ M₂ Mf k))) (kIO M₁ M₂ Mf) [R₂ (f x, yTail)] := by
          funext k'
          by_cases hk1 : k' = kIO M₁ M₂ Mf
          · subst hk1; simp [hS13_empty (kIO M₁ M₂ Mf) (fun h => by cases h)]
          · by_cases hk2 : k' = kSub2 M₁ M₂ Mf M₂.tm.k₁
            · subst hk2; simp [hk1]
            · simp [hk1, hk2, hS13_empty k' hk2]
        rw [hfin2_eq] at hfin2
        have htot := EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _
              (EvalsToInTime.trans tm.step _ _ _ _ _
                (EvalsToInTime.trans tm.step _ _ _ _ _
                  (EvalsToInTime.trans tm.step _ _ _ _ _
                    (EvalsToInTime.trans tm.step _ _ _ _ _ hpre hcmp)
                    hclAcc) hclN) hlw2) hlx2) hev2) hfin2
        have hM2_le : hM2.steps ≤
            M₂.time.eval (6 * (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) + inLen + 1) := by
          have hlen_le : (BitstringEncoding.bitEncode (f x, yTail)).length ≤
              6 * (inLen + (tmMaxPush Mf.tm + 1) * Mf.time.eval inLen) + inLen + 1 := by
            change (BitstringEncoding.delimit (BitstringEncoding.bitEncode (f x)) ++
              BitstringEncoding.bitEncode yTail).length ≤ _
            rw [List.length_append, BitstringEncoding.length_delimit,
              bitEncode_listBool_length, bitEncode_listBool_length]
            simp only [List.length_cons] at hinLen
            omega
          exact hM2.steps_le_m.trans (poly_eval_mono M₂.time hlen_le)
        have hS8len : (S8 (kUAcc M₁ M₂ Mf)).length = p₂.eval (f x).length - yTail.length := by simp [S8]
        have hS9len : (S9 (kUN M₁ M₂ Mf)).length = (f x).length := by simp [S9, S8, S7, S6]
        refine ⟨evalsToInTime_mono htot ?_⟩
        rw [hS8len, hS9len, hcomb_eval]
        simp only [List.length_reverse, bitEncode_listBool_length]
        have hyt : yTail.length ≤ inLen := by
          have hlen := hinLen
          rw [List.length_cons] at hlen
          linarith only [hlen]
        have hsub : p₂.eval (f x).length - yTail.length ≤ p₂.eval (f x).length := Nat.sub_le _ _
        linarith only [hx_le, hy_le, hyt, hfx_len, hfx_le, hMf_le, hp2_le, hpe2_le, hM2_le, hsub]
      · -- `yTail.length > p₂.eval (f x).length`
        simp only [hle, decide_false, Bool.false_and, ↓reduceIte] at hcmp ⊢
        rw [hShalt false]
        let S8 := Function.update (Function.update S7 (kUW M₁ M₂ Mf)
          (List.replicate (yTail.length - p₂.eval (f x).length - 1) ())) (kUAcc M₁ M₂ Mf) []
        have hclW := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUW M₁ M₂ Mf) (.inl .failW_F) (.inl .failN_F) rfl r0 S8
        let S9 := Function.update S8 (kUW M₁ M₂ Mf) []
        have hclN := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kUN M₁ M₂ Mf) (.inl .failN_F) (.inl .failXRev_F) rfl r0 S9
        let S10 := Function.update S9 (kUN M₁ M₂ Mf) []
        have hclX := clear_loop_eval M₁ M₂ Mf p₁ p₂ (kXRev M₁ M₂ Mf) (.inl .failXRev_F) (.inl .failWRev_F) rfl r0 S10
        let S11 := Function.update S10 (kXRev M₁ M₂ Mf) []
        have hfail := failWRev_eval M₁ M₂ Mf p₁ p₂ (.inl .failWRev_F) rfl r0 S11
          (fun k hk => by
            rcases k with k | k | k | k
            · cases k <;> try exact (hk rfl).elim
              all_goals simp [S11, S10, S9, S8, S7, S6, hS5_out, S4, S3, hS2_eq]
            · by_cases hkf : k = Mf.tm.k₁
              · subst hkf; simp [S11, S10, S9, S8, S7, S6]
              · simp [S11, S10, S9, S8, S7, S6, hkf, hS5_subf_other k hkf]
            · simp [S11, S10, S9, S8, S7, S6, hS5_sub1]
            · simp [S11, S10, S9, S8, S7, S6, hS5_sub2])
        have htot := EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _
              (EvalsToInTime.trans tm.step _ _ _ _ _
                (EvalsToInTime.trans tm.step _ _ _ _ _ hpre hcmp)
                hclW) hclN) hclX) hfail
        have hS8w : (S8 (kUW M₁ M₂ Mf)).length = yTail.length - p₂.eval (f x).length - 1 := by simp [S8]
        have hS9n : (S9 (kUN M₁ M₂ Mf)).length = (f x).length := by simp [S9, S8, S7, S6]
        have hS10x : (S10 (kXRev M₁ M₂ Mf)).length = 3 * (f x).length := by
          simp [S10, S9, S8, S7, S6, bitEncode_listBool_length]
        have hS11w : (S11 (kWRev M₁ M₂ Mf)).length = 3 * yTail.length := by
          simp [S11, S10, S9, S8, S7, S6, hS5_out, S4, S3, bitEncode_listBool_length]
        refine ⟨evalsToInTime_mono htot ?_⟩
        rw [hS8w, hS9n, hS10x, hS11w, hcomb_eval]
        simp only [List.length_reverse, bitEncode_listBool_length]
        have hyt : yTail.length ≤ inLen := by
          have hlen := hinLen
          rw [List.length_cons] at hlen
          linarith only [hlen]
        have hsub : yTail.length - p₂.eval (f x).length - 1 ≤ yTail.length :=
          (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        linarith only [hx_le, hy_le, hyt, hfx_len, hfx_le, hMf_le, hp2_le, hpe2_le, hsub]

end CombinedMachine

end DisjCoNPH2

theorem OMA.solution : OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H2 := by
  refine ⟨DisjCoNPH2.isPolyTime_computable, ?_⟩
  rintro R₁ R₂ f p₁ p₂ ⟨M₁⟩ ⟨M₂⟩ ⟨Mf⟩
  exact DisjCoNPH2.isPolyTime_comb M₁ M₂ Mf p₁ p₂


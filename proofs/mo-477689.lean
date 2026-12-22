import OMAStatements.S_mo_477689

/-!
Undecidability of the Equal-Frequency Post Correspondence Problem (MO 477689).

Proof architecture:
1. Extract a single fixed finite TM0 machine from Mathlib's halting problem via
   ToPartrec.exists_code -> PartrecToTM2 -> TM2to1 -> TM1to0 and support restriction,
   together with a primitive-recursive binary input encoding.
2. Reduce TM0 halting to Equal-Frequency PCP over a finite symbol alphabet using a
   star-interleaved locked running mode and a single-symbol free mode with universal
   symbol-level bypasses, exact Parikh cancellation, and indexed C_qS slots.
3. Encode the finite symbol alphabet injectively into Fin q for any q >= 2 via a
   prefix-free unary-delimited binary code, preserving Computable reduction and
   HasBalancedMatch.
-/

namespace MO477689

open Turing OMA.S_mo_477689

/-! ### Section 1: List Helpers, Computable Binary Encoding, and Fixed Finite Universal TM0 -/

private lemma count_flatMap_eq_sum {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → List β) (x : β) :
    (l.flatMap f).count x = (l.map (fun a => (f a).count x)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.count_append, ih]

private lemma count_flatten_replicate {α : Type*} [DecidableEq α]
    (n : ℕ) (seg : List α) (x : α) :
    (List.replicate n seg).flatten.count x = n * seg.count x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    ring

private lemma sum_map_eq_single {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (g : α → ℕ) (a₀ : α) (ha₀ : a₀ ∈ l)
    (hzero : ∀ a ∈ l, a ≠ a₀ → g a = 0) :
    (l.map g).sum = g a₀ := by
  induction l with
  | nil => cases ha₀
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha₀ with rfl | hmem
    · have hrest : (as.map g).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rcases List.mem_map.1 hy with ⟨b, hb, rfl⟩
        exact hzero b (List.mem_cons_of_mem a₀ hb) (fun h => hl.1 (h ▸ hb))
      omega
    · have ha : g a = 0 := hzero a (List.mem_cons_self ..) (fun h => hl.1 (h ▸ hmem))
      have hsub := ih hl.2 hmem (fun b hb hne => hzero b (List.mem_cons_of_mem a hb) hne)
      omega

private lemma sum_map_eq_zero {α : Type*} (l : List α) (g : α → ℕ)
    (hzero : ∀ a ∈ l, g a = 0) :
    (l.map g).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  rcases List.mem_map.1 hy with ⟨b, hb, rfl⟩
  exact hzero b hb

private lemma sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_map_mul_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_prefix_eq_of_append {α : Type*} {a b c d : List α}
    (h : a ++ c = b ++ d) (hlen : a.length = b.length) : a = b ∧ c = d := by
  have h1 : a = b := by
    have := congrArg (List.take a.length) h
    rw [List.take_left, hlen, List.take_left] at this
    exact this
  subst h1
  exact ⟨rfl, List.append_cancel_left h⟩

private lemma computable_map_const_list {α β : Type*} [Primcodable β] (L : List α)
    (g : α → ℕ → β) (hg : ∀ x ∈ L, Computable (g x)) :
    Computable (fun n => L.map (fun x => g x n)) := by
  induction L with
  | nil => exact Computable.const []
  | cons x xs ih =>
    exact Primrec.list_cons.to_comp.comp
      (hg x (List.mem_cons_self ..))
      (ih (fun y hy => hg y (List.mem_cons_of_mem x hy)))

private instance instFintypeK' : Fintype PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with
        | 0 => .main
        | 1 => .rev
        | 2 => .aux
        | _ => .stack
      invFun := fun k => match k with
        | .main => ⟨0, by omega⟩
        | .rev => ⟨1, by omega⟩
        | .aux => ⟨2, by omega⟩
        | .stack => ⟨3, by omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private def natBits : ℕ → List Bool
  | 0 => []
  | n + 1 => Nat.bodd (n + 1) :: natBits (Nat.div2 (n + 1))
termination_by n => n
decreasing_by
  simp only [Nat.div2_val]
  omega

private lemma natBits_zero : natBits 0 = [] := by
  rw [natBits]

private lemma natBits_pos {n : ℕ} (hn : 0 < n) :
    natBits n = Nat.bodd n :: natBits (Nat.div2 n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  rw [natBits]

private lemma primrec_natBits : Primrec natBits := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => natBits n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) => natBits n)
      (g := fun (_ : Unit) (L : List (List Bool)) =>
        match L.length with
        | 0 => some []
        | k + 1 => (L[Nat.div2 (k + 1)]?).map (fun bs => Nat.bodd (k + 1) :: bs)) ?_ ?_
    · have hlen : Primrec (fun p : Unit × List (List Bool) => p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hstep : Primrec (fun p : Unit × List (List Bool) =>
          (p.2[Nat.div2 p.2.length]?).map (fun bs => Nat.bodd p.2.length :: bs)) :=
        Primrec.option_map
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div2.comp hlen))
          (Primrec.list_cons.comp (Primrec.nat_bodd.comp (hlen.comp Primrec.fst)) Primrec.snd)
      have hcond := Primrec.ite
        (Primrec.eq.comp hlen (Primrec.const 0))
        (Primrec.const (some ([] : List Bool)))
        hstep
      refine hcond.of_eq fun p => ?_
      cases h : p.2.length with
      | zero => simp [h]
      | succ k => simp [h]
    · intro _ n
      cases n with
      | zero => simp [natBits_zero]
      | succ k =>
        have hlt : Nat.div2 (k + 1) < k + 1 := by
          simp only [Nat.div2_val]
          omega
        simp only [List.length_map, List.length_range]
        rw [List.getElem?_map, List.getElem?_range hlt]
        simp [natBits_pos (Nat.succ_pos k)]
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma trPosNum_eq_natBits (p : PosNum) :
    PartrecToTM2.trPosNum p =
      (natBits (p : ℕ)).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  induction p with
  | one =>
    have h1 : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
    rw [h1, natBits_pos (by omega)]
    simp [PartrecToTM2.trPosNum, Nat.bodd, Nat.div2, natBits_zero]
  | bit0 q ih =>
    have hq : 0 < (q : ℕ) := PosNum.cast_pos q
    have hval : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by
      rw [PosNum.cast_bit0]
      omega
    rw [hval, natBits_pos (by omega)]
    have hbodd : Nat.bodd (2 * (q : ℕ)) = false := by simp [Nat.bodd_mul]
    have hdiv : Nat.div2 (2 * (q : ℕ)) = (q : ℕ) := by simp [Nat.div2_val]
    rw [hbodd, hdiv]
    simp [PartrecToTM2.trPosNum, ih]
  | bit1 q ih =>
    have hq : 0 < (q : ℕ) := PosNum.cast_pos q
    have hval : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by
      rw [PosNum.cast_bit1]
      omega
    rw [hval, natBits_pos (by omega)]
    have hbodd : Nat.bodd (2 * (q : ℕ) + 1) = true := by simp [Nat.bodd_succ, Nat.bodd_mul]
    have hdiv : Nat.div2 (2 * (q : ℕ) + 1) = (q : ℕ) := by
      simp only [Nat.div2_val]
      omega
    rw [hbodd, hdiv]
    simp [PartrecToTM2.trPosNum, ih]

private lemma trNat_eq_natBits (n : ℕ) :
    PartrecToTM2.trNat n =
      (natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  unfold PartrecToTM2.trNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hm : (n : Num) with
  | zero =>
    rw [hm] at hcast
    have hn : n = 0 := hcast.symm
    subst hn
    simp [PartrecToTM2.trNum, natBits_zero]
  | pos p =>
    rw [hm] at hcast
    have hn : (p : ℕ) = n := hcast
    rw [← hn]
    exact trPosNum_eq_natBits p

private abbrev UnivΓ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

private instance instDecidableEqUnivΓ : DecidableEq UnivΓ := by
  unfold UnivΓ TM2to1.Γ'
  infer_instance

private def univCell (isBottom : Bool) (g : PartrecToTM2.Γ') : UnivΓ :=
  (isBottom, Function.update (fun _ => none) PartrecToTM2.K'.main (some g))

private def encTM (n : ℕ) : List UnivΓ :=
  TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])

private lemma encTM_eq (n : ℕ) :
    encTM n =
      univCell true PartrecToTM2.Γ'.cons ::
        (natBits n).reverse.map
          (fun b => univCell false (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) := by
  unfold encTM
  rw [PartrecToTM2.trList, PartrecToTM2.trList, trNat_eq_natBits]
  have h : TM2to1.trInit PartrecToTM2.K'.main
      (((natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) ++
        [PartrecToTM2.Γ'.cons]) =
      univCell true PartrecToTM2.Γ'.cons ::
        (((natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)).reverse).map
          (univCell false) := by
    unfold TM2to1.trInit univCell
    dsimp only
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rfl
  rw [h, List.map_reverse, List.map_map, ← List.map_reverse]
  rfl

private def univPartial (n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code n).eval 0

private lemma partrec_univPartial : Partrec univPartial :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)

private lemma not_computable_univDom : ¬ ComputablePred (fun n : ℕ => (univPartial n).Dom) := by
  intro h
  rcases h with ⟨_, hf⟩
  have hc : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    refine ComputablePred.of_eq (p := fun c : Nat.Partrec.Code => (univPartial (Encodable.encode c)).Dom) ?_ ?_
    · exact ⟨inferInstance, hf.comp Computable.encode⟩
    · intro c
      simp [univPartial, Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hc

private theorem exists_universal_tm0 :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Inhabited Λ)
      (M : TM0.Machine UnivΓ Λ),
      ∀ n : ℕ, (TM0.eval M (encTM n)).Dom ↔ (univPartial n).Dom := by
  classical
  have hpr : Nat.Partrec' (fun v : List.Vector ℕ 1 => univPartial v.head) :=
    Nat.Partrec'.part_iff₁.2 partrec_univPartial
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code hpr
  let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  let M₂ := PartrecToTM2.tr
  let M₁ := TM2to1.tr M₂
  let M₀ := TM1to0.tr M₁
  have hsupp₂ : TM2.Supports M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt) :=
    PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt
  have hsupp₁ : TM1.Supports M₁ (TM2to1.trSupp M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)) :=
    TM2to1.tr_supports M₂ hsupp₂
  have hsupp₀ : TM0.Supports M₀
      ↑(TM1to0.trStmts M₁ (TM2to1.trSupp M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))) :=
    TM1to0.tr_supports M₁ hsupp₁
  let S := TM1to0.trStmts M₁ (TM2to1.trSupp M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
  let Λf := { q // q ∈ S }
  have hdef : (default : TM1to0.Λ' M₁) ∈ S := hsupp₀.1
  let _ : Inhabited Λf := ⟨⟨default, hdef⟩⟩
  let idΓ : PointedMap UnivΓ UnivΓ := ⟨id, rfl⟩
  let g₁ : PointedMap (TM1to0.Λ' M₁) Λf :=
    ⟨fun q => if hq : q ∈ S then ⟨q, hq⟩ else ⟨default, hdef⟩,
      by rw [dif_pos hdef]; rfl⟩
  let g₂ : Λf → TM1to0.Λ' M₁ := Subtype.val
  let Mf : TM0.Machine UnivΓ Λf := M₀.map idΓ idΓ g₁ g₂
  refine ⟨Λf, inferInstance, inferInstance, inferInstance, Mf, fun n => ?_⟩
  have hmap_resp := TM0.Machine.map_respects (M := M₀) (f₁ := idΓ) (f₂ := idΓ)
    g₁ g₂ hsupp₀ (fun _ => rfl) (fun q hq => by
      have hq' : q ∈ S := Finset.mem_coe.1 hq
      dsimp only [g₁, g₂]
      rw [dif_pos hq'])
  have hinit_rel :
      (TM0.init (encTM n) : TM0.Cfg UnivΓ (TM1to0.Λ' M₁)).q ∈ (S : Set _) ∧
        TM0.Cfg.map idΓ g₁ (TM0.init (encTM n)) = TM0.init (encTM n) := by
    refine ⟨hdef, ?_⟩
    rw [TM0.map_init]
    simp [idΓ]
  have hdom_fin : (TM0.eval Mf (encTM n)).Dom ↔ (TM0.eval M₀ (encTM n)).Dom := by
    unfold TM0.eval
    change (StateTransition.eval (TM0.step Mf) (TM0.init (encTM n))).Dom ↔
      (StateTransition.eval (TM0.step M₀) (TM0.init (encTM n))).Dom
    exact StateTransition.tr_eval_dom hmap_resp hinit_rel
  have hdom₀₁ : (TM0.eval M₀ (encTM n)).Dom ↔ (TM1.eval M₁ (encTM n)).Dom := by
    rw [TM1to0.tr_eval]
  have hdom₁₂ : (TM1.eval M₁ (encTM n)).Dom ↔
      (TM2.eval M₂ PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom :=
    TM2to1.tr_eval_dom M₂ PartrecToTM2.K'.main (PartrecToTM2.trList [n])
  have hinit₂ :
      TM2.init (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') (Λ := PartrecToTM2.Λ')
        (σ := Option PartrecToTM2.Γ') PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
      PartrecToTM2.init c [n] := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  have hdom₂c :
      (TM2.eval M₂ PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom ↔
        (ToPartrec.Code.eval c [n]).Dom := by
    unfold TM2.eval
    change (StateTransition.eval (TM2.step M₂)
      (TM2.init (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') (Λ := PartrecToTM2.Λ')
        (σ := Option PartrecToTM2.Γ') PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom ↔ _
    rw [hinit₂, PartrecToTM2.tr_eval c [n]]
    change (Part.map PartrecToTM2.halt (ToPartrec.Code.eval c [n])).Dom ↔ _
    rfl
  have hdomcu : (ToPartrec.Code.eval c [n]).Dom ↔ (univPartial n).Dom := by
    have hv := hc ⟨[n], rfl⟩
    change c.eval [n] = pure <$> univPartial n at hv
    rw [hv]
    change (Part.map pure (univPartial n)).Dom ↔ _
    rfl
  exact hdom_fin.trans (hdom₀₁.trans (hdom₁₂.trans (hdom₂c.trans hdomcu)))

/-! ### Section 2: Equal-Frequency PCP Construction and Prefix-Free Binary Encoding -/

private inductive BaseSym (Γ Λ : Type) where
  | hash
  | flag0
  | qF
  | qH
  | tape (a : Γ)
  | state (q : Λ)
  deriving DecidableEq

private inductive Sym (Γ Λ : Type) where
  | star
  | hat
  | dollar
  | qS
  | qU
  | base (b : BaseSym Γ Λ)
  deriving DecidableEq

private def baseSymEquiv (Γ Λ : Type) :
    BaseSym Γ Λ ≃ (Fin 4 ⊕ Γ ⊕ Λ) where
  toFun
    | .hash => Sum.inl ⟨0, by omega⟩
    | .flag0 => Sum.inl ⟨1, by omega⟩
    | .qF => Sum.inl ⟨2, by omega⟩
    | .qH => Sum.inl ⟨3, by omega⟩
    | .tape a => Sum.inr (Sum.inl a)
    | .state q => Sum.inr (Sum.inr q)
  invFun
    | Sum.inl ⟨0, _⟩ => .hash
    | Sum.inl ⟨1, _⟩ => .flag0
    | Sum.inl ⟨2, _⟩ => .qF
    | Sum.inl ⟨3, _⟩ => .qH
    | Sum.inr (Sum.inl a) => .tape a
    | Sum.inr (Sum.inr q) => .state q
  left_inv b := by cases b <;> rfl
  right_inv s := by
    rcases s with i | (a | q)
    · fin_cases i <;> rfl
    · rfl
    · rfl

private instance instFintypeBaseSym (Γ Λ : Type) [Fintype Γ] [Fintype Λ] :
    Fintype (BaseSym Γ Λ) :=
  Fintype.ofEquiv _ (baseSymEquiv Γ Λ).symm

private def symEquiv (Γ Λ : Type) :
    Sym Γ Λ ≃ (Fin 5 ⊕ BaseSym Γ Λ) where
  toFun
    | .star => Sum.inl ⟨0, by omega⟩
    | .hat => Sum.inl ⟨1, by omega⟩
    | .dollar => Sum.inl ⟨2, by omega⟩
    | .qS => Sum.inl ⟨3, by omega⟩
    | .qU => Sum.inl ⟨4, by omega⟩
    | .base b => Sum.inr b
  invFun
    | Sum.inl ⟨0, _⟩ => .star
    | Sum.inl ⟨1, _⟩ => .hat
    | Sum.inl ⟨2, _⟩ => .dollar
    | Sum.inl ⟨3, _⟩ => .qS
    | Sum.inl ⟨4, _⟩ => .qU
    | Sum.inr b => .base b
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with i | b
    · fin_cases i <;> rfl
    · rfl

private instance instFintypeSym (Γ Λ : Type) [Fintype Γ] [Fintype Λ] :
    Fintype (Sym Γ Λ) :=
  Fintype.ofEquiv _ (symEquiv Γ Λ).symm

private def interL {Γ Λ : Type} (xs : List (Sym Γ Λ)) : List (Sym Γ Λ) :=
  xs.flatMap (fun x => [.star, x])

private def interR {Γ Λ : Type} (xs : List (Sym Γ Λ)) : List (Sym Γ Λ) :=
  xs.flatMap (fun x => [x, .star])

private lemma interL_nil {Γ Λ : Type} : interL ([] : List (Sym Γ Λ)) = [] := rfl
private lemma interR_nil {Γ Λ : Type} : interR ([] : List (Sym Γ Λ)) = [] := rfl

private lemma interL_cons {Γ Λ : Type} (x : Sym Γ Λ) (xs : List (Sym Γ Λ)) :
    interL (x :: xs) = .star :: x :: interL xs := rfl

private lemma interR_cons {Γ Λ : Type} (x : Sym Γ Λ) (xs : List (Sym Γ Λ)) :
    interR (x :: xs) = x :: .star :: interR xs := rfl

private lemma interL_append {Γ Λ : Type} (xs ys : List (Sym Γ Λ)) :
    interL (xs ++ ys) = interL xs ++ interL ys :=
  List.flatMap_append

private lemma interR_append {Γ Λ : Type} (xs ys : List (Sym Γ Λ)) :
    interR (xs ++ ys) = interR xs ++ interR ys :=
  List.flatMap_append

private lemma star_cons_interR {Γ Λ : Type} (xs : List (Sym Γ Λ)) :
    .star :: interR xs = interL xs ++ [.star] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [interR_cons, interL_cons, List.cons_append]
    rw [ih]

private lemma star_append_interR {Γ Λ : Type} (xs : List (Sym Γ Λ)) :
    [.star] ++ interR xs = interL xs ++ [.star] :=
  star_cons_interR xs

private def toSym {Γ Λ : Type} (xs : List (BaseSym Γ Λ)) : List (Sym Γ Λ) :=
  xs.map Sym.base

private lemma toSym_nil {Γ Λ : Type} : toSym ([] : List (BaseSym Γ Λ)) = [] := rfl
private lemma toSym_cons {Γ Λ : Type} (x : BaseSym Γ Λ) (xs : List (BaseSym Γ Λ)) :
    toSym (x :: xs) = Sym.base x :: toSym xs := rfl
private lemma toSym_append {Γ Λ : Type} (xs ys : List (BaseSym Γ Λ)) :
    toSym (xs ++ ys) = toSym xs ++ toSym ys := List.map_append

section PCPConstruction

variable {Γ Λ : Type} [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Inhabited Γ] [Inhabited Λ]

private noncomputable def allGamma (Γ : Type) [Fintype Γ] : List Γ :=
  Finset.univ.toList

private noncomputable def allLambda (Λ : Type) [Fintype Λ] : List Λ :=
  Finset.univ.toList

omit [DecidableEq Γ] [Inhabited Γ] in
private lemma mem_allGamma (a : Γ) : a ∈ allGamma Γ := by
  simp [allGamma]

omit [DecidableEq Λ] [Inhabited Λ] in
private lemma mem_allLambda (q : Λ) : q ∈ allLambda Λ := by
  simp [allLambda]

private noncomputable def transRulesFor (M : TM0.Machine Γ Λ) (q : Λ) (a : Γ) :
    List (List (BaseSym Γ Λ) × List (BaseSym Γ Λ)) :=
  match M q a with
  | none => [([.qH], [.state q, .tape a])]
  | some (q', .write b) => [([.state q', .tape b], [.state q, .tape a])]
  | some (q', .move .right) =>
      (allGamma Γ).map (fun x => ([.tape a, .state q', .tape x], [.state q, .tape a, .tape x])) ++
      [([.tape a, .state q', .tape default, .hash], [.state q, .tape a, .hash])]
  | some (q', .move .left) =>
      (allGamma Γ).map (fun x => ([.state q', .tape x, .tape a], [.tape x, .state q, .tape a])) ++
      [([.flag0, .state q', .tape default, .tape a], [.flag0, .state q, .tape a])]

private noncomputable def ncRules (M : TM0.Machine Γ Λ) :
    List (List (BaseSym Γ Λ) × List (BaseSym Γ Λ)) :=
  (allLambda Λ).flatMap (fun q => (allGamma Γ).flatMap (fun a => transRulesFor M q a)) ++
  (allGamma Γ).map (fun x => ([.qH], [.qH, .tape x])) ++
  (allGamma Γ).map (fun x => ([.qH], [.tape x, .qH])) ++
  [([.qH], [.flag0, .qH]), ([.qF], [.hash, .qH, .hash])]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma ncRules_nonempty_u (M : TM0.Machine Γ Λ) {u v : List (BaseSym Γ Λ)}
    (h : (u, v) ∈ ncRules M) : u ≠ [] := by
  unfold ncRules at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with (((⟨q, _, a, _, htr⟩ | ⟨x, _, hEq⟩) | ⟨x, _, hEq⟩) | hEq | hEq)
  · unfold transRulesFor at htr
    cases hM : M q a with
    | none =>
      rw [hM] at htr
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htr
      rw [htr.1]; simp
    | some st =>
      rcases st with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        rw [hM] at htr
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htr
        rw [htr.1]; simp
      | move d =>
        cases d <;> rw [hM] at htr <;>
        · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at htr
          rcases htr with ⟨x, _, h1, _⟩ | ⟨h1, _⟩
          · rw [← h1]; simp
          · rw [h1]; simp
  · cases hEq; simp
  · cases hEq; simp
  · cases hEq; simp
  · cases hEq; simp

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma ncRules_nonempty_v (M : TM0.Machine Γ Λ) {u v : List (BaseSym Γ Λ)}
    (h : (u, v) ∈ ncRules M) : v ≠ [] := by
  unfold ncRules at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with (((⟨q, _, a, _, htr⟩ | ⟨x, _, hEq⟩) | ⟨x, _, hEq⟩) | hEq | hEq)
  · unfold transRulesFor at htr
    cases hM : M q a with
    | none =>
      rw [hM] at htr
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htr
      rw [htr.2]; simp
    | some st =>
      rcases st with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        rw [hM] at htr
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htr
        rw [htr.2]; simp
      | move d =>
        cases d <;> rw [hM] at htr <;>
        · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at htr
          rcases htr with ⟨x, _, _, h2⟩ | ⟨_, h2⟩
          · rw [← h2]; simp
          · rw [h2]; simp
  · cases hEq; simp
  · cases hEq; simp
  · cases hEq; simp
  · cases hEq; simp

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma ncRules_cases (M : TM0.Machine Γ Λ) {u v : List (BaseSym Γ Λ)}
    (h : (u, v) ∈ ncRules M) :
    (∃ q a, M q a = none ∧ u = [.qH] ∧ v = [.state q, .tape a]) ∨
    (∃ q a q' b, M q a = some (q', .write b) ∧ u = [.state q', .tape b] ∧ v = [.state q, .tape a]) ∨
    (∃ q a q' x, M q a = some (q', .move .right) ∧
      u = [.tape a, .state q', .tape x] ∧ v = [.state q, .tape a, .tape x]) ∨
    (∃ q a q', M q a = some (q', .move .right) ∧
      u = [.tape a, .state q', .tape default, .hash] ∧ v = [.state q, .tape a, .hash]) ∨
    (∃ q a q' x, M q a = some (q', .move .left) ∧
      u = [.state q', .tape x, .tape a] ∧ v = [.tape x, .state q, .tape a]) ∨
    (∃ q a q', M q a = some (q', .move .left) ∧
      u = [.flag0, .state q', .tape default, .tape a] ∧ v = [.flag0, .state q, .tape a]) ∨
    (∃ x, u = [.qH] ∧ v = [.qH, .tape x]) ∨
    (∃ x, u = [.qH] ∧ v = [.tape x, .qH]) ∨
    (u = [.qH] ∧ v = [.flag0, .qH]) ∨
    (u = [.qF] ∧ v = [.hash, .qH, .hash]) := by
  unfold ncRules at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with (((⟨q, _, a, _, htr⟩ | ⟨x, _, hEq⟩) | ⟨x, _, hEq⟩) | hEq | hEq)
  · unfold transRulesFor at htr
    cases hM : M q a with
    | none =>
      rw [hM] at htr
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htr
      exact Or.inl ⟨q, a, hM, htr.1, htr.2⟩
    | some st =>
      rcases st with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        rw [hM] at htr
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htr
        exact Or.inr (Or.inl ⟨q, a, q', b, hM, htr.1, htr.2⟩)
      | move d =>
        cases d with
        | right =>
          rw [hM] at htr
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at htr
          rcases htr with ⟨x, _, h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨q, a, q', x, hM, h1.symm, h2.symm⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, q', hM, h1, h2⟩)))
        | left =>
          rw [hM] at htr
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at htr
          rcases htr with ⟨x, _, h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, q', x, hM, h1.symm, h2.symm⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, q', hM, h1, h2⟩)))))
  · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩))))))
  · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl⟩)))))))
  · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))

private inductive SlotId (Γ Λ : Type) (n_nc : ℕ) where
  | nc (k : Fin n_nc)
  | base (b : BaseSym Γ Λ)
  | ds
  | se
  deriving DecidableEq

private def slotIdEquiv (Γ Λ : Type) (n_nc : ℕ) :
    SlotId Γ Λ n_nc ≃ (Fin n_nc ⊕ BaseSym Γ Λ ⊕ Fin 2) where
  toFun
    | .nc k => Sum.inl k
    | .base b => Sum.inr (Sum.inl b)
    | .ds => Sum.inr (Sum.inr ⟨0, by omega⟩)
    | .se => Sum.inr (Sum.inr ⟨1, by omega⟩)
  invFun
    | Sum.inl k => .nc k
    | Sum.inr (Sum.inl b) => .base b
    | Sum.inr (Sum.inr ⟨0, _⟩) => .ds
    | Sum.inr (Sum.inr ⟨1, _⟩) => .se
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with k | (b | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl

private instance instFintypeSlotId (Γ Λ : Type) (n_nc : ℕ) [Fintype Γ] [Fintype Λ] :
    Fintype (SlotId Γ Λ n_nc) :=
  Fintype.ofEquiv _ (slotIdEquiv Γ Λ n_nc).symm

private inductive TileId (Γ Λ : Type) (n_nc : ℕ) where
  | tStart
  | tEnd
  | tNc (k : Fin n_nc)
  | gNc (k : Fin n_nc)
  | hNc (k : Fin n_nc)
  | cBase (b : BaseSym Γ Λ)
  | gBase (b : BaseSym Γ Λ)
  | hBase (b : BaseSym Γ Λ)
  | cDs
  | gDs
  | hDs
  | gSe
  | hSe
  | jR
  | jL
  | gJ
  | hJ
  | uIn
  | uOut
  | gU
  | hU
  | del (b : BaseSym Γ Λ)
  | ins (b : BaseSym Γ Λ)
  | gUDel (b : BaseSym Γ Λ)
  | hUDel (b : BaseSym Γ Λ)
  | cQs (s : SlotId Γ Λ n_nc)
  | g0
  | h0
  deriving DecidableEq

private def tileIdEquiv (Γ Λ : Type) (n_nc : ℕ) :
    TileId Γ Λ n_nc ≃
      (Fin 17 ⊕ (Fin 3 × Fin n_nc) ⊕ (Fin 7 × BaseSym Γ Λ) ⊕ SlotId Γ Λ n_nc) where
  toFun
    | .tStart => Sum.inl ⟨0, by omega⟩
    | .tEnd => Sum.inl ⟨1, by omega⟩
    | .cDs => Sum.inl ⟨2, by omega⟩
    | .gDs => Sum.inl ⟨3, by omega⟩
    | .hDs => Sum.inl ⟨4, by omega⟩
    | .gSe => Sum.inl ⟨5, by omega⟩
    | .hSe => Sum.inl ⟨6, by omega⟩
    | .jR => Sum.inl ⟨7, by omega⟩
    | .jL => Sum.inl ⟨8, by omega⟩
    | .gJ => Sum.inl ⟨9, by omega⟩
    | .hJ => Sum.inl ⟨10, by omega⟩
    | .uIn => Sum.inl ⟨11, by omega⟩
    | .uOut => Sum.inl ⟨12, by omega⟩
    | .gU => Sum.inl ⟨13, by omega⟩
    | .hU => Sum.inl ⟨14, by omega⟩
    | .g0 => Sum.inl ⟨15, by omega⟩
    | .h0 => Sum.inl ⟨16, by omega⟩
    | .tNc k => Sum.inr (Sum.inl (⟨0, by omega⟩, k))
    | .gNc k => Sum.inr (Sum.inl (⟨1, by omega⟩, k))
    | .hNc k => Sum.inr (Sum.inl (⟨2, by omega⟩, k))
    | .cBase b => Sum.inr (Sum.inr (Sum.inl (⟨0, by omega⟩, b)))
    | .gBase b => Sum.inr (Sum.inr (Sum.inl (⟨1, by omega⟩, b)))
    | .hBase b => Sum.inr (Sum.inr (Sum.inl (⟨2, by omega⟩, b)))
    | .del b => Sum.inr (Sum.inr (Sum.inl (⟨3, by omega⟩, b)))
    | .ins b => Sum.inr (Sum.inr (Sum.inl (⟨4, by omega⟩, b)))
    | .gUDel b => Sum.inr (Sum.inr (Sum.inl (⟨5, by omega⟩, b)))
    | .hUDel b => Sum.inr (Sum.inr (Sum.inl (⟨6, by omega⟩, b)))
    | .cQs s => Sum.inr (Sum.inr (Sum.inr s))
  invFun
    | Sum.inl ⟨0, _⟩ => .tStart
    | Sum.inl ⟨1, _⟩ => .tEnd
    | Sum.inl ⟨2, _⟩ => .cDs
    | Sum.inl ⟨3, _⟩ => .gDs
    | Sum.inl ⟨4, _⟩ => .hDs
    | Sum.inl ⟨5, _⟩ => .gSe
    | Sum.inl ⟨6, _⟩ => .hSe
    | Sum.inl ⟨7, _⟩ => .jR
    | Sum.inl ⟨8, _⟩ => .jL
    | Sum.inl ⟨9, _⟩ => .gJ
    | Sum.inl ⟨10, _⟩ => .hJ
    | Sum.inl ⟨11, _⟩ => .uIn
    | Sum.inl ⟨12, _⟩ => .uOut
    | Sum.inl ⟨13, _⟩ => .gU
    | Sum.inl ⟨14, _⟩ => .hU
    | Sum.inl ⟨15, _⟩ => .g0
    | Sum.inl ⟨_, _⟩ => .h0
    | Sum.inr (Sum.inl (⟨0, _⟩, k)) => .tNc k
    | Sum.inr (Sum.inl (⟨1, _⟩, k)) => .gNc k
    | Sum.inr (Sum.inl (⟨_, _⟩, k)) => .hNc k
    | Sum.inr (Sum.inr (Sum.inl (⟨0, _⟩, b))) => .cBase b
    | Sum.inr (Sum.inr (Sum.inl (⟨1, _⟩, b))) => .gBase b
    | Sum.inr (Sum.inr (Sum.inl (⟨2, _⟩, b))) => .hBase b
    | Sum.inr (Sum.inr (Sum.inl (⟨3, _⟩, b))) => .del b
    | Sum.inr (Sum.inr (Sum.inl (⟨4, _⟩, b))) => .ins b
    | Sum.inr (Sum.inr (Sum.inl (⟨5, _⟩, b))) => .gUDel b
    | Sum.inr (Sum.inr (Sum.inl (⟨_, _⟩, b))) => .hUDel b
    | Sum.inr (Sum.inr (Sum.inr s)) => .cQs s
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with i | ⟨j, k⟩ | ⟨j, b⟩ | s
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · rfl

private instance instFintypeTileId (Γ Λ : Type) (n_nc : ℕ) [Fintype Γ] [Fintype Λ] :
    Fintype (TileId Γ Λ n_nc) :=
  Fintype.ofEquiv _ (tileIdEquiv Γ Λ n_nc).symm

private def initCfg (input_w : List Γ) : List (BaseSym Γ Λ) :=
  [.hash, .flag0, .state default] ++
    (match input_w with
     | [] => [.tape default]
     | a :: r => .tape a :: r.map BaseSym.tape) ++
    [.hash]

private noncomputable def tilePair (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    TileId Γ Λ (ncRules M).length → List (Sym Γ Λ) × List (Sym Γ Λ)
  | .tStart =>
      (.star :: interR (.hat :: toSym (initCfg input_w)), interL [.hat])
  | .tEnd =>
      (interR [.dollar], interL [.base .qF, .dollar] ++ [.star])
  | .tNc k =>
      let r := (ncRules M).get k
      (interR (toSym r.1), interL (toSym r.2))
  | .gNc k =>
      let r := (ncRules M).get k
      (interR (.qS :: toSym r.2), interL [.base .qF])
  | .hNc k =>
      let r := (ncRules M).get k
      (interR [.base .qF], interL (.qS :: toSym r.1))
  | .cBase b => (interR [.base b], interL [.base b])
  | .gBase b => (interR [.qS, .base b], interL [.base .qF])
  | .hBase b => (interR [.base .qF], interL [.qS, .base b])
  | .cDs => (interR [.dollar] ++ [.star] ++ interR [.hat], interL [.dollar] ++ [.star] ++ interL [.hat])
  | .gDs => (interR [.qS, .dollar] ++ [.star] ++ interR [.hat], interL [.base .qF])
  | .hDs => (interR [.base .qF], interL [.qS, .dollar] ++ [.star] ++ interL [.hat])
  | .gSe => (interR [.qS, .base .qF, .dollar] ++ [.star] ++ interR [.hat], interL [.base .qF])
  | .hSe => (interR [.base .qF], interL [.qS, .dollar] ++ [.star] ++ interL (.hat :: toSym (initCfg input_w)))
  | .jR => (interR [.dollar] ++ [.star] ++ interR [.hat, .qU], interL [.qU, .dollar] ++ [.star] ++ interL [.hat])
  | .jL => (interR [.qU, .dollar] ++ [.star] ++ interR [.hat], interL [.dollar] ++ [.star] ++ interL [.hat, .qU])
  | .gJ => (interR [.qU, .dollar] ++ [.star] ++ interR [.hat], interL [.base .qF])
  | .hJ => (interR [.base .qF], interL [.qU, .dollar] ++ [.star] ++ interL [.hat])
  | .uIn => (interR [.qU], interL [.qS])
  | .uOut => (interR [.qS], interL [.qU])
  | .gU => (interR [.qS], interL [.base .qF])
  | .hU => (interR [.base .qF], interL [.qS])
  | .del b => (interR [.qU], interL [.qU, .base b])
  | .ins b => (interR [.qU, .base b], interL [.qU])
  | .gUDel _ => (interR [.qU], interL [.base .qF])
  | .hUDel _ => (interR [.base .qF], interL [.qU])
  | .cQs _ => (interR [.qS], interL [.qS])
  | .g0 => (interR [.qS], interL [.base .qF])
  | .h0 => (interR [.base .qF], interL [.qS])

private noncomputable def topWord (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (w : List (TileId Γ Λ (ncRules M).length)) : List (Sym Γ Λ) :=
  w.flatMap (fun t => (tilePair M input_w t).1)

private noncomputable def botWord (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (w : List (TileId Γ Λ (ncRules M).length)) : List (Sym Γ Λ) :=
  w.flatMap (fun t => (tilePair M input_w t).2)

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma topWord_nil (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    topWord M input_w [] = [] := rfl
omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma botWord_nil (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    botWord M input_w [] = [] := rfl
omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma topWord_cons (M : TM0.Machine Γ Λ) (input_w : List Γ) (t) (w) :
    topWord M input_w (t :: w) = (tilePair M input_w t).1 ++ topWord M input_w w := rfl
omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma botWord_cons (M : TM0.Machine Γ Λ) (input_w : List Γ) (t) (w) :
    botWord M input_w (t :: w) = (tilePair M input_w t).2 ++ botWord M input_w w := rfl
omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma topWord_append (M : TM0.Machine Γ Λ) (input_w : List Γ) (w₁ w₂) :
    topWord M input_w (w₁ ++ w₂) = topWord M input_w w₁ ++ topWord M input_w w₂ :=
  List.flatMap_append
omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma botWord_append (M : TM0.Machine Γ Λ) (input_w : List Γ) (w₁ w₂) :
    botWord M input_w (w₁ ++ w₂) = botWord M input_w w₁ ++ botWord M input_w w₂ :=
  List.flatMap_append

private def HasBalancedIdMatch (M : TM0.Machine Γ Λ) (input_w : List Γ) : Prop :=
  ∃ w : List (TileId Γ Λ (ncRules M).length), w ≠ [] ∧
    (∃ m : ℕ, 0 < m ∧ ∀ t : TileId Γ Λ (ncRules M).length, w.count t = m) ∧
    topWord M input_w w = botWord M input_w w

/-! #### Prefix-free binary encoding into Fin q (q >= 2) -/

private noncomputable def encSym (q : ℕ) (hq : 2 ≤ q) (s : Sym Γ Λ) : List (Fin q) :=
  let b0 : Fin q := ⟨0, by omega⟩
  let b1 : Fin q := ⟨1, by omega⟩
  let idx : ℕ := (Fintype.equivFin (Sym Γ Λ) s).1
  b0 :: List.replicate (idx + 1) b1 ++ [b0]

private noncomputable def encWord (q : ℕ) (hq : 2 ≤ q) (xs : List (Sym Γ Λ)) : List (Fin q) :=
  xs.flatMap (encSym q hq)

omit [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma encWord_append (q : ℕ) (hq : 2 ≤ q) (xs ys : List (Sym Γ Λ)) :
    encWord q hq (xs ++ ys) = encWord q hq xs ++ encWord q hq ys :=
  List.flatMap_append

omit [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma encWord_nil (q : ℕ) (hq : 2 ≤ q) :
    encWord (Γ := Γ) (Λ := Λ) q hq [] = [] := rfl

omit [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma encWord_cons (q : ℕ) (hq : 2 ≤ q) (x : Sym Γ Λ) (xs : List (Sym Γ Λ)) :
    encWord q hq (x :: xs) = encSym q hq x ++ encWord q hq xs := rfl

private lemma replicate_b1_b0_inj (q : ℕ) (hq : 2 ≤ q) {m n : ℕ} {r₁ r₂ : List (Fin q)}
    (h : List.replicate m (⟨1, by omega⟩ : Fin q) ++ (⟨0, by omega⟩ : Fin q) :: r₁ =
         List.replicate n (⟨1, by omega⟩ : Fin q) ++ (⟨0, by omega⟩ : Fin q) :: r₂) :
    m = n ∧ r₁ = r₂ := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | succ n =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq, Fin.mk.injEq] at h
      omega
  | succ m ih =>
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq, Fin.mk.injEq] at h
      omega
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨hmn, hr⟩ := ih h.2
      exact ⟨by omega, hr⟩

omit [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma encWord_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (encWord (Γ := Γ) (Λ := Λ) q hq) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp [encWord, encSym] at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [encWord, encSym] at h
    | cons y ys =>
      simp only [encWord, List.flatMap_cons, encSym, List.cons_append, List.append_assoc,
        List.cons.injEq] at h
      obtain ⟨hidx, htail⟩ := replicate_b1_b0_inj q hq h.2
      have hfin : Fintype.equivFin (Sym Γ Λ) x = Fintype.equivFin (Sym Γ Λ) y := by
        apply Fin.ext
        omega
      have hxy : x = y := (Fintype.equivFin (Sym Γ Λ)).injective hfin
      exact congrArg₂ List.cons hxy (ih htail)

private noncomputable def allTileIds (M : TM0.Machine Γ Λ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (List.finRange (Fintype.card (TileId Γ Λ (ncRules M).length))).map
    (Fintype.equivFin (TileId Γ Λ (ncRules M).length)).symm

private noncomputable def buildEncodedTiles (q : ℕ) (hq : 2 ≤ q)
    (M : TM0.Machine Γ Λ) (input_w : List Γ) : List (Tile q) :=
  (allTileIds M).map (fun t =>
    let p := tilePair M input_w t
    (encWord q hq p.1, encWord q hq p.2))

private lemma hasBalancedMatch_iff_id (q : ℕ) (hq : 2 ≤ q)
    (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    HasBalancedMatch (buildEncodedTiles q hq M input_w) ↔ HasBalancedIdMatch M input_w := by
  let e := Fintype.equivFin (TileId Γ Λ (ncRules M).length)
  let tiles := buildEncodedTiles q hq M input_w
  have hlen : tiles.length = Fintype.card (TileId Γ Λ (ncRules M).length) := by
    simp [tiles, buildEncodedTiles, allTileIds]
  let eIdx : TileId Γ Λ (ncRules M).length ≃ Fin tiles.length :=
    e.trans (finCongr hlen.symm)
  have hget : ∀ i : Fin tiles.length,
      tiles.get i =
        (encWord q hq (tilePair M input_w (eIdx.symm i)).1,
         encWord q hq (tilePair M input_w (eIdx.symm i)).2) := by
    intro i
    rw [List.get_eq_getElem]
    simp only [tiles, buildEncodedTiles, allTileIds, List.getElem_map, List.getElem_finRange]
    have hidx : (⟨i.1, hlen ▸ i.2⟩ : Fin (Fintype.card (TileId Γ Λ (ncRules M).length))) =
        (finCongr hlen) i := by
      apply Fin.ext; rfl
    change (encWord q hq (tilePair M input_w (e.symm ⟨i.1, _⟩)).1,
            encWord q hq (tilePair M input_w (e.symm ⟨i.1, _⟩)).2) = _
    rw [hidx]
    rfl
  constructor
  · rintro ⟨w, hw_ne, ⟨m, hm_pos, hm_cnt⟩, hmatch⟩
    refine ⟨w.map eIdx.symm, by simp [hw_ne], ⟨m, hm_pos, ?_⟩, ?_⟩
    · intro t
      have hcnt : ∀ u : List (Fin tiles.length), (u.map eIdx.symm).count t = u.count (eIdx t) := by
        intro u
        induction u with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.count_cons, ih]
          by_cases h : eIdx.symm i = t
          · have h' : i = eIdx t := by rw [← h, eIdx.apply_symm_apply]
            simp [h']
          · have h' : i ≠ eIdx t := fun h' => h (by rw [h', eIdx.symm_apply_apply])
            simp [beq_false_of_ne h, beq_false_of_ne h']
      rw [hcnt w]
      exact hm_cnt (eIdx t)
    · apply encWord_injective q hq
      have htop : ∀ u : List (Fin tiles.length),
          encWord q hq (topWord M input_w (u.map eIdx.symm)) =
          u.flatMap (fun i => (tiles.get i).1) := by
        intro u
        induction u with
        | nil => rfl
        | cons i is ih =>
          rw [List.map_cons, topWord_cons, encWord_append, ih, List.flatMap_cons, hget i]
      have hbot : ∀ u : List (Fin tiles.length),
          encWord q hq (botWord M input_w (u.map eIdx.symm)) =
          u.flatMap (fun i => (tiles.get i).2) := by
        intro u
        induction u with
        | nil => rfl
        | cons i is ih =>
          rw [List.map_cons, botWord_cons, encWord_append, ih, List.flatMap_cons, hget i]
      rw [htop w, hbot w, hmatch]
  · rintro ⟨w, hw_ne, ⟨m, hm_pos, hm_cnt⟩, hmatch⟩
    refine ⟨w.map eIdx, by simp [hw_ne], ⟨m, hm_pos, ?_⟩, ?_⟩
    · intro i
      have hcnt : ∀ u : List (TileId Γ Λ (ncRules M).length),
          (u.map eIdx).count i = u.count (eIdx.symm i) := by
        intro u
        induction u with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.count_cons, ih]
          by_cases h : eIdx t = i
          · have h' : t = eIdx.symm i := by rw [← h, eIdx.symm_apply_apply]
            simp [h']
          · have h' : t ≠ eIdx.symm i := fun h' => h (by rw [h', eIdx.apply_symm_apply])
            simp [beq_false_of_ne h, beq_false_of_ne h']
      rw [hcnt w]
      exact hm_cnt (eIdx.symm i)
    · have htop : ∀ u : List (TileId Γ Λ (ncRules M).length),
          (u.map eIdx).flatMap (fun i => (tiles.get i).1) =
          encWord q hq (topWord M input_w u) := by
        intro u
        induction u with
        | nil => rfl
        | cons t ts ih =>
          rw [List.map_cons, List.flatMap_cons, hget (eIdx t), eIdx.symm_apply_apply,
            ih, topWord_cons, encWord_append]
      have hbot : ∀ u : List (TileId Γ Λ (ncRules M).length),
          (u.map eIdx).flatMap (fun i => (tiles.get i).2) =
          encWord q hq (botWord M input_w u) := by
        intro u
        induction u with
        | nil => rfl
        | cons t ts ih =>
          rw [List.map_cons, List.flatMap_cons, hget (eIdx t), eIdx.symm_apply_apply,
            ih, botWord_cons, encWord_append]
      rw [htop w, hbot w, hmatch]

/-! ### Section 3: Soundness (HasBalancedIdMatch -> TM0 Halts) -/

private structure FinCfg (Γ Λ : Type) where
  q : Λ
  left : List Γ
  head : Γ
  right : List Γ

private def FinCfg.toCfg (c : FinCfg Γ Λ) : TM0.Cfg Γ Λ :=
  ⟨c.q, ⟨c.head, ListBlank.mk c.left, ListBlank.mk c.right⟩⟩

private def FinCfg.toWord (c : FinCfg Γ Λ) : List (BaseSym Γ Λ) :=
  [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape ++
    [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash]

private def initFinCfg (input_w : List Γ) : FinCfg Γ Λ :=
  match input_w with
  | [] => ⟨default, [], default, []⟩
  | a :: r => ⟨default, [], a, r⟩

omit [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ] in
private lemma initFinCfg_toCfg (input_w : List Γ) :
    (initFinCfg (Λ := Λ) input_w).toCfg = TM0.init input_w := by
  cases input_w with
  | nil =>
    unfold initFinCfg FinCfg.toCfg TM0.init Tape.mk₁ Tape.mk₂ Tape.mk'
    simp [ListBlank.head_mk, ListBlank.tail_mk]
  | cons a r =>
    unfold initFinCfg FinCfg.toCfg TM0.init Tape.mk₁ Tape.mk₂ Tape.mk'
    simp [ListBlank.head_mk, ListBlank.tail_mk]

omit [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ] in
private lemma initFinCfg_toWord (input_w : List Γ) :
    (initFinCfg (Λ := Λ) input_w).toWord = initCfg input_w := by
  cases input_w <;> simp [initFinCfg, FinCfg.toWord, initCfg]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma bot_head_eq_star (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (t : TileId Γ Λ (ncRules M).length) :
    ∃ r, (tilePair M input_w t).2 = .star :: r := by
  cases t with
  | tNc k =>
    have hne := ncRules_nonempty_v M (List.get_mem (ncRules M) k)
    rcases h : ((ncRules M).get k).2 with _ | ⟨b, bs⟩
    · exact (hne h).elim
    · refine ⟨.base b :: interL (toSym bs), ?_⟩
      dsimp only [tilePair]
      rw [h]
      rfl
  | _ =>
    exact ⟨_, rfl⟩

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma top_head_ne_star_of_ne_tStart (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} (ht : t ≠ .tStart) :
    ∃ s r, s ≠ .star ∧ (tilePair M input_w t).1 = s :: r := by
  cases t with
  | tStart => exact (ht rfl).elim
  | tNc k =>
    have hne := ncRules_nonempty_u M (List.get_mem (ncRules M) k)
    rcases h : ((ncRules M).get k).1 with _ | ⟨b, bs⟩
    · exact (hne h).elim
    · refine ⟨.base b, .star :: interR (toSym bs), by simp, ?_⟩
      dsimp only [tilePair]
      rw [h]
      rfl
  | _ =>
    exact ⟨_, _, by simp, rfl⟩

private lemma first_tile_is_tStart (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {rem : List (TileId Γ Λ (ncRules M).length)}
    (hmatch : topWord M input_w (t :: rem) = botWord M input_w (t :: rem)) :
    t = .tStart := by
  by_contra hne
  obtain ⟨s, r₁, hs, htop⟩ := top_head_ne_star_of_ne_tStart M input_w hne
  obtain ⟨r₂, hbot⟩ := bot_head_eq_star M input_w t
  rw [topWord_cons, botWord_cons, htop, hbot, List.cons_append, List.cons_append] at hmatch
  exact hs (List.cons.inj hmatch).1

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma match_hash_nonqH (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {b : BaseSym Γ Λ} {rest₁ rest₂ : List (Sym Γ Λ)}
    (hb : b ≠ .qH)
    (h : .star :: .base .hash :: .star :: .base b :: rest₁ = (tilePair M input_w t).2 ++ rest₂) :
    t = .cBase .hash := by
  cases t with
  | cBase x =>
    simp only [tilePair, interL_cons, interL_nil, List.cons_append, List.nil_append,
      List.cons.injEq, Sym.base.injEq] at h
    exact congrArg TileId.cBase h.2.1.symm
  | tNc k =>
    exfalso
    have hmem := List.get_mem (ncRules M) k
    have hc := ncRules_cases M hmem
    simp only [tilePair] at h
    rcases hc with ⟨q, a, _, _, hv⟩ | ⟨q, a, q', b', _, _, hv⟩ | ⟨q, a, q', x, _, _, hv⟩ |
      ⟨q, a, q', _, _, hv⟩ | ⟨q, a, q', x, _, _, hv⟩ | ⟨q, a, q', _, _, hv⟩ |
      ⟨x, _, hv⟩ | ⟨x, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    all_goals
      rw [hv] at h
      simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    exact hb h.1
  | _ =>
    exfalso
    simp [tilePair, interL, toSym] at h

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma match_flag0_tape (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {x : Γ} {rest₁ rest₂ : List (Sym Γ Λ)}
    (h : .star :: .base .flag0 :: .star :: .base (.tape x) :: rest₁ =
      (tilePair M input_w t).2 ++ rest₂) :
    t = .cBase .flag0 := by
  cases t with
  | cBase y =>
    simp only [tilePair, interL_cons, interL_nil, List.cons_append, List.nil_append,
      List.cons.injEq, Sym.base.injEq] at h
    exact congrArg TileId.cBase h.2.1.symm
  | tNc k =>
    exfalso
    have hc := ncRules_cases M (List.get_mem (ncRules M) k)
    simp only [tilePair] at h
    rcases hc with ⟨q, a, _, _, hv⟩ | ⟨q, a, q', b', _, _, hv⟩ | ⟨q, a, q', y, _, _, hv⟩ |
      ⟨q, a, q', _, _, hv⟩ | ⟨q, a, q', y, _, _, hv⟩ | ⟨q, a, q', _, _, hv⟩ |
      ⟨y, _, hv⟩ | ⟨y, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    all_goals
      rw [hv] at h
      simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
  | _ =>
    exfalso
    simp [tilePair, interL, toSym] at h

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma match_flag0_state (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {q : Λ} {a : Γ} {rest₁ rest₂ : List (Sym Γ Λ)}
    (h : .star :: .base .flag0 :: .star :: .base (.state q) :: .star :: .base (.tape a) :: rest₁ =
      (tilePair M input_w t).2 ++ rest₂) :
    t = .cBase .flag0 ∨
      ∃ q', M q a = some (q', .move .left) ∧
        tilePair M input_w t =
          (interR (toSym [.flag0, .state q', .tape default, .tape a]),
           interL (toSym [.flag0, .state q, .tape a])) := by
  cases t with
  | cBase y =>
    simp only [tilePair, interL_cons, interL_nil, List.cons_append, List.nil_append,
      List.cons.injEq, Sym.base.injEq] at h
    exact Or.inl (congrArg TileId.cBase h.2.1.symm)
  | tNc k =>
    have hc := ncRules_cases M (List.get_mem (ncRules M) k)
    simp only [tilePair] at h
    rcases hc with ⟨q₀, a₀, _, _, hv⟩ | ⟨q₀, a₀, q', b', _, _, hv⟩ | ⟨q₀, a₀, q', y, _, _, hv⟩ |
      ⟨q₀, a₀, q', _, _, hv⟩ | ⟨q₀, a₀, q', y, _, _, hv⟩ | ⟨q₀, a₀, q', hM, hu, hv⟩ |
      ⟨y, _, hv⟩ | ⟨y, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h
      simp only [toSym_cons, toSym_nil, interL_cons, interL_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Sym.base.injEq, BaseSym.state.injEq,
        BaseSym.tape.injEq] at h
      obtain ⟨_, _, _, hq, _, ha, _⟩ := h
      subst hq; subst ha
      exact Or.inr ⟨q', hM, by dsimp only [tilePair]; rw [hu, hv]⟩
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
  | _ =>
    exfalso
    simp [tilePair, interL, toSym] at h

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma match_tape_nonstate (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {x : Γ} {b : BaseSym Γ Λ} {rest₁ rest₂ : List (Sym Γ Λ)}
    (hb_qH : b ≠ .qH) (hb_st : ∀ q, b ≠ .state q)
    (h : .star :: .base (.tape x) :: .star :: .base b :: rest₁ =
      (tilePair M input_w t).2 ++ rest₂) :
    t = .cBase (.tape x) := by
  cases t with
  | cBase y =>
    simp only [tilePair, interL_cons, interL_nil, List.cons_append, List.nil_append,
      List.cons.injEq, Sym.base.injEq] at h
    exact congrArg TileId.cBase h.2.1.symm
  | tNc k =>
    exfalso
    have hc := ncRules_cases M (List.get_mem (ncRules M) k)
    simp only [tilePair] at h
    rcases hc with ⟨q₀, a₀, _, _, hv⟩ | ⟨q₀, a₀, q', b', _, _, hv⟩ | ⟨q₀, a₀, q', y, _, _, hv⟩ |
      ⟨q₀, a₀, q', _, _, hv⟩ | ⟨q₀, a₀, q', y, _, _, hv⟩ | ⟨q₀, a₀, q', _, _, hv⟩ |
      ⟨y, _, hv⟩ | ⟨y, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    all_goals
      rw [hv] at h
      simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · exact hb_st q₀ h.2.1
    · exact hb_qH h.2.1
  | _ =>
    exfalso
    simp [tilePair, interL, toSym] at h

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma match_tape_state (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {x : Γ} {q : Λ} {a : Γ} {rest₁ rest₂ : List (Sym Γ Λ)}
    (h : .star :: .base (.tape x) :: .star :: .base (.state q) :: .star :: .base (.tape a) :: rest₁ =
      (tilePair M input_w t).2 ++ rest₂) :
    t = .cBase (.tape x) ∨
      ∃ q', M q a = some (q', .move .left) ∧
        tilePair M input_w t =
          (interR (toSym [.state q', .tape x, .tape a]),
           interL (toSym [.tape x, .state q, .tape a])) := by
  cases t with
  | cBase y =>
    simp only [tilePair, interL_cons, interL_nil, List.cons_append, List.nil_append,
      List.cons.injEq, Sym.base.injEq] at h
    exact Or.inl (congrArg TileId.cBase h.2.1.symm)
  | tNc k =>
    have hc := ncRules_cases M (List.get_mem (ncRules M) k)
    simp only [tilePair] at h
    rcases hc with ⟨q₀, a₀, _, _, hv⟩ | ⟨q₀, a₀, q', b', _, _, hv⟩ | ⟨q₀, a₀, q', y, _, _, hv⟩ |
      ⟨q₀, a₀, q', _, _, hv⟩ | ⟨q₀, a₀, q', y, hM, hu, hv⟩ | ⟨q₀, a₀, q', _, _, hv⟩ |
      ⟨y, _, hv⟩ | ⟨y, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h
      simp only [toSym_cons, toSym_nil, interL_cons, interL_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Sym.base.injEq, BaseSym.state.injEq,
        BaseSym.tape.injEq] at h
      obtain ⟨_, hx, _, hq, _, ha, _⟩ := h
      subst hx; subst hq; subst ha
      exact Or.inr ⟨q', hM, by dsimp only [tilePair]; rw [hu, hv]⟩
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
  | _ =>
    exfalso
    simp [tilePair, interL, toSym] at h

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma match_state_tape (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {q : Λ} {a : Γ} {s : BaseSym Γ Λ}
    {rest₁ rest₂ : List (Sym Γ Λ)}
    (h : .star :: .base (.state q) :: .star :: .base (.tape a) :: .star :: .base s :: rest₁ =
      (tilePair M input_w t).2 ++ rest₂) :
    t = .cBase (.state q) ∨
    M q a = none ∨
    (∃ q' b, M q a = some (q', .write b) ∧
      tilePair M input_w t =
        (interR (toSym [.state q', .tape b]), interL (toSym [.state q, .tape a]))) ∨
    (∃ q' x, s = .tape x ∧ M q a = some (q', .move .right) ∧
      tilePair M input_w t =
        (interR (toSym [.tape a, .state q', .tape x]),
         interL (toSym [.state q, .tape a, .tape x]))) ∨
    (∃ q', s = .hash ∧ M q a = some (q', .move .right) ∧
      tilePair M input_w t =
        (interR (toSym [.tape a, .state q', .tape default, .hash]),
         interL (toSym [.state q, .tape a, .hash]))) := by
  cases t with
  | cBase y =>
    simp only [tilePair, interL_cons, interL_nil, List.cons_append, List.nil_append,
      List.cons.injEq, Sym.base.injEq] at h
    exact Or.inl (congrArg TileId.cBase h.2.1.symm)
  | tNc k =>
    have hc := ncRules_cases M (List.get_mem (ncRules M) k)
    simp only [tilePair] at h
    rcases hc with ⟨q₀, a₀, hM, _, hv⟩ | ⟨q₀, a₀, q', b', hM, hu, hv⟩ |
      ⟨q₀, a₀, q', x, hM, hu, hv⟩ | ⟨q₀, a₀, q', hM, hu, hv⟩ |
      ⟨q₀, a₀, q', _, _, _, hv⟩ | ⟨q₀, a₀, q', _, _, hv⟩ |
      ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv] at h
      simp only [toSym_cons, toSym_nil, interL_cons, interL_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Sym.base.injEq, BaseSym.state.injEq,
        BaseSym.tape.injEq] at h
      obtain ⟨_, hq, _, ha, _⟩ := h
      subst hq; subst ha
      exact Or.inr (Or.inl hM)
    · rw [hv] at h
      simp only [toSym_cons, toSym_nil, interL_cons, interL_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Sym.base.injEq, BaseSym.state.injEq,
        BaseSym.tape.injEq] at h
      obtain ⟨_, hq, _, ha, _⟩ := h
      subst hq; subst ha
      exact Or.inr (Or.inr (Or.inl ⟨q', b', hM, by dsimp only [tilePair]; rw [hu, hv]⟩))
    · rw [hv] at h
      simp only [toSym_cons, toSym_nil, interL_cons, interL_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Sym.base.injEq, BaseSym.state.injEq,
        BaseSym.tape.injEq] at h
      obtain ⟨_, hq, _, ha, _, hs, _⟩ := h
      subst hq; subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q', x, hs, hM, by dsimp only [tilePair]; rw [hu, hv]⟩)))
    · rw [hv] at h
      simp only [toSym_cons, toSym_nil, interL_cons, interL_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Sym.base.injEq, BaseSym.state.injEq,
        BaseSym.tape.injEq] at h
      obtain ⟨_, hq, _, ha, _, hs, _⟩ := h
      subst hq; subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q', hs, hM, by dsimp only [tilePair]; rw [hu, hv]⟩)))
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
    · rw [hv] at h; simp [toSym_cons, toSym_nil, interL_cons, interL_nil] at h
  | _ =>
    exfalso
    simp [tilePair, interL, toSym] at h

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma tilePair_cBase (M : TM0.Machine Γ Λ) (input_w : List Γ) (b : BaseSym Γ Λ) :
    tilePair M input_w (.cBase b) = (interR (toSym [b]), interL (toSym [b])) := rfl

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma advance_tile (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {t : TileId Γ Λ (ncRules M).length} {rem : List (TileId Γ Λ (ncRules M).length)}
    {v u rest_in out : List (BaseSym Γ Λ)}
    (ht : tilePair M input_w t = (interR (toSym u), interL (toSym v)))
    (h : interL (toSym (v ++ rest_in)) ++ interL (toSym out) ++ [.star] ++
          topWord M input_w (t :: rem) = botWord M input_w (t :: rem)) :
    interL (toSym rest_in) ++ interL (toSym (out ++ u)) ++ [.star] ++
      topWord M input_w rem = botWord M input_w rem := by
  rw [toSym_append, interL_append, topWord_cons, botWord_cons, ht] at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  rw [toSym_append, interL_append]
  simp only [List.append_assoc]
  rw [← h1]
  have hstar : [.star] ++ (interR (toSym u) ++ topWord M input_w rem) =
      interL (toSym u) ++ ([.star] ++ topWord M input_w rem) := by
    rw [← List.append_assoc, star_append_interR, List.append_assoc]
  simp only [hstar]

private lemma consume_tape_prefix (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (ts : List Γ) (next_sym : Γ) (rest_in out : List (BaseSym Γ Λ))
    (rem : List (TileId Γ Λ (ncRules M).length))
    (h : interL (toSym (ts.map BaseSym.tape ++ [.tape next_sym] ++ rest_in)) ++
          interL (toSym out) ++ [.star] ++ topWord M input_w rem = botWord M input_w rem) :
    ∃ rem', rem'.length ≤ rem.length ∧
      interL (toSym ([.tape next_sym] ++ rest_in)) ++
        interL (toSym (out ++ ts.map BaseSym.tape)) ++ [.star] ++
        topWord M input_w rem' = botWord M input_w rem' := by
  induction ts generalizing out rem with
  | nil =>
    exact ⟨rem, le_rfl, by simpa using h⟩
  | cons x xs ih =>
    cases rem with
    | nil =>
      simp [toSym_cons, interL_cons, botWord_nil] at h
    | cons t rem₁ =>
      have h' := h
      rw [botWord_cons] at h'
      have hnext : ∃ y : Γ, ∃ tail_s : List (Sym Γ Λ),
          interL (toSym ((x :: xs).map BaseSym.tape ++ [.tape next_sym] ++ rest_in)) ++
            interL (toSym out) ++ [.star] ++ topWord M input_w (t :: rem₁) =
          .star :: .base (.tape x) :: .star :: .base (.tape y) :: tail_s := by
        cases xs with
        | nil =>
          refine ⟨next_sym, interL (toSym rest_in) ++ interL (toSym out) ++ [.star] ++ topWord M input_w (t :: rem₁), ?_⟩
          simp [toSym_cons, interL_cons, List.append_assoc]
        | cons y ys =>
          refine ⟨y, interL (toSym (ys.map BaseSym.tape ++ [.tape next_sym] ++ rest_in)) ++ interL (toSym out) ++ [.star] ++ topWord M input_w (t :: rem₁), ?_⟩
          simp [toSym_cons, toSym_append, interL_cons, interL_append, List.append_assoc]
      rcases hnext with ⟨y, tail_s, heq⟩
      rw [heq] at h'
      have ht : t = .cBase (.tape x) :=
        match_tape_nonstate M input_w (by simp) (fun _ => by simp) h'
      subst ht
      have hadv :
          interL (toSym (xs.map BaseSym.tape ++ [.tape next_sym] ++ rest_in)) ++
            interL (toSym (out ++ [.tape x])) ++ [.star] ++
            topWord M input_w rem₁ = botWord M input_w rem₁ := by
        have hstep := advance_tile M input_w (t := .cBase (.tape x)) (rem := rem₁)
          (v := [.tape x]) (u := [.tape x])
          (rest_in := xs.map BaseSym.tape ++ [.tape next_sym] ++ rest_in) (out := out)
          (tilePair_cBase M input_w (.tape x))
        apply hstep
        simpa [List.append_assoc] using h
      obtain ⟨rem', hle, hres⟩ := ih (out ++ [.tape x]) rem₁ hadv
      refine ⟨rem', Nat.le_trans hle (Nat.le_succ _), ?_⟩
      simpa [List.append_assoc] using hres

private lemma consume_tape_tail (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (ts : List Γ) (out_tl : List (BaseSym Γ Λ))
    (rem : List (TileId Γ Λ (ncRules M).length))
    (h : interL (toSym (ts.map BaseSym.tape ++ [.hash])) ++
          interL (toSym (.hash :: out_tl)) ++ [.star] ++
          topWord M input_w rem = botWord M input_w rem) :
    ∃ rem', rem'.length < rem.length ∧
      interL (toSym ((.hash :: out_tl) ++ ts.map BaseSym.tape ++ [.hash])) ++ [.star] ++
        topWord M input_w rem' = botWord M input_w rem' := by
  induction ts generalizing out_tl rem with
  | nil =>
    cases rem with
    | nil =>
      simp [toSym_cons, interL_cons, botWord_nil] at h
    | cons t rem₁ =>
      have h' := h
      rw [botWord_cons] at h'
      simp only [List.map_nil, List.nil_append, toSym_cons, toSym_nil, interL_cons, interL_nil,
        List.cons_append, List.nil_append] at h'
      have ht : t = .cBase .hash := match_hash_nonqH M input_w (by simp) h'
      subst ht
      have hadv := advance_tile M input_w (v := [.hash]) (u := [.hash])
        (rest_in := []) (out := .hash :: out_tl) rfl
        (by simpa using h)
      refine ⟨rem₁, Nat.lt_succ_self _, ?_⟩
      simpa [toSym_nil, interL_nil, List.nil_append, List.append_assoc] using hadv
  | cons x xs ih =>
    cases rem with
    | nil =>
      simp [toSym_cons, interL_cons, botWord_nil] at h
    | cons t rem₁ =>
      have h' := h
      rw [botWord_cons] at h'
      have ht : t = .cBase (.tape x) := by
        cases xs with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            toSym_cons, toSym_nil, interL_cons, interL_nil] at h'
          exact match_tape_nonstate M input_w (by simp) (fun _ => by simp) h'
        | cons y ys =>
          simp only [List.map_cons, List.cons_append, toSym_cons, interL_cons] at h'
          exact match_tape_nonstate M input_w (by simp) (fun _ => by simp) h'
      subst ht
      have hadv := advance_tile M input_w (v := [.tape x]) (u := [.tape x])
        (rest_in := xs.map BaseSym.tape ++ [.hash]) (out := .hash :: out_tl) rfl
        (by simpa [List.append_assoc] using h)
      obtain ⟨rem', hlt, hres⟩ := ih (out_tl ++ [.tape x]) rem₁ (by simpa [List.append_assoc] using hadv)
      refine ⟨rem', Nat.lt_trans hlt (Nat.lt_succ_self _), ?_⟩
      simpa [List.append_assoc] using hres

private lemma consume_from_state (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) (rem : List (TileId Γ Λ (ncRules M).length))
    (h : interL (toSym ([.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
          interL (toSym ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)) ++ [.star] ++
          topWord M input_w rem = botWord M input_w rem) :
    TM0.step M c.toCfg = none ∨
    ∃ c' : FinCfg Γ Λ, ∃ rem', rem'.length < rem.length ∧
      (c' = c ∨ c'.toCfg ∈ TM0.step M c.toCfg) ∧
      interL (toSym c'.toWord) ++ [.star] ++ topWord M input_w rem' = botWord M input_w rem' := by
  cases rem with
  | nil =>
    simp [toSym_cons, interL_cons, botWord_nil] at h
  | cons t rem₁ =>
    have h' := h
    rw [botWord_cons] at h'
    cases hright : c.right with
    | nil =>
      rw [hright] at h h'
      simp only [List.map_nil, List.append_nil, List.cons_append, List.nil_append,
        toSym_cons, toSym_nil, interL_cons, interL_nil] at h'
      rcases match_state_tape M input_w h' with ht | hnone | ⟨q', b, hM, htp⟩ | ⟨q', x, hbad, _, _⟩ | ⟨q', _, hM, htp⟩
      · subst ht
        have hadv := advance_tile M input_w (v := [.state c.q]) (u := [.state c.q])
          (rest_in := [.tape c.head, .hash]) (out := [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
          rfl
          (by simpa [List.append_assoc] using h)
        obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w [c.head]
          (.flag0 :: c.left.reverse.map BaseSym.tape ++ [.state c.q]) rem₁
          (by simpa [List.append_assoc] using hadv)
        refine Or.inr ⟨c, rem', Nat.lt_trans hlt (Nat.lt_succ_self _), Or.inl rfl, ?_⟩
        simpa [FinCfg.toWord, hright, List.append_assoc] using hres
      · left
        simp [TM0.step, FinCfg.toCfg, hnone]
      · have hadv := advance_tile M input_w (v := [.state c.q, .tape c.head]) (u := [.state q', .tape b])
          (rest_in := [.hash]) (out := [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
          htp (by simpa [List.append_assoc] using h)
        obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w []
          (.flag0 :: c.left.reverse.map BaseSym.tape ++ [.state q', .tape b]) rem₁
          (by simpa [List.append_assoc] using hadv)
        let c' : FinCfg Γ Λ := ⟨q', c.left, b, []⟩
        refine Or.inr ⟨c', rem', Nat.lt_trans hlt (Nat.lt_succ_self _), Or.inr ?_, ?_⟩
        · simp [TM0.step, FinCfg.toCfg, hM, c', hright, Tape.write]
        · simpa [FinCfg.toWord, c', List.append_assoc] using hres
      · cases hbad
      · have hadv := advance_tile M input_w
          (v := [.state c.q, .tape c.head, .hash])
          (u := [.tape c.head, .state q', .tape default, .hash])
          (rest_in := []) (out := [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
          htp (by simpa [List.append_assoc] using h)
        let c' : FinCfg Γ Λ := ⟨q', c.head :: c.left, default, []⟩
        refine Or.inr ⟨c', rem₁, Nat.lt_succ_self _, Or.inr ?_, ?_⟩
        · simp [TM0.step, FinCfg.toCfg, hM, c', hright, Tape.move, ListBlank.head_mk,
            ListBlank.tail_mk, ListBlank.cons_mk]
        · simpa [FinCfg.toWord, c', toSym_nil, interL_nil, List.nil_append, List.reverse_cons,
            List.map_append, List.append_assoc] using hadv
    | cons x r' =>
      rw [hright] at h h'
      simp only [List.map_cons, List.cons_append, List.nil_append,
        toSym_cons, interL_cons] at h'
      rcases match_state_tape M input_w h' with ht | hnone | ⟨q', b, hM, htp⟩ | ⟨q', x', hx', hM, htp⟩ | ⟨q', hbad, _, _⟩
      · subst ht
        have hadv := advance_tile M input_w (v := [.state c.q]) (u := [.state c.q])
          (rest_in := (c.head :: x :: r').map BaseSym.tape ++ [.hash])
          (out := [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape) rfl
          (by simpa [List.append_assoc] using h)
        obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w (c.head :: x :: r')
          (.flag0 :: c.left.reverse.map BaseSym.tape ++ [.state c.q]) rem₁
          (by simpa [List.append_assoc] using hadv)
        refine Or.inr ⟨c, rem', Nat.lt_trans hlt (Nat.lt_succ_self _), Or.inl rfl, ?_⟩
        simpa [FinCfg.toWord, hright, List.append_assoc] using hres
      · left
        simp [TM0.step, FinCfg.toCfg, hnone]
      · have hadv := advance_tile M input_w (v := [.state c.q, .tape c.head]) (u := [.state q', .tape b])
          (rest_in := (x :: r').map BaseSym.tape ++ [.hash])
          (out := [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
          htp (by simpa [List.append_assoc] using h)
        obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w (x :: r')
          (.flag0 :: c.left.reverse.map BaseSym.tape ++ [.state q', .tape b]) rem₁
          (by simpa [List.append_assoc] using hadv)
        let c' : FinCfg Γ Λ := ⟨q', c.left, b, x :: r'⟩
        refine Or.inr ⟨c', rem', Nat.lt_trans hlt (Nat.lt_succ_self _), Or.inr ?_, ?_⟩
        · simp [TM0.step, FinCfg.toCfg, hM, c', hright, Tape.write]
        · simpa [FinCfg.toWord, c', List.append_assoc] using hres
      · cases hx'
        have hadv := advance_tile M input_w
          (v := [.state c.q, .tape c.head, .tape x])
          (u := [.tape c.head, .state q', .tape x])
          (rest_in := r'.map BaseSym.tape ++ [.hash])
          (out := [.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
          htp (by simpa [List.append_assoc] using h)
        obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w r'
          (.flag0 :: c.left.reverse.map BaseSym.tape ++ [.tape c.head, .state q', .tape x]) rem₁
          (by simpa [List.append_assoc] using hadv)
        let c' : FinCfg Γ Λ := ⟨q', c.head :: c.left, x, r'⟩
        refine Or.inr ⟨c', rem', Nat.lt_trans hlt (Nat.lt_succ_self _), Or.inr ?_, ?_⟩
        · simp [TM0.step, FinCfg.toCfg, hM, c', hright, Tape.move, ListBlank.head_mk,
            ListBlank.tail_mk, ListBlank.cons_mk]
        · simpa [FinCfg.toWord, c', List.reverse_cons, List.map_append, List.append_assoc] using hres
      · cases hbad

private lemma soundness_step_left_nil (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) (hleft : c.left = []) (rem₀ : List (TileId Γ Λ (ncRules M).length))
    (hadv0 :
      interL (toSym (.flag0 :: c.left.reverse.map BaseSym.tape ++
          [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
        interL (toSym [.hash]) ++ [.star] ++ topWord M input_w rem₀ = botWord M input_w rem₀) :
    TM0.step M c.toCfg = none ∨
    ∃ c' : FinCfg Γ Λ, ∃ rem', rem'.length < rem₀.length + 1 ∧
      (c' = c ∨ c'.toCfg ∈ TM0.step M c.toCfg) ∧
      interL (toSym c'.toWord) ++ [.star] ++ topWord M input_w rem' = botWord M input_w rem' := by
  rw [hleft] at hadv0
  cases rem₀ with
  | nil =>
    simp [toSym_cons, interL_cons, botWord_nil] at hadv0
  | cons t₁ rem₁ =>
    have h1' := hadv0
    rw [botWord_cons] at h1'
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.cons_append,
      toSym_cons, interL_cons] at h1'
    rcases match_flag0_state M input_w h1' with ht₁ | ⟨q', hM, htp⟩
    · subst ht₁
      have hadv1 := advance_tile M input_w (t := .cBase .flag0) (v := [.flag0]) (u := [.flag0])
        (rest_in := [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])
        (out := [.hash]) rfl
        (by simpa [List.append_assoc] using hadv0)
      rcases consume_from_state M input_w c rem₁ (by simpa [hleft, List.append_assoc] using hadv1) with
        hnone | ⟨c', rem', hlt, hstep, hres⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨c', rem', by simp only [List.length_cons]; omega, hstep, hres⟩
    · have hadv1 := advance_tile M input_w
        (v := [.flag0, .state c.q, .tape c.head])
        (u := [.flag0, .state q', .tape default, .tape c.head])
        (rest_in := c.right.map BaseSym.tape ++ [.hash])
        (out := [.hash]) htp (by simpa [List.append_assoc] using hadv0)
      obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w c.right
        [.flag0, .state q', .tape default, .tape c.head] rem₁
        (by simpa [List.append_assoc] using hadv1)
      let c' : FinCfg Γ Λ := ⟨q', [], default, c.head :: c.right⟩
      refine Or.inr ⟨c', rem', by simp only [List.length_cons]; omega, Or.inr ?_, ?_⟩
      · simp [TM0.step, FinCfg.toCfg, hM, c', hleft, Tape.move, ListBlank.head_mk,
          ListBlank.tail_mk, ListBlank.cons_mk]
      · simpa [FinCfg.toWord, c', List.append_assoc] using hres

private lemma soundness_step_left_cons_prefix (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) (x : Γ) (l' : List Γ) (hleft : c.left = x :: l')
    (rem₀ : List (TileId Γ Λ (ncRules M).length))
    (hadv0 :
      interL (toSym (.flag0 :: c.left.reverse.map BaseSym.tape ++
          [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
        interL (toSym [.hash]) ++ [.star] ++ topWord M input_w rem₀ = botWord M input_w rem₀) :
    ∃ rem₂, rem₂.length < rem₀.length ∧
      interL (toSym ([.tape x] ++ ([.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash]))) ++
        interL (toSym ([.hash, .flag0] ++ l'.reverse.map BaseSym.tape)) ++ [.star] ++
        topWord M input_w rem₂ = botWord M input_w rem₂ := by
  rw [hleft] at hadv0
  cases rem₀ with
  | nil =>
    simp [toSym_cons, interL_cons, botWord_nil] at hadv0
  | cons t₁ rem₁ =>
    have h1' := hadv0
    rw [botWord_cons] at h1'
    have hfirst_tape : ∃ y : Γ, ∃ rest_s : List (Sym Γ Λ),
        interL (toSym (.flag0 :: (x :: l').reverse.map BaseSym.tape ++
            [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
          interL (toSym [.hash]) ++ [.star] ++ topWord M input_w (t₁ :: rem₁) =
        .star :: .base .flag0 :: .star :: .base (.tape y) :: rest_s := by
      cases hrev : l'.reverse with
      | nil =>
        refine ⟨x, interL (toSym ([.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
          interL (toSym [.hash]) ++ [.star] ++ topWord M input_w (t₁ :: rem₁), ?_⟩
        rw [List.reverse_cons, hrev]
        simp [toSym_cons, toSym_append, interL_cons, interL_append, List.append_assoc]
      | cons y ys =>
        refine ⟨y, interL (toSym (ys.map BaseSym.tape ++ [.tape x] ++
          ([.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash]))) ++
          interL (toSym [.hash]) ++ [.star] ++ topWord M input_w (t₁ :: rem₁), ?_⟩
        rw [List.reverse_cons, hrev]
        simp [toSym_cons, toSym_append, interL_cons, interL_append, List.append_assoc]
    rcases hfirst_tape with ⟨y, rest_s, heq⟩
    rw [heq] at h1'
    have ht₁ : t₁ = .cBase .flag0 := match_flag0_tape M input_w h1'
    subst ht₁
    let rest0 : List (BaseSym Γ Λ) :=
      [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash]
    let rest_full : List (BaseSym Γ Λ) :=
      l'.reverse.map BaseSym.tape ++ [.tape x] ++ rest0
    let out0 : List (BaseSym Γ Λ) := [.hash, .flag0]
    let v0 : List (BaseSym Γ Λ) := [.flag0]
    let o0 : List (BaseSym Γ Λ) := [.hash]
    have hadv0' :
        interL (toSym (v0 ++ rest_full)) ++
        interL (toSym o0) ++ [.star] ++ topWord M input_w (.cBase .flag0 :: rem₁) =
        botWord M input_w (.cBase .flag0 :: rem₁) := by
      have hw :
          .flag0 :: (x :: l').reverse.map BaseSym.tape ++
            [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash] =
          v0 ++ rest_full := by
        simp [v0, rest_full, rest0, List.reverse_cons, List.map_append, List.append_assoc]
      rw [← hw]
      exact hadv0
    have hadv1 :
        interL (toSym (l'.reverse.map BaseSym.tape ++ [.tape x] ++ rest0)) ++
        interL (toSym out0) ++ [.star] ++ topWord M input_w rem₁ =
        botWord M input_w rem₁ := by
      have h' := advance_tile M input_w (t := .cBase .flag0) (rem := rem₁)
        (v := v0) (u := v0) (rest_in := rest_full) (out := o0)
        (tilePair_cBase M input_w .flag0) hadv0'
      simpa only [rest_full, out0, v0, o0, List.singleton_append] using h'
    obtain ⟨rem₂, hle₂, hadv2⟩ := consume_tape_prefix M input_w l'.reverse x
      rest0 out0 rem₁ hadv1
    exact ⟨rem₂, Nat.lt_succ_of_le hle₂, hadv2⟩

private lemma soundness_step_left_cons (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) (x : Γ) (l' : List Γ) (hleft : c.left = x :: l')
    (rem₀ : List (TileId Γ Λ (ncRules M).length))
    (hadv0 :
      interL (toSym (.flag0 :: c.left.reverse.map BaseSym.tape ++
          [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
        interL (toSym [.hash]) ++ [.star] ++ topWord M input_w rem₀ = botWord M input_w rem₀) :
    TM0.step M c.toCfg = none ∨
    ∃ c' : FinCfg Γ Λ, ∃ rem', rem'.length < rem₀.length + 1 ∧
      (c' = c ∨ c'.toCfg ∈ TM0.step M c.toCfg) ∧
      interL (toSym c'.toWord) ++ [.star] ++ topWord M input_w rem' = botWord M input_w rem' := by
  obtain ⟨rem₂, hlt₂, hadv2⟩ := soundness_step_left_cons_prefix M input_w c x l' hleft rem₀ hadv0
  cases rem₂ with
  | nil =>
    simp [toSym_cons, interL_cons, botWord_nil] at hadv2
  | cons t₂ rem₃ =>
    have h2' := hadv2
    rw [botWord_cons] at h2'
    simp only [List.singleton_append, List.cons_append, toSym_cons, interL_cons] at h2'
    rcases match_tape_state M input_w h2' with ht₂ | ⟨q', hM, htp⟩
    · subst ht₂
      have hadv3 := advance_tile M input_w (t := .cBase (.tape x)) (rem := rem₃)
        (v := [.tape x]) (u := [.tape x])
        (rest_in := [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])
        (out := [.hash, .flag0] ++ l'.reverse.map BaseSym.tape)
        (tilePair_cBase M input_w (.tape x))
        (by simpa [List.append_assoc] using hadv2)
      rcases consume_from_state M input_w c rem₃
          (by simpa [hleft, List.reverse_cons, List.map_append, List.append_assoc] using hadv3) with
        hnone | ⟨c', rem', hlt, hstep, hres⟩
      · exact Or.inl hnone
      · exact Or.inr ⟨c', rem', by simp only [List.length_cons] at hlt₂; omega, hstep, hres⟩
    · have hadv3 := advance_tile M input_w (rem := rem₃)
        (v := [.tape x, .state c.q, .tape c.head])
        (u := [.state q', .tape x, .tape c.head])
        (rest_in := c.right.map BaseSym.tape ++ [.hash])
        (out := [.hash, .flag0] ++ l'.reverse.map BaseSym.tape)
        htp (by simpa [List.append_assoc] using hadv2)
      obtain ⟨rem', hlt, hres⟩ := consume_tape_tail M input_w c.right
        (.flag0 :: l'.reverse.map BaseSym.tape ++ [.state q', .tape x, .tape c.head]) rem₃
        (by simpa [List.append_assoc] using hadv3)
      let c' : FinCfg Γ Λ := ⟨q', l', x, c.head :: c.right⟩
      refine Or.inr ⟨c', rem', by simp only [List.length_cons] at hlt₂; omega, Or.inr ?_, ?_⟩
      · simp [TM0.step, FinCfg.toCfg, hM, c', hleft, Tape.move, ListBlank.head_mk,
          ListBlank.tail_mk, ListBlank.cons_mk]
      · simpa [FinCfg.toWord, c', List.append_assoc] using hres

private lemma soundness_step (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) (rem : List (TileId Γ Λ (ncRules M).length))
    (h : interL (toSym c.toWord) ++ [.star] ++ topWord M input_w rem = botWord M input_w rem) :
    TM0.step M c.toCfg = none ∨
    ∃ c' : FinCfg Γ Λ, ∃ rem', rem'.length < rem.length ∧
      (c' = c ∨ c'.toCfg ∈ TM0.step M c.toCfg) ∧
      interL (toSym c'.toWord) ++ [.star] ++ topWord M input_w rem' = botWord M input_w rem' := by
  cases rem with
  | nil =>
    simp [FinCfg.toWord, toSym_cons, interL_cons, botWord_nil] at h
  | cons t₀ rem₀ =>
    have h0' := h
    rw [botWord_cons] at h0'
    simp only [FinCfg.toWord, List.cons_append, toSym_cons, interL_cons] at h0'
    have ht₀ : t₀ = .cBase .hash := match_hash_nonqH M input_w (by simp) h0'
    subst ht₀
    have hadv0 :
        interL (toSym (.flag0 :: c.left.reverse.map BaseSym.tape ++
            [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])) ++
          interL (toSym [.hash]) ++ [.star] ++ topWord M input_w rem₀ = botWord M input_w rem₀ := by
      have h0 := advance_tile M input_w (t := .cBase .hash) (rem := rem₀)
        (v := [.hash]) (u := [.hash])
        (rest_in := .flag0 :: c.left.reverse.map BaseSym.tape ++
          [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash])
        (out := []) rfl
        (by
          have hword : c.toWord = [.hash] ++ (.flag0 :: c.left.reverse.map BaseSym.tape ++
              [.state c.q, .tape c.head] ++ c.right.map BaseSym.tape ++ [.hash]) := by
            simp [FinCfg.toWord, List.append_assoc]
          rw [← hword]
          simpa [toSym_nil, interL_nil, List.append_nil] using h)
      simpa [List.nil_append] using h0
    cases hleft : c.left with
    | nil =>
      simpa [List.length_cons] using soundness_step_left_nil M input_w c hleft rem₀ hadv0
    | cons x l' =>
      simpa [List.length_cons] using soundness_step_left_cons M input_w c x l' hleft rem₀ hadv0

private lemma soundness_loop (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    ∀ n : ℕ, ∀ (rem : List (TileId Γ Λ (ncRules M).length)) (c : FinCfg Γ Λ),
      rem.length ≤ n →
      TM0.Reaches M (TM0.init input_w) c.toCfg →
      interL (toSym c.toWord) ++ [.star] ++ topWord M input_w rem = botWord M input_w rem →
      (TM0.eval M input_w).Dom := by
  intro n
  induction n with
  | zero =>
    intro rem c hlen _ hmatch
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrem
    simp [FinCfg.toWord, toSym_cons, interL_cons, botWord_nil] at hmatch
  | succ n ih =>
    intro rem c hlen hreach hmatch
    rcases soundness_step M input_w c rem hmatch with hnone | ⟨c', rem', hlt, hstep, hmatch'⟩
    · unfold TM0.eval
      change (StateTransition.eval (TM0.step M) (TM0.init input_w)).Dom
      rw [Part.dom_iff_mem]
      exact ⟨c.toCfg, StateTransition.mem_eval.2 ⟨hreach, hnone⟩⟩
    · have hreach' : TM0.Reaches M (TM0.init input_w) c'.toCfg := by
        rcases hstep with rfl | hst
        · exact hreach
        · exact Relation.ReflTransGen.tail hreach hst
      exact ih rem' c' (by omega) hreach' hmatch'

private theorem soundness (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (h : HasBalancedIdMatch M input_w) :
    (TM0.eval M input_w).Dom := by
  rcases h with ⟨w, hw_ne, _, hmatch⟩
  cases w with
  | nil => exact (hw_ne rfl).elim
  | cons t₀ rem =>
    have ht₀ : t₀ = .tStart := first_tile_is_tStart M input_w hmatch
    subst ht₀
    rw [topWord_cons, botWord_cons] at hmatch
    simp only [tilePair, interR_cons, interL_cons, interL_nil, List.cons_append,
      List.nil_append] at hmatch
    have hmatch1 : interL (toSym (initCfg input_w)) ++ [.star] ++
        topWord M input_w rem = botWord M input_w rem := by
      have hc := (List.cons.inj (List.cons.inj hmatch).2).2
      rw [← List.cons_append, star_cons_interR] at hc
      simpa [List.append_assoc] using hc
    have hinit_word : (initFinCfg (Λ := Λ) input_w).toWord = initCfg input_w :=
      initFinCfg_toWord input_w
    have hinit_reach : TM0.Reaches M (TM0.init input_w) (initFinCfg (Λ := Λ) input_w).toCfg := by
      rw [initFinCfg_toCfg]
      exact Relation.ReflTransGen.refl
    exact soundness_loop M input_w rem.length rem (initFinCfg input_w) le_rfl hinit_reach
      (by rwa [hinit_word])

/-! ### Section 4: Completeness (TM0 Halts -> HasBalancedIdMatch) -/

private noncomputable def allNc (M : TM0.Machine Γ Λ) : List (Fin (ncRules M).length) :=
  List.finRange (ncRules M).length

private noncomputable def allBase (Γ Λ : Type) [Fintype Γ] [Fintype Λ] : List (BaseSym Γ Λ) :=
  Finset.univ.toList

private noncomputable def allSlots (M : TM0.Machine Γ Λ) :
    List (SlotId Γ Λ (ncRules M).length) :=
  Finset.univ.toList

private def IsPureDeriv (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (seg : List (TileId Γ Λ (ncRules M).length))
    (w₁ w₂ : List (BaseSym Γ Λ)) : Prop :=
  (interL (toSym w₁) ++ [.star] ++ topWord M input_w seg =
    botWord M input_w seg ++ interL (toSym w₂) ++ [.star]) ∧
  (∀ t ∈ seg, (∃ k, t = .tNc k) ∨ (∃ b, t = .cBase b)) ∧
  (∀ b : BaseSym Γ Λ,
    w₂.count b + ((allNc M).map (fun k => seg.count (.tNc k) * ((ncRules M).get k).2.count b)).sum =
    w₁.count b + ((allNc M).map (fun k => seg.count (.tNc k) * ((ncRules M).get k).1.count b)).sum)

private lemma isPureDeriv_refl (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (w : List (BaseSym Γ Λ)) :
    IsPureDeriv M input_w [] w w := by
  refine ⟨by simp [topWord_nil, botWord_nil], fun _ h => (by cases h), fun b => ?_⟩
  have hz : ∀ k ∈ allNc M, ([] : List (TileId Γ Λ (ncRules M).length)).count (.tNc k) *
      ((ncRules M).get k).2.count b = 0 := fun _ _ => by simp
  have hz' : ∀ k ∈ allNc M, ([] : List (TileId Γ Λ (ncRules M).length)).count (.tNc k) *
      ((ncRules M).get k).1.count b = 0 := fun _ _ => by simp
  rw [sum_map_eq_zero _ _ hz, sum_map_eq_zero _ _ hz']

private lemma isPureDeriv_trans (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {s₁ s₂ : List (TileId Γ Λ (ncRules M).length)} {w₁ w₂ w₃ : List (BaseSym Γ Λ)}
    (h₁ : IsPureDeriv M input_w s₁ w₁ w₂) (h₂ : IsPureDeriv M input_w s₂ w₂ w₃) :
    IsPureDeriv M input_w (s₁ ++ s₂) w₁ w₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [topWord_append, botWord_append]
    calc
      interL (toSym w₁) ++ [.star] ++ (topWord M input_w s₁ ++ topWord M input_w s₂)
          = (interL (toSym w₁) ++ [.star] ++ topWord M input_w s₁) ++ topWord M input_w s₂ := by
            simp [List.append_assoc]
      _ = (botWord M input_w s₁ ++ interL (toSym w₂) ++ [.star]) ++ topWord M input_w s₂ := by
            rw [h₁.1]
      _ = botWord M input_w s₁ ++ (interL (toSym w₂) ++ [.star] ++ topWord M input_w s₂) := by
            simp [List.append_assoc]
      _ = botWord M input_w s₁ ++ (botWord M input_w s₂ ++ interL (toSym w₃) ++ [.star]) := by
            rw [h₂.1]
      _ = botWord M input_w s₁ ++ botWord M input_w s₂ ++ interL (toSym w₃) ++ [.star] := by
            simp [List.append_assoc]
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact h₁.2.1 t h
    · exact h₂.2.1 t h
  · intro b
    have hL :
        ((allNc M).map (fun k => (s₁ ++ s₂).count (.tNc k) * ((ncRules M).get k).2.count b)).sum =
        ((allNc M).map (fun k => s₁.count (.tNc k) * ((ncRules M).get k).2.count b)).sum +
        ((allNc M).map (fun k => s₂.count (.tNc k) * ((ncRules M).get k).2.count b)).sum := by
      have heq : (fun k => (s₁ ++ s₂).count (.tNc k) * ((ncRules M).get k).2.count b) =
          (fun k => s₁.count (.tNc k) * ((ncRules M).get k).2.count b +
                    s₂.count (.tNc k) * ((ncRules M).get k).2.count b) := by
        funext k; rw [List.count_append]; ring
      rw [heq, sum_map_add]
    have hR :
        ((allNc M).map (fun k => (s₁ ++ s₂).count (.tNc k) * ((ncRules M).get k).1.count b)).sum =
        ((allNc M).map (fun k => s₁.count (.tNc k) * ((ncRules M).get k).1.count b)).sum +
        ((allNc M).map (fun k => s₂.count (.tNc k) * ((ncRules M).get k).1.count b)).sum := by
      have heq : (fun k => (s₁ ++ s₂).count (.tNc k) * ((ncRules M).get k).1.count b) =
          (fun k => s₁.count (.tNc k) * ((ncRules M).get k).1.count b +
                    s₂.count (.tNc k) * ((ncRules M).get k).1.count b) := by
        funext k; rw [List.count_append]; ring
      rw [heq, sum_map_add]
    rw [hL, hR]
    have p1 := h₁.2.2 b
    have p2 := h₂.2.2 b
    omega

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma topWord_map_cBase (M : TM0.Machine Γ Λ) (input_w : List Γ) (xs : List (BaseSym Γ Λ)) :
    topWord M input_w (xs.map TileId.cBase) = interR (toSym xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [topWord_cons, tilePair, toSym_cons, interR_cons, interR_nil, ih]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma botWord_map_cBase (M : TM0.Machine Γ Λ) (input_w : List Γ) (xs : List (BaseSym Γ Λ)) :
    botWord M input_w (xs.map TileId.cBase) = interL (toSym xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [botWord_cons, tilePair, toSym_cons, interL_cons, interL_nil, ih]

private lemma count_tNc_map_cBase (M : TM0.Machine Γ Λ) (xs : List (BaseSym Γ Λ))
    (k : Fin (ncRules M).length) :
    (xs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ (ncRules M).length)).count (.tNc k) = 0 := by
  rw [List.count_eq_zero]
  intro h
  rcases List.mem_map.1 h with ⟨_, _, hEq⟩
  cases hEq

private lemma isPureDeriv_single_rule (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {u v : List (BaseSym Γ Λ)} (hmem : (u, v) ∈ ncRules M)
    (pref suff : List (BaseSym Γ Λ)) :
    ∃ seg, IsPureDeriv M input_w seg (pref ++ v ++ suff) (pref ++ u ++ suff) := by
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  let seg : List (TileId Γ Λ (ncRules M).length) :=
    pref.map TileId.cBase ++ [.tNc k] ++ suff.map TileId.cBase
  refine ⟨seg, ?_, ?_, ?_⟩
  · have htop : topWord M input_w seg =
        interR (toSym pref) ++ interR (toSym u) ++ interR (toSym suff) := by
      simp only [seg, topWord_append, topWord_cons, topWord_nil, topWord_map_cBase, tilePair,
        List.append_nil]
      rw [hk]
    have hbot : botWord M input_w seg =
        interL (toSym pref) ++ interL (toSym v) ++ interL (toSym suff) := by
      simp only [seg, botWord_append, botWord_cons, botWord_nil, botWord_map_cBase, tilePair,
        List.append_nil]
      rw [hk]
    rw [htop, hbot]
    simp only [toSym_append, interL_append, List.append_assoc]
    rw [← List.append_assoc [.star] (interR (toSym pref)), star_append_interR]
    simp only [List.append_assoc]
    rw [← List.append_assoc [.star] (interR (toSym u)), star_append_interR]
    simp only [List.append_assoc]
    rw [star_append_interR]
  · intro t ht
    simp only [seg, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (⟨b, _, rfl⟩ | rfl) | ⟨b, _, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · intro b
    have hcnt : ∀ j : Fin (ncRules M).length,
        seg.count (.tNc j) = if j = k then 1 else 0 := by
      intro j
      simp only [seg, List.count_append, count_tNc_map_cBase, List.count_cons, List.count_nil,
        Nat.zero_add, Nat.add_zero]
      by_cases hjk : j = k
      · subst hjk; simp
      · have : (TileId.tNc k : TileId Γ Λ (ncRules M).length) ≠ .tNc j := fun h =>
          hjk (TileId.tNc.inj h).symm
        simp [hjk, beq_false_of_ne this]
    have hL :
        ((allNc M).map (fun j => seg.count (.tNc j) * ((ncRules M).get j).2.count b)).sum =
        v.count b := by
      rw [sum_map_eq_single (allNc M) (List.nodup_finRange _) _ k (List.mem_finRange k)
        (fun j _ hne => by simp [hcnt j, hne])]
      rw [hcnt k, hk]
      simp
    have hR :
        ((allNc M).map (fun j => seg.count (.tNc j) * ((ncRules M).get j).1.count b)).sum =
        u.count b := by
      rw [sum_map_eq_single (allNc M) (List.nodup_finRange _) _ k (List.mem_finRange k)
        (fun j _ hne => by simp [hcnt j, hne])]
      rw [hcnt k, hk]
      simp
    rw [hL, hR]
    simp only [List.count_append]
    omega

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma mem_ncRules_of_trans (M : TM0.Machine Γ Λ) {q : Λ} {a : Γ}
    {r : List (BaseSym Γ Λ) × List (BaseSym Γ Λ)} (hr : r ∈ transRulesFor M q a) :
    r ∈ ncRules M := by
  unfold ncRules
  simp only [List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl ⟨q, mem_allLambda q, a, mem_allGamma a, hr⟩))

private lemma tm_step_pureDeriv (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) {c₂ : TM0.Cfg Γ Λ} (hstep : c₂ ∈ TM0.step M c.toCfg) :
    ∃ c' : FinCfg Γ Λ, c'.toCfg = c₂ ∧ ∃ seg, IsPureDeriv M input_w seg c.toWord c'.toWord := by
  simp only [TM0.step, FinCfg.toCfg, Option.mem_def, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨⟨q', stmt⟩, hM, rfl⟩
  cases stmt with
  | write b =>
    let c' : FinCfg Γ Λ := ⟨q', c.left, b, c.right⟩
    refine ⟨c', by simp [c', FinCfg.toCfg, Tape.write], ?_⟩
    have hmem : ([.state q', .tape b], [.state c.q, .tape c.head]) ∈ ncRules M :=
      mem_ncRules_of_trans M (by unfold transRulesFor; rw [hM]; simp)
    obtain ⟨seg, hseg⟩ := isPureDeriv_single_rule M input_w hmem
      ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
      (c.right.map BaseSym.tape ++ [.hash])
    exact ⟨seg, by simpa [FinCfg.toWord, c', List.append_assoc] using hseg⟩
  | move d =>
    cases d with
    | right =>
      cases hright : c.right with
      | nil =>
        let c' : FinCfg Γ Λ := ⟨q', c.head :: c.left, default, []⟩
        refine ⟨c', ?_, ?_⟩
        · simp [c', FinCfg.toCfg, Tape.move, ListBlank.head_mk, ListBlank.tail_mk,
            ListBlank.cons_mk]
        · have hmem : ([.tape c.head, .state q', .tape default, .hash],
              [.state c.q, .tape c.head, .hash]) ∈ ncRules M :=
            mem_ncRules_of_trans M (by unfold transRulesFor; rw [hM]; simp)
          obtain ⟨seg, hseg⟩ := isPureDeriv_single_rule M input_w hmem
            ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape) []
          exact ⟨seg, by simpa [FinCfg.toWord, c', hright, List.reverse_cons, List.map_append,
            List.append_assoc] using hseg⟩
      | cons x r' =>
        let c' : FinCfg Γ Λ := ⟨q', c.head :: c.left, x, r'⟩
        refine ⟨c', ?_, ?_⟩
        · simp [c', FinCfg.toCfg, Tape.move, ListBlank.head_mk, ListBlank.tail_mk,
            ListBlank.cons_mk]
        · have hmem : ([.tape c.head, .state q', .tape x],
              [.state c.q, .tape c.head, .tape x]) ∈ ncRules M :=
            mem_ncRules_of_trans M (by
              unfold transRulesFor; rw [hM]
              simp only [List.mem_append, List.mem_map]
              exact Or.inl ⟨x, mem_allGamma x, rfl⟩)
          obtain ⟨seg, hseg⟩ := isPureDeriv_single_rule M input_w hmem
            ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
            (r'.map BaseSym.tape ++ [.hash])
          exact ⟨seg, by simpa [FinCfg.toWord, c', hright, List.reverse_cons, List.map_append,
            List.append_assoc] using hseg⟩
    | left =>
      cases hleft : c.left with
      | nil =>
        let c' : FinCfg Γ Λ := ⟨q', [], default, c.head :: c.right⟩
        refine ⟨c', ?_, ?_⟩
        · simp [c', FinCfg.toCfg, Tape.move, ListBlank.head_mk, ListBlank.tail_mk,
            ListBlank.cons_mk]
        · have hmem : ([.flag0, .state q', .tape default, .tape c.head],
              [.flag0, .state c.q, .tape c.head]) ∈ ncRules M :=
            mem_ncRules_of_trans M (by unfold transRulesFor; rw [hM]; simp)
          obtain ⟨seg, hseg⟩ := isPureDeriv_single_rule M input_w hmem
            [.hash] (c.right.map BaseSym.tape ++ [.hash])
          exact ⟨seg, by simpa [FinCfg.toWord, c', hleft, List.append_assoc] using hseg⟩
      | cons x l' =>
        let c' : FinCfg Γ Λ := ⟨q', l', x, c.head :: c.right⟩
        refine ⟨c', ?_, ?_⟩
        · simp [c', FinCfg.toCfg, Tape.move, ListBlank.head_mk, ListBlank.tail_mk,
            ListBlank.cons_mk]
        · have hmem : ([.state q', .tape x, .tape c.head],
              [.tape x, .state c.q, .tape c.head]) ∈ ncRules M :=
            mem_ncRules_of_trans M (by
              unfold transRulesFor; rw [hM]
              simp only [List.mem_append, List.mem_map]
              exact Or.inl ⟨x, mem_allGamma x, rfl⟩)
          obtain ⟨seg, hseg⟩ := isPureDeriv_single_rule M input_w hmem
            ([.hash, .flag0] ++ l'.reverse.map BaseSym.tape)
            (c.right.map BaseSym.tape ++ [.hash])
          exact ⟨seg, by simpa [FinCfg.toWord, c', hleft, List.reverse_cons, List.map_append,
            List.append_assoc] using hseg⟩

private lemma tm_reaches_pureDeriv (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {c_end : TM0.Cfg Γ Λ} (hreach : TM0.Reaches M (TM0.init input_w) c_end) :
    ∃ c' : FinCfg Γ Λ, c'.toCfg = c_end ∧
      ∃ seg, IsPureDeriv M input_w seg (initCfg input_w) c'.toWord := by
  induction hreach with
  | refl =>
    exact ⟨initFinCfg input_w, initFinCfg_toCfg input_w, [],
      by rw [initFinCfg_toWord]; exact isPureDeriv_refl M input_w (initCfg input_w)⟩
  | tail _ hstep ih =>
    rcases ih with ⟨c₁, hc₁, seg₁, hseg₁⟩
    subst hc₁
    rcases tm_step_pureDeriv M input_w c₁ hstep with ⟨c₂, hc₂, seg₂, hseg₂⟩
    exact ⟨c₂, hc₂, seg₁ ++ seg₂, isPureDeriv_trans M input_w hseg₁ hseg₂⟩

private lemma erase_right_pureDeriv (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (pref : List (BaseSym Γ Λ)) (rs : List Γ) :
    ∃ seg, IsPureDeriv M input_w seg
      (pref ++ [.qH] ++ rs.map BaseSym.tape ++ [.hash])
      (pref ++ [.qH, .hash]) := by
  induction rs with
  | nil =>
    exact ⟨[], by simpa [List.append_assoc] using isPureDeriv_refl M input_w (pref ++ [.qH, .hash])⟩
  | cons x xs ih =>
    have hmem : ([.qH], [.qH, .tape x]) ∈ ncRules M := by
      unfold ncRules
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨x, mem_allGamma x, rfl⟩))
    obtain ⟨s₁, hs₁⟩ := isPureDeriv_single_rule M input_w hmem pref (xs.map BaseSym.tape ++ [.hash])
    obtain ⟨s₂, hs₂⟩ := ih
    refine ⟨s₁ ++ s₂, isPureDeriv_trans M input_w ?_ hs₂⟩
    simpa [List.append_assoc] using hs₁

private lemma erase_left_pureDeriv (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (ls : List Γ) :
    ∃ seg, IsPureDeriv M input_w seg
      ([.hash, .flag0] ++ ls.reverse.map BaseSym.tape ++ [.qH, .hash])
      ([.hash, .flag0, .qH, .hash]) := by
  induction ls with
  | nil =>
    exact ⟨[], by simpa using isPureDeriv_refl M input_w [.hash, .flag0, .qH, .hash]⟩
  | cons x xs ih =>
    have hmem : ([.qH], [.tape x, .qH]) ∈ ncRules M := by
      unfold ncRules
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨x, mem_allGamma x, rfl⟩)
    obtain ⟨s₁, hs₁⟩ := isPureDeriv_single_rule M input_w hmem
      ([.hash, .flag0] ++ xs.reverse.map BaseSym.tape) [.hash]
    obtain ⟨s₂, hs₂⟩ := ih
    refine ⟨s₁ ++ s₂, isPureDeriv_trans M input_w ?_ hs₂⟩
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hs₁

private lemma halt_cleanup_pureDeriv (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (c : FinCfg Γ Λ) (hnone : TM0.step M c.toCfg = none) :
    ∃ seg, IsPureDeriv M input_w seg c.toWord [.qF] := by
  have hM : M c.q c.head = none := by
    simp only [TM0.step, FinCfg.toCfg, Option.map_eq_none_iff] at hnone
    exact hnone
  have hmem_halt : ([.qH], [.state c.q, .tape c.head]) ∈ ncRules M :=
    mem_ncRules_of_trans M (by unfold transRulesFor; rw [hM]; simp)
  obtain ⟨s₁, hs₁⟩ := isPureDeriv_single_rule M input_w hmem_halt
    ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape)
    (c.right.map BaseSym.tape ++ [.hash])
  obtain ⟨s₂, hs₂⟩ := erase_right_pureDeriv M input_w
    ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape) c.right
  obtain ⟨s₃, hs₃⟩ := erase_left_pureDeriv M input_w c.left
  have hmem_f0 : ([.qH], [.flag0, .qH]) ∈ ncRules M := by
    unfold ncRules; simp
  obtain ⟨s₄, hs₄⟩ := isPureDeriv_single_rule M input_w hmem_f0 [.hash] [.hash]
  have hmem_f : ([.qF], [.hash, .qH, .hash]) ∈ ncRules M := by
    unfold ncRules; simp
  obtain ⟨s₅, hs₅⟩ := isPureDeriv_single_rule M input_w hmem_f [] []
  refine ⟨s₁ ++ s₂ ++ s₃ ++ s₄ ++ s₅, ?_⟩
  have hs₁' : IsPureDeriv M input_w s₁ c.toWord
      ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape ++ [.qH] ++ c.right.map BaseSym.tape ++ [.hash]) := by
    simpa [FinCfg.toWord, List.append_assoc] using hs₁
  have h12 : IsPureDeriv M input_w (s₁ ++ s₂) c.toWord
      ([.hash, .flag0] ++ c.left.reverse.map BaseSym.tape ++ [.qH, .hash]) :=
    isPureDeriv_trans M input_w hs₁' hs₂
  have h123 : IsPureDeriv M input_w (s₁ ++ s₂ ++ s₃) c.toWord [.hash, .flag0, .qH, .hash] :=
    isPureDeriv_trans M input_w h12 hs₃
  have hs₄' : IsPureDeriv M input_w s₄ [.hash, .flag0, .qH, .hash] [.hash, .qH, .hash] := by
    simpa using hs₄
  have h1234 : IsPureDeriv M input_w (s₁ ++ s₂ ++ s₃ ++ s₄) c.toWord [.hash, .qH, .hash] :=
    isPureDeriv_trans M input_w h123 hs₄'
  have hs₅' : IsPureDeriv M input_w s₅ [.hash, .qH, .hash] [.qF] := by
    simpa using hs₅
  exact isPureDeriv_trans M input_w h1234 hs₅'

/-! #### Free-mode loops and universal bypass gadgets -/

private def IsFreeLoop (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (seg : List (TileId Γ Λ (ncRules M).length)) : Prop :=
  interL [.base .qF] ++ [.star] ++ topWord M input_w seg =
    botWord M input_w seg ++ interL [.base .qF] ++ [.star]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_nil (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [] := by
  simp [IsFreeLoop, topWord_nil, botWord_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_append (M : TM0.Machine Γ Λ) (input_w : List Γ)
    {s₁ s₂ : List (TileId Γ Λ (ncRules M).length)}
    (h₁ : IsFreeLoop M input_w s₁) (h₂ : IsFreeLoop M input_w s₂) :
    IsFreeLoop M input_w (s₁ ++ s₂) := by
  unfold IsFreeLoop at h₁ h₂ ⊢
  rw [topWord_append, botWord_append]
  calc
    interL [.base .qF] ++ [.star] ++ (topWord M input_w s₁ ++ topWord M input_w s₂)
        = (interL [.base .qF] ++ [.star] ++ topWord M input_w s₁) ++ topWord M input_w s₂ := by
          simp [List.append_assoc]
    _ = (botWord M input_w s₁ ++ interL [.base .qF] ++ [.star]) ++ topWord M input_w s₂ := by
          rw [h₁]
    _ = botWord M input_w s₁ ++ (interL [.base .qF] ++ [.star] ++ topWord M input_w s₂) := by
          simp [List.append_assoc]
    _ = botWord M input_w s₁ ++ (botWord M input_w s₂ ++ interL [.base .qF] ++ [.star]) := by
          rw [h₂]
    _ = botWord M input_w s₁ ++ botWord M input_w s₂ ++ interL [.base .qF] ++ [.star] := by
          simp [List.append_assoc]

private lemma isFreeLoop_flatten_replicate (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (n : ℕ) {seg : List (TileId Γ Λ (ncRules M).length)}
    (h : IsFreeLoop M input_w seg) :
    IsFreeLoop M input_w (List.replicate n seg).flatten := by
  induction n with
  | zero => exact isFreeLoop_nil M input_w
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact isFreeLoop_append M input_w h ih

private lemma isFreeLoop_flatMap {α : Type*} (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (l : List α) (f : α → List (TileId Γ Λ (ncRules M).length))
    (hf : ∀ a ∈ l, IsFreeLoop M input_w (f a)) :
    IsFreeLoop M input_w (l.flatMap f) := by
  induction l with
  | nil => exact isFreeLoop_nil M input_w
  | cons a as ih =>
    rw [List.flatMap_cons]
    exact isFreeLoop_append M input_w
      (hf a (List.mem_cons_self ..))
      (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))

private def delTail {n_nc : ℕ} : List (BaseSym Γ Λ) → List (TileId Γ Λ n_nc)
  | [] => []
  | b :: bs => TileId.del b :: bs.map TileId.cBase ++ delTail bs

private def insTail {n_nc : ℕ} : List (BaseSym Γ Λ) → List (TileId Γ Λ n_nc)
  | [] => []
  | b :: bs => insTail bs ++ (TileId.ins b :: bs.map TileId.cBase)

private def bypassUV {n_nc : ℕ} (u v : List (BaseSym Γ Λ)) : List (TileId Γ Λ n_nc) :=
  (TileId.uIn :: v.map TileId.cBase) ++ delTail v ++ insTail u ++ (TileId.uOut :: u.map TileId.cBase)

private def insTailSE {n_nc : ℕ} : List (BaseSym Γ Λ) → List (TileId Γ Λ n_nc)
  | [] => []
  | b :: bs => insTailSE bs ++ (TileId.cDs :: TileId.ins b :: bs.map TileId.cBase)

private def bypassSE {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) : List (TileId Γ Λ n_nc) :=
  [.uIn, .cBase .qF, .cDs, .del .qF, .cDs, .jR] ++
    insTailSE cfg ++
    ([.jL] ++ cfg.map TileId.cBase) ++
    ([.uOut, .cDs] ++ cfg.map TileId.cBase)

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma delTail_spec (M : TM0.Machine Γ Λ) (input_w : List Γ) (v : List (BaseSym Γ Λ)) :
    interL (.qU :: toSym v) ++ [.star] ++ topWord M input_w (delTail v) =
      botWord M input_w (delTail v) ++ interL [.qU] ++ [.star] := by
  induction v with
  | nil => simp [delTail, topWord_nil, botWord_nil, toSym_nil]
  | cons b bs ih =>
    simp only [delTail, topWord_append, botWord_append, topWord_cons, botWord_cons,
      topWord_map_cBase, botWord_map_cBase, tilePair, toSym_cons, interL_cons, interL_nil,
      interR_cons, interR_nil, List.append_assoc]
    calc
      .star :: .qU :: .star :: .base b :: (interL (toSym bs) ++
          (.star :: .qU :: .star :: (interR (toSym bs) ++ topWord M input_w (delTail bs))))
          = .star :: .qU :: .star :: .base b :: (interL (toSym bs) ++
              ((.star :: .qU :: ([.star] ++ interR (toSym bs))) ++ topWord M input_w (delTail bs))) := by
            simp
      _ = .star :: .qU :: .star :: .base b :: (interL (toSym bs) ++
              (interL (.qU :: toSym bs) ++ [.star] ++ topWord M input_w (delTail bs))) := by
            rw [star_append_interR]; simp [interL_cons, List.append_assoc]
      _ = .star :: .qU :: .star :: .base b :: (interL (toSym bs) ++
              (botWord M input_w (delTail bs) ++ interL [.qU] ++ [.star])) := by
            rw [ih]
      _ = _ := by simp [interL_cons, interL_nil, List.append_assoc]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma insTail_spec (M : TM0.Machine Γ Λ) (input_w : List Γ) (u : List (BaseSym Γ Λ)) :
    interL [.qU] ++ [.star] ++ topWord M input_w (insTail u) =
      botWord M input_w (insTail u) ++ interL (.qU :: toSym u) ++ [.star] := by
  induction u with
  | nil => simp [insTail, topWord_nil, botWord_nil, toSym_nil]
  | cons b bs ih =>
    simp only [insTail, topWord_append, botWord_append, topWord_cons, botWord_cons,
      topWord_map_cBase, botWord_map_cBase, tilePair]
    calc
      interL [.qU] ++ [.star] ++ (topWord M input_w (insTail bs) ++
          (interR [.qU, .base b] ++ interR (toSym bs)))
          = (interL [.qU] ++ [.star] ++ topWord M input_w (insTail bs)) ++
              (interR [.qU, .base b] ++ interR (toSym bs)) := by simp [List.append_assoc]
      _ = (botWord M input_w (insTail bs) ++ interL (.qU :: toSym bs) ++ [.star]) ++
              (interR [.qU, .base b] ++ interR (toSym bs)) := by rw [ih]
      _ = botWord M input_w (insTail bs) ++ (interL [.qU] ++ interL (toSym bs)) ++
              ([.star] ++ interR (.qU :: .base b :: toSym bs)) := by
            simp [interL_cons, interL_nil, interR_cons, interR_nil, List.append_assoc]
      _ = botWord M input_w (insTail bs) ++ (interL [.qU] ++ interL (toSym bs)) ++
              interL (.qU :: toSym (b :: bs)) ++ [.star] := by
            rw [star_append_interR]; simp [toSym_cons, List.append_assoc]

private lemma isFreeLoop_bypassUV (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (k : Fin (ncRules M).length) :
    IsFreeLoop M input_w
      ([.gNc k] ++ bypassUV ((ncRules M).get k).1 ((ncRules M).get k).2 ++ [.hNc k]) := by
  let u := ((ncRules M).get k).1
  let v := ((ncRules M).get k).2
  unfold IsFreeLoop bypassUV
  simp only [topWord_append, botWord_append, topWord_cons, botWord_cons, topWord_nil, botWord_nil,
    topWord_map_cBase, botWord_map_cBase, tilePair, List.append_nil]
  change
    interL [.base .qF] ++ [.star] ++
      (interR (.qS :: toSym v) ++
        (interR [.qU] ++ interR (toSym v) ++ topWord M input_w (delTail v) ++
          topWord M input_w (insTail u) ++ (interR [.qS] ++ interR (toSym u))) ++
        interR [.base .qF]) =
    interL [.base .qF] ++
      (interL [.qS] ++ interL (toSym v) ++ botWord M input_w (delTail v) ++
        botWord M input_w (insTail u) ++ (interL [.qU] ++ interL (toSym u))) ++
      interL (.qS :: toSym u) ++ interL [.base .qF] ++ [.star]
  have ha : [.star] ++ interR (.qS :: toSym v) = interL [.qS] ++ interL (toSym v) ++ [.star] := by
    rw [star_append_interR]; simp [interL_cons, interL_nil]
  have hb : [.star] ++ (interR [.qU] ++ interR (toSym v)) = interL (.qU :: toSym v) ++ [.star] := by
    have : interR [.qU] ++ interR (toSym v) = interR (.qU :: toSym v) := by
      simp [interR_cons, interR_nil]
    rw [this, star_append_interR]
  have hc : [.star] ++ (interR [.qS] ++ interR (toSym u)) = interL (.qS :: toSym u) ++ [.star] := by
    have : interR [.qS] ++ interR (toSym u) = interR (.qS :: toSym u) := by
      simp [interR_cons, interR_nil]
    rw [this, star_append_interR]
  have hd : ([.star] : List (Sym Γ Λ)) ++ interR [.base .qF] = interL [.base .qF] ++ [.star] :=
    star_append_interR [.base .qF]
  calc
    interL [.base .qF] ++ [.star] ++
      (interR (.qS :: toSym v) ++
        (interR [.qU] ++ interR (toSym v) ++ topWord M input_w (delTail v) ++
          topWord M input_w (insTail u) ++ (interR [.qS] ++ interR (toSym u))) ++
        interR [.base .qF])
        = interL [.base .qF] ++ ([.star] ++ interR (.qS :: toSym v)) ++
            (interR [.qU] ++ interR (toSym v)) ++ topWord M input_w (delTail v) ++
            topWord M input_w (insTail u) ++ (interR [.qS] ++ interR (toSym u)) ++
            interR [.base .qF] := by simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym v) ++
            ([.star] ++ (interR [.qU] ++ interR (toSym v))) ++
            topWord M input_w (delTail v) ++ topWord M input_w (insTail u) ++
            (interR [.qS] ++ interR (toSym u)) ++ interR [.base .qF] := by
          rw [ha]; simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym v) ++
            (interL (.qU :: toSym v) ++ [.star] ++ topWord M input_w (delTail v)) ++
            topWord M input_w (insTail u) ++ (interR [.qS] ++ interR (toSym u)) ++
            interR [.base .qF] := by rw [hb]; simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym v) ++
            botWord M input_w (delTail v) ++
            (interL [.qU] ++ [.star] ++ topWord M input_w (insTail u)) ++
            (interR [.qS] ++ interR (toSym u)) ++ interR [.base .qF] := by
          rw [delTail_spec M input_w v]; simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym v) ++
            botWord M input_w (delTail v) ++ botWord M input_w (insTail u) ++
            interL (.qU :: toSym u) ++ ([.star] ++ (interR [.qS] ++ interR (toSym u))) ++
            interR [.base .qF] := by
          rw [insTail_spec M input_w u]; simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym v) ++
            botWord M input_w (delTail v) ++ botWord M input_w (insTail u) ++
            interL (.qU :: toSym u) ++ interL (.qS :: toSym u) ++
            ([.star] ++ interR [.base .qF]) := by rw [hc]; simp [List.append_assoc]
    _ = _ := by rw [hd]; simp [interL_cons, interL_nil, List.append_assoc]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma insTailSE_spec (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (cfg : List (BaseSym Γ Λ)) :
    interL [.dollar] ++ [.star] ++ interL [.hat, .qU] ++ [.star] ++
        topWord M input_w (insTailSE cfg) =
      botWord M input_w (insTailSE cfg) ++
        interL [.dollar] ++ [.star] ++ interL ([.hat, .qU] ++ toSym cfg) ++ [.star] := by
  induction cfg with
  | nil =>
    simp [insTailSE, topWord_nil, botWord_nil, toSym_nil, List.append_assoc]
  | cons b bs ih =>
    simp only [insTailSE, topWord_append, botWord_append, topWord_cons, botWord_cons,
      topWord_map_cBase, botWord_map_cBase, tilePair]
    calc
      interL [.dollar] ++ [.star] ++ interL [.hat, .qU] ++ [.star] ++
        (topWord M input_w (insTailSE bs) ++
          ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
            (interR [.qU, .base b] ++ interR (toSym bs))))
          = (interL [.dollar] ++ [.star] ++ interL [.hat, .qU] ++ [.star] ++
              topWord M input_w (insTailSE bs)) ++
            ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
              (interR [.qU, .base b] ++ interR (toSym bs))) := by simp [List.append_assoc]
      _ = (botWord M input_w (insTailSE bs) ++ interL [.dollar] ++ [.star] ++
              interL ([.hat, .qU] ++ toSym bs) ++ [.star]) ++
            ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
              (interR [.qU, .base b] ++ interR (toSym bs))) := by rw [ih]
      _ = botWord M input_w (insTailSE bs) ++
            (interL [.dollar] ++ [.star] ++ interL [.hat]) ++
            (interL [.qU] ++ interL (toSym bs)) ++
            ([.star] ++ interR [.dollar]) ++
            ([.star] ++ interR ([.hat, .qU, .base b] ++ toSym bs)) := by
          simp [interL_cons, interL_nil, interR_cons, interR_nil, List.append_assoc]
      _ = botWord M input_w (insTailSE bs) ++
            (interL [.dollar] ++ [.star] ++ interL [.hat]) ++
            (interL [.qU] ++ interL (toSym bs)) ++
            interL [.dollar] ++ [.star] ++
            interL ([.hat, .qU] ++ toSym (b :: bs)) ++ [.star] := by
          rw [star_append_interR, star_append_interR]
          simp [toSym_cons, List.append_assoc]
      _ = _ := by simp [List.append_assoc]

private lemma isFreeLoop_bypassSE (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w ([.gSe] ++ bypassSE (initCfg input_w) ++ [.hSe]) := by
  let cfg : List (BaseSym Γ Λ) := initCfg input_w
  unfold IsFreeLoop bypassSE
  simp only [topWord_append, botWord_append, topWord_cons, botWord_cons, topWord_nil, botWord_nil,
    topWord_map_cBase, botWord_map_cBase, tilePair, List.append_nil]
  have hpref :
      interL ([.base .qF] : List (Sym Γ Λ)) ++ [.star] ++
        ((interR [.qS, .base .qF, .dollar] ++ [.star] ++ interR [.hat]) ++
          (interR [.qU] ++ (interR [.base .qF] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
            (interR [.qU] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
              (interR [.dollar] ++ [.star] ++ interR [.hat, .qU]))))))) =
      interL ([.base .qF] : List (Sym Γ Λ)) ++
        (interL [.qS] ++ (interL [.base .qF] ++ ((interL [.dollar] ++ [.star] ++ interL [.hat]) ++
          (interL [.qU, .base .qF] ++ ((interL [.dollar] ++ [.star] ++ interL [.hat]) ++
            (interL [.qU, .dollar] ++ [.star] ++ interL [.hat])))))) ++
        (interL [.dollar] ++ [.star] ++ interL [.hat, .qU] ++ [.star]) := by
    simp [interL_cons, interL_nil, interR_cons, interR_nil]
  have hsuff :
      ([.star] ++ (interR [.qU, .dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg))) ++
        (interR [.qS] ++ (interR [.dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg))) ++
        interR [.base .qF] =
      (interL [.qU, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg)) ++
        (interL [.qS, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg)) ++
        interL [.base .qF] ++ [.star] := by
    have ha : [.star] ++ (interR [.qU, .dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg)) =
        interL [.qU, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg) ++ [.star] := by
      have h1 : interR [.hat] ++ interR (toSym cfg) = interR (.hat :: toSym cfg) := by
        simp [interR_cons, interR_nil]
      simp only [← List.append_assoc]
      calc
        [.star] ++ interR [.qU, .dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg)
            = ([.star] ++ interR [.qU, .dollar]) ++ ([.star] ++ (interR [.hat] ++ interR (toSym cfg))) := by
              simp [List.append_assoc]
        _ = interL [.qU, .dollar] ++ [.star] ++ ([.star] ++ interR (.hat :: toSym cfg)) := by
              rw [star_append_interR, h1]
        _ = _ := by rw [star_append_interR]; simp [List.append_assoc]
    have hb : [.star] ++ (interR [.qS] ++ (interR [.dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg))) =
        interL [.qS, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg) ++ [.star] := by
      have h1 : interR ([.qS] : List (Sym Γ Λ)) ++ interR [.dollar] = interR [.qS, .dollar] := by
        simp [interR_cons, interR_nil]
      have h2 : interR [.hat] ++ interR (toSym cfg) = interR (.hat :: toSym cfg) := by
        simp [interR_cons, interR_nil]
      calc
        [.star] ++ (interR [.qS] ++ (interR [.dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg)))
            = ([.star] ++ (interR [.qS] ++ interR [.dollar])) ++
                ([.star] ++ (interR [.hat] ++ interR (toSym cfg))) := by simp [List.append_assoc]
        _ = ([.star] ++ interR [.qS, .dollar]) ++ ([.star] ++ interR (.hat :: toSym cfg)) := by
              rw [h1, h2]
        _ = _ := by rw [star_append_interR, star_append_interR]; simp [List.append_assoc]
    rw [ha]
    calc
      interL [.qU, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg) ++ [.star] ++
        (interR [.qS] ++ (interR [.dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg))) ++
        interR [.base .qF]
          = interL [.qU, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg) ++
              ([.star] ++ (interR [.qS] ++ (interR [.dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg)))) ++
              interR [.base .qF] := by simp [List.append_assoc]
      _ = interL [.qU, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg) ++
              interL [.qS, .dollar] ++ [.star] ++ interL (.hat :: toSym cfg) ++
              ([.star] ++ interR [.base .qF]) := by rw [hb]; simp [List.append_assoc]
      _ = _ := by rw [star_append_interR]; simp [List.append_assoc]
  calc
    interL [.base .qF] ++ [.star] ++
      ((interR [.qS, .base .qF, .dollar] ++ [.star] ++ interR [.hat]) ++
        (interR [.qU] ++ (interR [.base .qF] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
          (interR [.qU] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
            ((interR [.dollar] ++ [.star] ++ interR [.hat, .qU]) ++
              topWord M input_w (insTailSE cfg) ++
              ((interR [.qU, .dollar] ++ [.star] ++ interR [.hat]) ++ interR (toSym cfg)) ++
              (interR [.qS] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++ interR (toSym cfg)))))))) ++
        interR [.base .qF]))
        = (interL [.base .qF] ++ [.star] ++
            ((interR [.qS, .base .qF, .dollar] ++ [.star] ++ interR [.hat]) ++
              (interR [.qU] ++ (interR [.base .qF] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
                (interR [.qU] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++
                  (interR [.dollar] ++ [.star] ++ interR [.hat, .qU])))))))) ++
          topWord M input_w (insTailSE cfg) ++
          ((interR [.qU, .dollar] ++ [.star] ++ interR [.hat]) ++ interR (toSym cfg)) ++
          (interR [.qS] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++ interR (toSym cfg))) ++
          interR [.base .qF] := by simp [List.append_assoc]
    _ = interL [.base .qF] ++
          (interL [.qS] ++ (interL [.base .qF] ++ ((interL [.dollar] ++ [.star] ++ interL [.hat]) ++
            (interL [.qU, .base .qF] ++ ((interL [.dollar] ++ [.star] ++ interL [.hat]) ++
              (interL [.qU, .dollar] ++ [.star] ++ interL [.hat])))))) ++
          (interL [.dollar] ++ [.star] ++ interL [.hat, .qU] ++ [.star] ++
            topWord M input_w (insTailSE cfg)) ++
          ((interR [.qU, .dollar] ++ [.star] ++ interR [.hat]) ++ interR (toSym cfg)) ++
          (interR [.qS] ++ ((interR [.dollar] ++ [.star] ++ interR [.hat]) ++ interR (toSym cfg))) ++
          interR [.base .qF] := by rw [hpref]; simp [List.append_assoc]
    _ = interL [.base .qF] ++
          (interL [.qS] ++ (interL [.base .qF] ++ ((interL [.dollar] ++ [.star] ++ interL [.hat]) ++
            (interL [.qU, .base .qF] ++ ((interL [.dollar] ++ [.star] ++ interL [.hat]) ++
              (interL [.qU, .dollar] ++ [.star] ++ interL [.hat])))))) ++
          botWord M input_w (insTailSE cfg) ++
          (interL [.dollar] ++ [.star] ++ interL ([.hat, .qU] ++ toSym cfg)) ++
          (([.star] ++ (interR [.qU, .dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg))) ++
            (interR [.qS] ++ (interR [.dollar] ++ [.star] ++ interR [.hat] ++ interR (toSym cfg))) ++
            interR [.base .qF]) := by rw [insTailSE_spec M input_w cfg]; simp [List.append_assoc]
    _ = _ := by
          rw [hsuff]
          simp [cfg, interL_cons, interL_nil, List.append_assoc]

/-! #### Elementary Free-Mode Top-Up Loops -/

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_nc (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (k : Fin (ncRules M).length) :
    IsFreeLoop M input_w [.gNc k, .cQs (.nc k), .tNc k, .hNc k] := by
  unfold IsFreeLoop
  simp only [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair, List.append_nil]
  have h1 : [.star] ++ interR (.qS :: toSym ((ncRules M).get k).2) =
      interL [.qS] ++ interL (toSym ((ncRules M).get k).2) ++ [.star] := by
    rw [star_append_interR]; simp [interL_cons, interL_nil]
  have h2 : [.star] ++ (interR [.qS] ++ interR (toSym ((ncRules M).get k).1)) =
      interL (.qS :: toSym ((ncRules M).get k).1) ++ [.star] := by
    have : interR [.qS] ++ interR (toSym ((ncRules M).get k).1) =
        interR (.qS :: toSym ((ncRules M).get k).1) := by simp [interR_cons, interR_nil]
    rw [this, star_append_interR]
  have h3 : ([.star] : List (Sym Γ Λ)) ++ interR [.base .qF] = interL [.base .qF] ++ [.star] :=
    star_append_interR [.base .qF]
  calc
    interL [.base .qF] ++ [.star] ++
      (interR (.qS :: toSym ((ncRules M).get k).2) ++
        (interR [.qS] ++ (interR (toSym ((ncRules M).get k).1) ++ interR [.base .qF])))
        = interL [.base .qF] ++ ([.star] ++ interR (.qS :: toSym ((ncRules M).get k).2)) ++
            (interR [.qS] ++ interR (toSym ((ncRules M).get k).1)) ++ interR [.base .qF] := by
          simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym ((ncRules M).get k).2) ++
          ([.star] ++ (interR [.qS] ++ interR (toSym ((ncRules M).get k).1))) ++
          interR [.base .qF] := by rw [h1]; simp [List.append_assoc]
    _ = interL [.base .qF] ++ interL [.qS] ++ interL (toSym ((ncRules M).get k).2) ++
          interL (.qS :: toSym ((ncRules M).get k).1) ++ ([.star] ++ interR [.base .qF]) := by
          rw [h2]; simp [List.append_assoc]
    _ = _ := by rw [h3]; simp [List.append_assoc]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_base (M : TM0.Machine Γ Λ) (input_w : List Γ) (b : BaseSym Γ Λ) :
    IsFreeLoop M input_w [.gBase b, .cQs (.base b), .cBase b, .hBase b] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_pad_base (M : TM0.Machine Γ Λ) (input_w : List Γ) (b : BaseSym Γ Λ) :
    IsFreeLoop M input_w [.gBase b, .hBase b] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_ds (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gDs, .cQs .ds, .cDs, .hDs] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_pad_ds (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gDs, .hDs] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_se (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gSe, .cQs .se, .tEnd, .tStart, .hSe] := by
  unfold IsFreeLoop
  simp only [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair, List.append_nil]
  have h1 : ([.star] : List (Sym Γ Λ)) ++ interR (.hat :: toSym (initCfg input_w)) =
      interL (.hat :: toSym (initCfg input_w)) ++ [.star] :=
    star_append_interR (.hat :: toSym (initCfg input_w))
  have h2 : ([.star] : List (Sym Γ Λ)) ++ interR [.base .qF] = interL [.base .qF] ++ [.star] :=
    star_append_interR [.base .qF]
  calc
    interL [.base .qF] ++ [.star] ++
      ((interR [.qS, .base .qF, .dollar] ++ [.star] ++ interR [.hat]) ++
        (interR [.qS] ++ (interR [.dollar] ++ ((.star :: interR (.hat :: toSym (initCfg input_w))) ++
          interR [.base .qF]))))
        = interL [.base .qF] ++ (interL [.qS] ++ ((interL [.base .qF, .dollar] ++ [.star]) ++
            (interL [.hat] ++ (interL [.qS, .dollar] ++ [.star])))) ++
          ([.star] ++ interR (.hat :: toSym (initCfg input_w))) ++ interR [.base .qF] := by
          simp [interL_cons, interL_nil, interR_cons, interR_nil]
    _ = interL [.base .qF] ++ (interL [.qS] ++ ((interL [.base .qF, .dollar] ++ [.star]) ++
            (interL [.hat] ++ (interL [.qS, .dollar] ++ [.star])))) ++
          interL (.hat :: toSym (initCfg input_w)) ++ ([.star] ++ interR [.base .qF]) := by
          rw [h1]; simp [List.append_assoc]
    _ = _ := by rw [h2]; simp [List.append_assoc]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_j (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gJ, .jR, .jL, .hJ] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_pad_j (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gJ, .hJ] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_u (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gU, .uIn, .uOut, .hU] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_pad_u (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.gU, .hU] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_del (M : TM0.Machine Γ Λ) (input_w : List Γ) (b : BaseSym Γ Λ) :
    IsFreeLoop M input_w [.gUDel b, .ins b, .del b, .hUDel b] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_pad_del (M : TM0.Machine Γ Λ) (input_w : List Γ) (b : BaseSym Γ Λ) :
    IsFreeLoop M input_w [.gUDel b, .hUDel b] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_top_qs (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (s : SlotId Γ Λ (ncRules M).length) :
    IsFreeLoop M input_w [.g0, .cQs s, .h0] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma isFreeLoop_pad_qs (M : TM0.Machine Γ Λ) (input_w : List Γ) :
    IsFreeLoop M input_w [.g0, .h0] := by
  unfold IsFreeLoop
  simp [topWord_cons, botWord_cons, topWord_nil, botWord_nil, tilePair,
    interL_cons, interL_nil, interR_cons, interR_nil]

/-! #### Exact tile-count lemmas for bypasses -/

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_delTail {n_nc : ℕ} (v : List (BaseSym Γ Λ)) (t : TileId Γ Λ n_nc) :
    (∀ b, t ≠ .del b) → (∀ b, t ≠ .cBase b) → (delTail v).count t = 0 := by
  intro hd hc
  induction v with
  | nil => simp [delTail]
  | cons b bs ih =>
    simp only [delTail, List.count_append, List.count_cons, ih, Nat.add_zero]
    have h1 : (TileId.del b == t) = false := beq_false_of_ne (fun h => hd b h.symm)
    have h2 : (bs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ n_nc)).count t = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_map.1 hm with ⟨x, _, hEq⟩
      exact hc x hEq.symm
    simp [h1, h2]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_del_delTail {n_nc : ℕ} (v : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (delTail (n_nc := n_nc) v).count (.del b) = v.count b := by
  induction v with
  | nil => simp [delTail]
  | cons x xs ih =>
    simp only [delTail, List.count_append, List.count_cons, ih]
    have h2 : (xs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ n_nc)).count (.del b) = 0 := by
      rw [List.count_eq_zero]
      intro hm; rcases List.mem_map.1 hm with ⟨_, _, hEq⟩; cases hEq
    rw [h2]
    by_cases h : x = b <;> simp [h, Nat.add_comm]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_insTail {n_nc : ℕ} (u : List (BaseSym Γ Λ)) (t : TileId Γ Λ n_nc) :
    (∀ b, t ≠ .ins b) → (∀ b, t ≠ .cBase b) → (insTail u).count t = 0 := by
  intro hi hc
  induction u with
  | nil => simp [insTail]
  | cons b bs ih =>
    simp only [insTail, List.count_append, List.count_cons, ih, Nat.zero_add]
    have h1 : (TileId.ins b == t) = false := beq_false_of_ne (fun h => hi b h.symm)
    have h2 : (bs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ n_nc)).count t = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_map.1 hm with ⟨x, _, hEq⟩
      exact hc x hEq.symm
    simp [h1, h2]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_ins_insTail {n_nc : ℕ} (u : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (insTail (n_nc := n_nc) u).count (.ins b) = u.count b := by
  induction u with
  | nil => simp [insTail]
  | cons x xs ih =>
    simp only [insTail, List.count_append, List.count_cons, ih]
    have h2 : (xs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ n_nc)).count (.ins b) = 0 := by
      rw [List.count_eq_zero]
      intro hm; rcases List.mem_map.1 hm with ⟨_, _, hEq⟩; cases hEq
    rw [h2]
    by_cases h : x = b <;> simp [h]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_insTailSE {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) (t : TileId Γ Λ n_nc) :
    t ≠ .cDs → (∀ b, t ≠ .ins b) → (∀ b, t ≠ .cBase b) → (insTailSE cfg).count t = 0 := by
  intro hds hi hc
  induction cfg with
  | nil => simp [insTailSE]
  | cons b bs ih =>
    simp only [insTailSE, List.count_append, List.count_cons, ih, Nat.zero_add]
    have h0 : ((TileId.cDs : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => hds h.symm)
    have h1 : (TileId.ins b == t) = false := beq_false_of_ne (fun h => hi b h.symm)
    have h2 : (bs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ n_nc)).count t = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_map.1 hm with ⟨x, _, hEq⟩
      exact hc x hEq.symm
    simp [h0, h1, h2]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_ins_insTailSE {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (insTailSE (n_nc := n_nc) cfg).count (.ins b) = cfg.count b := by
  induction cfg with
  | nil => simp [insTailSE]
  | cons x xs ih =>
    simp only [insTailSE, List.count_append, List.count_cons, ih]
    have h2 : (xs.map (TileId.cBase : BaseSym Γ Λ → TileId Γ Λ n_nc)).count (.ins b) = 0 := by
      rw [List.count_eq_zero]
      intro hm; rcases List.mem_map.1 hm with ⟨_, _, hEq⟩; cases hEq
    rw [h2]
    by_cases h : x = b <;> simp [h]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_map_cBase_ne {n_nc : ℕ} (xs : List (BaseSym Γ Λ)) (t : TileId Γ Λ n_nc)
    (ht : ∀ b, t ≠ .cBase b) :
    (xs.map TileId.cBase).count t = 0 := by
  rw [List.count_eq_zero]
  intro hm
  rcases List.mem_map.1 hm with ⟨x, _, hEq⟩
  exact ht x hEq.symm

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassUV_del {n_nc : ℕ} (u v : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (bypassUV (n_nc := n_nc) u v).count (.del b) = v.count b := by
  unfold bypassUV
  simp only [List.count_append, List.count_cons]
  rw [count_map_cBase_ne v (.del b) (fun _ h => by cases h),
      count_map_cBase_ne u (.del b) (fun _ h => by cases h),
      count_del_delTail,
      count_insTail u (.del b) (fun _ h => by cases h) (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassUV_ins {n_nc : ℕ} (u v : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (bypassUV (n_nc := n_nc) u v).count (.ins b) = u.count b := by
  unfold bypassUV
  simp only [List.count_append, List.count_cons]
  rw [count_map_cBase_ne v (.ins b) (fun _ h => by cases h),
      count_map_cBase_ne u (.ins b) (fun _ h => by cases h),
      count_delTail v (.ins b) (fun _ h => by cases h) (fun _ h => by cases h),
      count_ins_insTail]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassUV_uIn {n_nc : ℕ} (u v : List (BaseSym Γ Λ)) :
    (bypassUV (n_nc := n_nc) u v).count .uIn = 1 := by
  unfold bypassUV
  simp only [List.count_append, List.count_cons]
  rw [count_map_cBase_ne v .uIn (fun _ h => by cases h),
      count_map_cBase_ne u .uIn (fun _ h => by cases h),
      count_delTail v .uIn (fun _ h => by cases h) (fun _ h => by cases h),
      count_insTail u .uIn (fun _ h => by cases h) (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassUV_uOut {n_nc : ℕ} (u v : List (BaseSym Γ Λ)) :
    (bypassUV (n_nc := n_nc) u v).count .uOut = 1 := by
  unfold bypassUV
  simp only [List.count_append, List.count_cons]
  rw [count_map_cBase_ne v .uOut (fun _ h => by cases h),
      count_map_cBase_ne u .uOut (fun _ h => by cases h),
      count_delTail v .uOut (fun _ h => by cases h) (fun _ h => by cases h),
      count_insTail u .uOut (fun _ h => by cases h) (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassUV_other {n_nc : ℕ} (u v : List (BaseSym Γ Λ)) (t : TileId Γ Λ n_nc)
    (h1 : t ≠ .uIn) (h2 : t ≠ .uOut) (h3 : ∀ b, t ≠ .cBase b)
    (h4 : ∀ b, t ≠ .del b) (h5 : ∀ b, t ≠ .ins b) :
    (bypassUV (n_nc := n_nc) u v).count t = 0 := by
  unfold bypassUV
  simp only [List.count_append, List.count_cons]
  rw [count_map_cBase_ne v t h3, count_map_cBase_ne u t h3,
      count_delTail v t h4 h3, count_insTail u t h5 h3]
  have hu1 : ((TileId.uIn : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h1 h.symm)
  have hu2 : ((TileId.uOut : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h2 h.symm)
  simp [hu1, hu2]

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_del {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (bypassSE (n_nc := n_nc) cfg).count (.del b) = ([BaseSym.qF]).count b := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_insTailSE cfg (.del b) (by simp) (fun _ h => by cases h) (fun _ h => by cases h),
      count_map_cBase_ne cfg (.del b) (fun _ h => by cases h)]
  by_cases h : b = .qF
  · subst h; simp
  · have h' : (TileId.del BaseSym.qF : TileId Γ Λ n_nc) ≠ .del b := fun hEq =>
      h (TileId.del.inj hEq).symm
    have h'' : (BaseSym.qF : BaseSym Γ Λ) ≠ b := fun hEq => h hEq.symm
    simp [beq_false_of_ne h', beq_false_of_ne h'']

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_ins {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) (b : BaseSym Γ Λ) :
    (bypassSE (n_nc := n_nc) cfg).count (.ins b) = cfg.count b := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_ins_insTailSE, count_map_cBase_ne cfg (.ins b) (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_uIn {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) :
    (bypassSE (n_nc := n_nc) cfg).count .uIn = 1 := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_insTailSE cfg .uIn (by simp) (fun _ h => by cases h) (fun _ h => by cases h),
      count_map_cBase_ne cfg .uIn (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_uOut {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) :
    (bypassSE (n_nc := n_nc) cfg).count .uOut = 1 := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_insTailSE cfg .uOut (by simp) (fun _ h => by cases h) (fun _ h => by cases h),
      count_map_cBase_ne cfg .uOut (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_jR {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) :
    (bypassSE (n_nc := n_nc) cfg).count .jR = 1 := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_insTailSE cfg .jR (by simp) (fun _ h => by cases h) (fun _ h => by cases h),
      count_map_cBase_ne cfg .jR (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_jL {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) :
    (bypassSE (n_nc := n_nc) cfg).count .jL = 1 := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_insTailSE cfg .jL (by simp) (fun _ h => by cases h) (fun _ h => by cases h),
      count_map_cBase_ne cfg .jL (fun _ h => by cases h)]
  simp

omit [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ] in
private lemma count_bypassSE_other {n_nc : ℕ} (cfg : List (BaseSym Γ Λ)) (t : TileId Γ Λ n_nc)
    (h1 : t ≠ .uIn) (h2 : t ≠ .uOut) (h3 : t ≠ .jR) (h4 : t ≠ .jL) (h5 : t ≠ .cDs)
    (h6 : ∀ b, t ≠ .cBase b) (h7 : ∀ b, t ≠ .del b) (h8 : ∀ b, t ≠ .ins b) :
    (bypassSE (n_nc := n_nc) cfg).count t = 0 := by
  unfold bypassSE
  simp only [List.count_append, List.count_cons, List.count_nil]
  rw [count_insTailSE cfg t h5 h8 h6, count_map_cBase_ne cfg t h6]
  have e1 : ((TileId.uIn : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h1 h.symm)
  have e2 : ((TileId.uOut : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h2 h.symm)
  have e3 : ((TileId.jR : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h3 h.symm)
  have e4 : ((TileId.jL : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h4 h.symm)
  have e5 : ((TileId.cDs : TileId Γ Λ n_nc) == t) = false := beq_false_of_ne (fun h => h5 h.symm)
  have e6 : ((TileId.cBase BaseSym.qF : TileId Γ Λ n_nc) == t) = false :=
    beq_false_of_ne (fun h => h6 .qF h.symm)
  have e7 : ((TileId.del BaseSym.qF : TileId Γ Λ n_nc) == t) = false :=
    beq_false_of_ne (fun h => h7 .qF h.symm)
  simp [e1, e2, e3, e4, e5, e6, e7]

/-! #### Modular Phase-2 Top-Up Blocks and Exact Count Lemmas -/

private noncomputable def blk1 (M : TM0.Machine Γ Λ) (c_nc : Fin (ncRules M).length → ℕ) (K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (allNc M).flatMap (fun k =>
    (List.replicate (K - c_nc k) [.gNc k, .cQs (.nc k), .tNc k, .hNc k]).flatten)

private noncomputable def blk2 (M : TM0.Machine Γ Λ) (c_base : BaseSym Γ Λ → ℕ) (K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (allBase Γ Λ).flatMap (fun b =>
    (List.replicate (K - c_base b) [.gBase b, .cQs (.base b), .cBase b, .hBase b]).flatten ++
    (List.replicate (c_base b) [.gBase b, .hBase b]).flatten)

private noncomputable def blk3 (M : TM0.Machine Γ Λ) (c_ds K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (List.replicate (K - c_ds) [.gDs, .cQs .ds, .cDs, .hDs]).flatten ++
  (List.replicate c_ds [.gDs, .hDs]).flatten

private noncomputable def blk4 (M : TM0.Machine Γ Λ) (K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (List.replicate (K - 1) [.gSe, .cQs .se, .tEnd, .tStart, .hSe]).flatten

private noncomputable def blk5 (M : TM0.Machine Γ Λ) (K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (List.replicate (K - 1) [.gJ, .jR, .jL, .hJ]).flatten ++ [.gJ, .hJ]

private noncomputable def blk6 (M : TM0.Machine Γ Λ) (d_U K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (List.replicate (K - d_U) [.gU, .uIn, .uOut, .hU]).flatten ++
  (List.replicate d_U [.gU, .hU]).flatten

private noncomputable def blk7 (M : TM0.Machine Γ Λ) (d_del : BaseSym Γ Λ → ℕ) (K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (allBase Γ Λ).flatMap (fun b =>
    (List.replicate (K - d_del b) [.gUDel b, .ins b, .del b, .hUDel b]).flatten ++
    (List.replicate (d_del b) [.gUDel b, .hUDel b]).flatten)

private noncomputable def blk8 (M : TM0.Machine Γ Λ)
    (slotDef : SlotId Γ Λ (ncRules M).length → ℕ) (K : ℕ) :
    List (TileId Γ Λ (ncRules M).length) :=
  (allSlots M).flatMap (fun s => (List.replicate (slotDef s) [.g0, .cQs s, .h0]).flatten) ++
  (List.replicate (K - ((allSlots M).map slotDef).sum) [.g0, .h0]).flatten

private lemma count_blk1 (M : TM0.Machine Γ Λ) (c_nc : Fin (ncRules M).length → ℕ) (K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk1 M c_nc K).count t =
      match t with
      | .gNc k | .cQs (.nc k) | .tNc k | .hNc k => K - c_nc k
      | _ => 0 := by
  unfold blk1
  rw [count_flatMap_eq_sum]
  cases t with
  | gNc k | tNc k | hNc k =>
    rw [sum_map_eq_single (allNc M) (List.nodup_finRange _) _ k (List.mem_finRange k)]
    · rw [count_flatten_replicate]; simp
    · intro j _ hne
      rw [count_flatten_replicate, List.count_eq_zero.2 (by simp [hne.symm]), Nat.mul_zero]
  | cQs s =>
    cases s with
    | nc k =>
      rw [sum_map_eq_single (allNc M) (List.nodup_finRange _) _ k (List.mem_finRange k)]
      · rw [count_flatten_replicate]; simp
      · intro j _ hne
        rw [count_flatten_replicate, List.count_eq_zero.2 (by simp [hne.symm]), Nat.mul_zero]
    | base _ | ds | se =>
      apply sum_map_eq_zero; intro j _
      rw [count_flatten_replicate, List.count_eq_zero.2 (by simp), Nat.mul_zero]
  | _ =>
    apply sum_map_eq_zero; intro j _
    rw [count_flatten_replicate, List.count_eq_zero.2 (by simp), Nat.mul_zero]

private lemma count_blk2 (M : TM0.Machine Γ Λ) (c_base : BaseSym Γ Λ → ℕ) (K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk2 M c_base K).count t =
      match t with
      | .cBase b | .cQs (.base b) => K - c_base b
      | .gBase b | .hBase b => (K - c_base b) + c_base b
      | _ => 0 := by
  have hnodup : (allBase Γ Λ).Nodup := Finset.nodup_toList _
  have hmem : ∀ b : BaseSym Γ Λ, b ∈ allBase Γ Λ := fun b => by simp [allBase]
  unfold blk2
  rw [count_flatMap_eq_sum]
  cases t with
  | cBase b =>
    rw [sum_map_eq_single (allBase Γ Λ) hnodup _ b (hmem b)]
    · rw [List.count_append, count_flatten_replicate, count_flatten_replicate]; simp
    · intro x _ hne
      rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
          List.count_eq_zero.2 (by simp [hne.symm]),
          List.count_eq_zero.2 (by simp), Nat.mul_zero, Nat.mul_zero]
  | gBase b | hBase b =>
    rw [sum_map_eq_single (allBase Γ Λ) hnodup _ b (hmem b)]
    · rw [List.count_append, count_flatten_replicate, count_flatten_replicate]; simp
    · intro x _ hne
      rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
          List.count_eq_zero.2 (by simp [hne.symm]),
          List.count_eq_zero.2 (by simp [hne.symm]), Nat.mul_zero, Nat.mul_zero]
  | cQs s =>
    cases s with
    | base b =>
      rw [sum_map_eq_single (allBase Γ Λ) hnodup _ b (hmem b)]
      · rw [List.count_append, count_flatten_replicate, count_flatten_replicate]; simp
      · intro x _ hne
        rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
            List.count_eq_zero.2 (by simp [hne.symm]),
            List.count_eq_zero.2 (by simp), Nat.mul_zero, Nat.mul_zero]
    | nc _ | ds | se =>
      apply sum_map_eq_zero; intro x _
      rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
          List.count_eq_zero.2 (by simp), List.count_eq_zero.2 (by simp),
          Nat.mul_zero, Nat.mul_zero]
  | _ =>
    apply sum_map_eq_zero; intro x _
    rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
        List.count_eq_zero.2 (by simp), List.count_eq_zero.2 (by simp),
        Nat.mul_zero, Nat.mul_zero]

private lemma count_blk3 (M : TM0.Machine Γ Λ) (c_ds K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk3 M c_ds K).count t =
      match t with
      | .cDs | .cQs .ds => K - c_ds
      | .gDs | .hDs => (K - c_ds) + c_ds
      | _ => 0 := by
  unfold blk3
  rw [List.count_append, count_flatten_replicate, count_flatten_replicate]
  cases t with
  | cDs | gDs | hDs => simp
  | cQs s => cases s <;> simp
  | _ => simp

private lemma count_blk4 (M : TM0.Machine Γ Λ) (K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk4 M K).count t =
      match t with
      | .gSe | .cQs .se | .tEnd | .tStart | .hSe => K - 1
      | _ => 0 := by
  unfold blk4
  rw [count_flatten_replicate]
  cases t with
  | gSe | tEnd | tStart | hSe => simp
  | cQs s => cases s <;> simp
  | _ => simp

private lemma count_blk5 (M : TM0.Machine Γ Λ) (K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk5 M K).count t =
      match t with
      | .jR | .jL => K - 1
      | .gJ | .hJ => (K - 1) + 1
      | _ => 0 := by
  unfold blk5
  rw [List.count_append, count_flatten_replicate]
  cases t <;> simp

private lemma count_blk6 (M : TM0.Machine Γ Λ) (d_U K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk6 M d_U K).count t =
      match t with
      | .uIn | .uOut => K - d_U
      | .gU | .hU => (K - d_U) + d_U
      | _ => 0 := by
  unfold blk6
  rw [List.count_append, count_flatten_replicate, count_flatten_replicate]
  cases t <;> simp

private lemma count_blk7 (M : TM0.Machine Γ Λ) (d_del : BaseSym Γ Λ → ℕ) (K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk7 M d_del K).count t =
      match t with
      | .ins b | .del b => K - d_del b
      | .gUDel b | .hUDel b => (K - d_del b) + d_del b
      | _ => 0 := by
  have hnodup : (allBase Γ Λ).Nodup := Finset.nodup_toList _
  have hmem : ∀ b : BaseSym Γ Λ, b ∈ allBase Γ Λ := fun b => by simp [allBase]
  unfold blk7
  rw [count_flatMap_eq_sum]
  cases t with
  | ins b | del b =>
    rw [sum_map_eq_single (allBase Γ Λ) hnodup _ b (hmem b)]
    · rw [List.count_append, count_flatten_replicate, count_flatten_replicate]; simp
    · intro x _ hne
      rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
          List.count_eq_zero.2 (by simp [hne.symm]),
          List.count_eq_zero.2 (by simp), Nat.mul_zero, Nat.mul_zero]
  | gUDel b | hUDel b =>
    rw [sum_map_eq_single (allBase Γ Λ) hnodup _ b (hmem b)]
    · rw [List.count_append, count_flatten_replicate, count_flatten_replicate]; simp
    · intro x _ hne
      rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
          List.count_eq_zero.2 (by simp [hne.symm]),
          List.count_eq_zero.2 (by simp [hne.symm]), Nat.mul_zero, Nat.mul_zero]
  | _ =>
    apply sum_map_eq_zero; intro x _
    rw [List.count_append, count_flatten_replicate, count_flatten_replicate,
        List.count_eq_zero.2 (by simp), List.count_eq_zero.2 (by simp),
        Nat.mul_zero, Nat.mul_zero]

private lemma count_blk8 (M : TM0.Machine Γ Λ)
    (slotDef : SlotId Γ Λ (ncRules M).length → ℕ) (K : ℕ)
    (t : TileId Γ Λ (ncRules M).length) :
    (blk8 M slotDef K).count t =
      match t with
      | .cQs s => slotDef s
      | .g0 | .h0 => ((allSlots M).map slotDef).sum + (K - ((allSlots M).map slotDef).sum)
      | _ => 0 := by
  have hnodup : (allSlots M).Nodup := Finset.nodup_toList _
  have hmem : ∀ s : SlotId Γ Λ (ncRules M).length, s ∈ allSlots M := fun s => by simp [allSlots]
  unfold blk8
  rw [List.count_append, count_flatMap_eq_sum, count_flatten_replicate]
  cases t with
  | cQs s =>
    rw [sum_map_eq_single (allSlots M) hnodup _ s (hmem s)]
    · rw [count_flatten_replicate]; simp
    · intro s' _ hne
      rw [count_flatten_replicate, List.count_eq_zero.2 (by simp [hne.symm]), Nat.mul_zero]
  | g0 =>
    have hm : ((allSlots M).map (fun s =>
        ((List.replicate (slotDef s) [TileId.g0, .cQs s, .h0]).flatten).count .g0)).sum =
        ((allSlots M).map slotDef).sum := by
      congr 1; apply List.map_congr_left; intro s _
      rw [count_flatten_replicate]; simp
    rw [hm]; simp
  | h0 =>
    have hm : ((allSlots M).map (fun s =>
        ((List.replicate (slotDef s) [TileId.g0, .cQs s, .h0]).flatten).count .h0)).sum =
        ((allSlots M).map slotDef).sum := by
      congr 1; apply List.map_congr_left; intro s _
      rw [count_flatten_replicate]; simp
    rw [hm]; simp
  | _ =>
    refine Nat.add_eq_zero_iff.2 ⟨?_, ?_⟩
    · apply sum_map_eq_zero; intro s _
      rw [count_flatten_replicate, List.count_eq_zero.2 (by simp), Nat.mul_zero]
    · simp

/-! #### Main Completeness Theorem -/

private theorem completeness (M : TM0.Machine Γ Λ) (input_w : List Γ)
    (hhalt : (TM0.eval M input_w).Dom) :
    HasBalancedIdMatch M input_w := by
  unfold TM0.eval at hhalt
  change (StateTransition.eval (TM0.step M) (TM0.init input_w)).Dom at hhalt
  rw [Part.dom_iff_mem] at hhalt
  rcases hhalt with ⟨c_halt, hc_halt⟩
  obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.1 hc_halt
  obtain ⟨c_h, hc_h_eq, seg_run, hseg_run⟩ := tm_reaches_pureDeriv M input_w hreach
  subst hc_h_eq
  obtain ⟨seg_clean, hseg_clean⟩ := halt_cleanup_pureDeriv M input_w c_h hnone
  let seg_real := seg_run ++ seg_clean
  have hreal : IsPureDeriv M input_w seg_real (initCfg input_w) [.qF] :=
    isPureDeriv_trans M input_w hseg_run hseg_clean
  let real_body : List (TileId Γ Λ (ncRules M).length) := .tStart :: seg_real
  have hseg_zero : ∀ t : TileId Γ Λ (ncRules M).length,
      (∀ k, t ≠ .tNc k) → (∀ b, t ≠ .cBase b) → seg_real.count t = 0 := by
    intro t hnc hcb
    rw [List.count_eq_zero]
    intro hm
    rcases hreal.2.1 t hm with ⟨k, rfl⟩ | ⟨b, rfl⟩
    · exact hnc k rfl
    · exact hcb b rfl
  let c_nc : Fin (ncRules M).length → ℕ := fun k => seg_real.count (.tNc k)
  let bp_nc : List (TileId Γ Λ (ncRules M).length) :=
    (allNc M).flatMap (fun k =>
      (List.replicate (c_nc k)
        ([.gNc k] ++ bypassUV ((ncRules M).get k).1 ((ncRules M).get k).2 ++ [.hNc k])).flatten)
  let bp_se : List (TileId Γ Λ (ncRules M).length) :=
    [.gSe] ++ bypassSE (initCfg input_w) ++ [.hSe]
  let phase1 : List (TileId Γ Λ (ncRules M).length) := bp_nc ++ bp_se
  have hloop_phase1 : IsFreeLoop M input_w phase1 := by
    apply isFreeLoop_append
    · apply isFreeLoop_flatMap
      intro k _
      exact isFreeLoop_flatten_replicate M input_w (c_nc k) (isFreeLoop_bypassUV M input_w k)
    · exact isFreeLoop_bypassSE M input_w
  have hbp_nc_gNc : ∀ k : Fin (ncRules M).length, bp_nc.count (.gNc k) = c_nc k := by
    intro k
    rw [count_flatMap_eq_sum]
    rw [sum_map_eq_single (allNc M) (List.nodup_finRange _) _ k (List.mem_finRange k)]
    · rw [count_flatten_replicate]
      simp only [List.count_append, List.count_cons, List.count_nil]
      rw [count_bypassUV_other _ _ (.gNc k) (by simp) (by simp) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h)]
      simp
    · intro j _ hne
      rw [count_flatten_replicate]
      simp only [List.count_append]
      rw [count_bypassUV_other _ _ (.gNc k) (by simp) (by simp) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          List.count_eq_zero.2 (by simp [hne.symm]),
          List.count_eq_zero.2 (by simp)]
      simp
  have hbp_nc_hNc : ∀ k : Fin (ncRules M).length, bp_nc.count (.hNc k) = c_nc k := by
    intro k
    rw [count_flatMap_eq_sum]
    rw [sum_map_eq_single (allNc M) (List.nodup_finRange _) _ k (List.mem_finRange k)]
    · rw [count_flatten_replicate]
      simp only [List.count_append, List.count_cons, List.count_nil]
      rw [count_bypassUV_other _ _ (.hNc k) (by simp) (by simp) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h)]
      simp
    · intro j _ hne
      rw [count_flatten_replicate]
      simp only [List.count_append]
      rw [count_bypassUV_other _ _ (.hNc k) (by simp) (by simp) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          List.count_eq_zero.2 (by simp),
          List.count_eq_zero.2 (by simp [hne.symm])]
      simp
  have hbp_nc_other : ∀ t : TileId Γ Λ (ncRules M).length,
      (∀ k, t ≠ .gNc k) → (∀ k, t ≠ .hNc k) → t ≠ .uIn → t ≠ .uOut →
      (∀ b, t ≠ .cBase b) → (∀ b, t ≠ .del b) → (∀ b, t ≠ .ins b) →
      bp_nc.count t = 0 := by
    intro t hg hh hu1 hu2 hc hd hi
    rw [count_flatMap_eq_sum]
    apply sum_map_eq_zero
    intro j _
    rw [count_flatten_replicate]
    simp only [List.count_append]
    rw [count_bypassUV_other _ _ t hu1 hu2 hc hd hi,
        List.count_eq_zero.2 (by simp [hg j]),
        List.count_eq_zero.2 (by simp [hh j])]
    simp
  have hphase1_del_eq_ins : ∀ b : BaseSym Γ Λ,
      phase1.count (.del b) = phase1.count (.ins b) := by
    intro b
    have hdel : phase1.count (.del b) =
        ([BaseSym.qF]).count b +
          ((allNc M).map (fun k => c_nc k * ((ncRules M).get k).2.count b)).sum := by
      simp only [phase1, List.count_append]
      have h1 : bp_nc.count (.del b) =
          ((allNc M).map (fun k => c_nc k * ((ncRules M).get k).2.count b)).sum := by
        rw [count_flatMap_eq_sum]
        congr 1; apply List.map_congr_left; intro k _
        rw [count_flatten_replicate]
        simp [List.count_append, count_bypassUV_del]
      have h2 : bp_se.count (.del b) = ([BaseSym.qF]).count b := by
        simp [bp_se, List.count_append, count_bypassSE_del]
      rw [h1, h2, Nat.add_comm]
    have hins : phase1.count (.ins b) =
        (initCfg input_w).count b +
          ((allNc M).map (fun k => c_nc k * ((ncRules M).get k).1.count b)).sum := by
      simp only [phase1, List.count_append]
      have h1 : bp_nc.count (.ins b) =
          ((allNc M).map (fun k => c_nc k * ((ncRules M).get k).1.count b)).sum := by
        rw [count_flatMap_eq_sum]
        congr 1; apply List.map_congr_left; intro k _
        rw [count_flatten_replicate]
        simp [List.count_append, count_bypassUV_ins]
      have h2 : bp_se.count (.ins b) = (initCfg input_w).count b := by
        simp [bp_se, List.count_append, count_bypassSE_ins]
      rw [h1, h2, Nat.add_comm]
    rw [hdel, hins]
    exact hreal.2.2 b
  have hphase1_uIn_eq_uOut : phase1.count .uIn = phase1.count .uOut := by
    simp only [phase1, List.count_append]
    have h1 : bp_nc.count .uIn = bp_nc.count .uOut := by
      rw [count_flatMap_eq_sum, count_flatMap_eq_sum]
      congr 1; apply List.map_congr_left; intro k _
      rw [count_flatten_replicate, count_flatten_replicate]
      simp [List.count_append, count_bypassUV_uIn, count_bypassUV_uOut]
    have h2 : bp_se.count .uIn = 1 := by simp [bp_se, List.count_append, count_bypassSE_uIn]
    have h3 : bp_se.count .uOut = 1 := by simp [bp_se, List.count_append, count_bypassSE_uOut]
    rw [h1, h2, h3]
  let so_far : List (TileId Γ Λ (ncRules M).length) := real_body ++ phase1 ++ [.tEnd]
  let c_base : BaseSym Γ Λ → ℕ := fun b => so_far.count (.cBase b)
  let c_ds : ℕ := so_far.count .cDs
  let d_U : ℕ := phase1.count .uIn
  let d_del : BaseSym Γ Λ → ℕ := fun b => phase1.count (.del b)
  let slotDeficit : SlotId Γ Λ (ncRules M).length → ℕ
    | .nc k => c_nc k
    | .base b => c_base b
    | .ds => c_ds
    | .se => 1
  let sum_def : ℕ := ((allSlots M).map slotDeficit).sum
  let K : ℕ := max (Finset.univ.sup (fun t : TileId Γ Λ (ncRules M).length => so_far.count t)) sum_def + 1
  have hK_pos : 0 < K := by omega
  have hK_ge_so_far : ∀ t : TileId Γ Λ (ncRules M).length, so_far.count t ≤ K := by
    intro t
    have h1 : so_far.count t ≤ Finset.univ.sup (fun t : TileId Γ Λ (ncRules M).length => so_far.count t) :=
      Finset.le_sup (f := fun t => so_far.count t) (Finset.mem_univ t)
    omega
  have hK_ge_sum : sum_def ≤ K := by omega
  have hK_ge_1 : 1 ≤ K := by omega
  have hK_ge_nc : ∀ k, c_nc k ≤ K := by
    intro k
    have hle := hK_ge_so_far (.tNc k)
    have : c_nc k ≤ so_far.count (.tNc k) := by
      simp [so_far, real_body, c_nc, List.count_append]
    omega
  have hK_ge_base : ∀ b, c_base b ≤ K := fun b => hK_ge_so_far (.cBase b)
  have hK_ge_ds : c_ds ≤ K := hK_ge_so_far .cDs
  have hK_ge_U : d_U ≤ K := by
    have hle := hK_ge_so_far .uIn
    have : d_U ≤ so_far.count .uIn := by simp [so_far, d_U, List.count_append]
    omega
  have hK_ge_del : ∀ b, d_del b ≤ K := by
    intro b
    have hle := hK_ge_so_far (.del b)
    have : d_del b ≤ so_far.count (.del b) := by simp [so_far, d_del, List.count_append]
    omega
  let phase2 : List (TileId Γ Λ (ncRules M).length) :=
    blk1 M c_nc K ++ blk2 M c_base K ++ blk3 M c_ds K ++ blk4 M K ++
    blk5 M K ++ blk6 M d_U K ++ blk7 M d_del K ++ blk8 M slotDeficit K
  let free_seq := phase1 ++ phase2
  let full_w := real_body ++ free_seq ++ [.tEnd]
  have hloop_phase2 : IsFreeLoop M input_w phase2 := by
    repeat apply isFreeLoop_append
    · exact isFreeLoop_flatMap M input_w (allNc M) _ (fun k _ =>
        isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_nc M input_w k))
    · exact isFreeLoop_flatMap M input_w (allBase Γ Λ) _ (fun b _ =>
        isFreeLoop_append M input_w
          (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_base M input_w b))
          (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_pad_base M input_w b)))
    · exact isFreeLoop_append M input_w
        (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_ds M input_w))
        (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_pad_ds M input_w))
    · exact isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_se M input_w)
    · exact isFreeLoop_append M input_w
        (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_j M input_w))
        (isFreeLoop_pad_j M input_w)
    · exact isFreeLoop_append M input_w
        (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_u M input_w))
        (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_pad_u M input_w))
    · exact isFreeLoop_flatMap M input_w (allBase Γ Λ) _ (fun b _ =>
        isFreeLoop_append M input_w
          (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_del M input_w b))
          (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_pad_del M input_w b)))
    · exact isFreeLoop_append M input_w
        (isFreeLoop_flatMap M input_w (allSlots M) _ (fun s _ =>
          isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_top_qs M input_w s)))
        (isFreeLoop_flatten_replicate M input_w _ (isFreeLoop_pad_qs M input_w))
  have hloop_free : IsFreeLoop M input_w free_seq :=
    isFreeLoop_append M input_w hloop_phase1 hloop_phase2
  have hfull_ne : full_w ≠ [] := by simp [full_w, real_body]
  have hfull_match : topWord M input_w full_w = botWord M input_w full_w := by
    have hrb : topWord M input_w real_body =
        botWord M input_w real_body ++ interL [.base .qF] ++ [.star] := by
      simp only [real_body, topWord_cons, botWord_cons, tilePair]
      have hstart : (.star :: interR (.hat :: toSym (initCfg (Λ := Λ) input_w))) =
          interL [.hat] ++ interL (toSym (initCfg (Λ := Λ) input_w)) ++ [.star] := by
        rw [star_cons_interR]; simp [interL_cons, interL_nil]
      rw [hstart]
      calc
        interL [.hat] ++ interL (toSym (initCfg input_w)) ++ [.star] ++ topWord M input_w seg_real
            = interL [.hat] ++ (interL (toSym (initCfg input_w)) ++ [.star] ++ topWord M input_w seg_real) := by
              simp [List.append_assoc]
        _ = interL [.hat] ++ (botWord M input_w seg_real ++ interL (toSym [.qF]) ++ [.star]) := by
              rw [hreal.1]
        _ = _ := by simp [toSym_cons, toSym_nil, List.append_assoc]
    simp only [full_w, topWord_append, botWord_append, topWord_cons, botWord_cons,
      topWord_nil, botWord_nil, tilePair, List.append_nil]
    calc
      topWord M input_w real_body ++ topWord M input_w free_seq ++ interR [.dollar]
          = (botWord M input_w real_body ++ interL [.base .qF] ++ [.star]) ++
              topWord M input_w free_seq ++ interR [.dollar] := by rw [hrb]
      _ = botWord M input_w real_body ++
              (interL [.base .qF] ++ [.star] ++ topWord M input_w free_seq) ++
              interR [.dollar] := by simp [List.append_assoc]
      _ = botWord M input_w real_body ++
              (botWord M input_w free_seq ++ interL [.base .qF] ++ [.star]) ++
              interR [.dollar] := by rw [hloop_free]
      _ = botWord M input_w real_body ++ botWord M input_w free_seq ++
              interL [.base .qF] ++ ([.star] ++ interR [.dollar]) := by simp [List.append_assoc]
      _ = _ := by
            rw [star_append_interR]
            simp [interL_cons, interL_nil, List.append_assoc]
  have hfull_cnt : ∀ t, full_w.count t = so_far.count t +
      ((blk1 M c_nc K).count t + (blk2 M c_base K).count t + (blk3 M c_ds K).count t +
       (blk4 M K).count t + (blk5 M K).count t + (blk6 M d_U K).count t +
       (blk7 M d_del K).count t + (blk8 M slotDeficit K).count t) := by
    intro t
    simp only [full_w, so_far, free_seq, phase2, List.count_append]
    omega
  have hsf_zero_other : ∀ t : TileId Γ Λ (ncRules M).length,
      t ≠ .tStart → t ≠ .tEnd → t ≠ .gSe → t ≠ .hSe →
      (∀ k, t ≠ .tNc k) → (∀ k, t ≠ .gNc k) → (∀ k, t ≠ .hNc k) →
      t ≠ .uIn → t ≠ .uOut → t ≠ .jR → t ≠ .jL → t ≠ .cDs →
      (∀ b, t ≠ .cBase b) → (∀ b, t ≠ .del b) → (∀ b, t ≠ .ins b) →
      so_far.count t = 0 := by
    intro t hts hte hgs hhs htnc hgnc hhnc hui huo hjr hjl hcds hcb hdel hins
    simp only [so_far, real_body, phase1, bp_se, List.count_append]
    have hcons : (TileId.tStart :: seg_real).count t =
        ([TileId.tStart] : List (TileId Γ Λ (ncRules M).length)).count t + seg_real.count t := by
      rw [← List.count_append]; rfl
    rw [hcons, hseg_zero t htnc hcb, hbp_nc_other t hgnc hhnc hui huo hcb hdel hins,
        count_bypassSE_other _ t hui huo hjr hjl hcds hcb hdel hins,
        List.count_eq_zero.2 (by simp [hts]),
        List.count_eq_zero.2 (by simp [hgs]),
        List.count_eq_zero.2 (by simp [hhs]),
        List.count_eq_zero.2 (by simp [hte])]
  refine ⟨full_w, hfull_ne, ⟨K, hK_pos, ?_⟩, hfull_match⟩
  intro t
  rw [hfull_cnt t, count_blk1, count_blk2, count_blk3, count_blk4, count_blk5, count_blk6,
      count_blk7, count_blk8]
  cases t with
  | tStart =>
    dsimp only
    have hsf : so_far.count .tStart = 1 := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .tStart (by simp) (by simp),
          hbp_nc_other .tStart (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_other _ .tStart (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp
    rw [hsf]; omega
  | tEnd =>
    dsimp only
    have hsf : so_far.count .tEnd = 1 := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .tEnd (by simp) (by simp),
          hbp_nc_other .tEnd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_other _ .tEnd (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp
    rw [hsf]; omega
  | tNc k =>
    dsimp only
    have hsf : so_far.count (.tNc k) = c_nc k := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hbp_nc_other (.tNc k) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_other _ (.tNc k) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp [c_nc]
    have := hK_ge_nc k; rw [hsf]; omega
  | gNc k =>
    dsimp only
    have hsf : so_far.count (.gNc k) = c_nc k := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero (.gNc k) (by simp) (by simp), hbp_nc_gNc k,
          count_bypassSE_other _ (.gNc k) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp
    have := hK_ge_nc k; rw [hsf]; omega
  | hNc k =>
    dsimp only
    have hsf : so_far.count (.hNc k) = c_nc k := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero (.hNc k) (by simp) (by simp), hbp_nc_hNc k,
          count_bypassSE_other _ (.hNc k) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp
    have := hK_ge_nc k; rw [hsf]; omega
  | cBase b =>
    dsimp only
    have := hK_ge_base b
    change c_base b + (0 + (K - c_base b) + 0 + 0 + 0 + 0 + 0 + 0) = K
    omega
  | gBase b =>
    dsimp only
    have hsf := hsf_zero_other (.gBase b) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have := hK_ge_base b; rw [hsf]; omega
  | hBase b =>
    dsimp only
    have hsf := hsf_zero_other (.hBase b) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have := hK_ge_base b; rw [hsf]; omega
  | cDs =>
    dsimp only
    change c_ds + (0 + 0 + (K - c_ds) + 0 + 0 + 0 + 0 + 0) = K
    omega
  | gDs =>
    dsimp only
    have hsf := hsf_zero_other .gDs (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; omega
  | hDs =>
    dsimp only
    have hsf := hsf_zero_other .hDs (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; omega
  | gSe =>
    dsimp only
    have hsf : so_far.count .gSe = 1 := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .gSe (by simp) (by simp),
          hbp_nc_other .gSe (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_other _ .gSe (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp
    rw [hsf]; omega
  | hSe =>
    dsimp only
    have hsf : so_far.count .hSe = 1 := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .hSe (by simp) (by simp),
          hbp_nc_other .hSe (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_other _ .hSe (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp)]
      simp
    rw [hsf]; omega
  | jR =>
    dsimp only
    have hsf : so_far.count .jR = 1 := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .jR (by simp) (by simp),
          hbp_nc_other .jR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_jR]
      simp
    rw [hsf]; omega
  | jL =>
    dsimp only
    have hsf : so_far.count .jL = 1 := by
      simp only [so_far, real_body, phase1, bp_se, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .jL (by simp) (by simp),
          hbp_nc_other .jL (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          count_bypassSE_jL]
      simp
    rw [hsf]; omega
  | gJ =>
    dsimp only
    have hsf := hsf_zero_other .gJ (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; omega
  | hJ =>
    dsimp only
    have hsf := hsf_zero_other .hJ (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; omega
  | uIn =>
    dsimp only
    have hsf : so_far.count .uIn = d_U := by
      simp only [so_far, real_body, d_U, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .uIn (by simp) (by simp)]
      simp
    rw [hsf]; omega
  | uOut =>
    dsimp only
    have hsf : so_far.count .uOut = d_U := by
      simp only [so_far, real_body, d_U, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero .uOut (by simp) (by simp), hphase1_uIn_eq_uOut]
      simp
    rw [hsf]; omega
  | gU =>
    dsimp only
    have hsf := hsf_zero_other .gU (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; omega
  | hU =>
    dsimp only
    have hsf := hsf_zero_other .hU (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; omega
  | del b =>
    dsimp only
    have hsf : so_far.count (.del b) = d_del b := by
      simp only [so_far, real_body, d_del, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero (.del b) (by simp) (by simp)]
      simp
    have := hK_ge_del b; rw [hsf]; omega
  | ins b =>
    dsimp only
    have hsf : so_far.count (.ins b) = d_del b := by
      simp only [so_far, real_body, d_del, List.count_append, List.count_cons, List.count_nil]
      rw [hseg_zero (.ins b) (by simp) (by simp), hphase1_del_eq_ins b]
      simp
    have := hK_ge_del b; rw [hsf]; omega
  | gUDel b =>
    dsimp only
    have hsf := hsf_zero_other (.gUDel b) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have := hK_ge_del b; rw [hsf]; omega
  | hUDel b =>
    dsimp only
    have hsf := hsf_zero_other (.hUDel b) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have := hK_ge_del b; rw [hsf]; omega
  | cQs s =>
    dsimp only
    have hsf := hsf_zero_other (.cQs s) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]
    cases s with
    | nc k => dsimp only [slotDeficit]; have := hK_ge_nc k; omega
    | base b => dsimp only [slotDeficit]; have := hK_ge_base b; omega
    | ds => dsimp only [slotDeficit]; omega
    | se => dsimp only [slotDeficit]; omega
  | g0 =>
    dsimp only
    have hsf := hsf_zero_other .g0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; change 0 + (0 + 0 + 0 + 0 + 0 + 0 + 0 + (sum_def + (K - sum_def))) = K; omega
  | h0 =>
    dsimp only
    have hsf := hsf_zero_other .h0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hsf]; change 0 + (0 + 0 + 0 + 0 + 0 + 0 + 0 + (sum_def + (K - sum_def))) = K; omega

omit [DecidableEq Γ] [DecidableEq Λ] in
private lemma tilePair_indep_of_ne (M : TM0.Machine Γ Λ) {t : TileId Γ Λ (ncRules M).length}
    (h1 : t ≠ .tStart) (h2 : t ≠ .hSe) (w₁ w₂ : List Γ) :
    tilePair M w₁ t = tilePair M w₂ t := by
  cases t <;> first | exact (h1 rfl).elim | exact (h2 rfl).elim | rfl

end PCPConstruction

/-! ### Section 5: Computability of the Reduction and Final Theorem -/

private lemma computable_buildEncodedTiles {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
    (q : ℕ) (hq : 2 ≤ q) (M : TM0.Machine UnivΓ Λ) :
    Computable (fun n : ℕ => buildEncodedTiles q hq M (encTM n)) := by
  unfold buildEncodedTiles
  apply computable_map_const_list
  intro t _
  have hbits : Primrec (fun n : ℕ => (natBits n).reverse) :=
    Primrec.list_reverse.comp primrec_natBits
  let bitToCell : Bool → UnivΓ :=
    fun b => univCell false (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)
  have hinitCfg : ∀ n : ℕ,
      initCfg (Λ := Λ) (encTM n) =
        [.hash, .flag0, .state (default : Λ), .tape (univCell true PartrecToTM2.Γ'.cons)] ++
        (natBits n).reverse.map (fun b => BaseSym.tape (bitToCell b)) ++
        [.hash] := by
    intro n
    rw [encTM_eq n]
    simp [initCfg, bitToCell, List.map_map, Function.comp_def]
  by_cases h1 : t = .tStart
  · subst h1
    let wPref : List (Fin q) :=
      encWord (Γ := UnivΓ) (Λ := Λ) q hq
        (.star :: interR [.hat, .base .hash, .base .flag0, .base (.state (default : Λ)),
          .base (.tape (univCell true PartrecToTM2.Γ'.cons))])
    let wSuff : List (Fin q) := encWord (Γ := UnivΓ) (Λ := Λ) q hq (interR [.base .hash])
    let wBit0 : List (Fin q) :=
      encWord (Γ := UnivΓ) (Λ := Λ) q hq (interR [.base (.tape (bitToCell false))])
    let wBit1 : List (Fin q) :=
      encWord (Γ := UnivΓ) (Λ := Λ) q hq (interR [.base (.tape (bitToCell true))])
    let wBot : List (Fin q) := encWord (Γ := UnivΓ) (Λ := Λ) q hq (interL [.hat])
    have hmid : Primrec (fun n : ℕ =>
        (natBits n).reverse.flatMap (fun b => if b then wBit1 else wBit0)) :=
      Primrec.list_flatMap hbits
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
          (Primrec.const wBit1) (Primrec.const wBit0))
    have htop : Primrec (fun n : ℕ =>
        wPref ++ (natBits n).reverse.flatMap (fun b => if b then wBit1 else wBit0) ++ wSuff) :=
      Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const wPref) hmid) (Primrec.const wSuff)
    have hpair : Primrec (fun n : ℕ =>
        (wPref ++ (natBits n).reverse.flatMap (fun b => if b then wBit1 else wBit0) ++ wSuff, wBot)) :=
      Primrec.pair htop (Primrec.const wBot)
    refine hpair.to_comp.of_eq fun n => ?_
    ext1
    · dsimp only [tilePair]
      rw [hinitCfg n]
      have hmid_eq : ∀ bs : List Bool,
          encWord (Γ := UnivΓ) (Λ := Λ) q hq
            (interR (toSym (bs.map (fun b => BaseSym.tape (bitToCell b))))) =
          bs.flatMap (fun b => if b then wBit1 else wBit0) := by
        intro bs
        induction bs with
        | nil => rfl
        | cons b bs ih =>
          cases b
          · simp only [List.map_cons, toSym_cons, interR_cons, encWord_cons, List.flatMap_cons,
              Bool.false_eq_true, ite_false, wBit0, interR_nil, encWord_nil, List.append_nil,
              List.append_assoc, ih]
          · simp only [List.map_cons, toSym_cons, interR_cons, encWord_cons, List.flatMap_cons,
              ite_true, wBit1, interR_nil, encWord_nil, List.append_nil,
              List.append_assoc, ih]
      have hsplit :
          (.star :: interR (.hat :: toSym
            ([.hash, .flag0, .state (default : Λ), .tape (univCell true PartrecToTM2.Γ'.cons)] ++
              (natBits n).reverse.map (fun b => BaseSym.tape (bitToCell b)) ++ [.hash]))) =
          (.star :: interR [.hat, .base .hash, .base .flag0, .base (.state (default : Λ)),
            .base (.tape (univCell true PartrecToTM2.Γ'.cons))]) ++
          interR (toSym ((natBits n).reverse.map (fun b => BaseSym.tape (bitToCell b)))) ++
          interR [.base .hash] := by
        simp [toSym_append, toSym_cons, toSym_nil, interR_cons, interR_nil, interR_append]
      rw [hsplit, encWord_append, encWord_append, hmid_eq]
    · rfl
  · by_cases h2 : t = .hSe
    · subst h2
      let wTop : List (Fin q) := encWord (Γ := UnivΓ) (Λ := Λ) q hq (interR [.base .qF])
      let wPref : List (Fin q) :=
        encWord (Γ := UnivΓ) (Λ := Λ) q hq (interL [.qS, .dollar] ++ [.star] ++
          interL [.hat, .base .hash, .base .flag0, .base (.state (default : Λ)),
            .base (.tape (univCell true PartrecToTM2.Γ'.cons))])
      let wSuff : List (Fin q) := encWord (Γ := UnivΓ) (Λ := Λ) q hq (interL [.base .hash])
      let wBit0 : List (Fin q) :=
        encWord (Γ := UnivΓ) (Λ := Λ) q hq (interL [.base (.tape (bitToCell false))])
      let wBit1 : List (Fin q) :=
        encWord (Γ := UnivΓ) (Λ := Λ) q hq (interL [.base (.tape (bitToCell true))])
      have hmid : Primrec (fun n : ℕ =>
          (natBits n).reverse.flatMap (fun b => if b then wBit1 else wBit0)) :=
        Primrec.list_flatMap hbits
          (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
            (Primrec.const wBit1) (Primrec.const wBit0))
      have hbot : Primrec (fun n : ℕ =>
          wPref ++ (natBits n).reverse.flatMap (fun b => if b then wBit1 else wBit0) ++ wSuff) :=
        Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const wPref) hmid) (Primrec.const wSuff)
      have hpair : Primrec (fun n : ℕ =>
          (wTop, wPref ++ (natBits n).reverse.flatMap (fun b => if b then wBit1 else wBit0) ++ wSuff)) :=
        Primrec.pair (Primrec.const wTop) hbot
      refine hpair.to_comp.of_eq fun n => ?_
      ext1
      · rfl
      · dsimp only [tilePair]
        rw [hinitCfg n]
        have hmid_eq : ∀ bs : List Bool,
            encWord (Γ := UnivΓ) (Λ := Λ) q hq
              (interL (toSym (bs.map (fun b => BaseSym.tape (bitToCell b))))) =
            bs.flatMap (fun b => if b then wBit1 else wBit0) := by
          intro bs
          induction bs with
          | nil => rfl
          | cons b bs ih =>
            cases b
            · simp only [List.map_cons, toSym_cons, interL_cons, encWord_cons, List.flatMap_cons,
                Bool.false_eq_true, ite_false, wBit0, interL_nil, encWord_nil, List.append_nil,
                List.append_assoc, ih]
            · simp only [List.map_cons, toSym_cons, interL_cons, encWord_cons, List.flatMap_cons,
                ite_true, wBit1, interL_nil, encWord_nil, List.append_nil,
                List.append_assoc, ih]
        have hsplit :
            (interL [.qS, .dollar] ++ [.star] ++
              interL (.hat :: toSym
                ([.hash, .flag0, .state (default : Λ), .tape (univCell true PartrecToTM2.Γ'.cons)] ++
                  (natBits n).reverse.map (fun b => BaseSym.tape (bitToCell b)) ++ [.hash]))) =
            (interL [.qS, .dollar] ++ [.star] ++
              interL [.hat, .base .hash, .base .flag0, .base (.state (default : Λ)),
                .base (.tape (univCell true PartrecToTM2.Γ'.cons))]) ++
            interL (toSym ((natBits n).reverse.map (fun b => BaseSym.tape (bitToCell b)))) ++
            interL [.base .hash] := by
          simp [toSym_append, toSym_cons, toSym_nil, interL_cons, interL_nil, interL_append]
        rw [hsplit, encWord_append, encWord_append, hmid_eq]
    · let cVal : Tile q :=
        let p := tilePair M [] t
        (encWord q hq p.1, encWord q hq p.2)
      refine (Computable.const cVal).of_eq fun n => ?_
      dsimp only [cVal]
      rw [tilePair_indep_of_ne M h1 h2 (encTM n) []]

theorem solution_main : ∀ q : ℕ, 2 ≤ q →
    ¬ ComputablePred (HasBalancedMatch (q := q)) := by
  intro q hq hcomp
  obtain ⟨Λ, _, _, _, M, hM⟩ := exists_universal_tm0
  rcases hcomp with ⟨_, hf⟩
  have hcomp_univ : ComputablePred (fun n : ℕ => (univPartial n).Dom) := by
    refine ComputablePred.of_eq
      (p := fun n : ℕ => HasBalancedMatch (buildEncodedTiles q hq M (encTM n))) ?_ ?_
    · exact ⟨inferInstance, hf.comp (computable_buildEncodedTiles q hq M)⟩
    · intro n
      rw [hasBalancedMatch_iff_id q hq M (encTM n), ← hM n]
      exact ⟨soundness M (encTM n), completeness M (encTM n)⟩
  exact not_computable_univDom hcomp_univ

end MO477689

theorem OMA.solution : type_of% @OMA.S_mo_477689.main :=
  MO477689.solution_main

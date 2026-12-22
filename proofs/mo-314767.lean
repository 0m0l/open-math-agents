import OMAStatements.S_mo_314767

open OMA.S_mo_314767

namespace OMA.P_mo_314767

/-! ### Unary prefix coding -/

def decUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decUnary rest).map fun p => (p.1 + 1, p.2)

lemma decUnary_replicate (k : ℕ) (p : List Bool) :
    decUnary (List.replicate k true ++ false :: p) = some (k, p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, decUnary, ih]

lemma decUnary_eq_some_iff {w : List Bool} {n : ℕ} {p : List Bool} :
    decUnary w = some (n, p) ↔ w = List.replicate n true ++ false :: p := by
  constructor
  · intro h
    induction w generalizing n p with
    | nil => simp [decUnary] at h
    | cons b r ih =>
      cases b with
      | false =>
        simp [decUnary] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | true =>
        cases hr : decUnary r with
        | none => simp [decUnary, hr] at h
        | some q =>
          simp [decUnary, hr] at h
          rcases h with ⟨rfl, rfl⟩
          have hr' := ih hr
          simp [List.replicate_succ, hr']
  · rintro rfl
    exact decUnary_replicate n p

lemma decUnary_prefix {w₁ w₂ : List Bool} {n₁ n₂ : ℕ} {p₁ p₂ : List Bool}
    (h₁ : decUnary w₁ = some (n₁, p₁)) (h₂ : decUnary w₂ = some (n₂, p₂))
    (hp : w₁ <+: w₂) : n₁ = n₂ ∧ p₁ <+: p₂ := by
  induction w₁ generalizing w₂ n₁ n₂ p₁ p₂ with
  | nil => simp [decUnary] at h₁
  | cons b r₁ ih =>
    cases w₂ with
    | nil => simp at hp
    | cons b₂ r₂ =>
      simp only [List.cons_prefix_cons] at hp
      rcases hp with ⟨rfl, hr⟩
      cases b with
      | false =>
        simp [decUnary] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩
        rcases h₂ with ⟨rfl, rfl⟩
        exact ⟨rfl, hr⟩
      | true =>
        cases hr₁ : decUnary r₁ with
        | none => simp [decUnary, hr₁] at h₁
        | some q₁ =>
          cases hr₂ : decUnary r₂ with
          | none => simp [decUnary, hr₂] at h₂
          | some q₂ =>
            simp [decUnary, hr₁, hr₂] at h₁ h₂
            rcases h₁ with ⟨rfl, rfl⟩
            rcases h₂ with ⟨rfl, rfl⟩
            have ⟨hm, hq⟩ := ih hr₁ hr₂ hr
            exact ⟨congrArg Nat.succ hm, hq⟩

lemma primrec_decUnary : Primrec decUnary := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool × Option (ℕ × List Bool)) =>
      cond p.1 (p.2.2.map fun q => (q.1 + 1, q.2)) (some (0, p.2.1))) := by
    refine Primrec.cond (Primrec.fst.comp Primrec.snd) ?_ ?_
    · refine Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
      exact (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)
    · exact Primrec.option_some.comp
        ((Primrec.const 0).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hrec := Primrec.list_rec Primrec.id (Primrec.const (none : Option (ℕ × List Bool))) hstep
  refine hrec.of_eq fun w => ?_
  induction w with
  | nil => rfl
  | cons b r ih =>
    cases b with
    | false => rfl
    | true =>
      dsimp only [id_eq] at ih ⊢
      exact congrArg (Option.map fun q => (q.1 + 1, q.2)) ih

/-! ### Part 1: Existence of an optimal prefix machine -/

def evalList (s : ℕ) (e : Nat.Partrec.Code) (p : List Bool) : Option (List Bool) :=
  (e.evaln s (Encodable.encode p)).bind (Encodable.decode (α := List Bool))

lemma primrec_evalList :
    Primrec fun a : (ℕ × Nat.Partrec.Code) × List Bool => evalList a.1.1 a.1.2 a.2 := by
  unfold evalList
  refine Primrec.option_bind ?_ (Primrec.decode.comp Primrec.snd)
  exact Nat.Partrec.Code.primrec_evaln.comp (Primrec.fst.pair (Primrec.encode.comp Primrec.snd))

lemma evalList_mono {s₁ s₂ : ℕ} {e : Nat.Partrec.Code} {p x : List Bool}
    (hs : s₁ ≤ s₂) (h : x ∈ evalList s₁ e p) : x ∈ evalList s₂ e p := by
  simp only [evalList, Option.mem_def, Option.bind_eq_some_iff] at h ⊢
  rcases h with ⟨y, hy, hdec⟩
  exact ⟨y, Nat.Partrec.Code.evaln_mono hs hy, hdec⟩

lemma evalList_unique {s₁ s₂ : ℕ} {e : Nat.Partrec.Code} {p x₁ x₂ : List Bool}
    (h₁ : x₁ ∈ evalList s₁ e p) (h₂ : x₂ ∈ evalList s₂ e p) : x₁ = x₂ := by
  have h₁' := evalList_mono (le_max_left s₁ s₂) h₁
  have h₂' := evalList_mono (le_max_right s₁ s₂) h₂
  simp only [Option.mem_def] at h₁' h₂'
  exact Option.some.inj (h₁'.symm.trans h₂')

def isPrefixBool (q p : List Bool) : Bool :=
  decide (p.take q.length = q)

lemma isPrefixBool_eq_true (q p : List Bool) : isPrefixBool q p = true ↔ q <+: p := by
  simp only [isPrefixBool, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨p.drop q.length, ?_⟩
    calc q ++ p.drop q.length = p.take q.length ++ p.drop q.length := by rw [h]
      _ = p := List.take_append_drop q.length p
  · rintro ⟨t, rfl⟩
    simp

lemma primrec_isPrefixBool : Primrec₂ isPrefixBool := by
  have hrel : PrimrecRel fun q p : List Bool => p.take q.length = q :=
    Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
      Primrec.fst
  exact PrimrecRel.decide hrel

def noConflictAt (e : Nat.Partrec.Code) (p : List Bool) (k : ℕ) : Bool :=
  match Encodable.decode (α := List Bool × ℕ) k with
  | none => true
  | some qt =>
    if (!decide (qt.1 = p)) && (evalList qt.2 e qt.1).isSome then
      !(isPrefixBool qt.1 p || isPrefixBool p qt.1)
    else true

lemma primrec_noConflictAt :
    Primrec fun a : (Nat.Partrec.Code × List Bool) × ℕ => noConflictAt a.1.1 a.1.2 a.2 := by
  have hinner : Primrec₂ fun (a : (Nat.Partrec.Code × List Bool) × ℕ) (qt : List Bool × ℕ) =>
      cond ((!decide (qt.1 = a.1.2)) && (evalList qt.2 a.1.1 qt.1).isSome)
        (!(isPrefixBool qt.1 a.1.2 || isPrefixBool a.1.2 qt.1)) true := by
    have heq : Primrec (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
      PrimrecRel.decide Primrec.eq
    have hneq : Primrec fun x : ((Nat.Partrec.Code × List Bool) × ℕ) × (List Bool × ℕ) =>
        !(decide (x.2.1 = x.1.1.2)) :=
      Primrec.not.comp (heq.comp ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    have hsome : Primrec fun x : ((Nat.Partrec.Code × List Bool) × ℕ) × (List Bool × ℕ) =>
        (evalList x.2.2 x.1.1.1 x.2.1).isSome :=
      Primrec.option_isSome.comp (primrec_evalList.comp
        (((Primrec.snd.comp Primrec.snd).pair
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.fst.comp Primrec.snd)))
    have hcond : Primrec fun x : ((Nat.Partrec.Code × List Bool) × ℕ) × (List Bool × ℕ) =>
        (!decide (x.2.1 = x.1.1.2)) && (evalList x.2.2 x.1.1.1 x.2.1).isSome :=
      Primrec.and.comp hneq hsome
    have hpref1 : Primrec fun x : ((Nat.Partrec.Code × List Bool) × ℕ) × (List Bool × ℕ) =>
        isPrefixBool x.2.1 x.1.1.2 :=
      primrec_isPrefixBool.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hpref2 : Primrec fun x : ((Nat.Partrec.Code × List Bool) × ℕ) × (List Bool × ℕ) =>
        isPrefixBool x.1.1.2 x.2.1 :=
      primrec_isPrefixBool.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)
    have hbody : Primrec fun x : ((Nat.Partrec.Code × List Bool) × ℕ) × (List Bool × ℕ) =>
        !(isPrefixBool x.2.1 x.1.1.2 || isPrefixBool x.1.1.2 x.2.1) :=
      Primrec.not.comp (Primrec.or.comp hpref1 hpref2)
    exact Primrec.cond hcond hbody (Primrec.const true)
  have hcases := Primrec.option_casesOn
    (Primrec.decode (α := List Bool × ℕ) |>.comp Primrec.snd)
    (Primrec.const true) hinner
  refine hcases.of_eq fun a => ?_
  unfold noConflictAt
  cases Encodable.decode (α := List Bool × ℕ) a.2 with
  | none => rfl
  | some qt => simp [cond_eq_ite]

def allNoConflict (e : Nat.Partrec.Code) (p : List Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allNoConflict e p n && noConflictAt e p n

lemma allNoConflict_eq_true_iff (e : Nat.Partrec.Code) (p : List Bool) (N : ℕ) :
    allNoConflict e p N = true ↔ ∀ k < N, noConflictAt e p k = true := by
  induction N with
  | zero => simp [allNoConflict]
  | succ n ih =>
    simp only [allNoConflict, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h1 k hlt
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩

lemma primrec_allNoConflict :
    Primrec fun a : (Nat.Partrec.Code × List Bool) × ℕ => allNoConflict a.1.1 a.1.2 a.2 := by
  have hstep : Primrec₂ fun (a : (Nat.Partrec.Code × List Bool) × ℕ) (p : ℕ × Bool) =>
      p.2 && noConflictAt a.1.1 a.1.2 p.1 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      (primrec_noConflictAt.comp ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.fst.comp Primrec.snd)))
  have hrec := (Primrec.nat_rec (Primrec.const true) hstep).comp Primrec.id Primrec.snd
  refine hrec.of_eq fun a => ?_
  rcases a with ⟨⟨e, p⟩, N⟩
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    exact congrArg (· && noConflictAt e p n) ih

def stepOut (w : List Bool) (s : ℕ) : Option (List Bool) :=
  (decUnary w).bind fun ip =>
    let e := Denumerable.ofNat Nat.Partrec.Code ip.1
    let p := ip.2
    cond (allNoConflict e p (Encodable.encode (p, s))) (evalList s e p) none

lemma primrec_stepOut : Primrec₂ stepOut := by
  have hinner : Primrec₂ fun (a : List Bool × ℕ) (ip : ℕ × List Bool) =>
      cond (allNoConflict (Denumerable.ofNat Nat.Partrec.Code ip.1) ip.2
          (Encodable.encode (ip.2, a.2)))
        (evalList a.2 (Denumerable.ofNat Nat.Partrec.Code ip.1) ip.2) none := by
    have he : Primrec fun x : (List Bool × ℕ) × (ℕ × List Bool) =>
        Denumerable.ofNat Nat.Partrec.Code x.2.1 :=
      (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.snd)
    have hp : Primrec fun x : (List Bool × ℕ) × (ℕ × List Bool) => x.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hs : Primrec fun x : (List Bool × ℕ) × (ℕ × List Bool) => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hcond : Primrec fun x : (List Bool × ℕ) × (ℕ × List Bool) =>
        allNoConflict (Denumerable.ofNat Nat.Partrec.Code x.2.1) x.2.2
          (Encodable.encode (x.2.2, x.1.2)) :=
      primrec_allNoConflict.comp ((he.pair hp).pair (Primrec.encode.comp (hp.pair hs)))
    have heval : Primrec fun x : (List Bool × ℕ) × (ℕ × List Bool) =>
        evalList x.1.2 (Denumerable.ofNat Nat.Partrec.Code x.2.1) x.2.2 :=
      primrec_evalList.comp ((hs.pair he).pair hp)
    exact Primrec.cond hcond heval (Primrec.const none)
  exact Primrec.option_bind (primrec_decUnary.comp Primrec.fst) hinner

def univU (w : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (stepOut w)

lemma stepOut_eq_some_iff {w x : List Bool} {s : ℕ} :
    x ∈ stepOut w s ↔
      ∃ idx p, decUnary w = some (idx, p) ∧
        allNoConflict (Denumerable.ofNat Nat.Partrec.Code idx) p (Encodable.encode (p, s)) = true ∧
        x ∈ evalList s (Denumerable.ofNat Nat.Partrec.Code idx) p := by
  simp only [stepOut, Option.mem_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, p⟩, hdec, hcond⟩
    dsimp only at hcond
    cases hc : allNoConflict (Denumerable.ofNat Nat.Partrec.Code idx) p (Encodable.encode (p, s))
    · rw [hc] at hcond
      simp at hcond
    · rw [hc] at hcond
      simp only [cond_true] at hcond
      exact ⟨idx, p, hdec, hc, hcond⟩
  · rintro ⟨idx, p, hdec, hc, heval⟩
    refine ⟨(idx, p), hdec, ?_⟩
    simp only [hc, cond_true]
    exact heval

lemma mem_univU_iff {w x : List Bool} :
    x ∈ univU w ↔ ∃ s, x ∈ stepOut w s := by
  constructor
  · exact Nat.rfindOpt_spec
  · rintro ⟨s, hs⟩
    have hdom : (univU w).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
    have h1 := stepOut_eq_some_iff.mp hs
    have h2 := stepOut_eq_some_iff.mp ht
    rcases h1 with ⟨idx₁, p₁, hdec₁, _, hev₁⟩
    rcases h2 with ⟨idx₂, p₂, hdec₂, _, hev₂⟩
    have heq := Option.some.inj (hdec₁.symm.trans hdec₂)
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hxeq := evalList_unique hev₁ hev₂
    rw [hxeq]
    exact Part.get_mem hdom

lemma prefixMachine_univU : PrefixMachine univU := by
  refine ⟨Partrec.rfindOpt primrec_stepOut.to_comp, ?_⟩
  intro w₁ w₂ hdom₁ hdom₂ hpref
  obtain ⟨s₁, x₁, hs₁⟩ := Nat.rfindOpt_dom.mp hdom₁
  obtain ⟨s₂, x₂, hs₂⟩ := Nat.rfindOpt_dom.mp hdom₂
  rcases stepOut_eq_some_iff.mp hs₁ with ⟨idx₁, p₁, hdec₁, hall₁, hev₁⟩
  rcases stepOut_eq_some_iff.mp hs₂ with ⟨idx₂, p₂, hdec₂, hall₂, hev₂⟩
  have ⟨hidx, hppref⟩ := decUnary_prefix hdec₁ hdec₂ hpref
  subst hidx
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    set e := Denumerable.ofNat Nat.Partrec.Code idx₁
    set k₁ := Encodable.encode (p₁, s₁)
    set k₂ := Encodable.encode (p₂, s₂)
    have hkne : k₁ ≠ k₂ := fun h => hne (congrArg Prod.fst (Encodable.encode_injective h))
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hnc := (allNoConflict_eq_true_iff e p₂ k₂).mp hall₂ k₁ hlt
      simp only [noConflictAt, k₁, Encodable.encodek] at hnc
      have hsome : (evalList s₁ e p₁).isSome = true := Option.isSome_iff_exists.mpr ⟨x₁, hev₁⟩
      have hpr : isPrefixBool p₁ p₂ = true := (isPrefixBool_eq_true p₁ p₂).mpr hppref
      simp [hne, hsome, hpr] at hnc
    · have hnc := (allNoConflict_eq_true_iff e p₁ k₁).mp hall₁ k₂ hgt
      simp only [noConflictAt, k₂, Encodable.encodek] at hnc
      have hsome : (evalList s₂ e p₂).isSome = true := Option.isSome_iff_exists.mpr ⟨x₂, hev₂⟩
      have hpr : isPrefixBool p₁ p₂ = true := (isPrefixBool_eq_true p₁ p₂).mpr hppref
      have hne' : p₂ ≠ p₁ := Ne.symm hne
      simp [hne', hsome, hpr] at hnc
  subst hp_eq
  rw [decUnary_eq_some_iff.mp hdec₁, decUnary_eq_some_iff.mp hdec₂]

lemma optimal_univU : Optimal univU := by
  refine ⟨prefixMachine_univU, ?_⟩
  intro V hV
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp hV.1
  have he_iff : ∀ p x : List Bool, x ∈ V p ↔ ∃ s, x ∈ evalList s e p := by
    intro p x
    have hpe : e.eval (Encodable.encode p) = (V p).map Encodable.encode := by
      have := congrFun he (Encodable.encode p)
      simpa [Encodable.encodek] using this
    constructor
    · intro hx
      have hmem : Encodable.encode x ∈ e.eval (Encodable.encode p) := by
        rw [hpe]
        exact Part.mem_map Encodable.encode hx
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      refine ⟨s, ?_⟩
      simp only [evalList, Option.mem_def, Option.bind_eq_some_iff]
      exact ⟨Encodable.encode x, hs, Encodable.encodek x⟩
    · rintro ⟨s, hs⟩
      simp only [evalList, Option.mem_def, Option.bind_eq_some_iff] at hs
      rcases hs with ⟨y, hy, hdec⟩
      have hmem : y ∈ (V p).map Encodable.encode := by
        rw [← hpe]
        exact Nat.Partrec.Code.evaln_sound hy
      rcases (Part.mem_map_iff Encodable.encode).mp hmem with ⟨x', hx', rfl⟩
      rw [Encodable.encodek] at hdec
      cases Option.some.inj hdec
      exact hx'
  let idx := Encodable.encode e
  refine ⟨idx + 1, ?_⟩
  intro p x hx
  let q := List.replicate idx true ++ false :: p
  refine ⟨q, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := (he_iff p x).mp hx
    rw [mem_univU_iff]
    refine ⟨s, stepOut_eq_some_iff.mpr ⟨idx, p, decUnary_replicate idx p, ?_, ?_⟩⟩
    · have hof : Denumerable.ofNat Nat.Partrec.Code idx = e := by
        simp [idx]
      rw [hof, allNoConflict_eq_true_iff]
      intro k _
      unfold noConflictAt
      cases hdec : Encodable.decode (α := List Bool × ℕ) k with
      | none => rfl
      | some qt =>
        by_cases hcond : (!decide (qt.1 = p)) && (evalList qt.2 e qt.1).isSome
        · simp only [hcond, ite_true]
          have hne : qt.1 ≠ p := by
            have := (Bool.and_eq_true _ _).mp hcond
            simpa using this.1
          have hsome : (evalList qt.2 e qt.1).isSome = true := ((Bool.and_eq_true _ _).mp hcond).2
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
          have hdom_q : (V qt.1).Dom := Part.dom_iff_mem.mpr ⟨y, (he_iff qt.1 y).mpr ⟨qt.2, hy⟩⟩
          have hdom_p : (V p).Dom := Part.dom_iff_mem.mpr ⟨x, hx⟩
          have hnp1 : isPrefixBool qt.1 p = false := by
            by_contra h
            have h' : isPrefixBool qt.1 p = true := Bool.eq_true_of_not_eq_false h
            exact hne (hV.2 qt.1 p hdom_q hdom_p ((isPrefixBool_eq_true qt.1 p).mp h'))
          have hnp2 : isPrefixBool p qt.1 = false := by
            by_contra h
            have h' : isPrefixBool p qt.1 = true := Bool.eq_true_of_not_eq_false h
            exact hne (hV.2 p qt.1 hdom_p hdom_q ((isPrefixBool_eq_true p qt.1).mp h')).symm
          simp [hnp1, hnp2]
        · simp [hcond]
    · have hof : Denumerable.ofNat Nat.Partrec.Code idx = e := by
        simp [idx]
      simpa [hof] using hs
  · simp [q, Nat.add_comm, Nat.add_left_comm]

/-! ### Part 2: Exact CDF formula -/

lemma law_cdf_eq (U : List Bool →. List Bool) (n k : ℕ) :
    (law n).toOuterMeasure {x | complexity U x ≤ k} =
      (↑(cdfCount U n k) : ENNReal) / ↑(n + 2) := by
  rw [law, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFinset_apply]
  simp only [cdfCount, Finset.card_range, Finset.card_filter, Set.mem_preimage, Set.mem_setOf_eq]

/-! ### Part 3: Uncomputability of `cdfCount U` -/

lemma primrec_word : Primrec word := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × List Bool) => true :: p.2) :=
    Primrec.list_cons.comp (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  have hrec := (Primrec.nat_rec (Primrec.const ([] : List Bool)) hstep).comp Primrec.id Primrec.id
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (true :: ·) ih

lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => 2 * p.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  have hrec := (Primrec.nat_rec (Primrec.const 1) hstep).comp Primrec.id Primrec.id
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    change 2 * _ = 2 ^ (n + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

lemma prefixMachine_of_computable_fn {f : ℕ → List Bool} (hf : Computable f) :
    PrefixMachine (fun w : List Bool =>
      ((decUnary w).bind fun ip =>
        cond ip.2.isEmpty (some (f ip.1)) none : Part (List Bool))) := by
  constructor
  · refine Computable.ofOption ?_
    refine Computable.option_bind primrec_decUnary.to_comp ?_
    have hisEmpty : Primrec (fun l : List Bool => l.isEmpty) := by
      have hfalse : Primrec₂ (fun (_ : List Bool) (_ : Bool × List Bool) => false) :=
        Primrec.const false
      have h := Primrec.list_casesOn Primrec.id (Primrec.const true) hfalse
      refine h.of_eq fun l => ?_
      cases l <;> rfl
    refine Computable.cond (hisEmpty.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.option_some.comp (hf.comp (Computable.fst.comp Computable.snd)))
      (Computable.const none)
  · intro w₁ w₂ hdom₁ hdom₂ hpref
    simp only [Part.coe_some, Option.mem_def, Part.dom_iff_mem] at hdom₁ hdom₂
    rcases hdom₁ with ⟨x₁, hx₁⟩
    rcases hdom₂ with ⟨x₂, hx₂⟩
    simp only [Part.mem_coe, Option.mem_def, Option.bind_eq_some_iff] at hx₁ hx₂
    rcases hx₁ with ⟨⟨n₁, p₁⟩, hdec₁, hcond₁⟩
    rcases hx₂ with ⟨⟨n₂, p₂⟩, hdec₂, hcond₂⟩
    have hp₁ : p₁ = [] := by
      cases p₁ with
      | nil => rfl
      | cons b r => simp at hcond₁
    have hp₂ : p₂ = [] := by
      cases p₂ with
      | nil => rfl
      | cons b r => simp at hcond₂
    subst hp₁ hp₂
    have ⟨hn, _⟩ := decUnary_prefix hdec₁ hdec₂ hpref
    subst hn
    rw [decUnary_eq_some_iff.mp hdec₁, decUnary_eq_some_iff.mp hdec₂]

lemma exists_program_word {U : List Bool →. List Bool} (hOpt : Optimal U) (j : ℕ) :
    ∃ p, word j ∈ U p := by
  let V : List Bool →. List Bool := fun w =>
    ((decUnary w).bind fun ip => cond ip.2.isEmpty (some (word ip.1)) none : Part (List Bool))
  have hV : PrefixMachine V := prefixMachine_of_computable_fn primrec_word.to_comp
  obtain ⟨c, hc⟩ := hOpt.2 V hV
  have hmem : word j ∈ V (List.replicate j true ++ [false]) := by
    simp only [V, Part.mem_coe, Option.mem_def, Option.bind_eq_some_iff]
    exact ⟨(j, []), decUnary_replicate j [], rfl⟩
  obtain ⟨q, hq, _⟩ := hc _ _ hmem
  exact ⟨q, hq⟩

def listsLe : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] ((listsLe n).image (true :: ·) ∪ (listsLe n).image (false :: ·))

lemma mem_listsLe {n : ℕ} {p : List Bool} (h : p.length ≤ n) : p ∈ listsLe n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [listsLe]
    | cons _ _ => simp at h
  | succ n ih =>
    cases p with
    | nil => simp [listsLe]
    | cons b r =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      have hr := ih h
      cases b <;> simp [listsLe, hr]

lemma card_listsLe (n : ℕ) : (listsLe n).card < 2 ^ (n + 1) := by
  induction n with
  | zero => simp [listsLe]
  | succ n ih =>
    have h1 : (listsLe (n + 1)).card ≤
        1 + ((listsLe n).image (true :: ·) ∪ (listsLe n).image (false :: ·)).card := by
      simpa [listsLe, Nat.add_comm] using
        Finset.card_insert_le ([] : List Bool)
          ((listsLe n).image (true :: ·) ∪ (listsLe n).image (false :: ·))
    have h2 : ((listsLe n).image (true :: ·) ∪ (listsLe n).image (false :: ·)).card ≤
        (listsLe n).card + (listsLe n).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

lemma exists_hard_word {U : List Bool →. List Bool} (hOpt : Optimal U) (n : ℕ) :
    ∃ j < 2 ^ (n + 1) + 1, n < complexity U (word (j + 2)) := by
  by_contra h
  push_neg at h
  have hex : ∀ j < 2 ^ (n + 1) + 1, ∃ p : List Bool, word (j + 2) ∈ U p ∧ p.length ≤ n := by
    intro j hj
    have hne : {m | ∃ p : List Bool, word (j + 2) ∈ U p ∧ p.length = m}.Nonempty := by
      obtain ⟨p, hp⟩ := exists_program_word hOpt (j + 2)
      exact ⟨p.length, p, hp, rfl⟩
    obtain ⟨p, hp, hlen⟩ := Nat.sInf_mem hne
    exact ⟨p, hp, hlen.le.trans (h j hj)⟩
  let f : ℕ → List Bool := fun j =>
    if hj : j < 2 ^ (n + 1) + 1 then Classical.choose (hex j hj) else []
  have hmaps : Set.MapsTo f (Finset.range (2 ^ (n + 1) + 1)) (listsLe n) := by
    intro j hj
    have hj' : j < 2 ^ (n + 1) + 1 := Finset.mem_range.mp hj
    simp only [Finset.mem_coe, f, dif_pos hj']
    exact mem_listsLe (Classical.choose_spec (hex j hj')).2
  have hinj : Set.InjOn f (Finset.range (2 ^ (n + 1) + 1)) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    have hj₁' : j₁ < 2 ^ (n + 1) + 1 := Finset.mem_range.mp hj₁
    have hj₂' : j₂ < 2 ^ (n + 1) + 1 := Finset.mem_range.mp hj₂
    have h1 := (Classical.choose_spec (hex j₁ hj₁')).1
    have h2 := (Classical.choose_spec (hex j₂ hj₂')).1
    simp only [f, dif_pos hj₁', dif_pos hj₂'] at hfeq
    rw [hfeq] at h1
    have hweq : word (j₁ + 2) = word (j₂ + 2) := Part.mem_unique h1 h2
    have hlen := congrArg List.length hweq
    simp [word] at hlen
    exact hlen
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hcard
  have hlt := card_listsLe n
  omega

lemma cdfCount_step_eq_iff (U : List Bool →. List Bool) (j n : ℕ) :
    cdfCount U (j + 1) n = cdfCount U j n ↔ n < complexity U (word (j + 2)) := by
  have hsucc : cdfCount U (j + 1) n =
      cdfCount U j n + if complexity U (word (j + 2)) ≤ n then 1 else 0 := by
    rw [cdfCount, cdfCount, show j + 1 + 2 = (j + 2) + 1 by omega, Finset.sum_range_succ]
  rw [hsucc]
  split_ifs with h
  · constructor
    · intro heq; omega
    · intro hlt; omega
  · constructor
    · intro _; omega
    · intro _; omega

noncomputable def searchHard (U : List Bool →. List Bool) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let prev := searchHard U n m
    if prev < m then prev
    else if cdfCount U (m + 1) n = cdfCount U m n then m else m + 1

lemma searchHard_spec (U : List Bool →. List Bool) (n m : ℕ) :
    (searchHard U n m < m → cdfCount U (searchHard U n m + 1) n = cdfCount U (searchHard U n m) n) ∧
    ((∃ j < m, cdfCount U (j + 1) n = cdfCount U j n) → searchHard U n m < m) := by
  induction m with
  | zero =>
    constructor
    · intro h; omega
    · rintro ⟨j, hj, _⟩; omega
  | succ m ih =>
    unfold searchHard
    by_cases hprev : searchHard U n m < m
    · simp only [hprev, ite_true]
      exact ⟨fun _ => ih.1 hprev, fun _ => Nat.lt_succ_of_lt hprev⟩
    · simp only [hprev, ite_false]
      by_cases hcur : cdfCount U (m + 1) n = cdfCount U m n
      · simp only [hcur, ite_true]
        exact ⟨fun _ => trivial, fun _ => Nat.lt_succ_self m⟩
      · simp only [hcur, ite_false]
        constructor
        · intro h; omega
        · rintro ⟨j, hj, hjeq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact absurd (ih.2 ⟨j, hlt, hjeq⟩) hprev
          · exact absurd hjeq hcur

def searchHardAux (F : ℕ × ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let prev := searchHardAux F n m
    if prev < m then prev
    else if F (m + 1, n) = F (m, n) then m else m + 1

lemma computable_searchHardAux (F : ℕ × ℕ → ℕ) (hComp : Computable F) :
    Computable fun a : ℕ × ℕ => searchHardAux F a.1 a.2 := by
  have heq : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
    (PrimrecRel.decide Primrec.eq).to_comp
  have hstep : Computable₂ fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
      cond (decide (p.2 < p.1)) p.2
        (cond (decide (F (p.1 + 1, a.1) = F (p.1, a.1))) p.1 (p.1 + 1)) := by
    have hlt : Primrec (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
      PrimrecRel.decide Primrec.nat_lt
    have hc1 : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) => decide (x.2.2 < x.2.1) :=
      (hlt.comp ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))).to_comp
    have hproj1 : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.2.1 + 1, x.1.1) :=
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.fst)).to_comp
    have hproj2 : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.2.1, x.1.1) :=
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp Primrec.fst)).to_comp
    have hc2 : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (F (x.2.1 + 1, x.1.1) = F (x.2.1, x.1.1)) :=
      heq.comp ((hComp.comp hproj1).pair (hComp.comp hproj2))
    have hfst : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 :=
      (Primrec.fst.comp Primrec.snd).to_comp
    have hsnd : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2 :=
      (Primrec.snd.comp Primrec.snd).to_comp
    have hsucc : Computable fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 + 1 :=
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp
    exact Computable.cond hc1 hsnd (Computable.cond hc2 hfst hsucc)
  have hrec := Computable.nat_rec Computable.snd (Computable.const 0) hstep
  refine hrec.of_eq fun a => ?_
  rcases a with ⟨n, m⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cond_eq_ite, decide_eq_true_eq] at ih ⊢
    change (if _ < m then _ else if F (m + 1, n) = F (m, n) then m else m + 1) = _
    rw [ih]
    rfl

lemma computable_searchHard (U : List Bool →. List Bool)
    (hComp : Computable fun a : ℕ × ℕ => cdfCount U a.1 a.2) :
    Computable fun a : ℕ × ℕ => searchHard U a.1 a.2 := by
  refine (computable_searchHardAux (fun a : ℕ × ℕ => cdfCount U a.1 a.2) hComp).of_eq fun a => ?_
  rcases a with ⟨n, m⟩
  induction m with
  | zero => rfl
  | succ m ih => simp [searchHardAux, searchHard, ih]

noncomputable def hardIdx (U : List Bool →. List Bool) (n : ℕ) : ℕ :=
  searchHard U n (2 ^ (n + 1) + 1)

lemma hardIdx_spec {U : List Bool →. List Bool} (hOpt : Optimal U) (n : ℕ) :
    n < complexity U (word (hardIdx U n + 2)) := by
  obtain ⟨j, hj, hgt⟩ := exists_hard_word hOpt n
  have hjeq := (cdfCount_step_eq_iff U j n).mpr hgt
  have hlt := (searchHard_spec U n (2 ^ (n + 1) + 1)).2 ⟨j, hj, hjeq⟩
  have heq := (searchHard_spec U n (2 ^ (n + 1) + 1)).1 hlt
  exact (cdfCount_step_eq_iff U (hardIdx U n) n).mp heq

lemma two_mul_add_three_le_pow (c : ℕ) : 2 * c + 3 ≤ 2 ^ (c + 2) := by
  induction c with
  | zero => decide
  | succ c ih =>
    have hpow : 2 ^ (c + 1 + 2) = 2 ^ (c + 2) + 2 ^ (c + 2) := by
      rw [show c + 1 + 2 = (c + 2) + 1 by omega, Nat.pow_succ, Nat.mul_two]
    omega

lemma not_computable_cdfCount {U : List Bool →. List Bool} (hOpt : Optimal U) :
    ¬ Computable (fun a : ℕ × ℕ => cdfCount U a.1 a.2) := by
  intro hComp
  have hHard : Computable (hardIdx U) :=
    (computable_searchHard U hComp).comp
      (Computable.id.pair (Computable.succ.comp
        (primrec_pow2.to_comp.comp Computable.succ)))
  let f : ℕ → List Bool := fun k => word (hardIdx U (2 ^ k) + 2)
  have hf : Computable f :=
    primrec_word.to_comp.comp
      (Computable.succ.comp (Computable.succ.comp (hHard.comp primrec_pow2.to_comp)))
  let V : List Bool →. List Bool := fun w =>
    ((decUnary w).bind fun ip => cond ip.2.isEmpty (some (f ip.1)) none : Part (List Bool))
  have hV : PrefixMachine V := prefixMachine_of_computable_fn hf
  obtain ⟨c, hc⟩ := hOpt.2 V hV
  let k := c + 2
  have hmem : f k ∈ V (List.replicate k true ++ [false]) := by
    simp only [V, Part.mem_coe, Option.mem_def, Option.bind_eq_some_iff]
    exact ⟨(k, []), decUnary_replicate k [], rfl⟩
  obtain ⟨q, hq, hqlen⟩ := hc _ _ hmem
  have hle : complexity U (f k) ≤ q.length :=
    Nat.sInf_le ⟨q, hq, rfl⟩
  have hgt : 2 ^ k < complexity U (f k) := hardIdx_spec hOpt (2 ^ k)
  have hplen : (List.replicate k true ++ [false]).length = k + 1 := by simp
  have hbound : 2 * c + 3 ≤ 2 ^ k := two_mul_add_three_le_pow c
  omega

end OMA.P_mo_314767

theorem OMA.solution : type_of% @OMA.S_mo_314767.main := by
  refine ⟨⟨OMA.P_mo_314767.univU, OMA.P_mo_314767.optimal_univU⟩, ?_⟩
  intro U hOpt
  exact ⟨OMA.P_mo_314767.law_cdf_eq U, OMA.P_mo_314767.not_computable_cdfCount hOpt⟩

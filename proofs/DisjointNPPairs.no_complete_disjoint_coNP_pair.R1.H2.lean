import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1

/-!
Proof of `H2` for `DisjointNPPairs.no_complete_disjoint_coNP_pair.R1`:
1. Every polynomial-time function `List Bool × List Bool → Bool` is `Computable`.
2. Closure of `IsPolyTime` under the tagged disjoint-pair verifier combinator.
-/

namespace OMA_H2_Proof

open Computability ComplexityTheory BitstringEncoding StateTransition Turing Function

/- ### Part 1: Every `IsPolyTime` function `List Bool × List Bool → Bool` is `Computable` -/

section Part1

private lemma primrec_nat_beq : Primrec₂ (fun a b : ℕ => decide (a = b)) := by
  have hdiff : Primrec (fun p : ℕ × ℕ => (p.1 - p.2) + (p.2 - p.1)) :=
    Primrec.nat_add.comp Primrec.nat_sub (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  refine (Primrec.nat_casesOn hdiff (Primrec.const true) (Primrec.const false).to₂).of_eq ?_
  rintro ⟨a, b⟩
  rcases h : (a - b) + (b - a) with _ | k
  · have hab : a = b := by omega
    simp [hab]
  · have hne : a ≠ b := by omega
    simp [hne]

private lemma primrec_poly_eval (p : Polynomial ℕ) : Primrec (fun m : ℕ => p.eval m) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa [Polynomial.eval_add] using Primrec.nat_add.comp hf hg
  | monomial n c =>
    have hpow : Primrec (fun m : ℕ => m ^ n) :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp .id (Primrec.const n)
    simpa [Polynomial.eval_monomial] using Primrec.nat_mul.comp (Primrec.const c) hpow

private lemma primrec_delimit : Primrec delimit := by
  have hfm : Primrec (fun l : List Bool => l.flatMap (fun b => [true, b]) ++ [false]) :=
    Primrec.list_append.comp
      (Primrec.list_flatMap Primrec.id
        ((Primrec.list_cons.comp (Primrec.const true)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂))
      (Primrec.const [false])
  refine hfm.of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit, ← ih]

private lemma primrec_bitEncode_listBool : Primrec (bitEncode : List Bool → List Bool) := by
  have hfm : Primrec (fun l : List Bool => l.flatMap (fun b => [true, b, false])) :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [false]))).to₂)
  refine hfm.of_eq ?_
  intro l
  change l.flatMap (fun b => [true, b, false]) = ((l.map bitEncode).map delimit).flatten
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]
    rfl

private lemma primrec_bitEncode_pair : Primrec (bitEncode : List Bool × List Bool → List Bool) :=
  Primrec.list_append.comp
    (primrec_delimit.comp (primrec_bitEncode_listBool.comp Primrec.fst))
    (primrec_bitEncode_listBool.comp Primrec.snd)

private def posOf {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else posOf a xs + 1

private lemma posOf_lt_length {α : Type*} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) :
    posOf a l < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [posOf, List.length_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa)))

private lemma getElem?_posOf {α : Type*} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) :
    l[posOf a l]? = some a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [posOf]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [hxa, ↓reduceIte, List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))

private lemma posOf_inj {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : posOf a l = posOf b l) : a = b := by
  have h1 := getElem?_posOf ha
  have h2 := getElem?_posOf hb
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

private lemma getD_map_posOf {α β : Type*} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) (f : α → β) (d : β) :
    (l.map f).getD (posOf a l) d = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_posOf ha]
  rfl

private lemma list_set_map_posOf {α β : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (F : α → β) (y : β) :
    (l.map F).set (posOf a l) y = l.map (Function.update F a y) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map] at hj2
    by_cases hja : j = posOf a l
    · subst hja
      have hlj : l[posOf a l] = a := by
        have hget := getElem?_posOf ha
        rw [List.getElem?_eq_getElem hj2] at hget
        exact Option.some.inj hget
      simp [List.getElem_set_self, hlj]
    · have hne : l[j] ≠ a := by
        intro heq
        have h1 : some l[j] = some a := by rw [heq]
        have h2 : l[posOf a l]? = some a := getElem?_posOf ha
        have hlt : posOf a l < l.length := posOf_lt_length ha
        rw [List.getElem?_eq_getElem hlt] at h2
        have hlj : l[j] = l[posOf a l] := Option.some.inj (h1.trans h2.symm)
        exact hja ((List.Nodup.getElem_inj_iff hnd).mp hlj)
      rw [List.getElem_set_ne (Ne.symm hja)]
      simp [hne]

open scoped Classical in
private noncomputable def stmtPushed {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ] (k : K) : TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .push k' f q =>
    (if h : k' = k then Finset.univ.image (fun s : σ => h ▸ f s) else ∅) ∪ stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .load _ q => stmtPushed k q
  | .branch _ q₁ q₂ => stmtPushed k q₁ ∪ stmtPushed k q₂
  | .goto _ => ∅
  | .halt => ∅

open scoped Classical in
private lemma stepAux_preserves {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ] (A : ∀ k, Finset (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    (∀ k, stmtPushed k q ⊆ A k) →
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      (∀ k, ∀ a ∈ S k, a ∈ A k) →
      ∀ k, ∀ a ∈ (TM2.stepAux q v S).stk k, a ∈ A k := by
  induction q with
  | goto f => intro _ _ _ hS; exact hS
  | halt => intro _ _ _ hS; exact hS
  | load a q ih => intro hsub v S hS; exact ih hsub (a v) S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hsub v S hS
    simp only [TM2.stepAux]
    cases f v with
    | false => exact ih₂ (fun k => Finset.subset_union_right.trans (hsub k)) v S hS
    | true => exact ih₁ (fun k => Finset.subset_union_left.trans (hsub k)) v S hS
  | push k₀ f q ih =>
    intro hsub v S hS
    simp only [TM2.stepAux]
    refine ih (fun k => Finset.subset_union_right.trans (hsub k)) v
      (Function.update S k₀ (f v :: S k₀)) (fun k a ha => ?_)
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · apply hsub k; simp [stmtPushed]
      · exact hS k a ha
    · simp only [Function.update_of_ne hk] at ha
      exact hS k a ha
  | peek k₀ f q ih => intro hsub v S hS; exact ih hsub (f v (S k₀).head?) S hS
  | pop k₀ f q ih =>
    intro hsub v S hS
    simp only [TM2.stepAux]
    refine ih hsub (f v (S k₀).head?) (Function.update S k₀ (S k₀).tail) (fun k a ha => ?_)
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self] at ha
      exact hS k a (List.mem_of_mem_tail ha)
    · simp only [Function.update_of_ne hk] at ha
      exact hS k a ha

open scoped Classical in
private noncomputable def compileStmt {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*}
    (ks : List K) (ls : List Λ) (vs : List σ) (symList : ∀ k, List (Γ k)) :
    TM2.Stmt Γ Λ σ → (ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ))
  | .push k f q =>
    let idx := posOf k ks
    let tbl : List ℕ := vs.map (fun v₀ => posOf (f v₀) (symList k) + 1)
    let rest := compileStmt ks ls vs symList q
    fun p =>
      let c := tbl.getD p.1 0
      rest (p.1, p.2.set idx (c :: p.2.getD idx []))
  | .peek k f q =>
    let idx := posOf k ks
    let tbl : List (List ℕ) :=
      vs.map (fun v₀ => posOf (f v₀ none) vs :: (symList k).map (fun a => posOf (f v₀ (some a)) vs))
    let rest := compileStmt ks ls vs symList q
    fun p =>
      let c := ((p.2.getD idx []).head?).getD 0
      let v' := (tbl.getD p.1 []).getD c 0
      rest (v', p.2)
  | .pop k f q =>
    let idx := posOf k ks
    let tbl : List (List ℕ) :=
      vs.map (fun v₀ => posOf (f v₀ none) vs :: (symList k).map (fun a => posOf (f v₀ (some a)) vs))
    let rest := compileStmt ks ls vs symList q
    fun p =>
      let st := p.2.getD idx []
      let c := st.head?.getD 0
      let v' := (tbl.getD p.1 []).getD c 0
      rest (v', p.2.set idx st.tail)
  | .load f q =>
    let tbl : List ℕ := vs.map (fun v₀ => posOf (f v₀) vs)
    let rest := compileStmt ks ls vs symList q
    fun p => rest (tbl.getD p.1 0, p.2)
  | .branch f q₁ q₂ =>
    let tbl : List Bool := vs.map f
    let r₁ := compileStmt ks ls vs symList q₁
    let r₂ := compileStmt ks ls vs symList q₂
    fun p => bif tbl.getD p.1 false then r₁ p else r₂ p
  | .goto f =>
    let tbl : List ℕ := vs.map (fun v₀ => posOf (f v₀) ls + 1)
    fun p => (tbl.getD p.1 0, p.1, p.2)
  | .halt =>
    fun p => (0, p.1, p.2)

open scoped Classical in
private lemma primrec_compileStmt {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*}
    (ks : List K) (ls : List Λ) (vs : List σ) (symList : ∀ k, List (Γ k))
    (q : TM2.Stmt Γ Λ σ) :
    Primrec (compileStmt ks ls vs symList q) := by
  induction q with
  | push k f q ih =>
    dsimp only [compileStmt]
    have hc : Primrec (fun p : ℕ × List (List ℕ) =>
        (vs.map (fun v₀ => posOf (f v₀) (symList k) + 1)).getD p.1 0) :=
      (Primrec.list_getD 0).comp (Primrec.const _) Primrec.fst
    have hst : Primrec (fun p : ℕ × List (List ℕ) => p.2.getD (posOf k ks) []) :=
      (Primrec.list_getD []).comp Primrec.snd (Primrec.const _)
    have hS' : Primrec (fun p : ℕ × List (List ℕ) =>
        p.2.set (posOf k ks) ((vs.map (fun v₀ => posOf (f v₀) (symList k) + 1)).getD p.1 0 ::
          p.2.getD (posOf k ks) [])) :=
      Primrec.list_set.comp Primrec.snd
        (Primrec.pair (Primrec.const _) (Primrec.list_cons.comp hc hst))
    exact ih.comp (Primrec.pair Primrec.fst hS')
  | peek k f q ih =>
    dsimp only [compileStmt]
    have hst : Primrec (fun p : ℕ × List (List ℕ) => p.2.getD (posOf k ks) []) :=
      (Primrec.list_getD []).comp Primrec.snd (Primrec.const _)
    have hc : Primrec (fun p : ℕ × List (List ℕ) => (p.2.getD (posOf k ks) []).head?.getD 0) :=
      Primrec.option_getD.comp (Primrec.list_head?.comp hst) (Primrec.const 0)
    have hrow : Primrec (fun p : ℕ × List (List ℕ) =>
        (vs.map (fun v₀ => posOf (f v₀ none) vs ::
          (symList k).map (fun a => posOf (f v₀ (some a)) vs))).getD p.1 []) :=
      (Primrec.list_getD []).comp (Primrec.const _) Primrec.fst
    have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
        ((vs.map (fun v₀ => posOf (f v₀ none) vs ::
          (symList k).map (fun a => posOf (f v₀ (some a)) vs))).getD p.1 []).getD
            ((p.2.getD (posOf k ks) []).head?.getD 0) 0) :=
      (Primrec.list_getD 0).comp hrow hc
    exact ih.comp (Primrec.pair hv' Primrec.snd)
  | pop k f q ih =>
    dsimp only [compileStmt]
    have hst : Primrec (fun p : ℕ × List (List ℕ) => p.2.getD (posOf k ks) []) :=
      (Primrec.list_getD []).comp Primrec.snd (Primrec.const _)
    have hc : Primrec (fun p : ℕ × List (List ℕ) => (p.2.getD (posOf k ks) []).head?.getD 0) :=
      Primrec.option_getD.comp (Primrec.list_head?.comp hst) (Primrec.const 0)
    have hrow : Primrec (fun p : ℕ × List (List ℕ) =>
        (vs.map (fun v₀ => posOf (f v₀ none) vs ::
          (symList k).map (fun a => posOf (f v₀ (some a)) vs))).getD p.1 []) :=
      (Primrec.list_getD []).comp (Primrec.const _) Primrec.fst
    have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
        ((vs.map (fun v₀ => posOf (f v₀ none) vs ::
          (symList k).map (fun a => posOf (f v₀ (some a)) vs))).getD p.1 []).getD
            ((p.2.getD (posOf k ks) []).head?.getD 0) 0) :=
      (Primrec.list_getD 0).comp hrow hc
    have hS' : Primrec (fun p : ℕ × List (List ℕ) =>
        p.2.set (posOf k ks) (p.2.getD (posOf k ks) []).tail) :=
      Primrec.list_set.comp Primrec.snd
        (Primrec.pair (Primrec.const _) (Primrec.list_tail.comp hst))
    exact ih.comp (Primrec.pair hv' hS')
  | load f q ih =>
    dsimp only [compileStmt]
    have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
        (vs.map (fun v₀ => posOf (f v₀) vs)).getD p.1 0) :=
      (Primrec.list_getD 0).comp (Primrec.const _) Primrec.fst
    exact ih.comp (Primrec.pair hv' Primrec.snd)
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmt]
    have hc : Primrec (fun p : ℕ × List (List ℕ) => (vs.map f).getD p.1 false) :=
      (Primrec.list_getD false).comp (Primrec.const _) Primrec.fst
    exact Primrec.cond hc ih₁ ih₂
  | goto f =>
    dsimp only [compileStmt]
    have hl : Primrec (fun p : ℕ × List (List ℕ) =>
        (vs.map (fun v₀ => posOf (f v₀) ls + 1)).getD p.1 0) :=
      (Primrec.list_getD 0).comp (Primrec.const _) Primrec.fst
    exact Primrec.pair hl (Primrec.pair Primrec.fst Primrec.snd)
  | halt =>
    exact Primrec.pair (Primrec.const 0) (Primrec.pair Primrec.fst Primrec.snd)

open scoped Classical in
private lemma compileStmt_correct {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ]
    (ks : List K) (hks_nd : ks.Nodup) (hks_mem : ∀ k, k ∈ ks)
    (ls : List Λ)
    (vs : List σ) (hvs_mem : ∀ v, v ∈ vs)
    (symFinset : ∀ k, Finset (Γ k))
    (symList : ∀ k, List (Γ k)) (hsym_iff : ∀ k a, a ∈ symList k ↔ a ∈ symFinset k)
    (q : TM2.Stmt Γ Λ σ) :
    (∀ k, stmtPushed k q ⊆ symFinset k) →
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      (∀ k, ∀ a ∈ S k, a ∈ symList k) →
      let res := TM2.stepAux q v S
      compileStmt ks ls vs symList q
          (posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) =
        (res.l.elim 0 (fun l => posOf l ls + 1),
         posOf res.var vs,
         ks.map (fun k => (res.stk k).map (fun a => posOf a (symList k) + 1))) := by
  induction q with
  | push k f q ih =>
    intro hpush v S hS
    dsimp only [compileStmt, TM2.stepAux]
    rw [getD_map_posOf (hvs_mem v), getD_map_posOf (hks_mem k)]
    have hset :
        (ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))).set (posOf k ks)
          ((posOf (f v) (symList k) + 1) :: (S k).map (fun a => posOf a (symList k) + 1)) =
        ks.map (fun k' => (Function.update S k (f v :: S k) k').map
          (fun a => posOf a (symList k') + 1)) := by
      rw [list_set_map_posOf hks_nd (hks_mem k)]
      apply List.map_congr_left
      intro k' _
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk]
    rw [hset]
    refine ih (fun k' => Finset.subset_union_right.trans (hpush k')) v
      (Function.update S k (f v :: S k)) (fun k' a ha => ?_)
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · rw [hsym_iff]
        apply hpush k'
        simp [stmtPushed]
      · exact hS k' a ha
    · simp only [Function.update_of_ne hk] at ha
      exact hS k' a ha
  | peek k f q ih =>
    intro hpush v S hS
    dsimp only [compileStmt, TM2.stepAux]
    rw [getD_map_posOf (hks_mem k), getD_map_posOf (hvs_mem v)]
    have hlookup :
        (posOf (f v none) vs :: (symList k).map (fun a => posOf (f v (some a)) vs)).getD
            (((S k).map (fun a => posOf a (symList k) + 1)).head?.getD 0) 0 =
          posOf (f v (S k).head?) vs := by
      cases hSk : S k with
      | nil => rfl
      | cons a tl =>
        have ha : a ∈ symList k := hS k a (by simp [hSk])
        simp only [List.map_cons, List.head?_cons, Option.getD_some, List.getD_cons_succ]
        exact getD_map_posOf ha (fun x => posOf (f v (some x)) vs) 0
    rw [hlookup]
    exact ih hpush (f v (S k).head?) S hS
  | pop k f q ih =>
    intro hpush v S hS
    dsimp only [compileStmt, TM2.stepAux]
    rw [getD_map_posOf (hks_mem k), getD_map_posOf (hvs_mem v)]
    have hlookup :
        (posOf (f v none) vs :: (symList k).map (fun a => posOf (f v (some a)) vs)).getD
            (((S k).map (fun a => posOf a (symList k) + 1)).head?.getD 0) 0 =
          posOf (f v (S k).head?) vs := by
      cases hSk : S k with
      | nil => rfl
      | cons a tl =>
        have ha : a ∈ symList k := hS k a (by simp [hSk])
        simp only [List.map_cons, List.head?_cons, Option.getD_some, List.getD_cons_succ]
        exact getD_map_posOf ha (fun x => posOf (f v (some x)) vs) 0
    rw [hlookup]
    have hset :
        (ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))).set (posOf k ks)
          ((S k).map (fun a => posOf a (symList k) + 1)).tail =
        ks.map (fun k' => (Function.update S k (S k).tail k').map
          (fun a => posOf a (symList k') + 1)) := by
      rw [list_set_map_posOf hks_nd (hks_mem k)]
      apply List.map_congr_left
      intro k' _
      by_cases hk : k' = k
      · subst hk; simp [List.map_tail]
      · simp [hk]
    rw [hset]
    refine ih hpush (f v (S k).head?) (Function.update S k (S k).tail) (fun k' a ha => ?_)
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self] at ha
      exact hS k' a (List.mem_of_mem_tail ha)
    · simp only [Function.update_of_ne hk] at ha
      exact hS k' a ha
  | load f q ih =>
    intro hpush v S hS
    dsimp only [compileStmt, TM2.stepAux]
    rw [getD_map_posOf (hvs_mem v)]
    exact ih hpush (f v) S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hpush v S hS
    dsimp only [compileStmt, TM2.stepAux]
    rw [getD_map_posOf (hvs_mem v)]
    cases f v with
    | false =>
      exact ih₂ (fun k => Finset.subset_union_right.trans (hpush k)) v S hS
    | true =>
      exact ih₁ (fun k => Finset.subset_union_left.trans (hpush k)) v S hS
  | goto f =>
    intro _ v S _
    dsimp only [compileStmt, TM2.stepAux]
    rw [getD_map_posOf (hvs_mem v)]
    rfl
  | halt =>
    intro _ _ _ _
    rfl

private def dispatchLabels {Λ : Type*}
    (body : Λ → (ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ))) :
    List Λ → ℕ → (ℕ × ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ))
  | [], _, cfg => cfg
  | l :: rest, idx, cfg =>
    bif decide (cfg.1 = idx) then body l cfg.2 else dispatchLabels body rest (idx + 1) cfg

private lemma primrec_dispatchLabels {Λ : Type*}
    (body : Λ → (ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ)))
    (hbody : ∀ l, Primrec (body l)) :
    ∀ (ls : List Λ) (idx : ℕ), Primrec (dispatchLabels body ls idx)
  | [], _ => Primrec.id
  | l :: rest, idx => by
    dsimp only [dispatchLabels]
    have hcond : Primrec (fun cfg : ℕ × ℕ × List (List ℕ) => decide (cfg.1 = idx)) :=
      primrec_nat_beq.comp Primrec.fst (Primrec.const idx)
    exact Primrec.cond hcond ((hbody l).comp Primrec.snd) (primrec_dispatchLabels body hbody rest (idx + 1))

private lemma dispatchLabels_zero {Λ : Type*}
    (body : Λ → (ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ))) :
    ∀ (ls : List Λ) (idx : ℕ) (v : ℕ) (S : List (List ℕ)),
      0 < idx → dispatchLabels body ls idx (0, v, S) = (0, v, S)
  | [], _, _, _, _ => rfl
  | l :: rest, idx, v, S, hpos => by
    have hne : (0 : ℕ) ≠ idx := by omega
    simp only [dispatchLabels, hne, decide_false, cond_false]
    exact dispatchLabels_zero body rest (idx + 1) v S (by omega)

private lemma dispatchLabels_posOf {Λ : Type*} [DecidableEq Λ]
    (body : Λ → (ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ))) :
    ∀ (ls : List Λ) (idx : ℕ) (l : Λ) (v : ℕ) (S : List (List ℕ)),
      l ∈ ls →
      dispatchLabels body ls idx (posOf l ls + idx, v, S) = body l (v, S)
  | [], _, _, _, _, hl => by cases hl
  | x :: rest, idx, l, v, S, hl => by
    simp only [posOf]
    by_cases hxl : x = l
    · subst hxl
      simp [dispatchLabels]
    · have hne : posOf l rest + 1 + idx ≠ idx := by omega
      simp only [hxl, ↓reduceIte, dispatchLabels, hne, decide_false, cond_false]
      have hmem : l ∈ rest := (List.mem_cons.mp hl).resolve_left (Ne.symm hxl)
      have heq : posOf l rest + 1 + idx = posOf l rest + (idx + 1) := by omega
      rw [heq]
      exact dispatchLabels_posOf body rest (idx + 1) l v S hmem

open scoped Classical in
private lemma primrec_initStacks {K : Type*} [DecidableEq K]
    (k₀ : K) (cF cT : ℕ) :
    ∀ (ks : List K),
      Primrec (fun bits : List Bool =>
        ks.map (fun k => if k = k₀ then bits.map (fun b => bif b then cT else cF) else []))
  | [] => Primrec.const []
  | k :: rest => by
    have hmap : Primrec (fun bits : List Bool => bits.map (fun b => bif b then cT else cF)) :=
      Primrec.list_map Primrec.id
        ((Primrec.cond Primrec.snd (Primrec.const cT) (Primrec.const cF)).to₂)
    have hhead : Primrec (fun bits : List Bool =>
        if k = k₀ then bits.map (fun b => bif b then cT else cF) else []) := by
      by_cases hk : k = k₀
      · simpa [hk] using hmap
      · simpa [hk] using (Primrec.const ([] : List ℕ))
    exact Primrec.list_cons.comp hhead (primrec_initStacks k₀ cF cT rest)

open scoped Classical in
theorem isPolyTime_computable (R : List Bool × List Bool → Bool) (hR : IsPolyTime R) :
    Computable R := by
  obtain ⟨M⟩ := hR
  let _ : Fintype M.tm.K := M.tm.kFin
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  let _ : Fintype M.tm.Λ := M.tm.ΛFin
  let _ : Fintype M.tm.σ := M.tm.σFin
  let ks : List M.tm.K := (Finset.univ : Finset M.tm.K).toList
  have hks_nd : ks.Nodup := Finset.nodup_toList _
  have hks_mem : ∀ k : M.tm.K, k ∈ ks := fun k => Finset.mem_toList.mpr (Finset.mem_univ k)
  let ls : List M.tm.Λ := (Finset.univ : Finset M.tm.Λ).toList
  have hls_mem : ∀ l : M.tm.Λ, l ∈ ls := fun l => Finset.mem_toList.mpr (Finset.mem_univ l)
  let vs : List M.tm.σ := (Finset.univ : Finset M.tm.σ).toList
  have hvs_mem : ∀ v : M.tm.σ, v ∈ vs := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  let symFinset : ∀ k : M.tm.K, Finset (M.tm.Γ k) := fun k =>
    (Finset.univ.biUnion fun l : M.tm.Λ => stmtPushed k (M.tm.m l)) ∪
    (if hk : M.tm.k₀ = k then
      {hk ▸ M.inputAlphabet.invFun false, hk ▸ M.inputAlphabet.invFun true} else ∅) ∪
    (if hk : M.tm.k₁ = k then
      {hk ▸ M.outputAlphabet.invFun false, hk ▸ M.outputAlphabet.invFun true} else ∅)
  let symList : ∀ k : M.tm.K, List (M.tm.Γ k) := fun k => (symFinset k).toList
  have hsym_iff : ∀ k (a : M.tm.Γ k), a ∈ symList k ↔ a ∈ symFinset k := fun _ _ => Finset.mem_toList
  have hin_mem : ∀ b : Bool, M.inputAlphabet.invFun b ∈ symList M.tm.k₀ := fun b => by
    rw [hsym_iff]
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    cases b <;> simp
  have hout_mem : ∀ b : Bool, M.outputAlphabet.invFun b ∈ symList M.tm.k₁ := fun b => by
    rw [hsym_iff]
    apply Finset.mem_union_right
    cases b <;> simp
  let encCfg : M.tm.Cfg → ℕ × ℕ × List (List ℕ) := fun c =>
    (c.l.elim 0 (fun l => posOf l ls + 1),
     posOf c.var vs,
     ks.map (fun k => (c.stk k).map (fun a => posOf a (symList k) + 1)))
  let good : M.tm.Cfg → Prop := fun c => ∀ k, ∀ a ∈ c.stk k, a ∈ symList k
  let stepCode : ℕ × ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ) :=
    dispatchLabels (fun l => compileStmt ks ls vs symList (M.tm.m l)) ls 1
  have hstep_prim : Primrec stepCode :=
    primrec_dispatchLabels _ (fun l => primrec_compileStmt ks ls vs symList (M.tm.m l)) ls 1
  have hstep_halt : ∀ v S, stepCode (0, v, S) = (0, v, S) := fun v S =>
    dispatchLabels_zero _ ls 1 v S (by omega)
  have hstep_sim : ∀ (s : ℕ) (c c' : M.tm.Cfg),
      good c → (flip bind M.tm.step)^[s] (some c) = some c' →
      good c' ∧ stepCode^[s] (encCfg c) = encCfg c' := by
    intro s
    induction s with
    | zero =>
      intro c c' hc h
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      exact ⟨hc, rfl⟩
    | succ s ih =>
      intro c c' hc h
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c with ⟨ol, v, S⟩
      cases ol with
      | none =>
        have hnone : M.tm.step ⟨none, v, S⟩ = none := rfl
        have hnil : ∀ n, (flip bind M.tm.step)^[n] none = none := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
        change (flip bind M.tm.step)^[s] (M.tm.step ⟨none, v, S⟩) = some c' at h
        rw [hnone, hnil] at h
        cases h
      | some l =>
        change (flip bind M.tm.step)^[s] (some (TM2.stepAux (M.tm.m l) v S)) = some c' at h
        have hpush : ∀ k, stmtPushed k (M.tm.m l) ⊆ symFinset k := fun k =>
          (Finset.subset_biUnion_of_mem (fun l' => stmtPushed k (M.tm.m l'))
            (Finset.mem_univ l)).trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hgood' : good (TM2.stepAux (M.tm.m l) v S) := fun k a ha => by
          rw [hsym_iff]
          exact stepAux_preserves symFinset (M.tm.m l) hpush v S
            (fun k' b hb => (hsym_iff k' b).mp (hc k' b hb)) k a ha
        have h1 : stepCode (encCfg ⟨some l, v, S⟩) = encCfg (TM2.stepAux (M.tm.m l) v S) := by
          dsimp only [stepCode, encCfg, Option.elim]
          rw [dispatchLabels_posOf _ ls 1 l _ _ (hls_mem l)]
          exact compileStmt_correct ks hks_nd hks_mem ls vs hvs_mem symFinset symList hsym_iff
            (M.tm.m l) hpush v S hc
        rw [h1]
        exact ih (TM2.stepAux (M.tm.m l) v S) c' hgood' h
  have hstep_halt_iter : ∀ (k : ℕ) (v : ℕ) (S : List (List ℕ)),
      stepCode^[k] (0, v, S) = (0, v, S) := by
    intro k v S
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hstep_halt, ih]
  let cF : ℕ := posOf (M.inputAlphabet.invFun false) (symList M.tm.k₀) + 1
  let cT : ℕ := posOf (M.inputAlphabet.invFun true) (symList M.tm.k₀) + 1
  let cOutTrue : ℕ := posOf (M.outputAlphabet.invFun true) (symList M.tm.k₁) + 1
  let initCode : List Bool × List Bool → ℕ × ℕ × List (List ℕ) := fun p =>
    (posOf M.tm.main ls + 1,
     posOf M.tm.initialState vs,
     ks.map (fun k => if k = M.tm.k₀ then (bitEncode p).map (fun b => bif b then cT else cF) else []))
  have hinit_prim : Primrec initCode :=
    Primrec.pair (Primrec.const _)
      (Primrec.pair (Primrec.const _)
        ((primrec_initStacks M.tm.k₀ cF cT ks).comp primrec_bitEncode_pair))
  let evalT : List Bool × List Bool → ℕ := fun p => M.time.eval (bitEncode p).length
  have hevalT_prim : Primrec evalT :=
    (primrec_poly_eval M.time).comp (Primrec.list_length.comp primrec_bitEncode_pair)
  let runCode : List Bool × List Bool → ℕ × ℕ × List (List ℕ) :=
    fun p => stepCode^[evalT p] (initCode p)
  have hrun_prim : Primrec runCode :=
    Primrec.nat_iterate hevalT_prim hinit_prim (hstep_prim.comp Primrec.snd).to₂
  let outCode : List Bool × List Bool → Bool := fun p =>
    decide ((((runCode p).2.2.getD (posOf M.tm.k₁ ks) []).head?).getD 0 = cOutTrue)
  have hout_prim : Primrec outCode := by
    have hstk : Primrec (fun p => (runCode p).2.2.getD (posOf M.tm.k₁ ks) []) :=
      (Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp hrun_prim)) (Primrec.const _)
    have hhd : Primrec (fun p => ((runCode p).2.2.getD (posOf M.tm.k₁ ks) []).head?.getD 0) :=
      Primrec.option_getD.comp (Primrec.list_head?.comp hstk) (Primrec.const 0)
    exact primrec_nat_beq.comp hhd (Primrec.const cOutTrue)
  refine (hout_prim.of_eq ?_).to_comp
  intro p
  let c0 := initList M.tm ((bitEncode p).map M.inputAlphabet.invFun)
  let c1 := haltList M.tm ((bitEncode (R p)).map M.outputAlphabet.invFun)
  have hgood0 : good c0 := fun k a ha => by
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hstk : c0.stk M.tm.k₀ = (bitEncode p).map M.inputAlphabet.invFun := by simp [c0, initList]
      rw [hstk] at ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact hin_mem b
    · have hstk : c0.stk k = [] := by simp [c0, initList, hk]
      rw [hstk] at ha
      cases ha
  have hinit_eq : initCode p = encCfg c0 := by
    simp only [initCode, encCfg, c0, Option.elim, Prod.mk.injEq]
    refine ⟨rfl, rfl, ?_⟩
    apply List.map_congr_left
    intro k _
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hstk : (initList M.tm ((bitEncode p).map M.inputAlphabet.invFun)).stk M.tm.k₀ =
          (bitEncode p).map M.inputAlphabet.invFun := by simp [initList]
      rw [hstk]
      simp only [↓reduceIte, List.map_map]
      apply List.map_congr_left
      intro b _
      cases b <;> rfl
    · have hstk : (initList M.tm ((bitEncode p).map M.inputAlphabet.invFun)).stk k = [] := by
        simp [initList, hk]
      rw [hstk]
      simp [hk]
  have hout := M.outputsFun p
  have hsim := (hstep_sim hout.steps c0 c1 hgood0 hout.evals_in_steps).2
  have hsteps_le : hout.steps ≤ evalT p := hout.steps_le_m
  have hrun_eq : runCode p = encCfg c1 := by
    dsimp only [runCode]
    rw [hinit_eq]
    have hsplit : evalT p = (evalT p - hout.steps) + hout.steps := (Nat.sub_add_cancel hsteps_le).symm
    rw [hsplit, Function.iterate_add_apply, hsim]
    exact hstep_halt_iter (evalT p - hout.steps) _ _
  dsimp only [outCode]
  rw [hrun_eq]
  have hstk1 : (encCfg c1).2.2.getD (posOf M.tm.k₁ ks) [] =
      [posOf (M.outputAlphabet.invFun (R p)) (symList M.tm.k₁) + 1] := by
    dsimp only [encCfg]
    rw [getD_map_posOf (hks_mem M.tm.k₁)]
    have h1 : c1.stk M.tm.k₁ = [M.outputAlphabet.invFun (R p)] := by
      simp [c1, haltList, bitEncode, BitstringEncoding.toEncoding]
    rw [h1]
    rfl
  rw [hstk1]
  have hhd_eq :
      ([posOf (M.outputAlphabet.invFun (R p)) (symList M.tm.k₁) + 1].head?).getD 0 =
        posOf (M.outputAlphabet.invFun (R p)) (symList M.tm.k₁) + 1 := rfl
  change decide (([posOf (M.outputAlphabet.invFun (R p)) (symList M.tm.k₁) + 1].head?).getD 0 = cOutTrue) = R p
  rw [hhd_eq]
  cases hRp : R p with
  | true =>
    simp [cOutTrue]
  | false =>
    rw [decide_eq_false_iff_not]
    intro heq
    have hpos := Nat.succ.inj heq
    have hsym := posOf_inj (hout_mem false) (hout_mem true) hpos
    have hbool : false = true := M.outputAlphabet.symm.injective hsym
    cases hbool

end Part1

/- ### Part 2: Closure of `IsPolyTime` under the tagged disjoint-pair verifier combinator -/

section Helpers

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_bind_none f n

end Helpers

section OutputLengthBound

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih => simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih => simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPushes]
    cases f v
    · simp only [cond_false]; have := ih₂ v S; omega
    · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
    cases cl with
    | none =>
      have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
      rw [hstep, iterate_bind_none] at h; nomatch h
    | some l =>
      have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
      rw [hstep] at h
      have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
      have hone := stepAux_stk_length_le (tm.m l) cv cs k
      have hmax := stmtMaxPushes_le_tmMaxPushes tm l
      calc (c'.stk k).length
          ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
        _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
            Nat.add_le_add_right hone _
        _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
            Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
        _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by
            rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hsteps
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
    by_cases h : k' = k
    · subst h; simp [mkCompStk, Function.update]; rfl
    · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
    by_cases h : k' = k
    · subst h; simp [mkCompStk, Function.update]; rfl
    · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    simp only [embedLeft, TM2.stepAux, mkCompStk]
    erw [update_mkCompStk_left]
    exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih => simp only [embedLeft, TM2.stepAux, mkCompStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    simp only [embedLeft, TM2.stepAux, mkCompStk]
    erw [update_mkCompStk_left]
    exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedLeft, TM2.stepAux]
    cases f v₁
    · exact ih₂ v₁ S₁
    · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    simp only [embedRight, TM2.stepAux, mkCompStk]
    erw [update_mkCompStk_right]
    exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih => simp only [embedRight, TM2.stepAux, mkCompStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    simp only [embedRight, TM2.stepAux, mkCompStk]
    erw [update_mkCompStk_right]
    exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedRight, TM2.stepAux]
    cases f v₂
    · exact ih₂ v₂ S₂
    · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState), mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState), mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps
  induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
    intro l v₁ v₁' S₁ S₁' h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
    change (flip bind (TM2.step m_host))^[steps]
      (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
        mkCompStk [] S₁ (fun _ => [])⟩) = _
    have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
    have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
        mkCompStk [] S₁ (fun _ => [])⟩ =
        some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
          (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
      simp [TM2.step, hm]
    rw [hMstep] at h
    rw [hHstep, stepAux_embedLeft]
    rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
    rw [hr] at h
    cases rl with
    | none =>
      cases steps with
      | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
      | succ steps' =>
        change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
        have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
        rw [hnone, iterate_bind_none] at h; nomatch h
    | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂), mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'), mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps
  induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
    intro l v₂ v₂' S₂ S₂' h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
    change (flip bind (TM2.step m_host))^[steps]
      (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
        mkCompStk [] (fun _ => []) S₂⟩) = _
    have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
    have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
        mkCompStk [] (fun _ => []) S₂⟩ =
        some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
          (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
      simp [TM2.step, hm]
    rw [hMstep] at h
    rw [hHstep, stepAux_embedRight]
    rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
    rw [hr] at h
    cases rl with
    | none =>
      cases steps with
      | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
      | succ steps' =>
        change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
        have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
        rw [hnone, iterate_bind_none] at h; nomatch h
    | some l' => exact ih l' rv v₂' rs S₂' h

private instance fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (CompStack K₁ K₂) :=
  Fintype.ofEquiv (Unit ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl () => .scratch
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .scratch => .inl ()
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (CompLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .rev1
        | .inl 1 => .rev2
        | .inl 2 => .done
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .rev1 => .inl 0
        | .rev2 => .inl 1
        | .done => .inl 2
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨h1⟩ := hf
  obtain ⟨h2⟩ := hg
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) := fintypeCompStack M₁.K M₂.K
  have : Fintype (CompLabel M₁.Λ M₂.Λ) := fintypeCompLabel M₁.Λ M₂.Λ
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
          some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
        have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
        change some (TM2.stepAux (tm.m .rev1) _ _) = _
        dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
        rw [hhd]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1
        erw [update_mkCompStk_left]
        congr 1; funext k
        by_cases hk : k = M₁.k₁
        · subst hk; simp
        · simp [haltList, hk]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
          some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ := by
        have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
            h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
        change some (TM2.stepAux (tm.m .rev1) _ _) = _
        dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
        rw [hhd]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 1; congr 1
        erw [update_mkCompStk_left, update_mkCompStk_scratch]
        dsimp only [mkCompStk]
        congr 1
        · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
        · funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp [haltList]
          · simp [haltList, hk]
      have hrest := ih (x :: acc)
      have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev_eq] at hrest
      exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
          some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
        change some (TM2.stepAux (tm.m .rev2) _ _) = _
        dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkCompStk_scratch]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk (x :: xs) (fun _ => [])
              (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
          some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk xs (fun _ => [])
              (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
        change some (TM2.stepAux (tm.m .rev2) _ _) = _
        dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 1; congr 1
        erw [update_mkCompStk_scratch, update_mkCompStk_right]
        dsimp only [mkCompStk]
        congr 1; funext k
        by_cases hk : k = M₂.k₀
        · subst hk; simp [initList]
        · simp [initList, hk]
      have hrest := ih (x :: acc)
      have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev_eq] at hrest
      exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (bitEncode a).length
      let y := bitEncode (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (bitEncode a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (bitEncode a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
          by_cases hk : k₁ = M₁.k₀
          · subst hk; simp [tm, mkCompStk]; rfl
          · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (bitEncode (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
          by_cases hk : k₂ = M₂.k₁
          · subst hk; simp [tm, mkCompStk]; rfl
          · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (bitEncode a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (bitEncode (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end Composition

section Pairing

private def dbits (x : List Bool) : List Bool := x.flatMap fun b => [true, b]

private lemma dbits_append (x y : List Bool) : dbits (x ++ y) = dbits x ++ dbits y :=
  List.flatMap_append

private lemma delimit_dbits (x : List Bool) : delimit x = dbits x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [delimit, dbits, ih]

private inductive PairStack (K₁ K₂ : Type)
  | inp | scr | out
  | left : K₁ → PairStack K₁ K₂
  | right : K₂ → PairStack K₁ K₂
  deriving DecidableEq

private inductive PairLabel (Λ₁ Λ₂ : Type)
  | cp1 | cp2 | out2a | out2b | out1a | out1b
  | left : Λ₁ → PairLabel Λ₁ Λ₂
  | right : Λ₂ → PairLabel Λ₁ Λ₂

private def PairΓ (M₁ M₂ : FinTM2) : PairStack M₁.K M₂.K → Type
  | .inp => Bool
  | .scr => Bool
  | .out => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def mkPairStk {M₁ M₂ : FinTM2}
    (i s o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : PairStack M₁.K M₂.K, List (PairΓ M₁ M₂ k)
  | .inp => i
  | .scr => s
  | .out => o
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkPairStk_inp {M₁ M₂ : FinTM2}
    (i i' s o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkPairStk i s o S₁ S₂) .inp i' = mkPairStk i' s o S₁ S₂ := by
  funext x; cases x <;> (simp [mkPairStk, Function.update]; rfl)

private lemma update_mkPairStk_scr {M₁ M₂ : FinTM2}
    (i s s' o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkPairStk i s o S₁ S₂) .scr s' = mkPairStk i s' o S₁ S₂ := by
  funext x; cases x <;> (simp [mkPairStk, Function.update]; rfl)

private lemma update_mkPairStk_out {M₁ M₂ : FinTM2}
    (i s o o' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkPairStk i s o S₁ S₂) .out o' = mkPairStk i s o' S₁ S₂ := by
  funext x; cases x <;> (simp [mkPairStk, Function.update]; rfl)

private lemma update_mkPairStk_left {M₁ M₂ : FinTM2}
    (i s o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkPairStk i s o S₁ S₂) (.left k) l =
      mkPairStk i s o (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | inp => simp [mkPairStk, Function.update]; rfl
  | scr => simp [mkPairStk, Function.update]; rfl
  | out => simp [mkPairStk, Function.update]; rfl
  | left k' =>
    by_cases h : k' = k
    · subst h; simp [mkPairStk, Function.update]; rfl
    · simp [mkPairStk, Function.update, h]; rfl
  | right k' => simp [mkPairStk, Function.update]; rfl

private lemma update_mkPairStk_right {M₁ M₂ : FinTM2}
    (i s o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkPairStk i s o S₁ S₂) (.right k) l =
      mkPairStk i s o S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | inp => simp [mkPairStk, Function.update]; rfl
  | scr => simp [mkPairStk, Function.update]; rfl
  | out => simp [mkPairStk, Function.update]; rfl
  | left k' => simp [mkPairStk, Function.update]; rfl
  | right k' =>
    by_cases h : k' = k
    · subst h; simp [mkPairStk, Function.update]; rfl
    · simp [mkPairStk, Function.update, h]; rfl

private def embedPLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (PairΓ M₁ M₂) (PairLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedPLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedPLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedPLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedPLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedPLeft q₁) (embedPLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .right M₂.main)

private def embedPRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (PairΓ M₁ M₂) (PairLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedPRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedPRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedPRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedPRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedPRight q₁) (embedPRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .out2a)

private lemma stepAux_embedPLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (i s o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedPLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkPairStk i s o S₁ S₂) =
      ⟨some (r.l.elim (.right M₂.main) .left), (vo, r.var, v₂), mkPairStk i s o r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    simp only [embedPLeft, TM2.stepAux, mkPairStk]
    erw [update_mkPairStk_left]
    exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih => simp only [embedPLeft, TM2.stepAux, mkPairStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    simp only [embedPLeft, TM2.stepAux, mkPairStk]
    erw [update_mkPairStk_left]
    exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedPLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedPLeft, TM2.stepAux]
    cases f v₁
    · exact ih₂ v₁ S₁
    · exact ih₁ v₁ S₁
  | goto f => simp [embedPLeft, TM2.stepAux]
  | halt => simp [embedPLeft, TM2.stepAux]

private lemma stepAux_embedPRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (i s o : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedPRight (M₁ := M₁) q) (vo, v₁, v₂) (mkPairStk i s o S₁ S₂) =
      ⟨some (r.l.elim .out2a .right), (vo, v₁, r.var), mkPairStk i s o S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    simp only [embedPRight, TM2.stepAux, mkPairStk]
    erw [update_mkPairStk_right]
    exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih => simp only [embedPRight, TM2.stepAux, mkPairStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    simp only [embedPRight, TM2.stepAux, mkPairStk]
    erw [update_mkPairStk_right]
    exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedPRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedPRight, TM2.stepAux]
    cases f v₂
    · exact ih₂ v₂ S₂
    · exact ih₁ v₂ S₂
  | goto f => simp [embedPRight, TM2.stepAux]
  | halt => simp [embedPRight, TM2.stepAux]

private lemma iterate_step_embedPLeft {M₁ M₂ : FinTM2}
    (m_host : PairLabel M₁.Λ M₂.Λ →
      TM2.Stmt (PairΓ M₁ M₂) (PairLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedPLeft (M₂ := M₂) (M₁.m l))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState), mkPairStk [] [] [] S₁ S₂⟩) =
        some ⟨some (.right M₂.main), (none, v₁', M₂.initialState), mkPairStk [] [] [] S₁' S₂⟩ := by
  intro steps
  induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
    intro l v₁ v₁' S₁ S₁' h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
    change (flip bind (TM2.step m_host))^[steps]
      (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
        mkPairStk [] [] [] S₁ S₂⟩) = _
    have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
    have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
        mkPairStk [] [] [] S₁ S₂⟩ =
        some (TM2.stepAux (embedPLeft (M₂ := M₂) (M₁.m l))
          (none, v₁, M₂.initialState) (mkPairStk [] [] [] S₁ S₂)) := by
      simp [TM2.step, hm]
    rw [hMstep] at h
    rw [hHstep, stepAux_embedPLeft]
    rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
    rw [hr] at h
    cases rl with
    | none =>
      cases steps with
      | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
      | succ steps' =>
        change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
        have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
        rw [hnone, iterate_bind_none] at h; nomatch h
    | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedPRight {M₁ M₂ : FinTM2}
    (m_host : PairLabel M₁.Λ M₂.Λ →
      TM2.Stmt (PairΓ M₁ M₂) (PairLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedPRight (M₁ := M₁) (M₂.m l))
    (S₁ : ∀ k, List (M₁.Γ k)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂), mkPairStk [] [] [] S₁ S₂⟩) =
        some ⟨some .out2a, (none, M₁.initialState, v₂'), mkPairStk [] [] [] S₁ S₂'⟩ := by
  intro steps
  induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
    intro l v₂ v₂' S₂ S₂' h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
    change (flip bind (TM2.step m_host))^[steps]
      (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
        mkPairStk [] [] [] S₁ S₂⟩) = _
    have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
    have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
        mkPairStk [] [] [] S₁ S₂⟩ =
        some (TM2.stepAux (embedPRight (M₁ := M₁) (M₂.m l))
          (none, M₁.initialState, v₂) (mkPairStk [] [] [] S₁ S₂)) := by
      simp [TM2.step, hm]
    rw [hMstep] at h
    rw [hHstep, stepAux_embedPRight]
    rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
    rw [hr] at h
    cases rl with
    | none =>
      cases steps with
      | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
      | succ steps' =>
        change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
        have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
        rw [hnone, iterate_bind_none] at h; nomatch h
    | some l' => exact ih l' rv v₂' rs S₂' h

private instance fintypePairStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (PairStack K₁ K₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl 0 => .inp
        | .inl 1 => .scr
        | .inl 2 => .out
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .inp => .inl 0
        | .scr => .inl 1
        | .out => .inl 2
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by
        rcases x with i | (k | k)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private instance fintypePairLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (PairLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 6 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .cp1
        | .inl 1 => .cp2
        | .inl 2 => .out2a
        | .inl 3 => .out2b
        | .inl 4 => .out1a
        | .inl 5 => .out1b
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .cp1 => .inl 0
        | .cp2 => .inl 1
        | .out2a => .inl 2
        | .out2b => .inl 3
        | .out1a => .inl 4
        | .out1b => .inl 5
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => (f a, g a)) := by
  obtain ⟨h1⟩ := hf
  obtain ⟨h2⟩ := hg
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (PairStack M₁.K M₂.K) := fintypePairStack M₁.K M₂.K
  have : Fintype (PairLabel M₁.Λ M₂.Λ) := fintypePairLabel M₁.Λ M₂.Λ
  let tm : FinTM2 :=
    { K := PairStack M₁.K M₂.K
      k₀ := .inp
      k₁ := .out
      Γ := PairΓ M₁ M₂
      Λ := PairLabel M₁.Λ M₂.Λ
      main := .cp1
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := fun l => match l with
        | .cp1 =>
            .pop .inp (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scr (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .cp1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .cp2)))
        | .cp2 =>
            .pop .scr (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.left M₁.k₀) (fun s => h1.inputAlphabet.invFun (s.1.getD false))
                  (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .cp2))))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .left M₁.main)))
        | .left l₁ => embedPLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedPRight (M₁ := M₁) (M₂.m l₂)
        | .out2a =>
            .pop (.right M₂.k₁) (fun s o => (o.map h2.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scr (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out2a)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out2b)))
        | .out2b =>
            .pop .scr (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .out (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out2b)))
                (.push .out (fun _ => false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out1a))))
        | .out1a =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scr (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out1a)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out1b)))
        | .out1b =>
            .pop .scr (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .out (fun s => s.1.getD false)
                  (.push .out (fun _ => true)
                    (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .out1b))))
                (.load (fun s => (none, s.2.1, s.2.2)) .halt)) }
  let v0 : Option Bool × M₁.σ × M₂.σ := (none, M₁.initialState, M₂.initialState)
  have hcp1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .cp1, v0, mkPairStk xs acc [] (fun _ => []) (fun _ => [])⟩
        (some ⟨some .cp2, v0, mkPairStk [] (xs.reverse ++ acc) [] (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step ⟨some .cp1, v0, mkPairStk [] acc [] (fun _ => []) (fun _ => [])⟩ =
          some ⟨some .cp2, v0, mkPairStk [] acc [] (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m .cp1) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkPairStk_inp]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step ⟨some .cp1, v0, mkPairStk (x :: xs) acc [] (fun _ => []) (fun _ => [])⟩ =
          some ⟨some .cp1, v0, mkPairStk xs (x :: acc) [] (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m .cp1) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 1; congr 1
        erw [update_mkPairStk_inp, update_mkPairStk_scr]; rfl
      have hrest := ih (x :: acc)
      have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest
  have hcp2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .cp2, v0, mkPairStk [] xs []
          (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk
          (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.left M₁.main), v0, mkPairStk [] [] []
          (initList M₁ ((xs.reverse ++ acc).map h1.inputAlphabet.invFun)).stk
          (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step ⟨some .cp2, v0, mkPairStk [] [] []
          (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk
          (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
          some ⟨some (.left M₁.main), v0, mkPairStk [] [] []
          (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk
          (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
        change some (TM2.stepAux (tm.m .cp2) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkPairStk_scr]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step ⟨some .cp2, v0, mkPairStk [] (x :: xs) []
          (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk
          (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
          some ⟨some .cp2, v0, mkPairStk [] xs []
          (initList M₁ ((x :: acc).map h1.inputAlphabet.invFun)).stk
          (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
        change some (TM2.stepAux (tm.m .cp2) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 1; congr 1
        erw [update_mkPairStk_scr, update_mkPairStk_left, update_mkPairStk_right]
        dsimp only [mkPairStk]
        congr 1
        · funext k; by_cases hk : k = M₁.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        · funext k; by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
      have hrest := ih (x :: acc)
      have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest
  have hout2a : ∀ (S₁ : ∀ k, List (M₁.Γ k)) (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .out2a, v0, mkPairStk [] acc [] S₁ (haltList M₂ (xs.map h2.outputAlphabet.invFun)).stk⟩
        (some ⟨some .out2b, v0, mkPairStk [] (xs.reverse ++ acc) [] S₁ (fun _ => [])⟩)
        (xs.length + 1) := by
    intro S₁ xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step
          ⟨some .out2a, v0, mkPairStk [] acc [] S₁ (haltList M₂ ([].map h2.outputAlphabet.invFun)).stk⟩ =
          some ⟨some .out2b, v0, mkPairStk [] acc [] S₁ (fun _ => [])⟩ := by
        have hhd : (haltList M₂ ([].map h2.outputAlphabet.invFun)).stk M₂.k₁ = [] := by simp [haltList]
        change some (TM2.stepAux (tm.m .out2a) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        rw [hhd]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkPairStk_right]
        congr 1; funext k; by_cases hk : k = M₂.k₁
        · subst hk; simp
        · simp [haltList, hk]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step
          ⟨some .out2a, v0, mkPairStk [] acc [] S₁ (haltList M₂ ((x :: xs).map h2.outputAlphabet.invFun)).stk⟩ =
          some ⟨some .out2a, v0, mkPairStk [] (x :: acc) [] S₁ (haltList M₂ (xs.map h2.outputAlphabet.invFun)).stk⟩ := by
        have hhd : (haltList M₂ ((x :: xs).map h2.outputAlphabet.invFun)).stk M₂.k₁ =
            h2.outputAlphabet.invFun x :: xs.map h2.outputAlphabet.invFun := by simp [haltList]
        change some (TM2.stepAux (tm.m .out2a) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        rw [hhd]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 1; congr 1
        erw [update_mkPairStk_right, update_mkPairStk_scr]
        dsimp only [mkPairStk]
        congr 1
        · exact congrArg (· :: acc) (h2.outputAlphabet.right_inv x)
        · funext k; by_cases hk : k = M₂.k₁
          · subst hk; simp [haltList]
          · simp [haltList, hk]
      have hrest := ih (x :: acc)
      have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest
  have hout2b : ∀ (S₁ : ∀ k, List (M₁.Γ k)) (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .out2b, v0, mkPairStk [] xs acc S₁ (fun _ => [])⟩
        (some ⟨some .out1a, v0, mkPairStk [] [] (false :: (xs.reverse ++ acc)) S₁ (fun _ => [])⟩)
        (xs.length + 1) := by
    intro S₁ xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step ⟨some .out2b, v0, mkPairStk [] [] acc S₁ (fun _ => [])⟩ =
          some ⟨some .out1a, v0, mkPairStk [] [] (false :: acc) S₁ (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m .out2b) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkPairStk_scr, update_mkPairStk_out]; rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step ⟨some .out2b, v0, mkPairStk [] (x :: xs) acc S₁ (fun _ => [])⟩ =
          some ⟨some .out2b, v0, mkPairStk [] xs (x :: acc) S₁ (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m .out2b) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 1; congr 1; erw [update_mkPairStk_scr, update_mkPairStk_out]; rfl
      have hrest := ih (x :: acc)
      have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest
  have hout1a : ∀ (o : List Bool) (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .out1a, v0, mkPairStk [] acc o (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .out1b, v0, mkPairStk [] (xs.reverse ++ acc) o (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro o xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step
          ⟨some .out1a, v0, mkPairStk [] acc o (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
          some ⟨some .out1b, v0, mkPairStk [] acc o (fun _ => []) (fun _ => [])⟩ := by
        have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
        change some (TM2.stepAux (tm.m .out1a) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        rw [hhd]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkPairStk_left]
        congr 1; funext k; by_cases hk : k = M₁.k₁
        · subst hk; simp
        · simp [haltList, hk]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step
          ⟨some .out1a, v0, mkPairStk [] acc o (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
          some ⟨some .out1a, v0, mkPairStk [] (x :: acc) o (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ := by
        have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
            h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
        change some (TM2.stepAux (tm.m .out1a) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        rw [hhd]
        simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, Option.getD_some,
          List.tail_cons]
        congr 1; congr 1
        erw [update_mkPairStk_left, update_mkPairStk_scr]
        dsimp only [mkPairStk]
        congr 1
        · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
        · funext k; by_cases hk : k = M₁.k₁
          · subst hk; simp [haltList]
          · simp [haltList, hk]
      have hrest := ih (x :: acc)
      have hrev : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest
  have hout1b : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .out1b, v0, mkPairStk [] xs acc (fun _ => []) (fun _ => [])⟩
        (some ⟨none, v0, mkPairStk [] [] (dbits xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      have hstep : tm.step ⟨some .out1b, v0, mkPairStk [] [] acc (fun _ => []) (fun _ => [])⟩ =
          some ⟨none, v0, mkPairStk [] [] acc (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m .out1b) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        congr 1; congr 1; erw [update_mkPairStk_scr]
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
      intro acc
      have hstep : tm.step ⟨some .out1b, v0, mkPairStk [] (x :: xs) acc (fun _ => []) (fun _ => [])⟩ =
          some ⟨some .out1b, v0, mkPairStk [] xs (true :: x :: acc) (fun _ => []) (fun _ => [])⟩ := by
        change some (TM2.stepAux (tm.m .out1b) _ _) = _
        dsimp only [tm, v0, TM2.stepAux, mkPairStk, PairΓ]
        simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 1; congr 1
        erw [update_mkPairStk_scr, update_mkPairStk_out, update_mkPairStk_out]; rfl
      have hrest := ih (true :: x :: acc)
      have hdb : dbits xs.reverse ++ true :: x :: acc = dbits (x :: xs).reverse ++ acc := by
        simp [List.reverse_cons, dbits, List.append_assoc]
      rw [hdb] at hrest
      exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + h1.time + h2.time +
      Polynomial.C 2 * outputPoly h1 + Polynomial.C 2 * outputPoly h2 + Polynomial.C 6
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun a => by
      let xs := bitEncode a
      let y1 := bitEncode (f a)
      let y2 := bitEncode (g a)
      have hinit_eq : initList tm (List.map (Equiv.refl Bool).invFun xs) =
          ⟨some .cp1, v0, mkPairStk xs [] [] (fun _ => []) (fun _ => [])⟩ := by
        have hm : List.map (Equiv.refl Bool).invFun xs = xs := by simp
        unfold initList
        congr 1; funext k
        cases k with
        | inp =>
          change List.map (Equiv.refl Bool).invFun xs = xs
          exact hm
        | scr => simp [tm, mkPairStk]; rfl
        | out => simp [tm, mkPairStk]; rfl
        | left _ => simp [tm, mkPairStk]; rfl
        | right _ => simp [tm, mkPairStk]; rfl
      have hhalt_eq : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (f a, g a))) =
          ⟨none, v0, mkPairStk [] [] (delimit y1 ++ y2) (fun _ => []) (fun _ => [])⟩ := by
        have hm : List.map (Equiv.refl Bool).invFun (bitEncode (f a, g a)) = delimit y1 ++ y2 := by
          change List.map id (delimit y1 ++ y2) = delimit y1 ++ y2
          simp
        unfold haltList
        congr 1; funext k
        cases k with
        | inp => simp [tm, mkPairStk]; rfl
        | scr => simp [tm, mkPairStk]; rfl
        | out =>
          change List.map (Equiv.refl Bool).invFun (bitEncode (f a, g a)) = delimit y1 ++ y2
          exact hm
        | left _ => simp [tm, mkPairStk]; rfl
        | right _ => simp [tm, mkPairStk]; rfl
      have hnil1 : (initList M₁ ([].map h1.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have hnil2 : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map (Equiv.refl Bool).invFun xs))
          (some ⟨some .cp2, v0, mkPairStk [] xs.reverse [] (fun _ => []) (fun _ => [])⟩)
          (xs.length + 1) := by
        rw [hinit_eq]; simpa using hcp1 xs []
      have hp2 : EvalsToInTime tm.step
          ⟨some .cp2, v0, mkPairStk [] xs.reverse [] (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.left M₁.main), v0, mkPairStk [] [] []
            (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk
            (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩)
          (xs.length + 1) := by
        have h := hcp2 xs.reverse []
        rw [hnil1, hnil2, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp3_raw := h1.outputsFun a
      have hp3 : EvalsToInTime tm.step
          ⟨some (.left M₁.main), v0, mkPairStk [] [] []
            (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk
            (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some (.right M₂.main), v0, mkPairStk [] [] []
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk
            (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩)
          (h1.time.eval xs.length) :=
        ⟨⟨hp3_raw.steps, iterate_step_embedPLeft tm.m (fun _ => rfl) _ hp3_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp3_raw.evals_in_steps⟩, hp3_raw.steps_le_m⟩
      have hp4_raw := h2.outputsFun a
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), v0, mkPairStk [] [] []
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk
            (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .out2a, v0, mkPairStk [] [] []
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk
            (haltList M₂ (y2.map h2.outputAlphabet.invFun)).stk⟩)
          (h2.time.eval xs.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedPRight tm.m (fun _ => rfl) _ hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .out2a, v0, mkPairStk [] [] []
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk
            (haltList M₂ (y2.map h2.outputAlphabet.invFun)).stk⟩
          (some ⟨some .out2b, v0, mkPairStk [] y2.reverse []
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (y2.length + 1) := by simpa using hout2a _ y2 []
      have hp6 : EvalsToInTime tm.step
          ⟨some .out2b, v0, mkPairStk [] y2.reverse []
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .out1a, v0, mkPairStk [] [] (false :: y2)
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (y2.length + 1) := by
        have h := hout2b (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk y2.reverse []
        simpa using h
      have hp7 : EvalsToInTime tm.step
          ⟨some .out1a, v0, mkPairStk [] [] (false :: y2)
            (haltList M₁ (y1.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .out1b, v0, mkPairStk [] y1.reverse (false :: y2)
            (fun _ => []) (fun _ => [])⟩)
          (y1.length + 1) := by simpa using hout1a (false :: y2) y1 []
      have hp8 : EvalsToInTime tm.step
          ⟨some .out1b, v0, mkPairStk [] y1.reverse (false :: y2) (fun _ => []) (fun _ => [])⟩
          (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (f a, g a)))))
          (y1.length + 1) := by
        rw [hhalt_eq]
        have h := hout1b y1.reverse (false :: y2)
        have heq : dbits y1.reverse.reverse ++ (false :: y2) = delimit y1 ++ y2 := by
          rw [List.reverse_reverse, delimit_dbits, List.append_assoc]; rfl
        rw [heq, List.length_reverse] at h
        exact h
      have hchain := (((((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans
        _ _ _ _ _ _ hp7).trans _ _ _ _ _ _ hp8)
      have hy1 : y1.length ≤ (outputPoly h1).eval xs.length := output_length_le_outputPoly h1 a
      have hy2 : y2.length ≤ (outputPoly h2).eval xs.length := output_length_le_outputPoly h2 a
      have hbound :
          (y1.length + 1) + ((y1.length + 1) + ((y2.length + 1) + ((y2.length + 1) +
            (h2.time.eval xs.length + (h1.time.eval xs.length +
              ((xs.length + 1) + (xs.length + 1))))))) ≤ T.eval xs.length := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end Pairing

section Primitives

private theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 1))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
    | 0 => s0
    | 1 => s1
    | 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro rest acc
      have hstep : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc []⟩ =
          some ⟨some 1, none, mkS rest acc []⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
          List.nil_append, mkS, List.head?_cons, List.tail_cons, hupd0]; rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
      intro rest acc
      have hstep : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
          some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
          mkS, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
          hupd0, hupd1]; rfl
      have hrest := ih rest (b :: acc)
      have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
      rw [hrev] at hrest
      exact evalsToInTime_step hstep hrest
  have hdrain : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkS rest s1 []⟩
        (some ⟨some 2, none, mkS [] s1 []⟩)
        (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
      intro s1
      have hstep : tm.step ⟨some 1, none, mkS [] s1 []⟩ = some ⟨some 2, none, mkS [] s1 []⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hupd0]; rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
      intro s1
      have hstep : tm.step ⟨some 1, none, mkS (b :: rest) s1 []⟩ =
          some ⟨some 1, none, mkS rest s1 []⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, hupd0]; rfl
      exact evalsToInTime_step hstep (ih s1)
  have hrev : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
      intro acc
      have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, hupd1]; rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
      intro acc
      have hstep' : tm.step ⟨some 2, none, mkS [] (b :: s1) acc⟩ =
          some ⟨some 2, none, mkS [] s1 (b :: acc)⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]; rfl
      have hrest := ih (b :: acc)
      have hrev_eq : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
      rw [hrev_eq] at hrest
      exact evalsToInTime_step hstep' hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some 0, none, mkS (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        change initList tm (List.map id (bitEncode p)) = _
        rw [List.map_id]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.1)) =
          ⟨none, none, mkS [] [] (bitEncode p.1)⟩ := by
        change haltList tm (List.map id (bitEncode p.1)) = _
        rw [List.map_id]; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have hp1 := hparse (bitEncode p.1) (bitEncode p.2) []
      have hp2 := hdrain (bitEncode p.2) (bitEncode p.1).reverse
      have hp3 := hrev (bitEncode p.1).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hp1 hp3
      have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [List.length_append, length_delimit]
      have hbound :
          (bitEncode p.1).length + 1 + ((bitEncode p.2).length + 1 + ((bitEncode p.1).length + 1)) ≤
            (Polynomial.X + Polynomial.C 2).eval (bitEncode p).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

private theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) .halt)) }
  have hskip : ∀ (l rest : List Bool),
      EvalsToInTime tm.step
        ⟨some (), none, fun _ => delimit l ++ rest⟩
        (some ⟨none, none, fun _ => rest⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro rest
      have hstep : tm.step ⟨some (), none, fun _ => delimit [] ++ rest⟩ =
          some ⟨none, none, fun _ => rest⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
          List.nil_append, List.head?_cons, List.tail_cons]; rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
      intro rest
      have hstep : tm.step ⟨some (), none, fun _ => delimit (b :: l) ++ rest⟩ =
          some ⟨some (), none, fun _ => delimit l ++ rest⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
          List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]; rfl
      exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some (), none, fun _ => delimit (bitEncode p.1) ++ bitEncode p.2⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.2)) =
          ⟨none, none, fun _ => bitEncode p.2⟩ := by
        change haltList tm (List.map id (bitEncode p.2)) = _; rw [List.map_id]; rfl
      have hrun := hskip (bitEncode p.1) (bitEncode p.2)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (bitEncode p.1).length + 1 ≤ Polynomial.X.eval (bitEncode p).length := by
        simp only [Polynomial.eval_X]
        change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
        rw [List.length_append, length_delimit]; omega
      exact evalsToInTime_mono hrun hbound }⟩

private theorem isPolyTime_const_false {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun _ : α => false) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool
      initialState := false
      m := fun _ =>
        .pop () (fun _ o => o.isSome)
          (.branch id
            (.load (fun _ => false) (.goto fun _ => ()))
            (.push () (fun _ => false) (.load (fun _ => false) .halt))) }
  have hdrain : ∀ (xs : List Bool),
      EvalsToInTime tm.step
        ⟨some (), false, fun _ => xs⟩
        (some ⟨none, false, fun _ => [false]⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      have hstep : tm.step ⟨some (), false, fun _ => []⟩ = some ⟨none, false, fun _ => [false]⟩ := rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
      have hstep : tm.step ⟨some (), false, fun _ => b :: xs⟩ = some ⟨some (), false, fun _ => xs⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, List.head?_cons, Option.isSome_some,
          id_eq, cond_true, List.tail_cons]; rfl
      exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun a => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode false))))
        ((Polynomial.X + 1).eval (bitEncode a).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some (), false, fun _ => bitEncode a⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; simp only [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode false)) =
          ⟨none, false, fun _ => [false]⟩ := rfl
      rw [hinit, hhalt]
      simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hdrain (bitEncode a) }⟩

private theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool × Bool
      initialState := (false, false)
      m := fun _ =>
        .pop () (fun s _ => s)
          (.pop () (fun _ o => (o.getD false, false))
            (.pop () (fun s _ => s)
              (.pop () (fun s o => (s.1, o.getD false))
                (.push () (fun s => s.1 && s.2)
                  (.load (fun _ => (false, false)) .halt))))) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun p =>
      { steps := 1
        evals_in_steps := by rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl
        steps_le_m := by simp } }⟩

private theorem isPolyTime_ite_bool :
    IsPolyTime (fun p : Bool × (Bool × Bool) => if p.1 then p.2.1 else p.2.2) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool × Bool × Bool
      initialState := (false, false, false)
      m := fun _ =>
        .pop () (fun s _ => s)
          (.pop () (fun _ o => (o.getD false, false, false))
            (.pop () (fun s _ => s)
              (.pop () (fun s _ => s)
                (.pop () (fun s o => (s.1, o.getD false, false))
                  (.pop () (fun s _ => s)
                    (.pop () (fun s o => (s.1, s.2.1, o.getD false))
                      (.push () (fun s => if s.1 then s.2.1 else s.2.2)
                        (.load (fun _ => (false, false, false)) .halt)))))))) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun p =>
      { steps := 1
        evals_in_steps := by
          rcases p with ⟨c, b₁, b₂⟩
          cases c <;> cases b₁ <;> cases b₂ <;> rfl
        steps_le_m := by simp } }⟩

private lemma bitEncode_listBool_nil : (bitEncode ([] : List Bool)) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private theorem isPolyTime_list_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Unit
      initialState := ()
      m := fun _ =>
        .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun l =>
      { steps := 1
        evals_in_steps := by
          change some (TM2.stepAux (tm.m ()) () (fun _ => List.map id (bitEncode l))) =
            some ⟨none, (), fun _ => List.map id (bitEncode l.tail)⟩
          simp only [List.map_id]
          rcases l with _ | ⟨b, t⟩ <;> rfl
        steps_le_m := by simp } }⟩

private theorem isPolyTime_list_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Bool
      main := false
      σ := Bool
      initialState := false
      m := fun
        | false =>
            .pop () (fun _ o => o.isSome)
              (.branch id
                (.load (fun _ => false) (.goto fun _ => true))
                (.push () (fun _ => true) (.load (fun _ => false) .halt)))
        | true =>
            .pop () (fun _ o => o.isSome)
              (.branch id
                (.load (fun _ => false) (.goto fun _ => true))
                (.push () (fun _ => false) (.load (fun _ => false) .halt))) }
  have hdrain : ∀ (xs : List Bool),
      EvalsToInTime tm.step
        ⟨some true, false, fun _ => xs⟩
        (some ⟨none, false, fun _ => [false]⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      have hstep : tm.step ⟨some true, false, fun _ => []⟩ =
          some ⟨none, false, fun _ => [false]⟩ := rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
      have hstep : tm.step ⟨some true, false, fun _ => b :: xs⟩ =
          some ⟨some true, false, fun _ => xs⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, List.head?_cons, Option.isSome_some,
          id_eq, cond_true, List.tail_cons]; rfl
      exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun l => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty))))
        ((Polynomial.X + 1).eval (bitEncode l).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some false, false, fun _ => bitEncode l⟩ := by
        change initList tm (List.map id (bitEncode l)) = _; simp only [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty)) =
          ⟨none, false, fun _ => [l.isEmpty]⟩ := rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
        refine evalsToInTime_mono (m₁ := 1) ?_ (by simp)
        exact evalsToInTime_step (b := ⟨none, false, fun _ => [true]⟩) rfl (EvalsToInTime.refl _ _)
      | cons b t =>
        have h1 : tm.step ⟨some false, false, fun _ => bitEncode (b :: t)⟩ =
            some ⟨some true, false, fun _ => b :: false :: bitEncode t⟩ := by
          rw [bitEncode_listBool_cons]; rfl
        have hrun := evalsToInTime_step h1 (hdrain (b :: false :: bitEncode t))
        refine evalsToInTime_mono hrun ?_
        simp only [bitEncode_listBool_cons, List.length_cons, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
        omega }⟩

private theorem isPolyTime_list_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Bool
      main := false
      σ := Bool × Bool
      initialState := (false, false)
      m := fun
        | false =>
            .pop () (fun s _ => s)
              (.pop () (fun _ o => (false, o.getD false))
                (.goto fun _ => true))
        | true =>
            .pop () (fun s o => (o.isSome, s.2))
              (.branch (fun s => s.1)
                (.load (fun s => (false, s.2)) (.goto fun _ => true))
                (.push () (fun s => s.2) (.load (fun _ => (false, false)) .halt))) }
  have hdrain : ∀ (xs : List Bool) (r : Bool),
      EvalsToInTime tm.step
        ⟨some true, (false, r), fun _ => xs⟩
        (some ⟨none, (false, false), fun _ => [r]⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro r
      have hstep : tm.step ⟨some true, (false, r), fun _ => []⟩ =
          some ⟨none, (false, false), fun _ => [r]⟩ := rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
      intro r
      have hstep : tm.step ⟨some true, (false, r), fun _ => b :: xs⟩ =
          some ⟨some true, (false, r), fun _ => xs⟩ := by
        simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, List.head?_cons, Option.isSome_some,
          cond_true, List.tail_cons]; rfl
      exact evalsToInTime_step hstep (ih r)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun l => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false)))))
        ((Polynomial.X + Polynomial.C 2).eval (bitEncode l).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some false, (false, false), fun _ => bitEncode l⟩ := by
        change initList tm (List.map id (bitEncode l)) = _; simp only [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false))) =
          ⟨none, (false, false), fun _ => [l.headD false]⟩ := rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
        have h1 : tm.step ⟨some false, (false, false), fun _ => []⟩ =
            some ⟨some true, (false, false), fun _ => []⟩ := rfl
        have hrun := evalsToInTime_step h1 (hdrain [] false)
        exact evalsToInTime_mono hrun (by simp)
      | cons b t =>
        have h1 : tm.step ⟨some false, (false, false), fun _ => bitEncode (b :: t)⟩ =
            some ⟨some true, (false, b), fun _ => false :: bitEncode t⟩ := by
          rw [bitEncode_listBool_cons]; rfl
        have hrun := evalsToInTime_step h1 (hdrain (false :: bitEncode t) b)
        refine evalsToInTime_mono hrun ?_
        simp only [bitEncode_listBool_cons, List.length_cons, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C]
        omega }⟩

end Primitives

section LengthBoundChecker

private def Run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c d : TM2.Cfg Γ Λ σ) : Prop :=
  (flip bind (TM2.step M))^[n] (some c) = some d

private lemma Run.zero {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} (c : TM2.Cfg Γ Λ σ) : Run M 0 c c := rfl

private lemma Run.head {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {n : ℕ} {c d e : TM2.Cfg Γ Λ σ}
    (h₁ : TM2.step M c = some d) (h₂ : Run M n d e) : Run M (n + 1) c e := by
  unfold Run; rw [iterate_succ_apply]; exact (congrArg _ h₁).trans h₂

private lemma Run.trans {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {n m : ℕ} {c d e : TM2.Cfg Γ Λ σ}
    (h₁ : Run M n c d) (h₂ : Run M m d e) : Run M (n + m) c e := by
  unfold Run at *; rw [add_comm, iterate_add_apply, h₁, h₂]

private lemma Run.of_eq {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {n m : ℕ} {c d : TM2.Cfg Γ Λ σ}
    (h : Run M n c d) (hn : n = m) : Run M m c d := hn ▸ h

private lemma Run.single {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {l : Λ} {v : σ} {S : ∀ k, List (Γ k)} {d : TM2.Cfg Γ Λ σ}
    (h : TM2.stepAux (M l) v S = d) : Run M 1 ⟨some l, v, S⟩ d :=
  Run.head (by simp [TM2.step, h]) (Run.zero _)

private abbrev cnt {α : Type} (u : α) (n : ℕ) : List α := List.replicate n u

private lemma cnt_succ {α : Type} (u : α) (n : ℕ) : cnt u (n + 1) = u :: cnt u n := rfl
private lemma cnt_zero {α : Type} (u : α) : cnt u 0 = [] := rfl
private lemma cnt_add {α : Type} (u : α) (m n : ℕ) : cnt u m ++ cnt u n = cnt u (m + n) :=
  (List.replicate_add m n u).symm

private def pushAll {K : Type} {Γ : K → Type} {Λ σ : Type}
    (ps : List (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  ps.foldr (fun p q => .push p.1 (fun _ => p.2) q) q

private def addU {K : Type} [DecidableEq K] {Γ : K → Type}
    (ps : List (Σ k, Γ k)) (i : ℕ) (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  fun k => (List.dlookup k ps).elim (S k) (fun x => cnt x i ++ S k)

private lemma addU_zero {K : Type} [DecidableEq K] {Γ : K → Type}
    (ps : List (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : addU ps 0 S = S := by
  funext k; unfold addU; cases List.dlookup k ps <;> rfl

private lemma addU_addU {K : Type} [DecidableEq K] {Γ : K → Type}
    (ps : List (Σ k, Γ k)) (i j : ℕ) (S : ∀ k, List (Γ k)) :
    addU ps i (addU ps j S) = addU ps (i + j) S := by
  funext k; unfold addU
  cases List.dlookup k ps <;> simp [← List.append_assoc]

private lemma addU_of_not_mem {K : Type} [DecidableEq K] {Γ : K → Type}
    {ps : List (Σ k, Γ k)} {k : K} (hk : k ∉ ps.keys) (i : ℕ) (S : ∀ k, List (Γ k)) :
    addU ps i S k = S k := by simp [addU, List.dlookup_eq_none.2 hk]

private lemma addU_update {K : Type} [DecidableEq K] {Γ : K → Type}
    {ps : List (Σ k, Γ k)} {k : K} (hk : k ∉ ps.keys) (i : ℕ)
    (S : ∀ k, List (Γ k)) (l : List (Γ k)) :
    addU ps i (update S k l) = update (addU ps i S) k l := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [addU_of_not_mem hk]
  · simp only [addU, update_of_ne h]

private lemma stepAux_pushAll {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {ps : List (Σ k, Γ k)} (hps : ps.NodupKeys) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushAll ps q) v S = TM2.stepAux q v (addU ps 1 S) := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, x⟩ := p
    rw [List.nodupKeys_cons] at hps
    simp only [pushAll, List.foldr_cons, TM2.stepAux] at ih ⊢
    rw [ih hps.2]
    congr 1; funext k
    by_cases h : k = a
    · subst h; simp [addU, List.dlookup_eq_none.2 hps.1, List.dlookup_cons_eq]
    · simp only [addU, update_of_ne h, List.dlookup_cons_ne ps ⟨a, x⟩ h]

private def xfer {K : Type} {Γ : K → Type} {Λ : Type}
    (k : K) (ps : List (Σ k, Γ k)) (self next : Λ) : TM2.Stmt Γ Λ Bool :=
  .pop k (fun _ o => o.isSome)
    (.branch id (pushAll ps (.goto fun _ => self)) (.goto fun _ => next))

private lemma xfer_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {self next : Λ} {k : K} {ps : List (Σ k, Γ k)}
    (hp : M self = xfer k ps self next) (hps : ps.NodupKeys) (hk : k ∉ ps.keys) (u : Γ k) :
    ∀ (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), S k = cnt u n →
      Run M (n + 1) ⟨some self, v, S⟩ ⟨some next, false, addU ps n (update S k [])⟩ := by
  intro n
  induction n with
  | zero =>
    intro v S hS
    have hu : update S k [] = S := by rw [← cnt_zero u, ← hS, update_eq_self]
    refine Run.single ?_
    simp only [hp, xfer, TM2.stepAux, hS, cnt_zero, List.head?_nil, Option.isSome_none,
      List.tail_nil, id_eq, cond_false, addU_zero]
  | succ n ih =>
    intro v S hS
    set S₁ := addU ps 1 (update S k (cnt u n)) with hS₁
    have h₁ : S₁ k = cnt u n := by rw [hS₁, addU_of_not_mem hk, update_self]
    have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, true, S₁⟩ := by
      simp only [TM2.step, hp, xfer, TM2.stepAux, hS, cnt_succ, List.head?_cons,
        Option.isSome_some, List.tail_cons, id_eq, cond_true, stepAux_pushAll hps, hS₁]
    have key := Run.head hstep (ih true S₁ h₁)
    have : addU ps n (update S₁ k []) = addU ps (n + 1) (update S k []) := by
      rw [hS₁, ← addU_update hk, update_idem, addU_addU, add_comm]
    rw [this] at key
    exact key

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  xs.foldr (fun x q => .push k (fun _ => x) q) q

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushList k xs q) v S = TM2.stepAux q v (update S k (xs.reverse ++ S k)) := by
  induction xs generalizing S with
  | nil => simp [pushList]
  | cons x xs ih =>
    simp only [pushList, List.foldr_cons, TM2.stepAux] at ih ⊢
    rw [ih, update_self, update_idem]; simp

private def emitR {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) (ys : List (Γ k)) (next : Λ) : TM2.Stmt Γ Λ σ :=
  pushList k ys.reverse (.goto fun _ => next)

private lemma emitR_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {self next : Λ} {k : K} {ys : List (Γ k)}
    (hp : M self = emitR k ys next) (v : σ) (S : ∀ k, List (Γ k)) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S k (ys ++ S k)⟩ :=
  Run.single (by rw [hp, emitR, stepAux_pushList, List.reverse_reverse]; rfl)

private def sumFrom (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => f i + sumFrom f (i + 1) j

private lemma sumFrom_const (c i j : ℕ) : sumFrom (fun _ => c) i j = j * c := by
  induction j generalizing i with
  | zero => simp [sumFrom]
  | succ j ih => rw [sumFrom, ih, Nat.succ_mul, Nat.add_comm]

private def forHead {K : Type} {Γ : K → Type} {Λ : Type}
    (c cd : K) (ucd : Γ cd) (body rest : Λ) : TM2.Stmt Γ Λ Bool :=
  .pop c (fun _ o => o.isSome) <| .branch id
    (.push cd (fun _ => ucd) <| .goto fun _ => body) (.goto fun _ => rest)

private lemma forLoop_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {c cd : K} {uc : Γ c} {ucd : Γ cd} {head body rest next : Λ}
    (hHead : M head = forHead c cd ucd body rest)
    (hRest : M rest = xfer cd [⟨c, uc⟩] rest next) (hc : c ≠ cd) (n : ℕ)
    (P : ℕ → (∀ k, List (Γ k)) → Prop)
    (hP : ∀ i S S', (∀ k, k ≠ c → k ≠ cd → S' k = S k) → P i S → P i S')
    (cost : ℕ → ℕ)
    (hbody : ∀ i < n, ∀ S : ∀ k, List (Γ k), S c = cnt uc (n - 1 - i) → S cd = cnt ucd (i + 1) →
      P i S → ∃ (v' : Bool) (S' : ∀ k, List (Γ k)),
        Run M (cost i) ⟨some body, true, S⟩ ⟨some head, v', S'⟩ ∧
        S' c = S c ∧ S' cd = S cd ∧ P (i + 1) S')
    (v : Bool) (S : ∀ k, List (Γ k)) (hSc : S c = cnt uc n) (hScd : S cd = []) (h0 : P 0 S) :
    ∃ S' : ∀ k, List (Γ k),
      Run M (sumFrom (fun i => cost i + 1) 0 n + n + 2) ⟨some head, v, S⟩
        ⟨some next, false, S'⟩ ∧
      S' c = cnt uc n ∧ S' cd = [] ∧ P n S' := by
  have loop : ∀ j i, i + j = n → ∀ (v : Bool) (S : ∀ k, List (Γ k)), S c = cnt uc j →
      S cd = cnt ucd i → P i S → ∃ S' : ∀ k, List (Γ k),
        Run M (sumFrom (fun i => cost i + 1) i j + 1) ⟨some head, v, S⟩
          ⟨some rest, false, S'⟩ ∧ S' c = [] ∧ S' cd = cnt ucd n ∧ P n S' := by
    intro j
    induction j with
    | zero =>
      intro i hi v S h1 h2 h3
      obtain rfl : i = n := by omega
      refine ⟨S, Run.single ?_, h1, h2, h3⟩
      have hu : update S c [] = S := by rw [← cnt_zero uc, ← h1, update_eq_self]
      simp only [hHead, forHead, TM2.stepAux, h1, cnt_zero, List.head?_nil, List.tail_nil,
        Option.isSome_none, id_eq, cond_false, hu]
    | succ j ih =>
      intro i hi v S h1 h2 h3
      set S₁ := update (update S c (cnt uc j)) cd (ucd :: cnt ucd i) with hS₁
      have h₁c : S₁ c = cnt uc (n - 1 - i) := by
        rw [hS₁, update_of_ne hc, update_self]; congr 1; omega
      have h₁cd : S₁ cd = cnt ucd (i + 1) := by rw [hS₁, update_self]; rfl
      have h₁P : P i S₁ := hP i S S₁ (fun k hk1 hk2 => by
        rw [hS₁, update_of_ne hk2, update_of_ne hk1]) h3
      obtain ⟨v', S₂, hrun, h₂c, h₂cd, h₂P⟩ := hbody i (by omega) S₁ h₁c h₁cd h₁P
      obtain ⟨S', hrun', h'c, h'cd, h'P⟩ := ih (i + 1) (by omega) v' S₂
        (by rw [h₂c, h₁c]; congr 1; omega) (by rw [h₂cd, h₁cd]) h₂P
      refine ⟨S', ?_, h'c, h'cd, h'P⟩
      have hstep : TM2.step M ⟨some head, v, S⟩ = some ⟨some body, true, S₁⟩ := by
        simp only [TM2.step, hHead, forHead, TM2.stepAux, h1, cnt_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, id_eq, cond_true, update_of_ne (Ne.symm hc), h2, hS₁]
      refine (Run.head hstep (hrun.trans hrun')).of_eq ?_
      simp only [sumFrom]; omega
  obtain ⟨S', hrun, h'c, h'cd, h'P⟩ := loop n 0 (by omega) v S hSc hScd h0
  have hx := xfer_run hRest (by simp [List.NodupKeys]) (by simpa using hc.symm) ucd n false S' h'cd
  refine ⟨_, (hrun.trans hx).of_eq (by omega), ?_, ?_, ?_⟩
  · simp [addU, List.dlookup_cons_eq, update_of_ne hc, h'c]
  · simp [addU, List.dlookup_cons_ne [] ⟨c, uc⟩ (Ne.symm hc), update_self]
  · exact hP n S' _ (fun k hk1 hk2 => by
      simp [addU, List.dlookup_cons_ne [] ⟨c, uc⟩ hk1, update_of_ne hk2]) h'P

private lemma copy_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {a c t : K} {ua : Γ a} {uc : Γ c} {ut : Γ t} {l₁ l₂ next : Λ}
    (h₁ : M l₁ = xfer a [⟨c, uc⟩, ⟨t, ut⟩] l₁ l₂) (h₂ : M l₂ = xfer t [⟨a, ua⟩] l₂ next)
    (hac : a ≠ c) (hat : a ≠ t) (hct : c ≠ t) (m p : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (ha : S a = cnt ua m) (hc : S c = cnt uc p) (ht : S t = []) :
    Run M (2 * m + 2) ⟨some l₁, v, S⟩ ⟨some next, false, update S c (cnt uc (m + p))⟩ := by
  have r₁ := xfer_run h₁ (by simp [List.NodupKeys, hct]) (by simp [hac, hat]) ua m v S ha
  set S₁ := addU [⟨c, uc⟩, ⟨t, ut⟩] m (update S a []) with hS₁
  have h₁t : S₁ t = cnt ut m := by
    simp [hS₁, addU, List.dlookup_cons_ne [⟨t, ut⟩] ⟨c, uc⟩ hct.symm, List.dlookup_cons_eq,
      update_of_ne hat.symm, ht]
  have r₂ := xfer_run h₂ (by simp [List.NodupKeys]) (by simp [hat.symm]) ut m false S₁ h₁t
  have hfin : addU [⟨a, ua⟩] m (update S₁ t []) = update S c (cnt uc (m + p)) := by
    funext k
    by_cases hka : k = a
    · subst hka
      simp [addU, List.dlookup_cons_eq, update_of_ne hat, hS₁,
        List.dlookup_cons_ne [⟨t, ut⟩] ⟨c, uc⟩ hac, List.dlookup_cons_ne [] ⟨t, ut⟩ hat,
        update_of_ne hac, ha]
    simp only [addU, List.dlookup_cons_ne [] ⟨a, ua⟩ hka, List.dlookup_nil, Option.elim_none]
    by_cases hkt : k = t
    · subst hkt; rw [update_self, update_of_ne hct.symm, ht]
    rw [update_of_ne hkt]
    by_cases hkc : k = c
    · subst hkc
      simp [hS₁, addU, List.dlookup_cons_eq, update_of_ne (Ne.symm hac), hc]
    simp [hS₁, addU, List.dlookup_cons_ne [⟨t, ut⟩] ⟨c, uc⟩ hkc,
      List.dlookup_cons_ne [] ⟨t, ut⟩ hkt, update_of_ne hka, update_of_ne hkc]
  rw [hfin] at r₂
  exact (r₁.trans r₂).of_eq (by omega)

private lemma mul_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {a ad b c t : K}
    {ua : Γ a} {uad : Γ ad} {ub : Γ b} {uc : Γ c} {ut : Γ t}
    {head body l₂ rest next : Λ}
    (hHead : M head = forHead a ad uad body rest)
    (hBody : M body = xfer b [⟨c, uc⟩, ⟨t, ut⟩] body l₂)
    (hL₂ : M l₂ = xfer t [⟨b, ub⟩] l₂ head)
    (hRest : M rest = xfer ad [⟨a, ua⟩] rest next)
    (hnd : [a, ad, b, c, t].Nodup) (m n p : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (ha : S a = cnt ua m) (had : S ad = []) (hb : S b = cnt ub n) (hc : S c = cnt uc p)
    (ht : S t = []) :
    Run M (m * (2 * n + 3) + m + 2) ⟨some head, v, S⟩
      ⟨some next, false, update S c (cnt uc (m * n + p))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨haad, hab, hac, hat⟩, ⟨hadb, hadc, hadt⟩, ⟨hbc, hbt⟩, hct, -⟩ := hnd
  let P : ℕ → (∀ k, List (Γ k)) → Prop := fun i S' =>
    ∀ k, k ≠ a → k ≠ ad → S' k = update S c (cnt uc (i * n + p)) k
  have h0 : P 0 S := fun k _ _ => by
    by_cases hkc : k = c
    · subst hkc; rw [update_self, hc]; simp
    · rw [update_of_ne hkc]
  obtain ⟨S', hrun, h'a, h'ad, h'P⟩ := forLoop_run (c := a) (cd := ad) (uc := ua) (ucd := uad)
    hHead hRest haad m P (fun i S₁ S₂ h hP k h1 h2 => by rw [h k h1 h2, hP k h1 h2])
    (fun _ => 2 * n + 2)
    (fun i _ S₁ h₁a h₁ad hP => by
      have hb₁ : S₁ b = cnt ub n := by rw [hP b (Ne.symm hab) (Ne.symm hadb), update_of_ne hbc, hb]
      have hc₁ : S₁ c = cnt uc (i * n + p) := by rw [hP c (Ne.symm hac) (Ne.symm hadc), update_self]
      have ht₁ : S₁ t = [] := by rw [hP t (Ne.symm hat) (Ne.symm hadt), update_of_ne (Ne.symm hct), ht]
      refine ⟨_, _, copy_run hBody hL₂ hbc hbt hct n (i * n + p) true S₁ hb₁ hc₁ ht₁,
        by rw [update_of_ne hac], by rw [update_of_ne hadc], fun k h1 h2 => ?_⟩
      by_cases hkc : k = c
      · subst hkc; rw [update_self, update_self]; congr 1; rw [Nat.succ_mul]; omega
      · rw [update_of_ne hkc, hP k h1 h2, update_of_ne hkc, update_of_ne hkc])
    v S ha had h0
  have hS' : S' = update S c (cnt uc (m * n + p)) := by
    funext k
    by_cases hka : k = a
    · subst hka; rw [h'a, update_of_ne hac, ha]
    by_cases hkad : k = ad
    · subst hkad; rw [h'ad, update_of_ne hadc, had]
    exact h'P k hka hkad
  rw [hS', sumFrom_const] at hrun
  exact hrun

private inductive MS | head | body | l2 | rest deriving DecidableEq
private instance : Fintype MS where
  elems := ⟨↑[MS.head, MS.body, MS.l2, MS.rest], by decide⟩
  complete := fun x => by cases x <;> decide

private inductive HW | mul (s : MS) | drn | mv | add deriving DecidableEq, Fintype

private inductive Cnt | N | W | A | Q | AD | TMP deriving DecidableEq
private instance : Fintype Cnt where
  elems := ⟨↑[Cnt.N, Cnt.W, Cnt.A, Cnt.Q, Cnt.AD, Cnt.TMP], by decide⟩
  complete := fun c => by cases c <;> decide

private inductive LStack | inp | out | c (x : Cnt) deriving DecidableEq, Fintype

private abbrev LGamma : LStack → Type
  | .inp => Bool
  | .out => Bool
  | .c _ => Unit

private def sview (F : Cnt → ℕ) (i o : List Bool) : ∀ k, List (LGamma k)
  | .inp => i
  | .out => o
  | .c x => cnt () (F x)

private lemma update_sview_inp (F : Cnt → ℕ) (i o l : List Bool) :
    update (sview F i o) .inp l = sview F l o := by
  funext k; cases k <;> simp [sview]

private lemma update_sview_out (F : Cnt → ℕ) (i o l : List Bool) :
    update (sview F i o) .out l = sview F i l := by
  funext k; cases k <;> simp [sview]

private lemma update_sview_c (F : Cnt → ℕ) (i o : List Bool) (x : Cnt) (n : ℕ) :
    update (sview F i o) (.c x) (cnt () n) = sview (update F x n) i o := by
  funext k; cases k with
  | inp => simp [sview]
  | out => simp [sview]
  | c y =>
    by_cases h : y = x
    · subst h; simp [sview]
    · simp [sview, h]

private lemma update_sview_c_nil (F : Cnt → ℕ) (i o : List Bool) (x : Cnt) :
    update (sview F i o) (.c x) [] = sview (update F x 0) i o :=
  update_sview_c F i o x 0

private def mulS {Λ : Type} (a ad b c t : Cnt) (mk : MS → Λ) (next : Λ) :
    MS → TM2.Stmt LGamma Λ Bool
  | .head => forHead (.c a) (.c ad) () (mk .body) (mk .rest)
  | .body => xfer (.c b) [⟨.c c, ()⟩, ⟨.c t, ()⟩] (mk .body) (mk .l2)
  | .l2 => xfer (.c t) [⟨.c b, ()⟩] (mk .l2) (mk .head)
  | .rest => xfer (.c ad) [⟨.c a, ()⟩] (mk .rest) next

private def hornS {Λ : Type} (b acc q ad t : Cnt) (a : ℕ) (mk : HW → Λ) (next : Λ) :
    HW → TM2.Stmt LGamma Λ Bool
  | .mul s => mulS acc ad b q t (fun s => mk (.mul s)) (mk .drn) s
  | .drn => xfer (.c acc) [] (mk .drn) (mk .mv)
  | .mv => xfer (.c q) [⟨.c acc, ()⟩] (mk .mv) (mk .add)
  | .add => emitR (.c acc) (List.replicate a ()) next

private def hornStep (A b : ℕ) : ℕ := A * (2 * b + 3) + A + 2 + (A + 1) + (A * b + 1) + 1

private lemma horn_round {Λ : Type} {M : Λ → TM2.Stmt LGamma Λ Bool}
    {b acc q ad t : Cnt} {a : ℕ} {mk : HW → Λ} {next : Λ}
    (hp : ∀ s, M (mk s) = hornS b acc q ad t a mk next s)
    (hnd : [b, acc, q, ad, t].Nodup) (F : Cnt → ℕ) (hq : F q = 0) (had : F ad = 0)
    (ht : F t = 0) (v : Bool) (i o : List Bool) :
    Run M (hornStep (F acc) (F b)) ⟨some (mk (.mul .head)), v, sview F i o⟩
      ⟨some next, false, sview (update F acc (F acc * F b + a)) i o⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hba, hbq, hbad, hbt⟩, ⟨haq, haad, hat⟩, ⟨hqad, hqt⟩, hadt, -⟩ := hnd
  have r1 := mul_run (M := M) (a := .c acc) (ad := .c ad) (b := .c b) (c := .c q) (t := .c t)
    (ua := ()) (uad := ()) (ub := ()) (uc := ()) (ut := ())
    (hp (.mul .head)) (hp (.mul .body)) (hp (.mul .l2)) (hp (.mul .rest))
    (by simp [haad, Ne.symm hba, haq, hat, Ne.symm hbad, Ne.symm hqad, hadt, hbq, hbt, hqt])
    (F acc) (F b) (F q) v (sview F i o) rfl (by simp [sview, had]) rfl rfl (by simp [sview, ht])
  rw [update_sview_c] at r1
  set F1 := update F q (F acc * F b + F q) with hF1
  have r2 := xfer_run (M := M) (hp .drn) (by simp [List.NodupKeys]) (by simp) () (F1 acc) false
    (sview F1 i o) rfl
  rw [show addU [] (F1 acc) (update (sview F1 i o) (.c acc) []) = sview (update F1 acc 0) i o from
    update_sview_c_nil F1 i o acc] at r2
  set F2 := update F1 acc 0 with hF2
  have r3 := xfer_run (M := M) (hp .mv) (by simp [List.NodupKeys]) (by simpa using Ne.symm haq)
    () (F2 q) false (sview F2 i o) rfl
  have hF1a : F1 acc = F acc := by rw [hF1, update_of_ne haq]
  have hF2q : F2 q = F acc * F b := by
    rw [hF2, update_of_ne (Ne.symm haq), hF1, update_self, hq, add_zero]
  set F3 := update (update F2 q 0) acc (F2 q) with hF3
  have h3eq : addU [⟨.c acc, ()⟩] (F2 q) (update (sview F2 i o) (.c q) []) = sview F3 i o := by
    funext k; cases k with
    | inp => simp [addU, sview]
    | out => simp [addU, sview]
    | c z =>
      by_cases hz : z = acc
      · subst hz
        have hneq : LStack.c z ≠ LStack.c q := by simpa using haq
        simp [addU, List.dlookup_cons_eq, update_of_ne hneq, sview, hF2, hF3]
      · have hne : LStack.c z ≠ LStack.c acc := by simpa using hz
        simp only [addU, List.dlookup_cons_ne [] (⟨LStack.c acc, ()⟩ : Σ k, LGamma k) hne,
          List.dlookup_nil, Option.elim_none]
        by_cases hzq : z = q
        · subst hzq; simp [sview, hF3, hz]
        · simp [sview, hF3, hz, hzq]
  rw [h3eq] at r3
  have r4 := emitR_run (M := M) (hp .add) false (sview F3 i o)
  have h4eq : update (sview F3 i o) (.c acc) (List.replicate a () ++ sview F3 i o (.c acc)) =
      sview (update F acc (F acc * F b + a)) i o := by
    have hF3a : F3 acc = F acc * F b := by rw [hF3, update_self, hF2q]
    rw [show sview F3 i o (.c acc) = cnt () (F3 acc) from rfl,
      show List.replicate a () = cnt () a from rfl, cnt_add, update_sview_c]
    congr 1; funext z
    by_cases h1 : z = acc
    · subst h1; rw [update_self, update_self, hF3a, add_comm]
    rw [update_of_ne h1, update_of_ne h1]
    by_cases h2 : z = q
    · subst h2; simp [hF3, h1, hq]
    simp [hF3, hF2, hF1, h1, h2]
  rw [h4eq] at r4
  rw [hF1a] at r2
  rw [hF2q] at r3
  exact (r1.trans (r2.trans (r3.trans r4))).of_eq (by unfold hornStep; ring)

private def hornVal (cs : List ℕ) (b A : ℕ) : ℕ := cs.foldl (fun A a => A * b + a) A

private def hornT : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: cs, b, A => hornStep A b + hornT cs b (A * b + a)

private lemma hornVal_eq (cs : List ℕ) (b A : ℕ) :
    hornVal cs b A = A * b ^ cs.length + hornVal cs b 0 := by
  induction cs generalizing A with
  | nil => simp [hornVal]
  | cons a cs ih =>
    simp only [hornVal, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih (A * b + a), ih (0 * b + a)]; ring

private noncomputable def coeffs (p : Polynomial ℕ) : List ℕ :=
  (List.range (p.natDegree + 1)).reverse.map p.coeff

private lemma hornVal_range (f : ℕ → ℕ) (b D : ℕ) :
    hornVal ((List.range D).reverse.map f) b 0 = ∑ i ∈ Finset.range D, f i * b ^ i := by
  induction D with
  | zero => simp [hornVal]
  | succ D ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, Finset.sum_range_succ]
    have := hornVal_eq ((List.range D).reverse.map f) b (0 * b + f D)
    simp only [hornVal, List.foldl_cons, List.length_map, List.length_reverse,
      List.length_range] at this ih ⊢
    rw [this, ih]; ring

private lemma hornVal_coeffs (p : Polynomial ℕ) (b : ℕ) : hornVal (coeffs p) b 0 = p.eval b := by
  rw [coeffs, hornVal_range, Polynomial.eval_eq_sum_range]

private lemma horner_run {Λ : Type} {M : Λ → TM2.Stmt LGamma Λ Bool}
    {b acc q ad t : Cnt} (cs : List ℕ) {mk : ℕ → HW → Λ} {exit : Λ}
    (hp : ∀ i (hi : i < cs.length) s, M (mk i s) = hornS b acc q ad t cs[i] (mk i)
      (if i + 1 < cs.length then mk (i + 1) (.mul .head) else exit) s)
    (hnd : [b, acc, q, ad, t].Nodup) :
    ∀ (j i : ℕ), i + j = cs.length → ∀ (F : Cnt → ℕ), F q = 0 → F ad = 0 → F t = 0 →
      ∀ (v : Bool) (inp out : List Bool),
      Run M (hornT (cs.drop i) (F b) (F acc))
        ⟨some (if i < cs.length then mk i (.mul .head) else exit), v, sview F inp out⟩
        ⟨some exit, if j = 0 then v else false,
          sview (update F acc (hornVal (cs.drop i) (F b) (F acc))) inp out⟩ := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨hba, hbq, hbad, hbt⟩, ⟨haq, haad, hat⟩, ⟨hqad, hqt⟩, hadt, -⟩ := hnd'
  intro j
  induction j with
  | zero =>
    intro i hi F _ _ _ v inp out
    have hd : cs.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, if_neg (by omega), if_pos rfl]
    simp only [hornT, hornVal, List.foldl_nil, update_eq_self]
    exact Run.zero _
  | succ j ih =>
    intro i hi F hq had ht v inp out
    have hlt : i < cs.length := by omega
    have hd : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hlt
    have r1 := horn_round (a := cs[i]) (mk := mk i) (hp i hlt) hnd F hq had ht v inp out
    set F1 := update F acc (F acc * F b + cs[i]) with hF1
    have r2 := ih (i + 1) (by omega) F1 (by rw [hF1, update_of_ne (Ne.symm haq), hq])
      (by rw [hF1, update_of_ne (Ne.symm haad), had])
      (by rw [hF1, update_of_ne (Ne.symm hat), ht]) false inp out
    have hF1b : F1 b = F b := by rw [hF1, update_of_ne hba]
    have hF1a : F1 acc = F acc * F b + cs[i] := by rw [hF1, update_self]
    rw [hF1b, hF1a] at r2
    have hupd : update F1 acc (hornVal (cs.drop (i + 1)) (F b) (F acc * F b + cs[i])) =
        update F acc (hornVal (cs.drop (i + 1)) (F b) (F acc * F b + cs[i])) := by
      rw [hF1, update_idem]
    rw [hupd] at r2
    have hfalse : (if j = 0 then false else false) = false := by split_ifs <;> rfl
    rw [hfalse] at r2
    rw [if_pos hlt, hd, if_neg (Nat.succ_ne_zero j)]
    exact r1.trans r2

private def NatPoly (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, f n = p.eval n

private lemma NatPoly.const (a : ℕ) : NatPoly fun _ => a := ⟨Polynomial.C a, fun _ => by simp⟩
private lemma NatPoly.id : NatPoly fun n => n := ⟨Polynomial.X, fun _ => by simp⟩
private lemma NatPoly.add {f g : ℕ → ℕ} (hf : NatPoly f) (hg : NatPoly g) :
    NatPoly fun n => f n + g n := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun n => by simp [hp, hq]⟩
private lemma NatPoly.mul {f g : ℕ → ℕ} (hf : NatPoly f) (hg : NatPoly g) :
    NatPoly fun n => f n * g n := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun n => by simp [hp, hq]⟩
private lemma NatPoly.hornT (cs : List ℕ) :
    ∀ {A : ℕ → ℕ}, NatPoly A → NatPoly fun n => hornT cs n (A n) := by
  induction cs with
  | nil => intro A _; exact NatPoly.const 0
  | cons a cs ih =>
    intro A hA
    have hstep : NatPoly fun n => hornStep (A n) n := by
      unfold hornStep
      exact ((((((hA.mul ((NatPoly.const 2).mul NatPoly.id |>.add (NatPoly.const 3))).add hA).add
        (NatPoly.const 2)).add (hA.add (NatPoly.const 1))).add
        ((hA.mul NatPoly.id).add (NatPoly.const 1))).add (NatPoly.const 1))
    exact hstep.add (ih ((hA.mul NatPoly.id).add (NatPoly.const a)))

private def counts (n w a : ℕ) : Cnt → ℕ
  | .N => n
  | .W => w
  | .A => a
  | _ => 0

private lemma update_counts_N (n w a m : ℕ) : update (counts n w a) .N m = counts m w a := by
  funext c; cases c <;> simp [counts]
private lemma update_counts_W (n w a m : ℕ) : update (counts n w a) .W m = counts n m a := by
  funext c; cases c <;> simp [counts]
private lemma update_counts_A (n w a m : ℕ) : update (counts n w a) .A m = counts n w m := by
  funext c; cases c <;> simp [counts]

private def cmpSteps : ℕ → ℕ → ℕ
  | 0, a => a + 2
  | w + 1, 0 => w + 2
  | w + 1, a + 1 => cmpSteps w a + 1

private lemma cmpSteps_le : ∀ w a : ℕ, cmpSteps w a ≤ w + a + 2
  | 0, a => by simp [cmpSteps]
  | w + 1, 0 => by simp [cmpSteps]
  | w + 1, a + 1 => by
    have ih := cmpSteps_le w a
    simp only [cmpSteps]
    omega

noncomputable section

private inductive LLabel (p : Polynomial ℕ)
  | scanX
  | scanW
  | hp (i : Fin (coeffs p).length) (s : HW)
  | drainN
  | cmp
  | drainA
  | drainW
  | finish
  deriving DecidableEq, Fintype

private def llabel (p : Polynomial ℕ) (i : ℕ) (s : HW) : LLabel p :=
  if h : i < (coeffs p).length then .hp ⟨i, h⟩ s else .drainN

private def lprog (p : Polynomial ℕ) :
    LLabel p → TM2.Stmt LGamma (LLabel p) Bool
  | .scanX =>
      .pop .inp (fun _ o => o == some true) <| .branch id
        (.pop .inp (fun v _ => v) <| .pop .inp (fun v _ => v) <|
         .pop .inp (fun v _ => v) <| .pop .inp (fun v _ => v) <|
         .pop .inp (fun v _ => v) <|
         .push (.c .N) (fun _ => ()) <| .goto fun _ => .scanX)
        (.goto fun _ => .scanW)
  | .scanW =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.pop .inp (fun v _ => v) <| .pop .inp (fun v _ => v) <|
         .push (.c .W) (fun _ => ()) <| .goto fun _ => .scanW)
        (.goto fun _ => llabel p 0 (.mul .head))
  | .hp i s =>
      hornS .N .A .Q .AD .TMP (coeffs p)[i.val]
        (llabel p i.val) (llabel p (i.val + 1) (.mul .head)) s
  | .drainN => xfer (.c .N) [] .drainN .cmp
  | .cmp =>
      .pop (.c .W) (fun _ o => o.isSome) <| .branch id
        (.pop (.c .A) (fun _ o => o.isSome) <| .branch id
          (.goto fun _ => .cmp)
          (.push .out (fun _ => false) <| .goto fun _ => .drainW))
        (.push .out (fun _ => true) <| .goto fun _ => .drainA)
  | .drainA => xfer (.c .A) [] .drainA .finish
  | .drainW => xfer (.c .W) [] .drainW .finish
  | .finish => .load (fun _ => false) .halt

private theorem isPolyTime_length_le (p : Polynomial ℕ) :
    IsPolyTime (fun q : List Bool × List Bool => decide (q.2.length ≤ p.eval q.1.length)) := by
  have hscanX : ∀ (x rest : List Bool) (n : ℕ) (v : Bool),
      Run (lprog p) (x.length + 1)
        ⟨some .scanX, v, sview (counts n 0 0) (delimit (bitEncode x) ++ rest) []⟩
        ⟨some .scanW, false, sview (counts (n + x.length) 0 0) rest []⟩ := by
    intro x
    induction x with
    | nil =>
      intro rest n v
      exact Run.single (by
        simp [lprog, TM2.stepAux, bitEncode_listBool_nil, delimit, sview, update_sview_inp])
    | cons b x ih =>
      intro rest n v
      have hs : TM2.step (lprog p)
          ⟨some .scanX, v, sview (counts n 0 0) (delimit (bitEncode (b :: x)) ++ rest) []⟩ =
          some ⟨some .scanX, true,
            sview (counts (n + 1) 0 0) (delimit (bitEncode x) ++ rest) []⟩ := by
        simp only [TM2.step, lprog, TM2.stepAux, bitEncode_listBool_cons, delimit,
          List.cons_append, sview, List.head?_cons, List.tail_cons, beq_self_eq_true, id_eq,
          cond_true, update_sview_inp]
        congr 1; congr 1
        have h := update_sview_c (counts n 0 0) (delimit (bitEncode x) ++ rest) [] .N (n + 1)
        rw [update_counts_N] at h
        exact h
      have hr := Run.head hs (ih rest (n + 1) true)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr
  have hscanW : ∀ (w : List Bool) (n m : ℕ) (v : Bool),
      Run (lprog p) (w.length + 1)
        ⟨some .scanW, v, sview (counts n m 0) (bitEncode w) []⟩
        ⟨some (llabel p 0 (.mul .head)), false, sview (counts n (m + w.length) 0) [] []⟩ := by
    intro w
    induction w with
    | nil =>
      intro n m v
      exact Run.single (by
        simp [lprog, TM2.stepAux, bitEncode_listBool_nil, sview, update_sview_inp])
    | cons b w ih =>
      intro n m v
      have hs : TM2.step (lprog p)
          ⟨some .scanW, v, sview (counts n m 0) (bitEncode (b :: w)) []⟩ =
          some ⟨some .scanW, true, sview (counts n (m + 1) 0) (bitEncode w) []⟩ := by
        simp only [TM2.step, lprog, TM2.stepAux, bitEncode_listBool_cons, sview,
          List.head?_cons, Option.isSome_some, id_eq, cond_true, List.tail_cons, update_sview_inp]
        congr 1; congr 1
        have h := update_sview_c (counts n m 0) (bitEncode w) [] .W (m + 1)
        rw [update_counts_W] at h
        exact h
      have hr := Run.head hs (ih n (m + 1) true)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr
  have hhorner : ∀ (n w : ℕ) (v : Bool),
      Run (lprog p) (hornT (coeffs p) n 0)
        ⟨some (llabel p 0 (.mul .head)), v, sview (counts n w 0) [] []⟩
        ⟨some .drainN, false, sview (counts n w (p.eval n)) [] []⟩ := by
    intro n w v
    have hp : ∀ i (hi : i < (coeffs p).length) s, lprog p (llabel p i s) =
        hornS .N .A .Q .AD .TMP (coeffs p)[i] (llabel p i)
          (if i + 1 < (coeffs p).length then llabel p (i + 1) (.mul .head) else .drainN) s := by
      intro i hi s
      simp only [llabel, dif_pos hi, lprog]
      split_ifs <;> rfl
    have hclen : (coeffs p).length = p.natDegree + 1 := by simp [coeffs]
    have hr := horner_run (M := lprog p) (coeffs p) hp (by decide)
      (coeffs p).length 0 (by omega) (counts n w 0) rfl rfl rfl v [] []
    have hstart : (if 0 < (coeffs p).length then llabel p 0 (.mul .head) else .drainN) =
        llabel p 0 (.mul .head) := by
      rw [if_pos (by omega)]
    have hne0 : (coeffs p).length ≠ 0 := by omega
    simp only [List.drop_zero, show counts n w 0 .N = n from rfl,
      show counts n w 0 .A = 0 from rfl, hornVal_coeffs, update_counts_A, if_neg hne0] at hr
    rw [hstart] at hr
    exact hr
  have hdrainN : ∀ (n w a : ℕ) (v : Bool),
      Run (lprog p) (n + 1)
        ⟨some .drainN, v, sview (counts n w a) [] []⟩
        ⟨some .cmp, false, sview (counts 0 w a) [] []⟩ := by
    intro n w a v
    have h := xfer_run (M := lprog p) (self := .drainN) (next := .cmp) (k := .c .N) (ps := [])
      rfl (by simp [List.NodupKeys]) (by simp) () n v (sview (counts n w a) [] []) rfl
    rw [show addU [] n (update (sview (counts n w a) [] []) (.c .N) []) =
        sview (counts 0 w a) [] [] by
      rw [update_sview_c_nil, update_counts_N]; rfl] at h
    exact h
  have hdrainA : ∀ (a : ℕ) (v : Bool) (o : List Bool),
      Run (lprog p) (a + 1)
        ⟨some .drainA, v, sview (counts 0 0 a) [] o⟩
        ⟨some .finish, false, sview (counts 0 0 0) [] o⟩ := by
    intro a v o
    have h := xfer_run (M := lprog p) (self := .drainA) (next := .finish) (k := .c .A) (ps := [])
      rfl (by simp [List.NodupKeys]) (by simp) () a v (sview (counts 0 0 a) [] o) rfl
    rw [show addU [] a (update (sview (counts 0 0 a) [] o) (.c .A) []) =
        sview (counts 0 0 0) [] o by
      rw [update_sview_c_nil, update_counts_A]; rfl] at h
    exact h
  have hdrainW : ∀ (w : ℕ) (v : Bool) (o : List Bool),
      Run (lprog p) (w + 1)
        ⟨some .drainW, v, sview (counts 0 w 0) [] o⟩
        ⟨some .finish, false, sview (counts 0 0 0) [] o⟩ := by
    intro w v o
    have h := xfer_run (M := lprog p) (self := .drainW) (next := .finish) (k := .c .W) (ps := [])
      rfl (by simp [List.NodupKeys]) (by simp) () w v (sview (counts 0 w 0) [] o) rfl
    rw [show addU [] w (update (sview (counts 0 w 0) [] o) (.c .W) []) =
        sview (counts 0 0 0) [] o by
      rw [update_sview_c_nil, update_counts_W]; rfl] at h
    exact h
  have hcmp : ∀ (w a : ℕ) (v : Bool),
      Run (lprog p) (cmpSteps w a)
        ⟨some .cmp, v, sview (counts 0 w a) [] []⟩
        ⟨some .finish, false, sview (counts 0 0 0) [] [decide (w ≤ a)]⟩ := by
    intro w
    induction w with
    | zero =>
      intro a v
      have hs : TM2.step (lprog p) ⟨some .cmp, v, sview (counts 0 0 a) [] []⟩ =
          some ⟨some .drainA, false, sview (counts 0 0 a) [] [true]⟩ := by
        simp only [TM2.step, lprog, TM2.stepAux, sview, counts, cnt_zero, List.head?_nil,
          Option.isSome_none, id_eq, cond_false, List.tail_nil]
        congr 1; congr 1
        rw [update_sview_c_nil, update_counts_W, update_sview_out]; rfl
      exact (Run.head hs (hdrainA a false [true])).of_eq (by simp [cmpSteps])
    | succ w ih =>
      intro a v
      cases a with
      | zero =>
        have hs : TM2.step (lprog p) ⟨some .cmp, v, sview (counts 0 (w + 1) 0) [] []⟩ =
            some ⟨some .drainW, false, sview (counts 0 w 0) [] [false]⟩ := by
          simp [TM2.step, lprog, TM2.stepAux, sview, counts, cnt_succ]
          rw [update_sview_c, update_counts_W, update_sview_c_nil, update_counts_A, update_sview_out]
        exact (Run.head hs (hdrainW w false [false])).of_eq (by simp [cmpSteps])
      | succ a =>
        have hs : TM2.step (lprog p) ⟨some .cmp, v, sview (counts 0 (w + 1) (a + 1)) [] []⟩ =
            some ⟨some .cmp, true, sview (counts 0 w a) [] []⟩ := by
          simp [TM2.step, lprog, TM2.stepAux, sview, counts, cnt_succ]
          rw [update_sview_c, update_counts_W, update_sview_c, update_counts_A]
        have hdec : decide (w + 1 ≤ a + 1) = decide (w ≤ a) := by simp
        rw [hdec]
        exact (Run.head hs (ih a true)).of_eq (by simp [cmpSteps])
  obtain ⟨H, hH⟩ := NatPoly.hornT (coeffs p) (NatPoly.const 0)
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + H + p + Polynomial.C 7
  let tm : FinTM2 :=
    { K := LStack
      k₀ := .inp
      k₁ := .out
      Γ := LGamma
      Λ := LLabel p
      main := .scanX
      σ := Bool
      initialState := false
      m := lprog p }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := B
    outputsFun := fun q => by
      rcases q with ⟨x, w⟩
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, w))) =
          ⟨some .scanX, false, sview (counts 0 0 0) (delimit (bitEncode x) ++ bitEncode w) []⟩ := by
        change initList tm (List.map id (delimit (bitEncode x) ++ bitEncode w)) = _
        simp only [List.map_id]; unfold initList; congr 1; funext k
        cases k with
        | inp => simp [tm, sview]
        | out => simp [tm, sview]
        | c z => cases z <;> simp [tm, sview, counts]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun
            (bitEncode (decide (w.length ≤ p.eval x.length)))) =
          ⟨none, false, sview (counts 0 0 0) [] [decide (w.length ≤ p.eval x.length)]⟩ := by
        change haltList tm (List.map id [decide (w.length ≤ p.eval x.length)]) = _
        simp only [List.map_id]; unfold haltList; congr 1; funext k
        cases k with
        | inp => simp [tm, sview]
        | out => simp [tm, sview]
        | c z => cases z <;> simp [tm, sview, counts]
      have r1 := hscanX x (bitEncode w) 0 false
      simp only [Nat.zero_add] at r1
      have r2 := hscanW w x.length 0 false
      simp only [Nat.zero_add] at r2
      have r3 := hhorner x.length w.length false
      have r4 := hdrainN x.length w.length (p.eval x.length) false
      have r5 := hcmp w.length (p.eval x.length) false
      have r6 : Run (lprog p) 1
          ⟨some .finish, false, sview (counts 0 0 0) [] [decide (w.length ≤ p.eval x.length)]⟩
          ⟨none, false, sview (counts 0 0 0) [] [decide (w.length ≤ p.eval x.length)]⟩ :=
        Run.single rfl
      have hfull := r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))
      have hlen : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := fun l => by
        induction l with
        | nil => rfl
        | cons _ l ih => simp [bitEncode_listBool_cons, ih]; omega
      have hN : (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
        change (delimit (bitEncode x) ++ bitEncode w).length = _
        rw [List.length_append, length_delimit, hlen x, hlen w]; omega
      have hxN : x.length ≤ (bitEncode (x, w)).length := by omega
      have hwN : w.length ≤ (bitEncode (x, w)).length := by omega
      have hHmono : hornT (coeffs p) x.length 0 ≤ H.eval (bitEncode (x, w)).length := by
        have hHx : hornT (coeffs p) x.length 0 = H.eval x.length := hH x.length
        rw [hHx]
        exact poly_eval_mono H hxN
      have hpMono : p.eval x.length ≤ p.eval (bitEncode (x, w)).length :=
        poly_eval_mono p hxN
      have htc : cmpSteps w.length (p.eval x.length) ≤ w.length + p.eval x.length + 2 :=
        cmpSteps_le w.length (p.eval x.length)
      refine {
        steps := x.length + 1 + (w.length + 1 + (hornT (coeffs p) x.length 0 +
          (x.length + 1 + (cmpSteps w.length (p.eval x.length) + 1))))
        evals_in_steps := by
          change (flip bind tm.step)^[_]
            (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (x, w))))) =
            some (haltList tm (List.map (Equiv.refl Bool).invFun
              (bitEncode (decide (w.length ≤ p.eval x.length)))))
          rw [hinit, hhalt]
          exact hfull
        steps_le_m := by
          change _ ≤ B.eval (bitEncode (x, w)).length
          simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end

end LengthBoundChecker

theorem part2
    (R₁ R₂ : List Bool × List Bool → Bool) (f : List Bool → List Bool) (p₁ p₂ : Polynomial ℕ)
    (hR₁ : IsPolyTime R₁) (hR₂ : IsPolyTime R₂) (hf : IsPolyTime f) :
    IsPolyTime (fun p : List Bool × List Bool => match p.2 with
      | [] => false
      | true :: w => decide (w.length ≤ p₁.eval p.1.length) && R₁ (p.1, w)
      | false :: w => decide (w.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, w)) := by
  have hBranch₁ : IsPolyTime (fun q : List Bool × List Bool =>
      decide (q.2.length ≤ p₁.eval q.1.length) && R₁ q) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_length_le p₁) hR₁) isPolyTime_and
  have hBranch₂ : IsPolyTime (fun q : List Bool × List Bool =>
      decide (q.2.length ≤ p₂.eval q.1.length) && R₂ q) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_length_le p₂) hR₂) isPolyTime_and
  have hTailSnd : IsPolyTime (fun p : List Bool × List Bool => p.2.tail) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_list_tail
  have hQ₁ : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2.tail)) :=
    isPolyTime_pair isPolyTime_fst hTailSnd
  have hQ₂ : IsPolyTime (fun p : List Bool × List Bool => (f p.1, p.2.tail)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_fst hf) hTailSnd
  have hV₁ : IsPolyTime (fun p : List Bool × List Bool =>
      decide (p.2.tail.length ≤ p₁.eval p.1.length) && R₁ (p.1, p.2.tail)) :=
    isPolyTime_comp hQ₁ hBranch₁
  have hV₂ : IsPolyTime (fun p : List Bool × List Bool =>
      decide (p.2.tail.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, p.2.tail)) :=
    isPolyTime_comp hQ₂ hBranch₂
  have hHeadSnd : IsPolyTime (fun p : List Bool × List Bool => p.2.headD false) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_list_headD
  have hEmptySnd : IsPolyTime (fun p : List Bool × List Bool => p.2.isEmpty) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_list_isEmpty
  have hInner : IsPolyTime (fun p : List Bool × List Bool =>
      if p.2.headD false then
        decide (p.2.tail.length ≤ p₁.eval p.1.length) && R₁ (p.1, p.2.tail)
      else
        decide (p.2.tail.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, p.2.tail)) :=
    isPolyTime_comp (isPolyTime_pair hHeadSnd (isPolyTime_pair hV₁ hV₂)) isPolyTime_ite_bool
  have hFull : IsPolyTime (fun p : List Bool × List Bool =>
      if p.2.isEmpty then false
      else if p.2.headD false then
        decide (p.2.tail.length ≤ p₁.eval p.1.length) && R₁ (p.1, p.2.tail)
      else
        decide (p.2.tail.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, p.2.tail)) :=
    isPolyTime_comp (isPolyTime_pair hEmptySnd (isPolyTime_pair isPolyTime_const_false hInner))
      isPolyTime_ite_bool
  have hEq :
      (fun p : List Bool × List Bool =>
        if p.2.isEmpty then false
        else if p.2.headD false then
          decide (p.2.tail.length ≤ p₁.eval p.1.length) && R₁ (p.1, p.2.tail)
        else
          decide (p.2.tail.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, p.2.tail)) =
      (fun p : List Bool × List Bool => match p.2 with
        | [] => false
        | true :: w => decide (w.length ≤ p₁.eval p.1.length) && R₁ (p.1, w)
        | false :: w => decide (w.length ≤ p₂.eval (f p.1).length) && R₂ (f p.1, w)) := by
    funext ⟨x, u⟩
    rcases u with _ | ⟨b, w⟩
    · rfl
    · cases b <;> rfl
  rwa [hEq] at hFull

end OMA_H2_Proof

theorem OMA.solution : OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H2 :=
  ⟨OMA_H2_Proof.isPolyTime_computable, OMA_H2_Proof.part2⟩

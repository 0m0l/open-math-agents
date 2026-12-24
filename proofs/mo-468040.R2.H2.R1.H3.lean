import OMAReductions.R_mo_468040_R2_H2_R1
import Mathlib

-- Credit: @dzako. Joint proof by Codex and Antigravity.
-- Rotate clone blocks and count the rectangular binary matrices
-- by their margins. Prime square lifting treats the exceptional size 20.
-- The two digit idea extends desk notes 1643650 and 1644178.

open Finset
namespace ATFinite

open Finset MvPolynomial OMA.S_mo_468040

noncomputable section

/-- The central coefficient of the graph polynomial of the balanced complete tripartite graph. -/
def C (n : ℕ) : ℤ :=
  (graphPolynomial (completeMultipartite 3 n)).coeff
    (Finsupp.equivFunOnFinite.symm fun _ => n)

/-- Number of binary matrices with prescribed row and column sums. -/
def matCount {α β : Type*} [Fintype α] [Fintype β] (rows : α → ℕ) (cols : β → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun M : α → β → Bool =>
    (∀ i, (Finset.univ.filter fun j => M i j = true).card = rows i) ∧
    (∀ j, (Finset.univ.filter fun i => M i j = true).card = cols j)).card

/-- Matrix-trace count B(d, e) for the two-digit modular congruence. -/
def BMat (d e : ℕ) : ℕ :=
  ∑ u : Fin e → Fin (d + 1), ∑ v : Fin e → Fin (d + 1), ∑ w : Fin e → Fin (d + 1),
    matCount (fun _ : Fin d => e) (Sum.elim (fun i => d - (u i).val) (fun j => (v j).val)) *
    matCount (fun _ : Fin d => e) (Sum.elim (fun i => d - (v i).val) (fun j => (w j).val)) *
    matCount (fun _ : Fin d => e) (Sum.elim (fun i => d - (w i).val) (fun j => (u j).val))

/-! ### Part 1: Orientations and expansion of C n -/

private abbrev Orient (α : Type*) :=
  (α → α → Bool) × (α → α → Bool) × (α → α → Bool)

private def rowCount {α β : Type*} [Fintype β] (M : α → β → Bool) (b : Bool) (i : α) : ℕ :=
  (univ.filter fun j => M i j = b).card

private def colCount {α β : Type*} [Fintype α] (M : α → β → Bool) (b : Bool) (j : β) : ℕ :=
  (univ.filter fun i => M i j = b).card

private def matOnes {α β : Type*} [Fintype α] [Fintype β] (M : α → β → Bool) : ℕ :=
  ∑ i : α, rowCount M true i

private def deg0 {α : Type*} [Fintype α] (o : Orient α) (i : α) : ℕ :=
  rowCount o.1 false i + rowCount o.2.1 false i

private def deg1 {α : Type*} [Fintype α] (o : Orient α) (j : α) : ℕ :=
  colCount o.1 true j + rowCount o.2.2 false j

private def deg2 {α : Type*} [Fintype α] (o : Orient α) (k : α) : ℕ :=
  colCount o.2.1 true k + colCount o.2.2 true k

private def IsBalanced {α : Type*} [Fintype α] (o : Orient α) : Prop :=
  (∀ i, deg0 o i = Fintype.card α) ∧
  (∀ j, deg1 o j = Fintype.card α) ∧
  (∀ k, deg2 o k = Fintype.card α)

private def orientOnes {α : Type*} [Fintype α] (o : Orient α) : ℕ :=
  matOnes o.1 + matOnes o.2.1 + matOnes o.2.2

private def orientSign {α : Type*} [Fintype α] (o : Orient α) : ℤ :=
  (-1 : ℤ) ^ orientOnes o

private def orientSum (α : Type*) [Fintype α] [DecidableEq α] : ℤ := by
  classical
  exact ∑ o ∈ univ.filter (IsBalanced (α := α)), orientSign o

private lemma rowCount_eq_sum {α β : Type*} [Fintype β] (M : α → β → Bool) (b : Bool) (i : α) :
    rowCount M b i = ∑ j : β, if M i j = b then 1 else 0 := by
  rw [rowCount, Finset.card_filter]

private lemma colCount_eq_sum {α β : Type*} [Fintype α] (M : α → β → Bool) (b : Bool) (j : β) :
    colCount M b j = ∑ i : α, if M i j = b then 1 else 0 := by
  rw [colCount, Finset.card_filter]

private lemma rowCount_false_add_true {α β : Type*} [Fintype β] (M : α → β → Bool) (i : α) :
    rowCount M false i + rowCount M true i = Fintype.card β := by
  rw [rowCount_eq_sum, rowCount_eq_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ j : β, (if M i j = false then 1 else 0) + (if M i j = true then 1 else 0) = 1 := by
    intro j; cases M i j <;> simp
  simp [h1]

private lemma colCount_false_add_true {α β : Type*} [Fintype α] (M : α → β → Bool) (j : β) :
    colCount M false j + colCount M true j = Fintype.card α := by
  rw [colCount_eq_sum, colCount_eq_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ i : α, (if M i j = false then 1 else 0) + (if M i j = true then 1 else 0) = 1 := by
    intro i; cases M i j <;> simp
  simp [h1]

private lemma rowCount_le {α β : Type*} [Fintype β] (M : α → β → Bool) (b : Bool) (i : α) :
    rowCount M b i ≤ Fintype.card β :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma colCount_le {α β : Type*} [Fintype α] (M : α → β → Bool) (b : Bool) (j : β) :
    colCount M b j ≤ Fintype.card α :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma rowCount_not {α β : Type*} [Fintype β] (M : α → β → Bool) (b : Bool) (i : α) :
    rowCount (fun x y => !(M x y)) b i = rowCount M (!b) i := by
  simp only [rowCount]
  congr 1; ext j; cases M i j <;> cases b <;> simp

private lemma colCount_not {α β : Type*} [Fintype α] (M : α → β → Bool) (b : Bool) (j : β) :
    colCount (fun x y => !(M x y)) b j = colCount M (!b) j := by
  simp only [colCount]
  congr 1; ext i; cases M i j <;> cases b <;> simp

private lemma matOnes_eq_sum_col {α β : Type*} [Fintype α] [Fintype β] (M : α → β → Bool) :
    matOnes M = ∑ j : β, colCount M true j := by
  simp only [matOnes, rowCount_eq_sum, colCount_eq_sum]
  exact Finset.sum_comm

private lemma matOnes_not {α β : Type*} [Fintype α] [Fintype β] (M : α → β → Bool) :
    matOnes (fun x y => !(M x y)) + matOnes M = Fintype.card α * Fintype.card β := by
  simp only [matOnes, rowCount_not, Bool.not_true, ← Finset.sum_add_distrib,
    rowCount_false_add_true, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private def orientEquiv {α β : Type*} (e : α ≃ β) : Orient α ≃ Orient β where
  toFun o :=
    (fun x y => o.1 (e.symm x) (e.symm y),
     fun x y => o.2.1 (e.symm x) (e.symm y),
     fun x y => o.2.2 (e.symm x) (e.symm y))
  invFun o :=
    (fun x y => o.1 (e x) (e y),
     fun x y => o.2.1 (e x) (e y),
     fun x y => o.2.2 (e x) (e y))
  left_inv o := by
    rcases o with ⟨m1, m2, m3⟩
    simp
  right_inv o := by
    rcases o with ⟨m1, m2, m3⟩
    simp

private lemma rowCount_comp {α β γ δ : Type*} [Fintype β] [Fintype δ]
    (M : α → β → Bool) (e1 : γ ≃ α) (e2 : δ ≃ β) (b : Bool) (i : γ) :
    rowCount (fun x y => M (e1 x) (e2 y)) b i = rowCount M b (e1 i) := by
  rw [rowCount_eq_sum, rowCount_eq_sum]
  exact Equiv.sum_comp e2 (fun j => if M (e1 i) j = b then 1 else 0)

private lemma colCount_comp {α β γ δ : Type*} [Fintype α] [Fintype γ]
    (M : α → β → Bool) (e1 : γ ≃ α) (e2 : δ ≃ β) (b : Bool) (j : δ) :
    colCount (fun x y => M (e1 x) (e2 y)) b j = colCount M b (e2 j) := by
  rw [colCount_eq_sum, colCount_eq_sum]
  exact Equiv.sum_comp e1 (fun i => if M i (e2 j) = b then 1 else 0)

private lemma matOnes_comp {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : α → β → Bool) (e1 : γ ≃ α) (e2 : δ ≃ β) :
    matOnes (fun x y => M (e1 x) (e2 y)) = matOnes M := by
  simp only [matOnes, rowCount_comp]
  exact Equiv.sum_comp e1 (rowCount M true)

private lemma orientSum_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    orientSum α = orientSum β := by
  classical
  simp only [orientSum, Finset.sum_filter]
  rw [← Equiv.sum_comp (orientEquiv e)]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  have hbal : IsBalanced (orientEquiv e o) ↔ IsBalanced o := by
    simp only [IsBalanced, deg0, deg1, deg2, orientEquiv, Equiv.coe_fn_mk,
      rowCount_comp, colCount_comp, hcard]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨fun i => by simpa using h0 (e i),
             fun j => by simpa using h1 (e j),
             fun k => by simpa using h2 (e k)⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨fun i => h0 (e.symm i), fun j => h1 (e.symm j), fun k => h2 (e.symm k)⟩
  have hsign : orientSign (orientEquiv e o) = orientSign o := by
    simp only [orientSign, orientOnes, orientEquiv, Equiv.coe_fn_mk, matOnes_comp]
  by_cases h : IsBalanced o
  · simp [h, hbal.mpr h, hsign]
  · have h' : ¬ IsBalanced (orientEquiv e o) := fun hx => h (hbal.mp hx)
    simp [h, h']

private abbrev fintypeOrient (α : Type*) [Fintype α] [DecidableEq α] : Fintype (Orient α) :=
  inferInstance

private lemma orientSum_eq_sum_subtype (α : Type*) [Fintype α] [DecidableEq α] :
    letI : Fintype (Orient α) := fintypeOrient α
    letI : DecidablePred (IsBalanced (α := α)) := Classical.decPred _
    orientSum α = ∑ y : {o : Orient α // IsBalanced o}, orientSign y.1 := by
  classical
  unfold orientSum
  exact Finset.sum_subtype (p := IsBalanced (α := α))
    (univ.filter (IsBalanced (α := α)))
    (fun o => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun o => orientSign o)

private abbrev EdgeIdx (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)

private def edgeSrc {n : ℕ} : EdgeIdx n → Fin 3 ×ₗ Fin n
  | Sum.inl (i, _) => toLex (0, i)
  | Sum.inr (Sum.inl (i, _)) => toLex (0, i)
  | Sum.inr (Sum.inr (j, _)) => toLex (1, j)

private def edgeDst {n : ℕ} : EdgeIdx n → Fin 3 ×ₗ Fin n
  | Sum.inl (_, j) => toLex (1, j)
  | Sum.inr (Sum.inl (_, k)) => toLex (2, k)
  | Sum.inr (Sum.inr (_, k)) => toLex (2, k)

private def edgeChosen {n : ℕ} (e : EdgeIdx n) (b : Bool) : Fin 3 ×ₗ Fin n :=
  if b = false then edgeSrc e else edgeDst e

private def edgeFactor {n : ℕ} (e : EdgeIdx n) (b : Bool) : MvPolynomial (Fin 3 ×ₗ Fin n) ℤ :=
  if b = false then X (edgeSrc e) else -X (edgeDst e)

private lemma mem_E3_iff {n : ℕ} (p : (Fin 3 ×ₗ Fin n) × (Fin 3 ×ₗ Fin n)) :
    (p.1 < p.2 ∧ (completeMultipartite 3 n).Adj p.1 p.2) ↔ (ofLex p.1).1 < (ofLex p.2).1 := by
  have h1 : p.1 = toLex ((ofLex p.1).1, (ofLex p.1).2) := by simp
  have h2 : p.2 = toLex ((ofLex p.2).1, (ofLex p.2).2) := by simp
  rw [h1, h2]
  simp only [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.toLex_lt_toLex, ofLex_toLex]
  constructor
  · rintro ⟨ha | ⟨hb, _⟩, _, hc⟩
    · exact ha
    · exact absurd hb (by tauto)
  · intro h
    refine ⟨Or.inl h, ?_, Or.inl (ne_of_lt h)⟩
    intro he
    have := congrArg (fun x => (ofLex x).1) he
    simp at this
    exact ne_of_lt h this

private lemma graphPoly3_eq_prod {n : ℕ} :
    graphPolynomial (completeMultipartite 3 n) =
      ∏ e : EdgeIdx n, (X (edgeSrc e) - X (edgeDst e)) := by
  classical
  unfold graphPolynomial
  symm
  refine Finset.prod_bij (fun e _ => (edgeSrc e, edgeDst e)) ?_ ?_ ?_ ?_
  · intro e _
    rw [Finset.mem_filter, mem_E3_iff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases e with ⟨i, j⟩ | (⟨i, k⟩ | ⟨j, k⟩) <;> simp [edgeSrc, edgeDst]
  · intro e1 _ e2 _ h
    rcases e1 with ⟨i1, j1⟩ | (⟨i1, k1⟩ | ⟨j1, k1⟩) <;>
    rcases e2 with ⟨i2, j2⟩ | (⟨i2, k2⟩ | ⟨j2, k2⟩) <;>
    simp [edgeSrc, edgeDst] at h ⊢ <;>
    exact h
  · intro p hp
    rw [Finset.mem_filter, mem_E3_iff] at hp
    rcases p with ⟨v1, v2⟩
    have hv1 : v1 = toLex ((ofLex v1).1, (ofLex v1).2) := by simp
    have hv2 : v2 = toLex ((ofLex v2).1, (ofLex v2).2) := by simp
    have hlt : (ofLex v1).1 < (ofLex v2).1 := hp.2
    generalize ha : (ofLex v1).1 = a at hv1 hlt
    generalize hb : (ofLex v2).1 = b at hv2 hlt
    fin_cases a <;> fin_cases b <;> dsimp only at hv1 hv2 hlt
    · exact absurd hlt (by decide)
    · exact ⟨Sum.inl ((ofLex v1).2, (ofLex v2).2), Finset.mem_univ _,
        Prod.ext hv1.symm hv2.symm⟩
    · exact ⟨Sum.inr (Sum.inl ((ofLex v1).2, (ofLex v2).2)), Finset.mem_univ _,
        Prod.ext hv1.symm hv2.symm⟩
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact ⟨Sum.inr (Sum.inr ((ofLex v1).2, (ofLex v2).2)), Finset.mem_univ _,
        Prod.ext hv1.symm hv2.symm⟩
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
  · intro e _
    rfl

private lemma prod_monomial_one {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    ∏ i ∈ s, (monomial (f i) (1 : ℤ)) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul, mul_one]

private def edgeEquiv (n : ℕ) : (EdgeIdx n → Bool) ≃ Orient (Fin n) where
  toFun g :=
    (fun i j => g (Sum.inl (i, j)),
     fun i k => g (Sum.inr (Sum.inl (i, k))),
     fun j k => g (Sum.inr (Sum.inr (j, k))))
  invFun o
    | Sum.inl (i, j) => o.1 i j
    | Sum.inr (Sum.inl (i, k)) => o.2.1 i k
    | Sum.inr (Sum.inr (j, k)) => o.2.2 j k
  left_inv g := by
    ext e
    rcases e with ⟨i, j⟩ | (⟨i, k⟩ | ⟨j, k⟩) <;> rfl
  right_inv o := by
    rcases o with ⟨m1, m2, m3⟩
    rfl

private lemma edgeDeg_apply {n : ℕ} (g : EdgeIdx n → Bool) (v : Fin 3 ×ₗ Fin n) :
    (∑ e : EdgeIdx n, Finsupp.single (edgeChosen e (g e)) (1 : ℕ)) v =
      if (ofLex v).1 = 0 then deg0 (edgeEquiv n g) (ofLex v).2
      else if (ofLex v).1 = 1 then deg1 (edgeEquiv n g) (ofLex v).2
      else deg2 (edgeEquiv n g) (ofLex v).2 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hv : v = toLex ((ofLex v).1, (ofLex v).2) := by simp
  generalize ha : (ofLex v).1 = a at hv
  generalize hi : (ofLex v).2 = idx at hv
  subst hv
  fin_cases a <;> dsimp only
  · change (∑ i : Fin n, ∑ j : Fin n,
        if edgeChosen (Sum.inl (i, j)) (g (Sum.inl (i, j))) = toLex ((0 : Fin 3), idx) then 1 else 0) +
      ((∑ i : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inl (i, k))) (g (Sum.inr (Sum.inl (i, k)))) = toLex ((0 : Fin 3), idx)
        then 1 else 0) +
       ∑ j : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inr (j, k))) (g (Sum.inr (Sum.inr (j, k)))) = toLex ((0 : Fin 3), idx)
        then 1 else 0) =
      deg0 (edgeEquiv n g) idx
    have h1 : ∀ i : Fin n, (∑ j : Fin n,
        if edgeChosen (Sum.inl (i, j)) (g (Sum.inl (i, j))) = toLex ((0 : Fin 3), idx) then 1 else 0) =
        if i = idx then rowCount (edgeEquiv n g).1 false idx else 0 := by
      intro i
      by_cases hii : i = idx
      · subst hii
        rw [if_pos rfl, rowCount_eq_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        cases hb : g (Sum.inl (i, j)) <;> simp [edgeChosen, edgeSrc, edgeDst, edgeEquiv, hb]
      · rw [if_neg hii]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        cases g (Sum.inl (i, j)) <;> simp [edgeChosen, edgeSrc, edgeDst, hii]
    have h2 : ∀ i : Fin n, (∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inl (i, k))) (g (Sum.inr (Sum.inl (i, k)))) =
          toLex ((0 : Fin 3), idx) then 1 else 0) =
        if i = idx then rowCount (edgeEquiv n g).2.1 false idx else 0 := by
      intro i
      by_cases hii : i = idx
      · subst hii
        rw [if_pos rfl, rowCount_eq_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        cases hb : g (Sum.inr (Sum.inl (i, k))) <;> simp [edgeChosen, edgeSrc, edgeDst, edgeEquiv, hb]
      · rw [if_neg hii]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        cases g (Sum.inr (Sum.inl (i, k))) <;> simp [edgeChosen, edgeSrc, edgeDst, hii]
    have h3 : (∑ j : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inr (j, k))) (g (Sum.inr (Sum.inr (j, k)))) =
          toLex ((0 : Fin 3), idx) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
      cases g (Sum.inr (Sum.inr (j, k))) <;> simp [edgeChosen, edgeSrc, edgeDst]
    simp_rw [h1, h2]
    rw [h3, add_zero, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
    rfl
  · change (∑ i : Fin n, ∑ j : Fin n,
        if edgeChosen (Sum.inl (i, j)) (g (Sum.inl (i, j))) = toLex ((1 : Fin 3), idx) then 1 else 0) +
      ((∑ i : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inl (i, k))) (g (Sum.inr (Sum.inl (i, k)))) = toLex ((1 : Fin 3), idx)
        then 1 else 0) +
       ∑ j : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inr (j, k))) (g (Sum.inr (Sum.inr (j, k)))) = toLex ((1 : Fin 3), idx)
        then 1 else 0) =
      deg1 (edgeEquiv n g) idx
    have h1 : ∀ i : Fin n, (∑ j : Fin n,
        if edgeChosen (Sum.inl (i, j)) (g (Sum.inl (i, j))) = toLex ((1 : Fin 3), idx) then 1 else 0) =
        if (edgeEquiv n g).1 i idx = true then 1 else 0 := by
      intro i
      rw [Finset.sum_eq_single idx]
      · cases hb : g (Sum.inl (i, idx)) <;> simp [edgeChosen, edgeSrc, edgeDst, edgeEquiv, hb]
      · intro j _ hj
        cases g (Sum.inl (i, j)) <;> simp [edgeChosen, edgeSrc, edgeDst, hj]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have h2 : (∑ i : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inl (i, k))) (g (Sum.inr (Sum.inl (i, k)))) =
          toLex ((1 : Fin 3), idx) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun k _ => ?_))
      cases g (Sum.inr (Sum.inl (i, k))) <;> simp [edgeChosen, edgeSrc, edgeDst]
    have h3 : ∀ j : Fin n, (∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inr (j, k))) (g (Sum.inr (Sum.inr (j, k)))) =
          toLex ((1 : Fin 3), idx) then 1 else 0) =
        if j = idx then rowCount (edgeEquiv n g).2.2 false idx else 0 := by
      intro j
      by_cases hjj : j = idx
      · subst hjj
        rw [if_pos rfl, rowCount_eq_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        cases hb : g (Sum.inr (Sum.inr (j, k))) <;> simp [edgeChosen, edgeSrc, edgeDst, edgeEquiv, hb]
      · rw [if_neg hjj]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        cases g (Sum.inr (Sum.inr (j, k))) <;> simp [edgeChosen, edgeSrc, edgeDst, hjj]
    simp_rw [h1, h3]
    rw [h2, zero_add, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), deg1, colCount_eq_sum]
  · change (∑ i : Fin n, ∑ j : Fin n,
        if edgeChosen (Sum.inl (i, j)) (g (Sum.inl (i, j))) = toLex ((2 : Fin 3), idx) then 1 else 0) +
      ((∑ i : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inl (i, k))) (g (Sum.inr (Sum.inl (i, k)))) = toLex ((2 : Fin 3), idx)
        then 1 else 0) +
       ∑ j : Fin n, ∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inr (j, k))) (g (Sum.inr (Sum.inr (j, k)))) = toLex ((2 : Fin 3), idx)
        then 1 else 0) =
      deg2 (edgeEquiv n g) idx
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        if edgeChosen (Sum.inl (i, j)) (g (Sum.inl (i, j))) = toLex ((2 : Fin 3), idx) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      cases g (Sum.inl (i, j)) <;> simp [edgeChosen, edgeSrc, edgeDst]
    have h2 : ∀ i : Fin n, (∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inl (i, k))) (g (Sum.inr (Sum.inl (i, k)))) =
          toLex ((2 : Fin 3), idx) then 1 else 0) =
        if (edgeEquiv n g).2.1 i idx = true then 1 else 0 := by
      intro i
      rw [Finset.sum_eq_single idx]
      · cases hb : g (Sum.inr (Sum.inl (i, idx))) <;> simp [edgeChosen, edgeSrc, edgeDst, edgeEquiv, hb]
      · intro k _ hk
        cases g (Sum.inr (Sum.inl (i, k))) <;> simp [edgeChosen, edgeSrc, edgeDst, hk]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have h3 : ∀ j : Fin n, (∑ k : Fin n,
        if edgeChosen (Sum.inr (Sum.inr (j, k))) (g (Sum.inr (Sum.inr (j, k)))) =
          toLex ((2 : Fin 3), idx) then 1 else 0) =
        if (edgeEquiv n g).2.2 j idx = true then 1 else 0 := by
      intro j
      rw [Finset.sum_eq_single idx]
      · cases hb : g (Sum.inr (Sum.inr (j, idx))) <;> simp [edgeChosen, edgeSrc, edgeDst, edgeEquiv, hb]
      · intro k _ hk
        cases g (Sum.inr (Sum.inr (j, k))) <;> simp [edgeChosen, edgeSrc, edgeDst, hk]
      · intro h; exact absurd (Finset.mem_univ idx) h
    simp_rw [h2, h3]
    rw [h1, zero_add, deg2, colCount_eq_sum, colCount_eq_sum]

private lemma C_eq_orientSum (n : ℕ) : C n = orientSum (Fin n) := by
  classical
  unfold C
  rw [graphPoly3_eq_prod]
  have hfac : ∀ e : EdgeIdx n, (X (edgeSrc e) - X (edgeDst e) : MvPolynomial (Fin 3 ×ₗ Fin n) ℤ) =
      ∑ b : Bool, edgeFactor e b := by
    intro e
    rw [Fintype.sum_bool]
    simp [edgeFactor]
    ring
  simp_rw [hfac]
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ g : EdgeIdx n → Bool,
      (∏ e : EdgeIdx n, edgeFactor e (g e)).coeff (Finsupp.equivFunOnFinite.symm fun _ => n) =
        if IsBalanced (edgeEquiv n g) then orientSign (edgeEquiv n g) else 0 := by
    intro g
    have hprod : ∏ e : EdgeIdx n, edgeFactor e (g e) =
        MvPolynomial.C ((-1 : ℤ) ^ (univ.filter fun e => g e = true).card) *
          monomial (∑ e : EdgeIdx n, Finsupp.single (edgeChosen e (g e)) (1 : ℕ)) 1 := by
      have heach : ∀ e : EdgeIdx n, edgeFactor e (g e) =
          MvPolynomial.C (if g e = true then (-1 : ℤ) else 1) *
            monomial (Finsupp.single (edgeChosen e (g e)) (1 : ℕ)) 1 := by
        intro e
        cases hg : g e <;> simp [edgeFactor, edgeChosen, MvPolynomial.X]
      simp_rw [heach]
      rw [Finset.prod_mul_distrib, prod_monomial_one, ← map_prod]
      congr 2
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
    have hbal : (∑ e : EdgeIdx n, Finsupp.single (edgeChosen e (g e)) (1 : ℕ)) =
        Finsupp.equivFunOnFinite.symm (fun _ => n) ↔ IsBalanced (edgeEquiv n g) := by
      rw [Finsupp.ext_iff]
      simp only [edgeDeg_apply, Finsupp.equivFunOnFinite_symm_apply_apply, IsBalanced,
        Fintype.card_fin]
      constructor
      · intro h
        refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
        · simpa using h (toLex ((0 : Fin 3), i))
        · simpa using h (toLex ((1 : Fin 3), j))
        · simpa using h (toLex ((2 : Fin 3), k))
      · rintro ⟨h0, h1, h2⟩ v
        have ha : (ofLex v).1 = 0 ∨ (ofLex v).1 = 1 ∨ (ofLex v).1 = 2 := by
          generalize hx : (ofLex v).1 = x
          fin_cases x <;> simp
        rcases ha with ha | ha | ha <;> simp [ha, h0, h1, h2]
    have hones : (univ.filter fun e : EdgeIdx n => g e = true).card =
        orientOnes (edgeEquiv n g) := by
      rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [orientOnes, matOnes, rowCount_eq_sum, edgeEquiv, Equiv.coe_fn_mk]
      ring
    rw [orientSign, hones]
    exact if_congr hbal rfl rfl
  simp_rw [hterm]
  rw [orientSum, Finset.sum_filter]
  exact Equiv.sum_comp (edgeEquiv n) (fun o => if IsBalanced o then orientSign o else 0)

theorem C_zero : C 0 = 1 := by
  classical
  rw [C_eq_orientSum, orientSum, Finset.sum_filter]
  let o0 : Orient (Fin 0) := (fun i => i.elim0, fun i => i.elim0, fun i => i.elim0)
  have huniq : ∀ o : Orient (Fin 0), o = o0 := by
    rintro ⟨m1, m2, m3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; exact i.elim0)
  rw [Finset.sum_eq_single o0]
  · have hb : IsBalanced o0 := ⟨fun i => i.elim0, fun j => j.elim0, fun k => k.elim0⟩
    have ho : orientOnes o0 = 0 := by simp [orientOnes, matOnes]
    rw [if_pos hb, orientSign, ho, pow_zero]
  · intro o _ ho
    exact absurd (huniq o) ho
  · intro h
    exact absurd (Finset.mem_univ o0) h

/-! ### Part 2: Finite ZMod p vector-space actions and orbit congruences -/

private def stabSub {p : ℕ} [Fact p.Prime] {ι Ω : Type*}
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x))
    (x : Ω) : Submodule (ZMod p) (ι → ZMod p) where
  carrier := {v | act v x = x}
  zero_mem' := h0 x
  add_mem' {u v} hu hv := by
    change act (u + v) x = x
    rw [hadd, hv, hu]
  smul_mem' c {v} hv := by
    change act (c • v) x = x
    have hnat : ∀ m : ℕ, act ((m : ZMod p) • v) x = x := by
      intro m
      induction m with
      | zero => simp [h0]
      | succ m ih =>
        rw [Nat.cast_succ, add_smul, one_smul, hadd, hv, ih]
    simpa [ZMod.natCast_zmod_val] using hnat c.val

private def orbitFinset {p : ℕ} [Fact p.Prime] {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Ω] (act : (ι → ZMod p) → Ω → Ω) (x : Ω) : Finset Ω :=
  univ.image (fun v : ι → ZMod p => act v x)

private lemma card_stabSub {p : ℕ} [Fact p.Prime] {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x))
    (x : Ω) :
    letI : DecidablePred (· ∈ stabSub act h0 hadd x) := Classical.decPred _
    Fintype.card (stabSub act h0 hadd x) =
      p ^ Module.finrank (ZMod p) (stabSub act h0 hadd x) := by
  classical
  let b := Module.finBasis (ZMod p) (stabSub act h0 hadd x)
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma card_orbitFinset {p : ℕ} [Fact p.Prime] {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Ω]
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x))
    (x : Ω) :
    (orbitFinset act x).card =
      p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabSub act h0 hadd x)) := by
  classical
  have hfib : (univ : Finset (ι → ZMod p)).card =
      ∑ y ∈ orbitFinset act x, (univ.filter fun v : ι → ZMod p => act v x = y).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun v : ι → ZMod p => act v x)
      (s := univ) (t := orbitFinset act x)]
    intro v _
    exact Finset.mem_image_of_mem (fun v : ι → ZMod p => act v x) (Finset.mem_univ v)
  have hconst : ∀ y ∈ orbitFinset act x,
      (univ.filter fun v : ι → ZMod p => act v x = y).card =
        p ^ Module.finrank (ZMod p) (stabSub act h0 hadd x) := by
    intro y hy
    rw [orbitFinset] at hy
    obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← card_stabSub act h0 hadd x, Fintype.card_subtype]
    refine Finset.card_bij (fun v _ => v - v0) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change act (v - v0) x = x
      have : act (-v0) (act v x) = act (-v0) (act v0 x) := by rw [hv.2]
      rw [← hadd, ← hadd, neg_add_cancel, h0, neg_add_eq_sub] at this
      exact this
    · intro v1 _ v2 _ h
      exact sub_left_inj.mp h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨v0 + u, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hadd, hu.2]⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_fun, ZMod.card] at hfib
  have hle : Module.finrank (ZMod p) (stabSub act h0 hadd x) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (stabSub act h0 hadd x)
    rwa [Module.finrank_pi] at this
  have hpos : 0 < p ^ Module.finrank (ZMod p) (stabSub act h0 hadd x) :=
    pow_pos (Fact.out : p.Prime).pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← hfib, ← pow_add, Nat.sub_add_cancel hle]

private def orbitSetoid {p : ℕ} [Fact p.Prime] {ι Ω : Type*}
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x)) : Setoid Ω where
  r x y := ∃ v, act v x = y
  iseqv :=
    { refl := fun x => ⟨0, h0 x⟩
      symm := fun {x y} ⟨v, hv⟩ => ⟨-v, by rw [← hv, ← hadd, neg_add_cancel, h0]⟩
      trans := fun {x y z} ⟨v1, h1⟩ ⟨v2, h2⟩ => ⟨v2 + v1, by rw [hadd, h1, h2]⟩ }

private lemma fiber_eq_orbitFinset {p : ℕ} [Fact p.Prime] {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [DecidableEq Ω]
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x))
    (x : Ω) :
    let s := orbitSetoid act h0 hadd
    (by classical exact univ.filter fun y : Ω => Quotient.mk s y = Quotient.mk s x) =
      orbitFinset act x := by
  classical
  intro s
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitFinset, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Quotient.exact h
    exact ⟨-v, by rw [← hv, ← hadd, neg_add_cancel, h0]⟩
  · rintro ⟨v, hv⟩
    exact Quotient.sound ⟨-v, by rw [← hv, ← hadd, neg_add_cancel, h0]⟩

private lemma fixed_iff_finrank_eq {p : ℕ} [Fact p.Prime] {ι Ω : Type*} [Fintype ι]
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x))
    (x : Ω) :
    (∀ v, act v x = x) ↔
      Module.finrank (ZMod p) (stabSub act h0 hadd x) = Fintype.card ι := by
  constructor
  · intro h
    have htop : stabSub act h0 hadd x = ⊤ := by
      ext v; simp [stabSub, h]
    rw [htop, finrank_top, Module.finrank_pi]
  · intro heq v
    have htop : stabSub act h0 hadd x = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_pi])
    have hv : v ∈ stabSub act h0 hadd x := by rw [htop]; trivial
    exact hv

private lemma sum_mod_p_pow_of_action {p : ℕ} [Fact p.Prime] {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω]
    (act : (ι → ZMod p) → Ω → Ω)
    (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ u v x, act (u + v) x = act u (act v x))
    [DecidablePred fun x : Ω => ∀ v, act v x = x]
    (w : Ω → ℤ) (hw : ∀ v x, w (act v x) = w x)
    (k : ℕ)
    (hgap : ∀ x : Ω, Module.finrank (ZMod p) (stabSub act h0 hadd x) = Fintype.card ι ∨
      k ≤ Fintype.card ι - Module.finrank (ZMod p) (stabSub act h0 hadd x)) :
    ∑ x : Ω, w x ≡
      ∑ x ∈ univ.filter (fun x : Ω => ∀ v, act v x = x), w x
        [ZMOD (p : ℤ) ^ k] := by
  classical
  let s := orbitSetoid act h0 hadd
  let fixedSet : Finset Ω := univ.filter fun x : Ω => ∀ v, act v x = x
  have hdiff : (∑ x : Ω, w x) - (∑ x ∈ fixedSet, w x) =
      ∑ x ∈ univ.filter (fun x : Ω => ¬ ∀ v, act v x = x), w x := by
    have hsp := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset Ω))
      (p := fun x : Ω => ∀ v, act v x = x) (f := w)
    linarith
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub, hdiff]
  have hfib : ∑ x ∈ univ.filter (fun x : Ω => ¬ ∀ v, act v x = x), w x =
      ∑ q : Quotient s,
        ∑ y ∈ (univ.filter fun y : Ω => ¬ ∀ v, act v y = y).filter
          (fun y : Ω => Quotient.mk s y = q), w y := by
    symm
    exact Finset.sum_fiberwise _ (Quotient.mk s) w
  rw [hfib]
  refine Finset.dvd_sum (fun q _ => ?_)
  refine Quotient.inductionOn q (fun x => ?_)
  by_cases hx : ∀ v, act v x = x
  · have hempty : ((univ.filter fun y : Ω => ¬ ∀ v, act v y = y).filter
        (fun y : Ω => Quotient.mk s y = Quotient.mk s x)) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hny hq
      obtain ⟨v, hv⟩ := Quotient.exact hq
      have hxy : y = x := by
        have := hx v
        have h1 : act (-v) (act v y) = act (-v) x := by rw [hv]
        rw [← hadd, neg_add_cancel, h0, hx (-v)] at h1
        exact h1
      exact hny (hxy ▸ hx)
    rw [hempty, Finset.sum_empty]
    exact dvd_zero _
  · have hfilt : ((univ.filter fun y : Ω => ¬ ∀ v, act v y = y).filter
        (fun y : Ω => Quotient.mk s y = Quotient.mk s x)) = orbitFinset act x := by
      rw [← fiber_eq_orbitFinset act h0 hadd x]
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hq
        refine ⟨?_, hq⟩
        intro hy
        obtain ⟨v, hv⟩ := Quotient.exact hq
        have hxy : y = x := by rw [← hv, hy v]
        exact hx (hxy ▸ hy)
    rw [hfilt]
    have hconst : ∀ y ∈ orbitFinset act x, w y = w x := by
      intro y hy
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      exact hw v x
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_orbitFinset]
    have hne : Module.finrank (ZMod p) (stabSub act h0 hadd x) ≠ Fintype.card ι :=
      fun heq => hx ((fixed_iff_finrank_eq act h0 hadd x).mpr heq)
    have hge : k ≤ Fintype.card ι - Module.finrank (ZMod p) (stabSub act h0 hadd x) :=
      (hgap x).resolve_left hne
    have hdvd_nat : p ^ k ∣ p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabSub act h0 hadd x)) :=
      pow_dvd_pow p hge
    have hdvd_int : ((p : ℤ) ^ k) ∣ ((p ^ (Fintype.card ι - Module.finrank (ZMod p)
        (stabSub act h0 hadd x)) : ℕ) : ℤ) := by
      exact_mod_cast hdvd_nat
    exact dvd_mul_of_dvd_left hdvd_int (w x)

private lemma exists_linearForm_of_codim_one {p : ℕ} [Fact p.Prime] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (H : Submodule (ZMod p) (ι → ZMod p))
    (hcod : Module.finrank (ZMod p) H + 1 = Fintype.card ι) :
    ∃ c : ι → ZMod p, (∃ u : ι, c u ≠ 0) ∧
      ∀ v : ι → ZMod p, v ∈ H ↔ ∑ i : ι, v i * c i = 0 := by
  have hq : Module.finrank (ZMod p) ((ι → ZMod p) ⧸ H) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank H
    rw [Module.finrank_pi] at hsum
    omega
  let e : ((ι → ZMod p) ⧸ H) ≃ₗ[ZMod p] ZMod p :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hq, Module.finrank_self])
  let φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p := e.toLinearMap.comp H.mkQ
  let c : ι → ZMod p := fun i => φ (Pi.single i 1)
  have hφ : ∀ v : ι → ZMod p, φ v = ∑ i : ι, v i * c i := by
    intro v
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ZMod p) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, smul_eq_mul]
  have hmem : ∀ v : ι → ZMod p, v ∈ H ↔ ∑ i : ι, v i * c i = 0 := by
    intro v
    rw [← hφ v]
    change v ∈ H ↔ e (H.mkQ v) = 0
    rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨c, ?_, hmem⟩
  by_contra hall
  have hc0 : ∀ u : ι, c u = 0 := fun u => by
    by_contra hcu
    exact hall ⟨u, hcu⟩
  have htop : H = ⊤ := by
    ext v
    simp [hmem, hc0]
  rw [htop, finrank_top, Module.finrank_pi] at hcod
  omega

/-! ### Part 3: Prime square congruence C (p * d) ≡ C d [ZMOD p^2] -/

private def actBlock {p d : ℕ} (v : Fin 3 × Fin d → ZMod p)
    (o : Orient (Fin d × ZMod p)) : Orient (Fin d × ZMod p) :=
  (fun a b => o.1 (a.1, a.2 - v (0, a.1)) (b.1, b.2 - v (1, b.1)),
   fun a b => o.2.1 (a.1, a.2 - v (0, a.1)) (b.1, b.2 - v (2, b.1)),
   fun a b => o.2.2 (a.1, a.2 - v (1, a.1)) (b.1, b.2 - v (2, b.1)))

private lemma actBlock_zero {p d : ℕ} (o : Orient (Fin d × ZMod p)) :
    actBlock 0 o = o := by
  rcases o with ⟨m1, m2, m3⟩
  simp [actBlock]

private lemma actBlock_add {p d : ℕ} (u v : Fin 3 × Fin d → ZMod p)
    (o : Orient (Fin d × ZMod p)) :
    actBlock (u + v) o = actBlock u (actBlock v o) := by
  rcases o with ⟨m1, m2, m3⟩
  simp only [actBlock, Pi.add_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext ⟨i, t⟩ ⟨j, s⟩; simp [sub_add_eq_sub_sub])

private def shiftProdEquiv {p d : ℕ} (s : Fin d → ZMod p) :
    (Fin d × ZMod p) ≃ (Fin d × ZMod p) where
  toFun a := (a.1, a.2 - s a.1)
  invFun a := (a.1, a.2 + s a.1)
  left_inv a := by simp
  right_inv a := by simp

private lemma actBlock_balanced {p d : ℕ} [Fact p.Prime] (v : Fin 3 × Fin d → ZMod p)
    (o : Orient (Fin d × ZMod p)) (ho : IsBalanced o) :
    IsBalanced (actBlock v o) := by
  let e0 := shiftProdEquiv (fun i => v (0, i))
  let e1 := shiftProdEquiv (fun i => v (1, i))
  let e2 := shiftProdEquiv (fun i => v (2, i))
  rcases ho with ⟨h0, h1, h2⟩
  refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
  · have hr1 : rowCount (actBlock v o).1 false a = rowCount o.1 false (e0 a) :=
      rowCount_comp o.1 e0 e1 false a
    have hr2 : rowCount (actBlock v o).2.1 false a = rowCount o.2.1 false (e0 a) :=
      rowCount_comp o.2.1 e0 e2 false a
    rw [deg0, hr1, hr2]; exact h0 (e0 a)
  · have hc1 : colCount (actBlock v o).1 true b = colCount o.1 true (e1 b) :=
      colCount_comp o.1 e0 e1 true b
    have hr2 : rowCount (actBlock v o).2.2 false b = rowCount o.2.2 false (e1 b) :=
      rowCount_comp o.2.2 e1 e2 false b
    rw [deg1, hc1, hr2]; exact h1 (e1 b)
  · have hc1 : colCount (actBlock v o).2.1 true c = colCount o.2.1 true (e2 c) :=
      colCount_comp o.2.1 e0 e2 true c
    have hc2 : colCount (actBlock v o).2.2 true c = colCount o.2.2 true (e2 c) :=
      colCount_comp o.2.2 e1 e2 true c
    rw [deg2, hc1, hc2]; exact h2 (e2 c)

private lemma actBlock_orientSign {p d : ℕ} [Fact p.Prime] (v : Fin 3 × Fin d → ZMod p)
    (o : Orient (Fin d × ZMod p)) :
    orientSign (actBlock v o) = orientSign o := by
  let e0 := shiftProdEquiv (fun i => v (0, i))
  let e1 := shiftProdEquiv (fun i => v (1, i))
  let e2 := shiftProdEquiv (fun i => v (2, i))
  have hm1 : matOnes (actBlock v o).1 = matOnes o.1 := by
    simpa [actBlock, e0, e1, shiftProdEquiv] using matOnes_comp o.1 e0 e1
  have hm2 : matOnes (actBlock v o).2.1 = matOnes o.2.1 := by
    simpa [actBlock, e0, e2, shiftProdEquiv] using matOnes_comp o.2.1 e0 e2
  have hm3 : matOnes (actBlock v o).2.2 = matOnes o.2.2 := by
    simpa [actBlock, e1, e2, shiftProdEquiv] using matOnes_comp o.2.2 e1 e2
  simp [orientSign, orientOnes, hm1, hm2, hm3]

private def edgeIn {p d : ℕ} (o : Orient (Fin d × ZMod p)) (a b : Fin 3)
    (i j : Fin d) (t s : ZMod p) : Bool :=
  if a = 0 ∧ b = 1 then o.1 (i, t) (j, s)
  else if a = 1 ∧ b = 0 then !(o.1 (j, s) (i, t))
  else if a = 0 ∧ b = 2 then o.2.1 (i, t) (j, s)
  else if a = 2 ∧ b = 0 then !(o.2.1 (j, s) (i, t))
  else if a = 1 ∧ b = 2 then o.2.2 (i, t) (j, s)
  else if a = 2 ∧ b = 1 then !(o.2.2 (j, s) (i, t))
  else false

private lemma edgeIn_actBlock {p d : ℕ} (v : Fin 3 × Fin d → ZMod p)
    (o : Orient (Fin d × ZMod p)) (a b : Fin 3) (i j : Fin d) (t s : ZMod p) :
    edgeIn (actBlock v o) a b i j t s =
      edgeIn o a b i j (t - v (a, i)) (s - v (b, j)) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma edgeIn_symm {p d : ℕ} (o : Orient (Fin d × ZMod p))
    (a b : Fin 3) (hab : a ≠ b) (i j : Fin d) (t s : ZMod p) :
    edgeIn o b a j i s t = !(edgeIn o a b i j t s) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp [edgeIn]
  · simp [edgeIn]
  · simp [edgeIn]
  · exact absurd rfl hab
  · simp [edgeIn]
  · simp [edgeIn]
  · simp [edgeIn]
  · exact absurd rfl hab

private lemma sum_edgeIn_eq_deg {p d : ℕ} [Fact p.Prime] (o : Orient (Fin d × ZMod p))
    (ho : IsBalanced o) (b : Fin 3) (j : Fin d) (s : ZMod p) :
    ∑ u ∈ (univ.filter fun u : Fin 3 × Fin d => u.1 ≠ b),
      (univ.filter fun t : ZMod p => edgeIn o u.1 b u.2 j t s = true).card = d * p := by
  rcases ho with ⟨h0, h1, h2⟩
  have hcard : Fintype.card (Fin d × ZMod p) = d * p := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hsum : ∀ a b0 : Fin 3,
      ∑ i : Fin d, (univ.filter fun t : ZMod p => edgeIn o a b0 i j t s = true).card =
        (univ.filter fun x : Fin d × ZMod p => edgeIn o a b0 x.1 j x.2 s = true).card := by
    intro a b0
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hsplit : ∑ u ∈ (univ.filter fun u : Fin 3 × Fin d => u.1 ≠ b),
      (univ.filter fun t : ZMod p => edgeIn o u.1 b u.2 j t s = true).card =
      ∑ a ∈ (univ.filter fun a : Fin 3 => a ≠ b),
        ∑ i : Fin d, (univ.filter fun t : ZMod p => edgeIn o a b i j t s = true).card := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hab : a ≠ b <;> simp [hab]
  rw [hsplit]
  fin_cases b <;> dsimp only
  · have hset : (univ.filter fun a : Fin 3 => a ≠ (0 : Fin 3)) = {1, 2} := by decide
    change ∑ a ∈ univ.filter (fun a : Fin 3 => a ≠ (0 : Fin 3)),
      ∑ i : Fin d, (univ.filter fun t : ZMod p => edgeIn o a 0 i j t s = true).card = d * p
    rw [hset, Finset.sum_pair (by decide), hsum 1 0, hsum 2 0]
    have ha := h0 (j, s)
    rw [hcard] at ha
    rw [← ha]
    simp only [deg0, rowCount, edgeIn]
    congr 1 <;> (congr 1; ext ⟨i, t⟩; simp)
  · have hset : (univ.filter fun a : Fin 3 => a ≠ (1 : Fin 3)) = {0, 2} := by decide
    change ∑ a ∈ univ.filter (fun a : Fin 3 => a ≠ (1 : Fin 3)),
      ∑ i : Fin d, (univ.filter fun t : ZMod p => edgeIn o a 1 i j t s = true).card = d * p
    rw [hset, Finset.sum_pair (by decide), hsum 0 1, hsum 2 1]
    have ha := h1 (j, s)
    rw [hcard] at ha
    rw [← ha]
    simp only [deg1, colCount, rowCount, edgeIn]
    congr 1
    congr 1; ext ⟨i, t⟩; simp
  · have hset : (univ.filter fun a : Fin 3 => a ≠ (2 : Fin 3)) = {0, 1} := by decide
    change ∑ a ∈ univ.filter (fun a : Fin 3 => a ≠ (2 : Fin 3)),
      ∑ i : Fin d, (univ.filter fun t : ZMod p => edgeIn o a 2 i j t s = true).card = d * p
    rw [hset, Finset.sum_pair (by decide), hsum 0 2, hsum 1 2]
    have ha := h2 (j, s)
    rw [hcard] at ha
    rw [← ha]
    simp only [deg2, colCount, edgeIn]
    rfl

private lemma no_codim_one_block {p d : ℕ} [Fact p.Prime]
    (x : {o : Orient (Fin d × ZMod p) // IsBalanced o}) :
    let act : (Fin 3 × Fin d → ZMod p) → {o : Orient (Fin d × ZMod p) // IsBalanced o} →
        {o : Orient (Fin d × ZMod p) // IsBalanced o} :=
      fun v y => ⟨actBlock v y.1, actBlock_balanced v y.1 y.2⟩
    let h0 : ∀ y, act 0 y = y := fun y => Subtype.ext (actBlock_zero y.1)
    let hadd : ∀ u v y, act (u + v) y = act u (act v y) :=
      fun u v y => Subtype.ext (actBlock_add u v y.1)
    Module.finrank (ZMod p) (stabSub act h0 hadd x) + 1 ≠ Fintype.card (Fin 3 × Fin d) := by
  intro act h0 hadd hcod
  obtain ⟨c, ⟨U, hU⟩, hmem⟩ := exists_linearForm_of_codim_one (stabSub act h0 hadd x) hcod
  have hstab : ∀ v : Fin 3 × Fin d → ZMod p,
      (∑ b, v b * c b = 0) → actBlock v x.1 = x.1 := by
    intro v hv
    exact congrArg Subtype.val ((hmem v).mpr hv)
  -- Helper 1: any pair of blocks avoiding U in distinct parts is uniform.
  have hunif_avoid : ∀ (b1 b2 : Fin 3 × Fin d), b1.1 ≠ b2.1 → b1 ≠ U → b2 ≠ U →
      ∀ t1 s1 t2 s2 : ZMod p,
        edgeIn x.1 b1.1 b2.1 b1.2 b2.2 t1 s1 = edgeIn x.1 b1.1 b2.1 b1.2 b2.2 t2 s2 := by
    intro b1 b2 hpart hb1U hb2U t1 s1 t2 s2
    have hb12 : b1 ≠ b2 := fun h => hpart (congrArg Prod.fst h)
    let d1 : ZMod p := t1 - t2
    let d2 : ZMod p := s1 - s2
    let dU : ZMod p := -((d1 * c b1 + d2 * c b2) * (c U)⁻¹)
    let v : Fin 3 × Fin d → ZMod p :=
      d1 • Pi.single b1 1 + d2 • Pi.single b2 1 + dU • Pi.single U 1
    have hsingle_sum : ∀ (a : Fin 3 × Fin d) (val : ZMod p),
        ∑ b : Fin 3 × Fin d, (val • Pi.single a (1 : ZMod p)) b * c b = val * c a := by
      intro a val
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hvsum : ∑ b, v b * c b = 0 := by
      have hv1 : ∀ b, v b * c b =
          (d1 • Pi.single b1 (1 : ZMod p)) b * c b +
          (d2 • Pi.single b2 (1 : ZMod p)) b * c b +
          (dU • Pi.single U (1 : ZMod p)) b * c b := by
        intro b
        simp only [v, Pi.add_apply, add_mul]
      simp_rw [hv1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsingle_sum, hsingle_sum, hsingle_sum]
      simp only [dU]
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ hU, mul_one, add_neg_cancel]
    have hact := hstab v hvsum
    have hvb1 : v b1 = d1 := by
      simp [v, hb12, hb1U]
    have hvb2 : v b2 = d2 := by
      simp [v, hb12.symm, hb2U]
    have he := congrArg (fun o => edgeIn o b1.1 b2.1 b1.2 b2.2 t1 s1) hact
    rw [edgeIn_actBlock, hvb1, hvb2] at he
    simpa [d1, d2] using he.symm
  -- Helper 2: for any block V in a part distinct from U.1, (U, V) is uniform.
  have hunif_U : ∀ (V : Fin 3 × Fin d), V.1 ≠ U.1 →
      ∀ t1 s1 t2 s2 : ZMod p,
        edgeIn x.1 U.1 V.1 U.2 V.2 t1 s1 = edgeIn x.1 U.1 V.1 U.2 V.2 t2 s2 := by
    intro V hVU
    have hVneU : V ≠ U := fun h => hVU (congrArg Prod.fst h)
    let k : ZMod p → ℕ := fun s =>
      (univ.filter fun t : ZMod p => edgeIn x.1 U.1 V.1 U.2 V.2 t s = true).card
    have hk_dvd : ∀ s : ZMod p, p ∣ k s := by
      intro s
      have htot := sum_edgeIn_eq_deg x.1 x.2 V.1 V.2 s
      have hUmem : U ∈ univ.filter (fun u : Fin 3 × Fin d => u.1 ≠ V.1) := by
        simp [hVU.symm]
      rw [← Finset.add_sum_erase _ _ hUmem] at htot
      have hrest : p ∣ ∑ u ∈ (univ.filter fun u : Fin 3 × Fin d => u.1 ≠ V.1).erase U,
          (univ.filter fun t : ZMod p => edgeIn x.1 u.1 V.1 u.2 V.2 t s = true).card := by
        refine Finset.dvd_sum (fun u hu => ?_)
        have huU : u ≠ U := (Finset.mem_erase.mp hu).1
        have huV : u.1 ≠ V.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        have hc := hunif_avoid u V huV huU hVneU
        cases hval : edgeIn x.1 u.1 V.1 u.2 V.2 0 0
        · have hz : (univ.filter fun t : ZMod p => edgeIn x.1 u.1 V.1 u.2 V.2 t s = true) = ∅ := by
            ext t
            simp [hc t s 0 0, hval]
          rw [hz, Finset.card_empty]
          exact dvd_zero p
        · have hall : (univ.filter fun t : ZMod p => edgeIn x.1 u.1 V.1 u.2 V.2 t s = true) =
              univ := by
            ext t
            simp [hc t s 0 0, hval]
          rw [hall, Finset.card_univ, ZMod.card]
      have htot_dvd : p ∣ d * p := dvd_mul_left p d
      rw [← htot] at htot_dvd
      exact (Nat.dvd_add_left hrest).mp htot_dvd
    have hk_const : ∀ s1 s2 : ZMod p, k s1 = k s2 := by
      intro s1 s2
      let ds : ZMod p := s1 - s2
      let dU : ZMod p := -((ds * c V) * (c U)⁻¹)
      let v : Fin 3 × Fin d → ZMod p := ds • Pi.single V 1 + dU • Pi.single U 1
      have hvsum : ∑ b, v b * c b = 0 := by
        have hsingle_sum : ∀ (a : Fin 3 × Fin d) (val : ZMod p),
            ∑ b : Fin 3 × Fin d, (val • Pi.single a (1 : ZMod p)) b * c b = val * c a := by
          intro a val
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hv1 : ∀ b, v b * c b =
            (ds • Pi.single V (1 : ZMod p)) b * c b +
            (dU • Pi.single U (1 : ZMod p)) b * c b := by
          intro b
          simp only [v, Pi.add_apply, add_mul]
        simp_rw [hv1]
        rw [Finset.sum_add_distrib, hsingle_sum, hsingle_sum]
        simp only [dU]
        rw [neg_mul, mul_assoc, inv_mul_cancel₀ hU, mul_one, add_neg_cancel]
      have hact := hstab v hvsum
      have hvV : v V = ds := by simp [v, hVneU]
      have hshift : ∀ t : ZMod p,
          edgeIn x.1 U.1 V.1 U.2 V.2 t s1 = edgeIn x.1 U.1 V.1 U.2 V.2 (t - v U) s2 := by
        intro t
        have he := congrArg (fun o => edgeIn o U.1 V.1 U.2 V.2 t s1) hact
        rw [edgeIn_actBlock, hvV] at he
        simpa [ds] using he.symm
      simp only [k, Finset.card_filter]
      simp_rw [hshift]
      exact Equiv.sum_comp (Equiv.subRight (v U))
        (fun t : ZMod p => if edgeIn x.1 U.1 V.1 U.2 V.2 t s2 = true then 1 else 0)
    have hk0_le : k 0 ≤ p := by
      simpa [k, ZMod.card] using Finset.card_filter_le (univ : Finset (ZMod p))
        (fun t => edgeIn x.1 U.1 V.1 U.2 V.2 t 0 = true)
    have hk0_cases : k 0 = 0 ∨ k 0 = p := by
      obtain ⟨m, hm⟩ := hk_dvd 0
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      rcases m with _ | _ | m
      · left; omega
      · right; omega
      · nlinarith
    intro t1 s1 t2 s2
    rcases hk0_cases with hz | hp_eq
    · have hf : ∀ t s : ZMod p, edgeIn x.1 U.1 V.1 U.2 V.2 t s = false := by
        intro t s
        have hks : k s = 0 := (hk_const s 0).trans hz
        have hne : t ∉ univ.filter (fun u : ZMod p => edgeIn x.1 U.1 V.1 U.2 V.2 u s = true) := by
          rw [Finset.card_eq_zero.mp hks]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hne
        cases hb : edgeIn x.1 U.1 V.1 U.2 V.2 t s
        · rfl
        · exact absurd hb hne
      rw [hf t1 s1, hf t2 s2]
    · have ht : ∀ t s : ZMod p, edgeIn x.1 U.1 V.1 U.2 V.2 t s = true := by
        intro t s
        have hks : k s = p := (hk_const s 0).trans hp_eq
        have hall : univ.filter (fun u : ZMod p => edgeIn x.1 U.1 V.1 U.2 V.2 u s = true) = univ :=
          Finset.eq_univ_of_card _ (by change k s = Fintype.card (ZMod p); rw [hks, ZMod.card])
        have hmemt : t ∈ univ.filter (fun u : ZMod p => edgeIn x.1 U.1 V.1 U.2 V.2 u s = true) := by
          rw [hall]; exact Finset.mem_univ t
        exact (Finset.mem_filter.mp hmemt).2
      rw [ht t1 s1, ht t2 s2]
  -- Combine: every cross-part pair is uniform, so all v stabilize x.
  have hunif_all : ∀ (b1 b2 : Fin 3 × Fin d), b1.1 ≠ b2.1 →
      ∀ t1 s1 t2 s2 : ZMod p,
        edgeIn x.1 b1.1 b2.1 b1.2 b2.2 t1 s1 = edgeIn x.1 b1.1 b2.1 b1.2 b2.2 t2 s2 := by
    intro b1 b2 hpart t1 s1 t2 s2
    by_cases h1 : b1 = U
    · subst b1
      exact hunif_U b2 hpart.symm t1 s1 t2 s2
    · by_cases h2 : b2 = U
      · subst b2
        have h := hunif_U b1 hpart s1 t1 s2 t2
        have h' : edgeIn x.1 b1.1 U.1 b1.2 U.2 t1 s1 = !(edgeIn x.1 U.1 b1.1 U.2 b1.2 s1 t1) :=
          edgeIn_symm x.1 U.1 b1.1 hpart.symm U.2 b1.2 s1 t1
        have h'' : edgeIn x.1 b1.1 U.1 b1.2 U.2 t2 s2 = !(edgeIn x.1 U.1 b1.1 U.2 b1.2 s2 t2) :=
          edgeIn_symm x.1 U.1 b1.1 hpart.symm U.2 b1.2 s2 t2
        rw [h', h'', h]
      · exact hunif_avoid b1 b2 hpart h1 h2 t1 s1 t2 s2
  have hfix : ∀ v : Fin 3 × Fin d → ZMod p, act v x = x := by
    intro v
    apply Subtype.ext
    change actBlock v x.1 = x.1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨i, t⟩ ⟨j, s⟩
      have h := hunif_all (0, i) (1, j) (by simp) (t - v (0, i)) (s - v (1, j)) t s
      simpa [actBlock, edgeIn] using h
    · ext ⟨i, t⟩ ⟨k, r⟩
      have h := hunif_all (0, i) (2, k) (by simp) (t - v (0, i)) (r - v (2, k)) t r
      simpa [actBlock, edgeIn] using h
    · ext ⟨j, s⟩ ⟨k, r⟩
      have h := hunif_all (1, j) (2, k) (by simp) (s - v (1, j)) (r - v (2, k)) s r
      simpa [actBlock, edgeIn] using h
  have hfull := (fixed_iff_finrank_eq act h0 hadd x).mp hfix
  omega

private def liftOrient {p d : ℕ} (o : Orient (Fin d)) : Orient (Fin d × ZMod p) :=
  (fun a b => o.1 a.1 b.1, fun a b => o.2.1 a.1 b.1, fun a b => o.2.2 a.1 b.1)

private lemma rowCount_lift {p d : ℕ} [Fact p.Prime] (M : Fin d → Fin d → Bool) (b : Bool)
    (a : Fin d × ZMod p) :
    rowCount (fun x y : Fin d × ZMod p => M x.1 y.1) b a = p * rowCount M b a.1 := by
  rw [rowCount_eq_sum, rowCount_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : M a.1 i = b <;> simp [h, ZMod.card]

private lemma colCount_lift {p d : ℕ} [Fact p.Prime] (M : Fin d → Fin d → Bool) (b : Bool)
    (a : Fin d × ZMod p) :
    colCount (fun x y : Fin d × ZMod p => M x.1 y.1) b a = p * colCount M b a.1 := by
  rw [colCount_eq_sum, colCount_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : M i a.1 = b <;> simp [h, ZMod.card]

private lemma matOnes_lift {p d : ℕ} [Fact p.Prime] (M : Fin d → Fin d → Bool) :
    matOnes (fun x y : Fin d × ZMod p => M x.1 y.1) = p ^ 2 * matOnes M := by
  simp only [matOnes, rowCount_lift, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin d, (∑ _ : ZMod p, p * rowCount M true i) = p ^ 2 * rowCount M true i := by
    intro i
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]

private lemma liftOrient_balanced {p d : ℕ} [Fact p.Prime] (o : Orient (Fin d)) :
    IsBalanced (liftOrient (p := p) o) ↔ IsBalanced o := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcard : Fintype.card (Fin d × ZMod p) = p * d := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]
  simp only [IsBalanced, deg0, deg1, deg2, liftOrient, rowCount_lift, colCount_lift,
    hcard, Fintype.card_fin, ← mul_add, mul_eq_mul_left_iff, hp.ne', or_false]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun i => h0 (i, 0), fun j => h1 (j, 0), fun k => h2 (k, 0)⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun a => h0 a.1, fun b => h1 b.1, fun c => h2 c.1⟩

private lemma fixed_block_iff {p d : ℕ} (o : Orient (Fin d × ZMod p)) :
    (∀ v : Fin 3 × Fin d → ZMod p, actBlock v o = o) ↔
      ∃ o0 : Orient (Fin d), o = liftOrient o0 := by
  constructor
  · intro hfix
    refine ⟨(fun i j => o.1 (i, 0) (j, 0),
             fun i k => o.2.1 (i, 0) (k, 0),
             fun j k => o.2.2 (j, 0) (k, 0)), ?_⟩
    rcases o with ⟨m1, m2, m3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨i, t⟩ ⟨j, s⟩
      let v : Fin 3 × Fin d → ZMod p := fun b =>
        if b = (0, i) then t else if b = (1, j) then s else 0
      have hv := congrArg (fun x => x.1 (i, t) (j, s)) (hfix v)
      have hne : (1, j) ≠ (0, i) := by simp
      simpa [actBlock, liftOrient, v, hne] using hv.symm
    · ext ⟨i, t⟩ ⟨k, r⟩
      let v : Fin 3 × Fin d → ZMod p := fun b =>
        if b = (0, i) then t else if b = (2, k) then r else 0
      have hv := congrArg (fun x => x.2.1 (i, t) (k, r)) (hfix v)
      have hne : (2, k) ≠ (0, i) := by simp
      simpa [actBlock, liftOrient, v, hne] using hv.symm
    · ext ⟨j, s⟩ ⟨k, r⟩
      let v : Fin 3 × Fin d → ZMod p := fun b =>
        if b = (1, j) then s else if b = (2, k) then r else 0
      have hv := congrArg (fun x => x.2.2 (j, s) (k, r)) (hfix v)
      have hne : (2, k) ≠ (1, j) := by simp
      simpa [actBlock, liftOrient, v, hne] using hv.symm
  · rintro ⟨o0, rfl⟩ v
    rcases o0 with ⟨m1, m2, m3⟩
    rfl

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hf_mem : ∀ a ∈ s, f a ∈ s) (hf_inv : ∀ a ∈ s, f (f a) = a)
    (hf_ne : ∀ a ∈ s, f a ≠ a) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
    · rw [← hn, Finset.card_empty]; exact ⟨0, rfl⟩
    · set t := (s.erase a).erase (f a)
      have hfa : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hf_ne a ha, hf_mem a ha⟩
      have hcard_t : t.card + 2 = s.card := by
        have h1 : t.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have ht_mem : ∀ x ∈ t, f x ∈ t := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf_mem x hxs⟩⟩
        · intro heq
          have := congrArg f heq
          rw [hf_inv x hxs, hf_inv a ha] at this
          exact hx2 this
        · intro heq
          have := congrArg f heq
          rw [hf_inv x hxs] at this
          exact hx1 this
      have ht_inv : ∀ x ∈ t, f (f x) = x := fun x hx =>
        hf_inv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have ht_ne : ∀ x ∈ t, f x ≠ x := fun x hx =>
        hf_ne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      obtain ⟨k, hk⟩ := ih t.card (by omega) t ht_mem ht_inv ht_ne rfl
      exact ⟨k + 1, by omega⟩

private def revOrient {d : ℕ} (o : Orient (Fin d)) : Orient (Fin d) :=
  (fun i j => !(o.1 i j), fun i k => !(o.2.1 i k), fun j k => !(o.2.2 j k))

private lemma revOrient_balanced {d : ℕ} (o : Orient (Fin d)) (ho : IsBalanced o) :
    IsBalanced (revOrient o) := by
  rcases ho with ⟨h0, h1, h2⟩
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · have hfa := rowCount_false_add_true o.1 i
    have hfb := rowCount_false_add_true o.2.1 i
    have hi := h0 i
    simp only [deg0, revOrient, rowCount_not, Bool.not_false, Fintype.card_fin] at hi hfa hfb ⊢
    omega
  · have hfa := colCount_false_add_true o.1 j
    have hfb := rowCount_false_add_true o.2.2 j
    have hj := h1 j
    simp only [deg1, revOrient, colCount_not, rowCount_not, Bool.not_true, Bool.not_false,
      Fintype.card_fin] at hj hfa hfb ⊢
    omega
  · have hfa := colCount_false_add_true o.2.1 k
    have hfb := colCount_false_add_true o.2.2 k
    have hk := h2 k
    simp only [deg2, revOrient, colCount_not, Bool.not_true, Fintype.card_fin] at hk hfa hfb ⊢
    omega

theorem prime_sq_cong {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (he : Even d) :
    C (p * d) ≡ C d [ZMOD (p : ℤ) ^ 2] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (Orient (Fin d × ZMod p)) := fintypeOrient (Fin d × ZMod p)
  rw [C_eq_orientSum (p * d), C_eq_orientSum d]
  have heq_card : Fintype.card (Fin d × ZMod p) = p * d := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]
  rw [← orientSum_congr (Fintype.equivFinOfCardEq heq_card)]
  let act : (Fin 3 × Fin d → ZMod p) → {o : Orient (Fin d × ZMod p) // IsBalanced o} →
      {o : Orient (Fin d × ZMod p) // IsBalanced o} :=
    fun v y => ⟨actBlock v y.1, actBlock_balanced v y.1 y.2⟩
  have h0 : ∀ y, act 0 y = y := fun y => Subtype.ext (actBlock_zero y.1)
  have hadd : ∀ u v y, act (u + v) y = act u (act v y) :=
    fun u v y => Subtype.ext (actBlock_add u v y.1)
  rw [orientSum_eq_sum_subtype (Fin d × ZMod p)]
  have hgap : ∀ y : {o : Orient (Fin d × ZMod p) // IsBalanced o},
      Module.finrank (ZMod p) (stabSub act h0 hadd y) = Fintype.card (Fin 3 × Fin d) ∨
      2 ≤ Fintype.card (Fin 3 × Fin d) - Module.finrank (ZMod p) (stabSub act h0 hadd y) := by
    intro y
    have hle : Module.finrank (ZMod p) (stabSub act h0 hadd y) ≤ Fintype.card (Fin 3 × Fin d) := by
      have := Submodule.finrank_le (stabSub act h0 hadd y)
      rwa [Module.finrank_pi] at this
    have hnc : Module.finrank (ZMod p) (stabSub act h0 hadd y) + 1 ≠ Fintype.card (Fin 3 × Fin d) :=
      no_codim_one_block y
    omega
  have hcong := sum_mod_p_pow_of_action act h0 hadd
    (fun y : {o : Orient (Fin d × ZMod p) // IsBalanced o} => orientSign y.1)
    (fun v y => actBlock_orientSign v y.1) 2 hgap
  refine hcong.trans ?_
  have hfixed_eq : ∑ y ∈ univ.filter (fun y : {o : Orient (Fin d × ZMod p) // IsBalanced o} =>
        ∀ v, act v y = y), orientSign y.1 =
      ∑ o ∈ univ.filter (IsBalanced (α := Fin d)), (-1 : ℤ) ^ (p ^ 2 * orientOnes o) := by
    refine Finset.sum_bij (fun y _ => (fun i j => y.1.1 (i, 0) (j, 0),
        fun i k => y.1.2.1 (i, 0) (k, 0), fun j k => y.1.2.2 (j, 0) (k, 0))) ?_ ?_ ?_ ?_
    · intro y hy
      have hfix : ∀ v, actBlock v y.1 = y.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy).2 v)
      obtain ⟨o0, ho0⟩ := (fixed_block_iff y.1).mp hfix
      have ho0_eq : (fun i j => y.1.1 (i, 0) (j, 0),
          fun i k => y.1.2.1 (i, 0) (k, 0), fun j k => y.1.2.2 (j, 0) (k, 0)) = o0 := by
        rw [ho0]; rfl
      rw [ho0_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (liftOrient_balanced (p := p) o0).mp (ho0 ▸ y.2)⟩
    · intro y1 hy1 y2 hy2 heq
      have hfix1 : ∀ v, actBlock v y1.1 = y1.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy1).2 v)
      have hfix2 : ∀ v, actBlock v y2.1 = y2.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy2).2 v)
      obtain ⟨o1, ho1⟩ := (fixed_block_iff y1.1).mp hfix1
      obtain ⟨o2, ho2⟩ := (fixed_block_iff y2.1).mp hfix2
      have h12 : o1 = o2 := by simpa [ho1, ho2, liftOrient] using heq
      exact Subtype.ext (by rw [ho1, ho2, h12])
    · intro o ho
      have hb : IsBalanced (liftOrient (p := p) o) :=
        (liftOrient_balanced (p := p) o).mpr (Finset.mem_filter.mp ho).2
      refine ⟨⟨liftOrient o, hb⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun v => Subtype.ext ((fixed_block_iff _).mpr ⟨o, rfl⟩ v)⟩
    · intro y hy
      have hfix : ∀ v, actBlock v y.1 = y.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy).2 v)
      obtain ⟨o0, ho0⟩ := (fixed_block_iff y.1).mp hfix
      have ho0_eq : (fun i j => y.1.1 (i, 0) (j, 0),
          fun i k => y.1.2.1 (i, 0) (k, 0), fun j k => y.1.2.2 (j, 0) (k, 0)) = o0 := by
        rw [ho0]; rfl
      rw [ho0_eq, ho0]
      simp only [orientSign, orientOnes, liftOrient, matOnes_lift]
      rw [← mul_add, ← mul_add]
  rw [hfixed_eq]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- Case p = 2
    rw [orientSum, Int.modEq_iff_dvd, ← dvd_neg, neg_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ o : Orient (Fin d),
        (-1 : ℤ) ^ (2 ^ 2 * orientOnes o) - orientSign o =
          if Odd (orientOnes o) then 2 else 0 := by
      intro o
      have h4 : (-1 : ℤ) ^ (2 ^ 2 * orientOnes o) = 1 := by
        rw [show (2 ^ 2 * orientOnes o : ℕ) = 2 * (2 * orientOnes o) by ring, pow_mul]
        norm_num
      rw [h4, orientSign]
      rcases Nat.even_or_odd (orientOnes o) with hev | hod
      · rw [hev.neg_one_pow, sub_self, if_neg (Nat.not_odd_iff_even.mpr hev)]
      · rw [hod.neg_one_pow, if_pos hod]; norm_num
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set S := (univ.filter (IsBalanced (α := Fin d))).filter (fun o => Odd (orientOnes o))
    have hS_even : Even S.card := by
      refine even_card_of_fpf_involution S revOrient ?_ ?_ ?_
      · intro o ho
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
        refine ⟨revOrient_balanced o ho.1, ?_⟩
        have htot : orientOnes (revOrient o) + orientOnes o = 3 * (d * d) := by
          have h1 := matOnes_not o.1
          have h2 := matOnes_not o.2.1
          have h3 := matOnes_not o.2.2
          simp only [orientOnes, revOrient, Fintype.card_fin] at h1 h2 h3 ⊢
          omega
        rcases he with ⟨r, rfl⟩
        rcases ho.2 with ⟨m, hm⟩
        have hmul : 3 * ((r + r) * (r + r)) = 2 * (3 * (r + r) * r) := by ring
        rw [hmul] at htot
        exact ⟨3 * (r + r) * r - m - 1, by omega⟩
      · intro o _
        rcases o with ⟨m1, m2, m3⟩
        simp [revOrient]
      · intro o _ heq
        have h00 := congrArg (fun x => x.1 ⟨0, hd⟩ ⟨0, hd⟩) heq
        simp only [revOrient] at h00
        cases hb : o.1 ⟨0, hd⟩ ⟨0, hd⟩ <;> simp [hb] at h00
    rcases hS_even with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    push_cast [hk]
    ring
  · -- Case p odd
    have hodd_sq : Odd (p ^ 2) := hodd.pow
    have hsame : ∀ o : Orient (Fin d), (-1 : ℤ) ^ (p ^ 2 * orientOnes o) = orientSign o := by
      intro o
      rw [orientSign, pow_mul, hodd_sq.neg_one_pow]
    simp_rw [hsame]
    rfl

/-! ### Part 4: Cross matrices, BMat symmetry, and two-digit congruence -/

private abbrev Cross6 (d e : ℕ) :=
  (Fin d → Fin e → Bool) × (Fin d → Fin e → Bool) ×
  (Fin d → Fin e → Bool) × (Fin d → Fin e → Bool) ×
  (Fin d → Fin e → Bool) × (Fin d → Fin e → Bool)

private def IsCrossValid {d e : ℕ} (M : Cross6 d e) : Prop :=
  let (M01, M02, M10, M12, M20, M21) := M
  (∀ i : Fin d, rowCount M01 true i + rowCount M02 true i = e) ∧
  (∀ i : Fin d, rowCount M10 true i + rowCount M12 true i = e) ∧
  (∀ i : Fin d, rowCount M20 true i + rowCount M21 true i = e) ∧
  (∀ j : Fin e, colCount M10 true j + colCount M20 true j = d) ∧
  (∀ j : Fin e, colCount M21 true j + colCount M01 true j = d) ∧
  (∀ j : Fin e, colCount M02 true j + colCount M12 true j = d)

private def pairMat {d e : ℕ} (A B : Fin d → Fin e → Bool) :
    Fin d → (Fin e ⊕ Fin e) → Bool :=
  fun i => Sum.elim (A i) (B i)

private lemma rowCount_pairMat {d e : ℕ} (A B : Fin d → Fin e → Bool) (i : Fin d) :
    (univ.filter fun j : Fin e ⊕ Fin e => pairMat A B i j = true).card =
      rowCount A true i + rowCount B true i := by
  rw [Finset.card_filter, Fintype.sum_sum_type, rowCount_eq_sum, rowCount_eq_sum]
  rfl

private lemma colCount_pairMat_inl {d e : ℕ} (A B : Fin d → Fin e → Bool) (j : Fin e) :
    (univ.filter fun i : Fin d => pairMat A B i (Sum.inl j) = true).card =
      colCount A true j := rfl

private lemma colCount_pairMat_inr {d e : ℕ} (A B : Fin d → Fin e → Bool) (j : Fin e) :
    (univ.filter fun i : Fin d => pairMat A B i (Sum.inr j) = true).card =
      colCount B true j := rfl

private lemma card_pair_eq_matCount {d e : ℕ} (c1 c2 : Fin e → ℕ) :
    (by classical exact (univ.filter fun P : (Fin d → Fin e → Bool) × (Fin d → Fin e → Bool) =>
      (∀ i, rowCount P.1 true i + rowCount P.2 true i = e) ∧
      (∀ j, colCount P.1 true j = c1 j) ∧
      (∀ j, colCount P.2 true j = c2 j)).card) =
    matCount (fun _ : Fin d => e) (Sum.elim c1 c2) := by
  classical
  unfold matCount
  refine Finset.card_bij (fun P _ => pairMat P.1 P.2) ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    refine ⟨fun i => by rw [rowCount_pairMat]; exact hP.1 i, fun j => ?_⟩
    rcases j with j | j
    · rw [colCount_pairMat_inl]; exact hP.2.1 j
    · rw [colCount_pairMat_inr]; exact hP.2.2 j
  · intro P1 _ P2 _ heq
    refine Prod.ext ?_ ?_
    · ext i j; exact congrFun (congrFun heq i) (Sum.inl j)
    · ext i j; exact congrFun (congrFun heq i) (Sum.inr j)
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    refine ⟨(fun i j => M i (Sum.inl j), fun i j => M i (Sum.inr j)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => ?_, fun j => hM.2 (Sum.inl j), fun j => hM.2 (Sum.inr j)⟩
      have hi := hM.1 i
      rw [← rowCount_pairMat]
      convert hi using 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases j with j | j <;> rfl
    · ext i j; rcases j with j | j <;> rfl

private lemma BMat_eq_card_crossValid (d e : ℕ) :
    BMat d e = (by classical exact (univ.filter (IsCrossValid (d := d) (e := e))).card) := by
  classical
  let proj : Cross6 d e →
      (Fin e → Fin (d + 1)) × (Fin e → Fin (d + 1)) × (Fin e → Fin (d + 1)) :=
    fun M =>
      (fun j => ⟨colCount M.2.2.1 true j, Nat.lt_succ_of_le (by simpa using colCount_le M.2.2.1 true j)⟩,
       fun j => ⟨colCount M.2.2.2.2.2 true j, Nat.lt_succ_of_le (by simpa using colCount_le M.2.2.2.2.2 true j)⟩,
       fun j => ⟨colCount M.2.1 true j, Nat.lt_succ_of_le (by simpa using colCount_le M.2.1 true j)⟩)
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [Fintype.sum_prod_type]
  unfold BMat
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ =>
    Finset.sum_congr rfl (fun w _ => ?_)))
  rw [← card_pair_eq_matCount (fun i => d - (u i).val) (fun j => (v j).val),
      ← card_pair_eq_matCount (fun i => d - (v i).val) (fun j => (w j).val),
      ← card_pair_eq_matCount (fun i => d - (w i).val) (fun j => (u j).val)]
  rw [← Finset.card_product, ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun M _ => (((M.2.2.2.2.1, M.2.2.2.2.2), (M.1, M.2.1)), (M.2.2.2.1, M.2.2.1))) ?_ ?_ ?_
  · intro M hM
    rcases M with ⟨M01, M02, M10, M12, M20, M21⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      IsCrossValid, proj, Prod.mk.injEq, funext_iff, Fin.ext_iff] at hM ⊢
    rcases hM with ⟨⟨hr0, hr1, hr2, hc0, hc1, hc2⟩, hu, hv, hw⟩
    refine ⟨⟨⟨hr2, fun j => ?_, fun j => hv j⟩, ⟨hr0, fun j => ?_, fun j => hw j⟩⟩,
      ⟨fun i => by rw [add_comm]; exact hr1 i, fun j => ?_, fun j => hu j⟩⟩
    · have := hc0 j; have := hu j; omega
    · have := hc1 j; have := hv j; omega
    · have := hc2 j; have := hw j; omega
  · intro M1 _ M2 _ h
    rcases M1 with ⟨a1, b1, c1, d1, e1, f1⟩
    rcases M2 with ⟨a2, b2, c2, d2, e2, f2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro T hT
    rcases T with ⟨⟨⟨M20, M21⟩, ⟨M01, M02⟩⟩, ⟨M12, M10⟩⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨⟨⟨hr2, hc20, hc21⟩, ⟨hr0, hc01, hc02⟩⟩, ⟨hr1, hc12, hc10⟩⟩
    refine ⟨(M01, M02, M10, M12, M20, M21), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCrossValid, proj,
      Prod.mk.injEq, funext_iff, Fin.ext_iff]
    refine ⟨⟨hr0, fun i => by rw [add_comm]; exact hr1 i, hr2,
      fun j => by have := (u j).isLt; have := hc10 j; have := hc20 j; omega,
      fun j => by have := (v j).isLt; have := hc21 j; have := hc01 j; omega,
      fun j => by have := (w j).isLt; have := hc02 j; have := hc12 j; omega⟩,
      hc10, hc21, hc02⟩

theorem BMat_comm (d e : ℕ) : BMat d e = BMat e d := by
  classical
  rw [BMat_eq_card_crossValid, BMat_eq_card_crossValid]
  let tr : Cross6 d e → Cross6 e d := fun M =>
    (fun j i => M.2.2.1 i j,
     fun j i => M.2.2.2.2.1 i j,
     fun j i => M.1 i j,
     fun j i => M.2.2.2.2.2 i j,
     fun j i => M.2.1 i j,
     fun j i => M.2.2.2.1 i j)
  refine Finset.card_bij (fun M _ => tr M) ?_ ?_ ?_
  · intro M hM
    rcases M with ⟨M01, M02, M10, M12, M20, M21⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCrossValid, tr,
      rowCount, colCount] at hM ⊢
    rcases hM with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
    exact ⟨hc0, fun j => by rw [add_comm]; exact hc1 j, hc2,
      hr0, fun i => by rw [add_comm]; exact hr1 i, hr2⟩
  · intro M1 _ M2 _ h
    rcases M1 with ⟨a1, b1, c1, d1, e1, f1⟩
    rcases M2 with ⟨a2, b2, c2, d2, e2, f2⟩
    simp only [tr, Prod.mk.injEq, funext_iff] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    refine Prod.ext (funext fun i => funext fun j => h3 j i)
      (Prod.ext (funext fun i => funext fun j => h5 j i)
      (Prod.ext (funext fun i => funext fun j => h1 j i)
      (Prod.ext (funext fun i => funext fun j => h6 j i)
      (Prod.ext (funext fun i => funext fun j => h2 j i)
        (funext fun i => funext fun j => h4 j i)))))
  · intro N hN
    rcases N with ⟨N01, N02, N10, N12, N20, N21⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCrossValid] at hN
    rcases hN with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
    refine ⟨(fun i j => N10 j i, fun i j => N20 j i, fun i j => N01 j i,
      fun i j => N21 j i, fun i j => N02 j i, fun i j => N12 j i), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCrossValid, rowCount, colCount]
    exact ⟨hc0, fun i => by rw [add_comm]; exact hc1 i, hc2,
      hr0, fun j => by rw [add_comm]; exact hr1 j, hr2⟩

theorem BMat_zero_left (e : ℕ) : BMat 0 e = 1 := by
  classical
  rw [BMat_eq_card_crossValid]
  let m0 : Cross6 0 e :=
    (fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
     fun i => i.elim0, fun i => i.elim0, fun i => i.elim0)
  have huniq : ∀ M : Cross6 0 e, M = m0 := fun ⟨a, b, c, d, f, g⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
      (ext i; exact i.elim0)
  have hsing : (univ.filter (IsCrossValid (d := 0) (e := e))) = {m0} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [huniq M]
    simp only [iff_true]
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun j => by simp [colCount], fun j => by simp [colCount], fun j => by simp [colCount]⟩
  rw [hsing, Finset.card_singleton]

private abbrev MixIdx (p e d : ℕ) := (Fin e × ZMod p) ⊕ Fin d

private def shiftMix {p e d : ℕ} (s : Fin e → ZMod p) : MixIdx p e d ≃ MixIdx p e d where
  toFun
    | Sum.inl (i, t) => Sum.inl (i, t - s i)
    | Sum.inr r => Sum.inr r
  invFun
    | Sum.inl (i, t) => Sum.inl (i, t + s i)
    | Sum.inr r => Sum.inr r
  left_inv x := by rcases x with ⟨i, t⟩ | r <;> simp
  right_inv x := by rcases x with ⟨i, t⟩ | r <;> simp

private def actMix {p e d : ℕ} (v : Fin 3 × Fin e → ZMod p)
    (o : Orient (MixIdx p e d)) : Orient (MixIdx p e d) :=
  (fun a b => o.1 (shiftMix (fun i => v (0, i)) a) (shiftMix (fun j => v (1, j)) b),
   fun a b => o.2.1 (shiftMix (fun i => v (0, i)) a) (shiftMix (fun k => v (2, k)) b),
   fun a b => o.2.2 (shiftMix (fun j => v (1, j)) a) (shiftMix (fun k => v (2, k)) b))

private lemma actMix_zero {p e d : ℕ} (o : Orient (MixIdx p e d)) :
    actMix 0 o = o := by
  have hs : ∀ a : Fin 3, shiftMix (p := p) (e := e) (d := d) (fun _ => (0 : ZMod p)) = Equiv.refl _ := by
    intro a; ext x; rcases x with ⟨i, t⟩ | r <;> simp [shiftMix]
  rcases o with ⟨m1, m2, m3⟩
  simp [actMix, hs 0]

private lemma actMix_add {p e d : ℕ} (u v : Fin 3 × Fin e → ZMod p)
    (o : Orient (MixIdx p e d)) :
    actMix (u + v) o = actMix u (actMix v o) := by
  have hs : ∀ (a : Fin 3) (x : MixIdx p e d),
      shiftMix (fun i => u (a, i) + v (a, i)) x =
        shiftMix (fun i => v (a, i)) (shiftMix (fun i => u (a, i)) x) := by
    intro a x
    rcases x with ⟨i, t⟩ | r
    · simp [shiftMix, sub_add_eq_sub_sub]
    · rfl
  rcases o with ⟨m1, m2, m3⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext x y; simp [actMix, hs])

private lemma actMix_balanced {p e d : ℕ} [Fact p.Prime] (v : Fin 3 × Fin e → ZMod p)
    (o : Orient (MixIdx p e d)) (ho : IsBalanced o) :
    IsBalanced (actMix v o) := by
  let e0 := shiftMix (d := d) (fun i => v (0, i))
  let e1 := shiftMix (d := d) (fun i => v (1, i))
  let e2 := shiftMix (d := d) (fun i => v (2, i))
  rcases ho with ⟨h0, h1, h2⟩
  refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
  · simpa [deg0, actMix, e0, e1, e2, rowCount_comp] using h0 (e0 a)
  · simpa [deg1, actMix, e0, e1, e2, rowCount_comp, colCount_comp] using h1 (e1 b)
  · simpa [deg2, actMix, e0, e1, e2, colCount_comp] using h2 (e2 c)

private lemma actMix_orientSign {p e d : ℕ} [Fact p.Prime] (v : Fin 3 × Fin e → ZMod p)
    (o : Orient (MixIdx p e d)) :
    orientSign (actMix v o) = orientSign o := by
  let e0 := shiftMix (d := d) (fun i => v (0, i))
  let e1 := shiftMix (d := d) (fun i => v (1, i))
  let e2 := shiftMix (d := d) (fun i => v (2, i))
  have hm1 : matOnes (actMix v o).1 = matOnes o.1 := by
    simpa [actMix, e0, e1] using matOnes_comp o.1 e0 e1
  have hm2 : matOnes (actMix v o).2.1 = matOnes o.2.1 := by
    simpa [actMix, e0, e2] using matOnes_comp o.2.1 e0 e2
  have hm3 : matOnes (actMix v o).2.2 = matOnes o.2.2 := by
    simpa [actMix, e1, e2] using matOnes_comp o.2.2 e1 e2
  simp [orientSign, orientOnes, hm1, hm2, hm3]

private def combineMix {p e d : ℕ} (oB : Orient (Fin e)) (oS : Orient (Fin d))
    (M : Cross6 d e) : Orient (MixIdx p e d) :=
  let (M01, M02, M10, M12, M20, M21) := M
  (fun a b => match a, b with
    | Sum.inl (i, _), Sum.inl (j, _) => oB.1 i j
    | Sum.inl (j, _), Sum.inr i => !(M10 i j)
    | Sum.inr i, Sum.inl (j, _) => M01 i j
    | Sum.inr i, Sum.inr j => oS.1 i j,
   fun a b => match a, b with
    | Sum.inl (i, _), Sum.inl (k, _) => oB.2.1 i k
    | Sum.inl (j, _), Sum.inr i => !(M20 i j)
    | Sum.inr i, Sum.inl (j, _) => M02 i j
    | Sum.inr i, Sum.inr k => oS.2.1 i k,
   fun a b => match a, b with
    | Sum.inl (j, _), Sum.inl (k, _) => oB.2.2 j k
    | Sum.inl (j, _), Sum.inr i => !(M21 i j)
    | Sum.inr i, Sum.inl (j, _) => M12 i j
    | Sum.inr j, Sum.inr k => oS.2.2 j k)

private def splitMix {p e d : ℕ} (o : Orient (MixIdx p e d)) :
    Orient (Fin e) × Orient (Fin d) × Cross6 d e :=
  ((fun i j => o.1 (Sum.inl (i, 0)) (Sum.inl (j, 0)),
    fun i k => o.2.1 (Sum.inl (i, 0)) (Sum.inl (k, 0)),
    fun j k => o.2.2 (Sum.inl (j, 0)) (Sum.inl (k, 0))),
   (fun i j => o.1 (Sum.inr i) (Sum.inr j),
    fun i k => o.2.1 (Sum.inr i) (Sum.inr k),
    fun j k => o.2.2 (Sum.inr j) (Sum.inr k)),
   (fun i j => o.1 (Sum.inr i) (Sum.inl (j, 0)),
    fun i j => o.2.1 (Sum.inr i) (Sum.inl (j, 0)),
    fun i j => !(o.1 (Sum.inl (j, 0)) (Sum.inr i)),
    fun i j => o.2.2 (Sum.inr i) (Sum.inl (j, 0)),
    fun i j => !(o.2.1 (Sum.inl (j, 0)) (Sum.inr i)),
    fun i j => !(o.2.2 (Sum.inl (j, 0)) (Sum.inr i))))

private lemma splitMix_combineMix {p e d : ℕ} (oB : Orient (Fin e)) (oS : Orient (Fin d))
    (M : Cross6 d e) :
    splitMix (combineMix (p := p) oB oS M) = (oB, oS, M) := by
  rcases oB with ⟨b1, b2, b3⟩
  rcases oS with ⟨s1, s2, s3⟩
  rcases M with ⟨m01, m02, m10, m12, m20, m21⟩
  simp [splitMix, combineMix]

private lemma fixed_mix_iff {p e d : ℕ} (o : Orient (MixIdx p e d)) :
    (∀ v : Fin 3 × Fin e → ZMod p, actMix v o = o) ↔
      let (oB, oS, M) := splitMix o
      o = combineMix oB oS M := by
  constructor
  · intro hfix
    rcases o with ⟨m1, m2, m3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext a b
      rcases a with ⟨i, t⟩ | i <;> rcases b with ⟨j, s⟩ | j
      · let v : Fin 3 × Fin e → ZMod p := fun u =>
          if u = (0, i) then t else if u = (1, j) then s else 0
        have hv := congrArg (fun x => x.1 (Sum.inl (i, t)) (Sum.inl (j, s))) (hfix v)
        have hne : (1, j) ≠ (0, i) := by simp
        simpa [actMix, shiftMix, splitMix, combineMix, v, hne] using hv.symm
      · let v : Fin 3 × Fin e → ZMod p := fun u => if u = (0, i) then t else 0
        have hv := congrArg (fun x => x.1 (Sum.inl (i, t)) (Sum.inr j)) (hfix v)
        simpa [actMix, shiftMix, splitMix, combineMix, v] using hv.symm
      · let v : Fin 3 × Fin e → ZMod p := fun u => if u = (1, j) then s else 0
        have hv := congrArg (fun x => x.1 (Sum.inr i) (Sum.inl (j, s))) (hfix v)
        simpa [actMix, shiftMix, splitMix, combineMix, v] using hv.symm
      · rfl
    · ext a b
      rcases a with ⟨i, t⟩ | i <;> rcases b with ⟨k, r⟩ | k
      · let v : Fin 3 × Fin e → ZMod p := fun u =>
          if u = (0, i) then t else if u = (2, k) then r else 0
        have hv := congrArg (fun x => x.2.1 (Sum.inl (i, t)) (Sum.inl (k, r))) (hfix v)
        have hne : (2, k) ≠ (0, i) := by simp
        simpa [actMix, shiftMix, splitMix, combineMix, v, hne] using hv.symm
      · let v : Fin 3 × Fin e → ZMod p := fun u => if u = (0, i) then t else 0
        have hv := congrArg (fun x => x.2.1 (Sum.inl (i, t)) (Sum.inr k)) (hfix v)
        simpa [actMix, shiftMix, splitMix, combineMix, v] using hv.symm
      · let v : Fin 3 × Fin e → ZMod p := fun u => if u = (2, k) then r else 0
        have hv := congrArg (fun x => x.2.1 (Sum.inr i) (Sum.inl (k, r))) (hfix v)
        simpa [actMix, shiftMix, splitMix, combineMix, v] using hv.symm
      · rfl
    · ext a b
      rcases a with ⟨j, s⟩ | j <;> rcases b with ⟨k, r⟩ | k
      · let v : Fin 3 × Fin e → ZMod p := fun u =>
          if u = (1, j) then s else if u = (2, k) then r else 0
        have hv := congrArg (fun x => x.2.2 (Sum.inl (j, s)) (Sum.inl (k, r))) (hfix v)
        have hne : (2, k) ≠ (1, j) := by simp
        simpa [actMix, shiftMix, splitMix, combineMix, v, hne] using hv.symm
      · let v : Fin 3 × Fin e → ZMod p := fun u => if u = (1, j) then s else 0
        have hv := congrArg (fun x => x.2.2 (Sum.inl (j, s)) (Sum.inr k)) (hfix v)
        simpa [actMix, shiftMix, splitMix, combineMix, v] using hv.symm
      · let v : Fin 3 × Fin e → ZMod p := fun u => if u = (2, k) then r else 0
        have hv := congrArg (fun x => x.2.2 (Sum.inr j) (Sum.inl (k, r))) (hfix v)
        simpa [actMix, shiftMix, splitMix, combineMix, v] using hv.symm
      · rfl
  · intro heq v
    rw [heq]
    rcases splitMix o with ⟨oB, oS, ⟨m01, m02, m10, m12, m20, m21⟩⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (
      ext a b
      rcases a with ⟨i, t⟩ | i <;> rcases b with ⟨j, s⟩ | j <;> rfl)

private lemma mul_add_eq_unique {p e d a b : ℕ} (hdp : d < p) (hb : b ≤ 2 * d)
    (heq : p * a + b = p * e + d) : a = e ∧ b = d := by
  have h1 : a ≤ e := by nlinarith
  have h2 : e ≤ a := by nlinarith
  have ha : a = e := le_antisymm h1 h2
  subst ha
  exact ⟨rfl, by omega⟩

private lemma rowCount_mix_inl {p e d : ℕ} [Fact p.Prime]
    (B : Fin e → Fin e → Bool) (S : Fin d → Fin d → Bool)
    (BS : Fin d → Fin e → Bool) (SB : Fin d → Fin e → Bool)
    (b : Bool) (j : Fin e) (t : ZMod p) :
    rowCount (fun x y : MixIdx p e d => match x, y with
      | Sum.inl (x1, _), Sum.inl (y1, _) => B x1 y1
      | Sum.inl (x1, _), Sum.inr y2 => !(BS y2 x1)
      | Sum.inr x2, Sum.inl (y1, _) => SB x2 y1
      | Sum.inr x2, Sum.inr y2 => S x2 y2) b (Sum.inl (j, t)) =
      p * rowCount B b j + colCount BS (!b) j := by
  rw [rowCount_eq_sum, rowCount_eq_sum, colCount_eq_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : B j k = b <;> simp [h, ZMod.card]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hiff : ((!BS i j) = b) ↔ (BS i j = !b) := by cases BS i j <;> cases b <;> simp
    dsimp only
    simp [hiff]

private lemma rowCount_mix_inr {p e d : ℕ} [Fact p.Prime]
    (B : Fin e → Fin e → Bool) (S : Fin d → Fin d → Bool)
    (BS : Fin d → Fin e → Bool) (SB : Fin d → Fin e → Bool)
    (b : Bool) (i : Fin d) :
    rowCount (fun x y : MixIdx p e d => match x, y with
      | Sum.inl (x1, _), Sum.inl (y1, _) => B x1 y1
      | Sum.inl (x1, _), Sum.inr y2 => !(BS y2 x1)
      | Sum.inr x2, Sum.inl (y1, _) => SB x2 y1
      | Sum.inr x2, Sum.inr y2 => S x2 y2) b (Sum.inr i) =
      p * rowCount SB b i + rowCount S b i := by
  rw [rowCount_eq_sum, rowCount_eq_sum, rowCount_eq_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : SB i k = b <;> simp [h, ZMod.card]

private lemma colCount_mix_inl {p e d : ℕ} [Fact p.Prime]
    (B : Fin e → Fin e → Bool) (S : Fin d → Fin d → Bool)
    (BS : Fin d → Fin e → Bool) (SB : Fin d → Fin e → Bool)
    (b : Bool) (j : Fin e) (t : ZMod p) :
    colCount (fun x y : MixIdx p e d => match x, y with
      | Sum.inl (x1, _), Sum.inl (y1, _) => B x1 y1
      | Sum.inl (x1, _), Sum.inr y2 => !(BS y2 x1)
      | Sum.inr x2, Sum.inl (y1, _) => SB x2 y1
      | Sum.inr x2, Sum.inr y2 => S x2 y2) b (Sum.inl (j, t)) =
      p * colCount B b j + colCount SB b j := by
  rw [colCount_eq_sum, colCount_eq_sum, colCount_eq_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : B k j = b <;> simp [h, ZMod.card]

private lemma colCount_mix_inr {p e d : ℕ} [Fact p.Prime]
    (B : Fin e → Fin e → Bool) (S : Fin d → Fin d → Bool)
    (BS : Fin d → Fin e → Bool) (SB : Fin d → Fin e → Bool)
    (b : Bool) (i : Fin d) :
    colCount (fun x y : MixIdx p e d => match x, y with
      | Sum.inl (x1, _), Sum.inl (y1, _) => B x1 y1
      | Sum.inl (x1, _), Sum.inr y2 => !(BS y2 x1)
      | Sum.inr x2, Sum.inl (y1, _) => SB x2 y1
      | Sum.inr x2, Sum.inr y2 => S x2 y2) b (Sum.inr i) =
      p * rowCount BS (!b) i + colCount S b i := by
  rw [colCount_eq_sum, rowCount_eq_sum, colCount_eq_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hiff : ((!BS i j) = b) ↔ (BS i j = !b) := by cases BS i j <;> cases b <;> simp
  by_cases h : BS i j = !b <;> simp [h, hiff, ZMod.card]

private lemma combineMix_balanced_iff {p e d : ℕ} [Fact p.Prime] (hdp : d < p)
    (oB : Orient (Fin e)) (oS : Orient (Fin d)) (M : Cross6 d e) :
    IsBalanced (combineMix (p := p) oB oS M) ↔
      IsBalanced oB ∧ IsBalanced oS ∧ IsCrossValid M := by
  rcases M with ⟨M01, M02, M10, M12, M20, M21⟩
  have hcard : Fintype.card (MixIdx p e d) = p * e + d := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm]
  have h0_inl : ∀ j t, deg0 (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21))
      (Sum.inl (j, t)) = p * deg0 oB j + (colCount M10 true j + colCount M20 true j) := by
    intro j t
    simp only [deg0, combineMix, rowCount_mix_inl, Bool.not_false]
    ring
  have h1_inl : ∀ j t, deg1 (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21))
      (Sum.inl (j, t)) = p * deg1 oB j + (colCount M01 true j + colCount M21 true j) := by
    intro j t
    simp only [deg1, combineMix, colCount_mix_inl, rowCount_mix_inl, Bool.not_false]
    ring
  have h2_inl : ∀ j t, deg2 (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21))
      (Sum.inl (j, t)) = p * deg2 oB j + (colCount M02 true j + colCount M12 true j) := by
    intro j t
    simp only [deg2, combineMix, colCount_mix_inl]
    ring
  have h0_inr : ∀ i, deg0 (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21))
      (Sum.inr i) = p * (rowCount M01 false i + rowCount M02 false i) + deg0 oS i := by
    intro i
    simp only [deg0, combineMix, rowCount_mix_inr]
    ring
  have h1_inr : ∀ i, deg1 (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21))
      (Sum.inr i) = p * (rowCount M10 false i + rowCount M12 false i) + deg1 oS i := by
    intro i
    simp only [deg1, combineMix, colCount_mix_inr, rowCount_mix_inr, Bool.not_true]
    ring
  have h2_inr : ∀ i, deg2 (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21))
      (Sum.inr i) = p * (rowCount M20 false i + rowCount M21 false i) + deg2 oS i := by
    intro i
    simp only [deg2, combineMix, colCount_mix_inr, Bool.not_true]
    ring
  have hcomp : ∀ (A B : Fin d → Fin e → Bool) (i : Fin d),
      rowCount A false i + rowCount B false i = e ↔ rowCount A true i + rowCount B true i = e := by
    intro A B i
    have hA := rowCount_false_add_true A i
    have hB := rowCount_false_add_true B i
    simp only [Fintype.card_fin] at hA hB
    omega
  constructor
  · rintro ⟨H0, H1, H2⟩
    have hB0 : ∀ j, deg0 oB j = e ∧ colCount M10 true j + colCount M20 true j = d := by
      intro j
      refine mul_add_eq_unique hdp ?_ (by rw [← h0_inl j 0, H0 (Sum.inl (j, 0)), hcard])
      have h1 := colCount_le M10 true j
      have h2 := colCount_le M20 true j
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hB1 : ∀ j, deg1 oB j = e ∧ colCount M01 true j + colCount M21 true j = d := by
      intro j
      refine mul_add_eq_unique hdp ?_ (by rw [← h1_inl j 0, H1 (Sum.inl (j, 0)), hcard])
      have h1 := colCount_le M01 true j
      have h2 := colCount_le M21 true j
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hB2 : ∀ j, deg2 oB j = e ∧ colCount M02 true j + colCount M12 true j = d := by
      intro j
      refine mul_add_eq_unique hdp ?_ (by rw [← h2_inl j 0, H2 (Sum.inl (j, 0)), hcard])
      have h1 := colCount_le M02 true j
      have h2 := colCount_le M12 true j
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hS0 : ∀ i, rowCount M01 false i + rowCount M02 false i = e ∧ deg0 oS i = d := by
      intro i
      refine mul_add_eq_unique hdp ?_ (by rw [← h0_inr i, H0 (Sum.inr i), hcard])
      have h1 := rowCount_le oS.1 false i
      have h2 := rowCount_le oS.2.1 false i
      simp only [deg0, Fintype.card_fin] at h1 h2 ⊢
      omega
    have hS1 : ∀ i, rowCount M10 false i + rowCount M12 false i = e ∧ deg1 oS i = d := by
      intro i
      refine mul_add_eq_unique hdp ?_ (by rw [← h1_inr i, H1 (Sum.inr i), hcard])
      have h1 := colCount_le oS.1 true i
      have h2 := rowCount_le oS.2.2 false i
      simp only [deg1, Fintype.card_fin] at h1 h2 ⊢
      omega
    have hS2 : ∀ i, rowCount M20 false i + rowCount M21 false i = e ∧ deg2 oS i = d := by
      intro i
      refine mul_add_eq_unique hdp ?_ (by rw [← h2_inr i, H2 (Sum.inr i), hcard])
      have h1 := colCount_le oS.2.1 true i
      have h2 := colCount_le oS.2.2 true i
      simp only [deg2, Fintype.card_fin] at h1 h2 ⊢
      omega
    refine ⟨⟨fun j => by simpa using (hB0 j).1, fun j => by simpa using (hB1 j).1,
             fun j => by simpa using (hB2 j).1⟩,
            ⟨fun i => by simpa using (hS0 i).2, fun i => by simpa using (hS1 i).2,
             fun i => by simpa using (hS2 i).2⟩,
            ⟨fun i => (hcomp M01 M02 i).mp (hS0 i).1,
             fun i => (hcomp M10 M12 i).mp (hS1 i).1,
             fun i => (hcomp M20 M21 i).mp (hS2 i).1,
             fun j => (hB0 j).2,
             fun j => by rw [add_comm]; exact (hB1 j).2,
             fun j => (hB2 j).2⟩⟩
  · rintro ⟨⟨hB0, hB1, hB2⟩, ⟨hS0, hS1, hS2⟩, ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩⟩
    simp only [Fintype.card_fin] at hB0 hB1 hB2 hS0 hS1 hS2
    refine ⟨fun a => ?_, fun b => ?_, fun c => ?_⟩
    · rcases a with ⟨j, t⟩ | i
      · rw [h0_inl, hB0 j, hc0 j, hcard]
      · rw [h0_inr, (hcomp M01 M02 i).mpr (hr0 i), hS0 i, hcard]
    · rcases b with ⟨j, t⟩ | i
      · rw [h1_inl, hB1 j, add_comm (colCount M01 true j), hc1 j, hcard]
      · rw [h1_inr, (hcomp M10 M12 i).mpr (hr1 i), hS1 i, hcard]
    · rcases c with ⟨j, t⟩ | i
      · rw [h2_inl, hB2 j, hc2 j, hcard]
      · rw [h2_inr, (hcomp M20 M21 i).mpr (hr2 i), hS2 i, hcard]

private lemma matOnes_mix {p e d : ℕ} [Fact p.Prime]
    (B : Fin e → Fin e → Bool) (S : Fin d → Fin d → Bool)
    (BS : Fin d → Fin e → Bool) (SB : Fin d → Fin e → Bool) :
    matOnes (fun x y : MixIdx p e d => match x, y with
      | Sum.inl (x1, _), Sum.inl (y1, _) => B x1 y1
      | Sum.inl (x1, _), Sum.inr y2 => !(BS y2 x1)
      | Sum.inr x2, Sum.inl (y1, _) => SB x2 y1
      | Sum.inr x2, Sum.inr y2 => S x2 y2) =
      p ^ 2 * matOnes B + matOnes S + p * (matOnes SB + matOnes (fun i j => !(BS i j))) := by
  simp only [matOnes, Fintype.sum_sum_type, Fintype.sum_prod_type,
    rowCount_mix_inl, rowCount_mix_inr, Bool.not_true, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have h1 : ∑ j : Fin e, p * (p * rowCount B true j) = p ^ 2 * ∑ j : Fin e, rowCount B true j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
  have h2 : ∑ j : Fin e, p * colCount BS false j = p * ∑ i : Fin d, rowCount (fun x y => !(BS x y)) true i := by
    rw [← Finset.mul_sum]
    congr 1
    have hnot : ∀ j : Fin e, colCount BS false j = colCount (fun x y => !(BS x y)) true j := by
      intro j; rw [colCount_not]; rfl
    simp_rw [hnot]
    exact (matOnes_eq_sum_col (fun x y => !(BS x y))).symm
  have h3 : ∑ i : Fin d, p * rowCount SB true i = p * ∑ i : Fin d, rowCount SB true i := by
    rw [Finset.mul_sum]
  rw [h1, h2, h3]
  ring

private lemma combineMix_orientSign {p e d : ℕ} [Fact p.Prime] (hodd : Odd p)
    (oB : Orient (Fin e)) (oS : Orient (Fin d)) (M : Cross6 d e) (hM : IsCrossValid M) :
    orientSign (combineMix (p := p) oB oS M) = orientSign oB * orientSign oS := by
  rcases M with ⟨M01, M02, M10, M12, M20, M21⟩
  rcases hM with ⟨hr0, hr1, hr2, _, _, _⟩
  have hones : orientOnes (combineMix (p := p) oB oS (M01, M02, M10, M12, M20, M21)) =
      p ^ 2 * orientOnes oB + orientOnes oS +
        p * ((matOnes M01 + matOnes (fun i j => !(M10 i j))) +
             (matOnes M02 + matOnes (fun i j => !(M20 i j))) +
             (matOnes M12 + matOnes (fun i j => !(M21 i j)))) := by
    simp only [orientOnes, combineMix, matOnes_mix]
    ring
  have hs0 : matOnes M01 + matOnes M02 = d * e := by
    simp only [matOnes, ← Finset.sum_add_distrib, hr0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hs1 : matOnes M10 + matOnes M12 = d * e := by
    simp only [matOnes, ← Finset.sum_add_distrib, hr1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hs2 : matOnes M20 + matOnes M21 = d * e := by
    simp only [matOnes, ← Finset.sum_add_distrib, hr2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hn10 : matOnes (fun i j => !(M10 i j)) + matOnes M10 = d * e := by
    simpa [Fintype.card_fin] using matOnes_not M10
  have hn20 : matOnes (fun i j => !(M20 i j)) + matOnes M20 = d * e := by
    simpa [Fintype.card_fin] using matOnes_not M20
  have hn21 : matOnes (fun i j => !(M21 i j)) + matOnes M21 = d * e := by
    simpa [Fintype.card_fin] using matOnes_not M21
  have hev : Even ((matOnes M01 + matOnes (fun i j => !(M10 i j))) +
      (matOnes M02 + matOnes (fun i j => !(M20 i j))) +
      (matOnes M12 + matOnes (fun i j => !(M21 i j)))) := by
    refine ⟨2 * (d * e) - matOnes M10, ?_⟩
    omega
  rw [orientSign, hones, pow_add, pow_add, pow_mul, hodd.pow.neg_one_pow,
    (hev.mul_left p).neg_one_pow, mul_one]
  rfl

theorem two_digit_cong {p e d : ℕ} (hp : p.Prime) (hodd : Odd p) (hdp : d < p) :
    C (p * e + d) ≡ C e * C d * (BMat d e : ℤ) [ZMOD (p : ℤ)] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (Orient (MixIdx p e d)) := fintypeOrient (MixIdx p e d)
  rw [C_eq_orientSum (p * e + d), C_eq_orientSum e, C_eq_orientSum d, BMat_eq_card_crossValid]
  have heq_card : Fintype.card (MixIdx p e d) = p * e + d := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm]
  rw [← orientSum_congr (Fintype.equivFinOfCardEq heq_card)]
  let act : (Fin 3 × Fin e → ZMod p) → {o : Orient (MixIdx p e d) // IsBalanced o} →
      {o : Orient (MixIdx p e d) // IsBalanced o} :=
    fun v y => ⟨actMix v y.1, actMix_balanced v y.1 y.2⟩
  have h0 : ∀ y, act 0 y = y := fun y => Subtype.ext (actMix_zero y.1)
  have hadd : ∀ u v y, act (u + v) y = act u (act v y) :=
    fun u v y => Subtype.ext (actMix_add u v y.1)
  rw [orientSum_eq_sum_subtype (MixIdx p e d)]
  have hgap : ∀ y : {o : Orient (MixIdx p e d) // IsBalanced o},
      Module.finrank (ZMod p) (stabSub act h0 hadd y) = Fintype.card (Fin 3 × Fin e) ∨
      1 ≤ Fintype.card (Fin 3 × Fin e) - Module.finrank (ZMod p) (stabSub act h0 hadd y) := by
    intro y
    have hle : Module.finrank (ZMod p) (stabSub act h0 hadd y) ≤ Fintype.card (Fin 3 × Fin e) := by
      have := Submodule.finrank_le (stabSub act h0 hadd y)
      rwa [Module.finrank_pi] at this
    omega
  have hcong := sum_mod_p_pow_of_action act h0 hadd
    (fun y : {o : Orient (MixIdx p e d) // IsBalanced o} => orientSign y.1)
    (fun v y => actMix_orientSign v y.1) 1 hgap
  rw [pow_one] at hcong
  have hfixed_eq :
      ∑ y ∈ univ.filter (fun y : {o : Orient (MixIdx p e d) // IsBalanced o} =>
        ∀ v, act v y = y), orientSign y.1 =
      orientSum (Fin e) * orientSum (Fin d) *
        ((univ.filter (IsCrossValid (d := d) (e := e))).card : ℤ) := by
    let SB := univ.filter (IsBalanced (α := Fin e))
    let SS := univ.filter (IsBalanced (α := Fin d))
    let SC := univ.filter (IsCrossValid (d := d) (e := e))
    have hprod_sum : orientSum (Fin e) * orientSum (Fin d) * (SC.card : ℤ) =
        ∑ t ∈ (SB ×ˢ SS) ×ˢ SC, orientSign t.1.1 * orientSign t.1.2 := by
      simp only [orientSum, SB, SS, Finset.sum_product, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hprod_sum]
    refine Finset.sum_bij (fun y _ => (((splitMix y.1).1, (splitMix y.1).2.1), (splitMix y.1).2.2))
      ?_ ?_ ?_ ?_
    · intro y hy
      have hfix : ∀ v, actMix v y.1 = y.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy).2 v)
      have hcm := (fixed_mix_iff y.1).mp hfix
      have hbal := (combineMix_balanced_iff (p := p) hdp (splitMix y.1).1 (splitMix y.1).2.1
        (splitMix y.1).2.2).mp (hcm ▸ y.2)
      simp only [SB, SS, SC, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hbal.1, hbal.2.1⟩, hbal.2.2⟩
    · intro y1 hy1 y2 hy2 heq
      have hfix1 : ∀ v, actMix v y1.1 = y1.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy1).2 v)
      have hfix2 : ∀ v, actMix v y2.1 = y2.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy2).2 v)
      have h1 : y1.1 = combineMix (splitMix y1.1).1 (splitMix y1.1).2.1 (splitMix y1.1).2.2 :=
        (fixed_mix_iff y1.1).mp hfix1
      have h2 : y2.1 = combineMix (splitMix y2.1).1 (splitMix y2.1).2.1 (splitMix y2.1).2.2 :=
        (fixed_mix_iff y2.1).mp hfix2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨ha, hb⟩, hc⟩
      exact Subtype.ext (by rw [h1, h2, ha, hb, hc])
    · intro t ht
      rcases t with ⟨⟨oB, oS⟩, M⟩
      simp only [SB, SS, SC, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hbal := (combineMix_balanced_iff (p := p) hdp oB oS M).mpr ⟨ht.1.1, ht.1.2, ht.2⟩
      refine ⟨⟨combineMix oB oS M, hbal⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v => Subtype.ext ?_⟩
        exact (fixed_mix_iff (combineMix (p := p) oB oS M)).mpr
          (by rw [splitMix_combineMix]) v
      · simp [splitMix_combineMix]
    · intro y hy
      have hfix : ∀ v, actMix v y.1 = y.1 := fun v =>
        congrArg Subtype.val ((Finset.mem_filter.mp hy).2 v)
      have hcm := (fixed_mix_iff y.1).mp hfix
      have hbal := (combineMix_balanced_iff (p := p) hdp (splitMix y.1).1 (splitMix y.1).2.1
        (splitMix y.1).2.2).mp (hcm ▸ y.2)
      conv_lhs => rw [hcm]
      exact combineMix_orientSign hodd (splitMix y.1).1 (splitMix y.1).2.1 (splitMix y.1).2.2 hbal.2.2
  rw [hfixed_eq] at hcong
  exact hcong

/-! ### Part 5: 48-case finite dispatch for 4 ≤ n < 100 even -/

private lemma ne_zero_of_two_digit {p e d : ℕ} (hp : p.Prime) (hodd : Odd p) (hdp : d < p)
    (hmod : (C e * C d * (BMat d e : ℤ)) % (p : ℤ) ≠ 0) : C (p * e + d) ≠ 0 := by
  intro h0
  have hcong := two_digit_cong (e := e) hp hodd hdp
  rw [h0] at hcong
  have hrem : (0 : ℤ) % (p : ℤ) = (C e * C d * (BMat d e : ℤ)) % (p : ℤ) := hcong
  rw [Int.zero_emod] at hrem
  exact hmod hrem.symm

private lemma ne_zero_of_prime_sq {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (he : Even d)
    (hmod : C d % ((p : ℤ) ^ 2) ≠ 0) : C (p * d) ≠ 0 := by
  intro h0
  have hcong := prime_sq_cong hp hd he
  rw [h0] at hcong
  have hrem : (0 : ℤ) % ((p : ℤ) ^ 2) = C d % ((p : ℤ) ^ 2) := hcong
  rw [Int.zero_emod] at hrem
  exact hmod hrem.symm

theorem C72_ne_zero (hC6 : C 6 = 143934466326000) (hB66 : BMat 6 6 % 11 = 4) :
    C 72 ≠ 0 := by
  have h72 : C (11 * 6 + 6) ≠ 0 := by
    refine ne_zero_of_two_digit (by norm_num) (by decide) (by norm_num) ?_
    rw [hC6, Int.mul_emod]
    have hb : (BMat 6 6 : ℤ) % ((11 : ℕ) : ℤ) = 4 := by
      rw [← Int.natCast_emod, hB66]
      rfl
    rw [hb]
    norm_num
  simpa using h72

private lemma C_ne_zero_of_values_ne72
    (hC2 : C 2 = 6) (hC4 : C 4 = 99630) (hC6 : C 6 = 143934466326000)
    (hB22 : BMat 2 2 = 546) (hB42 : BMat 4 2 = 5229010)
    (hB62 : BMat 6 2 = 93518382120) (hB44 : BMat 4 4 = 19290400609661890)
    (h72 : C 72 ≠ 0)
    (n : ℕ) (hn4 : 4 ≤ n) (hn100 : n < 100) (he : Even n) : C n ≠ 0 := by
  have hB24 : BMat 2 4 = 5229010 := by rw [BMat_comm, hB42]
  have hC0 : C 0 = 1 := C_zero
  have hB02 : BMat 0 2 = 1 := BMat_zero_left 2
  obtain ⟨m, rfl⟩ := he
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 49 := by omega
  interval_cases m
  · rw [show 2 + 2 = 4 by rfl, hC4]; decide
  · rw [show 3 + 3 = 6 by rfl, hC6]; decide
  · exact ne_zero_of_prime_sq (p := 2) (d := 4) (by norm_num) (by omega) ⟨2, rfl⟩
      (by rw [hC4]; norm_num)
  · exact ne_zero_of_two_digit (p := 5) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 5) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 7) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · intro h0
    have h1 := prime_sq_cong (p := 2) (d := 8) (by norm_num) (by omega) ⟨4, rfl⟩
    have h2 := prime_sq_cong (p := 2) (d := 4) (by norm_num) (by omega) ⟨2, rfl⟩
    have h3 := h1.trans h2
    rw [show 2 * 8 = 8 + 8 by rfl, h0, hC4] at h3
    have hrem : (0 : ℤ) % ((2 : ℤ) ^ 2) = (99630 : ℤ) % ((2 : ℤ) ^ 2) := h3
    norm_num at hrem
  · exact ne_zero_of_two_digit (p := 7) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_prime_sq (p := 5) (d := 4) (by norm_num) (by omega) ⟨2, rfl⟩
      (by rw [hC4]; norm_num)
  · exact ne_zero_of_two_digit (p := 11) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 11) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 13) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 11) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 13) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_two_digit (p := 13) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 17) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 17) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 19) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 19) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 19) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_two_digit (p := 19) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 23) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 23) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 23) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_two_digit (p := 23) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 13) (e := 4) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC4, hC2, hB24]; norm_num)
  · exact ne_zero_of_two_digit (p := 13) (e := 4) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC4, hB44]; norm_num)
  · exact ne_zero_of_two_digit (p := 29) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 29) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 31) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 31) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 31) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_two_digit (p := 31) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 17) (e := 4) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC4, hC2, hB24]; norm_num)
  · exact h72
  · exact ne_zero_of_two_digit (p := 37) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 37) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 37) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_two_digit (p := 37) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 41) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 41) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 43) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 43) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 43) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)
  · exact ne_zero_of_two_digit (p := 43) (e := 2) (d := 6) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC6, hB62]; norm_num)
  · exact ne_zero_of_two_digit (p := 47) (e := 2) (d := 0) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC0, hB02]; norm_num)
  · exact ne_zero_of_two_digit (p := 47) (e := 2) (d := 2) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hB22]; norm_num)
  · exact ne_zero_of_two_digit (p := 47) (e := 2) (d := 4) (by norm_num) (by decide) (by omega)
      (by rw [hC2, hC4, hB42]; norm_num)

theorem H2_of_values_ne72
    (hC2 : C 2 = 6) (hC4 : C 4 = 99630) (hC6 : C 6 = 143934466326000)
    (hB22 : BMat 2 2 = 546) (hB42 : BMat 4 2 = 5229010)
    (hB62 : BMat 6 2 = 93518382120) (hB44 : BMat 4 4 = 19290400609661890)
    (h72 : C 72 ≠ 0) :
    ∀ n : ℕ, 4 ≤ n → n < 100 → Even n →
      (graphPolynomial (completeMultipartite 3 n)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ => (3 - 1) * n / 2) ≠ 0 := by
  intro n hn4 hn100 he
  have h := C_ne_zero_of_values_ne72 hC2 hC4 hC6 hB22 hB42 hB62 hB44 h72 n hn4 hn100 he
  have hdeg : (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 ×ₗ Fin n => (3 - 1) * n / 2) =
      (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 ×ₗ Fin n => n) := by
    ext v
    simp
  rw [hdeg]
  exact h

theorem H2_of_values
    (hC2 : C 2 = 6) (hC4 : C 4 = 99630) (hC6 : C 6 = 143934466326000)
    (hB22 : BMat 2 2 = 546) (hB42 : BMat 4 2 = 5229010)
    (hB62 : BMat 6 2 = 93518382120) (hB44 : BMat 4 4 = 19290400609661890)
    (hB66 : BMat 6 6 % 11 = 4) :
    ∀ n : ℕ, 4 ≤ n → n < 100 → Even n →
      (graphPolynomial (completeMultipartite 3 n)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ => (3 - 1) * n / 2) ≠ 0 :=
  H2_of_values_ne72 hC2 hC4 hC6 hB22 hB42 hB62 hB44 (C72_ne_zero hC6 hB66)

end

end ATFinite


namespace ATB

/- Enumerate the margin vectors by their multiplicities. Repeated row-count
   subproblems are sorted and encoded in base sixteen. The kernel checks
   the numerical identities using the recurrence proved in this file. -/
open ATFinite

def bit (x : Bool) : ℕ := if x then 1 else 0

def scan : List ℕ → ℕ → (List ℕ → ℕ) → ℕ
  | [], t, F => if t = 0 then F [] else 0
  | a::l, t, F =>
    (if 0 < a ∧ 0 < t then scan l (t-1) (fun u => F ((a-1)::u)) else 0) +
      scan l t (fun u => F (a::u))

def ways (e : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => if l.sum = 0 then 1 else 0
  | n+1, l => scan l e (ways e n)

lemma cons_sum {α : Type} [Fintype α] {a : ℕ}
    (f : (Fin (a+1) → α) → ℕ) :
    ∑ x, f x = ∑ b : α, ∑ y : Fin a → α, f (Fin.cons b y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (a+1) => α)), Fintype.sum_prod_type]
  rfl

lemma scan_fin {a : ℕ} (c : Fin a → ℕ) (t : ℕ) (F : List ℕ → ℕ) :
    scan (List.ofFn c) t F =
    ∑ b : Fin a → Bool, if (∑ j, bit (b j)) = t ∧ (∀ j, bit (b j) ≤ c j)
      then F (List.ofFn fun j => c j - bit (b j)) else 0 := by
  induction a generalizing t F with
  | zero => simp [scan, eq_comm]
  | succ a ih =>
    rw [List.ofFn_succ, scan,cons_sum,Fintype.sum_bool, ih, ih]
    congr 1
    · conv_lhs => arg 3; rw [← sum_const_zero (s := (univ : Finset (Fin a → Bool))) (M := ℕ)]
      rw [← sum_ite_irrel]
      refine sum_congr rfl fun b _ => ?_
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ,
        List.ofFn_succ]
      simp only [show bit true = 1 from rfl]
      rw [← ite_and]
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩; exact ⟨by omega,by omega,h4⟩
      · rintro ⟨h3,h1,h4⟩; exact ⟨⟨by omega,by omega⟩,by omega,h4⟩
    · refine sum_congr rfl fun b _ => ?_
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ,
        List.ofFn_succ, show bit false = 0 from rfl, zero_add, Nat.zero_le, true_and,
        Nat.sub_zero]

lemma mat_expand {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : α → ℕ) (c : β → ℕ) :
    matCount r c =
      ∑ M : α → β → Bool, if (∀ i, (∑ j, bit (M i j)) = r i) ∧
        (∀ j, (∑ i, bit (M i j)) = c j) then 1 else 0 := by
  classical
  unfold matCount
  rw [card_filter]
  refine sum_congr (by ext; simp) fun M _ => ?_
  simp only [card_filter,bit]
  split <;> simp_all

lemma mat_step {a d : ℕ} (e : ℕ) (c : Fin a → ℕ) :
    matCount (fun _ : Fin (d+1) => e) c =
      ∑ b : Fin a → Bool, if (∑ j, bit (b j)) = e ∧ (∀ j, bit (b j) ≤ c j)
      then matCount (fun _ : Fin d => e) (fun j => c j - bit (b j)) else 0 := by
  rw [mat_expand,cons_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mat_expand]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ (n := d)]
  split
  next h =>
    refine sum_congr rfl fun M _ => ?_
    have h' : (∀ j, bit (b j) + (∑ i, bit (M i j)) = c j) ↔
        (∀ j, (∑ i, bit (M i j)) = c j - bit (b j)) :=
      forall_congr' fun j => by have := h.2 j; omega
    simp only [h.1, true_and, h']
    split <;> simp_all
  next h =>
    refine sum_eq_zero fun M _ => if_neg ?_
    rintro ⟨⟨he,_⟩,hc⟩
    exact h ⟨he, fun j => by have := hc j; omega⟩

lemma ways_spec {a d : ℕ} (e : ℕ) (c : Fin a → ℕ) :
    ways e d (List.ofFn c) = matCount (fun _ : Fin d => e) c := by
  induction d generalizing c with
  | zero =>
    rw [ways,List.sum_ofFn,mat_expand]
    simp [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),eq_comm]
  | succ d ih =>
    rw [ways,scan_fin,mat_step]
    simp_rw [ih]

lemma scan_ext (l : List ℕ) (k : ℕ) (F G : List ℕ → ℕ)
    (h : ∀ a, F a = G a) : scan l k F = scan l k G := by rw [funext h]

lemma scan_perm {l p : List ℕ} (h : l.Perm p) (k : ℕ) (F : List ℕ → ℕ)
    (hF : ∀ {a b : List ℕ}, a.Perm b → F a = F b) : scan l k F = scan p k F := by
  induction h generalizing k F with
  | nil => rfl
  | cons a _ ih =>
    rw [scan,scan,ih (k-1) _ (fun h => hF (.cons _ h)), ih k _ (fun h => hF (.cons _ h))]
  | trans _ _ h g => exact (h _ _ hF).trans (g _ _ hF)
  | swap a b l =>
    have H (a b k : ℕ) : scan l k (fun v => F (b::a::v)) =
        scan l k (fun v => F (a::b::v)) :=
      scan_ext _ _ _ _ fun v => hF (List.Perm.swap a b v)
    simp only [scan]
    rw [H a b k,H (a-1) b (k-1),H a (b-1) (k-1),H (a-1) (b-1) (k-1-1)]
    split_ifs <;> omega

lemma ways_perm {l l' : List ℕ} (e n : ℕ) (h : l.Perm l') :
    ways e n l = ways e n l' := by
  induction n generalizing l l' with
  | zero => rw [ways,ways,h.sum_eq]
  | succ n ih =>
    rw [ways,ways]
    exact scan_perm h e _ (fun p => ih p)

lemma mat_equiv {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : β ≃ γ) (r : α → ℕ) (c : β → ℕ) (d : γ → ℕ)
    (h : ∀ j, c j = d (e j)) : matCount r c = matCount r d := by
  classical
  rw [mat_expand,mat_expand]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl α)
    (Equiv.arrowCongr e (Equiv.refl Bool))) _ _ fun M => ?_
  apply if_congr _ rfl rfl
  simp only [Equiv.arrowCongr_apply,Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [← e.sum_comp (fun j => bit (M i (e.symm j)))]
    simp
  · rw [← e.forall_congr_right]
    simp [h]

def edge (d e : ℕ) (a b : List ℕ) : ℕ := ways e d (a.map (fun x => d-x) ++ b)
lemma fine_edge (d e : ℕ) (u v : Fin e → Fin (d+1)) :
    matCount (fun _ : Fin d => e) (Sum.elim (fun i => d - (u i).val) (fun j => (v j).val)) =
    edge d e (List.ofFn (fun i => (u i).val)) (List.ofFn (fun i => (v i).val)) := by
  rw [edge,List.map_ofFn, ← List.ofFn_fin_append,ways_spec]
  refine mat_equiv finSumFinEquiv _ _ _ ?_
  rintro (i|j)
  · simp [finSumFinEquiv_apply_left]
  · rw [finSumFinEquiv_apply_right, Fin.append_right]; rfl

def symm (F : List ℕ → ℕ) := ∀ {l l' : List ℕ}, l.Perm l' → F l = F l'

def raw (d n : ℕ) (F : List ℕ → ℕ) :=
  ∑ v : Fin n → Fin d, F (List.ofFn fun i => (v i).val)

lemma raw_succ (d n : ℕ) (F : List ℕ → ℕ) :
    raw d (n+1) F = ∑ x : Fin d, raw d n (fun v => F (x.val::v)) := by
  rw [raw,cons_sum]
  simp only [raw,List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

lemma raw_zero (d : ℕ) (F : List ℕ → ℕ) : raw d 0 F = F [] := by simp [raw]

lemma pascal (n : ℕ) (g : ℕ → ℕ) :
    (∑ j ∈ range (n+2), (n+1).choose j * g j) =
    (∑ j ∈ range (n+1), n.choose j * g j) +
      (∑ j ∈ range (n+1), n.choose j * g (j+1)) := by
  rw [sum_range_succ', sum_congr (rfl : range (n+1) = range (n+1))
    (g := fun j => n.choose j * g (j+1) + n.choose (j+1) * g (j+1))
    (fun j _ => by rw [Nat.choose_succ_succ, add_mul]), sum_add_distrib]
  conv_rhs => lhs; rw [sum_range_succ']
  simp [add_comm, add_left_comm]
  rw [sum_range_succ]
  simp

lemma raw_split (d n : ℕ) (F : List ℕ → ℕ) (h : symm F) :
    raw (d+1) n F = ∑ j ∈ range (n+1), n.choose j *
      raw d (n-j) (fun v => F (List.replicate j d ++ v)) := by
  induction n generalizing F with
  | zero => simp [raw_zero]
  | succ n ih =>
    rw [raw_succ,Fin.sum_univ_castSucc, pascal]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih _ (fun g => h (.cons _ g))]
    congr 1
    · simp_rw [show ∀ x : Fin d, raw (d+1) n (fun v => F (x.val::v)) =
        ∑ j ∈ range (n+1), n.choose j *
          raw d (n-j) (fun v => F (x.val :: (List.replicate j d ++ v))) from
          fun x => ih _ (fun g => h (.cons _ g))]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_sum,show n + 1 - j = n - j + 1 by have := mem_range.mp hj; omega, raw_succ]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      unfold raw
      exact sum_congr rfl fun a _ => h List.perm_middle.symm
    · simp [List.replicate_succ]

def down : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f n + down n f

lemma down_eq (n : ℕ) (f : ℕ → ℕ) : down n f = ∑ j ∈ range n, f j := by
  induction n <;> simp [down,sum_range_succ, *,add_comm]

def enum : ℕ → ℕ → (List ℕ → ℕ) → ℕ
  | 0,n,F => F (List.replicate n 0)
  | d+1,n,F => down (n+1) fun j => n.choose j *
      enum d (n-j) (fun v => F (List.replicate j (d+1) ++ v))

lemma enum_eq (d n : ℕ) (F : List ℕ → ℕ) (h : symm F) :
    enum d n F = raw (d+1) n F := by
  induction d generalizing n F with
  | zero =>
    simp [raw,enum]
  | succ d ih =>
    rw [enum,down_eq,raw_split (d+1) n F h]
    refine sum_congr rfl fun j _ => ?_
    rw [ih _ _ (fun hv => h (List.Perm.append_left _ hv))]

def traceB (d e : ℕ) (g : List ℕ → List ℕ → ℕ) :=
  enum d e fun u => enum d e fun v => enum d e fun w =>
    g u v * g v w * g w u

theorem edge_perm (d e : ℕ) {u v u' v' : List ℕ} (a : u.Perm u') (b : v.Perm v') :
    edge d e u v = edge d e u' v' :=
  ways_perm _ _ ((a.map _).append b)

theorem traceB_spec (d e : ℕ) : BMat d e = traceB d e (edge d e) := by
  unfold BMat traceB
  simp_rw [fine_edge]
  rw [enum_eq]
  · unfold raw
    all_goals dsimp only
    refine sum_congr rfl fun u _ => ?_
    rw [enum_eq]
    · unfold raw
      all_goals dsimp only
      refine sum_congr rfl fun v _ => ?_
      rw [enum_eq]
      · rfl
      · intro w w' h
        dsimp only
        rw [edge_perm d e (List.Perm.refl _) h,edge_perm d e h (List.Perm.refl _)]
    · intro v v' h
      dsimp only
      congr 1
      funext w
      rw [edge_perm d e (List.Perm.refl _) h,edge_perm d e h (List.Perm.refl _)]
  · intro u u' h
    dsimp only
    congr 1
    funext v
    congr 1
    funext w
    rw [edge_perm d e h (List.Perm.refl _),edge_perm d e (List.Perm.refl _) h]


lemma ways_balance {e d : ℕ} (l : List ℕ) (h : l.sum ≠ d*e) : ways e d l = 0 := by
  rw [← List.ofFn_get l,ways_spec,mat_expand]
  refine sum_eq_zero fun M _ => if_neg ?_
  rintro ⟨hr,hc⟩
  apply h
  calc
    _ = ∑ j, l.get j := by rw [← List.sum_ofFn, List.ofFn_get]
    _ = ∑ j, ∑ i, bit (M i j) := by simp only [hc]
    _ = _ := by rw [sum_comm]; simp [hr]

def fast (e : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => if l.sum = 0 then 1 else 0
  | d+1, l => if l.sum = (d+1)*e then scan l e (fast e d) else 0

lemma fast_eq (e d : ℕ) : fast e d = ways e d := by
  induction d with
  | zero => funext l; rw [fast,ways]
  | succ d ih =>
    funext l
    rw [fast,ih]
    split
    · rw [ways]
    · rename_i h; exact (ways_balance l h).symm

def entry (d e : ℕ) (a b : List ℕ) := fast e d (a.map (fun x => d-x) ++ b)
theorem compute (d e : ℕ) : BMat d e = traceB d e (entry d e) := by
  rw [traceB_spec]
  have he : entry d e = edge d e := by funext a b; rw [entry,fast_eq,edge]
  rw [he]

def pack : List ℕ → ℕ
  | [] => 0
  | a::l => pack l * 16 + a

def readList : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,t => t % 16 :: readList k (t / 16)

lemma readList_pack {l : List ℕ} (h : ∀ a ∈ l, a < 16) :
    readList l.length (pack l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    rw [List.length_cons,pack,readList, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha,Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha,
      Nat.zero_add,ih (by intro i hi; exact h i (by simp [hi]))]

def force {α : Type} (x : ℕ) (f : ℕ → α) := Nat.casesOn (motive := fun _ => α) (x+1) (f 0) f
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by rfl

def memo (l : List ℕ) (F : List ℕ → ℕ) : ℕ :=
  if l.all (fun x => x < 16) then
    force l.length (fun k => force (pack (l.insertionSort (· ≤ ·))) (fun t => F (readList k t)))
  else F l

theorem memo_correct (l : List ℕ) (e d : ℕ) : memo l (ways e d) = ways e d l := by
  unfold memo
  split
  next h =>
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    have hp := List.perm_insertionSort (· ≤ ·) l
    have hh := readList_pack (l := l.insertionSort (· ≤ ·)) (fun a ha => h a (hp.mem_iff.mp ha))
    rw [hp.length_eq] at hh
    rw [force_eq,force_eq,hh]
    exact ways_perm _ _ hp
  next => rfl

def work (e : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => if l.sum = 0 then 1 else 0
  | d+1, l => if l.sum = (d+1)*e then scan l e (fun v => memo v (work e d)) else 0

lemma work_eq (e d : ℕ) : work e d = ways e d := by
  induction d with
  | zero => funext l; rw [work,ways]
  | succ d ih =>
    funext l
    rw [work,ih]
    split
    · simp only [memo_correct,ways]
    · rename_i h; exact (ways_balance l h).symm

def entryM (d e : ℕ) (a b : List ℕ) :=
  let v := a.map (fun x => d-x) ++ b
  if v.sum = d*e then memo v (work e d) else 0

theorem computeM (d e : ℕ) : BMat d e = traceB d e (entryM d e) := by
  rw [traceB_spec]
  have he : entryM d e = edge d e := by
    funext a b
    simp only [entryM,work_eq,memo_correct,edge]
    split
    · rfl
    · rename_i h; exact (ways_balance _ h).symm
  rw [he]


def efficient (d e : ℕ) :=
  enum d e fun u => enum d e fun v =>
    let a := entryM d e u v
    if a = 0 then 0 else
      enum d e fun w =>
        let b := entryM d e v w
        if b = 0 then 0 else a * b * entryM d e w u

lemma efficient_ok (d e : ℕ) : BMat d e = efficient d e := by
  rw [computeM]
  unfold traceB efficient
  apply congrArg
  funext u
  apply congrArg
  funext v
  dsimp only
  split
  next h =>
    simp only [h,zero_mul]
    rw [enum_eq _ _ _ (by intro a b h; rfl)]
    simp [raw]
  next =>
    apply congrArg
    funext w
    split
    next h => simp [h]
    next => rfl

set_option maxHeartbeats 1000000 in
theorem v22 : BMat 2 2 = 546 := by
  rw [efficient_ok]
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem v42 : BMat 4 2 = 5229010 := by
  rw [efficient_ok]
  decide +kernel



set_option maxHeartbeats 9000000 in
theorem v62 : BMat 6 2 = 93518382120 := by
  rw [efficient_ok]
  decide +kernel



set_option maxHeartbeats 9000000 in
theorem v44 : BMat 4 4 = 19290400609661890 := by
  rw [efficient_ok]
  decide +kernel



end ATB

theorem OMA.solution : OMA.R_mo_468040_R2_H2_R1.H3 := by
  intro h2 h4 h6 h72 n hn hne hev
  exact ATFinite.C_ne_zero_of_values_ne72 h2 h4 h6 ATB.v22
    ATB.v42 ATB.v62
    ATB.v44 h72 n (by omega) hne hev

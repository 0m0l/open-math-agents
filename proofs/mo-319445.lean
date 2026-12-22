import OMAStatements.S_mo_319445

namespace Mo319445Proof

open OMA.S_mo_319445
open Classical

/-! ## Section 1: Basic Order Helpers on `UncountableRegular` -/

theorem lt_asymm (K : UncountableRegular) {a b : K.Idx} (h1 : K.lt a b) (h2 : K.lt b a) : False :=
  K.lt_irrefl a (K.lt_trans h1 h2)

theorem le_or_lt (K : UncountableRegular) (a b : K.Idx) : (K.lt a b ∨ a = b) ∨ K.lt b a := by
  rcases K.lt_trichotomous a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

noncomputable def maxIdx (K : UncountableRegular) (a b : K.Idx) : K.Idx :=
  if K.lt a b then b else a

theorem le_maxIdx_left (K : UncountableRegular) (a b : K.Idx) :
    K.lt a (maxIdx K a b) ∨ a = maxIdx K a b := by
  dsimp only [maxIdx]
  by_cases h : K.lt a b
  · rw [if_pos h]; exact Or.inl h
  · rw [if_neg h]; exact Or.inr rfl

theorem le_maxIdx_right (K : UncountableRegular) (a b : K.Idx) :
    K.lt b (maxIdx K a b) ∨ b = maxIdx K a b := by
  dsimp only [maxIdx]
  by_cases h : K.lt a b
  · rw [if_pos h]; exact Or.inr rfl
  · rw [if_neg h]
    rcases K.lt_trichotomous a b with h1 | h1 | h1
    · exact False.elim (h h1)
    · exact Or.inr h1.symm
    · exact Or.inl h1

theorem maxIdx_lt (K : UncountableRegular) {a b c : K.Idx} (ha : K.lt a c) (hb : K.lt b c) :
    K.lt (maxIdx K a b) c := by
  dsimp only [maxIdx]
  by_cases h : K.lt a b
  · rw [if_pos h]; exact hb
  · rw [if_neg h]; exact ha

theorem lt_of_le_of_lt (K : UncountableRegular) {a b c : K.Idx}
    (h1 : K.lt a b ∨ a = b) (h2 : K.lt b c) : K.lt a c := by
  rcases h1 with h1 | rfl
  · exact K.lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le (K : UncountableRegular) {a b c : K.Idx}
    (h1 : K.lt a b) (h2 : K.lt b c ∨ b = c) : K.lt a c := by
  rcases h2 with h2 | rfl
  · exact K.lt_trans h1 h2
  · exact h1

/-- Strict supremum of a strictly increasing `ω`-sequence is a limit ordinal. -/
theorem omega_sup_limit (K : UncountableRegular) (f : Nat → K.Idx)
    (hinc : ∀ n, K.lt (f n) (f (n + 1))) :
    ∃ lam, IsLimit K lam ∧ (∀ n, K.lt (f n) lam) ∧
      ∀ α, K.lt α lam → ∃ n, K.lt α (f n) := by
  rcases K.omega_bounded f with ⟨b, hb⟩
  rcases K.has_sup (fun x => ∃ n, f n = x) ⟨f 0, 0, rfl⟩ ⟨b, fun x ⟨n, hn⟩ => hn ▸ hb n⟩ with
    ⟨lam, hge, hmin⟩
  have hlt_all : ∀ n, K.lt (f n) lam := by
    intro n
    exact lt_of_lt_of_le K (hinc n) (hge (f (n + 1)) ⟨n + 1, rfl⟩)
  have hcof : ∀ α, K.lt α lam → ∃ n, K.lt α (f n) := by
    intro α hα
    exact Classical.byContradiction fun hno => by
      have hall : ∀ x, (∃ n, f n = x) → K.lt x α ∨ x = α := by
        rintro x ⟨n, rfl⟩
        rcases K.lt_trichotomous (f n) α with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hno ⟨n, h⟩)
      rcases hmin α hall with h | h
      · exact lt_asymm K hα h
      · subst h; exact K.lt_irrefl _ hα
  have hlim : IsLimit K lam := by
    refine ⟨?_, fun α hα => ?_⟩
    · rcases K.zero_le (f 0) with h | h
      · rw [← h]; exact hlt_all 0
      · exact K.lt_trans h (hlt_all 0)
    · rcases hcof α hα with ⟨n, hn⟩
      exact ⟨f n, hn, hlt_all n⟩
  exact ⟨lam, hlim, hlt_all, hcof⟩

/-! ## Section 2: Part 1 — Club Filter & Diagonal Intersection -/

theorem club_inter (K : UncountableRegular) (C₁ C₂ : K.Idx → Prop)
    (h1 : IsClub K C₁) (h2 : IsClub K C₂) :
    IsClub K (fun x => C₁ x ∧ C₂ x) := by
  constructor
  · intro α
    let seq : Nat → K.Idx := Nat.rec (Classical.choose (h1.1 α)) (fun n prev =>
      if n % 2 = 0 then Classical.choose (h2.1 prev)
      else Classical.choose (h1.1 prev))
    have hinc : ∀ n, K.lt (seq n) (seq (n + 1)) := by
      intro n
      dsimp only [seq]
      split
      · exact (Classical.choose_spec (h2.1 (seq n))).1
      · exact (Classical.choose_spec (h1.1 (seq n))).1
    have hC1 : ∀ k, C₁ (seq (2 * k)) := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (h1.1 α)).2
      | succ k' =>
        have heq : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        rw [heq]
        dsimp only [seq]
        have hodd : ¬ ((2 * k' + 1) % 2 = 0) := by omega
        rw [if_neg hodd]
        exact (Classical.choose_spec (h1.1 (seq (2 * k' + 1)))).2
    have hC2 : ∀ k, C₂ (seq (2 * k + 1)) := by
      intro k
      dsimp only [seq]
      have heven : (2 * k) % 2 = 0 := by omega
      rw [if_pos heven]
      exact (Classical.choose_spec (h2.1 (seq (2 * k)))).2
    rcases omega_sup_limit K seq hinc with ⟨lam, hlim, hlt_all, hcof⟩
    have hmono : ∀ m n, m ≤ n → K.lt (seq m) (seq n) ∨ seq m = seq n := by
      intro m n hmn
      induction hmn with
      | refl => exact Or.inr rfl
      | @step n' _ ih => exact Or.inl (lt_of_le_of_lt K ih (hinc n'))
    have hα : K.lt α lam := K.lt_trans (Classical.choose_spec (h1.1 α)).1 (hlt_all 0)
    refine ⟨lam, hα, h1.2 lam hlim ?_, h2.2 lam hlim ?_⟩
    · intro γ hγ
      rcases hcof γ hγ with ⟨n, hn⟩
      exact ⟨seq (2 * n), lt_of_lt_of_le K hn (hmono n (2 * n) (by omega)), hlt_all (2 * n), hC1 n⟩
    · intro γ hγ
      rcases hcof γ hγ with ⟨n, hn⟩
      exact ⟨seq (2 * n + 1), lt_of_lt_of_le K hn (hmono n (2 * n + 1) (by omega)), hlt_all (2 * n + 1), hC2 n⟩
  · intro lam hlim hsub
    refine ⟨h1.2 lam hlim fun α hα => ?_, h2.2 lam hlim fun α hα => ?_⟩
    · rcases hsub α hα with ⟨β, h1β, h2β, hC1, _⟩
      exact ⟨β, h1β, h2β, hC1⟩
    · rcases hsub α hα with ⟨β, h1β, h2β, _, hC2⟩
      exact ⟨β, h1β, h2β, hC2⟩

theorem club_diagInter (K : UncountableRegular) (A : K.Idx → K.Idx → Prop)
    (hA : ∀ α, IsClub K (A α)) :
    IsClub K (DiagInter K A) := by
  constructor
  · intro α
    -- For any δ, find b > δ such that ∀ γ < δ, ∃ β, δ < β < b ∧ A γ β
    have hstep : ∀ δ, ∃ b, K.lt δ b ∧ ∀ γ, K.lt γ δ → ∃ β, K.lt δ β ∧ K.lt β b ∧ A γ β := by
      intro δ
      let g : K.Idx → K.Idx := fun γ => Classical.choose ((hA γ).1 δ)
      rcases K.regular δ g with ⟨b1, hb1⟩
      rcases K.no_max (maxIdx K δ b1) with ⟨b, hb⟩
      refine ⟨b, lt_of_le_of_lt K (le_maxIdx_left K δ b1) hb, fun γ hγ => ?_⟩
      refine ⟨g γ, (Classical.choose_spec ((hA γ).1 δ)).1, ?_, (Classical.choose_spec ((hA γ).1 δ)).2⟩
      exact K.lt_trans (hb1 γ hγ) (lt_of_le_of_lt K (le_maxIdx_right K δ b1) hb)
    let seq : Nat → K.Idx := Nat.rec (Classical.choose (K.no_max α)) (fun _ prev => Classical.choose (hstep prev))
    have hinc : ∀ n, K.lt (seq n) (seq (n + 1)) := fun n =>
      (Classical.choose_spec (hstep (seq n))).1
    rcases omega_sup_limit K seq hinc with ⟨lam, hlim, hlt_all, hcof⟩
    have hα : K.lt α lam := K.lt_trans (Classical.choose_spec (K.no_max α)) (hlt_all 0)
    refine ⟨lam, hα, fun γ hγ => ?_⟩
    apply (hA γ).2 lam hlim
    intro δ hδ
    rcases hcof (maxIdx K γ δ) (maxIdx_lt K hγ hδ) with ⟨n, hn⟩
    have hγn : K.lt γ (seq n) := lt_of_le_of_lt K (le_maxIdx_left K γ δ) hn
    have hδn : K.lt δ (seq n) := lt_of_le_of_lt K (le_maxIdx_right K γ δ) hn
    rcases (Classical.choose_spec (hstep (seq n))).2 γ hγn with ⟨β, hβ1, hβ2, hAβ⟩
    exact ⟨β, K.lt_trans hδn hβ1, K.lt_trans hβ2 (hlt_all (n + 1)), hAβ⟩
  · intro lam hlim hsub α hα
    apply (hA α).2 lam hlim
    intro γ hγ
    have hmax_lt : K.lt (maxIdx K α γ) lam := by
      dsimp only [maxIdx]
      split
      · exact hγ
      · exact hα
    rcases hsub (maxIdx K α γ) hmax_lt with ⟨β, hβ1, hβ2, hdiag⟩
    exact ⟨β, lt_of_le_of_lt K (le_maxIdx_right K α γ) hβ1, hβ2,
      hdiag α (lt_of_le_of_lt K (le_maxIdx_left K α γ) hβ1)⟩

/-! ## Section 3: First-Order Formula Combinators & $\Pi^1_1$ Reflection (Parts 2, 3, 5) -/

def foNot (φ : FOFormula) : FOFormula := .imp φ .bot
def foAnd (φ ψ : FOFormula) : FOFormula := foNot (.imp φ (foNot ψ))
def foEx (i : Nat) (φ : FOFormula) : FOFormula := foNot (.all i (foNot φ))

theorem evalFO_and (K : UncountableRegular) (U1 : K.Idx → Prop) (U2 R : K.Idx → K.Idx → Prop)
    (φ ψ : FOFormula) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R (foAnd φ ψ) env ↔ (EvalFO K U1 U2 R φ env ∧ EvalFO K U1 U2 R ψ env) := by
  dsimp only [foAnd, foNot, EvalFO]
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun h1 => h (fun a _ => h1 a),
           Classical.byContradiction fun h2 => h (fun _ b => h2 b)⟩
  · intro ⟨h1, h2⟩ hn; exact hn h1 h2

theorem evalFOIn_and (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (φ ψ : FOFormula) (env : Nat → K.Idx) :
    EvalFOIn K lam U1 U2 R (foAnd φ ψ) env ↔
    (EvalFOIn K lam U1 U2 R φ env ∧ EvalFOIn K lam U1 U2 R ψ env) := by
  dsimp only [foAnd, foNot, EvalFOIn]
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun h1 => h (fun a _ => h1 a),
           Classical.byContradiction fun h2 => h (fun _ b => h2 b)⟩
  · intro ⟨h1, h2⟩ hn; exact hn h1 h2

theorem evalFO_ex (K : UncountableRegular) (U1 : K.Idx → Prop) (U2 R : K.Idx → K.Idx → Prop)
    (i : Nat) (φ : FOFormula) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R (foEx i φ) env ↔ ∃ x : K.Idx, EvalFO K U1 U2 R φ (envUpdate env i x) := by
  dsimp only [foEx, foNot, EvalFO]
  constructor
  · intro h; exact Classical.byContradiction fun hall => h (fun x hx => hall ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ hall; exact hall x hx

theorem evalFOIn_ex (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (i : Nat) (φ : FOFormula) (env : Nat → K.Idx) :
    EvalFOIn K lam U1 U2 R (foEx i φ) env ↔
    ∃ x : K.Idx, K.lt x lam ∧ EvalFOIn K lam U1 U2 R φ (envUpdate env i x) := by
  dsimp only [foEx, foNot, EvalFOIn]
  constructor
  · intro h; exact Classical.byContradiction fun hall => h (fun x hxl hx => hall ⟨x, hxl, hx⟩)
  · rintro ⟨x, hxl, hx⟩ hall; exact hall x hxl hx

/-- `U₁` is unbounded: `∀ x0, ∃ x1, x0 < x1 ∧ U₁ x1`. -/
def phiU1Unb : FOFormula :=
  .all 0 (foEx 1 (foAnd (.lt 0 1) (.u1 1)))

/-- Regularity as a $\Pi^1_1$ body in `R`:
    `∀ x0, (∀ x1, x1 < x0 → ∃ x2, R x1 x2 ∧ ∀ x3, R x1 x3 → x3 = x2) → ∃ x4, ∀ x1, x1 < x0 → ∀ x2, R x1 x2 → x2 < x4`. -/
def phiReg : FOFormula :=
  .all 0 (.imp
    (.all 1 (.imp (.lt 1 0) (foEx 2 (foAnd (.r2 1 2) (.all 3 (.imp (.r2 1 3) (.eq 3 2)))))))
    (foEx 4 (.all 1 (.imp (.lt 1 0) (.all 2 (.imp (.r2 1 2) (.lt 2 4)))))))

/-- `x0` is a limit ordinal: `(∃ x1, x1 < x0) ∧ ∀ x1, x1 < x0 → ∃ x2, x1 < x2 ∧ x2 < x0`. -/
def phiIsLim (v : Nat) (a b : Nat) : FOFormula :=
  foAnd (foEx a (.lt a v)) (.all a (.imp (.lt a v) (foEx b (foAnd (.lt a b) (.lt b v)))))

/-- `{ x | R x x }` is a club:
    `(∀ x1, ∃ x2, x1 < x2 ∧ R x2 x2) ∧ ∀ x1, IsLim(x1) → (∀ x2 < x1, ∃ x3, x2 < x3 ∧ x3 < x1 ∧ R x3 x3) → R x1 x1`. -/
def phiRClub : FOFormula :=
  foAnd
    (.all 1 (foEx 2 (foAnd (.lt 1 2) (.r2 2 2))))
    (.all 1 (.imp (phiIsLim 1 2 3)
      (.imp (.all 2 (.imp (.lt 2 1) (foEx 3 (foAnd (.lt 2 3) (foAnd (.lt 3 1) (.r2 3 3))))))
        (.r2 1 1))))

/-- `∀ x0, phiRClub → ∃ x1, R x1 x1 ∧ U₂ x0 x1`. -/
def phiU2Stat : FOFormula :=
  .all 0 (.imp phiRClub (foEx 1 (foAnd (.r2 1 1) (.u2 0 1))))

/-- Combined $\Pi^1_1$ reflection formula: `phiU1Unb ∧ phiReg ∧ phiU2Stat`. -/
def phiReflect : FOFormula :=
  foAnd phiU1Unb (foAnd phiReg phiU2Stat)

theorem evalFO_phiReflect (K : UncountableRegular) (C : K.Idx → Prop) (A : K.Idx → K.Idx → Prop)
    (hC : IsUnbounded K C) (hA : ∀ α, IsStationary K (A α)) (R : K.Idx → K.Idx → Prop) :
    EvalFO K C A R phiReflect (fun _ => K.zero) := by
  rw [phiReflect, evalFO_and, evalFO_and]
  refine ⟨?_, ?_, ?_⟩
  · -- phiU1Unb
    intro x0
    rw [evalFO_ex]
    rcases hC x0 with ⟨x1, hx1, hCx1⟩
    exact ⟨x1, (evalFO_and K C A R _ _ _).mpr ⟨hx1, hCx1⟩⟩
  · -- phiReg
    intro δ hfun
    let f : K.Idx → K.Idx := fun γ =>
      if h : K.lt γ δ then
        Classical.choose ((evalFO_ex K C A R 2 _ _).mp (hfun γ h))
      else K.zero
    rcases K.regular δ f with ⟨b, hb⟩
    rw [evalFO_ex]
    refine ⟨b, fun γ hγ y hRy => ?_⟩
    have hγ' : K.lt γ δ := hγ
    have hspec := (evalFO_and K C A R _ _ _).mp
      (Classical.choose_spec ((evalFO_ex K C A R 2 _ _).mp (hfun γ hγ')))
    have hy : y = f γ := by
      dsimp only [f]; rw [dif_pos hγ']
      exact hspec.2 y hRy
    rw [hy]
    exact hb γ hγ'
  · -- phiU2Stat
    intro α hclub
    rw [phiRClub, evalFO_and] at hclub
    have hRclub : IsClub K (fun x => R x x) := by
      constructor
      · intro x1
        rcases (evalFO_ex K C A R 2 _ _).mp (hclub.1 x1) with ⟨x2, hx2⟩
        exact ⟨x2, (evalFO_and K C A R _ _ _).mp hx2⟩
      · intro lam hlim hsub
        apply hclub.2 lam
        · rw [phiIsLim, evalFO_and]
          refine ⟨(evalFO_ex K C A R 2 _ _).mpr ⟨K.zero, hlim.1⟩, fun a ha => ?_⟩
          rcases hlim.2 a ha with ⟨b, h1, h2⟩
          exact (evalFO_ex K C A R 3 _ _).mpr ⟨b, (evalFO_and K C A R _ _ _).mpr ⟨h1, h2⟩⟩
        · intro a ha
          rcases hsub a ha with ⟨b, h1, h2, hR⟩
          exact (evalFO_ex K C A R 3 _ _).mpr
            ⟨b, (evalFO_and K C A R _ _ _).mpr ⟨h1, (evalFO_and K C A R _ _ _).mpr ⟨h2, hR⟩⟩⟩
    rcases hA α (fun x => R x x) hRclub with ⟨x1, hRx1, hAx1⟩
    exact (evalFO_ex K C A R 1 _ _).mpr ⟨x1, (evalFO_and K C A R _ _ _).mpr ⟨hRx1, hAx1⟩⟩

theorem evalFOIn_phiReflect_elim (K : UncountableRegular) (lam : K.Idx)
    (hlam0 : K.lt K.zero lam) (C : K.Idx → Prop) (A : K.Idx → K.Idx → Prop)
    (hC_closed : IsClosed K C)
    (hrefl : ∀ R : K.Idx → K.Idx → Prop, EvalFOIn K lam C A R phiReflect (fun _ => K.zero)) :
    C lam ∧ IsReg K lam ∧ ∀ α, K.lt α lam → IsStationaryIn K lam (A α) := by
  have h1 := hrefl (fun _ _ => False)
  rw [phiReflect, evalFOIn_and, evalFOIn_and] at h1
  have hC_unb : ∀ x0, K.lt x0 lam → ∃ x1, K.lt x0 x1 ∧ K.lt x1 lam ∧ C x1 := by
    intro x0 hx0
    rcases (evalFOIn_ex K lam C A _ 1 _ _).mp (h1.1 x0 hx0) with ⟨x1, hx1, hpair⟩
    rcases (evalFOIn_and K lam C A _ _ _ _).mp hpair with ⟨h01, hCx1⟩
    exact ⟨x1, h01, hx1, hCx1⟩
  have hlim : IsLimit K lam :=
    ⟨hlam0, fun α hα => by rcases hC_unb α hα with ⟨β, h1, h2, _⟩; exact ⟨β, h1, h2⟩⟩
  have hClam : C lam := hC_closed lam hlim hC_unb
  have hreg : IsReg K lam := by
    refine ⟨hlim, fun δ hδ f hf => ?_⟩
    let R : K.Idx → K.Idx → Prop := fun γ y => y = f γ
    have h2 := hrefl R
    rw [phiReflect, evalFOIn_and, evalFOIn_and] at h2
    have hfun : EvalFOIn K lam C A R
        (.all 1 (.imp (.lt 1 0) (foEx 2 (foAnd (.r2 1 2) (.all 3 (.imp (.r2 1 3) (.eq 3 2)))))))
        (envUpdate (fun _ => K.zero) 0 δ) := by
      intro γ _ hγδ
      apply (evalFOIn_ex K lam C A R 2 _ _).mpr
      refine ⟨f γ, hf γ hγδ, (evalFOIn_and K lam C A R _ _ _).mpr ⟨rfl, fun y _ hy => hy⟩⟩
    rcases (evalFOIn_ex K lam C A R 4 _ _).mp (h2.2.1 δ hδ hfun) with ⟨b, hblam, hbound⟩
    exact ⟨b, hblam, fun γ hγδ => hbound γ (K.lt_trans hγδ hδ) hγδ (f γ) (hf γ hγδ) rfl⟩
  have hstat : ∀ α, K.lt α lam → IsStationaryIn K lam (A α) := by
    intro α hα D hD
    let R : K.Idx → K.Idx → Prop := fun x _ => D x
    have h3 := hrefl R
    rw [phiReflect, evalFOIn_and, evalFOIn_and] at h3
    have hRclub : EvalFOIn K lam C A R phiRClub (envUpdate (fun _ => K.zero) 0 α) := by
      rw [phiRClub, evalFOIn_and]
      refine ⟨fun x1 hx1 => ?_, fun μ hμ hlimμ hsubμ => ?_⟩
      · rcases hD.1 x1 hx1 with ⟨x2, h12, h2lam, hDx2⟩
        exact (evalFOIn_ex K lam C A R 2 _ _).mpr
          ⟨x2, h2lam, (evalFOIn_and K lam C A R _ _ _).mpr ⟨h12, hDx2⟩⟩
      · rw [phiIsLim, evalFOIn_and] at hlimμ
        have hμlim : IsLimit K μ := by
          refine ⟨?_, fun a ha => ?_⟩
          · rcases (evalFOIn_ex K lam C A R 2 _ _).mp hlimμ.1 with ⟨z, _, hz⟩
            rcases K.zero_le z with rfl | h0z
            · exact hz
            · exact K.lt_trans h0z hz
          · rcases (evalFOIn_ex K lam C A R 3 _ _).mp (hlimμ.2 a (K.lt_trans ha hμ) ha) with ⟨b, _, hpair⟩
            exact ⟨b, (evalFOIn_and K lam C A R _ _ _).mp hpair⟩
        apply hD.2 μ hμ hμlim
        intro a ha
        rcases (evalFOIn_ex K lam C A R 3 _ _).mp (hsubμ a (K.lt_trans ha hμ) ha) with ⟨b, _, hpair⟩
        rcases (evalFOIn_and K lam C A R _ _ _).mp hpair with ⟨hab, hpair2⟩
        rcases (evalFOIn_and K lam C A R _ _ _).mp hpair2 with ⟨hbμ, hDb⟩
        exact ⟨b, hab, hbμ, hDb⟩
    rcases (evalFOIn_ex K lam C A R 1 _ _).mp (h3.2.2 α hα hRclub) with ⟨x1, hx1lam, hpair⟩
    rcases (evalFOIn_and K lam C A R _ _ _).mp hpair with ⟨hDx1, hAx1⟩
    exact ⟨x1, hx1lam, hDx1, hAx1⟩
  exact ⟨hClam, hreg, hstat⟩

/-- No maximum element: `∀ x0, ∃ x1, x0 < x1`. -/
def phiNoMax : FOFormula :=
  .all 0 (foEx 1 (.lt 0 1))

/-- Same reflection formula for a single stationary set `S` (no `α` parameter needed!). -/
def phiSStat : FOFormula :=
  .imp phiRClub (foEx 1 (foAnd (.r2 1 1) (.u1 1)))

def phiReflectSingle : FOFormula :=
  foAnd phiNoMax (foAnd phiReg phiSStat)

theorem evalFOIn_phiReflectSingle (K : UncountableRegular) (lam : K.Idx)
    (hreg : IsReg K lam) (S : K.Idx → Prop) (hS : IsStationaryIn K lam S)
    (R : K.Idx → K.Idx → Prop) :
    EvalFOIn K lam S (fun _ _ => False) R phiReflectSingle (fun _ => K.zero) := by
  rw [phiReflectSingle, evalFOIn_and, evalFOIn_and]
  refine ⟨?_, ?_, ?_⟩
  · -- phiNoMax on lam
    intro α hα
    rcases hreg.1.2 α hα with ⟨β, hαβ, hβlam⟩
    exact (evalFOIn_ex K lam S _ R 1 _ _).mpr ⟨β, hβlam, hαβ⟩
  · -- phiReg on lam
    intro δ hδ hfun
    let f : K.Idx → K.Idx := fun γ =>
      if h : K.lt γ δ then
        Classical.choose ((evalFOIn_ex K lam S _ R 2 _ _).mp (hfun γ (K.lt_trans h hδ) h))
      else K.zero
    have hf : ∀ γ, K.lt γ δ → K.lt (f γ) lam := fun γ hγ => by
      dsimp only [f]; rw [dif_pos hγ]
      exact (Classical.choose_spec ((evalFOIn_ex K lam S _ R 2 _ _).mp (hfun γ (K.lt_trans hγ hδ) hγ))).1
    rcases hreg.2 δ hδ f hf with ⟨b, hblam, hb⟩
    apply (evalFOIn_ex K lam S _ R 4 _ _).mpr
    refine ⟨b, hblam, fun γ _ hγδ y hylam hRy => ?_⟩
    have hγδ' : K.lt γ δ := hγδ
    have hspec := (evalFOIn_and K lam S _ R _ _ _).mp
      (Classical.choose_spec ((evalFOIn_ex K lam S _ R 2 _ _).mp (hfun γ (K.lt_trans hγδ' hδ) hγδ'))).2
    have hy : y = f γ := by
      dsimp only [f]; rw [dif_pos hγδ']
      exact hspec.2 y hylam hRy
    rw [hy]; exact hb γ hγδ'
  · -- phiSStat on lam
    intro hclub
    rw [phiRClub, evalFOIn_and] at hclub
    have hRclub : IsClubIn K lam (fun x => R x x) := by
      constructor
      · intro x1 hx1
        rcases (evalFOIn_ex K lam S _ R 2 _ _).mp (hclub.1 x1 hx1) with ⟨x2, hx2lam, hpair⟩
        rcases (evalFOIn_and K lam S _ R _ _ _).mp hpair with ⟨h12, hRx2⟩
        exact ⟨x2, h12, hx2lam, hRx2⟩
      · intro μ hμ hlimμ hsubμ
        apply hclub.2 μ hμ
        · rw [phiIsLim, evalFOIn_and]
          refine ⟨(evalFOIn_ex K lam S _ R 2 _ _).mpr ⟨K.zero, hreg.1.1, hlimμ.1⟩, fun a _ ha => ?_⟩
          rcases hlimμ.2 a ha with ⟨b, h1, h2⟩
          exact (evalFOIn_ex K lam S _ R 3 _ _).mpr
            ⟨b, K.lt_trans h2 hμ, (evalFOIn_and K lam S _ R _ _ _).mpr ⟨h1, h2⟩⟩
        · intro a _ ha
          rcases hsubμ a ha with ⟨b, h1, h2, hRb⟩
          exact (evalFOIn_ex K lam S _ R 3 _ _).mpr
            ⟨b, K.lt_trans h2 hμ, (evalFOIn_and K lam S _ R _ _ _).mpr
              ⟨h1, (evalFOIn_and K lam S _ R _ _ _).mpr ⟨h2, hRb⟩⟩⟩
    rcases hS (fun x => R x x) hRclub with ⟨x1, hx1lam, hRx1, hSx1⟩
    exact (evalFOIn_ex K lam S _ R 1 _ _).mpr
      ⟨x1, hx1lam, (evalFOIn_and K lam S _ R _ _ _).mpr ⟨hRx1, hSx1⟩⟩

theorem evalFOIn_phiReflectSingle_elim (K : UncountableRegular) (μ : K.Idx)
    (hμ0 : K.lt K.zero μ) (S : K.Idx → Prop)
    (hrefl : ∀ R : K.Idx → K.Idx → Prop, EvalFOIn K μ S (fun _ _ => False) R phiReflectSingle (fun _ => K.zero)) :
    mahloOp K S μ := by
  have h1 := hrefl (fun _ _ => False)
  rw [phiReflectSingle, evalFOIn_and, evalFOIn_and] at h1
  have hlim : IsLimit K μ := by
    refine ⟨hμ0, fun α hα => ?_⟩
    rcases (evalFOIn_ex K μ S _ _ 1 _ _).mp (h1.1 α hα) with ⟨β, hβμ, hαβ⟩
    exact ⟨β, hαβ, hβμ⟩
  have hreg : IsReg K μ := by
    refine ⟨hlim, fun δ hδ f hf => ?_⟩
    let R : K.Idx → K.Idx → Prop := fun γ y => y = f γ
    have h2 := hrefl R
    rw [phiReflectSingle, evalFOIn_and, evalFOIn_and] at h2
    have hfun : EvalFOIn K μ S (fun _ _ => False) R
        (.all 1 (.imp (.lt 1 0) (foEx 2 (foAnd (.r2 1 2) (.all 3 (.imp (.r2 1 3) (.eq 3 2)))))))
        (envUpdate (fun _ => K.zero) 0 δ) := by
      intro γ _ hγδ
      apply (evalFOIn_ex K μ S _ R 2 _ _).mpr
      refine ⟨f γ, hf γ hγδ, (evalFOIn_and K μ S _ R _ _ _).mpr ⟨rfl, fun y _ hy => hy⟩⟩
    rcases (evalFOIn_ex K μ S _ R 4 _ _).mp (h2.2.1 δ hδ hfun) with ⟨b, hbμ, hbound⟩
    exact ⟨b, hbμ, fun γ hγδ => hbound γ (K.lt_trans hγδ hδ) hγδ (f γ) (hf γ hγδ) rfl⟩
  have hstat : IsStationaryIn K μ S := by
    intro D hD
    let R : K.Idx → K.Idx → Prop := fun x _ => D x
    have h3 := hrefl R
    rw [phiReflectSingle, evalFOIn_and, evalFOIn_and] at h3
    have hRclub : EvalFOIn K μ S (fun _ _ => False) R phiRClub (fun _ => K.zero) := by
      rw [phiRClub, evalFOIn_and]
      refine ⟨fun x1 hx1 => ?_, fun ν hν hlimν hsubν => ?_⟩
      · rcases hD.1 x1 hx1 with ⟨x2, h12, h2μ, hDx2⟩
        exact (evalFOIn_ex K μ S _ R 2 _ _).mpr
          ⟨x2, h2μ, (evalFOIn_and K μ S _ R _ _ _).mpr ⟨h12, hDx2⟩⟩
      · rw [phiIsLim, evalFOIn_and] at hlimν
        have hνlim : IsLimit K ν := by
          refine ⟨?_, fun a ha => ?_⟩
          · rcases (evalFOIn_ex K μ S _ R 2 _ _).mp hlimν.1 with ⟨z, _, hz⟩
            rcases K.zero_le z with rfl | h0z
            · exact hz
            · exact K.lt_trans h0z hz
          · rcases (evalFOIn_ex K μ S _ R 3 _ _).mp (hlimν.2 a (K.lt_trans ha hν) ha) with ⟨b, _, hpair⟩
            exact ⟨b, (evalFOIn_and K μ S _ R _ _ _).mp hpair⟩
        apply hD.2 ν hν hνlim
        intro a ha
        rcases (evalFOIn_ex K μ S _ R 3 _ _).mp (hsubν a (K.lt_trans ha hν) ha) with ⟨b, _, hpair⟩
        rcases (evalFOIn_and K μ S _ R _ _ _).mp hpair with ⟨hab, hpair2⟩
        rcases (evalFOIn_and K μ S _ R _ _ _).mp hpair2 with ⟨hbν, hDb⟩
        exact ⟨b, hab, hbν, hDb⟩
    rcases (evalFOIn_ex K μ S _ R 1 _ _).mp (h3.2.2 hRclub) with ⟨x1, hx1μ, hpair⟩
    rcases (evalFOIn_and K μ S _ R _ _ _).mp hpair with ⟨hDx1, hSx1⟩
    exact ⟨x1, hx1μ, hDx1, hSx1⟩
  exact ⟨hreg, hstat⟩

/-! ## Section 4: Parts 2, 3, 4, 5 -/

theorem part3_diag (K : UncountableRegular) (hPi : IsPi11Indescribable K)
    (A : K.Idx → K.Idx → Prop) (hA : ∀ α, IsStationary K (A α)) :
    IsStationary K (DiagInter K (fun α => mahloOp K (A α))) := by
  intro C hC
  rcases hPi phiReflect C A (evalFO_phiReflect K C A hC.1 hA) with ⟨lam, hlam0, hrefl⟩
  rcases evalFOIn_phiReflect_elim K lam hlam0 C A hC.2 hrefl with ⟨hClam, hreg, hstat⟩
  exact ⟨lam, hClam, fun α hα => ⟨hreg, hstat α hα⟩⟩

theorem part2_mahloOp (K : UncountableRegular) (hPi : IsPi11Indescribable K)
    (S : K.Idx → Prop) (hS : IsStationary K S) :
    IsStationary K (mahloOp K S) := by
  intro C hC
  rcases hPi phiReflect C (fun _ => S) (evalFO_phiReflect K C (fun _ => S) hC.1 (fun _ => hS)) with
    ⟨lam, hlam0, hrefl⟩
  rcases evalFOIn_phiReflect_elim K lam hlam0 C (fun _ => S) hC.2 hrefl with ⟨hClam, hreg, hstat⟩
  exact ⟨lam, hClam, hreg, hstat K.zero hlam0⟩

theorem part2_reg (K : UncountableRegular) (hPi : IsPi11Indescribable K) :
    IsStationary K (IsReg K) := by
  have htrue : IsStationary K (fun _ => True) := fun C hC => by
    rcases hC.1 K.zero with ⟨β, _, hCβ⟩
    exact ⟨β, hCβ, trivial⟩
  intro C hC
  rcases part2_mahloOp K hPi (fun _ => True) htrue C hC with ⟨lam, hClam, hreg, _⟩
  exact ⟨lam, hClam, hreg⟩

theorem part3_iter (K : UncountableRegular) (hPi : IsPi11Indescribable K) (n : Nat) :
    IsStationary K (mahloIter K n (IsReg K)) := by
  induction n with
  | zero => exact part2_reg K hPi
  | succ n' ih => exact part2_mahloOp K hPi _ ih

theorem part4_tower (K : UncountableRegular) (F : (K.Idx → Prop) → Prop)
    (hF : IsGreatlyMahloFilter K F) (O : OrdIndex) (M : O.A → K.Idx → Prop)
    (hM : IsMahloTower K O M) (a : O.A) :
    F (M a) ∧ IsStationary K (M a) := by
  have hFM : ∀ x : O.A, F (M x) := fun x =>
    O.wf.induction x fun a ih => by
      rcases hM a with hreg | ⟨b, hba, hsub⟩ | ⟨f, hf, hsub⟩
      · exact hF.upward _ _ hF.reg_mem hreg
      · exact hF.upward _ _ (hF.mahlo_mem _ (ih b hba)) hsub
      · exact hF.upward _ _ (hF.diagInter_mem _ (fun ξ => ih (f ξ) (hf ξ))) hsub
  refine ⟨hFM a, fun C hC => ?_⟩
  exact hF.nonempty _ (hF.inter_mem C (M a) (hF.club_mem C hC) (hFM a))

theorem part5_sep (K : UncountableRegular) (hPi : IsPi11Indescribable K) (n : Nat) :
    ∃ lam0 : K.Idx,
      mahloIter K (n + 1) (IsReg K) lam0 ∧ ¬ IsPi11IndescribableIn K lam0 := by
  let P := mahloIter K (n + 1) (IsReg K)
  have hne : ∃ x, P x := by
    have hclub : IsClub K (fun _ => True) :=
      ⟨fun α => by rcases K.no_max α with ⟨β, hβ⟩; exact ⟨β, hβ, trivial⟩, fun _ _ _ => trivial⟩
    rcases part3_iter K hPi (n + 1) _ hclub with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  -- Pick the least lam0 with P lam0 using K.wf
  have hmin : ∃ lam0, P lam0 ∧ ∀ μ, K.lt μ lam0 → ¬ P μ := by
    rcases hne with ⟨x, hx⟩
    revert hx
    refine K.wf.induction (C := fun y => P y → ∃ lam0, P lam0 ∧ ∀ μ, K.lt μ lam0 → ¬ P μ) x fun y ih => ?_
    intro hy
    by_cases hlt : ∃ μ, K.lt μ y ∧ P μ
    · rcases hlt with ⟨μ, hμy, hPμ⟩
      exact ih μ hμy hPμ
    · exact ⟨y, hy, fun μ hμy hPμ => hlt ⟨μ, hμy, hPμ⟩⟩
  rcases hmin with ⟨lam0, hPlam0, hleast⟩
  refine ⟨lam0, hPlam0, fun hInd => ?_⟩
  rcases hInd phiReflectSingle (mahloIter K n (IsReg K)) (fun _ _ => False)
    (evalFOIn_phiReflectSingle K lam0 hPlam0.1 _ hPlam0.2) with ⟨μ, hμ0, hμlam, hrefl⟩
  exact hleast μ hμlam (evalFOIn_phiReflectSingle_elim K μ hμ0 _ hrefl)

/-! ## Section 5: Part 6 — Constructive Non-Vacuity (`Nonempty UncountableRegular` via `ω₁`) -/

/-- A countable well-order on a subset of `Nat`. -/
structure CWO where
  dom : Nat → Prop
  lt : Nat → Nat → Prop
  lt_dom_left : ∀ {a b}, lt a b → dom a
  lt_dom_right : ∀ {a b}, lt a b → dom b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trich : ∀ {a b}, dom a → dom b → lt a b ∨ a = b ∨ lt b a
  wf : WellFounded lt

/-- Order isomorphism between two countable well-orders. -/
def CWOIso (A B : CWO) : Prop :=
  ∃ (f : Nat → Nat) (g : Nat → Nat),
    (∀ a, A.dom a → B.dom (f a)) ∧
    (∀ b, B.dom b → A.dom (g b)) ∧
    (∀ a, A.dom a → g (f a) = a) ∧
    (∀ b, B.dom b → f (g b) = b) ∧
    (∀ a₁ a₂, A.dom a₁ → A.dom a₂ → (A.lt a₁ a₂ ↔ B.lt (f a₁) (f a₂)))

/-- Initial segment of `B` strictly below `b`. -/
def CWO.seg (B : CWO) (b : Nat) : CWO where
  dom := fun x => B.lt x b
  lt := fun x y => B.lt x b ∧ B.lt y b ∧ B.lt x y
  lt_dom_left := fun h => h.1
  lt_dom_right := fun h => h.2.1
  lt_irrefl := fun a h => B.lt_irrefl a h.2.2
  lt_trans := fun h1 h2 => ⟨h1.1, h2.2.1, B.lt_trans h1.2.2 h2.2.2⟩
  lt_trich := fun {x y} hx hy => by
    rcases B.lt_trich (B.lt_dom_left hx) (B.lt_dom_left hy) with h | h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  wf := Subrelation.wf (fun h => h.2.2) B.wf

/-- Strict order on `CWO`: `A < B` iff `A` is isomorphic to a proper initial segment of `B`. -/
def CWOLt (A B : CWO) : Prop :=
  ∃ b, B.dom b ∧ CWOIso A (B.seg b)

theorem cwoIso_refl (A : CWO) : CWOIso A A :=
  ⟨id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩

theorem cwoIso_symm {A B : CWO} (h : CWOIso A B) : CWOIso B A := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hlt⟩
  refine ⟨g, f, hg, hf, hfg, hgf, fun b₁ b₂ hb₁ hb₂ => ?_⟩
  have h1 := hlt (g b₁) (g b₂) (hg b₁ hb₁) (hg b₂ hb₂)
  rw [hfg b₁ hb₁, hfg b₂ hb₂] at h1
  exact h1.symm

theorem cwoIso_trans {A B C : CWO} (h1 : CWOIso A B) (h2 : CWOIso B C) : CWOIso A C := by
  rcases h1 with ⟨f1, g1, hf1, hg1, hgf1, hfg1, hlt1⟩
  rcases h2 with ⟨f2, g2, hf2, hg2, hgf2, hfg2, hlt2⟩
  refine ⟨fun a => f2 (f1 a), fun c => g1 (g2 c),
    fun a ha => hf2 _ (hf1 a ha), fun c hc => hg1 _ (hg2 c hc),
    fun a ha => by dsimp only; rw [hgf2 _ (hf1 a ha), hgf1 a ha],
    fun c hc => by dsimp only; rw [hfg1 _ (hg2 c hc), hfg2 c hc],
    fun a₁ a₂ ha₁ ha₂ => (hlt1 a₁ a₂ ha₁ ha₂).trans (hlt2 _ _ (hf1 a₁ ha₁) (hf1 a₂ ha₂))⟩

/-- No order-preserving map from `A` into `A` can decrease any element. -/
theorem cwo_mono_ge (A : CWO) (f : Nat → Nat)
    (hf : ∀ a, A.dom a → A.dom (f a))
    (hmono : ∀ a₁ a₂, A.dom a₁ → A.dom a₂ → A.lt a₁ a₂ → A.lt (f a₁) (f a₂)) :
    ∀ a, A.dom a → ¬ A.lt (f a) a := by
  intro a
  refine A.wf.induction (C := fun x => A.dom x → ¬ A.lt (f x) x) a fun x ih => ?_
  intro hx hlt
  have hfx : A.dom (f x) := hf x hx
  exact ih (f x) hlt hfx (hmono (f x) x hfx hx hlt)

theorem cwoLt_irrefl (A : CWO) : ¬ CWOLt A A := by
  rintro ⟨b, hb, f, g, hf, _, _, _, hlt⟩
  have hfb : A.lt (f b) b := hf b hb
  exact cwo_mono_ge A f (fun a ha => A.lt_dom_left (hf a ha))
    (fun a₁ a₂ ha₁ ha₂ h12 => ((hlt a₁ a₂ ha₁ ha₂).mp h12).2.2) b hb hfb

theorem cwoIso_seg {A B : CWO} (h : CWOIso A B) (a : Nat) (ha : A.dom a) :
    ∃ b, B.dom b ∧ CWOIso (A.seg a) (B.seg b) := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hlt⟩
  refine ⟨f a, hf a ha, f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact (hlt x a (A.lt_dom_left hx) ha).mp hx
  · intro y hy
    have hgy := hg y (B.lt_dom_left hy)
    have h1 := (hlt (g y) a hgy ha).mpr (by rw [hfg y (B.lt_dom_left hy)]; exact hy)
    exact h1
  · intro x hx; exact hgf x (A.lt_dom_left hx)
  · intro y hy; exact hfg y (B.lt_dom_left hy)
  · intro x₁ x₂ hx₁ hx₂
    dsimp only [CWO.seg]
    have h1 := hlt x₁ x₂ (A.lt_dom_left hx₁) (A.lt_dom_left hx₂)
    exact ⟨fun h => ⟨(hlt x₁ a (A.lt_dom_left hx₁) ha).mp hx₁,
                     (hlt x₂ a (A.lt_dom_left hx₂) ha).mp hx₂, h1.mp h.2.2⟩,
           fun h => ⟨hx₁, hx₂, h1.mpr h.2.2⟩⟩

theorem cwoLt_trans {A B C : CWO} (h1 : CWOLt A B) (h2 : CWOLt B C) : CWOLt A C := by
  rcases h1 with ⟨b, hb, hAB⟩
  rcases h2 with ⟨c, hc, hBC⟩
  rcases cwoIso_seg hBC b hb with ⟨c', hc', hseg⟩
  have hseg_eq : CWOIso ((C.seg c).seg c') (C.seg c') := by
    refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨C.lt_trans hx hc', hc', hx⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
    dsimp only [CWO.seg]
    exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
           fun h => ⟨hx₁, hx₂, C.lt_trans hx₁.2.2 hc', C.lt_trans hx₂.2.2 hc', h.2.2⟩⟩
  exact ⟨c', C.lt_dom_left hc', cwoIso_trans hAB (cwoIso_trans hseg hseg_eq)⟩

/-- Comparability of countable well-orders: `CWOLt A B ∨ CWOIso A B ∨ CWOLt B A`. -/
theorem cwo_trich (A B : CWO) : CWOLt A B ∨ CWOIso A B ∨ CWOLt B A := by
  -- Define the partial isomorphism relation `R a b := A.dom a ∧ B.dom b ∧ CWOIso (A.seg a) (B.seg b)`
  let R : Nat → Nat → Prop := fun a b => A.dom a ∧ B.dom b ∧ CWOIso (A.seg a) (B.seg b)
  have huniq_r : ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ ⟨_, hb₁, h1⟩ ⟨_, hb₂, h2⟩
    have hiso : CWOIso (B.seg b₁) (B.seg b₂) := cwoIso_trans (cwoIso_symm h1) h2
    rcases B.lt_trich hb₁ hb₂ with hlt | heq | hlt
    · exfalso
      have hlt' : CWOLt (B.seg b₁) (B.seg b₂) := ⟨b₁, hlt, by
        refine ⟨id, id, fun x hx => ⟨B.lt_trans hx hlt, hlt, hx⟩, fun x hx => hx.2.2,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨⟨B.lt_trans hx₁ hlt, hlt, hx₁⟩, ⟨B.lt_trans hx₂ hlt, hlt, hx₂⟩,
                         B.lt_trans hx₁ hlt, B.lt_trans hx₂ hlt, h.2.2⟩,
               fun h => ⟨hx₁, hx₂, h.2.2.2.2⟩⟩⟩
      exact cwoLt_irrefl (B.seg b₂) (by
        rcases hlt' with ⟨x, hx, hxi⟩
        exact ⟨x, hx, cwoIso_trans (cwoIso_symm hiso) hxi⟩)
    · exact heq
    · exfalso
      have hlt' : CWOLt (B.seg b₂) (B.seg b₁) := ⟨b₂, hlt, by
        refine ⟨id, id, fun x hx => ⟨B.lt_trans hx hlt, hlt, hx⟩, fun x hx => hx.2.2,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨⟨B.lt_trans hx₁ hlt, hlt, hx₁⟩, ⟨B.lt_trans hx₂ hlt, hlt, hx₂⟩,
                         B.lt_trans hx₁ hlt, B.lt_trans hx₂ hlt, h.2.2⟩,
               fun h => ⟨hx₁, hx₂, h.2.2.2.2⟩⟩⟩
      exact cwoLt_irrefl (B.seg b₁) (by
        rcases hlt' with ⟨x, hx, hxi⟩
        exact ⟨x, hx, cwoIso_trans hiso hxi⟩)
  have huniq_l : ∀ a₁ a₂ b, R a₁ b → R a₂ b → a₁ = a₂ := by
    intro a₁ a₂ b ⟨ha₁, hb, h1⟩ ⟨ha₂, _, h2⟩
    have hiso : CWOIso (A.seg a₁) (A.seg a₂) := cwoIso_trans h1 (cwoIso_symm h2)
    rcases A.lt_trich ha₁ ha₂ with hlt | heq | hlt
    · exfalso
      have hlt' : CWOLt (A.seg a₁) (A.seg a₂) := ⟨a₁, hlt, by
        refine ⟨id, id, fun x hx => ⟨A.lt_trans hx hlt, hlt, hx⟩, fun x hx => hx.2.2,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨⟨A.lt_trans hx₁ hlt, hlt, hx₁⟩, ⟨A.lt_trans hx₂ hlt, hlt, hx₂⟩,
                         A.lt_trans hx₁ hlt, A.lt_trans hx₂ hlt, h.2.2⟩,
               fun h => ⟨hx₁, hx₂, h.2.2.2.2⟩⟩⟩
      exact cwoLt_irrefl (A.seg a₂) (by
        rcases hlt' with ⟨x, hx, hxi⟩
        exact ⟨x, hx, cwoIso_trans (cwoIso_symm hiso) hxi⟩)
    · exact heq
    · exfalso
      have hlt' : CWOLt (A.seg a₂) (A.seg a₁) := ⟨a₂, hlt, by
        refine ⟨id, id, fun x hx => ⟨A.lt_trans hx hlt, hlt, hx⟩, fun x hx => hx.2.2,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨⟨A.lt_trans hx₁ hlt, hlt, hx₁⟩, ⟨A.lt_trans hx₂ hlt, hlt, hx₂⟩,
                         A.lt_trans hx₁ hlt, A.lt_trans hx₂ hlt, h.2.2⟩,
               fun h => ⟨hx₁, hx₂, h.2.2.2.2⟩⟩⟩
      exact cwoLt_irrefl (A.seg a₁) (by
        rcases hlt' with ⟨x, hx, hxi⟩
        exact ⟨x, hx, cwoIso_trans hiso hxi⟩)
  have hmono : ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → (A.lt a₁ a₂ ↔ B.lt b₁ b₂) := by
    intro a₁ a₂ b₁ b₂ ⟨ha₁, hb₁, h1⟩ ⟨ha₂, hb₂, h2⟩
    constructor
    · intro hlt
      rcases cwoIso_seg h2 a₁ hlt with ⟨b', hb', hseg⟩
      have hseg_eq : CWOIso ((A.seg a₂).seg a₁) (A.seg a₁) := by
        refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨A.lt_trans hx hlt, hlt, hx⟩,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
               fun h => ⟨hx₁, hx₂, A.lt_trans hx₁.2.2 hlt, A.lt_trans hx₂.2.2 hlt, h.2.2⟩⟩
      have hseg_eqB : CWOIso ((B.seg b₂).seg b') (B.seg b') := by
        refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨B.lt_trans hx hb', hb', hx⟩,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
               fun h => ⟨hx₁, hx₂, B.lt_trans hx₁.2.2 hb', B.lt_trans hx₂.2.2 hb', h.2.2⟩⟩
      have hRb' : R a₁ b' := ⟨ha₁, B.lt_dom_left hb', cwoIso_trans (cwoIso_symm hseg_eq) (cwoIso_trans hseg hseg_eqB)⟩
      have heq : b₁ = b' := huniq_r a₁ b₁ b' ⟨ha₁, hb₁, h1⟩ hRb'
      rw [heq]; exact hb'
    · intro hlt
      rcases cwoIso_seg (cwoIso_symm h2) b₁ hlt with ⟨a', ha', hseg⟩
      have hseg_eqB : CWOIso ((B.seg b₂).seg b₁) (B.seg b₁) := by
        refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨B.lt_trans hx hlt, hlt, hx⟩,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
               fun h => ⟨hx₁, hx₂, B.lt_trans hx₁.2.2 hlt, B.lt_trans hx₂.2.2 hlt, h.2.2⟩⟩
      have hseg_eqA : CWOIso ((A.seg a₂).seg a') (A.seg a') := by
        refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨A.lt_trans hx ha', ha', hx⟩,
          fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
               fun h => ⟨hx₁, hx₂, A.lt_trans hx₁.2.2 ha', A.lt_trans hx₂.2.2 ha', h.2.2⟩⟩
      have hRa' : R a' b₁ := ⟨A.lt_dom_left ha', hb₁, cwoIso_trans (cwoIso_symm hseg_eqA) (cwoIso_trans (cwoIso_symm hseg) hseg_eqB)⟩
      have heq : a₁ = a' := huniq_l a₁ a' b₁ ⟨ha₁, hb₁, h1⟩ hRa'
      rw [heq]; exact ha'
  -- Domain of R is downward-closed in A and B
  have hdownA : ∀ a₁ a₂, A.lt a₁ a₂ → (∃ b, R a₂ b) → ∃ b, R a₁ b := by
    rintro a₁ a₂ hlt ⟨b₂, _, _, h2⟩
    rcases cwoIso_seg h2 a₁ hlt with ⟨b', hb', hseg⟩
    have hseg_eqA : CWOIso ((A.seg a₂).seg a₁) (A.seg a₁) := by
      refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨A.lt_trans hx hlt, hlt, hx⟩,
        fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      dsimp only [CWO.seg]
      exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
             fun h => ⟨hx₁, hx₂, A.lt_trans hx₁.2.2 hlt, A.lt_trans hx₂.2.2 hlt, h.2.2⟩⟩
    have hseg_eqB : CWOIso ((B.seg b₂).seg b') (B.seg b') := by
      refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨B.lt_trans hx hb', hb', hx⟩,
        fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      dsimp only [CWO.seg]
      exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
             fun h => ⟨hx₁, hx₂, B.lt_trans hx₁.2.2 hb', B.lt_trans hx₂.2.2 hb', h.2.2⟩⟩
    exact ⟨b', A.lt_dom_left hlt, B.lt_dom_left hb', cwoIso_trans (cwoIso_symm hseg_eqA) (cwoIso_trans hseg hseg_eqB)⟩
  have hdownB : ∀ b₁ b₂, B.lt b₁ b₂ → (∃ a, R a b₂) → ∃ a, R a b₁ := by
    rintro b₁ b₂ hlt ⟨a₂, _, _, h2⟩
    rcases cwoIso_seg (cwoIso_symm h2) b₁ hlt with ⟨a', ha', hseg⟩
    have hseg_eqB : CWOIso ((B.seg b₂).seg b₁) (B.seg b₁) := by
      refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨B.lt_trans hx hlt, hlt, hx⟩,
        fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      dsimp only [CWO.seg]
      exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
             fun h => ⟨hx₁, hx₂, B.lt_trans hx₁.2.2 hlt, B.lt_trans hx₂.2.2 hlt, h.2.2⟩⟩
    have hseg_eqA : CWOIso ((A.seg a₂).seg a') (A.seg a') := by
      refine ⟨id, id, fun x hx => hx.2.2, fun x hx => ⟨A.lt_trans hx ha', ha', hx⟩,
        fun _ _ => rfl, fun _ _ => rfl, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      dsimp only [CWO.seg]
      exact ⟨fun h => ⟨hx₁.2.2, hx₂.2.2, h.2.2.2.2⟩,
             fun h => ⟨hx₁, hx₂, A.lt_trans hx₁.2.2 ha', A.lt_trans hx₂.2.2 ha', h.2.2⟩⟩
    exact ⟨a', A.lt_dom_left ha', B.lt_dom_left hlt, cwoIso_trans (cwoIso_symm hseg_eqA) (cwoIso_trans (cwoIso_symm hseg) hseg_eqB)⟩
  -- Build functions f, g from R
  let f : Nat → Nat := fun a => if h : ∃ b, R a b then Classical.choose h else 0
  let g : Nat → Nat := fun b => if h : ∃ a, R a b then Classical.choose h else 0
  by_cases hAllA : ∀ a, A.dom a → ∃ b, R a b
  · by_cases hAllB : ∀ b, B.dom b → ∃ a, R a b
    · -- CWOIso A B
      right; left
      refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha; dsimp only [f]; rw [dif_pos (hAllA a ha)]; exact (Classical.choose_spec (hAllA a ha)).2.1
      · intro b hb; dsimp only [g]; rw [dif_pos (hAllB b hb)]; exact (Classical.choose_spec (hAllB b hb)).1
      · intro a ha
        have hRa : R a (f a) := by dsimp only [f]; rw [dif_pos (hAllA a ha)]; exact Classical.choose_spec (hAllA a ha)
        have hRg : R (g (f a)) (f a) := by
          dsimp only [g]; rw [dif_pos (hAllB (f a) hRa.2.1)]; exact Classical.choose_spec (hAllB (f a) hRa.2.1)
        exact huniq_l _ _ _ hRg hRa
      · intro b hb
        have hRb : R (g b) b := by dsimp only [g]; rw [dif_pos (hAllB b hb)]; exact Classical.choose_spec (hAllB b hb)
        have hRf : R (g b) (f (g b)) := by
          dsimp only [f]; rw [dif_pos (hAllA (g b) hRb.1)]; exact Classical.choose_spec (hAllA (g b) hRb.1)
        exact huniq_r _ _ _ hRf hRb
      · intro a₁ a₂ ha₁ ha₂
        have hR1 : R a₁ (f a₁) := by dsimp only [f]; rw [dif_pos (hAllA a₁ ha₁)]; exact Classical.choose_spec (hAllA a₁ ha₁)
        have hR2 : R a₂ (f a₂) := by dsimp only [f]; rw [dif_pos (hAllA a₂ ha₂)]; exact Classical.choose_spec (hAllA a₂ ha₂)
        exact hmono a₁ a₂ (f a₁) (f a₂) hR1 hR2
    · -- Some b ∈ B not in range: take least such b0; then A ≅ B.seg b0!
      left
      have hexB : ∃ b, B.dom b ∧ ¬ ∃ a, R a b := Classical.byContradiction fun h => hAllB (fun b hb => Classical.byContradiction fun h' => h ⟨b, hb, h'⟩)
      rcases hexB with ⟨b', hb', hnb'⟩
      have hleastB : ∃ b0, B.dom b0 ∧ (¬ ∃ a, R a b0) ∧ ∀ y, B.lt y b0 → ∃ a, R a y := by
        revert hb' hnb'
        refine B.wf.induction (C := fun x => B.dom x → (¬ ∃ a, R a x) → ∃ b0, B.dom b0 ∧ (¬ ∃ a, R a b0) ∧ ∀ y, B.lt y b0 → ∃ a, R a y) b' fun x ih => ?_
        intro hx hnx
        by_cases hlt : ∃ y, B.lt y x ∧ ¬ ∃ a, R a y
        · rcases hlt with ⟨y, hyx, hny⟩; exact ih y hyx (B.lt_dom_left hyx) hny
        · exact ⟨x, hx, hnx, fun y hyx => Classical.byContradiction fun hny => hlt ⟨y, hyx, hny⟩⟩
      rcases hleastB with ⟨b0, hb0, hnb0, hbelow⟩
      refine ⟨b0, hb0, f, g, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        have hRa : R a (f a) := by dsimp only [f]; rw [dif_pos (hAllA a ha)]; exact Classical.choose_spec (hAllA a ha)
        rcases B.lt_trich hRa.2.1 hb0 with hlt | heq | hlt
        · exact hlt
        · subst heq; exact False.elim (hnb0 ⟨a, hRa⟩)
        · exact False.elim (hnb0 (hdownB b0 (f a) hlt ⟨a, hRa⟩))
      · intro y hy; dsimp only [g]; rw [dif_pos (hbelow y hy)]; exact (Classical.choose_spec (hbelow y hy)).1
      · intro a ha
        have hRa : R a (f a) := by dsimp only [f]; rw [dif_pos (hAllA a ha)]; exact Classical.choose_spec (hAllA a ha)
        have hlt : B.lt (f a) b0 := by
          rcases B.lt_trich hRa.2.1 hb0 with h | h | h
          · exact h
          · subst h; exact False.elim (hnb0 ⟨a, hRa⟩)
          · exact False.elim (hnb0 (hdownB b0 (f a) h ⟨a, hRa⟩))
        have hRg : R (g (f a)) (f a) := by dsimp only [g]; rw [dif_pos (hbelow (f a) hlt)]; exact Classical.choose_spec (hbelow (f a) hlt)
        exact huniq_l _ _ _ hRg hRa
      · intro y hy
        have hRy : R (g y) y := by dsimp only [g]; rw [dif_pos (hbelow y hy)]; exact Classical.choose_spec (hbelow y hy)
        have hRf : R (g y) (f (g y)) := by dsimp only [f]; rw [dif_pos (hAllA (g y) hRy.1)]; exact Classical.choose_spec (hAllA (g y) hRy.1)
        exact huniq_r _ _ _ hRf hRy
      · intro a₁ a₂ ha₁ ha₂
        have hR1 : R a₁ (f a₁) := by dsimp only [f]; rw [dif_pos (hAllA a₁ ha₁)]; exact Classical.choose_spec (hAllA a₁ ha₁)
        have hR2 : R a₂ (f a₂) := by dsimp only [f]; rw [dif_pos (hAllA a₂ ha₂)]; exact Classical.choose_spec (hAllA a₂ ha₂)
        have hlt1 : B.lt (f a₁) b0 := by
          rcases B.lt_trich hR1.2.1 hb0 with h | h | h
          · exact h
          · subst h; exact False.elim (hnb0 ⟨a₁, hR1⟩)
          · exact False.elim (hnb0 (hdownB b0 (f a₁) h ⟨a₁, hR1⟩))
        have hlt2 : B.lt (f a₂) b0 := by
          rcases B.lt_trich hR2.2.1 hb0 with h | h | h
          · exact h
          · subst h; exact False.elim (hnb0 ⟨a₂, hR2⟩)
          · exact False.elim (hnb0 (hdownB b0 (f a₂) h ⟨a₂, hR2⟩))
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hlt1, hlt2, (hmono a₁ a₂ (f a₁) (f a₂) hR1 hR2).mp h⟩,
               fun h => (hmono a₁ a₂ (f a₁) (f a₂) hR1 hR2).mpr h.2.2⟩
  · -- Some a ∈ A not in domain: take least a0; then either all B is covered (B ≅ A.seg a0) or some b0 is least uncovered (contradiction since then R a0 b0!)
    have hexA : ∃ a, A.dom a ∧ ¬ ∃ b, R a b := Classical.byContradiction fun h => hAllA (fun a ha => Classical.byContradiction fun h' => h ⟨a, ha, h'⟩)
    rcases hexA with ⟨a', ha', hna'⟩
    have hleastA : ∃ a0, A.dom a0 ∧ (¬ ∃ b, R a0 b) ∧ ∀ x, A.lt x a0 → ∃ b, R x b := by
      revert ha' hna'
      refine A.wf.induction (C := fun x => A.dom x → (¬ ∃ b, R x b) → ∃ a0, A.dom a0 ∧ (¬ ∃ b, R a0 b) ∧ ∀ y, A.lt y a0 → ∃ b, R y b) a' fun x ih => ?_
      intro hx hnx
      by_cases hlt : ∃ y, A.lt y x ∧ ¬ ∃ b, R y b
      · rcases hlt with ⟨y, hyx, hny⟩; exact ih y hyx (A.lt_dom_left hyx) hny
      · exact ⟨x, hx, hnx, fun y hyx => Classical.byContradiction fun hny => hlt ⟨y, hyx, hny⟩⟩
    rcases hleastA with ⟨a0, ha0, hna0, hbelowA⟩
    by_cases hAllB : ∀ b, B.dom b → ∃ a, R a b
    · -- B ≅ A.seg a0, so CWOLt B A!
      right; right
      refine ⟨a0, ha0, g, f, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        have hRb : R (g b) b := by dsimp only [g]; rw [dif_pos (hAllB b hb)]; exact Classical.choose_spec (hAllB b hb)
        rcases A.lt_trich hRb.1 ha0 with h | h | h
        · exact h
        · subst h; exact False.elim (hna0 ⟨b, hRb⟩)
        · exact False.elim (hna0 (hdownA a0 (g b) h ⟨b, hRb⟩))
      · intro x hx; dsimp only [f]; rw [dif_pos (hbelowA x hx)]; exact (Classical.choose_spec (hbelowA x hx)).2.1
      · intro b hb
        have hRb : R (g b) b := by dsimp only [g]; rw [dif_pos (hAllB b hb)]; exact Classical.choose_spec (hAllB b hb)
        have hlt : A.lt (g b) a0 := by
          rcases A.lt_trich hRb.1 ha0 with h | h | h
          · exact h
          · subst h; exact False.elim (hna0 ⟨b, hRb⟩)
          · exact False.elim (hna0 (hdownA a0 (g b) h ⟨b, hRb⟩))
        have hRf : R (g b) (f (g b)) := by dsimp only [f]; rw [dif_pos (hbelowA (g b) hlt)]; exact Classical.choose_spec (hbelowA (g b) hlt)
        exact huniq_r _ _ _ hRf hRb
      · intro x hx
        have hRx : R x (f x) := by dsimp only [f]; rw [dif_pos (hbelowA x hx)]; exact Classical.choose_spec (hbelowA x hx)
        have hRg : R (g (f x)) (f x) := by dsimp only [g]; rw [dif_pos (hAllB (f x) hRx.2.1)]; exact Classical.choose_spec (hAllB (f x) hRx.2.1)
        exact huniq_l _ _ _ hRg hRx
      · intro b₁ b₂ hb₁ hb₂
        have hR1 : R (g b₁) b₁ := by dsimp only [g]; rw [dif_pos (hAllB b₁ hb₁)]; exact Classical.choose_spec (hAllB b₁ hb₁)
        have hR2 : R (g b₂) b₂ := by dsimp only [g]; rw [dif_pos (hAllB b₂ hb₂)]; exact Classical.choose_spec (hAllB b₂ hb₂)
        have hlt1 : A.lt (g b₁) a0 := by
          rcases A.lt_trich hR1.1 ha0 with h | h | h
          · exact h
          · subst h; exact False.elim (hna0 ⟨b₁, hR1⟩)
          · exact False.elim (hna0 (hdownA a0 (g b₁) h ⟨b₁, hR1⟩))
        have hlt2 : A.lt (g b₂) a0 := by
          rcases A.lt_trich hR2.1 ha0 with h | h | h
          · exact h
          · subst h; exact False.elim (hna0 ⟨b₂, hR2⟩)
          · exact False.elim (hna0 (hdownA a0 (g b₂) h ⟨b₂, hR2⟩))
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hlt1, hlt2, (hmono (g b₁) (g b₂) b₁ b₂ hR1 hR2).mpr h⟩,
               fun h => (hmono (g b₁) (g b₂) b₁ b₂ hR1 hR2).mp h.2.2⟩
    · -- Contradiction: least uncovered b0 gives R a0 b0!
      exfalso
      have hexB : ∃ b, B.dom b ∧ ¬ ∃ a, R a b := Classical.byContradiction fun h => hAllB (fun b hb => Classical.byContradiction fun h' => h ⟨b, hb, h'⟩)
      rcases hexB with ⟨b', hb', hnb'⟩
      have hleastB : ∃ b0, B.dom b0 ∧ (¬ ∃ a, R a b0) ∧ ∀ y, B.lt y b0 → ∃ a, R a y := by
        revert hb' hnb'
        refine B.wf.induction (C := fun x => B.dom x → (¬ ∃ a, R a x) → ∃ b0, B.dom b0 ∧ (¬ ∃ a, R a b0) ∧ ∀ y, B.lt y b0 → ∃ a, R a y) b' fun x ih => ?_
        intro hx hnx
        by_cases hlt : ∃ y, B.lt y x ∧ ¬ ∃ a, R a y
        · rcases hlt with ⟨y, hyx, hny⟩; exact ih y hyx (B.lt_dom_left hyx) hny
        · exact ⟨x, hx, hnx, fun y hyx => Classical.byContradiction fun hny => hlt ⟨y, hyx, hny⟩⟩
      rcases hleastB with ⟨b0, hb0, hnb0, hbelowB⟩
      have hRa0b0 : R a0 b0 := by
        refine ⟨ha0, hb0, f, g, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hRx : R x (f x) := by dsimp only [f]; rw [dif_pos (hbelowA x hx)]; exact Classical.choose_spec (hbelowA x hx)
          rcases B.lt_trich hRx.2.1 hb0 with h | h | h
          · exact h
          · subst h; exact False.elim (hnb0 ⟨x, hRx⟩)
          · exact False.elim (hnb0 (hdownB b0 (f x) h ⟨x, hRx⟩))
        · intro y hy
          have hRy : R (g y) y := by dsimp only [g]; rw [dif_pos (hbelowB y hy)]; exact Classical.choose_spec (hbelowB y hy)
          rcases A.lt_trich hRy.1 ha0 with h | h | h
          · exact h
          · subst h; exact False.elim (hna0 ⟨y, hRy⟩)
          · exact False.elim (hna0 (hdownA a0 (g y) h ⟨y, hRy⟩))
        · intro x hx
          have hRx : R x (f x) := by dsimp only [f]; rw [dif_pos (hbelowA x hx)]; exact Classical.choose_spec (hbelowA x hx)
          have hlt : B.lt (f x) b0 := by
            rcases B.lt_trich hRx.2.1 hb0 with h | h | h
            · exact h
            · subst h; exact False.elim (hnb0 ⟨x, hRx⟩)
            · exact False.elim (hnb0 (hdownB b0 (f x) h ⟨x, hRx⟩))
          have hRg : R (g (f x)) (f x) := by dsimp only [g]; rw [dif_pos (hbelowB (f x) hlt)]; exact Classical.choose_spec (hbelowB (f x) hlt)
          exact huniq_l _ _ _ hRg hRx
        · intro y hy
          have hRy : R (g y) y := by dsimp only [g]; rw [dif_pos (hbelowB y hy)]; exact Classical.choose_spec (hbelowB y hy)
          have hlt : A.lt (g y) a0 := by
            rcases A.lt_trich hRy.1 ha0 with h | h | h
            · exact h
            · subst h; exact False.elim (hna0 ⟨y, hRy⟩)
            · exact False.elim (hna0 (hdownA a0 (g y) h ⟨y, hRy⟩))
          have hRf : R (g y) (f (g y)) := by dsimp only [f]; rw [dif_pos (hbelowA (g y) hlt)]; exact Classical.choose_spec (hbelowA (g y) hlt)
          exact huniq_r _ _ _ hRf hRy
        · intro x₁ x₂ hx₁ hx₂
          have hR1 : R x₁ (f x₁) := by dsimp only [f]; rw [dif_pos (hbelowA x₁ hx₁)]; exact Classical.choose_spec (hbelowA x₁ hx₁)
          have hR2 : R x₂ (f x₂) := by dsimp only [f]; rw [dif_pos (hbelowA x₂ hx₂)]; exact Classical.choose_spec (hbelowA x₂ hx₂)
          have hlt1 : B.lt (f x₁) b0 := by
            rcases B.lt_trich hR1.2.1 hb0 with h | h | h
            · exact h
            · subst h; exact False.elim (hnb0 ⟨x₁, hR1⟩)
            · exact False.elim (hnb0 (hdownB b0 (f x₁) h ⟨x₁, hR1⟩))
          have hlt2 : B.lt (f x₂) b0 := by
            rcases B.lt_trich hR2.2.1 hb0 with h | h | h
            · exact h
            · subst h; exact False.elim (hnb0 ⟨x₂, hR2⟩)
            · exact False.elim (hnb0 (hdownB b0 (f x₂) h ⟨x₂, hR2⟩))
          dsimp only [CWO.seg]
          exact ⟨fun h => ⟨hlt1, hlt2, (hmono x₁ x₂ (f x₁) (f x₂) hR1 hR2).mp h.2.2⟩,
                 fun h => ⟨hx₁, hx₂, (hmono x₁ x₂ (f x₁) (f x₂) hR1 hR2).mpr h.2.2⟩⟩
      exact hna0 ⟨b0, hRa0b0⟩

theorem cwoLt_wf : WellFounded CWOLt := by
  have htrans : ∀ {X Y : CWO}, CWOIso X Y → Acc CWOLt Y → Acc CWOLt X := fun hXY hAcc => by
    cases hAcc with
    | intro _ h =>
      exact Acc.intro _ fun Z hZX =>
        h Z (by rcases hZX with ⟨a, ha, hZa⟩; rcases cwoIso_seg hXY a ha with ⟨b', hb', hsb⟩; exact ⟨b', hb', cwoIso_trans hZa hsb⟩)
  refine ⟨fun B => Acc.intro _ fun A hAB => ?_⟩
  rcases hAB with ⟨b, hb, hIso⟩
  have hseg_acc : ∀ b, Acc CWOLt (B.seg b) := fun b =>
    B.wf.induction (C := fun x => Acc CWOLt (B.seg x)) b fun x ih => Acc.intro _ fun C hCx => by
      rcases hCx with ⟨y, hy, hCy⟩
      have hseg_eq : CWOIso ((B.seg x).seg y) (B.seg y) := by
        refine ⟨id, id, fun z hz => hz.2.2, fun z hz => ⟨B.lt_trans hz hy, hy, hz⟩,
          fun _ _ => rfl, fun _ _ => rfl, fun z₁ z₂ hz₁ hz₂ => ?_⟩
        dsimp only [CWO.seg]
        exact ⟨fun h => ⟨hz₁.2.2, hz₂.2.2, h.2.2.2.2⟩,
               fun h => ⟨hz₁, hz₂, B.lt_trans hz₁.2.2 hy, B.lt_trans hz₂.2.2 hy, h.2.2⟩⟩
      exact htrans (cwoIso_trans hCy hseg_eq) (ih y hy)
  exact htrans hIso (hseg_acc b)

def cwoSetoid : Setoid CWO where
  r := CWOIso
  iseqv := ⟨cwoIso_refl, fun h => cwoIso_symm h, fun h1 h2 => cwoIso_trans h1 h2⟩

abbrev Omega1 := Quotient cwoSetoid

def omega1Lt : Omega1 → Omega1 → Prop :=
  Quotient.lift₂ CWOLt (fun _ _ _ _ h1 h2 => propext ⟨
    fun ⟨b, hb, hIso⟩ => by
      rcases cwoIso_seg h2 b hb with ⟨b', hb', hseg⟩
      exact ⟨b', hb', cwoIso_trans (cwoIso_symm h1) (cwoIso_trans hIso hseg)⟩,
    fun ⟨b', hb', hIso⟩ => by
      rcases cwoIso_seg (cwoIso_symm h2) b' hb' with ⟨b, hb, hseg⟩
      exact ⟨b, hb, cwoIso_trans h1 (cwoIso_trans hIso hseg)⟩⟩)

def cwoZero : CWO where
  dom := fun _ => False
  lt := fun _ _ => False
  lt_dom_left := False.elim
  lt_dom_right := False.elim
  lt_irrefl := fun _ h => h
  lt_trans := fun h => False.elim h
  lt_trich := fun h => False.elim h
  wf := ⟨fun _ => Acc.intro _ fun _ h => False.elim h⟩

/-- Successor `A + 1`: shift `Nat` by `+1` and put `0` at the top. -/
def cwoSucc (A : CWO) : CWO where
  dom := fun n => n = 0 ∨ (∃ m, n = m + 1 ∧ A.dom m)
  lt := fun x y =>
    (y = 0 ∧ ∃ m, x = m + 1 ∧ A.dom m) ∨
    (∃ m₁ m₂, x = m₁ + 1 ∧ y = m₂ + 1 ∧ A.lt m₁ m₂)
  lt_dom_left := by rintro x y (⟨_, m, hx, hm⟩ | ⟨m₁, _, hx, _, hlt⟩); exact Or.inr ⟨m, hx, hm⟩; exact Or.inr ⟨m₁, hx, A.lt_dom_left hlt⟩
  lt_dom_right := by rintro x y (⟨hy, _⟩ | ⟨_, m₂, _, hy, hlt⟩); exact Or.inl hy; exact Or.inr ⟨m₂, hy, A.lt_dom_right hlt⟩
  lt_irrefl := by
    rintro x (⟨rfl, m, h, _⟩ | ⟨m₁, m₂, h1, h2, hlt⟩)
    · omega
    · have heq : m₁ = m₂ := by omega
      subst heq; exact A.lt_irrefl m₁ hlt
  lt_trans := by
    rintro x y z (⟨rfl, m, hx, hm⟩ | ⟨m₁, m₂, hx, hy, h1⟩) (⟨rfl, m', hy', hm'⟩ | ⟨m₂', m₃, hy', hz, h2⟩)
    · omega
    · omega
    · exact Or.inl ⟨rfl, m₁, hx, A.lt_dom_left h1⟩
    · have heq : m₂ = m₂' := by omega
      subst heq; exact Or.inr ⟨m₁, m₃, hx, hz, A.lt_trans h1 h2⟩
  lt_trich := by
    rintro x y (rfl | ⟨m₁, rfl, hm₁⟩) (rfl | ⟨m₂, rfl, hm₂⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, m₂, rfl, hm₂⟩))
    · exact Or.inl (Or.inl ⟨rfl, m₁, rfl, hm₁⟩)
    · rcases A.lt_trich hm₁ hm₂ with h | rfl | h
      · exact Or.inl (Or.inr ⟨m₁, m₂, rfl, rfl, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨m₂, m₁, rfl, rfl, h⟩))
  wf := by
    have hsucc : ∀ m, Acc (fun x y => (y = 0 ∧ ∃ m, x = m + 1 ∧ A.dom m) ∨ (∃ m₁ m₂, x = m₁ + 1 ∧ y = m₂ + 1 ∧ A.lt m₁ m₂)) (m + 1) := fun m =>
      A.wf.induction (C := fun m => Acc (fun x y => (y = 0 ∧ ∃ m, x = m + 1 ∧ A.dom m) ∨ (∃ m₁ m₂, x = m₁ + 1 ∧ y = m₂ + 1 ∧ A.lt m₁ m₂)) (m + 1)) m fun m' ih => Acc.intro _ fun x hx => by
        rcases hx with ⟨h0, _⟩ | ⟨m₁, m₂, rfl, heq, hlt⟩
        · omega
        · have heq' : m₂ = m' := by omega
          subst heq'; exact ih m₁ hlt
    refine ⟨fun x => ?_⟩
    cases x with
    | zero =>
      exact Acc.intro _ fun y hy => by
        rcases hy with ⟨_, m, rfl, _⟩ | ⟨_, _, _, h0, _⟩
        · exact hsucc m
        · omega
    | succ m => exact hsucc m

theorem cwoLt_succ (A : CWO) : CWOLt A (cwoSucc A) := by
  refine ⟨0, Or.inl rfl, fun m => m + 1, fun n => n - 1,
    fun a ha => Or.inl ⟨rfl, a, rfl, ha⟩,
    fun b hb => by rcases hb with ⟨_, m, rfl, hm⟩ | ⟨_, _, _, h0, _⟩; exact hm; omega,
    fun _ _ => Nat.add_sub_cancel _ 1,
    fun b hb => by
      rcases hb with ⟨_, m, rfl, _⟩ | ⟨_, _, _, h0, _⟩ <;> dsimp <;> omega,
    fun a₁ a₂ ha₁ ha₂ => ?_⟩
  dsimp only [CWO.seg, cwoSucc]
  constructor
  · intro h; exact ⟨Or.inl ⟨rfl, a₁, rfl, ha₁⟩, Or.inl ⟨rfl, a₂, rfl, ha₂⟩, Or.inr ⟨a₁, a₂, rfl, rfl, h⟩⟩
  · rintro ⟨_, _, (⟨h0, _⟩ | ⟨m₁, m₂, h1, h2, hlt⟩)⟩
    · omega
    · have e1 : m₁ = a₁ := by omega
      have e2 : m₂ = a₂ := by omega
      subst e1; subst e2; exact hlt

/-- Pairing `Nat × Nat → Nat` via `(n, m) ↦ 2^n * (2*m + 1) - 1` or Cantor pairing `((n+m)*(n+m+1))/2 + m`.
    Even simpler: encode `(n, m)` as `(n + m) * (n + m + 1) / 2 + n`? Even simpler: `Nat.pair`! Let's write a 5-line bijection via `pairNat`! -/
def pairNat (n m : Nat) : Nat := (n + m) * (n + m + 1) / 2 + m

theorem pairNat_inj {n₁ m₁ n₂ m₂ : Nat} (h : pairNat n₁ m₁ = pairNat n₂ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have hsum : ∀ s, 2 * (s * (s + 1) / 2) = s * (s + 1) := fun s => by
    induction s with
    | zero => rfl
    | succ s' ih =>
      have : (s' + 1) * (s' + 2) = s' * (s' + 1) + 2 * (s' + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
  have h1 := hsum (n₁ + m₁)
  have h2 := hsum (n₂ + m₂)
  dsimp only [pairNat] at h
  have hlt : ∀ a b, a < b → a * (a + 1) + 2 * a < b * (b + 1) := fun a b hab => by
    have hle : a + 1 ≤ b := hab
    have hmul : (a + 1) * (a + 2) ≤ b * (b + 1) :=
      Nat.mul_le_mul hle (by omega)
    have hexp : (a + 1) * (a + 2) = a * (a + 1) + 2 * a + 2 := by
      rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
    omega
  have hs : n₁ + m₁ = n₂ + m₂ := by
    rcases Nat.lt_trichotomy (n₁ + m₁) (n₂ + m₂) with hlt1 | heq | hlt2
    · have := hlt (n₁ + m₁) (n₂ + m₂) hlt1; omega
    · exact heq
    · have := hlt (n₂ + m₂) (n₁ + m₁) hlt2; omega
  rw [hs] at h
  omega

/-- Countable lexicographic sum `∑_{n : Nat} f n` of countable well-orders. -/
def cwoSum (f : Nat → CWO) : CWO where
  dom := fun x => ∃ n m, x = pairNat n m ∧ (f n).dom m
  lt := fun x y =>
    ∃ n₁ m₁ n₂ m₂, x = pairNat n₁ m₁ ∧ y = pairNat n₂ m₂ ∧
      (f n₁).dom m₁ ∧ (f n₂).dom m₂ ∧
      (n₁ < n₂ ∨ (n₁ = n₂ ∧ (f n₁).lt m₁ m₂))
  lt_dom_left := by rintro x y ⟨n₁, m₁, _, _, hx, _, hm₁, _, _⟩; exact ⟨n₁, m₁, hx, hm₁⟩
  lt_dom_right := by rintro x y ⟨_, _, n₂, m₂, _, hy, _, hm₂, _⟩; exact ⟨n₂, m₂, hy, hm₂⟩
  lt_irrefl := by
    rintro x ⟨n₁, m₁, n₂, m₂, hx1, hx2, _, _, hord⟩
    rcases pairNat_inj (hx1.symm.trans hx2) with ⟨rfl, rfl⟩
    rcases hord with h | ⟨_, h⟩
    · omega
    · exact (f n₁).lt_irrefl m₁ h
  lt_trans := by
    rintro x y z ⟨n₁, m₁, n₂, m₂, hx, hy1, hm₁, _, h1⟩ ⟨n₂', m₂', n₃, m₃, hy2, hz, _, hm₃, h2⟩
    rcases pairNat_inj (hy1.symm.trans hy2) with ⟨rfl, rfl⟩
    refine ⟨n₁, m₁, n₃, m₃, hx, hz, hm₁, hm₃, ?_⟩
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, (f n₁).lt_trans h1 h2⟩
  lt_trich := by
    rintro x y ⟨n₁, m₁, rfl, hm₁⟩ ⟨n₂, m₂, rfl, hm₂⟩
    rcases Nat.lt_trichotomy n₁ n₂ with h | rfl | h
    · exact Or.inl ⟨n₁, m₁, n₂, m₂, rfl, rfl, hm₁, hm₂, Or.inl h⟩
    · rcases (f n₁).lt_trich hm₁ hm₂ with h | rfl | h
      · exact Or.inl ⟨n₁, m₁, n₁, m₂, rfl, rfl, hm₁, hm₂, Or.inr ⟨rfl, h⟩⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨n₁, m₂, n₁, m₁, rfl, rfl, hm₂, hm₁, Or.inr ⟨rfl, h⟩⟩)
    · exact Or.inr (Or.inr ⟨n₂, m₂, n₁, m₁, rfl, rfl, hm₂, hm₁, Or.inl h⟩)
  wf := by
    let R := fun x y => ∃ n₁ m₁ n₂ m₂, x = pairNat n₁ m₁ ∧ y = pairNat n₂ m₂ ∧
        (f n₁).dom m₁ ∧ (f n₂).dom m₂ ∧ (n₁ < n₂ ∨ (n₁ = n₂ ∧ (f n₁).lt m₁ m₂))
    have hpair : ∀ n m, Acc R (pairNat n m) := fun n =>
      Nat.strongRecOn (motive := fun n => ∀ m, Acc R (pairNat n m)) n fun n ihN m =>
        (f n).wf.induction (C := fun m => Acc R (pairNat n m)) m fun m' ihM => Acc.intro _ fun x hx => by
          rcases hx with ⟨n₁, m₁, n₂, m₂, rfl, heq, _, _, hord⟩
          rcases pairNat_inj heq with ⟨rfl, rfl⟩
          rcases hord with hlt | ⟨rfl, hlt⟩
          · exact ihN n₁ hlt m₁
          · exact ihM m₁ hlt
    refine ⟨fun x => Acc.intro _ fun y hy => ?_⟩
    rcases hy with ⟨n₁, m₁, _, _, rfl, _, _, _, _⟩
    exact hpair n₁ m₁

/-- Every `f n` embeds into `cwoSucc (cwoSum f)` as a proper initial segment! -/
theorem cwoLt_sum_succ (f : Nat → CWO) (n : Nat) : CWOLt (f n) (cwoSucc (cwoSum f)) := by
  -- Either f n ≅ cwoSum f (hence < cwoSucc (cwoSum f)) or f n < cwoSum f (hence < cwoSucc (cwoSum f)).
  -- Actually, cwoSum f cannot be < f n because f n embeds order-preservingly into cwoSum f via m ↦ pairNat n m!
  have hemb : ¬ CWOLt (cwoSum f) (f n) := by
    rintro ⟨b, hb, g, h, hg, _, _, _, hlt⟩
    -- Compose `m ↦ pairNat n m` with `g : cwoSum f → (f n).seg b`: gives order-preserving `f n → (f n).seg b`!
    let φ : Nat → Nat := fun m => g (pairNat n m)
    have hφ_dom : ∀ m, (f n).dom m → (f n).lt (φ m) b := fun m hm =>
      hg (pairNat n m) ⟨n, m, rfl, hm⟩
    have hφ_mono : ∀ m₁ m₂, (f n).dom m₁ → (f n).dom m₂ → (f n).lt m₁ m₂ → (f n).lt (φ m₁) (φ m₂) := by
      intro m₁ m₂ hm₁ hm₂ h12
      exact ((hlt (pairNat n m₁) (pairNat n m₂) ⟨n, m₁, rfl, hm₁⟩ ⟨n, m₂, rfl, hm₂⟩).mp
        ⟨n, m₁, n, m₂, rfl, rfl, hm₁, hm₂, Or.inr ⟨rfl, h12⟩⟩).2.2
    exact cwo_mono_ge (f n) φ (fun m hm => (f n).lt_dom_left (hφ_dom m hm)) hφ_mono b hb (hφ_dom b hb)
  rcases cwo_trich (f n) (cwoSum f) with hlt | hiso | hgt
  · exact cwoLt_trans hlt (cwoLt_succ (cwoSum f))
  · rcases cwoLt_succ (cwoSum f) with ⟨b, hb, h2⟩
    exact ⟨b, hb, cwoIso_trans hiso h2⟩
  · exact False.elim (hemb hgt)

noncomputable def quotOut (q : Omega1) : CWO :=
  Classical.choose (Quotient.exists_rep q)

theorem quotOut_eq (q : Omega1) : Quotient.mk cwoSetoid (quotOut q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

theorem omega1Lt_wf : WellFounded omega1Lt := by
  refine ⟨fun α => ?_⟩
  induction α using Quotient.ind with | _ A =>
  refine cwoLt_wf.induction (C := fun X => Acc omega1Lt (Quotient.mk cwoSetoid X)) A fun X ih =>
    Acc.intro _ fun β hβ => ?_
  induction β using Quotient.ind with | _ Y =>
  exact ih Y hβ

noncomputable def omega1 : UncountableRegular where
  Idx := Omega1
  lt := omega1Lt
  zero := Quotient.mk cwoSetoid cwoZero
  lt_irrefl := fun α => by
    induction α using Quotient.ind with | _ A => exact cwoLt_irrefl A
  lt_trans := fun {α β γ} => by
    induction α using Quotient.ind with | _ A =>
    induction β using Quotient.ind with | _ B =>
    induction γ using Quotient.ind with | _ C =>
    exact cwoLt_trans
  lt_trichotomous := fun α β => by
    induction α using Quotient.ind with | _ A =>
    induction β using Quotient.ind with | _ B =>
    rcases cwo_trich A B with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  wf := omega1Lt_wf
  zero_le := fun α => by
    induction α using Quotient.ind with | _ A =>
    rcases cwo_trich cwoZero A with h | h | h
    · exact Or.inr h
    · exact Or.inl (Quotient.sound (cwoIso_symm h))
    · rcases h with ⟨_, h0, _⟩; exact False.elim h0
  no_max := fun α => by
    induction α using Quotient.ind with | _ A =>
    exact ⟨Quotient.mk cwoSetoid (cwoSucc A), cwoLt_succ A⟩
  has_sup := fun P _ ⟨b, hb⟩ => by
    have hupper : ∀ x, P x → omega1Lt x b ∨ x = b := fun x hx => Or.inl (hb x hx)
    revert hupper
    refine omega1Lt_wf.induction
      (C := fun u => (∀ x, P x → omega1Lt x u ∨ x = u) →
        ∃ s, (∀ x, P x → omega1Lt x s ∨ x = s) ∧ ∀ w, (∀ x, P x → omega1Lt x w ∨ x = w) → omega1Lt s w ∨ s = w)
      b fun u ih => ?_
    intro hu
    by_cases hlt : ∃ v, omega1Lt v u ∧ ∀ x, P x → omega1Lt x v ∨ x = v
    · rcases hlt with ⟨v, hvu, hv⟩
      exact ih v hvu hv
    · refine ⟨u, hu, fun w hw => ?_⟩
      induction u using Quotient.ind with | _ U =>
      induction w using Quotient.ind with | _ W =>
      rcases cwo_trich U W with h | h | h
      · exact Or.inl h
      · exact Or.inr (Quotient.sound h)
      · exact False.elim (hlt ⟨Quotient.mk cwoSetoid W, h, hw⟩)
  omega_bounded := fun f => by
    let g : Nat → CWO := fun n => quotOut (f n)
    refine ⟨Quotient.mk cwoSetoid (cwoSucc (cwoSum g)), fun n => ?_⟩
    have h1 : Quotient.mk cwoSetoid (g n) = f n := quotOut_eq (f n)
    rw [← h1]
    exact cwoLt_sum_succ g n
  regular := fun δ f => by
    let D : CWO := quotOut δ
    have hD : Quotient.mk cwoSetoid D = δ := quotOut_eq δ
    let g : Nat → CWO := fun m => quotOut (f (Quotient.mk cwoSetoid (D.seg m)))
    refine ⟨Quotient.mk cwoSetoid (cwoSucc (cwoSum g)), fun γ hγ => ?_⟩
    rw [← hD] at hγ
    have hγ' : CWOLt (quotOut γ) D := by
      have hq : Quotient.mk cwoSetoid (quotOut γ) = γ := quotOut_eq γ
      rw [← hq] at hγ
      exact hγ
    rcases hγ' with ⟨m, _, hiso⟩
    have hγeq : γ = Quotient.mk cwoSetoid (D.seg m) := by
      rw [← quotOut_eq γ]
      exact Quotient.sound hiso
    rw [hγeq]
    have h1 : Quotient.mk cwoSetoid (g m) = f (Quotient.mk cwoSetoid (D.seg m)) := quotOut_eq _
    rw [← h1]
    exact cwoLt_sum_succ g m

end Mo319445Proof

theorem OMA.solution : type_of% @OMA.S_mo_319445.main :=
  ⟨fun K => ⟨Mo319445Proof.club_inter K, Mo319445Proof.club_diagInter K⟩,
   fun K hPi => ⟨Mo319445Proof.part2_reg K hPi, Mo319445Proof.part2_mahloOp K hPi⟩,
   fun K hPi => ⟨Mo319445Proof.part3_iter K hPi, Mo319445Proof.part3_diag K hPi⟩,
   Mo319445Proof.part4_tower,
   Mo319445Proof.part5_sep,
   ⟨Mo319445Proof.omega1⟩⟩

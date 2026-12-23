import OMAStatements.S_mo_437231
import Mathlib

-- Problem: mo-437231
-- Upstream: https://mathoverflow.net/questions/437231
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_437231
namespace OMA.Aux_mo_437231
variable {r l : Nat} {D : RootDatum r l}

lemma lin (a b c : Fin r → Int) (n : Int) :
    pair a (vecSub b (vecSmul n c)) = pair a b - n * pair a c := by
  induction r with
  | zero => simp [pair, finSum]
  | succ r ih =>
    specialize ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)
    simp only [pair, finSum, vecSub, vecSmul, Function.comp_apply] at *
    rw [ih]
    ring

lemma symmP (a b : Fin r → Int) : pair a b = pair b a := by
  simp only [pair, mul_comm]

lemma adj (i : Fin l) (a b : Fin r → Int) :
    pair (weylDualRefl D i a) b = pair a (weylRefl D i b) := by
  unfold weylDualRefl weylRefl
  rw [symmP, lin, lin, symmP b a, symmP b (D.alpha i)]
  ring

lemma inv (i : Fin l) (x : Fin r → Int) :
    weylRefl D i (weylRefl D i x) = x := by
  unfold weylRefl
  rw [lin, D.pair_diag]
  funext j
  simp only [vecSub, vecSmul]
  ring

lemma shorten (R : FiniteRootSystem D) (x : Fin r → Int) (hx : IsDom D x)
    (w : List (Fin l)) (b : Fin r → Int) (hb : R.isPos b = true)
    (h : pair b (weylAct D w x) < 0) :
    ∃ v : List (Fin l), v.length < w.length ∧
      weylAct D v x = vecSub (weylAct D w x)
        (vecSmul (pair b (weylAct D w x)) (R.coroot b)) := by
  induction w generalizing b with
  | nil => exact False.elim ((R.pos_nonneg_dom b x hb hx).not_gt h)
  | cons i w ih =>
    rw [weylAct] at h ⊢
    by_cases e : b = D.alpha i
    · subst b
      rw [R.coroot_simple]
      exact ⟨w, by simp, (inv i _).symm⟩
    obtain ⟨v,hv,he⟩ := ih _ (R.refl_pos_other i b hb e) (by rwa [adj])
    refine ⟨i :: v, by simpa using hv, ?_⟩
    rw [weylAct, he, adj, R.coroot_refl i b (.inl hb)]
    unfold weylRefl
    rw [lin, lin, lin, D.pair_diag]
    funext j
    simp only [vecSub, vecSmul]
    ring

lemma uniq (R : FiniteRootSystem D) (w : List (Fin l)) (x : Fin r → Int)
    (hx : IsDom D x) (hy : IsDom D (weylAct D w x)) : weylAct D w x = x := by
  induction w using WellFounded.induction (measure (List.length (α := Fin l))).wf
  rename_i w ih
  cases w with
  | nil => rfl
  | cons i w =>
    rw [weylAct] at hy ⊢
    have hi := hy i
    unfold weylRefl at hi
    rw [lin, D.pair_diag] at hi
    by_cases h : pair (D.alpha i) (weylAct D w x) = 0
    · have e : weylRefl D i (weylAct D w x) = weylAct D w x := by
        funext j
        simp [weylRefl, vecSub, vecSmul, h]
      rw [e] at hy ⊢
      exact ih w (Nat.lt_succ_self _) hy
    obtain ⟨v,hv,he⟩ := shorten R x hx w _ (R.alpha_pos i) (by omega)
    rw [R.coroot_simple] at he
    change weylAct D v x = weylRefl D i (weylAct D w x) at he
    rw [← he] at hy ⊢
    exact ih v (Nat.lt_succ_of_lt hv) hy

lemma labels (x y : Fin r → Int) :
    dynkinLabel D x = dynkinLabel D y ↔ IsCentral D (vecSub x y) := by
  have e : vecSub x y = vecSub x (vecSmul 1 y) := by funext j; simp [vecSub, vecSmul]
  rw [e, funext_iff]
  simp only [IsCentral, dynkinLabel, lin, one_mul, sub_eq_zero]

lemma diff {D : RootDatum 2 l} (R : FiniteRootSystem D) {x y : Fin 2 → Int}
    (hx : IsDom D x) (hy : IsDom D y) (hne : x 0 ≠ y 0) : ¬ WConjugate D x y := by
  rintro ⟨w,rfl⟩
  exact hne (congrFun (uniq R w x hx hy).symm 0)

lemma negEq (b a : Fin 2 → Int) : vecNeg b = a ↔ b = vecNeg a := by
  simp only [funext_iff, vecNeg, neg_eq_iff_eq_neg]

lemma pair2 (a b : Fin 2 → Int) : pair a b = a 0 * b 0 + a 1 * b 1 := by
  change 0 + a 0 * b 0 + a 1 * b 1 = _
  rw [zero_add]
def gl2P (b : Fin 2 → Int) : Bool := decide (b = (vec2 (1) (-1)))
def gl2C (b : Fin 2 → Int) : Fin 2 → Int :=
  if b 0 = 1 ∧ b 1 = -1 then vec2 (1) (-1) else
  if b 0 = -1 ∧ b 1 = 1 then vec2 (-1) (1) else
  vec2 0 0

def gl2R : FiniteRootSystem gl2Datum where
  isPos := gl2P
  coroot := gl2C
  coroot_simple := by intro i; fin_cases i; funext j; fin_cases j <;> rfl
  coroot_refl := by
    intro i b h
    simp only [gl2P, decide_eq_true_eq, negEq] at h
    rcases h with (rfl) | (rfl) <;> fin_cases i <;> funext j <;> fin_cases j <;> rfl
  alpha_pos := by intro i; fin_cases i; decide
  pos_nonneg_dom := by
    intro b x h hx
    have h0 := hx 0
    simp only [gl2P, decide_eq_true_eq] at h
    rcases h with rfl; simp [pair2, gl2Datum, vec2] at h0  ⊢; omega
  pos_neg_disjoint := by
    intro b h
    simp only [gl2P, decide_eq_true_eq] at h
    rcases h with rfl; decide
  refl_pos_other := by
    intro i b h ne
    simp only [gl2P, decide_eq_true_eq] at h
    rcases h with rfl; fin_cases i; exact ne rfl |>.elim

def sl3P (b : Fin 2 → Int) : Bool := decide (b = (vec2 (2) (-1)) ∨ b = (vec2 (-1) (2)) ∨ b = (vec2 (1) (1)))
def sl3C (b : Fin 2 → Int) : Fin 2 → Int :=
  if b 0 = 2 ∧ b 1 = -1 then vec2 (1) (0) else
  if b 0 = -2 ∧ b 1 = 1 then vec2 (-1) (0) else
  if b 0 = -1 ∧ b 1 = 2 then vec2 (0) (1) else
  if b 0 = 1 ∧ b 1 = -2 then vec2 (0) (-1) else
  if b 0 = 1 ∧ b 1 = 1 then vec2 (1) (1) else
  if b 0 = -1 ∧ b 1 = -1 then vec2 (-1) (-1) else
  vec2 0 0

def sl3R : FiniteRootSystem sl3Datum where
  isPos := sl3P
  coroot := sl3C
  coroot_simple := by intro i; fin_cases i <;> funext j <;> fin_cases j <;> rfl
  coroot_refl := by
    intro i b h
    simp only [sl3P, decide_eq_true_eq, negEq] at h
    rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> fin_cases i <;> funext j <;> fin_cases j <;> rfl
  alpha_pos := by intro i; fin_cases i <;> decide
  pos_nonneg_dom := by
    intro b x h hx
    have h0 := hx 0
    have h1 := hx 1
    simp only [sl3P, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl <;> simp [pair2, sl3Datum, vec2] at h0 h1 ⊢ <;> omega
  pos_neg_disjoint := by
    intro b h
    simp only [sl3P, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl <;> decide
  refl_pos_other := by
    intro i b h ne
    simp only [sl3P, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl <;> fin_cases i <;> first | exact False.elim (ne rfl) | decide

def g2P (b : Fin 2 → Int) : Bool := decide (b = (vec2 (2) (-3)) ∨ b = (vec2 (-1) (2)) ∨ b = (vec2 (-1) (3)) ∨ b = (vec2 (1) (-1)) ∨ b = (vec2 (1) (0)) ∨ b = (vec2 (0) (1)))
def g2C (b : Fin 2 → Int) : Fin 2 → Int :=
  if b 0 = 2 ∧ b 1 = -3 then vec2 (1) (0) else
  if b 0 = -2 ∧ b 1 = 3 then vec2 (-1) (0) else
  if b 0 = -1 ∧ b 1 = 2 then vec2 (0) (1) else
  if b 0 = 1 ∧ b 1 = -2 then vec2 (0) (-1) else
  if b 0 = -1 ∧ b 1 = 3 then vec2 (1) (1) else
  if b 0 = 1 ∧ b 1 = -3 then vec2 (-1) (-1) else
  if b 0 = 1 ∧ b 1 = -1 then vec2 (3) (1) else
  if b 0 = -1 ∧ b 1 = 1 then vec2 (-3) (-1) else
  if b 0 = 1 ∧ b 1 = 0 then vec2 (2) (1) else
  if b 0 = -1 ∧ b 1 = 0 then vec2 (-2) (-1) else
  if b 0 = 0 ∧ b 1 = 1 then vec2 (3) (2) else
  if b 0 = 0 ∧ b 1 = -1 then vec2 (-3) (-2) else
  vec2 0 0

def g2R : FiniteRootSystem g2Datum where
  isPos := g2P
  coroot := g2C
  coroot_simple := by intro i; fin_cases i <;> funext j <;> fin_cases j <;> rfl
  coroot_refl := by
    intro i b h
    simp only [g2P, decide_eq_true_eq, negEq] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> fin_cases i <;> funext j <;> fin_cases j <;> rfl
  alpha_pos := by intro i; fin_cases i <;> decide
  pos_nonneg_dom := by
    intro b x h hx
    have h0 := hx 0
    have h1 := hx 1
    simp only [g2P, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pair2, g2Datum, vec2] at h0 h1 ⊢ <;> omega
  pos_neg_disjoint := by
    intro b h
    simp only [g2P, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refl_pos_other := by
    intro i b h ne
    simp only [g2P, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> first | exact False.elim (ne rfl) | decide


lemma sl3Semi : IsSemisimple sl3Datum := by
  intro x h
  have a := h 0
  have b := h 1
  simp [pair2, sl3Datum, vec2] at a b
  funext i
  fin_cases i <;> simp [vecZero] <;> omega

lemma sl3Dom (x : Fin 2 → Int) : ∃ w, IsDom sl3Datum (weylAct sl3Datum w x) := by
  have step (w : List (Fin 2)) (a b : Int)
      (ha : pair (sl3Datum.alpha 0) (weylAct sl3Datum w x) = a)
      (hb : pair (sl3Datum.alpha 1) (weylAct sl3Datum w x) = b)
      (h : ¬ ∃ w, IsDom sl3Datum (weylAct sl3Datum w x)) : ¬ (0 ≤ a ∧ 0 ≤ b) := by
    rintro ⟨p,q⟩
    apply h
    refine ⟨w, ?_⟩
    intro i
    fin_cases i
    · exact ha.symm ▸ p
    · exact hb.symm ▸ q
  by_contra h
  have h0 := step [] ((2) * x 0 + (-1) * x 1) ((-1) * x 0 + (2) * x 1) (by
    simp [weylAct, pair2, sl3Datum, vec2]) (by
    simp [weylAct, pair2, sl3Datum, vec2]) h
  have h1 := step [0] ((-2) * x 0 + (1) * x 1) ((1) * x 0 + (1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) h
  have h2 := step [1] ((1) * x 0 + (1) * x 1) ((1) * x 0 + (-2) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) h
  have h3 := step [1, 0] ((-1) * x 0 + (2) * x 1) ((-1) * x 0 + (-1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) h
  have h4 := step [0, 1] ((-1) * x 0 + (-1) * x 1) ((2) * x 0 + (-1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) h
  have h5 := step [0, 1, 0] ((1) * x 0 + (-2) * x 1) ((-2) * x 0 + (1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, sl3Datum, vec2]; ring) h
  omega

lemma g2Semi : IsSemisimple g2Datum := by
  intro x h
  have a := h 0
  have b := h 1
  simp [pair2, g2Datum, vec2] at a b
  funext i
  fin_cases i <;> simp [vecZero] <;> omega

lemma g2Dom (x : Fin 2 → Int) : ∃ w, IsDom g2Datum (weylAct g2Datum w x) := by
  have step (w : List (Fin 2)) (a b : Int)
      (ha : pair (g2Datum.alpha 0) (weylAct g2Datum w x) = a)
      (hb : pair (g2Datum.alpha 1) (weylAct g2Datum w x) = b)
      (h : ¬ ∃ w, IsDom g2Datum (weylAct g2Datum w x)) : ¬ (0 ≤ a ∧ 0 ≤ b) := by
    rintro ⟨p,q⟩
    apply h
    refine ⟨w, ?_⟩
    intro i
    fin_cases i
    · exact ha.symm ▸ p
    · exact hb.symm ▸ q
  by_contra h
  have h0 := step [] ((2) * x 0 + (-3) * x 1) ((-1) * x 0 + (2) * x 1) (by
    simp [weylAct, pair2, g2Datum, vec2]) (by
    simp [weylAct, pair2, g2Datum, vec2]) h
  have h1 := step [0] ((-2) * x 0 + (3) * x 1) ((1) * x 0 + (-1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h2 := step [1] ((-1) * x 0 + (3) * x 1) ((1) * x 0 + (-2) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h3 := step [1, 0] ((1) * x 0 + (0) * x 1) ((-1) * x 0 + (1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h4 := step [0, 1] ((1) * x 0 + (-3) * x 1) ((0) * x 0 + (1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h5 := step [0, 1, 0] ((-1) * x 0 + (0) * x 1) ((0) * x 0 + (1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h6 := step [1, 0, 1] ((1) * x 0 + (0) * x 1) ((0) * x 0 + (-1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h7 := step [1, 0, 1, 0] ((-1) * x 0 + (3) * x 1) ((0) * x 0 + (-1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h8 := step [0, 1, 0, 1] ((-1) * x 0 + (0) * x 1) ((1) * x 0 + (-1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h9 := step [0, 1, 0, 1, 0] ((1) * x 0 + (-3) * x 1) ((-1) * x 0 + (2) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h10 := step [1, 0, 1, 0, 1] ((2) * x 0 + (-3) * x 1) ((-1) * x 0 + (1) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  have h11 := step [1, 0, 1, 0, 1, 0] ((-2) * x 0 + (3) * x 1) ((1) * x 0 + (-2) * x 1) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) (by
    simp [weylAct, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring) h
  omega

end OMA.Aux_mo_437231
open OMA.Aux_mo_437231

theorem OMA.solution : type_of% @OMA.S_mo_437231.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro r l D ⟨R⟩
    refine ⟨uniq R, labels, ?_⟩
    intro hs x y hx hy
    constructor
    · rintro ⟨w,rfl⟩
      rw [uniq R w x hx hy]
    · intro h
      have e := hs _ ((labels x y).mp h)
      refine ⟨[], ?_⟩
      funext i
      exact sub_eq_zero.mp (congrFun e i)
  · have a : IsDom gl2Datum (vec2 1 0) := by intro i; fin_cases i; decide
    have b : IsDom gl2Datum (vec2 2 1) := by intro i; fin_cases i; decide
    refine ⟨⟨gl2R⟩, ?_, a, b, ?_, diff gl2R a b (by decide)⟩
    · intro hs
      have e := hs (vec2 1 1) (by intro i; fin_cases i; rfl)
      exact (by decide : (1 : Int) ≠ 0) (congrFun e 0)
    · funext i
      fin_cases i
      rfl
  · have a : IsDom sl3Datum (vec2 2 1) := by intro i; fin_cases i <;> decide
    have b : IsDom sl3Datum (vec2 1 2) := by intro i; fin_cases i <;> decide
    have aut : IsDiagramAut sl3Datum sl3DiagAut := by unfold IsDiagramAut; decide
    exact ⟨⟨sl3R⟩, sl3Semi, sl3Dom, aut, a, b,
      ⟨sl3DiagAut, aut, by intro i; fin_cases i <;> rfl⟩, diff sl3R a b (by decide)⟩
  · have a : IsDom g2Datum (vec2 2 1) := by intro i; fin_cases i <;> decide
    have b : IsDom g2Datum (g2SpecialIsog (vec2 2 1)) := by intro i; fin_cases i <;> decide
    refine ⟨⟨g2R⟩, g2Semi, g2Dom, ?_, ?_, ?_, ?_, a, b, rfl, rfl, diff g2R a b (by decide)⟩
    · intro σ h i
      have e := h.2.2 0 1
      have f : ∀ a b : Fin 2, cartanEntry g2Datum a b = cartanEntry g2Datum 0 1 → a = 0 ∧ b = 1 := by decide
      obtain ⟨p,q⟩ := f _ _ e
      fin_cases i
      · exact p
      · exact q
    · intro x
      funext j
      fin_cases j <;> rfl
    all_goals
      intro x
      funext j
      fin_cases j <;> simp [g2SpecialIsog, weylRefl, vecSub, vecSmul, pair2, g2Datum, vec2]; ring

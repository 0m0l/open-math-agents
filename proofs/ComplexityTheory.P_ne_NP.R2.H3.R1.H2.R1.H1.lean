import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1
import Mathlib

-- 步骤 ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H1：将多项式空间预算的更新与读出 TM2 编译为多层布尔电路
-- Credit: @zlutao663939-hub

namespace OMA.P_P_ne_NP_R2_H3_R1_H2_R1_H1

open ComplexityTheory Turing Computability
open scoped Classical

local instance instFintypeK (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instFintypeΛ (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instFintypeσ (tm : FinTM2) : Fintype tm.σ := tm.σFin

/-! ### 第一部分：布尔电路基础与单调扩展不变量 -/

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

private def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepGate x

private def wireVal (gs : List Gate) (x : List Bool) (w : ℕ) : Bool :=
  (evalWires gs x)[w]?.getD false

private def ValidGates (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i

private def Extends (gs₁ gs₂ : List Gate) : Prop :=
  ∃ rest, gs₂ = gs₁ ++ rest

private lemma extends_refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

private lemma extends_trans {gs₁ gs₂ gs₃ : List Gate}
    (h₁ : Extends gs₁ gs₂) (h₂ : Extends gs₂ gs₃) : Extends gs₁ gs₃ := by
  rcases h₁ with ⟨r₁, rfl⟩
  rcases h₂ with ⟨r₂, rfl⟩
  exact ⟨r₁ ++ r₂, by simp [List.append_assoc]⟩

private lemma extends_length_le {gs₁ gs₂ : List Gate} (h : Extends gs₁ gs₂) :
    gs₁.length ≤ gs₂.length := by
  rcases h with ⟨r, rfl⟩
  simp

private lemma length_evalWires (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons]
    rw [show gs.foldl stepGate (stepGate x g) = evalWires gs (stepGate x g) from rfl, ih]
    simp [stepGate]
    omega

private lemma evalWires_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) := by
  simp [evalWires, List.foldl_append]

private lemma evalWires_getElem?_prefix (gs : List Gate) (x : List Bool) (w : ℕ)
    (hw : w < x.length) :
    (evalWires gs x)[w]? = x[w]? := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons]
    have hlen : w < (stepGate x g).length := by
      simp [stepGate]; omega
    rw [show gs.foldl stepGate (stepGate x g) = evalWires gs (stepGate x g) from rfl, ih _ hlen]
    simp [stepGate, List.getElem?_append_left hw]

private lemma wireVal_extends {n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {x : List Bool} (hx : x.length = n) {w : ℕ} (hw : w < n + gs₁.length) :
    wireVal gs₂ x w = wireVal gs₁ x w := by
  rcases hext with ⟨rest, rfl⟩
  unfold wireVal
  rw [evalWires_append, evalWires_getElem?_prefix]
  rw [length_evalWires, hx]
  exact hw

private lemma wireVal_input {n : ℕ} (gs : List Gate) {x : List Bool} (hx : x.length = n)
    {w : ℕ} (hw : w < n) :
    wireVal gs x w = x[w]'(by omega) := by
  unfold wireVal
  rw [evalWires_getElem?_prefix gs x w (by omega)]
  simp [List.getElem?_eq_getElem (by omega : w < x.length)]

private lemma validGates_nil (n : ℕ) : ValidGates n [] := by
  intro i hi; simp at hi

private lemma validGates_snoc {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    {g : Gate} (h1 : g.2.1 < n + gs.length) (h2 : g.2.2 < n + gs.length) :
    ValidGates n (gs ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]
    exact hv i hlt
  · have hi_eq : i = gs.length := by omega
    subst hi_eq
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
    exact ⟨h1, h2⟩

private lemma wireVal_snoc_last {n : ℕ} (gs : List Gate) (g : Gate)
    {x : List Bool} (hx : x.length = n) :
    wireVal (gs ++ [g]) x (n + gs.length) =
      g.1 (wireVal gs x g.2.1) (wireVal gs x g.2.2) := by
  unfold wireVal
  rw [evalWires_append]
  change (stepGate (evalWires gs x) g)[n + gs.length]?.getD false = _
  unfold stepGate
  have hlen : (evalWires gs x).length = n + gs.length := by
    rw [length_evalWires, hx]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

/- ### 第二部分：基础门组合子与 Fin 向量构造器 -/

private def addGate (n : ℕ) (gs : List Gate) (f : Bool → Bool → Bool) (w₁ w₂ : ℕ) :
    List Gate × ℕ :=
  (gs ++ [(f, w₁, w₂)], n + gs.length)

private lemma addGate_spec {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (f : Bool → Bool → Bool) {w₁ w₂ : ℕ}
    (h1 : w₁ < n + gs.length) (h2 : w₂ < n + gs.length) :
    let r := addGate n gs f w₁ w₂
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length = gs.length + 1 ∧
      r.2 < n + r.1.length ∧
      ∀ x : List Bool, x.length = n →
        wireVal r.1 x r.2 = f (wireVal gs x w₁) (wireVal gs x w₂) := by
  refine ⟨⟨[(f, w₁, w₂)], rfl⟩, validGates_snoc hv h1 h2, by simp [addGate], ?_, ?_⟩
  · simp [addGate]
  · intro x hx
    exact wireVal_snoc_last gs (f, w₁, w₂) hx

private def bMux (n : ℕ) (gs : List Gate) (sel a b : ℕ) : List Gate × ℕ :=
  let r₁ := addGate n gs (fun s u => s && u) sel a
  let r₂ := addGate n r₁.1 (fun s v => !s && v) sel b
  addGate n r₂.1 (fun u v => u || v) r₁.2 r₂.2

private lemma bMux_spec {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    {sel a b : ℕ} (hs : sel < n + gs.length) (ha : a < n + gs.length) (hb : b < n + gs.length) :
    let r := bMux n gs sel a b
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length = gs.length + 3 ∧
      r.2 < n + r.1.length ∧
      ∀ x : List Bool, x.length = n →
        wireVal r.1 x r.2 = cond (wireVal gs x sel) (wireVal gs x a) (wireVal gs x b) := by
  dsimp only [bMux]
  have s1 := addGate_spec hv (fun s u => s && u) hs ha
  set r₁ := addGate n gs (fun s u => s && u) sel a
  have hs1 : sel < n + r₁.1.length := by omega
  have hb1 : b < n + r₁.1.length := by omega
  have s2 := addGate_spec s1.2.1 (fun s v => !s && v) hs1 hb1
  set r₂ := addGate n r₁.1 (fun s v => !s && v) sel b
  have hr1_2 : r₁.2 < n + r₂.1.length := by omega
  have s3 := addGate_spec s2.2.1 (fun u v => u || v) hr1_2 s2.2.2.2.1
  refine ⟨extends_trans s1.1 (extends_trans s2.1 s3.1), s3.2.1, by omega, s3.2.2.2.1, ?_⟩
  intro x hx
  rw [s3.2.2.2.2 x hx]
  rw [wireVal_extends s2.1 hx s1.2.2.2.1]
  rw [s1.2.2.2.2 x hx, s2.2.2.2.2 x hx]
  rw [wireVal_extends s1.1 hx hs, wireVal_extends s1.1 hx hb]
  cases wireVal gs x sel <;> cases wireVal gs x a <;> cases wireVal gs x b <;> rfl

private def bOrList (n wFalse : ℕ) : List Gate → List ℕ → List Gate × ℕ
  | gs, [] => (gs, wFalse)
  | gs, w :: ws =>
    let r := bOrList n wFalse gs ws
    addGate n r.1 (fun u v => u || v) w r.2

private lemma bOrList_spec {n wFalse : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + gs.length) :
    let r := bOrList n wFalse gs ws
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length = gs.length + ws.length ∧
      r.2 < n + r.1.length ∧
      ∀ x : List Bool, x.length = n → wireVal gs x wFalse = false →
        wireVal r.1 x r.2 = ws.any (fun w => wireVal gs x w) := by
  induction ws with
  | nil =>
    refine ⟨extends_refl gs, hv, by simp [bOrList], hwf, ?_⟩
    intro x _ hvf
    simpa [bOrList] using hvf
  | cons w ws ih =>
    have hws' : ∀ u ∈ ws, u < n + gs.length := fun u hu => hws u (List.mem_cons_of_mem w hu)
    have hw : w < n + gs.length := hws w List.mem_cons_self
    have s1 := ih hws'
    set r := bOrList n wFalse gs ws
    have hw1 : w < n + r.1.length := by omega
    have s2 := addGate_spec s1.2.1 (fun u v => u || v) hw1 s1.2.2.2.1
    refine ⟨extends_trans s1.1 s2.1, s2.2.1, ?_, s2.2.2.2.1, ?_⟩
    · change (addGate n r.1 (fun u v => u || v) w r.2).1.length = gs.length + (w :: ws).length
      have a1 := s1.2.2.1
      have a2 := s2.2.2.1
      rw [List.length_cons]
      omega
    intro x hx hvf
    dsimp only [bOrList]
    rw [s2.2.2.2.2 x hx, wireVal_extends s1.1 hx hw, s1.2.2.2.2 x hx hvf]
    simp

/-- 按顺序在 `Fin k` 上构造输出向量并累加门列表。 -/
private def buildVec {α : Type*} :
    ∀ (k : ℕ), (Fin k → List Gate → List Gate × α) → List Gate → List Gate × (Fin k → α)
  | 0, _, gs => (gs, Fin.elim0)
  | k + 1, f, gs =>
    let r₁ := buildVec k (fun i => f i.castSucc) gs
    let r₂ := f (Fin.last k) r₁.1
    (r₂.1, Fin.snoc r₁.2 r₂.2)

private lemma buildVec_spec {α : Type*} (n : ℕ) (gs₀ : List Gate) (k : ℕ)
    (P : List Gate → Fin k → α → Prop)
    (hP_mono : ∀ {gs₁ gs₂ i a}, Extends gs₁ gs₂ → P gs₁ i a → P gs₂ i a)
    (B : ℕ) (f : Fin k → List Gate → List Gate × α)
    (hf : ∀ (i : Fin k) (gs : List Gate), Extends gs₀ gs → ValidGates n gs →
      let r := f i gs
      Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + B ∧ P r.1 i r.2)
    {gs : List Gate} (hext₀ : Extends gs₀ gs) (hv : ValidGates n gs) :
    let r := buildVec k f gs
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + k * B ∧
      ∀ i : Fin k, P r.1 i (r.2 i) := by
  induction k generalizing gs with
  | zero =>
    refine ⟨extends_refl gs, hv, by simp [buildVec], fun i => Fin.elim0 i⟩
  | succ k ih =>
    have ih' := ih (fun g i a => P g i.castSucc a)
      (fun hext hp => hP_mono hext hp)
      (fun i => f i.castSucc)
      (fun i g he hg => hf i.castSucc g he hg) hext₀ hv
    set r₁ := buildVec k (fun i => f i.castSucc) gs
    have s₂ := hf (Fin.last k) r₁.1 (extends_trans hext₀ ih'.1) ih'.2.1
    set r₂ := f (Fin.last k) r₁.1
    refine ⟨extends_trans ih'.1 s₂.1, s₂.2.1, ?_, ?_⟩
    · have h1 := ih'.2.2.1
      have h2 := s₂.2.2.1
      calc r₂.1.length ≤ r₁.1.length + B := h2
        _ ≤ gs.length + k * B + B := by omega
        _ = gs.length + (k + 1) * B := by ring
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [buildVec, r₂, r₁, s₂.2.2.2]
      · intro j
        simp only [buildVec, Fin.snoc_castSucc]
        exact hP_mono s₂.1 (ih'.2.2.2 j)

/- ### 第三部分：有限类型的独热编码（One-Hot）门操作 -/

private def OneHotValid (n : ℕ) (gs : List Gate) {m : ℕ} (ws : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, ws i < n + gs.length

private def OneHotVal (gs : List Gate) (x : List Bool) {m : ℕ} (ws : Fin m → ℕ) (v : Fin m) :
    Prop :=
  ∀ i : Fin m, wireVal gs x (ws i) = decide (v = i)

private lemma oneHotValid_extends {n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {m : ℕ} {ws : Fin m → ℕ} (h : OneHotValid n gs₁ ws) : OneHotValid n gs₂ ws := by
  have hle := extends_length_le hext
  intro i
  have hi := h i
  omega

private lemma oneHotVal_extends {n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {x : List Bool} (hx : x.length = n) {m : ℕ} {ws : Fin m → ℕ} {v : Fin m}
    (hv : OneHotValid n gs₁ ws) (hval : OneHotVal gs₁ x ws v) : OneHotVal gs₂ x ws v := by
  intro i
  rw [wireVal_extends hext hx (hv i), hval i]

private def constOneHot (wFalse wTrue : ℕ) {m : ℕ} (c : Fin m) : Fin m → ℕ :=
  fun i => if c = i then wTrue else wFalse

private lemma constOneHot_valid {n wFalse wTrue : ℕ} {gs : List Gate}
    (hf : wFalse < n + gs.length) (ht : wTrue < n + gs.length) {m : ℕ} (c : Fin m) :
    OneHotValid n gs (constOneHot wFalse wTrue c) := by
  intro i
  unfold constOneHot
  split_ifs <;> assumption

private lemma constOneHot_val {wFalse wTrue : ℕ} {gs : List Gate} {x : List Bool}
    (hf : wireVal gs x wFalse = false) (ht : wireVal gs x wTrue = true) {m : ℕ} (c : Fin m) :
    OneHotVal gs x (constOneHot wFalse wTrue c) c := by
  intro i
  unfold constOneHot
  split_ifs with h <;> simp [h, hf, ht]

private def oneHotPred (n wFalse : ℕ) {m : ℕ} (p : Fin m → Bool)
    (gs : List Gate) (ws : Fin m → ℕ) : List Gate × ℕ :=
  bOrList n wFalse gs (((List.finRange m).filter p).map ws)

private lemma oneHotPred_spec {n wFalse : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) {m : ℕ} (p : Fin m → Bool)
    {ws : Fin m → ℕ} (hws : OneHotValid n gs ws) :
    let r := oneHotPred n wFalse p gs ws
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + m ∧
      r.2 < n + r.1.length ∧
      ∀ x : List Bool, x.length = n → wireVal gs x wFalse = false →
        ∀ v : Fin m, OneHotVal gs x ws v → wireVal r.1 x r.2 = p v := by
  dsimp only [oneHotPred]
  have hmem : ∀ w ∈ ((List.finRange m).filter p).map ws, w < n + gs.length := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
    exact hws i
  have s := bOrList_spec hv hwf _ hmem
  have hlen : (((List.finRange m).filter p).map ws).length ≤ m := by
    rw [List.length_map]
    exact (List.length_filter_le p _).trans (by simp)
  refine ⟨s.1, s.2.1, by rw [s.2.2.1]; omega, s.2.2.2.1, ?_⟩
  intro x hx hvf v hval
  rw [s.2.2.2.2 x hx hvf]
  rw [List.any_map]
  cases hpv : p v
  · rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨i, hi, hwi⟩
    rw [List.mem_filter] at hi
    simp only [Function.comp_apply, hval i, decide_eq_true_eq] at hwi
    subst hwi
    rw [hpv] at hi
    exact Bool.noConfusion hi.2
  · rw [List.any_eq_true]
    refine ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, hpv⟩, ?_⟩
    simp [hval v]

private def oneHotMap (n wFalse : ℕ) {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    (gs : List Gate) (ws : Fin m₁ → ℕ) : List Gate × (Fin m₂ → ℕ) :=
  buildVec m₂ (fun j g => oneHotPred n wFalse (fun i => decide (f i = j)) g ws) gs

private lemma oneHotMap_spec {n wFalse : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    {ws : Fin m₁ → ℕ} (hws : OneHotValid n gs ws) :
    let r := oneHotMap n wFalse f gs ws
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + m₂ * m₁ ∧
      OneHotValid n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n → wireVal gs x wFalse = false →
        ∀ v : Fin m₁, OneHotVal gs x ws v → OneHotVal r.1 x r.2 (f v) := by
  let P : List Gate → Fin m₂ → ℕ → Prop := fun g j w =>
    w < n + g.length ∧
    ∀ x : List Bool, x.length = n → wireVal gs x wFalse = false →
      ∀ v : Fin m₁, OneHotVal gs x ws v → wireVal g x w = decide (f v = j)
  have hP_mono : ∀ {g₁ g₂ j w}, Extends g₁ g₂ → P g₁ j w → P g₂ j w := by
    intro g₁ g₂ j w hext hp
    have hle := extends_length_le hext
    refine ⟨by have := hp.1; omega, fun x hx hvf v hval => ?_⟩
    rw [wireVal_extends hext hx hp.1]
    exact hp.2 x hx hvf v hval
  have hbv := buildVec_spec n gs m₂ P hP_mono m₁
    (fun j g => oneHotPred n wFalse (fun i => decide (f i = j)) g ws)
    (fun j g he hg => by
      have hle := extends_length_le he
      have s := oneHotPred_spec hg (wFalse := wFalse) (by omega) (fun i => decide (f i = j)) (oneHotValid_extends he hws)
      refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, ?_⟩
      intro x hx hvf v hval
      exact s.2.2.2.2 x hx (by rw [wireVal_extends he hx hwf]; exact hvf) v
        (oneHotVal_extends he hx hws hval))
    (extends_refl gs) hv
  refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, fun j => (hbv.2.2.2 j).1, ?_⟩
  intro x hx hvf v hval j
  exact (hbv.2.2.2 j).2 x hx hvf v hval

private def oneHotPair (n : ℕ) {m₁ m₂ : ℕ}
    (gs : List Gate) (ws₁ : Fin m₁ → ℕ) (ws₂ : Fin m₂ → ℕ) : List Gate × (Fin (m₁ * m₂) → ℕ) :=
  buildVec (m₁ * m₂) (fun idx g =>
    let p := finProdFinEquiv.symm idx
    addGate n g (fun u v => u && v) (ws₁ p.1) (ws₂ p.2)) gs

private lemma oneHotPair_spec {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    {m₁ m₂ : ℕ} {ws₁ : Fin m₁ → ℕ} {ws₂ : Fin m₂ → ℕ}
    (h1 : OneHotValid n gs ws₁) (h2 : OneHotValid n gs ws₂) :
    let r := oneHotPair n gs ws₁ ws₂
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + m₁ * m₂ ∧
      OneHotValid n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n → ∀ (v₁ : Fin m₁) (v₂ : Fin m₂),
        OneHotVal gs x ws₁ v₁ → OneHotVal gs x ws₂ v₂ →
        OneHotVal r.1 x r.2 (finProdFinEquiv (v₁, v₂)) := by
  let P : List Gate → Fin (m₁ * m₂) → ℕ → Prop := fun g idx w =>
    w < n + g.length ∧
    ∀ x : List Bool, x.length = n → ∀ (v₁ : Fin m₁) (v₂ : Fin m₂),
      OneHotVal gs x ws₁ v₁ → OneHotVal gs x ws₂ v₂ →
      wireVal g x w = decide (finProdFinEquiv (v₁, v₂) = idx)
  have hP_mono : ∀ {g₁ g₂ idx w}, Extends g₁ g₂ → P g₁ idx w → P g₂ idx w := by
    intro g₁ g₂ idx w hext hp
    have hle := extends_length_le hext
    refine ⟨by have := hp.1; omega, fun x hx v₁ v₂ hv₁ hv₂ => ?_⟩
    rw [wireVal_extends hext hx hp.1]
    exact hp.2 x hx v₁ v₂ hv₁ hv₂
  have hbv := buildVec_spec n gs (m₁ * m₂) P hP_mono 1
    (fun idx g =>
      let p := finProdFinEquiv.symm idx
      addGate n g (fun u v => u && v) (ws₁ p.1) (ws₂ p.2))
    (fun idx g he hg => by
      have h1' := oneHotValid_extends he h1
      have h2' := oneHotValid_extends he h2
      set p := finProdFinEquiv.symm idx
      have s := addGate_spec hg (fun u v => u && v) (h1' p.1) (h2' p.2)
      refine ⟨s.1, s.2.1, by dsimp only; omega, s.2.2.2.1, ?_⟩
      intro x hx v₁ v₂ hv₁ hv₂
      rw [s.2.2.2.2 x hx]
      rw [oneHotVal_extends he hx h1 hv₁ p.1, oneHotVal_extends he hx h2 hv₂ p.2]
      have heq : (v₁ = p.1 ∧ v₂ = p.2) ↔ finProdFinEquiv (v₁, v₂) = idx := by
        rw [← Equiv.eq_symm_apply, Prod.ext_iff]
      by_cases h : v₁ = p.1 ∧ v₂ = p.2
      · rw [decide_eq_true h.1, decide_eq_true h.2, decide_eq_true (heq.mp h)]; rfl
      · have hne : finProdFinEquiv (v₁, v₂) ≠ idx := fun e => h (heq.mpr e)
        by_cases ha : v₁ = p.1
        · have hb : v₂ ≠ p.2 := fun e => h ⟨ha, e⟩
          rw [decide_eq_true ha, decide_eq_false hb, decide_eq_false hne]; rfl
        · rw [decide_eq_false ha, decide_eq_false hne]; rfl)
    (extends_refl gs) hv
  refine ⟨hbv.1, hbv.2.1, by simpa [oneHotPair] using hbv.2.2.1, fun i => (hbv.2.2.2 i).1, ?_⟩
  intro x hx v₁ v₂ hv₁ hv₂ i
  exact (hbv.2.2.2 i).2 x hx v₁ v₂ hv₁ hv₂

private def oneHotMap2 (n wFalse : ℕ) {m₁ m₂ m₃ : ℕ} (f : Fin m₁ → Fin m₂ → Fin m₃)
    (gs : List Gate) (ws₁ : Fin m₁ → ℕ) (ws₂ : Fin m₂ → ℕ) : List Gate × (Fin m₃ → ℕ) :=
  let r₁ := oneHotPair n gs ws₁ ws₂
  oneHotMap n wFalse (fun idx => let p := finProdFinEquiv.symm idx; f p.1 p.2) r₁.1 r₁.2

private lemma oneHotMap2_spec {n wFalse : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) {m₁ m₂ m₃ : ℕ} (f : Fin m₁ → Fin m₂ → Fin m₃)
    {ws₁ : Fin m₁ → ℕ} {ws₂ : Fin m₂ → ℕ}
    (h1 : OneHotValid n gs ws₁) (h2 : OneHotValid n gs ws₂) :
    let r := oneHotMap2 n wFalse f gs ws₁ ws₂
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + (m₃ + 1) * (m₁ * m₂) ∧
      OneHotValid n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n → wireVal gs x wFalse = false →
        ∀ (v₁ : Fin m₁) (v₂ : Fin m₂), OneHotVal gs x ws₁ v₁ → OneHotVal gs x ws₂ v₂ →
        OneHotVal r.1 x r.2 (f v₁ v₂) := by
  dsimp only [oneHotMap2]
  have s1 := oneHotPair_spec hv h1 h2
  set r₁ := oneHotPair n gs ws₁ ws₂
  have hle1 := extends_length_le s1.1
  have s2 := oneHotMap_spec s1.2.1 (wFalse := wFalse) (by omega)
    (fun idx => let p := finProdFinEquiv.symm idx; f p.1 p.2) s1.2.2.2.1
  refine ⟨extends_trans s1.1 s2.1, s2.2.1, ?_, s2.2.2.2.1, ?_⟩
  · have a1 := s1.2.2.1
    have a2 := s2.2.2.1
    calc _ ≤ r₁.1.length + m₃ * (m₁ * m₂) := a2
      _ ≤ gs.length + m₁ * m₂ + m₃ * (m₁ * m₂) := by omega
      _ = gs.length + (m₃ + 1) * (m₁ * m₂) := by ring
  · intro x hx hvf v₁ v₂ hv₁ hv₂
    have hvf1 : wireVal r₁.1 x wFalse = false := by
      rw [wireVal_extends s1.1 hx hwf]; exact hvf
    have hpair := s1.2.2.2.2 x hx v₁ v₂ hv₁ hv₂
    simpa using s2.2.2.2.2 x hx hvf1 (finProdFinEquiv (v₁, v₂)) hpair

private def oneHotMux (n : ℕ) {m : ℕ} (sel : ℕ)
    (gs : List Gate) (ws₁ ws₂ : Fin m → ℕ) : List Gate × (Fin m → ℕ) :=
  buildVec m (fun i g => bMux n g sel (ws₁ i) (ws₂ i)) gs

/-- 单边语义版独热选择器：仅要求被选中的那一路满足 `OneHotVal`。 -/
private lemma oneHotMux_spec {n : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    {m : ℕ} {sel : ℕ} (hs : sel < n + gs.length)
    {ws₁ ws₂ : Fin m → ℕ} (h1 : OneHotValid n gs ws₁) (h2 : OneHotValid n gs ws₂) :
    let r := oneHotMux n sel gs ws₁ ws₂
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + m * 3 ∧
      OneHotValid n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n →
        (∀ v₁ : Fin m, wireVal gs x sel = true → OneHotVal gs x ws₁ v₁ → OneHotVal r.1 x r.2 v₁) ∧
        (∀ v₂ : Fin m, wireVal gs x sel = false → OneHotVal gs x ws₂ v₂ → OneHotVal r.1 x r.2 v₂) := by
  let P : List Gate → Fin m → ℕ → Prop := fun g i w =>
    w < n + g.length ∧
    ∀ x : List Bool, x.length = n →
      (∀ v₁ : Fin m, wireVal gs x sel = true → OneHotVal gs x ws₁ v₁ → wireVal g x w = decide (v₁ = i)) ∧
      (∀ v₂ : Fin m, wireVal gs x sel = false → OneHotVal gs x ws₂ v₂ → wireVal g x w = decide (v₂ = i))
  have hP_mono : ∀ {g₁ g₂ i w}, Extends g₁ g₂ → P g₁ i w → P g₂ i w := by
    intro g₁ g₂ i w hext hp
    have hle := extends_length_le hext
    refine ⟨by have := hp.1; omega, fun x hx => ⟨fun v₁ ht hv₁ => ?_, fun v₂ hf hv₂ => ?_⟩⟩
    · rw [wireVal_extends hext hx hp.1]; exact (hp.2 x hx).1 v₁ ht hv₁
    · rw [wireVal_extends hext hx hp.1]; exact (hp.2 x hx).2 v₂ hf hv₂
  have hbv := buildVec_spec n gs m P hP_mono 3
    (fun i g => bMux n g sel (ws₁ i) (ws₂ i))
    (fun i g he hg => by
      have hle := extends_length_le he
      have s := bMux_spec hg (sel := sel) (by omega) (oneHotValid_extends he h1 i) (oneHotValid_extends he h2 i)
      refine ⟨s.1, s.2.1, by omega, s.2.2.2.1, ?_⟩
      intro x hx
      constructor
      · intro v₁ ht hv₁
        rw [s.2.2.2.2 x hx, wireVal_extends he hx hs, ht, Bool.cond_true,
          oneHotVal_extends he hx h1 hv₁ i]
      · intro v₂ hf hv₂
        rw [s.2.2.2.2 x hx, wireVal_extends he hx hs, hf, Bool.cond_false,
          oneHotVal_extends he hx h2 hv₂ i])
    (extends_refl gs) hv
  refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, fun i => (hbv.2.2.2 i).1, ?_⟩
  intro x hx
  exact ⟨fun v₁ ht hv₁ i => ((hbv.2.2.2 i).2 x hx).1 v₁ ht hv₁,
         fun v₂ hf hv₂ i => ((hbv.2.2.2 i).2 x hx).2 v₂ hf hv₂⟩

/- ### 第四部分：FinTM2 的可达有限字母表、步长上界与全步进函数 -/

private noncomputable def stmtSyms (tm : FinTM2) (k : tm.K) : tm.Stmt → Finset (tm.Γ k)
  | .push k' f q =>
    (if h : k' = k then Finset.univ.image (fun v : tm.σ => h ▸ f v) else ∅) ∪ stmtSyms tm k q
  | .peek _ _ q => stmtSyms tm k q
  | .pop _ _ q => stmtSyms tm k q
  | .load _ q => stmtSyms tm k q
  | .branch _ q₁ q₂ => stmtSyms tm k q₁ ∪ stmtSyms tm k q₂
  | .goto _ => ∅
  | .halt => ∅

private lemma stmtSyms_push_right (tm : FinTM2) (k k' : tm.K) (f : tm.σ → tm.Γ k') (q : tm.Stmt) :
    stmtSyms tm k q ⊆ stmtSyms tm k (.push k' f q) := by
  simp only [stmtSyms]
  exact Finset.subset_union_right

private lemma stmtSyms_push_mem (tm : FinTM2) (k : tm.K) (f : tm.σ → tm.Γ k) (q : tm.Stmt)
    (v : tm.σ) : f v ∈ stmtSyms tm k (.push k f q) := by
  change f v ∈ (if h : k = k then Finset.univ.image (fun v : tm.σ => h ▸ f v) else ∅) ∪ stmtSyms tm k q
  rw [Finset.mem_union]
  left
  rw [dif_pos rfl]
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

private lemma stmtSyms_branch_left (tm : FinTM2) (k : tm.K) (f : tm.σ → Bool) (q₁ q₂ : tm.Stmt) :
    stmtSyms tm k q₁ ⊆ stmtSyms tm k (.branch f q₁ q₂) := by
  simp only [stmtSyms]
  exact Finset.subset_union_left

private lemma stmtSyms_branch_right (tm : FinTM2) (k : tm.K) (f : tm.σ → Bool) (q₁ q₂ : tm.Stmt) :
    stmtSyms tm k q₂ ⊆ stmtSyms tm k (.branch f q₁ q₂) := by
  simp only [stmtSyms]
  exact Finset.subset_union_right

private noncomputable def reachSym (M : TM2ComputableAux Bool Bool) (k : M.tm.K) :
    Finset (M.tm.Γ k) :=
  (Finset.univ.biUnion fun l : M.tm.Λ => stmtSyms M.tm k (M.tm.m l)) ∪
  (if h : k = M.tm.k₀ then Finset.univ.image (fun b : Bool => h ▸ M.inputAlphabet.symm b) else ∅) ∪
  (if h : k = M.tm.k₁ then Finset.univ.image (fun b : Bool => h ▸ M.outputAlphabet.symm b) else ∅)

private lemma input_mem_reachSym (M : TM2ComputableAux Bool Bool) (b : Bool) :
    M.inputAlphabet.symm b ∈ reachSym M M.tm.k₀ := by
  unfold reachSym
  rw [Finset.mem_union, Finset.mem_union]
  left; right
  rw [dif_pos rfl]
  exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩

private lemma output_mem_reachSym (M : TM2ComputableAux Bool Bool) (b : Bool) :
    M.outputAlphabet.symm b ∈ reachSym M M.tm.k₁ := by
  unfold reachSym
  rw [Finset.mem_union]
  right
  rw [dif_pos rfl]
  exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩

private lemma stmtSyms_m_subset_reachSym (M : TM2ComputableAux Bool Bool) (l : M.tm.Λ)
    (k : M.tm.K) : stmtSyms M.tm k (M.tm.m l) ⊆ reachSym M k := by
  intro y hy
  unfold reachSym
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hy⟩

private def AllIn (M : TM2ComputableAux Bool Bool) (S : ∀ k, List (M.tm.Γ k)) : Prop :=
  ∀ k, ∀ y ∈ S k, y ∈ reachSym M k

private def stmtPushes {tm : FinTM2} : tm.Stmt → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private noncomputable def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => stmtPushes (tm.m l))

private def stmtSize {tm : FinTM2} : tm.Stmt → ℕ
  | .push _ _ q => stmtSize q + 1
  | .peek _ _ q => stmtSize q + 1
  | .pop _ _ q => stmtSize q + 1
  | .load _ q => stmtSize q + 1
  | .branch _ q₁ q₂ => stmtSize q₁ + stmtSize q₂ + 2
  | .goto _ => 1
  | .halt => 1

private lemma stepAux_preserves (M : TM2ComputableAux Bool Bool) (q : M.tm.Stmt)
    (hq : ∀ k, stmtSyms M.tm k q ⊆ reachSym M k)
    (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) (hS : AllIn M S) :
    AllIn M (TM2.stepAux q v S).stk ∧
      ∀ k, ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k₀ f q ih =>
    have hq' : ∀ k, stmtSyms M.tm k q ⊆ reachSym M k := fun k =>
      Finset.Subset.trans (stmtSyms_push_right M.tm k k₀ f q) (hq k)
    have hfk : f v ∈ reachSym M k₀ := hq k₀ (stmtSyms_push_mem M.tm k₀ f q v)
    have hS' : AllIn M (Function.update S k₀ (f v :: S k₀)) := by
      intro k y hy
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.update_self, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hfk
        · exact hS k y hy
      · rw [Function.update_of_ne hk] at hy
        exact hS k y hy
    obtain ⟨h1, h2⟩ := ih hq' v _ hS'
    refine ⟨h1, fun k => ?_⟩
    have hk2 := h2 k
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.length_cons] at hk2
      simp only [TM2.stepAux, stmtPushes]
      omega
    · rw [Function.update_of_ne hk] at hk2
      simp only [TM2.stepAux, stmtPushes]
      omega
  | peek k₀ f q ih =>
    exact ih hq (f v (S k₀).head?) S hS
  | pop k₀ f q ih =>
    have hS' : AllIn M (Function.update S k₀ (S k₀).tail) := by
      intro k y hy
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.update_self] at hy
        exact hS k y (List.mem_of_mem_tail hy)
      · rw [Function.update_of_ne hk] at hy
        exact hS k y hy
    obtain ⟨h1, h2⟩ := ih hq (f v (S k₀).head?) _ hS'
    refine ⟨h1, fun k => ?_⟩
    have hk2 := h2 k
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.length_tail] at hk2
      simp only [TM2.stepAux, stmtPushes]
      omega
    · rw [Function.update_of_ne hk] at hk2
      exact hk2
  | load a q ih =>
    exact ih hq (a v) S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hq₁ : ∀ k, stmtSyms M.tm k q₁ ⊆ reachSym M k := fun k =>
      Finset.Subset.trans (stmtSyms_branch_left M.tm k f q₁ q₂) (hq k)
    have hq₂ : ∀ k, stmtSyms M.tm k q₂ ⊆ reachSym M k := fun k =>
      Finset.Subset.trans (stmtSyms_branch_right M.tm k f q₁ q₂) (hq k)
    cases hfv : f v
    · obtain ⟨h1, h2⟩ := ih₂ hq₂ v S hS
      refine ⟨by simpa [TM2.stepAux, hfv] using h1, fun k => ?_⟩
      simp only [TM2.stepAux, hfv, Bool.cond_false, stmtPushes]
      exact (h2 k).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · obtain ⟨h1, h2⟩ := ih₁ hq₁ v S hS
      refine ⟨by simpa [TM2.stepAux, hfv] using h1, fun k => ?_⟩
      simp only [TM2.stepAux, hfv, Bool.cond_true, stmtPushes]
      exact (h2 k).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    exact ⟨hS, fun k => by simp [TM2.stepAux, stmtPushes]⟩
  | halt =>
    exact ⟨hS, fun k => by simp [TM2.stepAux, stmtPushes]⟩

private def stepTotal (tm : FinTM2) (c : tm.Cfg) : tm.Cfg :=
  match tm.step c with
  | some c' => c'
  | none => c

private lemma stepTotal_haltList (tm : FinTM2) (out : List (tm.Γ tm.k₁)) :
    stepTotal tm (haltList tm out) = haltList tm out := by
  rfl

private lemma iterate_stepTotal_haltList (tm : FinTM2) (out : List (tm.Γ tm.k₁)) (k : ℕ) :
    (stepTotal tm)^[k] (haltList tm out) = haltList tm out := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stepTotal_haltList]

private lemma iterate_stepTotal_of_bind (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[s] (some c) = some c') :
    (stepTotal tm)^[s] c = c' := by
  induction s generalizing c with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    exact Option.some.inj h
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h
    rw [Function.iterate_succ_apply]
    have hbind : flip bind tm.step (some c) = tm.step c := rfl
    rw [hbind] at h
    cases hstep : tm.step c with
    | none =>
      rw [hstep] at h
      have hnone : ∀ k, (flip bind tm.step)^[k] (none : Option tm.Cfg) = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply]
          exact ihk
      rw [hnone s] at h
      cases h
    | some c₁ =>
      rw [hstep] at h
      have htot : stepTotal tm c = c₁ := by unfold stepTotal; rw [hstep]
      rw [htot]
      exact ih c₁ h

private lemma evalsToInTime_stepTotal (tm : FinTM2) {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm l (some out) T) :
    (stepTotal tm)^[T] (initList tm l) = haltList tm out := by
  have h1 := iterate_stepTotal_of_bind tm h.steps (initList tm l) (haltList tm out) h.evals_in_steps
  have hle : h.steps ≤ T := h.steps_le_m
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, h1, iterate_stepTotal_haltList]

private lemma stepTotal_preserves (M : TM2ComputableAux Bool Bool) (c : M.tm.Cfg)
    (hAll : AllIn M c.stk) :
    AllIn M (stepTotal M.tm c).stk ∧
      ∀ k, ((stepTotal M.tm c).stk k).length ≤ (c.stk k).length + maxPushes M.tm := by
  cases hl : c.l with
  | none =>
    have hstep : stepTotal M.tm c = c := by
      cases c with
      | mk cl cv cs =>
        simp only at hl
        subst hl
        rfl
    rw [hstep]
    exact ⟨hAll, fun k => Nat.le_add_right _ _⟩
  | some l =>
    have hstep : stepTotal M.tm c = TM2.stepAux (M.tm.m l) c.var c.stk := by
      cases c with
      | mk cl cv cs =>
        simp only at hl
        subst hl
        rfl
    rw [hstep]
    obtain ⟨h1, h2⟩ := stepAux_preserves M (M.tm.m l) (stmtSyms_m_subset_reachSym M l) c.var c.stk hAll
    refine ⟨h1, fun k => (h2 k).trans (Nat.add_le_add_left ?_ _)⟩
    exact Finset.le_sup (f := fun l' : M.tm.Λ => stmtPushes (M.tm.m l')) (Finset.mem_univ l)

private lemma iterate_stepTotal_preserves (M : TM2ComputableAux Bool Bool)
    (l : List Bool) (t : ℕ) :
    let inp := l.map M.inputAlphabet.symm
    let cfg := (stepTotal M.tm)^[t] (initList M.tm inp)
    AllIn M cfg.stk ∧ ∀ k, (cfg.stk k).length ≤ l.length + t * maxPushes M.tm := by
  induction t with
  | zero =>
    dsimp only
    rw [Function.iterate_zero_apply]
    refine ⟨?_, ?_⟩
    · intro k y hy
      simp only [initList] at hy
      split_ifs at hy with hk
      · subst hk
        change y ∈ l.map M.inputAlphabet.symm at hy
        rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
        exact input_mem_reachSym M b
      · simp at hy
    · intro k
      simp only [initList]
      split_ifs with hk
      · subst hk
        simp
      · simp
  | succ t ih =>
    dsimp only at ih ⊢
    obtain ⟨hAll, hLen⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := stepTotal_preserves M _ hAll
    refine ⟨h1, fun k => ?_⟩
    have a1 := hLen k
    have a2 := h2 k
    calc _ ≤ _ + maxPushes M.tm := a2
      _ ≤ l.length + t * maxPushes M.tm + maxPushes M.tm := by omega
      _ = l.length + (t + 1) * maxPushes M.tm := by ring

/- ### 第五部分：TM2 配置的独热电路编译 -/

section CompileTM2

variable (M : TM2ComputableAux Bool Bool)

private abbrev Cell (k : M.tm.K) := Option { y : M.tm.Γ k // y ∈ reachSym M k }

private noncomputable def K_card : ℕ := Fintype.card M.tm.K
private noncomputable def L_card : ℕ := Fintype.card (Option M.tm.Λ)
private noncomputable def S_card : ℕ := Fintype.card M.tm.σ
private noncomputable def C_card (k : M.tm.K) : ℕ := Fintype.card (Cell M k)
private noncomputable def C_max : ℕ := Finset.univ.sup (C_card M) + 1

private noncomputable def eK : M.tm.K ≃ Fin (K_card M) := Fintype.equivFin M.tm.K
private noncomputable def eL : Option M.tm.Λ ≃ Fin (L_card M) := Fintype.equivFin (Option M.tm.Λ)
private noncomputable def eS : M.tm.σ ≃ Fin (S_card M) := Fintype.equivFin M.tm.σ
private noncomputable def eCell (k : M.tm.K) : Cell M k ≃ Fin (C_card M k) :=
  Fintype.equivFin (Cell M k)

private lemma C_card_le_C_max (k : M.tm.K) : C_card M k ≤ C_max M :=
  (Finset.le_sup (f := C_card M) (Finset.mem_univ k)).trans (Nat.le_succ _)

private noncomputable def cellOf (k : M.tm.K) (o : Option (M.tm.Γ k)) : Cell M k :=
  match o with
  | none => none
  | some y => if hy : y ∈ reachSym M k then some ⟨y, hy⟩ else none

private lemma cellOf_map_val {k : M.tm.K} {xs : List (M.tm.Γ k)}
    (hxs : ∀ y ∈ xs, y ∈ reachSym M k) :
    (cellOf M k xs[0]?).map Subtype.val = xs.head? := by
  cases xs with
  | nil => simp [cellOf]
  | cons y ys =>
    have hy : y ∈ reachSym M k := hxs y List.mem_cons_self
    simp [cellOf, hy]

/-- 某一时刻 TM2 配置对应的独热导线集合。 -/
private structure CfgWires (M_cap : ℕ) where
  lW : Fin (L_card M) → ℕ
  vW : Fin (S_card M) → ℕ
  sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ

private def CfgValid {M_cap : ℕ} (n : ℕ) (gs : List Gate) (cw : CfgWires M M_cap) : Prop :=
  OneHotValid n gs cw.lW ∧ OneHotValid n gs cw.vW ∧
    ∀ (k : M.tm.K) (j : Fin M_cap), OneHotValid n gs (cw.sW k j)

private def StkValid {M_cap : ℕ} (n : ℕ) (gs : List Gate)
    (sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ) : Prop :=
  ∀ (k : M.tm.K) (j : Fin M_cap), OneHotValid n gs (sW k j)

private def StkVal {M_cap : ℕ} (gs : List Gate) (x : List Bool)
    (sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ) (S : ∀ k, List (M.tm.Γ k)) : Prop :=
  ∀ (k : M.tm.K) (j : Fin M_cap), OneHotVal gs x (sW k j) (eCell M k (cellOf M k (S k)[j.val]?))

private def CfgVal {M_cap : ℕ} (gs : List Gate) (x : List Bool)
    (cw : CfgWires M M_cap) (cfg : M.tm.Cfg) : Prop :=
  OneHotVal gs x cw.lW (eL M cfg.l) ∧ OneHotVal gs x cw.vW (eS M cfg.var) ∧
    StkVal M gs x cw.sW cfg.stk

private lemma cfgValid_extends {M_cap n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {cw : CfgWires M M_cap} (hv : CfgValid M n gs₁ cw) : CfgValid M n gs₂ cw :=
  ⟨oneHotValid_extends hext hv.1, oneHotValid_extends hext hv.2.1,
    fun k j => oneHotValid_extends hext (hv.2.2 k j)⟩

private lemma stkValid_extends {M_cap n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ} (hv : StkValid M n gs₁ sW) :
    StkValid M n gs₂ sW :=
  fun k j => oneHotValid_extends hext (hv k j)

private lemma stkVal_extends {M_cap n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {x : List Bool} (hx : x.length = n)
    {sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ} {S : ∀ k, List (M.tm.Γ k)}
    (hv : StkValid M n gs₁ sW) (hval : StkVal M gs₁ x sW S) : StkVal M gs₂ x sW S :=
  fun k j => oneHotVal_extends hext hx (hv k j) (hval k j)

private lemma cfgVal_extends {M_cap n : ℕ} {gs₁ gs₂ : List Gate} (hext : Extends gs₁ gs₂)
    {x : List Bool} (hx : x.length = n) {cw : CfgWires M M_cap} {cfg : M.tm.Cfg}
    (hv : CfgValid M n gs₁ cw) (hval : CfgVal M gs₁ x cw cfg) : CfgVal M gs₂ x cw cfg :=
  ⟨oneHotVal_extends hext hx hv.1 hval.1,
   oneHotVal_extends hext hx hv.2.1 hval.2.1,
   stkVal_extends M hext hx hv.2.2 hval.2.2⟩

/-- 单个栈的多路选择器（单边语义）。 -/
private noncomputable def oneStackMux {M_cap : ℕ} (n sel : ℕ) (k : M.tm.K)
    (gs : List Gate) (s₁ s₂ : Fin M_cap → Fin (C_card M k) → ℕ) :
    List Gate × (Fin M_cap → Fin (C_card M k) → ℕ) :=
  buildVec M_cap (fun j g => oneHotMux n sel g (s₁ j) (s₂ j)) gs

private lemma oneStackMux_spec {M_cap n sel : ℕ} (k : M.tm.K)
    {gs : List Gate} (hv : ValidGates n gs) (hs : sel < n + gs.length)
    {s₁ s₂ : Fin M_cap → Fin (C_card M k) → ℕ}
    (h1 : ∀ j, OneHotValid n gs (s₁ j)) (h2 : ∀ j, OneHotValid n gs (s₂ j)) :
    let r := oneStackMux M n sel k gs s₁ s₂
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + M_cap * (C_max M * 3) ∧
      (∀ j, OneHotValid n r.1 (r.2 j)) ∧
      ∀ x : List Bool, x.length = n →
        (∀ L₁ : List (M.tm.Γ k), wireVal gs x sel = true →
          (∀ j : Fin M_cap, OneHotVal gs x (s₁ j) (eCell M k (cellOf M k L₁[j.val]?))) →
          ∀ j : Fin M_cap, OneHotVal r.1 x (r.2 j) (eCell M k (cellOf M k L₁[j.val]?))) ∧
        (∀ L₂ : List (M.tm.Γ k), wireVal gs x sel = false →
          (∀ j : Fin M_cap, OneHotVal gs x (s₂ j) (eCell M k (cellOf M k L₂[j.val]?))) →
          ∀ j : Fin M_cap, OneHotVal r.1 x (r.2 j) (eCell M k (cellOf M k L₂[j.val]?))) := by
  let P : List Gate → Fin M_cap → (Fin (C_card M k) → ℕ) → Prop := fun g j w =>
    OneHotValid n g w ∧
    ∀ x : List Bool, x.length = n →
      (∀ L₁ : List (M.tm.Γ k), wireVal gs x sel = true →
        OneHotVal gs x (s₁ j) (eCell M k (cellOf M k L₁[j.val]?)) →
        OneHotVal g x w (eCell M k (cellOf M k L₁[j.val]?))) ∧
      (∀ L₂ : List (M.tm.Γ k), wireVal gs x sel = false →
        OneHotVal gs x (s₂ j) (eCell M k (cellOf M k L₂[j.val]?)) →
        OneHotVal g x w (eCell M k (cellOf M k L₂[j.val]?)))
  have hP_mono : ∀ {g₁ g₂ j w}, Extends g₁ g₂ → P g₁ j w → P g₂ j w := by
    intro g₁ g₂ j w hext hp
    refine ⟨oneHotValid_extends hext hp.1, fun x hx => ⟨fun L₁ ht hL₁ => ?_, fun L₂ hf hL₂ => ?_⟩⟩
    · exact oneHotVal_extends hext hx hp.1 ((hp.2 x hx).1 L₁ ht hL₁)
    · exact oneHotVal_extends hext hx hp.1 ((hp.2 x hx).2 L₂ hf hL₂)
  have hbv := buildVec_spec n gs M_cap P hP_mono (C_max M * 3)
    (fun j g => oneHotMux n sel g (s₁ j) (s₂ j))
    (fun j g he hg => by
      have hle := extends_length_le he
      have s := oneHotMux_spec hg (sel := sel) (by omega)
        (oneHotValid_extends he (h1 j)) (oneHotValid_extends he (h2 j))
      have hcm := C_card_le_C_max M k
      refine ⟨s.1, s.2.1, by have := s.2.2.1; nlinarith, s.2.2.2.1, ?_⟩
      intro x hx
      have hsel : wireVal g x sel = wireVal gs x sel := wireVal_extends he hx hs
      refine ⟨fun L₁ ht hL₁ => ?_, fun L₂ hf hL₂ => ?_⟩
      · exact (s.2.2.2.2 x hx).1 _ (by rw [hsel, ht]) (oneHotVal_extends he hx (h1 j) hL₁)
      · exact (s.2.2.2.2 x hx).2 _ (by rw [hsel, hf]) (oneHotVal_extends he hx (h2 j) hL₂))
    (extends_refl gs) hv
  refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, fun j => (hbv.2.2.2 j).1, ?_⟩
  intro x hx
  exact ⟨fun L₁ ht hL₁ j => ((hbv.2.2.2 j).2 x hx).1 L₁ ht (hL₁ j),
         fun L₂ hf hL₂ j => ((hbv.2.2.2 j).2 x hx).2 L₂ hf (hL₂ j)⟩

/-- 对前 `i` 个栈索引依次执行多路选择，用 `Function.update` 更新栈导线映射（避免依赖类型搬运）。 -/
private noncomputable def muxAllStacks {M_cap : ℕ} (n sel : ℕ)
    (s₁ s₂ : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ) :
    ∀ (i : ℕ), i ≤ K_card M → List Gate →
      (∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ) →
      List Gate × (∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ)
  | 0, _, g, acc => (g, acc)
  | i + 1, hi, g, acc =>
    let rPrev := muxAllStacks n sel s₁ s₂ i (by omega) g acc
    let k := (eK M).symm ⟨i, hi⟩
    let rK := oneStackMux M n sel k rPrev.1 (s₁ k) (s₂ k)
    (rK.1, Function.update rPrev.2 k rK.2)

/-- 整个配置（标签、状态与全部栈）的 2 选 1 多路选择器（单边语义）。 -/
private noncomputable def cfgMux {M_cap : ℕ} (n sel : ℕ)
    (gs : List Gate) (cw₁ cw₂ : CfgWires M M_cap) : List Gate × CfgWires M M_cap :=
  let rL := oneHotMux n sel gs cw₁.lW cw₂.lW
  let rV := oneHotMux n sel rL.1 cw₁.vW cw₂.vW
  let rS := muxAllStacks M n sel cw₁.sW cw₂.sW (K_card M) le_rfl rV.1 cw₁.sW
  (rS.1, ⟨rL.2, rV.2, rS.2⟩)

private noncomputable def muxCost (M_cap : ℕ) : ℕ :=
  L_card M * 3 + S_card M * 3 + K_card M * (M_cap * (C_max M * 3))

private lemma cfgMux_spec {M_cap n sel : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (hs : sel < n + gs.length) {cw₁ cw₂ : CfgWires M M_cap}
    (h1 : CfgValid M n gs cw₁) (h2 : CfgValid M n gs cw₂) :
    let r := cfgMux M n sel gs cw₁ cw₂
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + muxCost M M_cap ∧
      CfgValid M n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n →
        (∀ c₁ : M.tm.Cfg, wireVal gs x sel = true → CfgVal M gs x cw₁ c₁ → CfgVal M r.1 x r.2 c₁) ∧
        (∀ c₂ : M.tm.Cfg, wireVal gs x sel = false → CfgVal M gs x cw₂ c₂ → CfgVal M r.1 x r.2 c₂) := by
  dsimp only [cfgMux]
  have sL := oneHotMux_spec hv hs h1.1 h2.1
  set rL := oneHotMux n sel gs cw₁.lW cw₂.lW
  have hleL := extends_length_le sL.1
  have sV := oneHotMux_spec sL.2.1 (sel := sel) (by omega)
    (oneHotValid_extends sL.1 h1.2.1) (oneHotValid_extends sL.1 h2.2.1)
  set rV := oneHotMux n sel rL.1 cw₁.vW cw₂.vW
  have hextLV : Extends gs rV.1 := extends_trans sL.1 sV.1
  have hS_loop : ∀ (i : ℕ) (hi : i ≤ K_card M),
      let r := muxAllStacks M n sel cw₁.sW cw₂.sW i hi rV.1 cw₁.sW
      Extends rV.1 r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ rV.1.length + i * (M_cap * (C_max M * 3)) ∧
        StkValid M n r.1 r.2 ∧
        ∀ (k : M.tm.K), (eK M k).val < i →
          ∀ x : List Bool, x.length = n →
            (∀ c₁ : M.tm.Cfg, wireVal gs x sel = true → CfgVal M gs x cw₁ c₁ →
              ∀ j : Fin M_cap, OneHotVal r.1 x (r.2 k j) (eCell M k (cellOf M k (c₁.stk k)[j.val]?))) ∧
            (∀ c₂ : M.tm.Cfg, wireVal gs x sel = false → CfgVal M gs x cw₂ c₂ →
              ∀ j : Fin M_cap, OneHotVal r.1 x (r.2 k j) (eCell M k (cellOf M k (c₂.stk k)[j.val]?))) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨extends_refl rV.1, sV.2.1, by simp [muxAllStacks],
        stkValid_extends M hextLV h1.2.2, fun k hk => by omega⟩
    | succ i ih =>
      intro hi
      have sPrev := ih (by omega)
      set rPrev := muxAllStacks M n sel cw₁.sW cw₂.sW i (by omega) rV.1 cw₁.sW
      set k₀ := (eK M).symm ⟨i, hi⟩
      have he0 : Extends gs rPrev.1 := extends_trans hextLV sPrev.1
      have hle0 := extends_length_le he0
      have sK := oneStackMux_spec M k₀ sPrev.2.1 (sel := sel) (by omega)
        (fun j => oneHotValid_extends he0 (h1.2.2 k₀ j))
        (fun j => oneHotValid_extends he0 (h2.2.2 k₀ j))
      set rK := oneStackMux M n sel k₀ rPrev.1 (cw₁.sW k₀) (cw₂.sW k₀)
      refine ⟨extends_trans sPrev.1 sK.1, sK.2.1, ?_, ?_, ?_⟩
      · have a1 := sPrev.2.2.1
        have a2 := sK.2.2.1
        calc rK.1.length ≤ rPrev.1.length + M_cap * (C_max M * 3) := a2
          _ ≤ rV.1.length + i * (M_cap * (C_max M * 3)) + M_cap * (C_max M * 3) := by omega
          _ = rV.1.length + (i + 1) * (M_cap * (C_max M * 3)) := by ring
      · intro k j
        change OneHotValid n rK.1 (Function.update rPrev.2 k₀ rK.2 k j)
        by_cases hk : k = k₀
        · subst hk
          rw [Function.update_self]
          exact sK.2.2.2.1 j
        · rw [Function.update_of_ne hk]
          exact oneHotValid_extends sK.1 (sPrev.2.2.2.1 k j)
      · intro k hk x hx
        by_cases hkeq : k = k₀
        · subst hkeq
          have hsel : wireVal rPrev.1 x sel = wireVal gs x sel := wireVal_extends he0 hx hs
          refine ⟨fun c₁ ht hc₁ j => ?_, fun c₂ hf hc₂ j => ?_⟩
          · change OneHotVal rK.1 x (Function.update rPrev.2 k₀ rK.2 k₀ j) _
            rw [Function.update_self]
            exact (sK.2.2.2.2 x hx).1 (c₁.stk k₀) (by rw [hsel, ht])
              (fun j' => oneHotVal_extends he0 hx (h1.2.2 k₀ j') (hc₁.2.2 k₀ j')) j
          · change OneHotVal rK.1 x (Function.update rPrev.2 k₀ rK.2 k₀ j) _
            rw [Function.update_self]
            exact (sK.2.2.2.2 x hx).2 (c₂.stk k₀) (by rw [hsel, hf])
              (fun j' => oneHotVal_extends he0 hx (h2.2.2 k₀ j') (hc₂.2.2 k₀ j')) j
        · have hne_val : (eK M k).val ≠ i := by
            intro hev
            apply hkeq
            have hfin : eK M k = ⟨i, hi⟩ := Fin.ext hev
            dsimp only [k₀]
            rw [← hfin, Equiv.symm_apply_apply]
          have hklt : (eK M k).val < i := by omega
          refine ⟨fun c₁ ht hc₁ j => ?_, fun c₂ hf hc₂ j => ?_⟩
          · change OneHotVal rK.1 x (Function.update rPrev.2 k₀ rK.2 k j) _
            rw [Function.update_of_ne hkeq]
            exact oneHotVal_extends sK.1 hx (sPrev.2.2.2.1 k j)
              ((sPrev.2.2.2.2 k hklt x hx).1 c₁ ht hc₁ j)
          · change OneHotVal rK.1 x (Function.update rPrev.2 k₀ rK.2 k j) _
            rw [Function.update_of_ne hkeq]
            exact oneHotVal_extends sK.1 hx (sPrev.2.2.2.1 k j)
              ((sPrev.2.2.2.2 k hklt x hx).2 c₂ hf hc₂ j)
  have hS := hS_loop (K_card M) le_rfl
  set rS := muxAllStacks M n sel cw₁.sW cw₂.sW (K_card M) le_rfl rV.1 cw₁.sW
  have hextAll : Extends gs rS.1 := extends_trans hextLV hS.1
  have hextV_S : Extends rV.1 rS.1 := hS.1
  have hextL_S : Extends rL.1 rS.1 := extends_trans sV.1 hS.1
  refine ⟨hextAll, hS.2.1, ?_, ?_, ?_⟩
  · unfold muxCost
    have aL := sL.2.2.1
    have aV := sV.2.2.1
    have aS := hS.2.2.1
    omega
  · exact ⟨oneHotValid_extends hextL_S sL.2.2.2.1,
      oneHotValid_extends hextV_S sV.2.2.2.1, hS.2.2.2.1⟩
  · intro x hx
    have hselL : wireVal rL.1 x sel = wireVal gs x sel := wireVal_extends sL.1 hx hs
    constructor
    · intro c₁ ht hc₁
      refine ⟨?_, ?_, ?_⟩
      · exact oneHotVal_extends hextL_S hx sL.2.2.2.1 ((sL.2.2.2.2 x hx).1 (eL M c₁.l) ht hc₁.1)
      · exact oneHotVal_extends hextV_S hx sV.2.2.2.1
          ((sV.2.2.2.2 x hx).1 (eS M c₁.var) (by rw [hselL, ht])
            (oneHotVal_extends sL.1 hx h1.2.1 hc₁.2.1))
      · intro k j
        exact (hS.2.2.2.2 k (eK M k).isLt x hx).1 c₁ ht hc₁ j
    · intro c₂ hf hc₂
      refine ⟨?_, ?_, ?_⟩
      · exact oneHotVal_extends hextL_S hx sL.2.2.2.1 ((sL.2.2.2.2 x hx).2 (eL M c₂.l) hf hc₂.1)
      · exact oneHotVal_extends hextV_S hx sV.2.2.2.1
          ((sV.2.2.2.2 x hx).2 (eS M c₂.var) (by rw [hselL, hf])
            (oneHotVal_extends sL.1 hx h2.2.1 hc₂.2.1))
      · intro k j
        exact (hS.2.2.2.2 k (eK M k).isLt x hx).2 c₂ hf hc₂ j

/-- 单个语句节点的门开销上界（关于 `M_cap` 呈线性）。 -/
private noncomputable def nodeCost (M_cap : ℕ) : ℕ :=
  muxCost M M_cap + S_card M * C_max M + (S_card M + 1) * (S_card M * C_max M) +
    S_card M * S_card M + L_card M * S_card M + S_card M + 1

/-- 将单条 TM2 语句编译为电路，更新标签、内部状态和全部有限容量栈。 -/
private noncomputable def compileStmt {M_cap : ℕ} (hM : 0 < M_cap)
    (n wFalse wTrue : ℕ) (q : M.tm.Stmt)
    (hq : ∀ k, stmtSyms M.tm k q ⊆ reachSym M k)
    (gs : List Gate) (vW : Fin (S_card M) → ℕ)
    (sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ) :
    List Gate × CfgWires M M_cap :=
  match q with
  | .push k₀ f q' =>
    have hfk : ∀ v : M.tm.σ, f v ∈ reachSym M k₀ := fun v =>
      hq k₀ (stmtSyms_push_mem M.tm k₀ f q' v)
    let rSym := oneHotMap n wFalse
      (fun vi => eCell M k₀ (some ⟨f ((eS M).symm vi), hfk _⟩)) gs vW
    let sW' : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ :=
      Function.update sW k₀ (fun j =>
        if hj : j.val = 0 then rSym.2 else sW k₀ ⟨j.val - 1, by omega⟩)
    compileStmt hM n wFalse wTrue q'
      (fun k => Finset.Subset.trans (stmtSyms_push_right M.tm k k₀ f q') (hq k)) rSym.1 vW sW'
  | .peek k₀ f q' =>
    let topW := sW k₀ ⟨0, hM⟩
    let rV := oneHotMap2 n wFalse
      (fun vi ci => eS M (f ((eS M).symm vi) (((eCell M k₀).symm ci).map Subtype.val)))
      gs vW topW
    compileStmt hM n wFalse wTrue q' hq rV.1 rV.2 sW
  | .pop k₀ f q' =>
    let topW := sW k₀ ⟨0, hM⟩
    let rV := oneHotMap2 n wFalse
      (fun vi ci => eS M (f ((eS M).symm vi) (((eCell M k₀).symm ci).map Subtype.val)))
      gs vW topW
    let sW' : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ :=
      Function.update sW k₀ (fun j =>
        if hj : j.val + 1 < M_cap then sW k₀ ⟨j.val + 1, hj⟩
        else constOneHot wFalse wTrue (eCell M k₀ none))
    compileStmt hM n wFalse wTrue q' hq rV.1 rV.2 sW'
  | .load a q' =>
    let rV := oneHotMap n wFalse (fun vi => eS M (a ((eS M).symm vi))) gs vW
    compileStmt hM n wFalse wTrue q' hq rV.1 rV.2 sW
  | .branch f q₁ q₂ =>
    let rSel := oneHotPred n wFalse (fun vi => f ((eS M).symm vi)) gs vW
    let r₁ := compileStmt hM n wFalse wTrue q₁
      (fun k => Finset.Subset.trans (stmtSyms_branch_left M.tm k f q₁ q₂) (hq k)) rSel.1 vW sW
    let r₂ := compileStmt hM n wFalse wTrue q₂
      (fun k => Finset.Subset.trans (stmtSyms_branch_right M.tm k f q₁ q₂) (hq k)) r₁.1 vW sW
    cfgMux M n rSel.2 r₂.1 r₁.2 r₂.2
  | .goto f =>
    let rL := oneHotMap n wFalse (fun vi => eL M (some (f ((eS M).symm vi)))) gs vW
    (rL.1, ⟨rL.2, vW, sW⟩)
  | .halt =>
    (gs, ⟨constOneHot wFalse wTrue (eL M none), vW, sW⟩)

private lemma compileStmt_spec {M_cap : ℕ} (hM : 0 < M_cap)
    {n wFalse wTrue : ℕ} (q : M.tm.Stmt)
    (hq : ∀ k, stmtSyms M.tm k q ⊆ reachSym M k)
    {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) (hwt : wTrue < n + gs.length)
    {vW : Fin (S_card M) → ℕ} (hvW : OneHotValid n gs vW)
    {sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ} (hsW : StkValid M n gs sW) :
    let r := compileStmt M hM n wFalse wTrue q hq gs vW sW
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + stmtSize q * nodeCost M M_cap ∧
      CfgValid M n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n →
        wireVal gs x wFalse = false → wireVal gs x wTrue = true →
        ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
          AllIn M S → (∀ k, (S k).length + stmtPushes q ≤ M_cap) →
          OneHotVal gs x vW (eS M v) → StkVal M gs x sW S →
          CfgVal M r.1 x r.2 (TM2.stepAux q v S) := by
  induction q generalizing gs vW sW with
  | push k₀ f q' ih =>
    dsimp only [compileStmt]
    have hfk : ∀ v : M.tm.σ, f v ∈ reachSym M k₀ := fun v =>
      hq k₀ (stmtSyms_push_mem M.tm k₀ f q' v)
    have sSym := oneHotMap_spec hv hwf
      (fun vi => eCell M k₀ (some ⟨f ((eS M).symm vi), hfk _⟩)) hvW
    set rSym := oneHotMap n wFalse
      (fun vi => eCell M k₀ (some ⟨f ((eS M).symm vi), hfk _⟩)) gs vW
    have hleSym := extends_length_le sSym.1
    set sW' : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ :=
      Function.update sW k₀ (fun j =>
        if hj : j.val = 0 then rSym.2 else sW k₀ ⟨j.val - 1, by omega⟩)
    have hsW' : StkValid M n rSym.1 sW' := by
      intro k j
      by_cases hk : k = k₀
      · subst hk
        simp only [sW', Function.update_self]
        split_ifs
        · exact sSym.2.2.2.1
        · exact oneHotValid_extends sSym.1 (hsW k _)
      · simp only [sW', Function.update_of_ne hk]
        exact oneHotValid_extends sSym.1 (hsW k j)
    have hq' : ∀ k, stmtSyms M.tm k q' ⊆ reachSym M k :=
      fun k => Finset.Subset.trans (stmtSyms_push_right M.tm k k₀ f q') (hq k)
    have sNext := ih hq' sSym.2.1 (by omega) (by omega)
      (oneHotValid_extends sSym.1 hvW) hsW'
    refine ⟨extends_trans sSym.1 sNext.1, sNext.2.1, ?_, sNext.2.2.2.1, ?_⟩
    · have a1 := sSym.2.2.1
      have a2 := sNext.2.2.1
      have hcm := C_card_le_C_max M k₀
      have hnc : C_card M k₀ * S_card M ≤ nodeCost M M_cap := by
        unfold nodeCost
        have : C_card M k₀ * S_card M ≤ S_card M * C_max M := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hcm
        omega
      simp only [stmtSize]
      calc _ ≤ rSym.1.length + stmtSize q' * nodeCost M M_cap := a2
        _ ≤ gs.length + C_card M k₀ * S_card M + stmtSize q' * nodeCost M M_cap := by omega
        _ ≤ gs.length + nodeCost M M_cap + stmtSize q' * nodeCost M M_cap := by omega
        _ = gs.length + (stmtSize q' + 1) * nodeCost M M_cap := by ring
    · intro x hx hvf hvt v S hAll hLen hvVal hsVal
      have hvf1 : wireVal rSym.1 x wFalse = false := by rw [wireVal_extends sSym.1 hx hwf]; exact hvf
      have hvt1 : wireVal rSym.1 x wTrue = true := by rw [wireVal_extends sSym.1 hx hwt]; exact hvt
      have hAll' : AllIn M (Function.update S k₀ (f v :: S k₀)) := by
        intro k y hy
        by_cases hk : k = k₀
        · subst hk
          simp only [Function.update_self, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hfk v
          · exact hAll k y hy
        · rw [Function.update_of_ne hk] at hy
          exact hAll k y hy
      have hLen' : ∀ k, ((Function.update S k₀ (f v :: S k₀)) k).length + stmtPushes q' ≤ M_cap := by
        intro k
        have hkL := hLen k
        simp only [stmtPushes] at hkL
        by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self, List.length_cons]; omega
        · rw [Function.update_of_ne hk]; omega
      have hsVal' : StkVal M rSym.1 x sW' (Function.update S k₀ (f v :: S k₀)) := by
        intro k j
        by_cases hk : k = k₀
        · subst hk
          simp only [sW', Function.update_self]
          split_ifs with hj
          · have h0 : (f v :: S k)[j.val]? = some (f v) := by simp [hj]
            rw [h0]
            have hcell : cellOf M k (some (f v)) = some ⟨f v, hfk v⟩ := by
              simp [cellOf, hfk v]
            rw [hcell]
            simpa using sSym.2.2.2.2 x hx hvf (eS M v) hvVal
          · have hpos : ∃ j', j.val = j' + 1 := Nat.exists_eq_succ_of_ne_zero hj
            rcases hpos with ⟨j', hj'⟩
            have hget : (f v :: S k)[j.val]? = (S k)[j.val - 1]? := by simp [hj']
            rw [hget]
            exact oneHotVal_extends sSym.1 hx (hsW k _) (hsVal k ⟨j.val - 1, by omega⟩)
        · simp only [sW', Function.update_of_ne hk]
          exact oneHotVal_extends sSym.1 hx (hsW k j) (hsVal k j)
      exact sNext.2.2.2.2 x hx hvf1 hvt1 v (Function.update S k₀ (f v :: S k₀))
        hAll' hLen' (oneHotVal_extends sSym.1 hx hvW hvVal) hsVal'
  | peek k₀ f q' ih =>
    dsimp only [compileStmt]
    have sV := oneHotMap2_spec hv hwf
      (fun vi ci => eS M (f ((eS M).symm vi) (((eCell M k₀).symm ci).map Subtype.val)))
      hvW (hsW k₀ ⟨0, hM⟩)
    set rV := oneHotMap2 n wFalse
      (fun vi ci => eS M (f ((eS M).symm vi) (((eCell M k₀).symm ci).map Subtype.val)))
      gs vW (sW k₀ ⟨0, hM⟩)
    have hleV := extends_length_le sV.1
    have sNext := ih hq sV.2.1 (by omega) (by omega) sV.2.2.2.1
      (stkValid_extends M sV.1 hsW)
    refine ⟨extends_trans sV.1 sNext.1, sNext.2.1, ?_, sNext.2.2.2.1, ?_⟩
    · have a1 := sV.2.2.1
      have a2 := sNext.2.2.1
      have hcm := C_card_le_C_max M k₀
      have hnc : (S_card M + 1) * (S_card M * C_card M k₀) ≤ nodeCost M M_cap := by
        unfold nodeCost
        have : (S_card M + 1) * (S_card M * C_card M k₀) ≤
            (S_card M + 1) * (S_card M * C_max M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcm)
        omega
      simp only [stmtSize]
      calc _ ≤ rV.1.length + stmtSize q' * nodeCost M M_cap := a2
        _ ≤ gs.length + (S_card M + 1) * (S_card M * C_card M k₀) + stmtSize q' * nodeCost M M_cap := by omega
        _ ≤ gs.length + nodeCost M M_cap + stmtSize q' * nodeCost M M_cap := by omega
        _ = gs.length + (stmtSize q' + 1) * nodeCost M M_cap := by ring
    · intro x hx hvf hvt v S hAll hLen hvVal hsVal
      have hvf1 : wireVal rV.1 x wFalse = false := by rw [wireVal_extends sV.1 hx hwf]; exact hvf
      have hvt1 : wireVal rV.1 x wTrue = true := by rw [wireVal_extends sV.1 hx hwt]; exact hvt
      have hvVal' : OneHotVal rV.1 x rV.2 (eS M (f v (S k₀).head?)) := by
        have h := sV.2.2.2.2 x hx hvf (eS M v) (eCell M k₀ (cellOf M k₀ (S k₀)[0]?))
          hvVal (hsVal k₀ ⟨0, hM⟩)
        simpa [cellOf_map_val M (hAll k₀)] using h
      exact sNext.2.2.2.2 x hx hvf1 hvt1 (f v (S k₀).head?) S hAll hLen hvVal'
        (stkVal_extends M sV.1 hx hsW hsVal)
  | pop k₀ f q' ih =>
    dsimp only [compileStmt]
    have sV := oneHotMap2_spec hv hwf
      (fun vi ci => eS M (f ((eS M).symm vi) (((eCell M k₀).symm ci).map Subtype.val)))
      hvW (hsW k₀ ⟨0, hM⟩)
    set rV := oneHotMap2 n wFalse
      (fun vi ci => eS M (f ((eS M).symm vi) (((eCell M k₀).symm ci).map Subtype.val)))
      gs vW (sW k₀ ⟨0, hM⟩)
    have hleV := extends_length_le sV.1
    set sW' : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ :=
      Function.update sW k₀ (fun j =>
        if hj : j.val + 1 < M_cap then sW k₀ ⟨j.val + 1, hj⟩
        else constOneHot wFalse wTrue (eCell M k₀ none))
    have hsW' : StkValid M n rV.1 sW' := by
      intro k j
      by_cases hk : k = k₀
      · subst hk
        simp only [sW', Function.update_self]
        split_ifs
        · exact oneHotValid_extends sV.1 (hsW k _)
        · exact constOneHot_valid (by omega) (by omega) _
      · simp only [sW', Function.update_of_ne hk]
        exact oneHotValid_extends sV.1 (hsW k j)
    have sNext := ih hq sV.2.1 (by omega) (by omega) sV.2.2.2.1 hsW'
    refine ⟨extends_trans sV.1 sNext.1, sNext.2.1, ?_, sNext.2.2.2.1, ?_⟩
    · have a1 := sV.2.2.1
      have a2 := sNext.2.2.1
      have hcm := C_card_le_C_max M k₀
      have hnc : (S_card M + 1) * (S_card M * C_card M k₀) ≤ nodeCost M M_cap := by
        unfold nodeCost
        have : (S_card M + 1) * (S_card M * C_card M k₀) ≤
            (S_card M + 1) * (S_card M * C_max M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcm)
        omega
      simp only [stmtSize]
      calc _ ≤ rV.1.length + stmtSize q' * nodeCost M M_cap := a2
        _ ≤ gs.length + (S_card M + 1) * (S_card M * C_card M k₀) + stmtSize q' * nodeCost M M_cap := by omega
        _ ≤ gs.length + nodeCost M M_cap + stmtSize q' * nodeCost M M_cap := by omega
        _ = gs.length + (stmtSize q' + 1) * nodeCost M M_cap := by ring
    · intro x hx hvf hvt v S hAll hLen hvVal hsVal
      have hvf1 : wireVal rV.1 x wFalse = false := by rw [wireVal_extends sV.1 hx hwf]; exact hvf
      have hvt1 : wireVal rV.1 x wTrue = true := by rw [wireVal_extends sV.1 hx hwt]; exact hvt
      have hvVal' : OneHotVal rV.1 x rV.2 (eS M (f v (S k₀).head?)) := by
        have h := sV.2.2.2.2 x hx hvf (eS M v) (eCell M k₀ (cellOf M k₀ (S k₀)[0]?))
          hvVal (hsVal k₀ ⟨0, hM⟩)
        simpa [cellOf_map_val M (hAll k₀)] using h
      have hAll' : AllIn M (Function.update S k₀ (S k₀).tail) := by
        intro k y hy
        by_cases hk : k = k₀
        · subst hk
          simp only [Function.update_self] at hy
          exact hAll k y (List.mem_of_mem_tail hy)
        · rw [Function.update_of_ne hk] at hy
          exact hAll k y hy
      have hLen' : ∀ k, ((Function.update S k₀ (S k₀).tail) k).length + stmtPushes q' ≤ M_cap := by
        intro k
        have hkL := hLen k
        simp only [stmtPushes] at hkL
        by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self, List.length_tail]; omega
        · rw [Function.update_of_ne hk]; omega
      have hsVal' : StkVal M rV.1 x sW' (Function.update S k₀ (S k₀).tail) := by
        intro k j
        by_cases hk : k = k₀
        · subst hk
          simp only [sW', Function.update_self]
          split_ifs with hj
          · have hget : (S k).tail[j.val]? = (S k)[j.val + 1]? := by
              cases hSk : S k with
              | nil => simp
              | cons _ _ => simp
            rw [hget]
            exact oneHotVal_extends sV.1 hx (hsW k _) (hsVal k ⟨j.val + 1, hj⟩)
          · have hkL := hLen k
            have hge : (S k).tail.length ≤ j.val := by
              rw [List.length_tail]; omega
            have hnone : (S k).tail[j.val]? = none := List.getElem?_eq_none hge
            rw [hnone]
            simpa [cellOf] using constOneHot_val hvf1 hvt1 (eCell M k none)
        · simp only [sW', Function.update_of_ne hk]
          exact oneHotVal_extends sV.1 hx (hsW k j) (hsVal k j)
      exact sNext.2.2.2.2 x hx hvf1 hvt1 (f v (S k₀).head?) (Function.update S k₀ (S k₀).tail)
        hAll' hLen' hvVal' hsVal'
  | load a q' ih =>
    dsimp only [compileStmt]
    have sV := oneHotMap_spec hv hwf (fun vi => eS M (a ((eS M).symm vi))) hvW
    set rV := oneHotMap n wFalse (fun vi => eS M (a ((eS M).symm vi))) gs vW
    have hleV := extends_length_le sV.1
    have sNext := ih hq sV.2.1 (by omega) (by omega) sV.2.2.2.1
      (stkValid_extends M sV.1 hsW)
    refine ⟨extends_trans sV.1 sNext.1, sNext.2.1, ?_, sNext.2.2.2.1, ?_⟩
    · have a1 := sV.2.2.1
      have a2 := sNext.2.2.1
      have hnc : S_card M * S_card M ≤ nodeCost M M_cap := by unfold nodeCost; omega
      simp only [stmtSize]
      calc _ ≤ rV.1.length + stmtSize q' * nodeCost M M_cap := a2
        _ ≤ gs.length + S_card M * S_card M + stmtSize q' * nodeCost M M_cap := by omega
        _ ≤ gs.length + nodeCost M M_cap + stmtSize q' * nodeCost M M_cap := by omega
        _ = gs.length + (stmtSize q' + 1) * nodeCost M M_cap := by ring
    · intro x hx hvf hvt v S hAll hLen hvVal hsVal
      have hvf1 : wireVal rV.1 x wFalse = false := by rw [wireVal_extends sV.1 hx hwf]; exact hvf
      have hvt1 : wireVal rV.1 x wTrue = true := by rw [wireVal_extends sV.1 hx hwt]; exact hvt
      have hvVal' : OneHotVal rV.1 x rV.2 (eS M (a v)) := by
        simpa using sV.2.2.2.2 x hx hvf (eS M v) hvVal
      exact sNext.2.2.2.2 x hx hvf1 hvt1 (a v) S hAll hLen hvVal'
        (stkVal_extends M sV.1 hx hsW hsVal)
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmt]
    have sSel := oneHotPred_spec hv hwf (fun vi => f ((eS M).symm vi)) hvW
    set rSel := oneHotPred n wFalse (fun vi => f ((eS M).symm vi)) gs vW
    have hleSel := extends_length_le sSel.1
    have hq₁ : ∀ k, stmtSyms M.tm k q₁ ⊆ reachSym M k :=
      fun k => Finset.Subset.trans (stmtSyms_branch_left M.tm k f q₁ q₂) (hq k)
    have hq₂ : ∀ k, stmtSyms M.tm k q₂ ⊆ reachSym M k :=
      fun k => Finset.Subset.trans (stmtSyms_branch_right M.tm k f q₁ q₂) (hq k)
    have s₁ := ih₁ hq₁ sSel.2.1 (by omega) (by omega)
      (oneHotValid_extends sSel.1 hvW) (stkValid_extends M sSel.1 hsW)
    set r₁ := compileStmt M hM n wFalse wTrue q₁ hq₁ rSel.1 vW sW
    have hext₁ : Extends gs r₁.1 := extends_trans sSel.1 s₁.1
    have hle₁ := extends_length_le hext₁
    have s₂ := ih₂ hq₂ s₁.2.1 (by omega) (by omega)
      (oneHotValid_extends hext₁ hvW) (stkValid_extends M hext₁ hsW)
    set r₂ := compileStmt M hM n wFalse wTrue q₂ hq₂ r₁.1 vW sW
    have hextSel₂ : Extends rSel.1 r₂.1 := extends_trans s₁.1 s₂.1
    have hleSel₂ := extends_length_le hextSel₂
    have sMux := cfgMux_spec M s₂.2.1 (sel := rSel.2) (by have := sSel.2.2.2.1; omega)
      (cfgValid_extends M s₂.1 s₁.2.2.2.1) s₂.2.2.2.1
    refine ⟨extends_trans hext₁ (extends_trans s₂.1 sMux.1), sMux.2.1, ?_, sMux.2.2.2.1, ?_⟩
    · have aSel := sSel.2.2.1
      have a1 := s₁.2.2.1
      have a2 := s₂.2.2.1
      have aM := sMux.2.2.1
      have hnc1 : S_card M ≤ nodeCost M M_cap := by unfold nodeCost; omega
      have hnc2 : muxCost M M_cap ≤ nodeCost M M_cap := by unfold nodeCost; omega
      simp only [stmtSize]
      calc _ ≤ r₂.1.length + muxCost M M_cap := aM
        _ ≤ r₁.1.length + stmtSize q₂ * nodeCost M M_cap + muxCost M M_cap := by omega
        _ ≤ rSel.1.length + stmtSize q₁ * nodeCost M M_cap + stmtSize q₂ * nodeCost M M_cap +
            muxCost M M_cap := by omega
        _ ≤ gs.length + S_card M + stmtSize q₁ * nodeCost M M_cap + stmtSize q₂ * nodeCost M M_cap +
            muxCost M M_cap := by omega
        _ ≤ gs.length + (stmtSize q₁ + stmtSize q₂ + 2) * nodeCost M M_cap := by
          have : S_card M + muxCost M M_cap ≤ 2 * nodeCost M M_cap := by omega
          linarith
    · intro x hx hvf hvt v S hAll hLen hvVal hsVal
      have hvfSel : wireVal rSel.1 x wFalse = false := by
        rw [wireVal_extends sSel.1 hx hwf]; exact hvf
      have hvtSel : wireVal rSel.1 x wTrue = true := by
        rw [wireVal_extends sSel.1 hx hwt]; exact hvt
      have hvf1 : wireVal r₁.1 x wFalse = false := by
        rw [wireVal_extends hext₁ hx hwf]; exact hvf
      have hvt1 : wireVal r₁.1 x wTrue = true := by
        rw [wireVal_extends hext₁ hx hwt]; exact hvt
      have hLen₁ : ∀ k, (S k).length + stmtPushes q₁ ≤ M_cap := fun k =>
        (Nat.add_le_add_left (le_max_left _ _) _).trans (hLen k)
      have hLen₂ : ∀ k, (S k).length + stmtPushes q₂ ≤ M_cap := fun k =>
        (Nat.add_le_add_left (le_max_right _ _) _).trans (hLen k)
      have hselVal : wireVal r₂.1 x rSel.2 = f v := by
        rw [wireVal_extends hextSel₂ hx sSel.2.2.2.1]
        simpa using sSel.2.2.2.2 x hx hvf (eS M v) hvVal
      cases hfv : f v
      · have hc₂ := s₂.2.2.2.2 x hx hvf1 hvt1 v S hAll hLen₂
          (oneHotVal_extends hext₁ hx hvW hvVal) (stkVal_extends M hext₁ hx hsW hsVal)
        simpa [TM2.stepAux, hfv] using (sMux.2.2.2.2 x hx).2 _ (by rw [hselVal, hfv]) hc₂
      · have hc₁ := s₁.2.2.2.2 x hx hvfSel hvtSel v S hAll hLen₁
          (oneHotVal_extends sSel.1 hx hvW hvVal) (stkVal_extends M sSel.1 hx hsW hsVal)
        simpa [TM2.stepAux, hfv] using
          (sMux.2.2.2.2 x hx).1 _ (by rw [hselVal, hfv])
            (cfgVal_extends M s₂.1 hx s₁.2.2.2.1 hc₁)
  | goto f =>
    dsimp only [compileStmt]
    have sL := oneHotMap_spec hv hwf (fun vi => eL M (some (f ((eS M).symm vi)))) hvW
    refine ⟨sL.1, sL.2.1, ?_, ?_, ?_⟩
    · have a1 := sL.2.2.1
      have hnc : L_card M * S_card M ≤ nodeCost M M_cap := by unfold nodeCost; omega
      simp only [stmtSize, one_mul]
      omega
    · exact ⟨sL.2.2.2.1, oneHotValid_extends sL.1 hvW, stkValid_extends M sL.1 hsW⟩
    · intro x hx hvf _ v S _ _ hvVal hsVal
      exact ⟨by simpa using sL.2.2.2.2 x hx hvf (eS M v) hvVal,
        oneHotVal_extends sL.1 hx hvW hvVal, stkVal_extends M sL.1 hx hsW hsVal⟩
  | halt =>
    dsimp only [compileStmt]
    refine ⟨extends_refl gs, hv, by simp [stmtSize], ?_, ?_⟩
    · exact ⟨constOneHot_valid hwf hwt (eL M none), hvW, hsW⟩
    · intro x _ hvf hvt v S _ _ hvVal hsVal
      exact ⟨constOneHot_val hvf hvt (eL M none), hvVal, hsVal⟩

/-- 将 `stepTotal M.tm` 的单步转移编译为电路。 -/
private noncomputable def compileStepLoop {M_cap : ℕ} (hM : 0 < M_cap)
    (n wFalse wTrue : ℕ) (cw : CfgWires M M_cap) :
    ∀ (k : ℕ), k ≤ L_card M → List Gate → CfgWires M M_cap → List Gate × CfgWires M M_cap
  | 0, _, g, acc => (g, acc)
  | k + 1, hk, g, acc =>
    let rPrev := compileStepLoop hM n wFalse wTrue cw k (by omega) g acc
    let idx : Fin (L_card M) := ⟨k, hk⟩
    let rCand : List Gate × CfgWires M M_cap :=
      match (eL M).symm idx with
      | none => (rPrev.1, cw)
      | some l => compileStmt M hM n wFalse wTrue (M.tm.m l)
          (stmtSyms_m_subset_reachSym M l) rPrev.1 cw.vW cw.sW
    cfgMux M n (cw.lW idx) rCand.1 rCand.2 rPrev.2

private noncomputable def compileStep {M_cap : ℕ} (hM : 0 < M_cap)
    (n wFalse wTrue : ℕ) (gs : List Gate) (cw : CfgWires M M_cap) :
    List Gate × CfgWires M M_cap :=
  compileStepLoop M hM n wFalse wTrue cw (L_card M) le_rfl gs cw

private noncomputable def maxStmtSize : ℕ :=
  Finset.univ.sup (fun l : M.tm.Λ => stmtSize (M.tm.m l)) + 1

private noncomputable def stepCost (M_cap : ℕ) : ℕ :=
  L_card M * ((maxStmtSize M + 1) * nodeCost M M_cap)

private lemma compileStep_spec {M_cap : ℕ} (hM : 0 < M_cap)
    {n wFalse wTrue : ℕ} {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) (hwt : wTrue < n + gs.length)
    {cw : CfgWires M M_cap} (hcw : CfgValid M n gs cw) :
    let r := compileStep M hM n wFalse wTrue gs cw
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + stepCost M M_cap ∧
      CfgValid M n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n →
        wireVal gs x wFalse = false → wireVal gs x wTrue = true →
        ∀ c : M.tm.Cfg, AllIn M c.stk → (∀ k, (c.stk k).length + maxPushes M.tm ≤ M_cap) →
          CfgVal M gs x cw c → CfgVal M r.1 x r.2 (stepTotal M.tm c) := by
  let B := (maxStmtSize M + 1) * nodeCost M M_cap
  have hloop : ∀ (k : ℕ) (hk : k ≤ L_card M),
      let r := compileStepLoop M hM n wFalse wTrue cw k hk gs cw
      Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + k * B ∧
        CfgValid M n r.1 r.2 ∧
        ∀ x : List Bool, x.length = n →
          wireVal gs x wFalse = false → wireVal gs x wTrue = true →
          ∀ c : M.tm.Cfg, AllIn M c.stk → (∀ k', (c.stk k').length + maxPushes M.tm ≤ M_cap) →
            CfgVal M gs x cw c →
            CfgVal M r.1 x r.2 (if (eL M c.l).val < k then stepTotal M.tm c else c) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨extends_refl gs, hv, by simp [compileStepLoop], hcw, ?_⟩
      intro x _ _ _ c _ _ hc
      simpa [compileStepLoop] using hc
    | succ k ih =>
      intro hk
      have sPrev := ih (by omega)
      set rPrev := compileStepLoop M hM n wFalse wTrue cw k (by omega) gs cw
      set idx : Fin (L_card M) := ⟨k, hk⟩
      have hlePrev := extends_length_le sPrev.1
      have hCand :
          let rCand : List Gate × CfgWires M M_cap :=
            match (eL M).symm idx with
            | none => (rPrev.1, cw)
            | some l => compileStmt M hM n wFalse wTrue (M.tm.m l)
                (stmtSyms_m_subset_reachSym M l) rPrev.1 cw.vW cw.sW
          Extends rPrev.1 rCand.1 ∧ ValidGates n rCand.1 ∧
            rCand.1.length ≤ rPrev.1.length + maxStmtSize M * nodeCost M M_cap ∧
            CfgValid M n rCand.1 rCand.2 ∧
            ∀ x : List Bool, x.length = n →
              wireVal gs x wFalse = false → wireVal gs x wTrue = true →
              ∀ c : M.tm.Cfg, AllIn M c.stk → (∀ k', (c.stk k').length + maxPushes M.tm ≤ M_cap) →
                CfgVal M gs x cw c → eL M c.l = idx →
                CfgVal M rCand.1 x rCand.2 (stepTotal M.tm c) := by
        cases heL : (eL M).symm idx with
        | none =>
          refine ⟨extends_refl rPrev.1, sPrev.2.1, by simp, cfgValid_extends M sPrev.1 hcw, ?_⟩
          intro x hx _ _ c _ _ hc hidx
          have hcl : c.l = none := by
            have := congrArg (eL M).symm hidx
            simpa [heL] using this
          have htot : stepTotal M.tm c = c := by
            cases c with | mk cl cv cs => simp only at hcl; subst hcl; rfl
          rw [htot]
          exact cfgVal_extends M sPrev.1 hx hcw hc
        | some l =>
          have sSt := compileStmt_spec M hM (M.tm.m l) (stmtSyms_m_subset_reachSym M l)
            sPrev.2.1 (wFalse := wFalse) (wTrue := wTrue) (by omega) (by omega)
            (oneHotValid_extends sPrev.1 hcw.2.1) (stkValid_extends M sPrev.1 hcw.2.2)
          have hms : stmtSize (M.tm.m l) ≤ maxStmtSize M :=
            (Finset.le_sup (f := fun l' : M.tm.Λ => stmtSize (M.tm.m l')) (Finset.mem_univ l)).trans
              (Nat.le_succ _)
          refine ⟨sSt.1, sSt.2.1,
            sSt.2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hms) _),
            sSt.2.2.2.1, ?_⟩
          intro x hx hvf hvt c hAll hLen hc hidx
          have hcl : c.l = some l := by
            have := congrArg (eL M).symm hidx
            simpa [heL] using this
          have htot : stepTotal M.tm c = TM2.stepAux (M.tm.m l) c.var c.stk := by
            cases c with | mk cl cv cs => simp only at hcl; subst hcl; rfl
          rw [htot]
          have hvfP : wireVal rPrev.1 x wFalse = false := by
            rw [wireVal_extends sPrev.1 hx hwf]; exact hvf
          have hvtP : wireVal rPrev.1 x wTrue = true := by
            rw [wireVal_extends sPrev.1 hx hwt]; exact hvt
          have hLen' : ∀ k', (c.stk k').length + stmtPushes (M.tm.m l) ≤ M_cap := fun k' =>
            (Nat.add_le_add_left
              (Finset.le_sup (f := fun l' : M.tm.Λ => stmtPushes (M.tm.m l')) (Finset.mem_univ l))
              _).trans (hLen k')
          exact sSt.2.2.2.2 x hx hvfP hvtP c.var c.stk hAll hLen'
            (oneHotVal_extends sPrev.1 hx hcw.2.1 hc.2.1)
            (stkVal_extends M sPrev.1 hx hcw.2.2 hc.2.2)
      set rCand : List Gate × CfgWires M M_cap :=
        match (eL M).symm idx with
        | none => (rPrev.1, cw)
        | some l => compileStmt M hM n wFalse wTrue (M.tm.m l)
            (stmtSyms_m_subset_reachSym M l) rPrev.1 cw.vW cw.sW
      have hextCand : Extends gs rCand.1 := extends_trans sPrev.1 hCand.1
      have hleCand := extends_length_le hextCand
      have sMux := cfgMux_spec M hCand.2.1 (sel := cw.lW idx) (by have := hcw.1 idx; omega)
        hCand.2.2.2.1 (cfgValid_extends M hCand.1 sPrev.2.2.2.1)
      refine ⟨extends_trans hextCand sMux.1, sMux.2.1, ?_, sMux.2.2.2.1, ?_⟩
      · have aP := sPrev.2.2.1
        have aC := hCand.2.2.1
        have aM := sMux.2.2.1
        have hmc : muxCost M M_cap ≤ nodeCost M M_cap := by unfold nodeCost; omega
        dsimp only [B] at aP ⊢
        calc _ ≤ rCand.1.length + muxCost M M_cap := aM
          _ ≤ rPrev.1.length + maxStmtSize M * nodeCost M M_cap + nodeCost M M_cap := by omega
          _ ≤ gs.length + k * ((maxStmtSize M + 1) * nodeCost M M_cap) +
              maxStmtSize M * nodeCost M M_cap + nodeCost M M_cap := by omega
          _ = gs.length + (k + 1) * ((maxStmtSize M + 1) * nodeCost M M_cap) := by ring
      · intro x hx hvf hvt c hAll hLen hc
        have hsel : wireVal rCand.1 x (cw.lW idx) = decide (eL M c.l = idx) := by
          rw [wireVal_extends hextCand hx (hcw.1 idx)]
          exact hc.1 idx
        by_cases hmatch : eL M c.l = idx
        · have hcand := hCand.2.2.2.2 x hx hvf hvt c hAll hLen hc hmatch
          have hlt : (eL M c.l).val < k + 1 := by rw [hmatch]; exact Nat.lt_succ_self k
          simpa [compileStepLoop, hlt] using (sMux.2.2.2.2 x hx).1 (stepTotal M.tm c)
            (by rw [hsel, decide_eq_true hmatch]) hcand
        · have hprev := cfgVal_extends M hCand.1 hx sPrev.2.2.2.1
            (sPrev.2.2.2.2 x hx hvf hvt c hAll hLen hc)
          have hlt_iff : ((eL M c.l).val < k + 1) ↔ ((eL M c.l).val < k) := by
            constructor
            · intro hlt
              have hne : (eL M c.l).val ≠ k := fun he => hmatch (Fin.ext he)
              omega
            · intro hlt; omega
          have hm := (sMux.2.2.2.2 x hx).2
            (if (eL M c.l).val < k then stepTotal M.tm c else c)
            (by rw [hsel, decide_eq_false hmatch]) hprev
          simpa [compileStepLoop, hlt_iff] using hm
  have hfinal := hloop (L_card M) le_rfl
  refine ⟨hfinal.1, hfinal.2.1, hfinal.2.2.1, hfinal.2.2.2.1, ?_⟩
  intro x hx hvf hvt c hAll hLen hc
  have hlt : (eL M c.l).val < L_card M := (eL M c.l).isLt
  simpa [compileStep, hlt] using hfinal.2.2.2.2 x hx hvf hvt c hAll hLen hc

/-- 连续编译 `t` 步 `stepTotal M.tm`。 -/
private noncomputable def compileSteps {M_cap : ℕ} (hM : 0 < M_cap)
    (n wFalse wTrue : ℕ) : ℕ → List Gate → CfgWires M M_cap → List Gate × CfgWires M M_cap
  | 0, gs, cw => (gs, cw)
  | t + 1, gs, cw =>
    let r := compileSteps hM n wFalse wTrue t gs cw
    compileStep M hM n wFalse wTrue r.1 r.2

private lemma compileSteps_spec {M_cap : ℕ} (hM : 0 < M_cap)
    {n wFalse wTrue : ℕ} (t : ℕ) {gs : List Gate} (hv : ValidGates n gs)
    (hwf : wFalse < n + gs.length) (hwt : wTrue < n + gs.length)
    {cw : CfgWires M M_cap} (hcw : CfgValid M n gs cw) :
    let r := compileSteps M hM n wFalse wTrue t gs cw
    Extends gs r.1 ∧ ValidGates n r.1 ∧ r.1.length ≤ gs.length + t * stepCost M M_cap ∧
      CfgValid M n r.1 r.2 ∧
      ∀ x : List Bool, x.length = n →
        wireVal gs x wFalse = false → wireVal gs x wTrue = true →
        ∀ l : List Bool, l.length + t * maxPushes M.tm ≤ M_cap →
          CfgVal M gs x cw (initList M.tm (l.map M.inputAlphabet.symm)) →
          CfgVal M r.1 x r.2 ((stepTotal M.tm)^[t] (initList M.tm (l.map M.inputAlphabet.symm))) := by
  induction t with
  | zero =>
    refine ⟨extends_refl gs, hv, by simp [compileSteps], hcw, ?_⟩
    intro x _ _ _ l _ hinit
    simpa [compileSteps] using hinit
  | succ t ih =>
    dsimp only [compileSteps]
    set r₁ := compileSteps M hM n wFalse wTrue t gs cw
    have hle₁ := extends_length_le ih.1
    have s2 := compileStep_spec M hM ih.2.1 (wFalse := wFalse) (wTrue := wTrue) (by omega) (by omega) ih.2.2.2.1
    refine ⟨extends_trans ih.1 s2.1, s2.2.1, ?_, s2.2.2.2.1, ?_⟩
    · have a1 := ih.2.2.1
      have a2 := s2.2.2.1
      calc _ ≤ r₁.1.length + stepCost M M_cap := a2
        _ ≤ gs.length + t * stepCost M M_cap + stepCost M M_cap := by omega
        _ = gs.length + (t + 1) * stepCost M M_cap := by ring
    · intro x hx hvf hvt l hCap hinit
      have hCap1 : l.length + t * maxPushes M.tm ≤ M_cap := by
        have : t * maxPushes M.tm ≤ (t + 1) * maxPushes M.tm :=
          Nat.mul_le_mul_right _ (Nat.le_succ t)
        omega
      have hc₁ := ih.2.2.2.2 x hx hvf hvt l hCap1 hinit
      have hpres := iterate_stepTotal_preserves M l t
      have hLenStep : ∀ k, (((stepTotal M.tm)^[t] (initList M.tm (l.map M.inputAlphabet.symm))).stk k).length +
          maxPushes M.tm ≤ M_cap := fun k => by
        have hk := hpres.2 k
        calc _ ≤ l.length + t * maxPushes M.tm + maxPushes M.tm := by omega
          _ = l.length + (t + 1) * maxPushes M.tm := by ring
          _ ≤ M_cap := hCap
      have hvf1 : wireVal r₁.1 x wFalse = false := by rw [wireVal_extends ih.1 hx hwf]; exact hvf
      have hvt1 : wireVal r₁.1 x wTrue = true := by rw [wireVal_extends ih.1 hx hwt]; exact hvt
      rw [Function.iterate_succ_apply']
      exact s2.2.2.2.2 x hx hvf1 hvt1 _ hpres.1 hLenStep hc₁

end CompileTM2

/- ### 第六部分：状态编码、分隔比特串引理、输入初始化电路与主定理 -/

private lemma bitEncode_list_bool_length (x : List Bool) :
    (BitstringEncoding.bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change (BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t).length =
      3 * (t.length + 1)
    rw [List.length_append, BitstringEncoding.length_delimit, List.length_singleton, ih]
    omega

private lemma bitEncode_list_bool_getElem? (x : List Bool) (j : ℕ) (hj : j < 3 * x.length) :
    (BitstringEncoding.bitEncode x)[j]? =
      if j % 3 = 0 then some true
      else if j % 3 = 1 then some (x[j / 3]'(by omega))
      else some false := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b t ih =>
    change ([true, b, false] ++ BitstringEncoding.bitEncode t)[j]? = _
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases h1 : j = 1
      · subst h1; simp
      · by_cases h2 : j = 2
        · subst h2; simp
        · have hj3 : 3 ≤ j := by omega
          rw [List.getElem?_append_right (by simpa using hj3)]
          simp only [List.length_cons, List.length_nil]
          have hlt : j - 3 < 3 * t.length := by
            simp only [List.length_cons] at hj; omega
          rw [ih (j - 3) hlt]
          have hm : (j - 3) % 3 = j % 3 := by omega
          have hd : (j - 3) / 3 + 1 = j / 3 := by omega
          rw [hm]
          split_ifs with c0 c1
          · rfl
          · congr 1
            have hidx : (b :: t)[j / 3]'(by simp only [List.length_cons]; omega) =
                t[(j - 3) / 3]'(by omega) := by
              simp only [← hd, List.getElem_cons_succ]
            exact hidx.symm
          · rfl

private lemma delimit_getElem? (l : List Bool) (j : ℕ) :
    (BitstringEncoding.delimit l)[j]? =
      if j < 2 * l.length then
        if j % 2 = 0 then some true else l[j / 2]?
      else if j = 2 * l.length then
        some false
      else none := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j => simp [BitstringEncoding.delimit]
  | cons b t ih =>
    change (true :: b :: BitstringEncoding.delimit t)[j]? = _
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp; omega
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [ih j]
        have hlen : 2 * (b :: t).length = 2 * t.length + 2 := by simp; omega
        rw [hlen]
        by_cases hlt : j < 2 * t.length
        · have hlt' : j + 2 < 2 * t.length + 2 := by omega
          rw [if_pos hlt, if_pos hlt']
          have hm : (j + 2) % 2 = j % 2 := by omega
          rw [hm]
          split_ifs
          · rfl
          · have hd : (j + 2) / 2 = j / 2 + 1 := by omega
            rw [hd, List.getElem?_cons_succ]
        · rw [if_neg hlt, if_neg (by omega : ¬ j + 2 < 2 * t.length + 2)]
          by_cases heq : j = 2 * t.length
          · rw [if_pos heq, if_pos (by omega)]
          · rw [if_neg heq, if_neg (by omega)]

private lemma bitEncode_pair_bool_length (s : List Bool) (b : Bool) :
    (BitstringEncoding.bitEncode (s, b)).length = 6 * s.length + 2 := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ [b]).length = _
  rw [List.length_append, BitstringEncoding.length_delimit, bitEncode_list_bool_length,
    List.length_singleton]
  omega

private lemma bitEncode_pair_bool_getElem? (s : List Bool) (b : Bool) (j : ℕ) :
    (BitstringEncoding.bitEncode (s, b))[j]? =
      if j < 6 * s.length then
        if j % 6 = 0 then some true
        else if j % 6 = 1 then some true
        else if j % 6 = 2 then some true
        else if j % 6 = 3 then s[j / 6]?
        else if j % 6 = 4 then some true
        else some false
      else if j = 6 * s.length then some false
      else if j = 6 * s.length + 1 then some b
      else none := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ [b])[j]? = _
  have hdl : (BitstringEncoding.delimit (BitstringEncoding.bitEncode s)).length =
      6 * s.length + 1 := by
    rw [BitstringEncoding.length_delimit, bitEncode_list_bool_length]
    omega
  by_cases hlt : j < 6 * s.length
  · rw [if_pos hlt, List.getElem?_append_left (by omega), delimit_getElem?]
    rw [bitEncode_list_bool_length]
    rw [if_pos (by omega : j < 2 * (3 * s.length))]
    by_cases hev : j % 2 = 0
    · rw [if_pos hev]
      have hmod : j % 6 = 0 ∨ j % 6 = 2 ∨ j % 6 = 4 := by omega
      rcases hmod with h0 | h2 | h4
      · simp [h0]
      · simp [h2]
      · simp [h4]
    · rw [if_neg hev]
      have hlt3 : j / 2 < 3 * s.length := by omega
      rw [bitEncode_list_bool_getElem? s (j / 2) hlt3]
      have hmod : j % 6 = 1 ∨ j % 6 = 3 ∨ j % 6 = 5 := by omega
      rcases hmod with h1 | h3 | h5
      · have hq : (j / 2) % 3 = 0 := by omega
        simp [h1, hq]
      · have hq : (j / 2) % 3 = 1 := by omega
        have hd : (j / 2) / 3 = j / 6 := by omega
        have hidx : j / 6 < s.length := by omega
        simp [h3, hq, hd, List.getElem?_eq_getElem hidx]
      · have hq : (j / 2) % 3 = 2 := by omega
        simp [h5, hq]
  · rw [if_neg hlt]
    by_cases h0 : j = 6 * s.length
    · rw [if_pos h0, List.getElem?_append_left (by omega), delimit_getElem?]
      rw [bitEncode_list_bool_length, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg h0]
      by_cases h1 : j = 6 * s.length + 1
      · rw [if_pos h1, List.getElem?_append_right (by omega), hdl, h1, Nat.sub_self]
        rfl
      · rw [if_neg h1, List.getElem?_eq_none]
        rw [List.length_append, hdl, List.length_singleton]
        omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma poly_eval_le_const_mul_pow (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ (p.support.sum fun i => p.coeff i) * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  apply Nat.mul_le_mul_left
  calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
    _ ≤ (m + 1) ^ p.natDegree :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (Polynomial.le_natDegree_of_mem_supp i hi)

private lemma evalsToInTime_stepTotal_le (tm : FinTM2) {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {T₀ T : ℕ}
    (h : TM2OutputsInTime tm l (some out) T₀) (hT : T₀ ≤ T) :
    (stepTotal tm)^[T] (initList tm l) = haltList tm out := by
  have h1 := iterate_stepTotal_of_bind tm h.steps (initList tm l) (haltList tm out) h.evals_in_steps
  have hle : h.steps ≤ T := h.steps_le_m.trans hT
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, h1, iterate_stepTotal_haltList]

/-- 定长状态编码：将长度不超过 `B` 的比特串编码为 `2 * B + 1` 比特（前 `B` 对为存在位与值位，末位补 `false`）。 -/
private def encState (B : ℕ) (s : List Bool) : List Bool :=
  List.ofFn (fun j : Fin (2 * B + 1) =>
    if j.val < 2 * B then
      if j.val % 2 = 0 then decide (j.val / 2 < s.length)
      else s[j.val / 2]?.getD false
    else false)

private lemma encState_length (B : ℕ) (s : List Bool) :
    (encState B s).length = 2 * B + 1 := by
  simp [encState]

private lemma encState_getElem_even (B : ℕ) (s : List Bool) {i : ℕ} (hi : i < B) :
    (encState B s)[2 * i]'(by rw [encState_length]; omega) = decide (i < s.length) := by
  simp only [encState, List.getElem_ofFn]
  have hlt : 2 * i < 2 * B := by omega
  have hm : (2 * i) % 2 = 0 := by omega
  have hd : (2 * i) / 2 = i := by omega
  rw [if_pos hlt, if_pos hm, hd]

private lemma encState_getElem_odd (B : ℕ) (s : List Bool) {i : ℕ} (hi : i < B) :
    (encState B s)[2 * i + 1]'(by rw [encState_length]; omega) = s[i]?.getD false := by
  simp only [encState, List.getElem_ofFn]
  have hlt : 2 * i + 1 < 2 * B := by omega
  have hm : ¬ (2 * i + 1) % 2 = 0 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  rw [if_pos hlt, if_neg hm, hd]

private lemma encState_getElem_last (B : ℕ) (s : List Bool) :
    (encState B s)[2 * B]'(by rw [encState_length]; omega) = false := by
  simp only [encState, List.getElem_ofFn]
  rw [if_neg (by omega)]

/-- 读出电路的初始配置构造：从 `encState B s` 构造 `M_out` 在 `bitEncode s` 上的初始配置导线。 -/
private noncomputable def buildInitRead (M : TM2ComputableAux Bool Bool) (B M_cap : ℕ) :
    List Gate × ℕ × ℕ × CfgWires M M_cap :=
  let m := 2 * B + 1
  let rF := addGate m [] (fun _ _ => false) 0 0
  let rT := addGate m rF.1 (fun _ _ => true) 0 0
  let wF := rF.2
  let wT := rT.2
  let cT := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  let cF := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  let cN := constOneHot wF wT (eCell M M.tm.k₀ none)
  let rStk := buildVec M_cap (fun j gs =>
    if j.val < 3 * B then
      let i := j.val / 3
      if j.val % 3 = 0 then
        oneHotMux m (2 * i) gs cT cN
      else if j.val % 3 = 1 then
        let rBit := oneHotMux m (2 * i + 1) gs cT cF
        oneHotMux m (2 * i) rBit.1 rBit.2 cN
      else
        oneHotMux m (2 * i) gs cF cN
    else
      (gs, cN)) rT.1
  let lW := constOneHot wF wT (eL M (some M.tm.main))
  let vW := constOneHot wF wT (eS M M.tm.initialState)
  let sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ := fun k j =>
    if hk : k = M.tm.k₀ then
      hk ▸ rStk.2 j
    else
      constOneHot wF wT (eCell M k none)
  (rStk.1, wF, wT, ⟨lW, vW, sW⟩)

private lemma buildInitRead_spec (M : TM2ComputableAux Bool Bool) (B M_cap : ℕ) :
    let m := 2 * B + 1
    let r := buildInitRead M B M_cap
    let gs := r.1
    let wF := r.2.1
    let wT := r.2.2.1
    let cw := r.2.2.2
    ValidGates m gs ∧ gs.length ≤ 2 + M_cap * (C_max M * 6) ∧
      wF < m + gs.length ∧ wT < m + gs.length ∧ CfgValid M m gs cw ∧
      ∀ s : List Bool, s.length ≤ B →
        let x := encState B s
        wireVal gs x wF = false ∧ wireVal gs x wT = true ∧
        CfgVal M gs x cw
          (initList M.tm ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)) := by
  dsimp only [buildInitRead]
  set m := 2 * B + 1
  have hm0 : 0 < m := by omega
  have sF := addGate_spec (validGates_nil m) (fun _ _ => false) (w₁ := 0) (w₂ := 0) hm0 hm0
  set rF := addGate m [] (fun _ _ => false) 0 0
  have sT := addGate_spec sF.2.1 (fun _ _ => true) (w₁ := 0) (w₂ := 0)
    (by have := sF.2.2.1; omega) (by have := sF.2.2.1; omega)
  set rT := addGate m rF.1 (fun _ _ => true) 0 0
  have hwfT : rF.2 < m + rT.1.length := by have := sF.2.2.2.1; have := sT.2.2.1; omega
  have hwtT : rT.2 < m + rT.1.length := sT.2.2.2.1
  set cT := constOneHot rF.2 rT.2
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  set cF := constOneHot rF.2 rT.2
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  set cN := constOneHot rF.2 rT.2 (eCell M M.tm.k₀ none)
  have hcT_v : OneHotValid m rT.1 cT := constOneHot_valid hwfT hwtT _
  have hcF_v : OneHotValid m rT.1 cF := constOneHot_valid hwfT hwtT _
  have hcN_v : OneHotValid m rT.1 cN := constOneHot_valid hwfT hwtT _
  have hC0 : C_card M M.tm.k₀ ≤ C_max M := C_card_le_C_max M M.tm.k₀
  let P : List Gate → Fin M_cap → (Fin (C_card M M.tm.k₀) → ℕ) → Prop := fun g j ws =>
    OneHotValid m g ws ∧
    ∀ s : List Bool, s.length ≤ B →
      OneHotVal g (encState B s) ws
        (eCell M M.tm.k₀ (cellOf M M.tm.k₀
          (((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)[j.val]?)))
  have hP_mono : ∀ {g₁ g₂ j ws}, Extends g₁ g₂ → P g₁ j ws → P g₂ j ws := by
    intro g₁ g₂ j ws hext hp
    exact ⟨oneHotValid_extends hext hp.1, fun s hs =>
      oneHotVal_extends hext (encState_length B s) hp.1 (hp.2 s hs)⟩
  have hvfT : ∀ s : List Bool, wireVal rT.1 (encState B s) rF.2 = false := fun s => by
    rw [wireVal_extends sT.1 (encState_length B s) sF.2.2.2.1, sF.2.2.2.2 _ (encState_length B s)]
  have hvtT : ∀ s : List Bool, wireVal rT.1 (encState B s) rT.2 = true := fun s =>
    sT.2.2.2.2 _ (encState_length B s)
  have sStk := buildVec_spec m rT.1 M_cap P hP_mono (C_max M * 6)
    (fun j gs =>
      if j.val < 3 * B then
        let i := j.val / 3
        if j.val % 3 = 0 then
          oneHotMux m (2 * i) gs cT cN
        else if j.val % 3 = 1 then
          let rBit := oneHotMux m (2 * i + 1) gs cT cF
          oneHotMux m (2 * i) rBit.1 rBit.2 cN
        else
          oneHotMux m (2 * i) gs cF cN
      else
        (gs, cN))
    (fun j gs he hg => by
      have hle := extends_length_le he
      have hcT_g := oneHotValid_extends he hcT_v
      have hcF_g := oneHotValid_extends he hcF_v
      have hcN_g := oneHotValid_extends he hcN_v
      have hvf_g : ∀ s, wireVal gs (encState B s) rF.2 = false := fun s => by
        rw [wireVal_extends he (encState_length B s) hwfT, hvfT s]
      have hvt_g : ∀ s, wireVal gs (encState B s) rT.2 = true := fun s => by
        rw [wireVal_extends he (encState_length B s) hwtT, hvtT s]
      by_cases hj : j.val < 3 * B
      · simp only [if_pos hj]
        set i := j.val / 3
        have hiB : i < B := by omega
        have hwEven : 2 * i < m + gs.length := by omega
        have hwOdd : 2 * i + 1 < m + gs.length := by omega
        by_cases hm0' : j.val % 3 = 0
        · simp only [if_pos hm0']
          have sm := oneHotMux_spec hg (sel := 2 * i) hwEven hcT_g hcN_g
          refine ⟨sm.1, sm.2.1, ?_, sm.2.2.2.1, ?_⟩
          · have h1 := sm.2.2.1; nlinarith
          · intro s hs
            have hsel : wireVal gs (encState B s) (2 * i) = decide (i < s.length) := by
              rw [wireVal_input gs (encState_length B s) (by omega), encState_getElem_even B s hiB]
            by_cases his : i < s.length
            · have hselT : wireVal gs (encState B s) (2 * i) = true := by
                rw [hsel, decide_eq_true his]
              have hget : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)[j.val]? =
                  some (M.inputAlphabet.symm true) := by
                rw [List.getElem?_map, bitEncode_list_bool_getElem? s j.val (by omega), if_pos hm0']
                rfl
              rw [hget]
              have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm true)) =
                  some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩ := by
                simp [cellOf, input_mem_reachSym M]
              rw [hcell]
              exact (sm.2.2.2.2 _ (encState_length B s)).1 _ hselT
                (constOneHot_val (hvf_g s) (hvt_g s) _)
            · have hselF : wireVal gs (encState B s) (2 * i) = false := by
                rw [hsel, decide_eq_false his]
              have hge : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm).length ≤ j.val := by
                rw [List.length_map, bitEncode_list_bool_length]; omega
              rw [List.getElem?_eq_none hge]
              simpa [cellOf] using (sm.2.2.2.2 _ (encState_length B s)).2 _ hselF
                (constOneHot_val (hvf_g s) (hvt_g s) _)
        · simp only [if_neg hm0']
          by_cases hm1' : j.val % 3 = 1
          · simp only [if_pos hm1']
            have sm1 := oneHotMux_spec hg (sel := 2 * i + 1) hwOdd hcT_g hcF_g
            set rBit := oneHotMux m (2 * i + 1) gs cT cF
            have hle1 := extends_length_le sm1.1
            have sm2 := oneHotMux_spec sm1.2.1 (sel := 2 * i) (by omega)
              sm1.2.2.2.1 (oneHotValid_extends sm1.1 hcN_g)
            refine ⟨extends_trans sm1.1 sm2.1, sm2.2.1, ?_, sm2.2.2.2.1, ?_⟩
            · have h1 := sm1.2.2.1; have h2 := sm2.2.2.1; nlinarith
            · intro s hs
              have hsel : wireVal rBit.1 (encState B s) (2 * i) = decide (i < s.length) := by
                rw [wireVal_input rBit.1 (encState_length B s) (by omega), encState_getElem_even B s hiB]
              by_cases his : i < s.length
              · have hselT : wireVal rBit.1 (encState B s) (2 * i) = true := by
                  rw [hsel, decide_eq_true his]
                have hget : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)[j.val]? =
                    some (M.inputAlphabet.symm (s[i]'his)) := by
                  rw [List.getElem?_map, bitEncode_list_bool_getElem? s j.val (by omega),
                    if_neg hm0', if_pos hm1']
                  rfl
                rw [hget]
                have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm (s[i]'his))) =
                    some ⟨M.inputAlphabet.symm (s[i]'his), input_mem_reachSym M _⟩ := by
                  simp [cellOf, input_mem_reachSym M]
                rw [hcell]
                have hbitSel : wireVal gs (encState B s) (2 * i + 1) = s[i]'his := by
                  rw [wireVal_input gs (encState_length B s) (by omega), encState_getElem_odd B s hiB,
                    List.getElem?_eq_getElem his]
                  rfl
                have hBitVal : OneHotVal rBit.1 (encState B s) rBit.2
                    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm (s[i]'his),
                      input_mem_reachSym M _⟩)) := by
                  cases hbv : s[i]'his
                  · rw [hbv] at hbitSel
                    exact (sm1.2.2.2.2 _ (encState_length B s)).2 _ hbitSel
                      (constOneHot_val (hvf_g s) (hvt_g s) _)
                  · rw [hbv] at hbitSel
                    exact (sm1.2.2.2.2 _ (encState_length B s)).1 _ hbitSel
                      (constOneHot_val (hvf_g s) (hvt_g s) _)
                exact (sm2.2.2.2.2 _ (encState_length B s)).1 _ hselT hBitVal
              · have hselF : wireVal rBit.1 (encState B s) (2 * i) = false := by
                  rw [hsel, decide_eq_false his]
                have hge : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm).length ≤ j.val := by
                  rw [List.length_map, bitEncode_list_bool_length]; omega
                rw [List.getElem?_eq_none hge]
                have hN1 := oneHotVal_extends sm1.1 (encState_length B s) hcN_g
                  (constOneHot_val (hvf_g s) (hvt_g s) _)
                simpa [cellOf] using (sm2.2.2.2.2 _ (encState_length B s)).2 _ hselF hN1
          · simp only [if_neg hm1']
            have sm := oneHotMux_spec hg (sel := 2 * i) hwEven hcF_g hcN_g
            refine ⟨sm.1, sm.2.1, ?_, sm.2.2.2.1, ?_⟩
            · have h1 := sm.2.2.1; nlinarith
            · intro s hs
              have hsel : wireVal gs (encState B s) (2 * i) = decide (i < s.length) := by
                rw [wireVal_input gs (encState_length B s) (by omega), encState_getElem_even B s hiB]
              by_cases his : i < s.length
              · have hselT : wireVal gs (encState B s) (2 * i) = true := by
                  rw [hsel, decide_eq_true his]
                have hget : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)[j.val]? =
                    some (M.inputAlphabet.symm false) := by
                  rw [List.getElem?_map, bitEncode_list_bool_getElem? s j.val (by omega),
                    if_neg hm0', if_neg hm1']
                  rfl
                rw [hget]
                have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm false)) =
                    some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩ := by
                  simp [cellOf, input_mem_reachSym M]
                rw [hcell]
                exact (sm.2.2.2.2 _ (encState_length B s)).1 _ hselT
                  (constOneHot_val (hvf_g s) (hvt_g s) _)
              · have hselF : wireVal gs (encState B s) (2 * i) = false := by
                  rw [hsel, decide_eq_false his]
                have hge : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm).length ≤ j.val := by
                  rw [List.length_map, bitEncode_list_bool_length]; omega
                rw [List.getElem?_eq_none hge]
                simpa [cellOf] using (sm.2.2.2.2 _ (encState_length B s)).2 _ hselF
                  (constOneHot_val (hvf_g s) (hvt_g s) _)
      · simp only [if_neg hj]
        refine ⟨extends_refl gs, hg, by omega, hcN_g, ?_⟩
        intro s hs
        have hge : ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm).length ≤ j.val := by
          rw [List.length_map, bitEncode_list_bool_length]; omega
        rw [List.getElem?_eq_none hge]
        simpa [cellOf] using constOneHot_val (hvf_g s) (hvt_g s) _
    )
    (extends_refl rT.1) sT.2.1
  set rStk := buildVec M_cap _ rT.1
  have hleStk := extends_length_le sStk.1
  have hwf : rF.2 < m + rStk.1.length := by omega
  have hwt : rT.2 < m + rStk.1.length := by omega
  have hlen : rStk.1.length ≤ 2 + M_cap * (C_max M * 6) := by
    have a1 := sF.2.2.1
    have a2 := sT.2.2.1
    have a3 := sStk.2.2.1
    simp at a1
    omega
  refine ⟨sStk.2.1, hlen, hwf, hwt, ?_, ?_⟩
  · refine ⟨constOneHot_valid hwf hwt _, constOneHot_valid hwf hwt _, ?_⟩
    intro k j
    dsimp only
    split_ifs with hk
    · subst hk; exact (sStk.2.2.2 j).1
    · exact constOneHot_valid hwf hwt _
  · intro s hs
    have hvf : wireVal rStk.1 (encState B s) rF.2 = false := by
      rw [wireVal_extends sStk.1 (encState_length B s) hwfT, hvfT s]
    have hvt : wireVal rStk.1 (encState B s) rT.2 = true := by
      rw [wireVal_extends sStk.1 (encState_length B s) hwtT, hvtT s]
    refine ⟨hvf, hvt, constOneHot_val hvf hvt _, constOneHot_val hvf hvt _, ?_⟩
    intro k j
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hInitStk :
          (initList M.tm ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)).stk M.tm.k₀ =
            (BitstringEncoding.bitEncode s).map M.inputAlphabet.symm := by
        simp [initList]
      rw [hInitStk]
      dsimp only
      rw [dif_pos rfl]
      exact (sStk.2.2.2 j).2 s hs
    · have hInitOther :
          (initList M.tm ((BitstringEncoding.bitEncode s).map M.inputAlphabet.symm)).stk k = [] := by
        simp [initList, hk]
      rw [hInitOther, List.getElem?_nil]
      dsimp only
      rw [dif_neg hk]
      simpa [cellOf] using constOneHot_val hvf hvt (eCell M k none)

/-- 更新电路单个栈槽位的独热导线构造（拆分以保持类型检查轻量）。 -/
private noncomputable def buildStepCell (M : TM2ComputableAux Bool Bool) (B wF wT : ℕ)
    (isLen presWire : Fin (B + 1) → ℕ) (j : ℕ) (gs : List Gate) :
    List Gate × (Fin (C_card M M.tm.k₀) → ℕ) :=
  let m := 2 * B + 1
  let nIn := m + 1
  let cT := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  let cF := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  let cN := constOneHot wF wT (eCell M M.tm.k₀ none)
  if hj : j < 6 * B + 2 then
    let i : Fin (B + 1) := ⟨j / 6, by omega⟩
    let r := j % 6
    if r = 0 then
      let r1 := oneHotMux nIn (isLen i) gs cF cN
      oneHotMux nIn (presWire i) r1.1 cT r1.2
    else if r = 1 then
      let rB := oneHotMux nIn m gs cT cF
      let r1 := oneHotMux nIn (isLen i) rB.1 rB.2 cN
      oneHotMux nIn (presWire i) r1.1 cT r1.2
    else if r = 2 then
      oneHotMux nIn (presWire i) gs cT cN
    else if r = 3 then
      let rBit := oneHotMux nIn (2 * i.val + 1) gs cT cF
      oneHotMux nIn (presWire i) rBit.1 rBit.2 cN
    else if r = 4 then
      oneHotMux nIn (presWire i) gs cT cN
    else
      oneHotMux nIn (presWire i) gs cF cN
  else
    (gs, cN)

private lemma buildStepCell_r0 (M : TM2ComputableAux Bool Bool) {B wF wT : ℕ}
    {isLen presWire : Fin (B + 1) → ℕ} {j : ℕ} (hj : j < 6 * B + 2) (hr0 : j % 6 = 0)
    {gs : List Gate} (hg : ValidGates (2 * B + 2) gs)
    (hwf : wF < 2 * B + 2 + gs.length) (hwt : wT < 2 * B + 2 + gs.length)
    (hvf : ∀ s b, wireVal gs (encState B s ++ [b]) wF = false)
    (hvt : ∀ s b, wireVal gs (encState B s ++ [b]) wT = true)
    (hPresV : ∀ i : Fin (B + 1), presWire i < 2 * B + 2 + gs.length)
    (hLenV : ∀ i : Fin (B + 1), isLen i < 2 * B + 2 + gs.length)
    (hPresVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (presWire i) = decide (i.val < s.length))
    (hLenVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (isLen i) = decide (s.length = i.val)) :
    let r := buildStepCell M B wF wT isLen presWire j gs
    Extends gs r.1 ∧ ValidGates (2 * B + 2) r.1 ∧ r.1.length ≤ gs.length + C_max M * 9 ∧
      OneHotValid (2 * B + 2) r.1 r.2 ∧
      ∀ (s : List Bool) (b : Bool), s.length ≤ B →
        OneHotVal r.1 (encState B s ++ [b]) r.2
          (eCell M M.tm.k₀ (cellOf M M.tm.k₀
            (((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)[j]?))) := by
  have hxLen : ∀ (s : List Bool) (b : Bool), (encState B s ++ [b]).length = 2 * B + 2 := fun s b => by
    rw [List.length_append, encState_length, List.length_singleton]
  have hC0 : C_card M M.tm.k₀ ≤ C_max M := C_card_le_C_max M M.tm.k₀
  dsimp only [buildStepCell]
  rw [dif_pos hj, if_pos hr0]
  set i : Fin (B + 1) := ⟨j / 6, by omega⟩
  have hi_eq : i.val = j / 6 := rfl
  set cT := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  set cF := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  set cN := constOneHot wF wT (eCell M M.tm.k₀ none)
  have hcT_g : OneHotValid (2 * B + 2) gs cT := constOneHot_valid hwf hwt _
  have hcF_g : OneHotValid (2 * B + 2) gs cF := constOneHot_valid hwf hwt _
  have hcN_g : OneHotValid (2 * B + 2) gs cN := constOneHot_valid hwf hwt _
  have sm1 := oneHotMux_spec hg (sel := isLen i) (hLenV i) hcF_g hcN_g
  set r1 := oneHotMux (2 * B + 2) (isLen i) gs cF cN
  have hle1 := extends_length_le sm1.1
  have sm2 := oneHotMux_spec sm1.2.1 (sel := presWire i) (by have := hPresV i; omega)
    (oneHotValid_extends sm1.1 hcT_g) sm1.2.2.2.1
  refine ⟨extends_trans sm1.1 sm2.1, sm2.2.1, ?_, sm2.2.2.2.1, ?_⟩
  · have a1 := sm1.2.2.1; have a2 := sm2.2.2.1; nlinarith
  · intro s b hs
    have hp1 : wireVal r1.1 (encState B s ++ [b]) (presWire i) = decide (i.val < s.length) := by
      rw [wireVal_extends sm1.1 (hxLen s b) (hPresV i), hPresVal i s b hs]
    rw [List.getElem?_map, bitEncode_pair_bool_getElem? s b j]
    by_cases his : i.val < s.length
    · have hlt : j < 6 * s.length := by omega
      rw [if_pos hlt, if_pos hr0, Option.map_some]
      have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm true)) =
          some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩ := by
        simp [cellOf, input_mem_reachSym M]
      rw [hcell]
      exact (sm2.2.2.2.2 _ (hxLen s b)).1 _ (by rw [hp1, decide_eq_true his])
        (oneHotVal_extends sm1.1 (hxLen s b) hcT_g (constOneHot_val (hvf s b) (hvt s b) _))
    · have hnlt : ¬ j < 6 * s.length := by omega
      rw [if_neg hnlt]
      have hpF : wireVal r1.1 (encState B s ++ [b]) (presWire i) = false := by
        rw [hp1, decide_eq_false his]
      by_cases heq : s.length = i.val
      · have hjEq : j = 6 * s.length := by omega
        rw [if_pos hjEq, Option.map_some]
        have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm false)) =
            some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩ := by
          simp [cellOf, input_mem_reachSym M]
        rw [hcell]
        have hr1v := (sm1.2.2.2.2 _ (hxLen s b)).1 _
          (by rw [hLenVal i s b hs, decide_eq_true heq])
          (constOneHot_val (hvf s b) (hvt s b) _)
        exact (sm2.2.2.2.2 _ (hxLen s b)).2 _ hpF hr1v
      · have hne0 : j ≠ 6 * s.length := by omega
        have hne1 : j ≠ 6 * s.length + 1 := by omega
        rw [if_neg hne0, if_neg hne1, Option.map_none]
        have hr1v := (sm1.2.2.2.2 _ (hxLen s b)).2 _
          (by rw [hLenVal i s b hs, decide_eq_false heq])
          (constOneHot_val (hvf s b) (hvt s b) _)
        simpa [cellOf] using (sm2.2.2.2.2 _ (hxLen s b)).2 _ hpF hr1v

private lemma buildStepCell_r1 (M : TM2ComputableAux Bool Bool) {B wF wT : ℕ}
    {isLen presWire : Fin (B + 1) → ℕ} {j : ℕ} (hj : j < 6 * B + 2) (hr1 : j % 6 = 1)
    {gs : List Gate} (hg : ValidGates (2 * B + 2) gs)
    (hwf : wF < 2 * B + 2 + gs.length) (hwt : wT < 2 * B + 2 + gs.length)
    (hvf : ∀ s b, wireVal gs (encState B s ++ [b]) wF = false)
    (hvt : ∀ s b, wireVal gs (encState B s ++ [b]) wT = true)
    (hPresV : ∀ i : Fin (B + 1), presWire i < 2 * B + 2 + gs.length)
    (hLenV : ∀ i : Fin (B + 1), isLen i < 2 * B + 2 + gs.length)
    (hPresVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (presWire i) = decide (i.val < s.length))
    (hLenVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (isLen i) = decide (s.length = i.val)) :
    let r := buildStepCell M B wF wT isLen presWire j gs
    Extends gs r.1 ∧ ValidGates (2 * B + 2) r.1 ∧ r.1.length ≤ gs.length + C_max M * 9 ∧
      OneHotValid (2 * B + 2) r.1 r.2 ∧
      ∀ (s : List Bool) (b : Bool), s.length ≤ B →
        OneHotVal r.1 (encState B s ++ [b]) r.2
          (eCell M M.tm.k₀ (cellOf M M.tm.k₀
            (((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)[j]?))) := by
  have hxLen : ∀ (s : List Bool) (b : Bool), (encState B s ++ [b]).length = 2 * B + 2 := fun s b => by
    rw [List.length_append, encState_length, List.length_singleton]
  have hxBit : ∀ (s : List Bool) (b : Bool),
      (encState B s ++ [b])[2 * B + 1]'(by rw [hxLen]; omega) = b := fun s b => by
    rw [List.getElem_append_right (by rw [encState_length])]
    simp [encState_length]
  have hC0 : C_card M M.tm.k₀ ≤ C_max M := C_card_le_C_max M M.tm.k₀
  have hr0 : ¬ j % 6 = 0 := by omega
  dsimp only [buildStepCell]
  rw [dif_pos hj, if_neg hr0, if_pos hr1]
  set i : Fin (B + 1) := ⟨j / 6, by omega⟩
  have hi_eq : i.val = j / 6 := rfl
  set cT := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  set cF := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  set cN := constOneHot wF wT (eCell M M.tm.k₀ none)
  have hcT_g : OneHotValid (2 * B + 2) gs cT := constOneHot_valid hwf hwt _
  have hcF_g : OneHotValid (2 * B + 2) gs cF := constOneHot_valid hwf hwt _
  have hcN_g : OneHotValid (2 * B + 2) gs cN := constOneHot_valid hwf hwt _
  have smB := oneHotMux_spec hg (sel := 2 * B + 1) (by omega) hcT_g hcF_g
  set rB := oneHotMux (2 * B + 2) (2 * B + 1) gs cT cF
  have hleB := extends_length_le smB.1
  have sm1 := oneHotMux_spec smB.2.1 (sel := isLen i) (by have := hLenV i; omega)
    smB.2.2.2.1 (oneHotValid_extends smB.1 hcN_g)
  set r1 := oneHotMux (2 * B + 2) (isLen i) rB.1 rB.2 cN
  have hle1 := extends_length_le sm1.1
  have hextB1 : Extends gs r1.1 := extends_trans smB.1 sm1.1
  have sm2 := oneHotMux_spec sm1.2.1 (sel := presWire i) (by have := hPresV i; omega)
    (oneHotValid_extends hextB1 hcT_g) sm1.2.2.2.1
  refine ⟨extends_trans hextB1 sm2.1, sm2.2.1, ?_, sm2.2.2.2.1, ?_⟩
  · have a0 := smB.2.2.1; have a1 := sm1.2.2.1; have a2 := sm2.2.2.1; nlinarith
  · intro s b hs
    have hp1 : wireVal r1.1 (encState B s ++ [b]) (presWire i) = decide (i.val < s.length) := by
      rw [wireVal_extends hextB1 (hxLen s b) (hPresV i), hPresVal i s b hs]
    rw [List.getElem?_map, bitEncode_pair_bool_getElem? s b j]
    by_cases his : i.val < s.length
    · have hlt : j < 6 * s.length := by omega
      rw [if_pos hlt, if_neg hr0, if_pos hr1, Option.map_some]
      have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm true)) =
          some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩ := by
        simp [cellOf, input_mem_reachSym M]
      rw [hcell]
      exact (sm2.2.2.2.2 _ (hxLen s b)).1 _ (by rw [hp1, decide_eq_true his])
        (oneHotVal_extends hextB1 (hxLen s b) hcT_g (constOneHot_val (hvf s b) (hvt s b) _))
    · have hnlt : ¬ j < 6 * s.length := by omega
      rw [if_neg hnlt]
      have hpF : wireVal r1.1 (encState B s ++ [b]) (presWire i) = false := by
        rw [hp1, decide_eq_false his]
      have hLenB : wireVal rB.1 (encState B s ++ [b]) (isLen i) = decide (s.length = i.val) := by
        rw [wireVal_extends smB.1 (hxLen s b) (hLenV i), hLenVal i s b hs]
      by_cases heq : s.length = i.val
      · have hne0 : j ≠ 6 * s.length := by omega
        have hjEq : j = 6 * s.length + 1 := by omega
        rw [if_neg hne0, if_pos hjEq, Option.map_some]
        have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm b)) =
            some ⟨M.inputAlphabet.symm b, input_mem_reachSym M b⟩ := by
          simp [cellOf, input_mem_reachSym M]
        rw [hcell]
        have hbm : wireVal gs (encState B s ++ [b]) (2 * B + 1) = b := by
          rw [wireVal_input gs (hxLen s b) (by omega), hxBit s b]
        have hrBv : OneHotVal rB.1 (encState B s ++ [b]) rB.2
            (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm b, input_mem_reachSym M b⟩)) := by
          cases b
          · exact (smB.2.2.2.2 _ (hxLen s false)).2 _ hbm
              (constOneHot_val (hvf s false) (hvt s false) _)
          · exact (smB.2.2.2.2 _ (hxLen s true)).1 _ hbm
              (constOneHot_val (hvf s true) (hvt s true) _)
        have hr1v := (sm1.2.2.2.2 _ (hxLen s b)).1 _
          (by rw [hLenB, decide_eq_true heq]) hrBv
        exact (sm2.2.2.2.2 _ (hxLen s b)).2 _ hpF hr1v
      · have hne0 : j ≠ 6 * s.length := by omega
        have hne1 : j ≠ 6 * s.length + 1 := by omega
        rw [if_neg hne0, if_neg hne1, Option.map_none]
        have hr1v := (sm1.2.2.2.2 _ (hxLen s b)).2 _
          (by rw [hLenB, decide_eq_false heq])
          (oneHotVal_extends smB.1 (hxLen s b) hcN_g (constOneHot_val (hvf s b) (hvt s b) _))
        simpa [cellOf] using (sm2.2.2.2.2 _ (hxLen s b)).2 _ hpF hr1v

private lemma buildStepCell_r3 (M : TM2ComputableAux Bool Bool) {B wF wT : ℕ}
    {isLen presWire : Fin (B + 1) → ℕ} {j : ℕ} (hj : j < 6 * B + 2) (hr3 : j % 6 = 3)
    {gs : List Gate} (hg : ValidGates (2 * B + 2) gs)
    (hwf : wF < 2 * B + 2 + gs.length) (hwt : wT < 2 * B + 2 + gs.length)
    (hvf : ∀ s b, wireVal gs (encState B s ++ [b]) wF = false)
    (hvt : ∀ s b, wireVal gs (encState B s ++ [b]) wT = true)
    (hPresV : ∀ i : Fin (B + 1), presWire i < 2 * B + 2 + gs.length)
    (hPresVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (presWire i) = decide (i.val < s.length)) :
    let r := buildStepCell M B wF wT isLen presWire j gs
    Extends gs r.1 ∧ ValidGates (2 * B + 2) r.1 ∧ r.1.length ≤ gs.length + C_max M * 9 ∧
      OneHotValid (2 * B + 2) r.1 r.2 ∧
      ∀ (s : List Bool) (b : Bool), s.length ≤ B →
        OneHotVal r.1 (encState B s ++ [b]) r.2
          (eCell M M.tm.k₀ (cellOf M M.tm.k₀
            (((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)[j]?))) := by
  have hxLen : ∀ (s : List Bool) (b : Bool), (encState B s ++ [b]).length = 2 * B + 2 := fun s b => by
    rw [List.length_append, encState_length, List.length_singleton]
  have hxOdd : ∀ (s : List Bool) (b : Bool) {i : ℕ} (hi : i < B),
      (encState B s ++ [b])[2 * i + 1]'(by rw [hxLen]; omega) = s[i]?.getD false := by
    intro s b i hi
    rw [List.getElem_append_left (by rw [encState_length]; omega)]
    exact encState_getElem_odd B s hi
  have hC0 : C_card M M.tm.k₀ ≤ C_max M := C_card_le_C_max M M.tm.k₀
  have hr0 : ¬ j % 6 = 0 := by omega
  have hr1 : ¬ j % 6 = 1 := by omega
  have hr2 : ¬ j % 6 = 2 := by omega
  dsimp only [buildStepCell]
  rw [dif_pos hj, if_neg hr0, if_neg hr1, if_neg hr2, if_pos hr3]
  set i : Fin (B + 1) := ⟨j / 6, by omega⟩
  have hi_eq : i.val = j / 6 := rfl
  have hiB : i.val < B := by omega
  set cT := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  set cF := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  set cN := constOneHot wF wT (eCell M M.tm.k₀ none)
  have hcT_g : OneHotValid (2 * B + 2) gs cT := constOneHot_valid hwf hwt _
  have hcF_g : OneHotValid (2 * B + 2) gs cF := constOneHot_valid hwf hwt _
  have hcN_g : OneHotValid (2 * B + 2) gs cN := constOneHot_valid hwf hwt _
  have sm1 := oneHotMux_spec hg (sel := 2 * i.val + 1) (by omega) hcT_g hcF_g
  set rBit := oneHotMux (2 * B + 2) (2 * i.val + 1) gs cT cF
  have hle1 := extends_length_le sm1.1
  have sm2 := oneHotMux_spec sm1.2.1 (sel := presWire i) (by have := hPresV i; omega)
    sm1.2.2.2.1 (oneHotValid_extends sm1.1 hcN_g)
  refine ⟨extends_trans sm1.1 sm2.1, sm2.2.1, ?_, sm2.2.2.2.1, ?_⟩
  · have a1 := sm1.2.2.1; have a2 := sm2.2.2.1; nlinarith
  · intro s b hs
    have hp1 : wireVal rBit.1 (encState B s ++ [b]) (presWire i) =
        decide (i.val < s.length) := by
      rw [wireVal_extends sm1.1 (hxLen s b) (hPresV i), hPresVal i s b hs]
    rw [List.getElem?_map, bitEncode_pair_bool_getElem? s b j]
    by_cases his : i.val < s.length
    · have hlt : j < 6 * s.length := by omega
      rw [if_pos hlt, if_neg hr0, if_neg hr1, if_neg hr2, if_pos hr3]
      have hget : s[j / 6]? = some (s[i.val]'his) := List.getElem?_eq_getElem his
      rw [hget, Option.map_some]
      have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm (s[i.val]'his))) =
          some ⟨M.inputAlphabet.symm (s[i.val]'his), input_mem_reachSym M _⟩ := by
        simp [cellOf, input_mem_reachSym M]
      rw [hcell]
      have hbitSel : wireVal gs (encState B s ++ [b]) (2 * i.val + 1) = s[i.val]'his := by
        rw [wireVal_input gs (hxLen s b) (by omega), hxOdd s b hiB, List.getElem?_eq_getElem his]
        rfl
      have hBitVal : OneHotVal rBit.1 (encState B s ++ [b]) rBit.2
          (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm (s[i.val]'his),
            input_mem_reachSym M _⟩)) := by
        cases hbv : s[i.val]'his
        · rw [hbv] at hbitSel
          exact (sm1.2.2.2.2 _ (hxLen s b)).2 _ hbitSel (constOneHot_val (hvf s b) (hvt s b) _)
        · rw [hbv] at hbitSel
          exact (sm1.2.2.2.2 _ (hxLen s b)).1 _ hbitSel (constOneHot_val (hvf s b) (hvt s b) _)
      exact (sm2.2.2.2.2 _ (hxLen s b)).1 _ (by rw [hp1, decide_eq_true his]) hBitVal
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Option.map_none]
      have hN1 := oneHotVal_extends sm1.1 (hxLen s b) hcN_g (constOneHot_val (hvf s b) (hvt s b) _)
      simpa [cellOf] using (sm2.2.2.2.2 _ (hxLen s b)).2 _
        (by rw [hp1, decide_eq_false his]) hN1

private lemma buildStepCell_r245 (M : TM2ComputableAux Bool Bool) {B wF wT : ℕ}
    {isLen presWire : Fin (B + 1) → ℕ} {j : ℕ} (hj : j < 6 * B + 2)
    (hr0 : ¬ j % 6 = 0) (hr1 : ¬ j % 6 = 1) (hr3 : ¬ j % 6 = 3)
    {gs : List Gate} (hg : ValidGates (2 * B + 2) gs)
    (hwf : wF < 2 * B + 2 + gs.length) (hwt : wT < 2 * B + 2 + gs.length)
    (hvf : ∀ s b, wireVal gs (encState B s ++ [b]) wF = false)
    (hvt : ∀ s b, wireVal gs (encState B s ++ [b]) wT = true)
    (hPresV : ∀ i : Fin (B + 1), presWire i < 2 * B + 2 + gs.length)
    (hPresVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (presWire i) = decide (i.val < s.length)) :
    let r := buildStepCell M B wF wT isLen presWire j gs
    Extends gs r.1 ∧ ValidGates (2 * B + 2) r.1 ∧ r.1.length ≤ gs.length + C_max M * 9 ∧
      OneHotValid (2 * B + 2) r.1 r.2 ∧
      ∀ (s : List Bool) (b : Bool), s.length ≤ B →
        OneHotVal r.1 (encState B s ++ [b]) r.2
          (eCell M M.tm.k₀ (cellOf M M.tm.k₀
            (((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)[j]?))) := by
  have hxLen : ∀ (s : List Bool) (b : Bool), (encState B s ++ [b]).length = 2 * B + 2 := fun s b => by
    rw [List.length_append, encState_length, List.length_singleton]
  have hC0 : C_card M M.tm.k₀ ≤ C_max M := C_card_le_C_max M M.tm.k₀
  dsimp only [buildStepCell]
  rw [dif_pos hj, if_neg hr0, if_neg hr1]
  set i : Fin (B + 1) := ⟨j / 6, by omega⟩
  have hi_eq : i.val = j / 6 := rfl
  set cT := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩))
  set cF := constOneHot wF wT
    (eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩))
  set cN := constOneHot wF wT (eCell M M.tm.k₀ none)
  have hcT_g : OneHotValid (2 * B + 2) gs cT := constOneHot_valid hwf hwt _
  have hcF_g : OneHotValid (2 * B + 2) gs cF := constOneHot_valid hwf hwt _
  have hcN_g : OneHotValid (2 * B + 2) gs cN := constOneHot_valid hwf hwt _
  by_cases hr2 : j % 6 = 2
  · rw [if_pos hr2]
    have sm := oneHotMux_spec hg (sel := presWire i) (hPresV i) hcT_g hcN_g
    refine ⟨sm.1, sm.2.1, ?_, sm.2.2.2.1, ?_⟩
    · have a1 := sm.2.2.1; nlinarith
    · intro s b hs
      rw [List.getElem?_map, bitEncode_pair_bool_getElem? s b j]
      by_cases his : i.val < s.length
      · rw [if_pos (by omega), if_neg hr0, if_neg hr1, if_pos hr2, Option.map_some]
        have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm true)) =
            some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩ := by
          simp [cellOf, input_mem_reachSym M]
        rw [hcell]
        exact (sm.2.2.2.2 _ (hxLen s b)).1 _ (by rw [hPresVal i s b hs, decide_eq_true his])
          (constOneHot_val (hvf s b) (hvt s b) _)
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Option.map_none]
        simpa [cellOf] using (sm.2.2.2.2 _ (hxLen s b)).2 _
          (by rw [hPresVal i s b hs, decide_eq_false his])
          (constOneHot_val (hvf s b) (hvt s b) _)
  · rw [if_neg hr2, if_neg hr3]
    by_cases hr4 : j % 6 = 4
    · rw [if_pos hr4]
      have sm := oneHotMux_spec hg (sel := presWire i) (hPresV i) hcT_g hcN_g
      refine ⟨sm.1, sm.2.1, ?_, sm.2.2.2.1, ?_⟩
      · have a1 := sm.2.2.1; nlinarith
      · intro s b hs
        rw [List.getElem?_map, bitEncode_pair_bool_getElem? s b j]
        by_cases his : i.val < s.length
        · rw [if_pos (by omega), if_neg hr0, if_neg hr1, if_neg hr2, if_neg hr3, if_pos hr4,
            Option.map_some]
          have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm true)) =
              some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩ := by
            simp [cellOf, input_mem_reachSym M]
          rw [hcell]
          exact (sm.2.2.2.2 _ (hxLen s b)).1 _ (by rw [hPresVal i s b hs, decide_eq_true his])
            (constOneHot_val (hvf s b) (hvt s b) _)
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Option.map_none]
          simpa [cellOf] using (sm.2.2.2.2 _ (hxLen s b)).2 _
            (by rw [hPresVal i s b hs, decide_eq_false his])
            (constOneHot_val (hvf s b) (hvt s b) _)
    · rw [if_neg hr4]
      have sm := oneHotMux_spec hg (sel := presWire i) (hPresV i) hcF_g hcN_g
      refine ⟨sm.1, sm.2.1, ?_, sm.2.2.2.1, ?_⟩
      · have a1 := sm.2.2.1; nlinarith
      · intro s b hs
        rw [List.getElem?_map, bitEncode_pair_bool_getElem? s b j]
        by_cases his : i.val < s.length
        · rw [if_pos (by omega), if_neg hr0, if_neg hr1, if_neg hr2, if_neg hr3, if_neg hr4,
            Option.map_some]
          have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm false)) =
              some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩ := by
            simp [cellOf, input_mem_reachSym M]
          rw [hcell]
          exact (sm.2.2.2.2 _ (hxLen s b)).1 _ (by rw [hPresVal i s b hs, decide_eq_true his])
            (constOneHot_val (hvf s b) (hvt s b) _)
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Option.map_none]
          simpa [cellOf] using (sm.2.2.2.2 _ (hxLen s b)).2 _
            (by rw [hPresVal i s b hs, decide_eq_false his])
            (constOneHot_val (hvf s b) (hvt s b) _)

private lemma buildStepCell_spec (M : TM2ComputableAux Bool Bool) {B wF wT : ℕ}
    {isLen presWire : Fin (B + 1) → ℕ} (j : ℕ)
    {gs : List Gate} (hg : ValidGates (2 * B + 2) gs)
    (hwf : wF < 2 * B + 2 + gs.length) (hwt : wT < 2 * B + 2 + gs.length)
    (hvf : ∀ s b, wireVal gs (encState B s ++ [b]) wF = false)
    (hvt : ∀ s b, wireVal gs (encState B s ++ [b]) wT = true)
    (hPresV : ∀ i : Fin (B + 1), presWire i < 2 * B + 2 + gs.length)
    (hLenV : ∀ i : Fin (B + 1), isLen i < 2 * B + 2 + gs.length)
    (hPresVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (presWire i) = decide (i.val < s.length))
    (hLenVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal gs (encState B s ++ [b]) (isLen i) = decide (s.length = i.val)) :
    let r := buildStepCell M B wF wT isLen presWire j gs
    Extends gs r.1 ∧ ValidGates (2 * B + 2) r.1 ∧ r.1.length ≤ gs.length + C_max M * 9 ∧
      OneHotValid (2 * B + 2) r.1 r.2 ∧
      ∀ (s : List Bool) (b : Bool), s.length ≤ B →
        OneHotVal r.1 (encState B s ++ [b]) r.2
          (eCell M M.tm.k₀ (cellOf M M.tm.k₀
            (((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)[j]?))) := by
  by_cases hj : j < 6 * B + 2
  · by_cases hr0 : j % 6 = 0
    · exact buildStepCell_r0 M hj hr0 hg hwf hwt hvf hvt hPresV hLenV hPresVal hLenVal
    · by_cases hr1 : j % 6 = 1
      · exact buildStepCell_r1 M hj hr1 hg hwf hwt hvf hvt hPresV hLenV hPresVal hLenVal
      · by_cases hr3 : j % 6 = 3
        · exact buildStepCell_r3 M hj hr3 hg hwf hwt hvf hvt hPresV hPresVal
        · exact buildStepCell_r245 M hj hr0 hr1 hr3 hg hwf hwt hvf hvt hPresV hPresVal
  · dsimp only [buildStepCell]
    rw [dif_neg hj]
    refine ⟨extends_refl gs, hg, by dsimp only; omega, constOneHot_valid hwf hwt _, ?_⟩
    intro s b hs
    have hge : ((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm).length ≤ j := by
      rw [List.length_map, bitEncode_pair_bool_length]; omega
    rw [List.getElem?_eq_none hge]
    simpa [cellOf] using constOneHot_val (hvf s b) (hvt s b) (eCell M M.tm.k₀ none)

/-- 更新电路的初始配置构造：从 `encState B s ++ [b]` 构造 `M_step` 在 `bitEncode (s, b)` 上的初始配置导线。 -/
private noncomputable def buildInitStep (M : TM2ComputableAux Bool Bool) (B M_cap : ℕ) :
    List Gate × ℕ × ℕ × CfgWires M M_cap :=
  let m := 2 * B + 1
  let nIn := m + 1
  let rF := addGate nIn [] (fun _ _ => false) 0 0
  let rT := addGate nIn rF.1 (fun _ _ => true) 0 0
  let wF := rF.2
  let wT := rT.2
  let rLen := buildVec (B + 1) (fun i gs =>
    if i.val = 0 then
      addGate nIn gs (fun u _ => !u) 0 0
    else if i.val < B then
      addGate nIn gs (fun u v => u && !v) (2 * (i.val - 1)) (2 * i.val)
    else
      (gs, 2 * (B - 1))) rT.1
  let isLen := rLen.2
  let presWire : Fin (B + 1) → ℕ := fun i => if i.val < B then 2 * i.val else wF
  let rStk := buildVec M_cap (fun j gs =>
    buildStepCell M B wF wT isLen presWire j.val gs) rLen.1
  let lW := constOneHot wF wT (eL M (some M.tm.main))
  let vW := constOneHot wF wT (eS M M.tm.initialState)
  let sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ := fun k j =>
    if hk : k = M.tm.k₀ then
      hk ▸ rStk.2 j
    else
      constOneHot wF wT (eCell M k none)
  (rStk.1, wF, wT, ⟨lW, vW, sW⟩)

private lemma buildInitStep_spec (M : TM2ComputableAux Bool Bool)
    {B : ℕ} (hB : 0 < B) (M_cap : ℕ) :
    let m := 2 * B + 1
    let nIn := m + 1
    let r := buildInitStep M B M_cap
    let gs := r.1
    let wF := r.2.1
    let wT := r.2.2.1
    let cw := r.2.2.2
    ValidGates nIn gs ∧ gs.length ≤ 2 + (B + 1) + M_cap * (C_max M * 9) ∧
      wF < nIn + gs.length ∧ wT < nIn + gs.length ∧ CfgValid M nIn gs cw ∧
      ∀ (s : List Bool) (b : Bool), s.length ≤ B →
        let x := encState B s ++ [b]
        wireVal gs x wF = false ∧ wireVal gs x wT = true ∧
        CfgVal M gs x cw
          (initList M.tm ((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)) := by
  dsimp only [buildInitStep]
  set m := 2 * B + 1
  set nIn := m + 1
  have hn0 : 0 < nIn := by omega
  have hxLen : ∀ (s : List Bool) (b : Bool), (encState B s ++ [b]).length = nIn := fun s b => by
    rw [List.length_append, encState_length, List.length_singleton]
  have hxEven : ∀ (s : List Bool) (b : Bool) {i : ℕ} (hi : i < B),
      (encState B s ++ [b])[2 * i]'(by rw [hxLen]; omega) = decide (i < s.length) := by
    intro s b i hi
    rw [List.getElem_append_left (by rw [encState_length]; omega)]
    exact encState_getElem_even B s hi
  have sF := addGate_spec (validGates_nil nIn) (fun _ _ => false) (w₁ := 0) (w₂ := 0) hn0 hn0
  set rF := addGate nIn [] (fun _ _ => false) 0 0
  have sT := addGate_spec sF.2.1 (fun _ _ => true) (w₁ := 0) (w₂ := 0)
    (by have := sF.2.2.1; omega) (by have := sF.2.2.1; omega)
  set rT := addGate nIn rF.1 (fun _ _ => true) 0 0
  let PLen : List Gate → Fin (B + 1) → ℕ → Prop := fun g i w =>
    w < nIn + g.length ∧
    ∀ (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal g (encState B s ++ [b]) w = decide (s.length = i.val)
  have hPLen_mono : ∀ {g₁ g₂ i w}, Extends g₁ g₂ → PLen g₁ i w → PLen g₂ i w := by
    intro g₁ g₂ i w hext hp
    have hle := extends_length_le hext
    refine ⟨by have := hp.1; omega, fun s b hs => ?_⟩
    rw [wireVal_extends hext (hxLen s b) hp.1]
    exact hp.2 s b hs
  have sLen := buildVec_spec nIn rT.1 (B + 1) PLen hPLen_mono 1
    (fun i gs =>
      if i.val = 0 then
        addGate nIn gs (fun u _ => !u) 0 0
      else if i.val < B then
        addGate nIn gs (fun u v => u && !v) (2 * (i.val - 1)) (2 * i.val)
      else
        (gs, 2 * (B - 1)))
    (fun i gs _ hg => by
      by_cases hi0 : i.val = 0
      · simp only [if_pos hi0]
        have s1 := addGate_spec hg (fun u _ => !u) (w₁ := 0) (w₂ := 0) (by omega) (by omega)
        refine ⟨s1.1, s1.2.1, by omega, s1.2.2.2.1, ?_⟩
        intro s b _
        rw [s1.2.2.2.2 _ (hxLen s b), wireVal_input gs (hxLen s b) (by omega)]
        have h0 := hxEven s b hB
        simp only [Nat.mul_zero] at h0
        rw [h0, hi0]
        cases hs0 : s.length <;> simp
      · simp only [if_neg hi0]
        by_cases hiB : i.val < B
        · simp only [if_pos hiB]
          have s1 := addGate_spec hg (fun u v => u && !v)
            (w₁ := 2 * (i.val - 1)) (w₂ := 2 * i.val) (by omega) (by omega)
          refine ⟨s1.1, s1.2.1, by omega, s1.2.2.2.1, ?_⟩
          intro s b _
          rw [s1.2.2.2.2 _ (hxLen s b),
            wireVal_input gs (hxLen s b) (by omega),
            wireVal_input gs (hxLen s b) (by omega),
            hxEven s b (by omega), hxEven s b hiB]
          by_cases hEq : s.length = i.val
          · rw [decide_eq_true hEq, decide_eq_true (by omega), decide_eq_false (by omega)]
            rfl
          · rw [decide_eq_false hEq]
            by_cases hlt : i.val - 1 < s.length
            · rw [decide_eq_true hlt, decide_eq_true (by omega)]; rfl
            · rw [decide_eq_false hlt]; rfl
        · simp only [if_neg hiB]
          have hiEq : i.val = B := by have := i.isLt; omega
          refine ⟨extends_refl gs, hg, by omega, by omega, ?_⟩
          intro s b hs
          rw [wireVal_input gs (hxLen s b) (by omega), hxEven s b (by omega), hiEq]
          by_cases hEq : s.length = B
          · rw [decide_eq_true hEq, decide_eq_true (by omega)]
          · rw [decide_eq_false hEq, decide_eq_false (by omega)]
    )
    (extends_refl rT.1) sT.2.1
  set rLen := buildVec (B + 1) _ rT.1
  have hleLen := extends_length_le sLen.1
  have hextF_Len : Extends rF.1 rLen.1 := extends_trans sT.1 sLen.1
  have hwfL : rF.2 < nIn + rLen.1.length := by have := sF.2.2.2.1; have := sT.2.2.1; omega
  have hwtL : rT.2 < nIn + rLen.1.length := by have := sT.2.2.2.1; omega
  have hvfL : ∀ s b, wireVal rLen.1 (encState B s ++ [b]) rF.2 = false := fun s b => by
    rw [wireVal_extends hextF_Len (hxLen s b) sF.2.2.2.1, sF.2.2.2.2 _ (hxLen s b)]
  have hvtL : ∀ s b, wireVal rLen.1 (encState B s ++ [b]) rT.2 = true := fun s b => by
    rw [wireVal_extends sLen.1 (hxLen s b) sT.2.2.2.1, sT.2.2.2.2 _ (hxLen s b)]
  set presWire : Fin (B + 1) → ℕ := fun i => if i.val < B then 2 * i.val else rF.2
  have hPresValid : ∀ i : Fin (B + 1), presWire i < nIn + rLen.1.length := fun i => by
    dsimp only [presWire]; split_ifs <;> omega
  have hPresVal : ∀ (i : Fin (B + 1)) (s : List Bool) (b : Bool), s.length ≤ B →
      wireVal rLen.1 (encState B s ++ [b]) (presWire i) = decide (i.val < s.length) := by
    intro i s b hs
    dsimp only [presWire]
    by_cases hiB : i.val < B
    · rw [if_pos hiB, wireVal_input rLen.1 (hxLen s b) (by omega), hxEven s b hiB]
    · rw [if_neg hiB, hvfL s b, decide_eq_false (by have := i.isLt; omega)]
  let P : List Gate → Fin M_cap → (Fin (C_card M M.tm.k₀) → ℕ) → Prop := fun g j ws =>
    OneHotValid nIn g ws ∧
    ∀ (s : List Bool) (b : Bool), s.length ≤ B →
      OneHotVal g (encState B s ++ [b]) ws
        (eCell M M.tm.k₀ (cellOf M M.tm.k₀
          (((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)[j.val]?)))
  have hP_mono : ∀ {g₁ g₂ j ws}, Extends g₁ g₂ → P g₁ j ws → P g₂ j ws := by
    intro g₁ g₂ j ws hext hp
    exact ⟨oneHotValid_extends hext hp.1, fun s b hs =>
      oneHotVal_extends hext (hxLen s b) hp.1 (hp.2 s b hs)⟩
  have sStk := buildVec_spec nIn rLen.1 M_cap P hP_mono (C_max M * 9)
    (fun j gs => buildStepCell M B rF.2 rT.2 rLen.2 presWire j.val gs)
    (fun j gs he hg => by
      have hle := extends_length_le he
      exact buildStepCell_spec M j.val hg (by omega) (by omega)
        (fun s b => by rw [wireVal_extends he (hxLen s b) hwfL, hvfL s b])
        (fun s b => by rw [wireVal_extends he (hxLen s b) hwtL, hvtL s b])
        (fun i => by have := hPresValid i; omega)
        (fun i => by have := (sLen.2.2.2 i).1; omega)
        (fun i s b hs => by rw [wireVal_extends he (hxLen s b) (hPresValid i), hPresVal i s b hs])
        (fun i s b hs => by rw [wireVal_extends he (hxLen s b) (sLen.2.2.2 i).1, (sLen.2.2.2 i).2 s b hs]))
    (extends_refl rLen.1) sLen.2.1
  set rStk := buildVec M_cap _ rLen.1
  have hleStk := extends_length_le sStk.1
  have hwf : rF.2 < nIn + rStk.1.length := by omega
  have hwt : rT.2 < nIn + rStk.1.length := by omega
  have hlen : rStk.1.length ≤ 2 + (B + 1) + M_cap * (C_max M * 9) := by
    have a1 := sF.2.2.1
    have a2 := sT.2.2.1
    have a3 := sLen.2.2.1
    have a4 := sStk.2.2.1
    simp at a1
    omega
  refine ⟨sStk.2.1, hlen, hwf, hwt, ?_, ?_⟩
  · refine ⟨constOneHot_valid hwf hwt _, constOneHot_valid hwf hwt _, ?_⟩
    intro k j
    dsimp only
    split_ifs with hk
    · subst hk; exact (sStk.2.2.2 j).1
    · exact constOneHot_valid hwf hwt _
  · intro s b hs
    have hvf : wireVal rStk.1 (encState B s ++ [b]) rF.2 = false := by
      rw [wireVal_extends sStk.1 (hxLen s b) hwfL, hvfL s b]
    have hvt : wireVal rStk.1 (encState B s ++ [b]) rT.2 = true := by
      rw [wireVal_extends sStk.1 (hxLen s b) hwtL, hvtL s b]
    refine ⟨hvf, hvt, constOneHot_val hvf hvt _, constOneHot_val hvf hvt _, ?_⟩
    intro k j
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hInitStk :
          (initList M.tm ((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)).stk M.tm.k₀ =
            (BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm := by
        simp [initList]
      rw [hInitStk]
      dsimp only
      rw [dif_pos rfl]
      exact (sStk.2.2.2 j).2 s b hs
    · have hInitOther :
          (initList M.tm ((BitstringEncoding.bitEncode (s, b)).map M.inputAlphabet.symm)).stk k = [] := by
        simp [initList, hk]
      rw [hInitOther, List.getElem?_nil]
      dsimp only
      rw [dif_neg hk]
      simpa [cellOf] using constOneHot_val hvf hvt (eCell M k none)

/-- 将 `stepCost M m` 线性上界化为 `K * (m + 1)` 的辅助引理。 -/
private lemma stepCost_linear_bound (M : TM2ComputableAux Bool Bool) :
    ∃ K : ℕ, ∀ m : ℕ, stepCost M m ≤ K * (m + 1) := by
  let K_node : ℕ :=
    L_card M * 3 + S_card M * 3 + K_card M * (C_max M * 3) +
    S_card M * C_max M + (S_card M + 1) * (S_card M * C_max M) +
    S_card M * S_card M + L_card M * S_card M + S_card M + 1
  refine ⟨L_card M * ((maxStmtSize M + 1) * K_node), fun m => ?_⟩
  have hnode : nodeCost M m ≤ K_node * (m + 1) := by
    unfold nodeCost muxCost
    dsimp only [K_node]
    have hmul : K_card M * (m * (C_max M * 3)) = (K_card M * (C_max M * 3)) * m := by ring
    rw [hmul]
    set X := K_card M * (C_max M * 3)
    set R := L_card M * 3 + S_card M * 3
    set Q := S_card M * C_max M + (S_card M + 1) * (S_card M * C_max M) +
      S_card M * S_card M + L_card M * S_card M + S_card M + 1
    have haux : R + X * m + Q ≤ (R + X + Q) * (m + 1) := by nlinarith
    have hL : R + X * m + Q =
        L_card M * 3 + S_card M * 3 + K_card M * (C_max M * 3) * m +
        S_card M * C_max M + (S_card M + 1) * (S_card M * C_max M) +
        S_card M * S_card M + L_card M * S_card M + S_card M + 1 := by
      dsimp only [R, X, Q]; ring
    have hR : (R + X + Q) * (m + 1) =
        (L_card M * 3 + S_card M * 3 + K_card M * (C_max M * 3) +
        S_card M * C_max M + (S_card M + 1) * (S_card M * C_max M) +
        S_card M * S_card M + L_card M * S_card M + S_card M + 1) * (m + 1) := by
      dsimp only [R, X, Q]; ring
    rwa [← hL, ← hR]
  unfold stepCost
  calc L_card M * ((maxStmtSize M + 1) * nodeCost M m)
      ≤ L_card M * ((maxStmtSize M + 1) * (K_node * (m + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnode)
    _ = L_card M * ((maxStmtSize M + 1) * K_node) * (m + 1) := by ring

/-- 多项式吸收引理：任意 `A * (n + 1)^P` 均可被 `(n + 1)^(A + P) + (A + P)` 一致控制。 -/
private lemma mul_pow_le_budget (A P n : ℕ) :
    A * (n + 1) ^ P ≤ (n + 1) ^ (A + P) + (A + P) := by
  by_cases hn : n = 0
  · subst hn; simp; omega
  · have h2 : 2 ≤ n + 1 := by omega
    have hA : A ≤ (n + 1) ^ A :=
      (Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left h2 A)
    calc A * (n + 1) ^ P ≤ (n + 1) ^ A * (n + 1) ^ P := Nat.mul_le_mul_right _ hA
      _ = (n + 1) ^ (A + P) := (pow_add (n + 1) A P).symm
      _ ≤ (n + 1) ^ (A + P) + (A + P) := Nat.le_add_right _ _

/-- 主结论：任意状态长度受多项式预算控制的多项式时间更新与读出函数都可编译为多项式规模多层电路。 -/
private theorem main_proof : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1.H1 := by
  intro initial step out k hStepPoly hOutPoly hBound
  rcases hStepPoly with ⟨M_step⟩
  rcases hOutPoly with ⟨M_out⟩
  obtain ⟨K_step, hK_step⟩ := stepCost_linear_bound M_step.toTM2ComputableAux
  obtain ⟨K_out, hK_out⟩ := stepCost_linear_bound M_out.toTM2ComputableAux
  -- 提取两台机器的多项式时间参数
  let cS : ℕ := M_step.time.support.sum fun i => M_step.time.coeff i
  let dS : ℕ := M_step.time.natDegree
  let cO : ℕ := M_out.time.support.sum fun i => M_out.time.coeff i
  let dO : ℕ := M_out.time.natDegree
  -- 用 (B + 1) 的单项式统一控制 upd 与 read 的门数
  let E : ℕ := 2 * max dS dO + 2
  let K_TS : ℕ := cS * 7 ^ dS + 1
  let K_MS : ℕ := 8 + maxPushes M_step.tm * K_TS + 3
  let C_upd : ℕ := 4 + C_max M_step.toTM2ComputableAux * 9 * K_MS + K_TS * K_step * (K_MS + 1)
  let K_TO : ℕ := cO * 4 ^ dO + 1
  let K_MO : ℕ := 4 + maxPushes M_out.tm * K_TO + 3
  let C_read : ℕ := 2 + C_max M_out.toTM2ComputableAux * 6 * K_MO + K_TO * K_out * (K_MO + 1)
  let C_all : ℕ := max C_upd C_read
  let A_tot : ℕ := C_all * (k + 2) ^ E
  let P_tot : ℕ := k * E
  let d : ℕ := A_tot + P_tot
  refine ⟨d, ?_⟩
  intro n
  let B : ℕ := (n + 1) ^ k + k
  have hB_pos : 0 < B := by
    have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    dsimp only [B]; omega
  let m : ℕ := 2 * B + 1
  have hB1_le : B + 1 ≤ (k + 2) * (n + 1) ^ k := by
    have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    have hk_le : k + 1 ≤ (k + 1) * (n + 1) ^ k := Nat.le_mul_of_pos_right (k + 1) h1
    dsimp only [B]
    calc (n + 1) ^ k + k + 1 = (n + 1) ^ k + (k + 1) := by omega
      _ ≤ (n + 1) ^ k + (k + 1) * (n + 1) ^ k := Nat.add_le_add_left hk_le _
      _ = (k + 2) * (n + 1) ^ k := by ring
  have hB1_pow : C_all * (B + 1) ^ E ≤ (n + 1) ^ d + d := by
    have h1 : (B + 1) ^ E ≤ ((k + 2) * (n + 1) ^ k) ^ E := Nat.pow_le_pow_left hB1_le E
    rw [mul_pow, ← pow_mul] at h1
    calc C_all * (B + 1) ^ E ≤ C_all * ((k + 2) ^ E * (n + 1) ^ (k * E)) :=
          Nat.mul_le_mul_left _ h1
      _ = A_tot * (n + 1) ^ P_tot := by dsimp only [A_tot, P_tot]; ring
      _ ≤ (n + 1) ^ d + d := mul_pow_le_budget A_tot P_tot n
  have hB1_pos : 1 ≤ B + 1 := by omega
  -- 1. 构造更新电路 upd
  let T_step : ℕ := M_step.time.eval (6 * B + 2)
  let M_cap_step : ℕ := 6 * B + 2 + T_step * maxPushes M_step.tm + 2
  have hM_step_pos : 0 < M_cap_step := by dsimp only [M_cap_step]; omega
  let initS := buildInitStep M_step.toTM2ComputableAux B M_cap_step
  have sInitS := buildInitStep_spec M_step.toTM2ComputableAux hB_pos M_cap_step
  let simS := compileSteps M_step.toTM2ComputableAux hM_step_pos (m + 1)
    initS.2.1 initS.2.2.1 T_step initS.1 initS.2.2.2
  have sSimS := compileSteps_spec M_step.toTM2ComputableAux hM_step_pos T_step
    sInitS.1 sInitS.2.2.1 sInitS.2.2.2.1 sInitS.2.2.2.2.1
  let cOutTrueS := eCell M_step.toTM2ComputableAux M_step.tm.k₁
    (some ⟨M_step.outputAlphabet.symm true, output_mem_reachSym M_step.toTM2ComputableAux true⟩)
  let updOut : List ℕ := List.ofFn (fun j : Fin m =>
    if hj : j.val < 2 * B then
      let i := j.val / 2
      if j.val % 2 = 0 then
        simS.2.sW M_step.tm.k₁ ⟨3 * i, by dsimp only [M_cap_step]; omega⟩ cOutTrueS
      else
        simS.2.sW M_step.tm.k₁ ⟨3 * i + 1, by dsimp only [M_cap_step]; omega⟩ cOutTrueS
    else
      initS.2.1)
  let upd : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ := (simS.1, updOut)
  -- 2. 构造读出电路 read
  let T_out : ℕ := M_out.time.eval (3 * B)
  let M_cap_out : ℕ := 3 * B + T_out * maxPushes M_out.tm + 2
  have hM_out_pos : 0 < M_cap_out := by dsimp only [M_cap_out]; omega
  let initO := buildInitRead M_out.toTM2ComputableAux B M_cap_out
  have sInitO := buildInitRead_spec M_out.toTM2ComputableAux B M_cap_out
  let simO := compileSteps M_out.toTM2ComputableAux hM_out_pos m
    initO.2.1 initO.2.2.1 T_out initO.1 initO.2.2.2
  have sSimO := compileSteps_spec M_out.toTM2ComputableAux hM_out_pos T_out
    sInitO.1 sInitO.2.2.1 sInitO.2.2.2.1 sInitO.2.2.2.2.1
  let cOutTrueO := eCell M_out.toTM2ComputableAux M_out.tm.k₁
    (some ⟨M_out.outputAlphabet.symm true, output_mem_reachSym M_out.toTM2ComputableAux true⟩)
  let readOut : ℕ := simO.2.sW M_out.tm.k₁ ⟨0, hM_out_pos⟩ cOutTrueO
  let read : List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ := (simO.1, [readOut])
  -- 3. 构造初始状态编码 start
  let s₀ : List Bool := initial (List.replicate n false)
  let start : List Bool := encState B s₀
  refine ⟨start, upd, read, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- start.length = m
    exact encState_length B s₀
  · -- valid (m + 1) upd
    refine ⟨?_, sSimS.2.1⟩
    intro w hw
    rcases List.mem_ofFn.mp hw with ⟨j, rfl⟩
    dsimp only
    split_ifs
    · exact sSimS.2.2.2.1.2.2 M_step.tm.k₁ _ cOutTrueS
    · exact sSimS.2.2.2.1.2.2 M_step.tm.k₁ _ cOutTrueS
    · have hle := extends_length_le sSimS.1
      have hwf := sInitS.2.2.1
      dsimp only [upd, simS, initS, m, B] at hle hwf ⊢
      omega
  · -- upd.2.length = m
    simp [upd, updOut, m, B]
  · -- upd.1.length ≤ budget n d
    have hTS_le : T_step ≤ K_TS * (B + 1) ^ dS := by
      have h1 := poly_eval_le_const_mul_pow M_step.time (6 * B + 2)
      have h2 : (6 * B + 2 + 1) ^ dS ≤ (7 * (B + 1)) ^ dS :=
        Nat.pow_le_pow_left (by omega) dS
      rw [mul_pow] at h2
      calc T_step ≤ cS * (6 * B + 2 + 1) ^ dS := h1
        _ ≤ cS * (7 ^ dS * (B + 1) ^ dS) := Nat.mul_le_mul_left _ h2
        _ = (cS * 7 ^ dS) * (B + 1) ^ dS := by ring
        _ ≤ K_TS * (B + 1) ^ dS := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hMS_le : M_cap_step + 1 ≤ (K_MS + 1) * (B + 1) ^ (dS + 1) := by
      have hB_pow : B + 1 ≤ (B + 1) ^ (dS + 1) := by
        calc B + 1 = (B + 1) ^ 1 := (pow_one _).symm
          _ ≤ (B + 1) ^ (dS + 1) := Nat.pow_le_pow_right hB1_pos (by omega)
      have h1_pow : 1 ≤ (B + 1) ^ (dS + 1) := Nat.one_le_pow _ _ hB1_pos
      have hdS_pow : (B + 1) ^ dS ≤ (B + 1) ^ (dS + 1) :=
        Nat.pow_le_pow_right hB1_pos (Nat.le_succ dS)
      have hTp : T_step * maxPushes M_step.tm ≤ (maxPushes M_step.tm * K_TS) * (B + 1) ^ (dS + 1) := by
        calc T_step * maxPushes M_step.tm
            ≤ (K_TS * (B + 1) ^ dS) * maxPushes M_step.tm := Nat.mul_le_mul_right _ hTS_le
          _ = (maxPushes M_step.tm * K_TS) * (B + 1) ^ dS := by ring
          _ ≤ (maxPushes M_step.tm * K_TS) * (B + 1) ^ (dS + 1) := Nat.mul_le_mul_left _ hdS_pow
      dsimp only [M_cap_step, K_MS]
      calc 6 * B + 2 + T_step * maxPushes M_step.tm + 2 + 1
          ≤ 8 * (B + 1) ^ (dS + 1) + (maxPushes M_step.tm * K_TS) * (B + 1) ^ (dS + 1) +
              4 * (B + 1) ^ (dS + 1) := by omega
        _ = (8 + maxPushes M_step.tm * K_TS + 3 + 1) * (B + 1) ^ (dS + 1) := by ring
    have hMS_le' : M_cap_step ≤ K_MS * (B + 1) ^ (dS + 1) := by
      have hB_pow : B + 1 ≤ (B + 1) ^ (dS + 1) := by
        calc B + 1 = (B + 1) ^ 1 := (pow_one _).symm
          _ ≤ (B + 1) ^ (dS + 1) := Nat.pow_le_pow_right hB1_pos (by omega)
      have h1_pow : 1 ≤ (B + 1) ^ (dS + 1) := Nat.one_le_pow _ _ hB1_pos
      have hdS_pow : (B + 1) ^ dS ≤ (B + 1) ^ (dS + 1) :=
        Nat.pow_le_pow_right hB1_pos (Nat.le_succ dS)
      have hTp : T_step * maxPushes M_step.tm ≤ (maxPushes M_step.tm * K_TS) * (B + 1) ^ (dS + 1) := by
        calc T_step * maxPushes M_step.tm
            ≤ (K_TS * (B + 1) ^ dS) * maxPushes M_step.tm := Nat.mul_le_mul_right _ hTS_le
          _ = (maxPushes M_step.tm * K_TS) * (B + 1) ^ dS := by ring
          _ ≤ (maxPushes M_step.tm * K_TS) * (B + 1) ^ (dS + 1) := Nat.mul_le_mul_left _ hdS_pow
      dsimp only [M_cap_step, K_MS]
      calc 6 * B + 2 + T_step * maxPushes M_step.tm + 2
          ≤ 8 * (B + 1) ^ (dS + 1) + (maxPushes M_step.tm * K_TS) * (B + 1) ^ (dS + 1) +
              3 * (B + 1) ^ (dS + 1) := by omega
        _ = (8 + maxPushes M_step.tm * K_TS + 3) * (B + 1) ^ (dS + 1) := by ring
    have hPow1 : (B + 1) ^ (dS + 1) ≤ (B + 1) ^ E :=
      Nat.pow_le_pow_right hB1_pos (by dsimp only [E]; omega)
    have hPow2 : (B + 1) ^ (2 * dS + 1) ≤ (B + 1) ^ E :=
      Nat.pow_le_pow_right hB1_pos (by dsimp only [E]; omega)
    have hB_E : B + 1 ≤ (B + 1) ^ E := by
      calc B + 1 = (B + 1) ^ 1 := (pow_one _).symm
        _ ≤ (B + 1) ^ E := Nat.pow_le_pow_right hB1_pos (by dsimp only [E]; omega)
    have h1_E : 1 ≤ (B + 1) ^ E := Nat.one_le_pow _ _ hB1_pos
    have hInitLen : initS.1.length ≤
        (4 + C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ E := by
      have h1 := sInitS.2.1
      have h2 : M_cap_step * (C_max M_step.toTM2ComputableAux * 9) ≤
          (C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ E := by
        calc M_cap_step * (C_max M_step.toTM2ComputableAux * 9)
            ≤ (K_MS * (B + 1) ^ (dS + 1)) * (C_max M_step.toTM2ComputableAux * 9) :=
              Nat.mul_le_mul_right _ hMS_le'
          _ = (C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ (dS + 1) := by ring
          _ ≤ (C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ E :=
              Nat.mul_le_mul_left _ hPow1
      calc initS.1.length ≤ 2 + (B + 1) + M_cap_step * (C_max M_step.toTM2ComputableAux * 9) := h1
        _ ≤ 2 * (B + 1) ^ E + (B + 1) ^ E +
            (C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ E := by omega
        _ ≤ (4 + C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ E := by nlinarith
    have hStepLen : T_step * stepCost M_step.toTM2ComputableAux M_cap_step ≤
        (K_TS * K_step * (K_MS + 1)) * (B + 1) ^ E := by
      calc T_step * stepCost M_step.toTM2ComputableAux M_cap_step
          ≤ T_step * (K_step * (M_cap_step + 1)) := Nat.mul_le_mul_left _ (hK_step M_cap_step)
        _ ≤ (K_TS * (B + 1) ^ dS) * (K_step * ((K_MS + 1) * (B + 1) ^ (dS + 1))) :=
            Nat.mul_le_mul hTS_le (Nat.mul_le_mul_left _ hMS_le)
        _ = (K_TS * K_step * (K_MS + 1)) * ((B + 1) ^ dS * (B + 1) ^ (dS + 1)) := by ring
        _ = (K_TS * K_step * (K_MS + 1)) * (B + 1) ^ (2 * dS + 1) := by
            rw [← pow_add, show dS + (dS + 1) = 2 * dS + 1 by omega]
        _ ≤ (K_TS * K_step * (K_MS + 1)) * (B + 1) ^ E := Nat.mul_le_mul_left _ hPow2
    have hTot : simS.1.length ≤ C_upd * (B + 1) ^ E := by
      have hsim := sSimS.2.2.1
      dsimp only [C_upd]
      calc simS.1.length ≤ initS.1.length + T_step * stepCost M_step.toTM2ComputableAux M_cap_step := hsim
        _ ≤ (4 + C_max M_step.toTM2ComputableAux * 9 * K_MS) * (B + 1) ^ E +
            (K_TS * K_step * (K_MS + 1)) * (B + 1) ^ E := Nat.add_le_add hInitLen hStepLen
        _ = (4 + C_max M_step.toTM2ComputableAux * 9 * K_MS + K_TS * K_step * (K_MS + 1)) *
            (B + 1) ^ E := by ring
    exact hTot.trans ((Nat.mul_le_mul_right _ (le_max_left C_upd C_read)).trans hB1_pow)
  · -- valid m read
    refine ⟨?_, sSimO.2.1⟩
    intro w hw
    simp only [read, List.mem_singleton] at hw
    subst hw
    exact sSimO.2.2.2.1.2.2 M_out.tm.k₁ ⟨0, hM_out_pos⟩ cOutTrueO
  · -- read.2.length = 1
    rfl
  · -- read.1.length ≤ budget n d
    have hTO_le : T_out ≤ K_TO * (B + 1) ^ dO := by
      have h1 := poly_eval_le_const_mul_pow M_out.time (3 * B)
      have h2 : (3 * B + 1) ^ dO ≤ (4 * (B + 1)) ^ dO :=
        Nat.pow_le_pow_left (by omega) dO
      rw [mul_pow] at h2
      calc T_out ≤ cO * (3 * B + 1) ^ dO := h1
        _ ≤ cO * (4 ^ dO * (B + 1) ^ dO) := Nat.mul_le_mul_left _ h2
        _ = (cO * 4 ^ dO) * (B + 1) ^ dO := by ring
        _ ≤ K_TO * (B + 1) ^ dO := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hMO_le : M_cap_out + 1 ≤ (K_MO + 1) * (B + 1) ^ (dO + 1) := by
      have hB_pow : B + 1 ≤ (B + 1) ^ (dO + 1) := by
        calc B + 1 = (B + 1) ^ 1 := (pow_one _).symm
          _ ≤ (B + 1) ^ (dO + 1) := Nat.pow_le_pow_right hB1_pos (by omega)
      have h1_pow : 1 ≤ (B + 1) ^ (dO + 1) := Nat.one_le_pow _ _ hB1_pos
      have hdO_pow : (B + 1) ^ dO ≤ (B + 1) ^ (dO + 1) :=
        Nat.pow_le_pow_right hB1_pos (Nat.le_succ dO)
      have hTp : T_out * maxPushes M_out.tm ≤ (maxPushes M_out.tm * K_TO) * (B + 1) ^ (dO + 1) := by
        calc T_out * maxPushes M_out.tm
            ≤ (K_TO * (B + 1) ^ dO) * maxPushes M_out.tm := Nat.mul_le_mul_right _ hTO_le
          _ = (maxPushes M_out.tm * K_TO) * (B + 1) ^ dO := by ring
          _ ≤ (maxPushes M_out.tm * K_TO) * (B + 1) ^ (dO + 1) := Nat.mul_le_mul_left _ hdO_pow
      dsimp only [M_cap_out, K_MO]
      calc 3 * B + T_out * maxPushes M_out.tm + 2 + 1
          ≤ 4 * (B + 1) ^ (dO + 1) + (maxPushes M_out.tm * K_TO) * (B + 1) ^ (dO + 1) +
              4 * (B + 1) ^ (dO + 1) := by omega
        _ = (4 + maxPushes M_out.tm * K_TO + 3 + 1) * (B + 1) ^ (dO + 1) := by ring
    have hMO_le' : M_cap_out ≤ K_MO * (B + 1) ^ (dO + 1) := by
      have hB_pow : B + 1 ≤ (B + 1) ^ (dO + 1) := by
        calc B + 1 = (B + 1) ^ 1 := (pow_one _).symm
          _ ≤ (B + 1) ^ (dO + 1) := Nat.pow_le_pow_right hB1_pos (by omega)
      have h1_pow : 1 ≤ (B + 1) ^ (dO + 1) := Nat.one_le_pow _ _ hB1_pos
      have hdO_pow : (B + 1) ^ dO ≤ (B + 1) ^ (dO + 1) :=
        Nat.pow_le_pow_right hB1_pos (Nat.le_succ dO)
      have hTp : T_out * maxPushes M_out.tm ≤ (maxPushes M_out.tm * K_TO) * (B + 1) ^ (dO + 1) := by
        calc T_out * maxPushes M_out.tm
            ≤ (K_TO * (B + 1) ^ dO) * maxPushes M_out.tm := Nat.mul_le_mul_right _ hTO_le
          _ = (maxPushes M_out.tm * K_TO) * (B + 1) ^ dO := by ring
          _ ≤ (maxPushes M_out.tm * K_TO) * (B + 1) ^ (dO + 1) := Nat.mul_le_mul_left _ hdO_pow
      dsimp only [M_cap_out, K_MO]
      calc 3 * B + T_out * maxPushes M_out.tm + 2
          ≤ 4 * (B + 1) ^ (dO + 1) + (maxPushes M_out.tm * K_TO) * (B + 1) ^ (dO + 1) +
              3 * (B + 1) ^ (dO + 1) := by omega
        _ = (4 + maxPushes M_out.tm * K_TO + 3) * (B + 1) ^ (dO + 1) := by ring
    have hPow1 : (B + 1) ^ (dO + 1) ≤ (B + 1) ^ E :=
      Nat.pow_le_pow_right hB1_pos (by dsimp only [E]; omega)
    have hPow2 : (B + 1) ^ (2 * dO + 1) ≤ (B + 1) ^ E :=
      Nat.pow_le_pow_right hB1_pos (by dsimp only [E]; omega)
    have h1_E : 1 ≤ (B + 1) ^ E := Nat.one_le_pow _ _ hB1_pos
    have hInitLen : initO.1.length ≤
        (2 + C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ E := by
      have h1 := sInitO.2.1
      have h2 : M_cap_out * (C_max M_out.toTM2ComputableAux * 6) ≤
          (C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ E := by
        calc M_cap_out * (C_max M_out.toTM2ComputableAux * 6)
            ≤ (K_MO * (B + 1) ^ (dO + 1)) * (C_max M_out.toTM2ComputableAux * 6) :=
              Nat.mul_le_mul_right _ hMO_le'
          _ = (C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ (dO + 1) := by ring
          _ ≤ (C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ E :=
              Nat.mul_le_mul_left _ hPow1
      calc initO.1.length ≤ 2 + M_cap_out * (C_max M_out.toTM2ComputableAux * 6) := h1
        _ ≤ 2 * (B + 1) ^ E + (C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ E := by omega
        _ = (2 + C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ E := by ring
    have hOutLen : T_out * stepCost M_out.toTM2ComputableAux M_cap_out ≤
        (K_TO * K_out * (K_MO + 1)) * (B + 1) ^ E := by
      calc T_out * stepCost M_out.toTM2ComputableAux M_cap_out
          ≤ T_out * (K_out * (M_cap_out + 1)) := Nat.mul_le_mul_left _ (hK_out M_cap_out)
        _ ≤ (K_TO * (B + 1) ^ dO) * (K_out * ((K_MO + 1) * (B + 1) ^ (dO + 1))) :=
            Nat.mul_le_mul hTO_le (Nat.mul_le_mul_left _ hMO_le)
        _ = (K_TO * K_out * (K_MO + 1)) * ((B + 1) ^ dO * (B + 1) ^ (dO + 1)) := by ring
        _ = (K_TO * K_out * (K_MO + 1)) * (B + 1) ^ (2 * dO + 1) := by
            rw [← pow_add, show dO + (dO + 1) = 2 * dO + 1 by omega]
        _ ≤ (K_TO * K_out * (K_MO + 1)) * (B + 1) ^ E := Nat.mul_le_mul_left _ hPow2
    have hTot : simO.1.length ≤ C_read * (B + 1) ^ E := by
      have hsim := sSimO.2.2.1
      dsimp only [C_read]
      calc simO.1.length ≤ initO.1.length + T_out * stepCost M_out.toTM2ComputableAux M_cap_out := hsim
        _ ≤ (2 + C_max M_out.toTM2ComputableAux * 6 * K_MO) * (B + 1) ^ E +
            (K_TO * K_out * (K_MO + 1)) * (B + 1) ^ E := Nat.add_le_add hInitLen hOutLen
        _ = (2 + C_max M_out.toTM2ComputableAux * 6 * K_MO + K_TO * K_out * (K_MO + 1)) *
            (B + 1) ^ E := by ring
    exact hTot.trans ((Nat.mul_le_mul_right _ (le_max_right C_upd C_read)).trans hB1_pow)
  · -- 模拟正确性：对任意长为 2^n 的真值表，折叠电路与折叠 TM2 状态精确同步
    have hUpdSpec : ∀ (s : List Bool) (b : Bool), s.length ≤ B → (step (s, b)).length ≤ B →
        upd.2.map (fun idx => wireVal upd.1 (encState B s ++ [b]) idx) =
          encState B (step (s, b)) := by
      intro s b hs hs'
      have hxLen : (encState B s ++ [b]).length = m + 1 := by
        rw [List.length_append, encState_length, List.length_singleton]
      have hInitX := sInitS.2.2.2.2.2 s b hs
      have hLenX : (BitstringEncoding.bitEncode (s, b)).length = 6 * s.length + 2 :=
        bitEncode_pair_bool_length s b
      have hCapX : (BitstringEncoding.bitEncode (s, b)).length + T_step * maxPushes M_step.tm ≤
          M_cap_step := by
        rw [hLenX]; dsimp only [M_cap_step]; omega
      have hSimCfg := sSimS.2.2.2.2 (encState B s ++ [b]) hxLen hInitX.1 hInitX.2.1
        (BitstringEncoding.bitEncode (s, b)) hCapX hInitX.2.2
      have hOut : TM2OutputsInTime M_step.tm
          ((BitstringEncoding.bitEncode (s, b)).map M_step.inputAlphabet.symm)
          (some ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm))
          (M_step.time.eval (BitstringEncoding.bitEncode (s, b)).length) :=
        M_step.outputsFun (s, b)
      have hTimeLe : M_step.time.eval (BitstringEncoding.bitEncode (s, b)).length ≤ T_step :=
        poly_eval_mono M_step.time (by rw [hLenX]; omega)
      have hEqCfg : (stepTotal M_step.tm)^[T_step]
          (initList M_step.tm ((BitstringEncoding.bitEncode (s, b)).map M_step.inputAlphabet.symm)) =
          haltList M_step.tm ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm) :=
        evalsToInTime_stepTotal_le M_step.tm hOut hTimeLe
      rw [hEqCfg] at hSimCfg
      have hneTF : eCell M_step.toTM2ComputableAux M_step.tm.k₁
          (some ⟨M_step.outputAlphabet.symm false, output_mem_reachSym M_step.toTM2ComputableAux false⟩) ≠
          cOutTrueS := by
        intro h
        have h1 := (eCell M_step.toTM2ComputableAux M_step.tm.k₁).injective h
        have h2 := congrArg Subtype.val (Option.some.inj h1)
        exact Bool.noConfusion (M_step.outputAlphabet.symm.injective h2)
      have hneNT : eCell M_step.toTM2ComputableAux M_step.tm.k₁ none ≠ cOutTrueS := by
        intro h
        have h1 := (eCell M_step.toTM2ComputableAux M_step.tm.k₁).injective h
        cases h1
      apply List.ext_getElem
      · simp [upd, updOut, encState_length]
      · intro j hj1 hj2
        rw [List.getElem_map]
        have hRhs : (encState B (step (s, b)))[j]'hj2 =
            if j < 2 * B then
              if j % 2 = 0 then decide (j / 2 < (step (s, b)).length)
              else (step (s, b))[j / 2]?.getD false
            else false := by
          simp only [encState, List.getElem_ofFn]
        rw [hRhs]
        simp only [upd, updOut, List.getElem_ofFn]
        by_cases hjB : j < 2 * B
        · rw [dif_pos hjB, if_pos hjB]
          set i := j / 2
          by_cases hEv : j % 2 = 0
          · rw [if_pos hEv, if_pos hEv]
            have hCell := hSimCfg.2.2 M_step.tm.k₁ ⟨3 * i, by dsimp only [M_cap_step]; omega⟩ cOutTrueS
            have hStk : (haltList M_step.tm
                ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm)).stk
                  M_step.tm.k₁ =
                (BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm := by
              simp [haltList]
            rw [hStk] at hCell
            rw [hCell]
            by_cases his : i < (step (s, b)).length
            · have hget : ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm)[3 * i]? =
                  some (M_step.outputAlphabet.symm true) := by
                rw [List.getElem?_map, bitEncode_list_bool_getElem? (step (s, b)) (3 * i) (by omega),
                  if_pos (by omega)]
                rfl
              rw [hget]
              have hcEq : cellOf M_step.toTM2ComputableAux M_step.tm.k₁
                  (some (M_step.outputAlphabet.symm true)) =
                  some ⟨M_step.outputAlphabet.symm true,
                    output_mem_reachSym M_step.toTM2ComputableAux true⟩ := by
                simp [cellOf, output_mem_reachSym M_step.toTM2ComputableAux]
              rw [hcEq, decide_eq_true his]
              exact decide_eq_true rfl
            · have hge : ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm).length ≤ 3 * i := by
                rw [List.length_map, bitEncode_list_bool_length]; omega
              rw [List.getElem?_eq_none hge]
              simp [cellOf, hneNT]
              omega
          · rw [if_neg hEv, if_neg hEv]
            have hCell := hSimCfg.2.2 M_step.tm.k₁ ⟨3 * i + 1, by dsimp only [M_cap_step]; omega⟩ cOutTrueS
            have hStk : (haltList M_step.tm
                ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm)).stk
                  M_step.tm.k₁ =
                (BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm := by
              simp [haltList]
            rw [hStk] at hCell
            rw [hCell]
            by_cases his : i < (step (s, b)).length
            · have hget : ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm)[3 * i + 1]? =
                  some (M_step.outputAlphabet.symm ((step (s, b))[i]'his)) := by
                rw [List.getElem?_map, bitEncode_list_bool_getElem? (step (s, b)) (3 * i + 1) (by omega),
                  if_neg (by omega), if_pos (by omega)]
                have hd : (3 * i + 1) / 3 = i := by omega
                simp [hd]
              rw [hget, List.getElem?_eq_getElem his]
              have hcEq : cellOf M_step.toTM2ComputableAux M_step.tm.k₁
                  (some (M_step.outputAlphabet.symm ((step (s, b))[i]'his))) =
                  some ⟨M_step.outputAlphabet.symm ((step (s, b))[i]'his),
                    output_mem_reachSym M_step.toTM2ComputableAux _⟩ := by
                simp [cellOf, output_mem_reachSym M_step.toTM2ComputableAux]
              rw [hcEq]
              cases hval : (step (s, b))[i]'his
              · simp [hneTF]
              · simp [cOutTrueS]
            · have hge : ((BitstringEncoding.bitEncode (step (s, b))).map M_step.outputAlphabet.symm).length ≤ 3 * i + 1 := by
                rw [List.length_map, bitEncode_list_bool_length]; omega
              rw [List.getElem?_eq_none hge, List.getElem?_eq_none (by omega)]
              simp [cellOf, hneNT]
        · rw [dif_neg hjB, if_neg hjB]
          change wireVal simS.1 (encState B s ++ [b]) initS.2.1 = false
          rw [wireVal_extends sSimS.1 hxLen sInitS.2.2.1, hInitX.1]
    have hReadSpec : ∀ s : List Bool, s.length ≤ B →
        read.2.map (fun idx => wireVal read.1 (encState B s) idx) = [out s] := by
      intro s hs
      have hxLen : (encState B s).length = m := encState_length B s
      have hInitX := sInitO.2.2.2.2.2 s hs
      have hLenX : (BitstringEncoding.bitEncode s).length = 3 * s.length :=
        bitEncode_list_bool_length s
      have hCapX : (BitstringEncoding.bitEncode s).length + T_out * maxPushes M_out.tm ≤
          M_cap_out := by
        rw [hLenX]; dsimp only [M_cap_out]; omega
      have hSimCfg := sSimO.2.2.2.2 (encState B s) hxLen hInitX.1 hInitX.2.1
        (BitstringEncoding.bitEncode s) hCapX hInitX.2.2
      have hOut : TM2OutputsInTime M_out.tm
          ((BitstringEncoding.bitEncode s).map M_out.inputAlphabet.symm)
          (some ((BitstringEncoding.bitEncode (out s)).map M_out.outputAlphabet.symm))
          (M_out.time.eval (BitstringEncoding.bitEncode s).length) :=
        M_out.outputsFun s
      have hTimeLe : M_out.time.eval (BitstringEncoding.bitEncode s).length ≤ T_out :=
        poly_eval_mono M_out.time (by rw [hLenX]; omega)
      have hEqCfg : (stepTotal M_out.tm)^[T_out]
          (initList M_out.tm ((BitstringEncoding.bitEncode s).map M_out.inputAlphabet.symm)) =
          haltList M_out.tm ((BitstringEncoding.bitEncode (out s)).map M_out.outputAlphabet.symm) :=
        evalsToInTime_stepTotal_le M_out.tm hOut hTimeLe
      rw [hEqCfg] at hSimCfg
      have hCell0 := hSimCfg.2.2 M_out.tm.k₁ ⟨0, hM_out_pos⟩ cOutTrueO
      have hStk0 : ((haltList M_out.tm
          ((BitstringEncoding.bitEncode (out s)).map M_out.outputAlphabet.symm)).stk M_out.tm.k₁)[0]? =
          some (M_out.outputAlphabet.symm (out s)) := by
        simp [haltList, BitstringEncoding.bitEncode, BitstringEncoding.toEncoding]
      rw [hStk0] at hCell0
      have hcEq : cellOf M_out.toTM2ComputableAux M_out.tm.k₁
          (some (M_out.outputAlphabet.symm (out s))) =
          some ⟨M_out.outputAlphabet.symm (out s),
            output_mem_reachSym M_out.toTM2ComputableAux _⟩ := by
        simp [cellOf, output_mem_reachSym M_out.toTM2ComputableAux]
      rw [hcEq] at hCell0
      simp only [read, List.map_cons, List.map_nil]
      congr 1
      rw [hCell0]
      cases hres : out s
      · have hne : eCell M_out.toTM2ComputableAux M_out.tm.k₁
            (some ⟨M_out.outputAlphabet.symm false, output_mem_reachSym M_out.toTM2ComputableAux false⟩) ≠
            cOutTrueO := by
          intro h
          have h1 := (eCell M_out.toTM2ComputableAux M_out.tm.k₁).injective h
          have h2 := congrArg Subtype.val (Option.some.inj h1)
          exact Bool.noConfusion (M_out.outputAlphabet.symm.injective h2)
        simp [hne]
      · simp [cOutTrueO]
    -- 对前缀做反向归纳，证明折叠过程保持状态编码不变量
    have hFold : ∀ pref : List Bool, pref.length ≤ 2 ^ n →
        pref.foldl (fun st bit => upd.2.map (fun idx => wireVal upd.1 (st ++ [bit]) idx)) start =
          encState B (pref.foldl (fun s b => step (s, b)) s₀) := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil =>
        intro _
        rfl
      | append_singleton pref b ih =>
        intro hlen
        have hlen' : pref.length ≤ 2 ^ n := by simp at hlen; omega
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih hlen']
        have hs : (pref.foldl (fun s b => step (s, b)) s₀).length ≤ B := hBound n pref hlen'
        have hs' : (step (pref.foldl (fun s b => step (s, b)) s₀, b)).length ≤ B := by
          have h := hBound n (pref ++ [b]) hlen
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
          exact h
        exact hUpdSpec _ b hs hs'
    intro table hTableLen
    have hle : table.length ≤ 2 ^ n := le_of_eq hTableLen
    have hSync := hFold table hle
    have hFinalLen : (table.foldl (fun s b => step (s, b)) s₀).length ≤ B := hBound n table hle
    change read.2.map (fun idx => wireVal read.1
      (table.foldl (fun st bit => upd.2.map (fun j => wireVal upd.1 (st ++ [bit]) j)) start) idx) =
      [out (table.foldl (fun s b => step (s, b)) s₀)]
    rw [hSync]
    exact hReadSpec _ hFinalLen

end OMA.P_P_ne_NP_R2_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1.H1 :=
  OMA.P_P_ne_NP_R2_H3_R1_H2_R1_H1.main_proof

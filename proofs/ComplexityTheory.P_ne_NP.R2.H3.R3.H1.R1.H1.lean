import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1
import Mathlib

-- 步骤 ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H1：将多项式时间 TM2 判定器编译为多项式规模布尔电路
-- Credit: @zlutao663939-hub

namespace OMA.P_P_ne_NP_R2_H3_R3_H1_R1_H1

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

/- ### 第六部分：输入比特串编码、多项式规模上界与主定理 -/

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

private lemma bitEncode_triple_length (a b x : List Bool) :
    (BitstringEncoding.bitEncode ((a, b), x)).length =
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode (a, b))).length + 3 * x.length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode (a, b)) ++
    BitstringEncoding.bitEncode x).length = _
  rw [List.length_append, bitEncode_list_bool_length]

private lemma bitEncode_pair_length (a b : List Bool) :
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode (a, b))).length =
      12 * a.length + 6 * b.length + 3 := by
  rw [BitstringEncoding.length_delimit]
  change 2 * (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
    BitstringEncoding.bitEncode b).length + 1 = _
  rw [List.length_append, BitstringEncoding.length_delimit,
    bitEncode_list_bool_length, bitEncode_list_bool_length]
  omega

private lemma poly_eval_le_const_mul_pow (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ (p.support.sum fun i => p.coeff i) * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  apply Nat.mul_le_mul_left
  calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
    _ ≤ (m + 1) ^ p.natDegree :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (Polynomial.le_natDegree_of_mem_supp i hi)

/-- 构造初始常量门与输入取反门，并将初始配置编入独热导线。 -/
private noncomputable def buildInit (M : TM2ComputableAux Bool Bool)
    (a b : List Bool) (n M_cap : ℕ) :
    List Gate × ℕ × ℕ × CfgWires M M_cap :=
  let rF := addGate n [] (fun _ _ => false) 0 0
  let rT := addGate n rF.1 (fun _ _ => true) 0 0
  let rNot := buildVec n (fun i g => addGate n g (fun u _ => !u) i.val i.val) rT.1
  let pref := BitstringEncoding.delimit (BitstringEncoding.bitEncode (a, b))
  let wF := rF.2
  let wT := rT.2
  let lW := constOneHot wF wT (eL M (some M.tm.main))
  let vW := constOneHot wF wT (eS M M.tm.initialState)
  let sW : ∀ k : M.tm.K, Fin M_cap → Fin (C_card M k) → ℕ := fun k j =>
    if hk : k = M.tm.k₀ then
      if hj : j.val < pref.length then
        constOneHot wF wT
          (eCell M k (some ⟨hk ▸ M.inputAlphabet.symm (pref[j.val]'hj), by
            subst hk; exact input_mem_reachSym M _⟩))
      else if hj2 : j.val - pref.length < 3 * n then
        let r := j.val - pref.length
        if r % 3 = 0 then
          constOneHot wF wT
            (eCell M k (some ⟨hk ▸ M.inputAlphabet.symm true, by
              subst hk; exact input_mem_reachSym M true⟩))
        else if r % 3 = 1 then
          let idx : Fin n := ⟨r / 3, by omega⟩
          let cT := eCell M k (some ⟨hk ▸ M.inputAlphabet.symm true, by
            subst hk; exact input_mem_reachSym M true⟩)
          let cF := eCell M k (some ⟨hk ▸ M.inputAlphabet.symm false, by
            subst hk; exact input_mem_reachSym M false⟩)
          fun ci => if ci = cT then idx.val else if ci = cF then rNot.2 idx else wF
        else
          constOneHot wF wT
            (eCell M k (some ⟨hk ▸ M.inputAlphabet.symm false, by
              subst hk; exact input_mem_reachSym M false⟩))
      else
        constOneHot wF wT (eCell M k none)
    else
      constOneHot wF wT (eCell M k none)
  (rNot.1, wF, wT, ⟨lW, vW, sW⟩)

private lemma buildInit_spec (M : TM2ComputableAux Bool Bool)
    (a b : List Bool) {n : ℕ} (hn : 0 < n) (M_cap : ℕ) :
    let r := buildInit M a b n M_cap
    let gs := r.1
    let wF := r.2.1
    let wT := r.2.2.1
    let cw := r.2.2.2
    ValidGates n gs ∧ gs.length ≤ 2 + n ∧
      wF < n + gs.length ∧ wT < n + gs.length ∧ CfgValid M n gs cw ∧
      ∀ x : List Bool, x.length = n →
        wireVal gs x wF = false ∧ wireVal gs x wT = true ∧
        CfgVal M gs x cw
          (initList M.tm ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm)) := by
  dsimp only [buildInit]
  have sF := addGate_spec (validGates_nil n) (fun _ _ => false) (w₁ := 0) (w₂ := 0) hn hn
  set rF := addGate n [] (fun _ _ => false) 0 0
  have sT := addGate_spec sF.2.1 (fun _ _ => true) (w₁ := 0) (w₂ := 0)
    (by have := sF.2.2.1; omega) (by have := sF.2.2.1; omega)
  set rT := addGate n rF.1 (fun _ _ => true) 0 0
  let P : List Gate → Fin n → ℕ → Prop := fun g i w =>
    w < n + g.length ∧ ∀ (x : List Bool) (hx : x.length = n), wireVal g x w = !(x[i.val]'(by have := i.isLt; omega))
  have hP_mono : ∀ {g₁ g₂ i w}, Extends g₁ g₂ → P g₁ i w → P g₂ i w := by
    intro g₁ g₂ i w hext hp
    have hle := extends_length_le hext
    refine ⟨by have := hp.1; omega, fun x hx => ?_⟩
    rw [wireVal_extends hext hx hp.1]
    exact hp.2 x hx
  have sNot := buildVec_spec n rT.1 n P hP_mono 1
    (fun i g => addGate n g (fun u _ => !u) i.val i.val)
    (fun i g _ hg => by
      have s := addGate_spec hg (fun u _ => !u) (w₁ := i.val) (w₂ := i.val) (by omega) (by omega)
      refine ⟨s.1, s.2.1, by omega, s.2.2.2.1, ?_⟩
      intro x hx
      rw [s.2.2.2.2 x hx, wireVal_input g hx i.isLt])
    (extends_refl rT.1) sT.2.1
  set rNot := buildVec n (fun i g => addGate n g (fun u _ => !u) i.val i.val) rT.1
  have hextF : Extends rF.1 rNot.1 := extends_trans sT.1 sNot.1
  have hleF := extends_length_le hextF
  have hleT := extends_length_le sNot.1
  have hwf : rF.2 < n + rNot.1.length := by have := sF.2.2.2.1; omega
  have hwt : rT.2 < n + rNot.1.length := by have := sT.2.2.2.1; omega
  have hlen : rNot.1.length ≤ 2 + n := by
    have a1 := sF.2.2.1
    have a2 := sT.2.2.1
    have a3 := sNot.2.2.1
    simp at a1
    omega
  refine ⟨sNot.2.1, hlen, hwf, hwt, ?_, ?_⟩
  · refine ⟨constOneHot_valid hwf hwt _, constOneHot_valid hwf hwt _, ?_⟩
    intro k j
    dsimp only
    split_ifs
    · exact constOneHot_valid hwf hwt _
    · exact constOneHot_valid hwf hwt _
    · intro ci
      dsimp only
      split_ifs
      · omega
      · exact (sNot.2.2.2 _).1
      · exact hwf
    · exact constOneHot_valid hwf hwt _
    · exact constOneHot_valid hwf hwt _
    · exact constOneHot_valid hwf hwt _
  · intro x hx
    have hvf : wireVal rNot.1 x rF.2 = false := by
      rw [wireVal_extends hextF hx sF.2.2.2.1, sF.2.2.2.2 x hx]
    have hvt : wireVal rNot.1 x rT.2 = true := by
      rw [wireVal_extends sNot.1 hx sT.2.2.2.1, sT.2.2.2.2 x hx]
    refine ⟨hvf, hvt, constOneHot_val hvf hvt _, constOneHot_val hvf hvt _, ?_⟩
    intro k j
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hInitStk :
          (initList M.tm ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm)).stk M.tm.k₀ =
            (BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm := by
        simp [initList]
      rw [hInitStk]
      dsimp only
      rw [dif_pos rfl]
      set pref := BitstringEncoding.delimit (BitstringEncoding.bitEncode (a, b))
      have hEnc : BitstringEncoding.bitEncode ((a, b), x) =
          pref ++ BitstringEncoding.bitEncode x := rfl
      by_cases hj : j.val < pref.length
      · rw [dif_pos hj]
        have hget : ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm)[j.val]? =
            some (M.inputAlphabet.symm (pref[j.val]'hj)) := by
          rw [hEnc, List.getElem?_map, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rfl
        rw [hget]
        have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm (pref[j.val]'hj))) =
            some ⟨M.inputAlphabet.symm (pref[j.val]'hj), input_mem_reachSym M _⟩ := by
          simp [cellOf, input_mem_reachSym M]
        rw [hcell]
        exact constOneHot_val hvf hvt _
      · rw [dif_neg hj]
        by_cases hj2 : j.val - pref.length < 3 * n
        · rw [dif_pos hj2]
          have hgetBit : (BitstringEncoding.bitEncode ((a, b), x))[j.val]? =
              (BitstringEncoding.bitEncode x)[j.val - pref.length]? := by
            rw [hEnc, List.getElem?_append_right (by omega)]
          have hbit := bitEncode_list_bool_getElem? x (j.val - pref.length) (by omega)
          rw [List.getElem?_map, hgetBit, hbit]
          split_ifs with c0 c1
          · simp only [Option.map_some]
            have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm true)) =
                some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩ := by
              simp [cellOf, input_mem_reachSym M]
            rw [hcell]
            exact constOneHot_val hvf hvt _
          · simp only [Option.map_some]
            set idx : Fin n := ⟨(j.val - pref.length) / 3, by omega⟩
            have hbitEq : x[(j.val - pref.length) / 3]'(by omega) = x[idx.val]'(by omega) := rfl
            rw [hbitEq]
            have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm (x[idx.val]'(by omega)))) =
                some ⟨M.inputAlphabet.symm (x[idx.val]'(by omega)), input_mem_reachSym M _⟩ := by
              simp [cellOf, input_mem_reachSym M]
            rw [hcell]
            intro ci
            set cT := eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm true, input_mem_reachSym M true⟩)
            set cF := eCell M M.tm.k₀ (some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩)
            have hcTF : cT ≠ cF := by
              intro h
              have h1 := (eCell M M.tm.k₀).injective h
              have h2 := congrArg Subtype.val (Option.some.inj h1)
              have h3 := M.inputAlphabet.symm.injective h2
              exact Bool.noConfusion h3
            cases hxv : x[idx.val]'(by omega)
            · change wireVal rNot.1 x (if ci = cT then idx.val else if ci = cF then rNot.2 idx else rF.2) =
                decide (cF = ci)
              by_cases hciT : ci = cT
              · subst hciT
                simp only [ite_true]
                rw [wireVal_input rNot.1 hx idx.isLt, hxv]
                simp [hcTF.symm]
              · simp only [if_neg hciT]
                by_cases hciF : ci = cF
                · subst hciF
                  simp only [ite_true]
                  rw [(sNot.2.2.2 idx).2 x hx, hxv]
                  simp
                · simp only [if_neg hciF, hvf]
                  have hne : cF ≠ ci := fun e => hciF e.symm
                  simp [hne]
            · change wireVal rNot.1 x (if ci = cT then idx.val else if ci = cF then rNot.2 idx else rF.2) =
                decide (cT = ci)
              by_cases hciT : ci = cT
              · subst hciT
                simp only [ite_true]
                rw [wireVal_input rNot.1 hx idx.isLt, hxv]
                simp
              · simp only [if_neg hciT]
                by_cases hciF : ci = cF
                · subst hciF
                  simp only [ite_true]
                  rw [(sNot.2.2.2 idx).2 x hx, hxv]
                  simp [hcTF]
                · simp only [if_neg hciF, hvf]
                  have hne : cT ≠ ci := fun e => hciT e.symm
                  simp [hne]
          · simp only [Option.map_some]
            have hcell : cellOf M M.tm.k₀ (some (M.inputAlphabet.symm false)) =
                some ⟨M.inputAlphabet.symm false, input_mem_reachSym M false⟩ := by
              simp [cellOf, input_mem_reachSym M]
            rw [hcell]
            exact constOneHot_val hvf hvt _
        · rw [dif_neg hj2]
          have hge : ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm).length ≤ j.val := by
            rw [List.length_map, bitEncode_triple_length, hx]
            dsimp only [pref] at hj hj2
            omega
          rw [List.getElem?_eq_none hge]
          simpa [cellOf] using constOneHot_val hvf hvt (eCell M M.tm.k₀ none)
    · have hInitOther :
          (initList M.tm ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm)).stk k = [] := by
        simp [initList, hk]
      rw [hInitOther, List.getElem?_nil]
      dsimp only
      rw [dif_neg hk]
      simpa [cellOf] using constOneHot_val hvf hvt (eCell M k none)

/-- 主结论：任意多项式时间判定器都可被多项式规模的布尔电路族计算。 -/
private theorem main_proof : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1.H1 := by
  intro test hpoly
  rcases hpoly with ⟨M⟩
  -- 提取时间多项式与单步门开销的常数上界
  let cPoly : ℕ := M.time.support.sum fun i => M.time.coeff i
  let dPoly : ℕ := M.time.natDegree
  let K_T : ℕ := cPoly * 5 ^ dPoly + 1
  let K_M : ℕ := 4 + maxPushes M.tm * K_T + 2
  -- 将 stepCost M M_cap 上界化为 K_step * (M_cap + 1)
  let K_node : ℕ :=
    L_card M.toTM2ComputableAux * 3 + S_card M.toTM2ComputableAux * 3 +
    K_card M.toTM2ComputableAux * (C_max M.toTM2ComputableAux * 3) +
    S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux +
    (S_card M.toTM2ComputableAux + 1) *
      (S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux) +
    S_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
    L_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
    S_card M.toTM2ComputableAux + 1
  let K_step : ℕ := L_card M.toTM2ComputableAux * ((maxStmtSize M.toTM2ComputableAux + 1) * K_node)
  have hnode_le : ∀ m : ℕ, nodeCost M.toTM2ComputableAux m ≤ K_node * (m + 1) := by
    intro m
    unfold nodeCost muxCost
    dsimp only [K_node]
    have hmul : K_card M.toTM2ComputableAux * (m * (C_max M.toTM2ComputableAux * 3)) =
        (K_card M.toTM2ComputableAux * (C_max M.toTM2ComputableAux * 3)) * m := by ring
    rw [hmul]
    set X := K_card M.toTM2ComputableAux * (C_max M.toTM2ComputableAux * 3)
    set R := L_card M.toTM2ComputableAux * 3 + S_card M.toTM2ComputableAux * 3
    set Q := S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux +
      (S_card M.toTM2ComputableAux + 1) *
        (S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux) +
      S_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
      L_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
      S_card M.toTM2ComputableAux + 1
    have haux : ∀ r x q : ℕ, r + x * m + q ≤ (r + x + q) * (m + 1) := fun r x q => by nlinarith
    have h1 := haux R X Q
    have heqL : R + X * m + Q =
        L_card M.toTM2ComputableAux * 3 + S_card M.toTM2ComputableAux * 3 +
          K_card M.toTM2ComputableAux * (C_max M.toTM2ComputableAux * 3) * m +
          S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux +
          (S_card M.toTM2ComputableAux + 1) *
            (S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux) +
          S_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
          L_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
          S_card M.toTM2ComputableAux + 1 := by
      dsimp only [R, X, Q]; ring
    have heqR : (R + X + Q) * (m + 1) =
        (L_card M.toTM2ComputableAux * 3 + S_card M.toTM2ComputableAux * 3 +
          K_card M.toTM2ComputableAux * (C_max M.toTM2ComputableAux * 3) +
          S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux +
          (S_card M.toTM2ComputableAux + 1) *
            (S_card M.toTM2ComputableAux * C_max M.toTM2ComputableAux) +
          S_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
          L_card M.toTM2ComputableAux * S_card M.toTM2ComputableAux +
          S_card M.toTM2ComputableAux + 1) * (m + 1) := by
      dsimp only [R, X, Q]; ring
    rwa [← heqL, ← heqR]
  have hstep_le : ∀ m : ℕ, stepCost M.toTM2ComputableAux m ≤ K_step * (m + 1) := by
    intro m
    unfold stepCost
    have h1 := hnode_le m
    have h2 : (maxStmtSize M.toTM2ComputableAux + 1) * nodeCost M.toTM2ComputableAux m ≤
        (maxStmtSize M.toTM2ComputableAux + 1) * (K_node * (m + 1)) :=
      Nat.mul_le_mul_left _ h1
    have h3 := Nat.mul_le_mul_left (L_card M.toTM2ComputableAux) h2
    calc _ ≤ L_card M.toTM2ComputableAux * ((maxStmtSize M.toTM2ComputableAux + 1) * (K_node * (m + 1))) := h3
      _ = K_step * (m + 1) := by dsimp only [K_step]; ring
  let A : ℕ := 1 + K_T * K_step * (K_M + 1)
  let d : ℕ := 2 * dPoly + 2
  refine ⟨A, d, ?_⟩
  intro a b n hn
  let S : ℕ := 3 * a.length + 3 * b.length + n + 3
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  let L₀ : ℕ := (BitstringEncoding.delimit (BitstringEncoding.bitEncode (a, b))).length + 3 * n
  have hL₀_eq : L₀ = 12 * a.length + 6 * b.length + 3 * n + 3 := by
    dsimp only [L₀]
    rw [bitEncode_pair_length]
    omega
  have hL₀_le : L₀ ≤ 4 * S := by dsimp only [S]; omega
  have hL₀1_le : L₀ + 1 ≤ 5 * S := by dsimp only [S]; omega
  let T : ℕ := M.time.eval L₀
  have hT_le : T ≤ K_T * S ^ dPoly := by
    have h1 := poly_eval_le_const_mul_pow M.time L₀
    have h2 : (L₀ + 1) ^ dPoly ≤ (5 * S) ^ dPoly := Nat.pow_le_pow_left hL₀1_le dPoly
    rw [mul_pow] at h2
    have h3 : cPoly * (L₀ + 1) ^ dPoly ≤ (cPoly * 5 ^ dPoly) * S ^ dPoly := by
      calc cPoly * (L₀ + 1) ^ dPoly ≤ cPoly * (5 ^ dPoly * S ^ dPoly) := Nat.mul_le_mul_left _ h2
        _ = (cPoly * 5 ^ dPoly) * S ^ dPoly := by ring
    have h4 : (cPoly * 5 ^ dPoly) * S ^ dPoly ≤ K_T * S ^ dPoly :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact h1.trans (h3.trans h4)
  let M_cap : ℕ := L₀ + T * maxPushes M.tm + 2
  have hM_pos : 0 < M_cap := by dsimp only [M_cap]; omega
  have hSd_le : S ^ dPoly ≤ S ^ (dPoly + 1) := Nat.pow_le_pow_right hS1 (Nat.le_succ dPoly)
  have hS_le_pow : S ≤ S ^ (dPoly + 1) := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ (dPoly + 1) := Nat.pow_le_pow_right hS1 (by omega)
  have h1_le_pow : 1 ≤ S ^ (dPoly + 1) := Nat.one_le_pow (dPoly + 1) S (by omega)
  have hM1_le : M_cap + 1 ≤ (K_M + 1) * S ^ (dPoly + 1) := by
    have hL : L₀ ≤ 4 * S ^ (dPoly + 1) := by
      calc L₀ ≤ 4 * S := hL₀_le
        _ ≤ 4 * S ^ (dPoly + 1) := Nat.mul_le_mul_left 4 hS_le_pow
    have hTp : T * maxPushes M.tm ≤ (maxPushes M.tm * K_T) * S ^ (dPoly + 1) := by
      calc T * maxPushes M.tm ≤ (K_T * S ^ dPoly) * maxPushes M.tm :=
            Nat.mul_le_mul_right _ hT_le
        _ = (maxPushes M.tm * K_T) * S ^ dPoly := by ring
        _ ≤ (maxPushes M.tm * K_T) * S ^ (dPoly + 1) := Nat.mul_le_mul_left _ hSd_le
    dsimp only [M_cap, K_M]
    calc L₀ + T * maxPushes M.tm + 2 + 1
        ≤ 4 * S ^ (dPoly + 1) + (maxPushes M.tm * K_T) * S ^ (dPoly + 1) + 3 * S ^ (dPoly + 1) := by
          omega
      _ = (4 + maxPushes M.tm * K_T + 2 + 1) * S ^ (dPoly + 1) := by ring
  -- 构造完整电路：初始化 + T 步转移 + 提取输出栈顶部导线
  let init := buildInit M.toTM2ComputableAux a b n M_cap
  have sInit := buildInit_spec M.toTM2ComputableAux a b hn M_cap
  let gs₀ := init.1
  let wF := init.2.1
  let wT := init.2.2.1
  let cw₀ := init.2.2.2
  let sim := compileSteps M.toTM2ComputableAux hM_pos n wF wT T gs₀ cw₀
  have sSim := compileSteps_spec M.toTM2ComputableAux hM_pos T sInit.1 sInit.2.2.1
    sInit.2.2.2.1 sInit.2.2.2.2.1
  let outWire : ℕ :=
    sim.2.sW M.tm.k₁ ⟨0, hM_pos⟩
      (eCell M.toTM2ComputableAux M.tm.k₁
        (some ⟨M.outputAlphabet.symm true, output_mem_reachSym M.toTM2ComputableAux true⟩))
  refine ⟨(sim.1, outWire), ?_, ?_, ?_⟩
  · -- 电路合法性
    refine ⟨sSim.2.2.2.1.2.2 M.tm.k₁ ⟨0, hM_pos⟩ _, sSim.2.1⟩
  · -- 门数量多项式上界
    have hgs0 : gs₀.length ≤ 2 + n := sInit.2.1
    have hsimLen : sim.1.length ≤ gs₀.length + T * stepCost M.toTM2ComputableAux M_cap :=
      sSim.2.2.1
    have hstepBound : T * stepCost M.toTM2ComputableAux M_cap ≤
        (K_T * K_step * (K_M + 1)) * S ^ (2 * dPoly + 1) := by
      have hsc := hstep_le M_cap
      calc T * stepCost M.toTM2ComputableAux M_cap
          ≤ T * (K_step * (M_cap + 1)) := Nat.mul_le_mul_left T hsc
        _ ≤ (K_T * S ^ dPoly) * (K_step * ((K_M + 1) * S ^ (dPoly + 1))) :=
            Nat.mul_le_mul hT_le (Nat.mul_le_mul_left K_step hM1_le)
        _ = (K_T * K_step * (K_M + 1)) * (S ^ dPoly * S ^ (dPoly + 1)) := by ring
        _ = (K_T * K_step * (K_M + 1)) * S ^ (2 * dPoly + 1) := by
            rw [← pow_add, show dPoly + (dPoly + 1) = 2 * dPoly + 1 by omega]
    have hPow1 : S ^ (2 * dPoly + 1) ≤ S ^ d := Nat.pow_le_pow_right hS1 (by dsimp only [d]; omega)
    have hn_le : n ≤ S ^ d := by
      calc n ≤ S := by dsimp only [S]; omega
        _ = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ d := Nat.pow_le_pow_right hS1 (by dsimp only [d]; omega)
    calc sim.1.length ≤ 2 + n + T * stepCost M.toTM2ComputableAux M_cap := by omega
      _ ≤ 2 + S ^ d + (K_T * K_step * (K_M + 1)) * S ^ d := by
          have := hstepBound.trans (Nat.mul_le_mul_left _ hPow1)
          omega
      _ = 2 + A * S ^ d := by dsimp only [A]; ring
  · -- 电路输出与 `test ((a, b), x)` 精确一致
    intro x hx
    have hInitX := sInit.2.2.2.2.2 x hx
    have hLenX : (BitstringEncoding.bitEncode ((a, b), x)).length = L₀ := by
      rw [bitEncode_triple_length, hx]
    have hCapX : (BitstringEncoding.bitEncode ((a, b), x)).length + T * maxPushes M.tm ≤ M_cap := by
      rw [hLenX]; dsimp only [M_cap]; omega
    have hSimCfg := sSim.2.2.2.2 x hx hInitX.1 hInitX.2.1
      (BitstringEncoding.bitEncode ((a, b), x)) hCapX hInitX.2.2
    have hOut : TM2OutputsInTime M.tm
        ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm)
        (some ((BitstringEncoding.bitEncode (test ((a, b), x))).map M.outputAlphabet.symm))
        (M.time.eval (BitstringEncoding.bitEncode ((a, b), x)).length) :=
      M.outputsFun ((a, b), x)
    rw [hLenX] at hOut
    have hEqCfg : (stepTotal M.tm)^[T]
        (initList M.tm ((BitstringEncoding.bitEncode ((a, b), x)).map M.inputAlphabet.symm)) =
        haltList M.tm ((BitstringEncoding.bitEncode (test ((a, b), x))).map M.outputAlphabet.symm) := by
      exact evalsToInTime_stepTotal M.tm hOut
    rw [hEqCfg] at hSimCfg
    have hCell0 := hSimCfg.2.2 M.tm.k₁ ⟨0, hM_pos⟩
      (eCell M.toTM2ComputableAux M.tm.k₁
        (some ⟨M.outputAlphabet.symm true, output_mem_reachSym M.toTM2ComputableAux true⟩))
    change wireVal sim.1 x outWire = _ at hCell0
    have hStk0 : ((haltList M.tm
        ((BitstringEncoding.bitEncode (test ((a, b), x))).map M.outputAlphabet.symm)).stk M.tm.k₁)[0]? =
        some (M.outputAlphabet.symm (test ((a, b), x))) := by
      simp [haltList, BitstringEncoding.bitEncode, BitstringEncoding.toEncoding]
    rw [hStk0] at hCell0
    have hCellEq : cellOf M.toTM2ComputableAux M.tm.k₁
        (some (M.outputAlphabet.symm (test ((a, b), x)))) =
        some ⟨M.outputAlphabet.symm (test ((a, b), x)),
          output_mem_reachSym M.toTM2ComputableAux _⟩ := by
      simp [cellOf, output_mem_reachSym M.toTM2ComputableAux]
    rw [hCellEq] at hCell0
    change wireVal sim.1 x outWire = test ((a, b), x)
    rw [hCell0]
    cases hres : test ((a, b), x)
    · have hne : eCell M.toTM2ComputableAux M.tm.k₁
          (some ⟨M.outputAlphabet.symm false, output_mem_reachSym M.toTM2ComputableAux false⟩) ≠
          eCell M.toTM2ComputableAux M.tm.k₁
          (some ⟨M.outputAlphabet.symm true, output_mem_reachSym M.toTM2ComputableAux true⟩) := by
        intro h
        have h1 := (eCell M.toTM2ComputableAux M.tm.k₁).injective h
        have h2 := congrArg Subtype.val (Option.some.inj h1)
        exact Bool.noConfusion (M.outputAlphabet.symm.injective h2)
      simp [hne]
    · simp

end OMA.P_P_ne_NP_R2_H3_R3_H1_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1.H1 :=
  OMA.P_P_ne_NP_R2_H3_R3_H1_R1_H1.main_proof

import OMAStatements.S_mo_249303
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_249303

namespace OMA.P_mo_249303

/-! Abelian group and Koszul sign helpers -/

private def abNsmul (G : AbGroup) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (abNsmul G n x) x

private def abZsmul (G : AbGroup) : Int → G.Carrier → G.Carrier
  | Int.ofNat n, x => abNsmul G n x
  | Int.negSucc n, x => G.neg (abNsmul G (n + 1) x)

def toAddCommGroup (G : AbGroup) : AddCommGroup G.Carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  nsmul := abNsmul G
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := abZsmul G
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  add_comm := G.add_comm
  neg_add_cancel a := by
    change G.add (G.neg a) a = G.zero
    rw [G.add_comm]; exact G.add_neg a

instance instAddCommGroupAb (G : AbGroup) : AddCommGroup G.Carrier := toAddCommGroup G

lemma ab_add_eq (G : AbGroup) (a b : G.Carrier) : G.add a b = a + b := rfl
lemma ab_zero_eq (G : AbGroup) : G.zero = 0 := rfl
lemma ab_neg_eq (G : AbGroup) (a : G.Carrier) : G.neg a = -a := rfl

lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := neg_zero
lemma ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := neg_neg a
lemma ab_neg_add (G : AbGroup) (a b : G.Carrier) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := neg_add a b
lemma ab_neg_add_cancel (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := neg_add_cancel a
lemma ab_add_add_add_comm (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := add_add_add_comm a b c d
lemma ab_add_eq_zero_iff (G : AbGroup) {a b : G.Carrier} : G.add a b = G.zero ↔ a = G.neg b :=
  add_eq_zero_iff_eq_neg

lemma sgnMul_zero (G : AbGroup) (x : G.Carrier) : sgnMul 0 G x = x := by
  simp [sgnMul]

lemma sgnMul_zero_val (d : Int) (G : AbGroup) : sgnMul d G G.zero = G.zero := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · exact ab_neg_zero G

lemma sgnMul_add (d : Int) (G : AbGroup) (x y : G.Carrier) :
    sgnMul d G (G.add x y) = G.add (sgnMul d G x) (sgnMul d G y) := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · exact ab_neg_add G x y

lemma sgnMul_neg (d : Int) (G : AbGroup) (x : G.Carrier) :
    sgnMul d G (G.neg x) = G.neg (sgnMul d G x) := by
  simp only [sgnMul]
  split_ifs <;> rfl

lemma sgnMul_sgnMul (d₁ d₂ : Int) (G : AbGroup) (x : G.Carrier) :
    sgnMul d₁ G (sgnMul d₂ G x) = sgnMul (d₁ + d₂) G x := by
  simp only [sgnMul]
  split_ifs
  all_goals try rw [ab_neg_neg]
  all_goals first | rfl | omega

lemma sgnMul_congr {d₁ d₂ : Int} (h : (d₁ - d₂) % 2 = 0) (G : AbGroup) (x : G.Carrier) :
    sgnMul d₁ G x = sgnMul d₂ G x := by
  simp only [sgnMul]
  split_ifs <;> first | rfl | omega

lemma sgnMul_neg_congr {d₁ d₂ : Int} (h : (d₁ - d₂) % 2 = 1) (G : AbGroup) (x : G.Carrier) :
    sgnMul d₁ G x = G.neg (sgnMul d₂ G x) := by
  simp only [sgnMul]
  split_ifs
  all_goals try rw [ab_neg_neg]
  all_goals first | rfl | omega

lemma sgnMul_cancel {d₁ d₂ : Int} (h : (d₁ - d₂) % 2 = 1) (G : AbGroup) (x : G.Carrier) :
    G.add (sgnMul d₁ G x) (sgnMul d₂ G x) = G.zero := by
  rw [sgnMul_neg_congr h G x, ab_neg_add_cancel]

/-! Chain and OptChain helpers -/

def optDeg {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y : Obj}, OptChain Hom X Y → Int
  | _, _, .nil _ => 0
  | _, _, .some γ => chainDeg γ

lemma chainDeg_append {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (γ₁ : Chain Hom X Y) (γ₂ : Chain Hom Y Z),
      chainDeg (chainAppend γ₁ γ₂) = chainDeg γ₁ + chainDeg γ₂
  | _, _, _, .one _ _, _ => rfl
  | _, _, _, .cons _ _ rest, γ₂ => by
    simp only [chainAppend, chainDeg, chainDeg_append rest γ₂]
    ring

lemma chainLen_append {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (γ₁ : Chain Hom X Y) (γ₂ : Chain Hom Y Z),
      chainLen (chainAppend γ₁ γ₂) = chainLen γ₁ + chainLen γ₂
  | _, _, _, .one _ _, _ => by simp [chainAppend, chainLen]; omega
  | _, _, _, .cons _ _ rest, γ₂ => by
    simp only [chainAppend, chainLen, chainLen_append rest γ₂]
    omega

lemma chainAppend_assoc {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {W X Y Z : Obj} (γ₁ : Chain Hom W X) (γ₂ : Chain Hom X Y) (γ₃ : Chain Hom Y Z),
      chainAppend (chainAppend γ₁ γ₂) γ₃ = chainAppend γ₁ (chainAppend γ₂ γ₃)
  | _, _, _, _, .one _ _, _, _ => rfl
  | _, _, _, _, .cons _ _ rest, γ₂, γ₃ => by
    simp only [chainAppend, chainAppend_assoc rest γ₂ γ₃]

lemma chainDeg_prependOpt {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (pre : OptChain Hom X Y) (γ : Chain Hom Y Z),
      chainDeg (prependOpt pre γ) = optDeg pre + chainDeg γ
  | _, _, _, .nil _, _ => by simp [prependOpt, optDeg]
  | _, _, _, .some _, _ => by simp [prependOpt, optDeg, chainDeg_append]

lemma chainDeg_appendOpt {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj} (γ : Chain Hom X Y) (post : OptChain Hom Y Z),
      chainDeg (appendOpt γ post) = chainDeg γ + optDeg post
  | _, _, _, _, .nil _ => by simp [appendOpt, optDeg]
  | _, _, _, _, .some _ => by simp [appendOpt, optDeg, chainDeg_append]

lemma chainDeg_slot {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {W A B Z : Obj} (pre : OptChain Hom W A) (d : Int) (x : (Hom A B).Carrier)
    (post : OptChain Hom B Z) :
    chainDeg (prependOpt pre (appendOpt (.one d x) post)) = optDeg pre + d + optDeg post := by
  rw [chainDeg_prependOpt, chainDeg_appendOpt]
  simp [chainDeg]
  ring

lemma cons_prependOpt {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {V W X Z : Obj} (d : Int) (x : (Hom V W).Carrier) (pre : OptChain Hom W X)
      (γ : Chain Hom X Z),
      .cons d x (prependOpt pre γ) = prependOpt (.some (appendOpt (.one d x) pre)) γ
  | _, _, _, _, _, _, .nil _, _ => rfl
  | _, _, _, _, _, _, .some _, _ => rfl

lemma appendOpt_chainAppend {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {W X Y Z : Obj} (γ : Chain Hom W X) (post : OptChain Hom X Y) (α : Chain Hom Y Z),
      chainAppend (appendOpt γ post) α = appendOpt γ (.some (prependOpt post α))
  | _, _, _, _, _, .nil _, _ => rfl
  | _, _, _, _, γ, .some p, α => chainAppend_assoc γ p α

lemma prependOpt_chainAppend {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {W X Y Z : Obj} (pre : OptChain Hom W X) (γ : Chain Hom X Y) (α : Chain Hom Y Z),
      chainAppend (prependOpt pre γ) α = prependOpt pre (chainAppend γ α)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .some p, γ, α => chainAppend_assoc p γ α

lemma prependOpt_appendOpt_chainAppend {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {W A B X Y : Obj} (pre : OptChain Hom W A) (γ : Chain Hom A B)
    (post : OptChain Hom B X) (α : Chain Hom X Y) :
    chainAppend (prependOpt pre (appendOpt γ post)) α =
      prependOpt pre (appendOpt γ (.some (prependOpt post α))) := by
  rw [prependOpt_chainAppend, appendOpt_chainAppend]

lemma chainAppend_prependOpt {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {V W X Y : Obj} (γ : Chain Hom V W) (pre : OptChain Hom W X) (σ : Chain Hom X Y) :
    chainAppend γ (prependOpt pre σ) = prependOpt (.some (appendOpt γ pre)) σ := by
  cases pre with
  | nil => rfl
  | some p => simp only [prependOpt, appendOpt, chainAppend_assoc]

lemma prependOpt_cons_eq {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X₀ X Y Z : Obj} (pre : OptChain Hom X₀ X) (d : Int) (a : (Hom X Y).Carrier)
      (σ : Chain Hom Y Z),
      prependOpt pre (.cons d a σ) = prependOpt (.some (prependOpt pre (.one d a))) σ
  | _, _, _, _, .nil _, _, _, _ => rfl
  | _, _, _, _, .some p, d, a, σ => by
    simp only [prependOpt]
    rw [chainAppend_assoc]
    rfl

lemma optDeg_some_prependOpt_one {Obj : Type} {Hom : Obj → Obj → AbGroup}
    {X₀ X Y : Obj} (pre : OptChain Hom X₀ X) (d : Int) (a : (Hom X Y).Carrier) :
    optDeg (.some (prependOpt pre (.one d a))) = optDeg pre + d := by
  simp only [optDeg, chainDeg_prependOpt, chainDeg]

/-! Multi-additivity at fixed source object and combinators -/

def IsMultiAddAt {Obj : Type} {Hom : Obj → Obj → AbGroup} {W Z : Obj} {G : AbGroup}
    (F : Chain Hom W Z → G.Carrier) : Prop :=
  (∀ {A B : Obj} (pre : OptChain Hom W A) (d : Int)
      (x y : (Hom A B).Carrier) (post : OptChain Hom B Z),
    F (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
      G.add (F (prependOpt pre (appendOpt (.one d x) post)))
            (F (prependOpt pre (appendOpt (.one d y) post)))) ∧
  (∀ {A B : Obj} (pre : OptChain Hom W A) (d : Int) (post : OptChain Hom B Z),
    F (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = G.zero)

lemma isMultiAdd_at {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : Obj → AbGroup}
    {F : ∀ {W : Obj}, Chain Hom W Z → (G W).Carrier}
    (hF : IsMultiAdd (G := G) F) {W : Obj} :
    IsMultiAddAt (G := G W) (fun γ => F (W := W) γ) :=
  ⟨fun pre d x y post => hF.1 pre d x y post, fun pre d post => hF.2 pre d post⟩

lemma isMultiAddAt_one_add {Obj : Type} {Hom : Obj → Obj → AbGroup} {A Z : Obj} {G : AbGroup}
    {F : Chain Hom A Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (d : Int) (x y : (Hom A Z).Carrier) :
    F (.one d ((Hom A Z).add x y)) = G.add (F (.one d x)) (F (.one d y)) :=
  hF.1 (.nil A) d x y (.nil Z)

lemma isMultiAddAt_one_zero {Obj : Type} {Hom : Obj → Obj → AbGroup} {A Z : Obj} {G : AbGroup}
    {F : Chain Hom A Z → G.Carrier} (hF : IsMultiAddAt (G := G) F) (d : Int) :
    F (.one d (Hom A Z).zero) = G.zero :=
  hF.2 (.nil A) d (.nil Z)

lemma isMultiAddAt_one_neg {Obj : Type} {Hom : Obj → Obj → AbGroup} {A Z : Obj} {G : AbGroup}
    {F : Chain Hom A Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (d : Int) (x : (Hom A Z).Carrier) :
    F (.one d ((Hom A Z).neg x)) = G.neg (F (.one d x)) := by
  rw [← ab_add_eq_zero_iff, ← isMultiAddAt_one_add hF, (Hom A Z).add_comm, (Hom A Z).add_neg,
      isMultiAddAt_one_zero hF]

lemma isMultiAddAt_one_sgnMul {Obj : Type} {Hom : Obj → Obj → AbGroup} {A Z : Obj} {G : AbGroup}
    {F : Chain Hom A Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (m d : Int) (x : (Hom A Z).Carrier) :
    F (.one d (sgnMul m (Hom A Z) x)) = sgnMul m G (F (.one d x)) := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · exact isMultiAddAt_one_neg hF d x

lemma isMultiAddAt_cons_head_add {Obj : Type} {Hom : Obj → Obj → AbGroup} {W A Z : Obj} {G : AbGroup}
    {F : Chain Hom W Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (d : Int) (x y : (Hom W A).Carrier) (rest : Chain Hom A Z) :
    F (.cons d ((Hom W A).add x y) rest) = G.add (F (.cons d x rest)) (F (.cons d y rest)) :=
  hF.1 (.nil W) d x y (.some rest)

lemma isMultiAddAt_cons_head_zero {Obj : Type} {Hom : Obj → Obj → AbGroup} {W A Z : Obj} {G : AbGroup}
    {F : Chain Hom W Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (d : Int) (rest : Chain Hom A Z) :
    F (.cons d (Hom W A).zero rest) = G.zero :=
  hF.2 (.nil W) d (.some rest)

lemma isMultiAddAt_cons_head_sgnMul {Obj : Type} {Hom : Obj → Obj → AbGroup} {W A Z : Obj} {G : AbGroup}
    {F : Chain Hom W Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (m d : Int) (x : (Hom W A).Carrier) (rest : Chain Hom A Z) :
    F (.cons d (sgnMul m (Hom W A) x) rest) = sgnMul m G (F (.cons d x rest)) := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · rw [← ab_add_eq_zero_iff, ← isMultiAddAt_cons_head_add hF, (Hom W A).add_comm,
        (Hom W A).add_neg, isMultiAddAt_cons_head_zero hF]

lemma isMultiAddAt_cons_right {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ W₁ Z : Obj} {G : AbGroup}
    {F : Chain Hom W₀ Z → G.Carrier} (hF : IsMultiAddAt (G := G) F)
    (d₀ : Int) (x₀ : (Hom W₀ W₁).Carrier) :
    IsMultiAddAt (G := G) (fun γ => F (.cons d₀ x₀ γ)) := by
  constructor
  · intro A B pre d x y post
    simpa only [cons_prependOpt] using hF.1 (.some (appendOpt (.one d₀ x₀) pre)) d x y post
  · intro A B pre d post
    simpa only [cons_prependOpt] using hF.2 (.some (appendOpt (.one d₀ x₀) pre)) d post

lemma isMultiAdd_append_right {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : Obj → AbGroup}
    {F : ∀ {W : Obj}, Chain Hom W Y → (G W).Carrier}
    (hF : IsMultiAdd (G := G) F) (α : Chain Hom X Y) :
    IsMultiAdd (G := G) (fun {W} γ => F (chainAppend γ α)) := by
  constructor
  · intro W A B pre d x y post
    simpa only [prependOpt_appendOpt_chainAppend] using
      hF.1 pre d x y (.some (prependOpt post α))
  · intro W A B pre d post
    simpa only [prependOpt_appendOpt_chainAppend] using
      hF.2 pre d (.some (prependOpt post α))

lemma isMultiAdd_zero_fn {Obj : Type} {Hom : Obj → Obj → AbGroup} (Z : Obj) (G : Obj → AbGroup) :
    IsMultiAdd (Hom := Hom) (Z := Z) (G := G) (fun {W} _ => (G W).zero) := by
  constructor
  · intro W _ _ _ _ _ _ _
    dsimp only
    exact ((G W).zero_add _).symm
  · intro W _ _ _ _ _; rfl

lemma isMultiAdd_add_fn {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : Obj → AbGroup}
    {F₁ F₂ : ∀ {W : Obj}, Chain Hom W Z → (G W).Carrier}
    (h₁ : IsMultiAdd (G := G) F₁) (h₂ : IsMultiAdd (G := G) F₂) :
    IsMultiAdd (G := G) (fun {W} γ => (G W).add (F₁ γ) (F₂ γ)) := by
  constructor
  · intro W A B pre d x y post
    dsimp only
    have ha := h₁.1 pre d x y post
    have hb := h₂.1 pre d x y post
    dsimp only at ha hb
    rw [ha, hb, ab_add_add_add_comm]
  · intro W A B pre d post
    dsimp only
    have ha := h₁.2 pre d post
    have hb := h₂.2 pre d post
    dsimp only at ha hb
    rw [ha, hb, (G W).zero_add]

lemma isMultiAdd_neg_fn {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : Obj → AbGroup}
    {F : ∀ {W : Obj}, Chain Hom W Z → (G W).Carrier}
    (hF : IsMultiAdd (G := G) F) :
    IsMultiAdd (G := G) (fun {W} γ => (G W).neg (F γ)) := by
  constructor
  · intro W A B pre d x y post
    dsimp only
    have h := hF.1 pre d x y post
    dsimp only at h
    rw [h, ab_neg_add]
  · intro W A B pre d post
    dsimp only
    have h := hF.2 pre d post
    dsimp only at h
    rw [h, ab_neg_zero]

lemma isMultiAdd_sgnMul_deg {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : Obj → AbGroup}
    {F : ∀ {W : Obj}, Chain Hom W Z → (G W).Carrier}
    (hF : IsMultiAdd (G := G) F) (s : Int → Int) :
    IsMultiAdd (G := G) (fun {W} γ => sgnMul (s (chainDeg γ)) (G W) (F γ)) := by
  constructor
  · intro W A B pre d x y post
    dsimp only
    simp only [chainDeg_slot]
    have h1 := hF.1 pre d x y post
    dsimp only at h1
    rw [h1, sgnMul_add]
  · intro W A B pre d post
    dsimp only
    have h2 := hF.2 pre d post
    dsimp only at h2
    rw [h2, sgnMul_zero_val]

/-! Linearity of sumPrefix, sumInner, and sumSuffix -/

lemma sumPrefix_add_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (K₁ K₂ : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => G.add (K₁ σ) (K₂ σ)) bLeft γ =
        G.add (sumPrefix dAcc K₁ bLeft γ) (sumPrefix dAcc K₂ bLeft γ)
  | _, _, .one _ _ => rfl
  | _, bLeft, .cons d x rest => by
    simp only [sumPrefix]
    rw [sumPrefix_add_K (dAcc + d) K₁ K₂ (fun σ => bLeft (.cons d x σ)) rest, ab_add_add_add_comm]

lemma sumPrefix_zero_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) :
    ∀ {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix (G := G) dAcc (fun _ => G.zero) bLeft γ = G.zero
  | _, _, .one _ _ => rfl
  | _, bLeft, .cons d x rest => by
    simp only [sumPrefix]
    rw [sumPrefix_zero_K (dAcc + d) (fun σ => bLeft (.cons d x σ)) rest, G.zero_add]

lemma sumPrefix_neg_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => G.neg (K σ)) bLeft γ = G.neg (sumPrefix dAcc K bLeft γ)
  | _, _, .one _ _ => rfl
  | _, bLeft, .cons d x rest => by
    simp only [sumPrefix]
    rw [sumPrefix_neg_K (dAcc + d) K (fun σ => bLeft (.cons d x σ)) rest, ab_neg_add]

lemma sumPrefix_sgnMul_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc m : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => sgnMul m G (K σ)) bLeft γ = sgnMul m G (sumPrefix dAcc K bLeft γ)
  | _, _, .one _ _ => rfl
  | _, bLeft, .cons d x rest => by
    simp only [sumPrefix]
    rw [sumPrefix_sgnMul_K (dAcc + d) m K (fun σ => bLeft (.cons d x σ)) rest, sgnMul_add]

lemma sumPrefix_add_bLeft {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    ∀ {W : Obj} (b₁ b₂ : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc K (fun {B} σ => (Hom W₀ B).add (b₁ σ) (b₂ σ)) γ =
        G.add (sumPrefix dAcc K b₁ γ) (sumPrefix dAcc K b₂ γ)
  | _, b₁, b₂, .one d x => isMultiAddAt_one_add hK _ (b₁ (.one d x)) (b₂ (.one d x))
  | _, b₁, b₂, .cons d x rest => by
    simp only [sumPrefix]
    rw [isMultiAddAt_cons_head_add hK _ (b₁ (.one d x)) (b₂ (.one d x)) rest]
    rw [sumPrefix_add_bLeft (dAcc + d) K hK (fun σ => b₁ (.cons d x σ)) (fun σ => b₂ (.cons d x σ)) rest]
    rw [ab_add_add_add_comm]

lemma sumPrefix_zero_bLeft {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int) (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    ∀ {W : Obj} (γ : Chain Hom W X),
      sumPrefix dAcc K (fun {B} _ => (Hom W₀ B).zero) γ = G.zero
  | _, .one d x => isMultiAddAt_one_zero hK _
  | _, .cons d x rest => by
    simp only [sumPrefix]
    rw [isMultiAddAt_cons_head_zero hK _ rest, sumPrefix_zero_bLeft (dAcc + d) K hK rest, G.zero_add]

lemma sumPrefix_sgnMul_bLeft {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc m : Int) (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    ∀ {W : Obj} (b₁ : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc K (fun {B} σ => sgnMul m (Hom W₀ B) (b₁ σ)) γ =
        sgnMul m G (sumPrefix dAcc K b₁ γ)
  | _, b₁, .one d x => isMultiAddAt_one_sgnMul hK m _ (b₁ (.one d x))
  | _, b₁, .cons d x rest => by
    simp only [sumPrefix]
    rw [isMultiAddAt_cons_head_sgnMul hK m _ (b₁ (.one d x)) rest]
    rw [sumPrefix_sgnMul_bLeft (dAcc + d) m K hK (fun σ => b₁ (.cons d x σ)) rest, sgnMul_add]

lemma sumInner_add_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (K₁ K₂ : Chain Hom W X → G.Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => G.add (K₁ σ) (K₂ σ)) γ =
        G.add (sumInner b K₁ γ) (sumInner b K₂ γ)
  | _, _, _, .one _ _ => rfl
  | _, K₁, K₂, .cons d x rest => by
    simp only [sumInner]
    rw [sumPrefix_add_K, sumInner_add_K b (fun σ => K₁ (.cons d x σ)) (fun σ => K₂ (.cons d x σ)) rest]
    rw [sgnMul_add, ab_add_add_add_comm]

lemma sumInner_zero_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (γ : Chain Hom W X),
      sumInner (G := G) b (fun _ => G.zero) γ = G.zero
  | _, .one _ _ => rfl
  | _, .cons _ _ rest => by
    simp only [sumInner]
    rw [sumPrefix_zero_K, sumInner_zero_K b rest, sgnMul_zero_val, G.zero_add]

lemma sumInner_neg_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj} (K : Chain Hom W X → G.Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => G.neg (K σ)) γ = G.neg (sumInner b K γ)
  | _, _, .one _ _ => rfl
  | _, K, .cons d x rest => by
    simp only [sumInner]
    rw [sumPrefix_neg_K, sumInner_neg_K b (fun σ => K (.cons d x σ)) rest, sgnMul_neg, ab_neg_add]

lemma sumInner_sgnMul_K {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) (m : Int) :
    ∀ {W : Obj} (K : Chain Hom W X → G.Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => sgnMul m G (K σ)) γ = sgnMul m G (sumInner b K γ)
  | _, _, .one _ _ => rfl
  | _, K, .cons d x rest => by
    simp only [sumInner]
    rw [sumPrefix_sgnMul_K, sumInner_sgnMul_K b m (fun σ => K (.cons d x σ)) rest]
    rw [sgnMul_add, sgnMul_sgnMul, sgnMul_sgnMul, show d + m = m + d from by ring]

lemma sumPrefix_multiAdd_nil {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K)
    (dAcc : Int) {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier)
    (hb : ∀ {B : Obj}, IsMultiAddAt (G := Hom W₀ B) (bLeft (B := B))) :
    (∀ {B : Obj} (d : Int) (x y : (Hom W B).Carrier) (post : OptChain Hom B X),
      sumPrefix dAcc K bLeft (prependOpt (.nil W) (appendOpt (.one d ((Hom W B).add x y)) post)) =
        G.add (sumPrefix dAcc K bLeft (prependOpt (.nil W) (appendOpt (.one d x) post)))
              (sumPrefix dAcc K bLeft (prependOpt (.nil W) (appendOpt (.one d y) post)))) ∧
    (∀ {B : Obj} (d : Int) (post : OptChain Hom B X),
      sumPrefix dAcc K bLeft (prependOpt (.nil W) (appendOpt (.one d (Hom W B).zero) post)) = G.zero) := by
  constructor
  · intro B d x y post
    cases post with
    | nil =>
      simp only [prependOpt, appendOpt, sumPrefix]
      rw [isMultiAddAt_one_add (hb (B := X)) d x y, isMultiAddAt_one_add hK]
    | some rest =>
      simp only [prependOpt, appendOpt, chainAppend, sumPrefix]
      rw [isMultiAddAt_one_add (hb (B := B)) d x y, isMultiAddAt_cons_head_add hK]
      have hsum : sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d ((Hom W B).add x y) σ)) rest =
          G.add (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ)) rest)
                (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d y σ)) rest) := by
        rw [← sumPrefix_add_bLeft (dAcc + d) K hK]
        congr 1
        funext C σ
        exact isMultiAddAt_cons_head_add (hb (B := C)) d x y σ
      rw [hsum, ab_add_add_add_comm]
  · intro B d post
    cases post with
    | nil =>
      simp only [prependOpt, appendOpt, sumPrefix]
      rw [isMultiAddAt_one_zero (hb (B := X)) d, isMultiAddAt_one_zero hK]
    | some rest =>
      simp only [prependOpt, appendOpt, chainAppend, sumPrefix]
      rw [isMultiAddAt_one_zero (hb (B := B)) d, isMultiAddAt_cons_head_zero hK]
      have htail : sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d (Hom W B).zero σ)) rest = G.zero := by
        have : (fun {C : Obj} (σ : Chain Hom B C) => bLeft (.cons d (Hom W B).zero σ)) =
            (fun {C : Obj} _ => (Hom W₀ C).zero) := by
          funext C σ
          exact isMultiAddAt_cons_head_zero (hb (B := C)) d σ
        rw [this, sumPrefix_zero_bLeft (dAcc + d) K hK]
      rw [htail, G.zero_add]

lemma sumPrefix_multiAdd_some {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    ∀ {W A : Obj} (preγ : Chain Hom W A) (dAcc : Int)
      (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier)
      (hb : ∀ {B : Obj}, IsMultiAddAt (G := Hom W₀ B) (bLeft (B := B)))
      {B : Obj},
      (∀ (d : Int) (x y : (Hom A B).Carrier) (post : OptChain Hom B X),
        sumPrefix dAcc K bLeft (prependOpt (.some preγ) (appendOpt (.one d ((Hom A B).add x y)) post)) =
          G.add (sumPrefix dAcc K bLeft (prependOpt (.some preγ) (appendOpt (.one d x) post)))
                (sumPrefix dAcc K bLeft (prependOpt (.some preγ) (appendOpt (.one d y) post)))) ∧
      (∀ (d : Int) (post : OptChain Hom B X),
        sumPrefix dAcc K bLeft (prependOpt (.some preγ) (appendOpt (.one d (Hom A B).zero) post)) = G.zero)
  | _, A, .one d₀ x₀, dAcc, bLeft, hb, B => by
    constructor
    · intro d x y post
      simp only [prependOpt, chainAppend, sumPrefix]
      have hhead : K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) (appendOpt (.one d ((Hom A B).add x y)) post)) =
          G.add (K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) (appendOpt (.one d x) post)))
                (K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) (appendOpt (.one d y) post))) := by
        simpa only [prependOpt, chainAppend] using
          hK.1 (.some (.one (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)))) d x y post
      have hb' : ∀ {C : Obj}, IsMultiAddAt (G := Hom W₀ C) (fun σ => bLeft (.cons d₀ x₀ σ)) :=
        fun {C} => isMultiAddAt_cons_right (hb (B := C)) d₀ x₀
      have htail := (sumPrefix_multiAdd_nil K hK (dAcc + d₀) (fun σ => bLeft (.cons d₀ x₀ σ)) hb').1 d x y post
      simp only [prependOpt] at htail
      rw [hhead, htail, ab_add_add_add_comm]
    · intro d post
      simp only [prependOpt, chainAppend, sumPrefix]
      have hhead : K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) (appendOpt (.one d (Hom A B).zero) post)) = G.zero := by
        simpa only [prependOpt, chainAppend] using
          hK.2 (.some (.one (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)))) d post
      have hb' : ∀ {C : Obj}, IsMultiAddAt (G := Hom W₀ C) (fun σ => bLeft (.cons d₀ x₀ σ)) :=
        fun {C} => isMultiAddAt_cons_right (hb (B := C)) d₀ x₀
      have htail := (sumPrefix_multiAdd_nil K hK (dAcc + d₀) (fun σ => bLeft (.cons d₀ x₀ σ)) hb').2 d post
      simp only [prependOpt] at htail
      rw [hhead, htail, G.zero_add]
  | _, A, .cons d₀ x₀ rest₀, dAcc, bLeft, hb, B => by
    constructor
    · intro d x y post
      simp only [prependOpt, chainAppend, sumPrefix]
      have hhead : K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀))
            (chainAppend rest₀ (appendOpt (.one d ((Hom A B).add x y)) post))) =
          G.add
            (K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) (chainAppend rest₀ (appendOpt (.one d x) post))))
            (K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) (chainAppend rest₀ (appendOpt (.one d y) post)))) := by
        simpa only [prependOpt, chainAppend] using
          hK.1 (.some (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) rest₀)) d x y post
      have hb' : ∀ {C : Obj}, IsMultiAddAt (G := Hom W₀ C) (fun σ => bLeft (.cons d₀ x₀ σ)) :=
        fun {C} => isMultiAddAt_cons_right (hb (B := C)) d₀ x₀
      have htail := (sumPrefix_multiAdd_some K hK rest₀ (dAcc + d₀) (fun σ => bLeft (.cons d₀ x₀ σ)) hb').1 d x y post
      simp only [prependOpt] at htail
      rw [hhead, htail, ab_add_add_add_comm]
    · intro d post
      simp only [prependOpt, chainAppend, sumPrefix]
      have hhead : K (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀))
            (chainAppend rest₀ (appendOpt (.one d (Hom A B).zero) post))) = G.zero := by
        simpa only [prependOpt, chainAppend] using
          hK.2 (.some (.cons (dAcc + d₀ + 1) (bLeft (.one d₀ x₀)) rest₀)) d post
      have hb' : ∀ {C : Obj}, IsMultiAddAt (G := Hom W₀ C) (fun σ => bLeft (.cons d₀ x₀ σ)) :=
        fun {C} => isMultiAddAt_cons_right (hb (B := C)) d₀ x₀
      have htail := (sumPrefix_multiAdd_some K hK rest₀ (dAcc + d₀) (fun σ => bLeft (.cons d₀ x₀ σ)) hb').2 d post
      simp only [prependOpt] at htail
      rw [hhead, htail, G.zero_add]

lemma sumPrefix_multiAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    ∀ (dAcc : Int) {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier)
      (hb : ∀ {B : Obj}, IsMultiAddAt (G := Hom W₀ B) (bLeft (B := B))),
      IsMultiAddAt (G := G) (sumPrefix dAcc K bLeft) := by
  intro dAcc W bLeft hb
  constructor
  · intro A B pre d x y post
    cases pre with
    | nil => exact (sumPrefix_multiAdd_nil K hK dAcc bLeft hb).1 d x y post
    | some p => exact (sumPrefix_multiAdd_some K hK p dAcc bLeft hb).1 d x y post
  · intro A B pre d post
    cases pre with
    | nil => exact (sumPrefix_multiAdd_nil K hK dAcc bLeft hb).2 d post
    | some p => exact (sumPrefix_multiAdd_some K hK p dAcc bLeft hb).2 d post

lemma sumInner_multiAdd_nil {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (hb : ∀ {B : Obj}, IsMultiAdd (G := fun W => Hom W B) (fun {W} γ => b (A := W) (B := B) γ))
    {W : Obj} (K : Chain Hom W X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    (∀ {B : Obj} (d : Int) (x y : (Hom W B).Carrier) (post : OptChain Hom B X),
      sumInner b K (prependOpt (.nil W) (appendOpt (.one d ((Hom W B).add x y)) post)) =
        G.add (sumInner b K (prependOpt (.nil W) (appendOpt (.one d x) post)))
              (sumInner b K (prependOpt (.nil W) (appendOpt (.one d y) post)))) ∧
    (∀ {B : Obj} (d : Int) (post : OptChain Hom B X),
      sumInner b K (prependOpt (.nil W) (appendOpt (.one d (Hom W B).zero) post)) = G.zero) := by
  constructor
  · intro B d x y post
    cases post with
    | nil =>
      simp only [prependOpt, appendOpt, sumInner]
      rw [isMultiAddAt_one_add (isMultiAdd_at (hb (B := X))) d x y, isMultiAddAt_one_add hK]
    | some rest =>
      simp only [prependOpt, appendOpt, chainAppend, sumInner]
      have hp := (sumPrefix_multiAdd K hK 0 b (fun {B'} => isMultiAdd_at (hb (B := B')))).1 (.nil _) d x y (.some rest)
      simp only [prependOpt, appendOpt, chainAppend] at hp
      have hi : sumInner b (fun σ => K (.cons d ((Hom W B).add x y) σ)) rest =
          G.add (sumInner b (fun σ => K (.cons d x σ)) rest)
                (sumInner b (fun σ => K (.cons d y σ)) rest) := by
        rw [← sumInner_add_K]
        congr 1
        funext σ
        exact isMultiAddAt_cons_head_add hK d x y σ
      rw [hp, hi, sgnMul_add, ab_add_add_add_comm]
  · intro B d post
    cases post with
    | nil =>
      simp only [prependOpt, appendOpt, sumInner]
      rw [isMultiAddAt_one_zero (isMultiAdd_at (hb (B := X))) d, isMultiAddAt_one_zero hK]
    | some rest =>
      simp only [prependOpt, appendOpt, chainAppend, sumInner]
      have hp := (sumPrefix_multiAdd K hK 0 b (fun {B'} => isMultiAdd_at (hb (B := B')))).2 (.nil _) d (.some rest)
      simp only [prependOpt, appendOpt, chainAppend] at hp
      have hi : sumInner b (fun σ => K (.cons d (Hom W B).zero σ)) rest = G.zero := by
        have : (fun (σ : Chain Hom B X) => K (.cons d (Hom W B).zero σ)) = (fun _ => G.zero) := by
          funext σ
          exact isMultiAddAt_cons_head_zero hK d σ
        rw [this, sumInner_zero_K]
      rw [hp, hi, sgnMul_zero_val, G.zero_add]

lemma sumInner_multiAdd_some {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (hb : ∀ {B : Obj}, IsMultiAdd (G := fun W => Hom W B) (fun {W} γ => b (A := W) (B := B) γ)) :
    ∀ {W A : Obj} (preγ : Chain Hom W A)
      (K : Chain Hom W X → G.Carrier) (hK : IsMultiAddAt (G := G) K) {B : Obj},
      (∀ (d : Int) (x y : (Hom A B).Carrier) (post : OptChain Hom B X),
        sumInner b K (prependOpt (.some preγ) (appendOpt (.one d ((Hom A B).add x y)) post)) =
          G.add (sumInner b K (prependOpt (.some preγ) (appendOpt (.one d x) post)))
                (sumInner b K (prependOpt (.some preγ) (appendOpt (.one d y) post)))) ∧
      (∀ (d : Int) (post : OptChain Hom B X),
        sumInner b K (prependOpt (.some preγ) (appendOpt (.one d (Hom A B).zero) post)) = G.zero)
  | _, _, .one d₀ x₀, K, hK, _ => by
    constructor
    · intro d x y post
      simp only [prependOpt, chainAppend, sumInner]
      have hp := (sumPrefix_multiAdd K hK 0 b (fun {B'} => isMultiAdd_at (hb (B := B')))).1 (.some (.one d₀ x₀)) d x y post
      simp only [prependOpt, chainAppend] at hp
      have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hK d₀ x₀
      have hi := (sumInner_multiAdd_nil b hb (fun σ => K (.cons d₀ x₀ σ)) hK').1 d x y post
      simp only [prependOpt] at hi
      rw [hp, hi, sgnMul_add, ab_add_add_add_comm]
    · intro d post
      simp only [prependOpt, chainAppend, sumInner]
      have hp := (sumPrefix_multiAdd K hK 0 b (fun {B'} => isMultiAdd_at (hb (B := B')))).2 (.some (.one d₀ x₀)) d post
      simp only [prependOpt, chainAppend] at hp
      have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hK d₀ x₀
      have hi := (sumInner_multiAdd_nil b hb (fun σ => K (.cons d₀ x₀ σ)) hK').2 d post
      simp only [prependOpt] at hi
      rw [hp, hi, sgnMul_zero_val, G.zero_add]
  | _, _, .cons d₀ x₀ rest₀, K, hK, _ => by
    constructor
    · intro d x y post
      simp only [prependOpt, chainAppend, sumInner]
      have hp := (sumPrefix_multiAdd K hK 0 b (fun {B'} => isMultiAdd_at (hb (B := B')))).1 (.some (.cons d₀ x₀ rest₀)) d x y post
      simp only [prependOpt, chainAppend] at hp
      have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hK d₀ x₀
      have hi := (sumInner_multiAdd_some b hb rest₀ (fun σ => K (.cons d₀ x₀ σ)) hK').1 d x y post
      simp only [prependOpt] at hi
      rw [hp, hi, sgnMul_add, ab_add_add_add_comm]
    · intro d post
      simp only [prependOpt, chainAppend, sumInner]
      have hp := (sumPrefix_multiAdd K hK 0 b (fun {B'} => isMultiAdd_at (hb (B := B')))).2 (.some (.cons d₀ x₀ rest₀)) d post
      simp only [prependOpt, chainAppend] at hp
      have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hK d₀ x₀
      have hi := (sumInner_multiAdd_some b hb rest₀ (fun σ => K (.cons d₀ x₀ σ)) hK').2 d post
      simp only [prependOpt] at hi
      rw [hp, hi, sgnMul_zero_val, G.zero_add]

lemma sumInner_multiAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : Obj → AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (hb : ∀ {B : Obj}, IsMultiAdd (G := fun W => Hom W B) (fun {W} γ => b (A := W) (B := B) γ))
    (K : ∀ {W : Obj}, Chain Hom W X → (G W).Carrier)
    (hK : IsMultiAdd (G := G) K) :
    IsMultiAdd (G := G) (fun {_W} γ => sumInner b K γ) := by
  constructor
  · intro W A B pre d x y post
    cases pre with
    | nil => exact (sumInner_multiAdd_nil b hb K (isMultiAdd_at hK)).1 d x y post
    | some p => exact (sumInner_multiAdd_some b hb p K (isMultiAdd_at hK)).1 d x y post
  · intro W A B pre d post
    cases pre with
    | nil => exact (sumInner_multiAdd_nil b hb K (isMultiAdd_at hK)).2 d post
    | some p => exact (sumInner_multiAdd_some b hb p K (isMultiAdd_at hK)).2 d post

/-! sumSuffix definition and basic properties -/

def sumSuffix {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int)
    (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj}, (Chain Hom W Y → G.Carrier) → Chain Hom W X → G.Carrier
  | _, g, .one d x => g (.one (d + k) (f (.one d x)))
  | _, g, .cons d x rest =>
    G.add
      (g (.one (d + chainDeg rest + k) (f (.cons d x rest))))
      (sgnMul (k * d) G (sumSuffix k f (fun σ => g (.cons d x σ)) rest))

lemma sumSuffix_add_g {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g₁ g₂ : Chain Hom W Y → G.Carrier) (γ : Chain Hom W X),
      sumSuffix k f (fun σ => G.add (g₁ σ) (g₂ σ)) γ =
        G.add (sumSuffix k f g₁ γ) (sumSuffix k f g₂ γ)
  | _, _, _, .one _ _ => rfl
  | _, g₁, g₂, .cons d x rest => by
    simp only [sumSuffix]
    rw [sumSuffix_add_g k f (fun σ => g₁ (.cons d x σ)) (fun σ => g₂ (.cons d x σ)) rest]
    rw [sgnMul_add, ab_add_add_add_comm]

lemma sumSuffix_zero_g {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (γ : Chain Hom W X),
      sumSuffix (G := G) k f (fun _ => G.zero) γ = G.zero
  | _, .one _ _ => rfl
  | _, .cons _ _ rest => by
    simp only [sumSuffix]
    rw [sumSuffix_zero_g k f rest, sgnMul_zero_val, G.zero_add]

lemma sumSuffix_neg_g {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (γ : Chain Hom W X),
      sumSuffix k f (fun σ => G.neg (g σ)) γ = G.neg (sumSuffix k f g γ)
  | _, _, .one _ _ => rfl
  | _, g, .cons d x rest => by
    simp only [sumSuffix]
    rw [sumSuffix_neg_g k f (fun σ => g (.cons d x σ)) rest, sgnMul_neg, ab_neg_add]

lemma sumSuffix_sgnMul_g {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k m : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (γ : Chain Hom W X),
      sumSuffix k f (fun σ => sgnMul m G (g σ)) γ = sgnMul m G (sumSuffix k f g γ)
  | _, _, .one _ _ => rfl
  | _, g, .cons d x rest => by
    simp only [sumSuffix]
    rw [sumSuffix_sgnMul_g k m f (fun σ => g (.cons d x σ)) rest]
    rw [sgnMul_add, sgnMul_sgnMul, sgnMul_sgnMul, show k * d + m = m + k * d from by ring]

lemma sumSuffix_add_f {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f₁ f₂ : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (_hg : IsMultiAddAt (G := G) g)
      (γ : Chain Hom W X),
      sumSuffix k (fun {A} σ => (Hom A Y).add (f₁ σ) (f₂ σ)) g γ =
        G.add (sumSuffix k f₁ g γ) (sumSuffix k f₂ g γ)
  | _, g, hg, .one d x => isMultiAddAt_one_add hg _ (f₁ (.one d x)) (f₂ (.one d x))
  | _, g, hg, .cons d x rest => by
    simp only [sumSuffix]
    rw [isMultiAddAt_one_add hg _ (f₁ (.cons d x rest)) (f₂ (.cons d x rest))]
    rw [sumSuffix_add_f k f₁ f₂ (fun σ => g (.cons d x σ)) (isMultiAddAt_cons_right hg d x) rest]
    rw [sgnMul_add, ab_add_add_add_comm]

lemma sumSuffix_zero_f {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (_hg : IsMultiAddAt (G := G) g)
      (γ : Chain Hom W X),
      sumSuffix k (fun {A} _ => (Hom A Y).zero) g γ = G.zero
  | _, g, hg, .one d _ => isMultiAddAt_one_zero hg _
  | _, g, hg, .cons d x rest => by
    simp only [sumSuffix]
    rw [isMultiAddAt_one_zero hg _, sumSuffix_zero_f k (fun σ => g (.cons d x σ)) (isMultiAddAt_cons_right hg d x) rest]
    rw [sgnMul_zero_val, G.zero_add]

lemma sumSuffix_neg_f {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (_hg : IsMultiAddAt (G := G) g)
      (γ : Chain Hom W X),
      sumSuffix k (fun {A} σ => (Hom A Y).neg (f σ)) g γ = G.neg (sumSuffix k f g γ)
  | _, g, hg, .one d x => isMultiAddAt_one_neg hg _ (f (.one d x))
  | _, g, hg, .cons d x rest => by
    simp only [sumSuffix]
    rw [isMultiAddAt_one_neg hg _ (f (.cons d x rest))]
    rw [sumSuffix_neg_f k f (fun σ => g (.cons d x σ)) (isMultiAddAt_cons_right hg d x) rest]
    rw [sgnMul_neg, ab_neg_add]

lemma sumSuffix_sgnMul_f {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k m : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (_hg : IsMultiAddAt (G := G) g)
      (γ : Chain Hom W X),
      sumSuffix k (fun {A} σ => sgnMul m (Hom A Y) (f σ)) g γ = sgnMul m G (sumSuffix k f g γ)
  | _, g, hg, .one d x => isMultiAddAt_one_sgnMul hg m _ (f (.one d x))
  | _, g, hg, .cons d x rest => by
    simp only [sumSuffix]
    rw [isMultiAddAt_one_sgnMul hg m _ (f (.cons d x rest))]
    rw [sumSuffix_sgnMul_f k m f (fun σ => g (.cons d x σ)) (isMultiAddAt_cons_right hg d x) rest]
    rw [sgnMul_add, sgnMul_sgnMul, sgnMul_sgnMul, show k * d + m = m + k * d from by ring]

lemma sumSuffix_multiAdd_nil {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) (hf : IsMultiAdd f)
    {W : Obj} (g : Chain Hom W Y → G.Carrier) (hg : IsMultiAddAt (G := G) g) :
    (∀ {B : Obj} (d : Int) (x y : (Hom W B).Carrier) (post : OptChain Hom B X),
      sumSuffix k f g (prependOpt (.nil W) (appendOpt (.one d ((Hom W B).add x y)) post)) =
        G.add (sumSuffix k f g (prependOpt (.nil W) (appendOpt (.one d x) post)))
              (sumSuffix k f g (prependOpt (.nil W) (appendOpt (.one d y) post)))) ∧
    (∀ {B : Obj} (d : Int) (post : OptChain Hom B X),
      sumSuffix k f g (prependOpt (.nil W) (appendOpt (.one d (Hom W B).zero) post)) = G.zero) := by
  constructor
  · intro B d x y post
    cases post with
    | nil =>
      simp only [prependOpt, appendOpt, sumSuffix]
      rw [isMultiAddAt_one_add (isMultiAdd_at hf) d x y, isMultiAddAt_one_add hg]
    | some rest =>
      simp only [prependOpt, appendOpt, chainAppend, sumSuffix]
      rw [isMultiAddAt_cons_head_add (isMultiAdd_at hf) d x y rest, isMultiAddAt_one_add hg]
      have htail : sumSuffix k f (fun σ => g (.cons d ((Hom W B).add x y) σ)) rest =
          G.add (sumSuffix k f (fun σ => g (.cons d x σ)) rest)
                (sumSuffix k f (fun σ => g (.cons d y σ)) rest) := by
        rw [← sumSuffix_add_g]
        congr 1
        funext σ
        exact isMultiAddAt_cons_head_add hg d x y σ
      rw [htail, sgnMul_add, ab_add_add_add_comm]
  · intro B d post
    cases post with
    | nil =>
      simp only [prependOpt, appendOpt, sumSuffix]
      rw [isMultiAddAt_one_zero (isMultiAdd_at hf) d, isMultiAddAt_one_zero hg]
    | some rest =>
      simp only [prependOpt, appendOpt, chainAppend, sumSuffix]
      rw [isMultiAddAt_cons_head_zero (isMultiAdd_at hf) d rest, isMultiAddAt_one_zero hg]
      have htail : sumSuffix k f (fun σ => g (.cons d (Hom W B).zero σ)) rest = G.zero := by
        have : (fun σ : Chain Hom B Y => g (.cons d (Hom W B).zero σ)) = (fun _ => G.zero) := by
          funext σ
          exact isMultiAddAt_cons_head_zero hg d σ
        rw [this, sumSuffix_zero_g]
      rw [htail, sgnMul_zero_val, G.zero_add]

lemma sumSuffix_multiAdd_some {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) (hf : IsMultiAdd f) :
    ∀ {W A : Obj} (preγ : Chain Hom W A)
      (g : Chain Hom W Y → G.Carrier) (hg : IsMultiAddAt (G := G) g) {B : Obj},
      (∀ (d : Int) (x y : (Hom A B).Carrier) (post : OptChain Hom B X),
        sumSuffix k f g (prependOpt (.some preγ) (appendOpt (.one d ((Hom A B).add x y)) post)) =
          G.add (sumSuffix k f g (prependOpt (.some preγ) (appendOpt (.one d x) post)))
                (sumSuffix k f g (prependOpt (.some preγ) (appendOpt (.one d y) post)))) ∧
      (∀ (d : Int) (post : OptChain Hom B X),
        sumSuffix k f g (prependOpt (.some preγ) (appendOpt (.one d (Hom A B).zero) post)) = G.zero)
  | _, _, .one d₀ x₀, g, hg, _ => by
    constructor
    · intro d x y post
      simp only [prependOpt, chainAppend, sumSuffix]
      have hd₁ : d₀ + chainDeg (appendOpt (.one d ((Hom _ _).add x y)) post) + k =
          d₀ + chainDeg (appendOpt (.one d x) post) + k := by
        simp only [chainDeg_appendOpt, chainDeg]
      have hd₂ : d₀ + chainDeg (appendOpt (.one d ((Hom _ _).add x y)) post) + k =
          d₀ + chainDeg (appendOpt (.one d y) post) + k := by
        simp only [chainDeg_appendOpt, chainDeg]
      have hfadd := hf.1 (.some (.one d₀ x₀)) d x y post
      simp only [prependOpt, chainAppend] at hfadd
      rw [hfadd]
      have hhead : g (.one (d₀ + chainDeg (appendOpt (.one d ((Hom _ _).add x y)) post) + k)
            ((Hom _ Y).add (f (.cons d₀ x₀ (appendOpt (.one d x) post)))
                           (f (.cons d₀ x₀ (appendOpt (.one d y) post))))) =
          G.add
            (g (.one (d₀ + chainDeg (appendOpt (.one d x) post) + k)
              (f (.cons d₀ x₀ (appendOpt (.one d x) post)))))
            (g (.one (d₀ + chainDeg (appendOpt (.one d y) post) + k)
              (f (.cons d₀ x₀ (appendOpt (.one d y) post))))) := by
        rw [hd₁]
        have hdxy : d₀ + chainDeg (appendOpt (.one d x) post) + k =
            d₀ + chainDeg (appendOpt (.one d y) post) + k := by
          simp only [chainDeg_appendOpt, chainDeg]
        rw [← hdxy]
        exact isMultiAddAt_one_add hg _ _ _
      have hg' : IsMultiAddAt (G := G) (fun σ => g (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hg d₀ x₀
      have htail := (sumSuffix_multiAdd_nil k f hf (fun σ => g (.cons d₀ x₀ σ)) hg').1 d x y post
      simp only [prependOpt] at htail
      rw [hhead, htail, sgnMul_add, ab_add_add_add_comm]
    · intro d post
      simp only [prependOpt, chainAppend, sumSuffix]
      have hfzero := hf.2 (.some (.one d₀ x₀)) d post
      simp only [prependOpt, chainAppend] at hfzero
      rw [hfzero, isMultiAddAt_one_zero hg]
      have hg' : IsMultiAddAt (G := G) (fun σ => g (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hg d₀ x₀
      have htail := (sumSuffix_multiAdd_nil k f hf (fun σ => g (.cons d₀ x₀ σ)) hg').2 d post
      simp only [prependOpt] at htail
      rw [htail, sgnMul_zero_val, G.zero_add]
  | _, _, .cons d₀ x₀ rest₀, g, hg, _ => by
    constructor
    · intro d x y post
      simp only [prependOpt, chainAppend, sumSuffix]
      have hd₁ : d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d ((Hom _ _).add x y)) post)) + k =
          d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d x) post)) + k := by
        simp only [chainDeg_append, chainDeg_appendOpt, chainDeg]
      have hd₂ : d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d ((Hom _ _).add x y)) post)) + k =
          d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d y) post)) + k := by
        simp only [chainDeg_append, chainDeg_appendOpt, chainDeg]
      have hfadd := hf.1 (.some (.cons d₀ x₀ rest₀)) d x y post
      simp only [prependOpt, chainAppend] at hfadd
      rw [hfadd]
      have hhead : g (.one (d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d ((Hom _ _).add x y)) post)) + k)
            ((Hom _ Y).add (f (.cons d₀ x₀ (chainAppend rest₀ (appendOpt (.one d x) post))))
                           (f (.cons d₀ x₀ (chainAppend rest₀ (appendOpt (.one d y) post)))))) =
          G.add
            (g (.one (d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d x) post)) + k)
              (f (.cons d₀ x₀ (chainAppend rest₀ (appendOpt (.one d x) post))))))
            (g (.one (d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d y) post)) + k)
              (f (.cons d₀ x₀ (chainAppend rest₀ (appendOpt (.one d y) post)))))) := by
        rw [hd₁]
        have hdxy : d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d x) post)) + k =
            d₀ + chainDeg (chainAppend rest₀ (appendOpt (.one d y) post)) + k := by
          simp only [chainDeg_append, chainDeg_appendOpt, chainDeg]
        rw [← hdxy]
        exact isMultiAddAt_one_add hg _ _ _
      have hg' : IsMultiAddAt (G := G) (fun σ => g (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hg d₀ x₀
      have htail := (sumSuffix_multiAdd_some k f hf rest₀ (fun σ => g (.cons d₀ x₀ σ)) hg').1 d x y post
      simp only [prependOpt] at htail
      rw [hhead, htail, sgnMul_add, ab_add_add_add_comm]
    · intro d post
      simp only [prependOpt, chainAppend, sumSuffix]
      have hfzero := hf.2 (.some (.cons d₀ x₀ rest₀)) d post
      simp only [prependOpt, chainAppend] at hfzero
      rw [hfzero, isMultiAddAt_one_zero hg]
      have hg' : IsMultiAddAt (G := G) (fun σ => g (.cons d₀ x₀ σ)) :=
        isMultiAddAt_cons_right hg d₀ x₀
      have htail := (sumSuffix_multiAdd_some k f hf rest₀ (fun σ => g (.cons d₀ x₀ σ)) hg').2 d post
      simp only [prependOpt] at htail
      rw [htail, sgnMul_zero_val, G.zero_add]

lemma sumSuffix_multiAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : Obj → AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) (hf : IsMultiAdd f)
    (g : ∀ {W : Obj}, Chain Hom W Y → (G W).Carrier) (hg : IsMultiAdd (G := G) g) :
    IsMultiAdd (G := G) (fun {_W} γ => sumSuffix k f g γ) := by
  constructor
  · intro W A B pre d x y post
    cases pre with
    | nil => exact (sumSuffix_multiAdd_nil k f hf g (isMultiAdd_at hg)).1 d x y post
    | some p => exact (sumSuffix_multiAdd_some k f hf p g (isMultiAdd_at hg)).1 d x y post
  · intro W A B pre d post
    cases pre with
    | nil => exact (sumSuffix_multiAdd_nil k f hf g (isMultiAdd_at hg)).2 d post
    | some p => exact (sumSuffix_multiAdd_some k f hf p g (isMultiAdd_at hg)).2 d post

lemma sumSuffix_comp_one {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Y Z : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier)
    (g : Chain Hom W₀ Z → G.Carrier) (hg : IsMultiAddAt (G := G) g) :
    ∀ (c : Int) {W : Obj} (hFn : Chain Hom W Y → (Hom W₀ Z).Carrier) (γ : Chain Hom W X),
      sumSuffix k f (fun σ => g (.one (c + chainDeg σ) (hFn σ))) γ =
        g (.one (c + chainDeg γ + k) (sumSuffix k f hFn γ))
  | c, _, hFn, .one d x => by
    simp only [sumSuffix, chainDeg]
    congr 2
    ring
  | c, _, hFn, .cons d x rest => by
    simp only [sumSuffix, chainDeg]
    have h1 : c + (d + chainDeg rest + k) = c + (d + chainDeg rest) + k := by ring
    have ih := sumSuffix_comp_one k f g hg (c + d) (fun σ => hFn (.cons d x σ)) rest
    have h2 : ∀ {A : Obj} (σ : Chain Hom A Y), c + (d + chainDeg σ) = c + d + chainDeg σ := by
      intro _ σ; ring
    simp_rw [h2]
    rw [ih]
    have hdeg : c + d + chainDeg rest + k = c + (d + chainDeg rest) + k := by ring
    rw [h1, hdeg, ← isMultiAddAt_one_sgnMul hg, ← isMultiAddAt_one_add hg]

lemma sumPrefix_comp_one {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ W₁ X Z : Obj} {G : AbGroup}
    (g : Chain Hom W₀ Z → G.Carrier) (hg : IsMultiAddAt (G := G) g)
    (c : Int) (hFn : Chain Hom W₁ X → (Hom W₀ Z).Carrier) :
    ∀ (dAcc : Int) {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₁ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => g (.one (c + chainDeg σ) (hFn σ))) bLeft γ =
        g (.one (c + dAcc + chainDeg γ + 1) (sumPrefix dAcc hFn bLeft γ))
  | dAcc, _, bLeft, .one d x => by
    simp only [sumPrefix, chainDeg]
    congr 2
    ring
  | dAcc, _, bLeft, .cons d x rest => by
    simp only [sumPrefix, chainDeg]
    rw [sumPrefix_comp_one g hg c hFn (dAcc + d) (fun σ => bLeft (.cons d x σ)) rest]
    have h1 : c + (dAcc + d + 1 + chainDeg rest) = c + dAcc + (d + chainDeg rest) + 1 := by ring
    have h3 : c + (dAcc + d) + chainDeg rest + 1 = c + dAcc + (d + chainDeg rest) + 1 := by ring
    rw [h1, h3, isMultiAddAt_one_add hg]

lemma sumInner_comp_one {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Z : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (g : Chain Hom W₀ Z → G.Carrier) (hg : IsMultiAddAt (G := G) g) :
    ∀ (c : Int) {W : Obj} (hFn : Chain Hom W X → (Hom W₀ Z).Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => g (.one (c + chainDeg σ) (hFn σ))) γ =
        g (.one (c + chainDeg γ + 1) (sumInner b hFn γ))
  | c, _, hFn, .one d x => by
    simp only [sumInner, chainDeg]
    congr 2
    ring
  | c, _, hFn, .cons d x rest => by
    simp only [sumInner, chainDeg]
    rw [sumPrefix_comp_one g hg c hFn 0 b (.cons d x rest)]
    have hfn : (fun σ => g (.one (c + (d + chainDeg σ)) (hFn (.cons d x σ)))) =
        (fun σ => g (.one (c + d + chainDeg σ) (hFn (.cons d x σ)))) := by
      funext σ; congr 2; ring
    rw [hfn, sumInner_comp_one b g hg (c + d) (fun σ => hFn (.cons d x σ)) rest]
    have h1 : c + 0 + (d + chainDeg rest) + 1 = c + (d + chainDeg rest) + 1 := by ring
    have h3 : (c + d) + chainDeg rest + 1 = c + (d + chainDeg rest) + 1 := by ring
    simp only [chainDeg]
    rw [h1, h3, ← isMultiAddAt_one_sgnMul hg, ← isMultiAddAt_one_add hg]

/-! Core bar and suffix identities -/

lemma sumPrefix_sumPrefix {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ W₁ X : Obj} {G : AbGroup}
    (d₁ : Int) (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K)
    (b₁ : ∀ {B : Obj}, Chain Hom W₁ B → (Hom W₀ B).Carrier) :
    ∀ (d₂ : Int) {W : Obj} (b₂ : ∀ {B : Obj}, Chain Hom W B → (Hom W₁ B).Carrier)
      (γ : Chain Hom W X),
      sumPrefix d₂ (sumPrefix d₁ K b₁) b₂ γ =
        sumPrefix (d₁ + d₂ + 1) K (fun σ => sumPrefix d₂ b₁ b₂ σ) γ
  | d₂, _, b₂, .one d x => by
    simp only [sumPrefix]
    congr 2
    ring
  | d₂, _, b₂, .cons d x rest => by
    have htop1 : sumPrefix d₂ (sumPrefix d₁ K b₁) b₂ (.cons d x rest) =
        G.add
          (sumPrefix d₁ K b₁ (.cons (d₂ + d + 1) (b₂ (.one d x)) rest))
          (sumPrefix (d₂ + d) (sumPrefix d₁ K b₁) (fun σ => b₂ (.cons d x σ)) rest) := rfl
    have htop1b : sumPrefix d₁ K b₁ (.cons (d₂ + d + 1) (b₂ (.one d x)) rest) =
        G.add
          (K (.cons (d₁ + (d₂ + d + 1) + 1) (b₁ (.one (d₂ + d + 1) (b₂ (.one d x)))) rest))
          (sumPrefix (d₁ + (d₂ + d + 1)) K (fun σ => b₁ (.cons (d₂ + d + 1) (b₂ (.one d x)) σ)) rest) := rfl
    have htop2 : sumPrefix (d₁ + d₂ + 1) K (fun σ => sumPrefix d₂ b₁ b₂ σ) (.cons d x rest) =
        G.add
          (K (.cons ((d₁ + d₂ + 1) + d + 1) (sumPrefix d₂ b₁ b₂ (.one d x)) rest))
          (sumPrefix ((d₁ + d₂ + 1) + d) K (fun σ => sumPrefix d₂ b₁ b₂ (.cons d x σ)) rest) := rfl
    have htop2b : (fun {B : Obj} (σ : Chain Hom _ B) => sumPrefix d₂ b₁ b₂ (.cons d x σ)) =
        (fun {B : Obj} (σ : Chain Hom _ B) =>
          (Hom W₀ B).add (b₁ (.cons (d₂ + d + 1) (b₂ (.one d x)) σ))
            (sumPrefix (d₂ + d) b₁ (fun τ => b₂ (.cons d x τ)) σ)) := by
      funext B σ; rfl
    rw [htop1, htop1b, htop2, htop2b]
    have h1 : d₁ + (d₂ + d + 1) + 1 = (d₁ + d₂ + 1) + d + 1 := by ring
    have h2 : d₁ + (d₂ + d + 1) = (d₁ + d₂ + 1) + d := by ring
    have h3 : d₁ + (d₂ + d) + 1 = (d₁ + d₂ + 1) + d := by ring
    have ih := sumPrefix_sumPrefix d₁ K hK b₁ (d₂ + d) (fun σ => b₂ (.cons d x σ)) rest
    rw [ih, h1, h2, h3, G.add_assoc, ← sumPrefix_add_bLeft ((d₁ + d₂ + 1) + d) K hK]
    simp only [sumPrefix]

lemma sumPrefix_sumInner {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (K : Chain Hom W₀ X → G.Carrier) (hK : IsMultiAddAt (G := G) K) :
    ∀ (dAcc : Int) {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier)
      (γ : Chain Hom W X),
      G.add
        (sumPrefix dAcc (sumInner b K) bLeft γ)
        (sgnMul dAcc G (sumInner b (sumPrefix dAcc K bLeft) γ)) =
      sumPrefix (dAcc + 1) K (fun {B} σ => (Hom W₀ B).add (sumPrefix dAcc b bLeft σ) (sgnMul dAcc (Hom W₀ B) (sumInner b (bLeft (B := B)) σ))) γ
  | dAcc, _, bLeft, .one d x => by
    simp only [sumPrefix, sumInner]
    rw [show dAcc + d + 1 + 1 = dAcc + 1 + d + 1 from by ring,
        show dAcc + (d + 1) + 1 = dAcc + 1 + d + 1 from by ring,
        ← isMultiAddAt_one_sgnMul hK, ← isMultiAddAt_one_add hK]
  | dAcc, _, bLeft, .cons d x rest => by
    have htop1 : sumPrefix dAcc (sumInner b K) bLeft (.cons d x rest) =
        G.add
          (sumInner b K (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))
          (sumPrefix (dAcc + d) (sumInner b K) (fun σ => bLeft (.cons d x σ)) rest) := rfl
    have htop1b : sumInner b K (.cons (dAcc + d + 1) (bLeft (.one d x)) rest) =
        G.add
          (sumPrefix 0 K b (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))
          (sgnMul (dAcc + d + 1) G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)) := rfl
    have htop2 : sumInner b (sumPrefix dAcc K bLeft) (.cons d x rest) =
        G.add
          (sumPrefix 0 (sumPrefix dAcc K bLeft) b (.cons d x rest))
          (sgnMul d G (sumInner b (fun σ => sumPrefix dAcc K bLeft (.cons d x σ)) rest)) := rfl
    have htop3 : sumPrefix (dAcc + 1) K (fun {B} σ => (Hom W₀ B).add (sumPrefix dAcc b bLeft σ) (sgnMul dAcc (Hom W₀ B) (sumInner b (bLeft (B := B)) σ))) (.cons d x rest) =
        G.add
          (K (.cons ((dAcc + 1) + d + 1)
            ((Hom W₀ _).add (b (.one (dAcc + d + 1) (bLeft (.one d x))))
              (sgnMul dAcc (Hom W₀ _) (bLeft (.one (d + 1) (b (.one d x)))))) rest))
          (sumPrefix ((dAcc + 1) + d) K
            (fun {B} σ => (Hom W₀ B).add (sumPrefix dAcc b bLeft (.cons d x σ))
                            (sgnMul dAcc (Hom W₀ B) (sumInner b (bLeft (B := B)) (.cons d x σ)))) rest) := rfl
    rw [htop1, htop1b, htop2, htop3]
    have ih := sumPrefix_sumInner b K hK (dAcc + d) (fun σ => bLeft (.cons d x σ)) rest
    have hpre1 : sumPrefix 0 K b (.cons (dAcc + d + 1) (bLeft (.one d x)) rest) =
        G.add
          (K (.cons (0 + (dAcc + d + 1) + 1) (b (.one (dAcc + d + 1) (bLeft (.one d x)))) rest))
          (sumPrefix (0 + (dAcc + d + 1)) K (fun σ => b (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest) := rfl
    have hpre2 : sumPrefix 0 (sumPrefix dAcc K bLeft) b (.cons d x rest) =
        G.add
          (G.add
            (K (.cons (dAcc + (0 + d + 1) + 1) (bLeft (.one (0 + d + 1) (b (.one d x)))) rest))
            (sumPrefix (dAcc + (0 + d + 1)) K (fun σ => bLeft (.cons (0 + d + 1) (b (.one d x)) σ)) rest))
          (sumPrefix (dAcc + d + 1) K (fun σ => sumPrefix (0 + d) bLeft (fun τ => b (.cons d x τ)) σ) rest) := by
      simp only [sumPrefix]
      rw [sumPrefix_sumPrefix dAcc K hK bLeft (0 + d) (fun σ => b (.cons d x σ)) rest]
      rw [show dAcc + (0 + d) + 1 = dAcc + d + 1 from by ring]
    have hs5 : sgnMul d G (sumInner b (fun σ => sumPrefix dAcc K bLeft (.cons d x σ)) rest) =
        G.add
          (sgnMul d G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))
          (sgnMul d G (sumInner b (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ))) rest)) := by
      have hfn : (fun (σ : Chain Hom _ X) => sumPrefix dAcc K bLeft (.cons d x σ)) =
          (fun σ =>
            G.add (K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ))
                  (sumPrefix (dAcc + d) K (fun τ => bLeft (.cons d x τ)) σ)) := by
        funext σ; rfl
      rw [hfn, sumInner_add_K, sgnMul_add]
    have hcancel : G.add
        (sgnMul (dAcc + d + 1) G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))
        (sgnMul dAcc G (sgnMul d G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))) =
        G.zero := by
      rw [sgnMul_sgnMul]
      exact sgnMul_cancel (by omega) G _
    have hhead :
        G.add
          (K (.cons (0 + (dAcc + d + 1) + 1) (b (.one (dAcc + d + 1) (bLeft (.one d x)))) rest))
          (sgnMul dAcc G (K (.cons (dAcc + (0 + d + 1) + 1) (bLeft (.one (0 + d + 1) (b (.one d x)))) rest))) =
        K (.cons ((dAcc + 1) + d + 1)
          ((Hom W₀ _).add (b (.one (dAcc + d + 1) (bLeft (.one d x))))
            (sgnMul dAcc (Hom W₀ _) (bLeft (.one (d + 1) (b (.one d x)))))) rest) := by
      have hd1 : (0 : Int) + (dAcc + d + 1) + 1 = (dAcc + 1) + d + 1 := by ring
      have hd2 : dAcc + ((0 : Int) + d + 1) + 1 = (dAcc + 1) + d + 1 := by ring
      have hd3 : (0 : Int) + d + 1 = d + 1 := by ring
      rw [hd1, hd2, hd3, ← isMultiAddAt_cons_head_sgnMul hK, ← isMultiAddAt_cons_head_add hK]
    have htail :
        G.add
          (G.add
            (sumPrefix (0 + (dAcc + d + 1)) K (fun σ => b (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)
            (G.add
              (sgnMul dAcc G (sumPrefix (dAcc + (0 + d + 1)) K (fun σ => bLeft (.cons (0 + d + 1) (b (.one d x)) σ)) rest))
              (sgnMul dAcc G (sumPrefix (dAcc + d + 1) K (fun σ => sumPrefix (0 + d) bLeft (fun τ => b (.cons d x τ)) σ) rest))))
          (sumPrefix (dAcc + d + 1) K (fun {B} σ => (Hom W₀ B).add (sumPrefix (dAcc + d) b (fun τ => bLeft (.cons d x τ)) σ)
            (sgnMul (dAcc + d) (Hom W₀ B) (sumInner b (fun τ => bLeft (.cons d x τ)) σ))) rest) =
        sumPrefix ((dAcc + 1) + d) K
          (fun {B} σ => (Hom W₀ B).add (sumPrefix dAcc b bLeft (.cons d x σ))
                          (sgnMul dAcc (Hom W₀ B) (sumInner b (bLeft (B := B)) (.cons d x σ)))) rest := by
      have ha1 : (0 : Int) + (dAcc + d + 1) = (dAcc + 1) + d := by ring
      have ha2 : dAcc + ((0 : Int) + d + 1) = (dAcc + 1) + d := by ring
      have ha3 : dAcc + d + 1 = (dAcc + 1) + d := by ring
      rw [ha1, ha2, ha3, ← sumPrefix_sgnMul_bLeft _ _ K hK, ← sumPrefix_sgnMul_bLeft _ _ K hK]
      rw [← sumPrefix_add_bLeft _ K hK, ← sumPrefix_add_bLeft _ K hK, ← sumPrefix_add_bLeft _ K hK]
      congr 1
      funext B σ
      simp only [sumPrefix, sumInner]
      have h0d : (0 : Int) + d = d := zero_add d
      have h0d1 : (0 : Int) + d + 1 = d + 1 := by ring
      simp only [h0d, sgnMul_add, sgnMul_sgnMul]
      simp only [ab_add_eq]
      abel
    rw [hpre1, hpre2, hs5]
    simp only [sgnMul_add]
    have hs_tail : sgnMul dAcc G (sgnMul d G (sumInner b (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ))) rest)) =
        sgnMul (dAcc + d) G (sumInner b (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ))) rest) :=
      sgnMul_sgnMul dAcc d G _
    rw [hs_tail]
    have h_re :
        G.add
          (G.add
            (G.add
              (G.add
                (K (.cons (0 + (dAcc + d + 1) + 1) (b (.one (dAcc + d + 1) (bLeft (.one d x)))) rest))
                (sumPrefix (0 + (dAcc + d + 1)) K (fun σ => b (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))
              (sgnMul (dAcc + d + 1) G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)))
            (sumPrefix (dAcc + d) (sumInner b K) (fun σ => bLeft (.cons d x σ)) rest))
          (G.add
            (G.add
              (G.add
                (sgnMul dAcc G (K (.cons (dAcc + (0 + d + 1) + 1) (bLeft (.one (0 + d + 1) (b (.one d x)))) rest)))
                (sgnMul dAcc G (sumPrefix (dAcc + (0 + d + 1)) K (fun σ => bLeft (.cons (0 + d + 1) (b (.one d x)) σ)) rest)))
              (sgnMul dAcc G (sumPrefix (dAcc + d + 1) K (fun σ => sumPrefix (0 + d) bLeft (fun τ => b (.cons d x τ)) σ) rest)))
            (G.add
              (sgnMul dAcc G (sgnMul d G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)))
              (sgnMul (dAcc + d) G (sumInner b (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ))) rest)))) =
        G.add
          (G.add
            (K (.cons (0 + (dAcc + d + 1) + 1) (b (.one (dAcc + d + 1) (bLeft (.one d x)))) rest))
            (sgnMul dAcc G (K (.cons (dAcc + (0 + d + 1) + 1) (bLeft (.one (0 + d + 1) (b (.one d x)))) rest))))
          (G.add
            (G.add
              (sgnMul (dAcc + d + 1) G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))
              (sgnMul dAcc G (sgnMul d G (sumInner b (fun σ => K (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))))
            (G.add
              (G.add
                (sumPrefix (0 + (dAcc + d + 1)) K (fun σ => b (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)
                (G.add
                  (sgnMul dAcc G (sumPrefix (dAcc + (0 + d + 1)) K (fun σ => bLeft (.cons (0 + d + 1) (b (.one d x)) σ)) rest))
                  (sgnMul dAcc G (sumPrefix (dAcc + d + 1) K (fun σ => sumPrefix (0 + d) bLeft (fun τ => b (.cons d x τ)) σ) rest))))
              (G.add
                (sumPrefix (dAcc + d) (sumInner b K) (fun σ => bLeft (.cons d x σ)) rest)
                (sgnMul (dAcc + d) G (sumInner b (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ))) rest))))) := by
      simp only [ab_add_eq]
      abel
    rw [h_re, hcancel, ih, htail, hhead]
    simp only [ab_add_eq, ab_zero_eq, zero_add]

lemma sumInner_sumInner {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (hSt : ∀ {A B : Obj} (γ : Chain Hom A B), sumInner b b γ = (Hom A B).zero) :
    ∀ {W : Obj} (K : Chain Hom W X → G.Carrier) (hK : IsMultiAddAt (G := G) K)
      (γ : Chain Hom W X), sumInner b (sumInner b K) γ = G.zero
  | _, K, hK, .one d x => by
    simp only [sumInner]
    have h0 := hSt (.one d x)
    simp only [sumInner] at h0
    rw [h0]
    exact isMultiAddAt_one_zero hK _
  | _, K, hK, .cons d x rest => by
    have htop : sumInner b (sumInner b K) (.cons d x rest) =
        G.add
          (sumPrefix 0 (sumInner b K) b (.cons d x rest))
          (sgnMul d G (sumInner b (fun σ => sumInner b K (.cons d x σ)) rest)) := rfl
    rw [htop]
    have h1 := sumPrefix_sumInner b K hK d (fun σ => b (.cons d x σ)) rest
    have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d x σ)) :=
      isMultiAddAt_cons_right hK d x
    have ih := sumInner_sumInner b hSt (fun σ => K (.cons d x σ)) hK' rest
    have hpre : sumPrefix 0 K b (.cons (d + 1) (b (.one d x)) rest) =
        G.add
          (K (.cons (0 + (d + 1) + 1) (b (.one (d + 1) (b (.one d x)))) rest))
          (sumPrefix (0 + (d + 1)) K (fun σ => b (.cons (d + 1) (b (.one d x)) σ)) rest) := rfl
    have hzero1 : K (.cons (0 + (d + 1) + 1) (b (.one (d + 1) (b (.one d x)))) rest) = G.zero := by
      have hbb : b (.one (d + 1) (b (.one d x))) = (Hom _ _).zero := hSt (.one d x)
      rw [hbb]
      exact isMultiAddAt_cons_head_zero hK _ rest
    have hs2 : sumInner b (fun σ => sumInner b K (.cons d x σ)) rest =
        G.add
          (sumInner b (fun σ => sumPrefix 0 K b (.cons d x σ)) rest)
          (sgnMul d G (sumInner b (sumInner b (fun τ => K (.cons d x τ))) rest)) := by
      have hfn : (fun σ : Chain Hom _ X => sumInner b K (.cons d x σ)) =
          (fun σ => G.add (sumPrefix 0 K b (.cons d x σ)) (sgnMul d G (sumInner b (fun τ => K (.cons d x τ)) σ))) := by
        funext σ; rfl
      rw [hfn, sumInner_add_K, sumInner_sgnMul_K]
    have hs2a : sumInner b (fun σ => sumPrefix 0 K b (.cons d x σ)) rest =
        G.add
          (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest)
          (sumInner b (sumPrefix d K (fun σ => b (.cons d x σ))) rest) := by
      have hfn : (fun σ : Chain Hom _ X => sumPrefix 0 K b (.cons d x σ)) =
          (fun σ => G.add (K (.cons (d + 1) (b (.one d x)) σ)) (sumPrefix d K (fun τ => b (.cons d x τ)) σ)) := by
        funext σ; simp only [sumPrefix, zero_add]
      rw [hfn, sumInner_add_K]
    have hcancel : G.add
        (sgnMul (d + 1) G (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest))
        (sgnMul d G (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest)) = G.zero :=
      sgnMul_cancel (by omega) G _
    have htail : G.add
        (sumPrefix (0 + (d + 1)) K (fun σ => b (.cons (d + 1) (b (.one d x)) σ)) rest)
        (sumPrefix (d + 1) K (fun {B} σ => (Hom _ B).add (sumPrefix d b (fun τ => b (.cons d x τ)) σ)
          (sgnMul d (Hom _ B) (sumInner b (fun τ => b (.cons d x τ)) σ))) rest) = G.zero := by
      have h0d : (0 : Int) + (d + 1) = d + 1 := zero_add (d + 1)
      rw [h0d, ← sumPrefix_add_bLeft (d + 1) K hK]
      have hfn : (fun {B : Obj} (σ : Chain Hom _ B) =>
            (Hom _ B).add (b (.cons (d + 1) (b (.one d x)) σ))
              ((Hom _ B).add (sumPrefix d b (fun τ => b (.cons d x τ)) σ)
                (sgnMul d (Hom _ B) (sumInner b (fun τ => b (.cons d x τ)) σ)))) =
          (fun {B : Obj} _ => (Hom _ B).zero) := by
        funext B σ
        have hst := hSt (.cons d x σ)
        simp only [sumInner, sumPrefix] at hst
        rw [← hst]
        simp only [ab_add_eq]
        abel
      rw [hfn, sumPrefix_zero_bLeft (d + 1) K hK]
    rw [show sumPrefix 0 (sumInner b K) b (.cons d x rest) =
          G.add (sumInner b K (.cons (d + 1) (b (.one d x)) rest))
                (sumPrefix d (sumInner b K) (fun σ => b (.cons d x σ)) rest) from by
          simp only [sumPrefix, zero_add]]
    rw [show sumInner b K (.cons (d + 1) (b (.one d x)) rest) =
          G.add (sumPrefix 0 K b (.cons (d + 1) (b (.one d x)) rest))
                (sgnMul (d + 1) G (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest)) from rfl]
    rw [hpre, hzero1, hs2, hs2a, ih, sgnMul_zero_val]
    have h_re :
        G.add
          (G.add
            (G.add
              (G.add G.zero (sumPrefix (0 + (d + 1)) K (fun σ => b (.cons (d + 1) (b (.one d x)) σ)) rest))
              (sgnMul (d + 1) G (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest)))
            (sumPrefix d (sumInner b K) (fun σ => b (.cons d x σ)) rest))
          (sgnMul d G (G.add
            (G.add
              (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest)
              (sumInner b (sumPrefix d K (fun σ => b (.cons d x σ))) rest))
            G.zero)) =
        G.add
          (G.add
            (sgnMul (d + 1) G (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest))
            (sgnMul d G (sumInner b (fun σ => K (.cons (d + 1) (b (.one d x)) σ)) rest)))
          (G.add
            (sumPrefix (0 + (d + 1)) K (fun σ => b (.cons (d + 1) (b (.one d x)) σ)) rest)
            (G.add
              (sumPrefix d (sumInner b K) (fun σ => b (.cons d x σ)) rest)
              (sgnMul d G (sumInner b (sumPrefix d K (fun σ => b (.cons d x σ))) rest)))) := by
      rw [sgnMul_add, sgnMul_add, sgnMul_zero_val]
      simp only [ab_add_eq, ab_zero_eq]
      abel
    rw [h_re, hcancel, h1, htail]
    exact G.zero_add G.zero

lemma sumPrefix_sumSuffix {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X Y : Obj} {G : AbGroup}
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ (dAcc : Int) {W : Obj} (g : Chain Hom W₀ Y → G.Carrier)
      (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      G.add
        (sumPrefix dAcc (sumSuffix k f g) bLeft γ)
        (sgnMul (k * (dAcc + 1)) G
          (sumSuffix k f (fun σ => g (.one (dAcc + chainDeg σ + 1) (bLeft σ))) γ)) =
      G.add
        (sumPrefix dAcc (fun σ => g (.one (chainDeg σ + k) (f σ))) bLeft γ)
        (sgnMul (k * (dAcc + 1)) G (sumSuffix k f (sumPrefix dAcc g bLeft) γ))
  | dAcc, _, g, bLeft, .one d x => by
    simp only [sumPrefix, sumSuffix, chainDeg]
  | dAcc, _, g, bLeft, .cons d x rest => by
    have htop1 : sumPrefix dAcc (sumSuffix k f g) bLeft (.cons d x rest) =
        G.add
          (sumSuffix k f g (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))
          (sumPrefix (dAcc + d) (sumSuffix k f g) (fun σ => bLeft (.cons d x σ)) rest) := rfl
    have htop1b : sumSuffix k f g (.cons (dAcc + d + 1) (bLeft (.one d x)) rest) =
        G.add
          (g (.one (dAcc + d + 1 + chainDeg rest + k) (f (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))))
          (sgnMul (k * (dAcc + d + 1)) G (sumSuffix k f (fun σ => g (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)) := rfl
    have htop2 : sumSuffix k f (fun σ => g (.one (dAcc + chainDeg σ + 1) (bLeft σ))) (.cons d x rest) =
        G.add
          (g (.one (dAcc + (d + chainDeg rest + k) + 1) (bLeft (.one (d + chainDeg rest + k) (f (.cons d x rest))))))
          (sgnMul (k * d) G (sumSuffix k f (fun σ => g (.one (dAcc + (d + chainDeg σ) + 1) (bLeft (.cons d x σ)))) rest)) := by
      simp only [sumSuffix, chainDeg]
    have htop3 : sumPrefix dAcc (fun σ => g (.one (chainDeg σ + k) (f σ))) bLeft (.cons d x rest) =
        G.add
          (g (.one (dAcc + d + 1 + chainDeg rest + k) (f (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))))
          (sumPrefix (dAcc + d) (fun σ => g (.one (chainDeg σ + k) (f σ))) (fun σ => bLeft (.cons d x σ)) rest) := by
      simp only [sumPrefix, chainDeg]
    have htop4 : sumSuffix k f (sumPrefix dAcc g bLeft) (.cons d x rest) =
        G.add
          (sumPrefix dAcc g bLeft (.one (d + chainDeg rest + k) (f (.cons d x rest))))
          (sgnMul (k * d) G (sumSuffix k f (fun σ => sumPrefix dAcc g bLeft (.cons d x σ)) rest)) := rfl
    have htop4b : sumPrefix dAcc g bLeft (.one (d + chainDeg rest + k) (f (.cons d x rest))) =
        g (.one (dAcc + (d + chainDeg rest + k) + 1) (bLeft (.one (d + chainDeg rest + k) (f (.cons d x rest))))) := rfl
    rw [htop1, htop1b, htop2, htop3, htop4, htop4b]
    have ih := sumPrefix_sumSuffix k f (dAcc + d) g (fun σ => bLeft (.cons d x σ)) rest
    have hs1 : sumSuffix k f (fun σ => sumPrefix dAcc g bLeft (.cons d x σ)) rest =
        G.add
          (sumSuffix k f (fun σ => g (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)
          (sumSuffix k f (sumPrefix (dAcc + d) g (fun σ => bLeft (.cons d x σ))) rest) := by
      have hfn : (fun σ : Chain Hom _ Y => sumPrefix dAcc g bLeft (.cons d x σ)) =
          (fun σ => G.add (g (.cons (dAcc + d + 1) (bLeft (.one d x)) σ))
                          (sumPrefix (dAcc + d) g (fun τ => bLeft (.cons d x τ)) σ)) := by
        funext σ; rfl
      rw [hfn, sumSuffix_add_g]
    have hdeg1 : ∀ {A : Obj} (σ : Chain Hom A Y),
        dAcc + (d + chainDeg σ) + 1 = (dAcc + d) + chainDeg σ + 1 := by
      intro _ _; ring
    have heq1 : k * (dAcc + 1) + k * d = k * (dAcc + d + 1) := by ring
    have hd_head : dAcc + (d + chainDeg rest + k) + 1 = dAcc + d + 1 + chainDeg rest + k := by ring
    simp_rw [hdeg1]
    rw [hs1]
    simp only [sgnMul_add, sgnMul_sgnMul]
    rw [heq1]
    have h_re :
        G.add
          (G.add
            (G.add
              (g (.one (dAcc + d + 1 + chainDeg rest + k) (f (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))))
              (sgnMul (k * (dAcc + d + 1)) G (sumSuffix k f (fun σ => g (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest)))
            (sumPrefix (dAcc + d) (sumSuffix k f g) (fun σ => bLeft (.cons d x σ)) rest))
          (G.add
            (sgnMul (k * (dAcc + 1)) G (g (.one (dAcc + (d + chainDeg rest + k) + 1) (bLeft (.one (d + chainDeg rest + k) (f (.cons d x rest)))))))
            (sgnMul (k * (dAcc + d + 1)) G (sumSuffix k f (fun σ => g (.one (dAcc + d + chainDeg σ + 1) (bLeft (.cons d x σ)))) rest))) =
        G.add
          (G.add
            (g (.one (dAcc + d + 1 + chainDeg rest + k) (f (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))))
            (G.add
              (sgnMul (k * (dAcc + 1)) G (g (.one (dAcc + (d + chainDeg rest + k) + 1) (bLeft (.one (d + chainDeg rest + k) (f (.cons d x rest)))))))
              (sgnMul (k * (dAcc + d + 1)) G (sumSuffix k f (fun σ => g (.cons (dAcc + d + 1) (bLeft (.one d x)) σ)) rest))))
          (G.add
            (sumPrefix (dAcc + d) (sumSuffix k f g) (fun σ => bLeft (.cons d x σ)) rest)
            (sgnMul (k * (dAcc + d + 1)) G (sumSuffix k f (fun σ => g (.one (dAcc + d + chainDeg σ + 1) (bLeft (.cons d x σ)))) rest))) := by
      simp only [ab_add_eq]
      abel
    rw [h_re, ih, hd_head]
    simp only [ab_add_eq]
    abel

lemma sumInner_sumSuffix {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (k : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier) :
    ∀ {W : Obj} (g : Chain Hom W Y → G.Carrier) (hg : IsMultiAddAt (G := G) g)
      (γ : Chain Hom W X),
      G.add
        (sumInner b (sumSuffix k f g) γ)
        (sgnMul k G (sumSuffix (k + 1) (sumSuffix k f b) g γ)) =
      G.add
        (sumSuffix (k + 1) (sumInner b f) g γ)
        (sgnMul k G (sumSuffix k f (sumInner b g) γ))
  | _, g, hg, .one d x => by
    simp only [sumInner, sumSuffix]
    congr 2
    · congr 1; ring
    · congr 2; ring
  | W, g, hg, .cons d x rest => by
    have h1_top : sumInner b (sumSuffix k f g) (.cons d x rest) =
        G.add (sumPrefix 0 (sumSuffix k f g) b (.cons d x rest))
              (sgnMul d G (sumInner b (fun σ => sumSuffix k f g (.cons d x σ)) rest)) := rfl
    have h2_top : sumSuffix (k + 1) (sumSuffix k f b) g (.cons d x rest) =
        G.add (g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f b (.cons d x rest))))
              (sgnMul ((k + 1) * d) G (sumSuffix (k + 1) (sumSuffix k f b) (fun τ => g (.cons d x τ)) rest)) := rfl
    have h3_top : sumSuffix (k + 1) (sumInner b f) g (.cons d x rest) =
        G.add (g (.one (d + chainDeg rest + (k + 1)) (sumInner b f (.cons d x rest))))
              (sgnMul ((k + 1) * d) G (sumSuffix (k + 1) (sumInner b f) (fun τ => g (.cons d x τ)) rest)) := rfl
    have h4_top : sumSuffix k f (sumInner b g) (.cons d x rest) =
        G.add (sumInner b g (.one (d + chainDeg rest + k) (f (.cons d x rest))))
              (sgnMul (k * d) G (sumSuffix k f (fun σ => sumInner b g (.cons d x σ)) rest)) := rfl
    have h4_one : sumInner b g (.one (d + chainDeg rest + k) (f (.cons d x rest))) =
        g (.one (d + chainDeg rest + k + 1) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))) := rfl
    rw [h1_top, h2_top, h3_top, h4_top, h4_one]
    have hp := sumPrefix_sumSuffix k f 0 g b (.cons d x rest)
    have h01 : k * ((0 : Int) + 1) = k := by ring
    rw [h01] at hp
    have hpre_eq : sumPrefix 0 (fun σ => g (.one (chainDeg σ + k) (f σ))) b (.cons d x rest) =
        g (.one (d + chainDeg rest + (k + 1)) (sumPrefix 0 f b (.cons d x rest))) := by
      have := sumPrefix_comp_one g hg k f 0 b (.cons d x rest)
      have hcomm : (fun σ : Chain Hom W X => g (.one (chainDeg σ + k) (f σ))) =
          (fun σ => g (.one (k + chainDeg σ) (f σ))) := by
        funext σ; congr 2; ring
      have h1 : k + 0 + chainDeg (.cons d x rest) + 1 = d + chainDeg rest + (k + 1) := by
        simp [chainDeg]; ring
      rw [h1] at this
      rw [hcomm]
      exact this
    have hg' : IsMultiAddAt (G := G) (fun σ => g (.cons d x σ)) :=
      isMultiAddAt_cons_right hg d x
    have ih := sumInner_sumSuffix b k f (fun σ => g (.cons d x σ)) hg' rest
    have hs_inner : sumInner b (fun σ => sumSuffix k f g (.cons d x σ)) rest =
        G.add
          (sumInner b (fun σ => g (.one (d + chainDeg σ + k) (f (.cons d x σ)))) rest)
          (sgnMul (k * d) G (sumInner b (sumSuffix k f (fun τ => g (.cons d x τ))) rest)) := by
      have hfn : (fun σ : Chain Hom _ X => sumSuffix k f g (.cons d x σ)) =
          (fun σ => G.add (g (.one (d + chainDeg σ + k) (f (.cons d x σ))))
                          (sgnMul (k * d) G (sumSuffix k f (fun τ => g (.cons d x τ)) σ))) := by
        funext σ; rfl
      rw [hfn, sumInner_add_K, sumInner_sgnMul_K]
    have hcomp_inner : sumInner b (fun σ => g (.one (d + chainDeg σ + k) (f (.cons d x σ)))) rest =
        g (.one (d + chainDeg rest + (k + 1)) (sumInner b (fun σ => f (.cons d x σ)) rest)) := by
      have hsub := sumInner_comp_one b g hg (d + k) (fun σ => f (.cons d x σ)) rest
      have h1 : ∀ {A : Obj} (σ : Chain Hom A X), d + chainDeg σ + k = (d + k) + chainDeg σ := by
        intro _ σ; ring
      simp_rw [h1]
      rw [hsub]
      congr 2
      ring
    have hsplit_head : g (.one (d + chainDeg rest + (k + 1)) (sumInner b f (.cons d x rest))) =
        G.add
          (g (.one (d + chainDeg rest + (k + 1)) (sumPrefix 0 f b (.cons d x rest))))
          (sgnMul d G (g (.one (d + chainDeg rest + (k + 1)) (sumInner b (fun σ => f (.cons d x σ)) rest)))) := by
      simp only [sumInner]
      rw [isMultiAddAt_one_add hg, isMultiAddAt_one_sgnMul hg]
    have h_b_head : sumSuffix k f b (.cons d x rest) =
        (Hom W Y).add
          (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))
          (sgnMul (k * d) (Hom W Y) (sumSuffix k f (fun τ => b (.cons d x τ)) rest)) := rfl
    have h_b_g_head : g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f b (.cons d x rest))) =
        G.add
          (g (.one (d + chainDeg rest + (k + 1)) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))))
          (sgnMul (k * d) G (g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f (fun τ => b (.cons d x τ)) rest)))) := by
      rw [h_b_head, isMultiAddAt_one_add hg, isMultiAddAt_one_sgnMul hg]
    have h_comp_b_rest : g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f (fun τ => b (.cons d x τ)) rest)) =
        sumSuffix k f (fun σ => g (.one (0 + chainDeg (.cons d x σ) + 1) (b (.cons d x σ)))) rest := by
      have hsub := sumSuffix_comp_one k f g hg (d + 1) (fun τ => b (.cons d x τ)) rest
      have hfn : (fun σ => g (.one (0 + chainDeg (.cons d x σ) + 1) (b (.cons d x σ)))) =
          (fun σ => g (.one ((d + 1) + chainDeg σ) (b (.cons d x σ)))) := by
        funext σ; congr 2; simp [chainDeg]; ring
      rw [hfn, hsub]
      congr 2
      ring
    have h_suf_b_0 : sumSuffix k f (fun σ => g (.one (0 + chainDeg σ + 1) (b σ))) (.cons d x rest) =
        G.add
          (g (.one (0 + (d + chainDeg rest + k) + 1) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))))
          (sgnMul (k * d) G (sumSuffix k f (fun σ => g (.one (0 + chainDeg (.cons d x σ) + 1) (b (.cons d x σ)))) rest)) := rfl
    have h_suf_pre_exp : sumSuffix k f (sumPrefix 0 g b) (.cons d x rest) =
        G.add
          (g (.one (0 + (d + chainDeg rest + k) + 1) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))))
          (sgnMul (k * d) G (G.add
            (sumSuffix k f (fun σ => g (.cons (0 + d + 1) (b (.one d x)) σ)) rest)
            (sumSuffix k f (sumPrefix (0 + d) g (fun τ => b (.cons d x τ))) rest))) := by
      have htop : sumSuffix k f (sumPrefix 0 g b) (.cons d x rest) =
          G.add
            (g (.one (0 + (d + chainDeg rest + k) + 1) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))))
            (sgnMul (k * d) G (sumSuffix k f (fun σ => sumPrefix 0 g b (.cons d x σ)) rest)) := rfl
      have hfn : (fun σ : Chain Hom _ Y => sumPrefix 0 g b (.cons d x σ)) =
          (fun σ => G.add (g (.cons (0 + d + 1) (b (.one d x)) σ))
                          (sumPrefix (0 + d) g (fun τ => b (.cons d x τ)) σ)) := by
        funext σ; rfl
      rw [htop, hfn, sumSuffix_add_g]
    have h_0_d : (0 : Int) + d = d := zero_add d
    have h_0_d_1 : (0 : Int) + d + 1 = d + 1 := by ring
    have hsuf_deg : 0 + (d + chainDeg rest + k) + 1 = d + chainDeg rest + (k + 1) := by ring
    have h_exp_sum : G.add
        (sumPrefix 0 (sumSuffix k f g) b (.cons d x rest))
        (sgnMul k G (g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f b (.cons d x rest))))) =
        G.add
          (G.add
            (g (.one (d + chainDeg rest + (k + 1)) (sumPrefix 0 f b (.cons d x rest))))
            (sgnMul k G (g (.one (d + chainDeg rest + (k + 1)) (b (.one (d + chainDeg rest + k) (f (.cons d x rest))))))))
          (sgnMul (k + k * d) G (G.add
            (sumSuffix k f (fun σ => g (.cons (d + 1) (b (.one d x)) σ)) rest)
            (sumSuffix k f (sumPrefix d g (fun τ => b (.cons d x τ))) rest))) := by
      have hp' : sumPrefix 0 (sumSuffix k f g) b (.cons d x rest) =
          G.add
            (G.add
              (sumPrefix 0 (fun σ => g (.one (chainDeg σ + k) (f σ))) b (.cons d x rest))
              (sgnMul k G (sumSuffix k f (sumPrefix 0 g b) (.cons d x rest))))
            (G.neg (sgnMul k G (sumSuffix k f (fun σ => g (.one (0 + chainDeg σ + 1) (b σ))) (.cons d x rest)))) := by
        have hp0 := hp
        simp only [ab_add_eq, ab_neg_eq] at hp0 ⊢
        rw [← hp0]
        abel
      rw [hp', hpre_eq, h_b_g_head, h_suf_b_0, h_suf_pre_exp, hsuf_deg, h_comp_b_rest]
      simp only [h_0_d, sgnMul_add, sgnMul_sgnMul]
      simp only [ab_add_eq, ab_neg_eq]
      abel
    have hs_outer_rest : sumSuffix k f (fun σ => sumInner b g (.cons d x σ)) rest =
        G.add
          (G.add
            (sumSuffix k f (fun σ => g (.cons (d + 1) (b (.one d x)) σ)) rest)
            (sumSuffix k f (sumPrefix d g (fun τ => b (.cons d x τ))) rest))
          (sgnMul d G (sumSuffix k f (sumInner b (fun τ => g (.cons d x τ))) rest)) := by
      have hfn : (fun σ : Chain Hom _ Y => sumInner b g (.cons d x σ)) =
          (fun σ => G.add (G.add (g (.cons (d + 1) (b (.one d x)) σ))
                                 (sumPrefix d g (fun τ => b (.cons d x τ)) σ))
                          (sgnMul d G (sumInner b (fun τ => g (.cons d x τ)) σ))) := by
        funext σ
        simp only [sumInner, sumPrefix, h_0_d]
      rw [hfn, sumSuffix_add_g, sumSuffix_add_g, sumSuffix_sgnMul_g]
    rw [hs_inner, hcomp_inner, hsplit_head]
    have hk_d_comm1 : d + k * d = (k + 1) * d := by ring
    have h_lhs :
        G.add
          (G.add
            (sumPrefix 0 (sumSuffix k f g) b (.cons d x rest))
            (sgnMul d G (G.add
              (g (.one (d + chainDeg rest + (k + 1)) (sumInner b (fun σ => f (.cons d x σ)) rest)))
              (sgnMul (k * d) G (sumInner b (sumSuffix k f (fun τ => g (.cons d x τ))) rest)))))
          (sgnMul k G (G.add
            (g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f b (.cons d x rest))))
            (sgnMul ((k + 1) * d) G (sumSuffix (k + 1) (sumSuffix k f b) (fun τ => g (.cons d x τ)) rest)))) =
        G.add
          (G.add
            (G.add (sumPrefix 0 (sumSuffix k f g) b (.cons d x rest))
                   (sgnMul k G (g (.one (d + chainDeg rest + (k + 1)) (sumSuffix k f b (.cons d x rest))))))
            (sgnMul d G (g (.one (d + chainDeg rest + (k + 1)) (sumInner b (fun σ => f (.cons d x σ)) rest)))))
          (sgnMul ((k + 1) * d) G (G.add
            (sumInner b (sumSuffix k f (fun τ => g (.cons d x τ))) rest)
            (sgnMul k G (sumSuffix (k + 1) (sumSuffix k f b) (fun τ => g (.cons d x τ)) rest)))) := by
      rw [sgnMul_add, sgnMul_add, sgnMul_sgnMul, sgnMul_sgnMul, hk_d_comm1]
      rw [sgnMul_add, sgnMul_sgnMul, show k + (k + 1) * d = (k + 1) * d + k from by ring]
      simp only [ab_add_eq]
      abel
    rw [h_lhs, h_exp_sum, ih]
    rw [sgnMul_add, sgnMul_add, sgnMul_sgnMul]
    rw [show (k + 1) * d + k = k + k * d + d from by ring]
    have hs_tail_eq : sgnMul k G (sgnMul (k * d) G (sumSuffix k f (fun σ => sumInner b g (.cons d x σ)) rest)) =
        G.add
          (G.add
            (sgnMul (k + k * d) G (sumSuffix k f (fun σ => g (.cons (d + 1) (b (.one d x)) σ)) rest))
            (sgnMul (k + k * d) G (sumSuffix k f (sumPrefix d g (fun τ => b (.cons d x τ))) rest)))
          (sgnMul (k + k * d + d) G (sumSuffix k f (sumInner b (fun τ => g (.cons d x τ))) rest)) := by
      rw [sgnMul_sgnMul, hs_outer_rest, sgnMul_add, sgnMul_add, sgnMul_sgnMul]
    rw [sgnMul_add, hs_tail_eq]
    have hdeg_head : d + chainDeg rest + k + 1 = d + chainDeg rest + (k + 1) := by ring
    rw [hdeg_head]
    simp only [ab_add_eq]
    abel

lemma sumSuffix_sumSuffix {Obj : Type} {Hom : Obj → Obj → AbGroup} {X Y Z : Obj} {G : AbGroup}
    (k₁ k₂ : Int) (f : ∀ {A : Obj}, Chain Hom A X → (Hom A Y).Carrier)
    (g : ∀ {A : Obj}, Chain Hom A Y → (Hom A Z).Carrier) :
    ∀ {W : Obj} (h : Chain Hom W Z → G.Carrier) (hh : IsMultiAddAt (G := G) h)
      (γ : Chain Hom W X),
      sumSuffix k₁ f (sumSuffix k₂ g h) γ = sumSuffix (k₁ + k₂) (sumSuffix k₁ f g) h γ
  | _, h, _, .one d x => by
    simp only [sumSuffix]
    congr 2
    ring
  | _, h, hh, .cons d x rest => by
    simp only [sumSuffix]
    have hh' : IsMultiAddAt (G := G) (fun τ => h (.cons d x τ)) :=
      isMultiAddAt_cons_right hh d x
    have ih := sumSuffix_sumSuffix k₁ k₂ f g (fun τ => h (.cons d x τ)) hh' rest
    have hcomp : sumSuffix k₁ f (fun σ => h (.one (d + chainDeg σ + k₂) (g (.cons d x σ)))) rest =
        h (.one (d + chainDeg rest + (k₁ + k₂)) (sumSuffix k₁ f (fun σ => g (.cons d x σ)) rest)) := by
      have := sumSuffix_comp_one k₁ f h hh (d + k₂) (fun σ => g (.cons d x σ)) rest
      have h1 : ∀ {A : Obj} (σ : Chain Hom A Y), d + chainDeg σ + k₂ = (d + k₂) + chainDeg σ := by
        intro _ σ; ring
      simp_rw [h1]
      rw [this]
      congr 2
      ring
    rw [sumSuffix_add_g, sumSuffix_sgnMul_g, hcomp, ih, sgnMul_add, sgnMul_sgnMul]
    rw [isMultiAddAt_one_add hh, isMultiAddAt_one_sgnMul hh]
    have hd1 : d + chainDeg rest + k₁ + k₂ = d + chainDeg rest + (k₁ + k₂) := by ring
    have hd2 : k₁ * d + k₂ * d = (k₁ + k₂) * d := by ring
    rw [hd1, hd2]
    simp only [ab_add_eq]
    abel

/-! Yoneda DG category D and identity -/

structure YHom {Obj : Type} (CHom : Obj → Obj → AbGroup) (X Y : Obj) where
  fn : ∀ {W : Obj}, Chain CHom W X → (CHom W Y).Carrier
  multiAdd : IsMultiAdd (G := fun W => CHom W Y) (fun {W} γ => fn (W := W) γ)

lemma yHom_ext {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj}
    {f g : YHom CHom X Y} (h : ∀ {W : Obj} (γ : Chain CHom W X), f.fn γ = g.fn γ) :
    f = g := by
  cases f with
  | mk fn₁ m₁ =>
    cases g with
    | mk fn₂ m₂ =>
      have hfn : @fn₁ = @fn₂ := by
        funext W γ
        exact h γ
      subst hfn
      rfl

def yHomAbGroup {Obj : Type} (CHom : Obj → Obj → AbGroup) (X Y : Obj) : AbGroup where
  Carrier := YHom CHom X Y
  zero := ⟨fun {W} _ => (CHom W Y).zero, isMultiAdd_zero_fn X (fun W => CHom W Y)⟩
  add f g := ⟨fun {W} γ => (CHom W Y).add (f.fn γ) (g.fn γ), isMultiAdd_add_fn f.multiAdd g.multiAdd⟩
  neg f := ⟨fun {W} γ => (CHom W Y).neg (f.fn γ), isMultiAdd_neg_fn f.multiAdd⟩
  add_assoc a b c := yHom_ext fun γ => (CHom _ Y).add_assoc (a.fn γ) (b.fn γ) (c.fn γ)
  zero_add a := yHom_ext fun γ => (CHom _ Y).zero_add (a.fn γ)
  add_zero a := yHom_ext fun γ => (CHom _ Y).add_zero (a.fn γ)
  add_comm a b := yHom_ext fun γ => (CHom _ Y).add_comm (a.fn γ) (b.fn γ)
  add_neg a := yHom_ext fun γ => (CHom _ Y).add_neg (a.fn γ)

lemma sgnMul_yHom_eval {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y W : Obj}
    (d : Int) (f : YHom CHom X Y) (γ : Chain CHom W X) :
    (sgnMul d (yHomAbGroup CHom X Y) f).fn γ = sgnMul d (CHom W Y) (f.fn γ) := by
  by_cases h : d % 2 = 0 <;> simp [sgnMul, h, yHomAbGroup]

def yIdFn {Obj : Type} (CHom : Obj → Obj → AbGroup) (X : Obj) :
    ∀ {W : Obj}, Chain CHom W X → (CHom W X).Carrier
  | _, .one _ x => x
  | _, .cons _ _ _ => (CHom _ X).zero

lemma yIdFn_multiAdd {Obj : Type} (CHom : Obj → Obj → AbGroup) (X : Obj) :
    IsMultiAdd (G := fun W => CHom W X) (fun {W} γ => yIdFn CHom X (W := W) γ) := by
  constructor
  · intro W A B pre d x y post
    cases pre with
    | nil =>
      cases post with
      | nil => rfl
      | some _ => exact ((CHom W X).zero_add _).symm
    | some p =>
      cases p <;> exact ((CHom W X).zero_add _).symm
  · intro W A B pre d post
    cases pre with
    | nil =>
      cases post with
      | nil => rfl
      | some _ => rfl
    | some p =>
      cases p <;> rfl

lemma sumSuffix_yId_left {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj}
    (k : Int) (f : ∀ {A : Obj}, Chain CHom A X → (CHom A Y).Carrier) :
    ∀ {W : Obj} (γ : Chain CHom W X),
      sumSuffix k f (fun σ => yIdFn CHom Y σ) γ = f γ
  | _, .one _ _ => rfl
  | W, .cons _ _ rest => by
    simp only [sumSuffix, yIdFn]
    have hzero : sumSuffix k f (fun _ => (CHom W Y).zero) rest = (CHom W Y).zero :=
      sumSuffix_zero_g k f rest
    rw [hzero, sgnMul_zero_val, (CHom W Y).add_zero]

lemma sumSuffix_yId_right {Obj : Type} {CHom : Obj → Obj → AbGroup} {W₀ X Y : Obj} :
    ∀ {W : Obj} (g : Chain CHom W X → (CHom W₀ Y).Carrier)
      (hg : IsMultiAddAt (G := CHom W₀ Y) g) (γ : Chain CHom W X),
      sumSuffix 0 (yIdFn CHom X) g γ = g γ
  | _, g, _, .one d x => by simp [sumSuffix, yIdFn]
  | _, g, hg, .cons d x rest => by
    simp only [sumSuffix, yIdFn]
    rw [isMultiAddAt_one_zero hg, (CHom W₀ Y).zero_add, show (0 : Int) * d = 0 from by ring, sgnMul_zero]
    exact sumSuffix_yId_right (fun σ => g (.cons d x σ)) (isMultiAddAt_cons_right hg d x) rest

lemma sumPrefix_yId {Obj : Type} {CHom : Obj → Obj → AbGroup} {W₀ X : Obj} :
    ∀ (dAcc : Int) {W : Obj} (bLeft : ∀ {B : Obj}, Chain CHom W B → (CHom W₀ B).Carrier)
      (γ : Chain CHom W X),
      sumPrefix dAcc (yIdFn CHom X) bLeft γ = bLeft γ
  | _, _, _, .one _ _ => rfl
  | _, _, bLeft, .cons d x rest => by
    simp only [sumPrefix, yIdFn]
    rw [sumPrefix_yId _ (fun σ => bLeft (.cons d x σ)) rest, (CHom W₀ X).zero_add]

lemma sumInner_yId {Obj : Type} {CHom : Obj → Obj → AbGroup} {X : Obj}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W : Obj} (γ : Chain CHom W X),
      sumInner b (yIdFn CHom X) γ = b γ
  | _, .one _ _ => rfl
  | W, .cons _ _ rest => by
    simp only [sumInner, sumPrefix, yIdFn]
    have hzero : sumInner b (fun _ => (CHom W X).zero) rest = (CHom W X).zero :=
      sumInner_zero_K b rest
    rw [sumPrefix_yId, hzero, sgnMul_zero_val, (CHom W X).add_zero, (CHom W X).zero_add]

def yDiff {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (k : Int) (f : YHom CHom X Y) : YHom CHom X Y where
  fn {W} γ :=
    (CHom W Y).add
      (sumSuffix k f.fn C.b γ)
      ((CHom W Y).neg (sgnMul k (CHom W Y) (sumInner C.b f.fn γ)))
  multiAdd :=
    isMultiAdd_add_fn
      (sumSuffix_multiAdd k f.fn f.multiAdd C.b C.b_multiAdd)
      (isMultiAdd_neg_fn (isMultiAdd_sgnMul_deg (sumInner_multiAdd C.b C.b_multiAdd f.fn f.multiAdd) (fun _ => k)))

def yComp {Obj : Type} {CHom : Obj → Obj → AbGroup}
    {X Y Z : Obj} (k₁ : Int) (g : YHom CHom Y Z) (f : YHom CHom X Y) : YHom CHom X Z where
  fn {_W} γ := sumSuffix k₁ f.fn g.fn γ
  multiAdd := sumSuffix_multiAdd k₁ f.fn f.multiAdd g.fn g.multiAdd

def yDGCategory {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom) :
    DGCategory Obj (yHomAbGroup CHom) where
  diff k f := yDiff C k f
  diff_add {_ Y} k f g := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at f g
    simp only [yDiff, yHomAbGroup]
    rw [sumSuffix_add_f k f.fn g.fn C.b (isMultiAdd_at C.b_multiAdd) γ,
        sumInner_add_K C.b f.fn g.fn γ, sgnMul_add, ab_neg_add]
    simp only [ab_add_eq]
    abel
  diff_zero {_ Y} k := yHom_ext fun {W} γ => by
    simp only [yDiff, yHomAbGroup]
    rw [sumSuffix_zero_f k C.b (isMultiAdd_at C.b_multiAdd) γ, sumInner_zero_K C.b γ, sgnMul_zero_val,
        ab_neg_zero, (CHom W Y).zero_add]
  diff_sq {_ Y} k f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at f
    simp only [yDiff, yHomAbGroup]
    have hsuf_add : sumSuffix (k + 1) (fun {A} σ =>
          (CHom A Y).add (sumSuffix k f.fn C.b σ) ((CHom A Y).neg (sgnMul k (CHom A Y) (sumInner C.b f.fn σ)))) C.b γ =
        (CHom W Y).add (sumSuffix (k + 1) (sumSuffix k f.fn C.b) C.b γ)
                        ((CHom W Y).neg (sgnMul k (CHom W Y) (sumSuffix (k + 1) (sumInner C.b f.fn) C.b γ))) := by
      rw [sumSuffix_add_f (k + 1) _ _ C.b (isMultiAdd_at C.b_multiAdd) γ,
          sumSuffix_neg_f (k + 1) _ C.b (isMultiAdd_at C.b_multiAdd) γ,
          sumSuffix_sgnMul_f (k + 1) k _ C.b (isMultiAdd_at C.b_multiAdd) γ]
    have hinn_add : sumInner C.b (fun σ =>
          (CHom W Y).add (sumSuffix k f.fn C.b σ) ((CHom W Y).neg (sgnMul k (CHom W Y) (sumInner C.b f.fn σ)))) γ =
        (CHom W Y).add (sumInner C.b (sumSuffix k f.fn C.b) γ)
                        ((CHom W Y).neg (sgnMul k (CHom W Y) (sumInner C.b (sumInner C.b f.fn) γ))) := by
      rw [sumInner_add_K C.b _ _ γ, sumInner_neg_K C.b _ γ, sumInner_sgnMul_K C.b k _ γ]
    have h0 : sumInner C.b (sumInner C.b f.fn) γ = (CHom W Y).zero :=
      sumInner_sumInner C.b C.stasheff f.fn (isMultiAdd_at f.multiAdd) γ
    have hss := sumInner_sumSuffix C.b k f.fn C.b (isMultiAdd_at C.b_multiAdd) γ
    have h_st : sumSuffix k f.fn (sumInner C.b C.b) γ = (CHom W Y).zero := by
      have hfn : sumInner C.b (C.b (X := W) (Y := Y)) = (fun _ => (CHom W Y).zero) :=
        funext fun σ => C.stasheff σ
      rw [hfn, sumSuffix_zero_g]
    rw [h_st, sgnMul_zero_val, (CHom W Y).add_zero] at hss
    have hsuf_eq : sumInner C.b (sumSuffix k f.fn C.b) γ =
        (CHom W Y).add (sumSuffix (k + 1) (sumInner C.b f.fn) C.b γ)
                        ((CHom W Y).neg (sgnMul k (CHom W Y) (sumSuffix (k + 1) (sumSuffix k f.fn C.b) C.b γ))) := by
      simp only [ab_add_eq, ab_neg_eq] at hss ⊢
      rw [← hss]
      abel
    rw [hsuf_add, hinn_add, h0, sgnMul_zero_val, ab_neg_zero, (CHom W Y).add_zero, hsuf_eq]
    rw [sgnMul_add, sgnMul_neg, sgnMul_sgnMul]
    have h1 : sgnMul (k + 1) (CHom W Y) (sumSuffix (k + 1) (sumInner C.b f.fn) C.b γ) =
        (CHom W Y).neg (sgnMul k (CHom W Y) (sumSuffix (k + 1) (sumInner C.b f.fn) C.b γ)) :=
      sgnMul_neg_congr (by omega) _ _
    have h2 : sgnMul (k + 1 + k) (CHom W Y) (sumSuffix (k + 1) (sumSuffix k f.fn C.b) C.b γ) =
        (CHom W Y).neg (sumSuffix (k + 1) (sumSuffix k f.fn C.b) C.b γ) := by
      rw [← sgnMul_zero (CHom W Y) (sumSuffix (k + 1) (sumSuffix k f.fn C.b) C.b γ)]
      exact sgnMul_neg_congr (by omega) _ _
    rw [h1, h2]
    simp only [ab_add_eq, ab_neg_eq, ab_zero_eq]
    abel
  comp _ k₁ g f := yComp k₁ g f
  comp_add_left _ k₁ g₁ g₂ f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at g₁ g₂ f
    simp only [yComp, yHomAbGroup]
    exact sumSuffix_add_g k₁ f.fn g₁.fn g₂.fn γ
  comp_add_right _ k₁ g f₁ f₂ := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at g f₁ f₂
    simp only [yComp, yHomAbGroup]
    exact sumSuffix_add_f k₁ f₁.fn f₂.fn g.fn (isMultiAdd_at g.multiAdd) γ
  comp_zero_left _ k₁ f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at f
    simp only [yComp, yHomAbGroup]
    exact sumSuffix_zero_g k₁ f.fn γ
  comp_zero_right _ k₁ g := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at g
    simp only [yComp, yHomAbGroup]
    exact sumSuffix_zero_f k₁ g.fn (isMultiAdd_at g.multiAdd) γ
  comp_assoc k₃ k₂ k₁ h g f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at h g f
    simp only [yComp]
    exact sumSuffix_sumSuffix k₁ k₂ f.fn g.fn h.fn (isMultiAdd_at h.multiAdd) γ
  id X := ⟨yIdFn CHom X, yIdFn_multiAdd CHom X⟩
  diff_id X := yHom_ext fun {W} γ => by
    simp only [yDiff, yHomAbGroup]
    rw [sumSuffix_yId_right C.b (isMultiAdd_at C.b_multiAdd) γ, sumInner_yId C.b γ, sgnMul_zero]
    exact (CHom W X).add_neg (C.b γ)
  comp_id_left k f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at f
    simp only [yComp]
    exact sumSuffix_yId_left k f.fn γ
  comp_id_right k f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at f
    simp only [yComp]
    exact sumSuffix_yId_right f.fn (isMultiAdd_at f.multiAdd) γ
  leibniz {X _ Z} k₂ k₁ g f := yHom_ext fun {W} γ => by
    dsimp only [yHomAbGroup] at f g
    have h1 : ((yHomAbGroup CHom X Z).add (yComp k₁ (yDiff C k₂ g) f)
          (sgnMul k₂ (yHomAbGroup CHom X Z) (yComp (k₁ + 1) g (yDiff C k₁ f)))).fn γ =
        (CHom W Z).add ((yComp k₁ (yDiff C k₂ g) f).fn γ)
          ((sgnMul k₂ (yHomAbGroup CHom X Z) (yComp (k₁ + 1) g (yDiff C k₁ f))).fn γ) := rfl
    have h2 : (sgnMul k₂ (yHomAbGroup CHom X Z) (yComp (k₁ + 1) g (yDiff C k₁ f))).fn γ =
        sgnMul k₂ (CHom W Z) ((yComp (k₁ + 1) g (yDiff C k₁ f)).fn γ) :=
      sgnMul_yHom_eval k₂ _ γ
    refine Eq.trans ?_ (Eq.trans h1 (congrArg ((CHom W Z).add _) h2)).symm
    unfold yDiff yComp
    dsimp
    rw [sumSuffix_add_f (k₁ + 1) _ _ g.fn (isMultiAdd_at g.multiAdd) γ,
        sumSuffix_neg_f (k₁ + 1) _ g.fn (isMultiAdd_at g.multiAdd) γ,
        sumSuffix_sgnMul_f (k₁ + 1) k₁ _ g.fn (isMultiAdd_at g.multiAdd) γ]
    rw [sumSuffix_add_g k₁ f.fn _ _ γ, sumSuffix_neg_g k₁ f.fn _ γ, sumSuffix_sgnMul_g k₁ k₂ f.fn _ γ]
    have hassoc : sumSuffix (k₁ + k₂) (sumSuffix k₁ f.fn g.fn) C.b γ =
        sumSuffix k₁ f.fn (sumSuffix k₂ g.fn C.b) γ :=
      (sumSuffix_sumSuffix k₁ k₂ f.fn g.fn C.b (isMultiAdd_at C.b_multiAdd) γ).symm
    have hss := sumInner_sumSuffix C.b k₁ f.fn g.fn (isMultiAdd_at g.multiAdd) γ
    have hinn_eq : sumInner C.b (sumSuffix k₁ f.fn g.fn) γ =
        (CHom W Z).add
          ((CHom W Z).add (sumSuffix (k₁ + 1) (sumInner C.b f.fn) g.fn γ)
                          (sgnMul k₁ (CHom W Z) (sumSuffix k₁ f.fn (sumInner C.b g.fn) γ)))
          ((CHom W Z).neg (sgnMul k₁ (CHom W Z) (sumSuffix (k₁ + 1) (sumSuffix k₁ f.fn C.b) g.fn γ))) := by
      simp only [ab_add_eq, ab_neg_eq] at hss ⊢
      rw [← hss]
      abel
    rw [hassoc, hinn_eq]
    simp only [sgnMul_add, sgnMul_neg, sgnMul_sgnMul]
    have he1 : ∀ x, sgnMul (k₁ + k₂ + k₁) (CHom W Z) x = sgnMul k₂ (CHom W Z) x :=
      fun x => sgnMul_congr (by omega) _ x
    have he2 : ∀ x, sgnMul (k₂ + k₁) (CHom W Z) x = sgnMul (k₁ + k₂) (CHom W Z) x :=
      fun x => sgnMul_congr (by omega) _ x
    simp only [he1, he2, ab_add_eq, ab_neg_eq]
    abel

/-! A-infinity Yoneda functor F : C -> D -/

def yMapFn {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (α : Chain CHom X Y) : ∀ {W : Obj}, Chain CHom W X → (CHom W Y).Carrier
  | _W, γ => sgnMul (chainDeg α * (chainDeg γ + 1)) (CHom _ Y) (C.b (chainAppend γ α))

def yMap {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (α : Chain CHom X Y) : YHom CHom X Y where
  fn {_W} γ := yMapFn C α γ
  multiAdd :=
    isMultiAdd_sgnMul_deg
      (isMultiAdd_append_right (C.b_multiAdd (Y := Y)) α)
      (fun d => chainDeg α * (d + 1))

lemma yMap_multiAdd {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {Y : Obj} :
    IsMultiAdd (G := fun W => yHomAbGroup CHom W Y) (fun {W} α => yMap C (X := W) (Y := Y) α) := by
  constructor
  · intro W A B pre d x y post
    apply yHom_ext
    intro V γ
    simp only [yMap, yMapFn, yHomAbGroup]
    have hd1 : chainDeg (prependOpt pre (appendOpt (.one d ((CHom A B).add x y)) post)) =
        chainDeg (prependOpt pre (appendOpt (.one d x) post)) := by
      simp only [chainDeg_slot]
    have hxy : chainDeg (prependOpt pre (appendOpt (.one d x) post)) =
        chainDeg (prependOpt pre (appendOpt (.one d y) post)) := by
      simp only [chainDeg_slot]
    have hb : C.b (chainAppend γ (prependOpt pre (appendOpt (.one d ((CHom A B).add x y)) post))) =
        (CHom V Y).add
          (C.b (chainAppend γ (prependOpt pre (appendOpt (.one d x) post))))
          (C.b (chainAppend γ (prependOpt pre (appendOpt (.one d y) post)))) := by
      simpa only [chainAppend_prependOpt] using
        (C.b_multiAdd (Y := Y)).1 (.some (appendOpt γ pre)) d x y post
    rw [hb, sgnMul_add, hd1, ← hxy]
  · intro W A B pre d post
    apply yHom_ext
    intro V γ
    simp only [yMap, yMapFn, yHomAbGroup]
    have hb : C.b (chainAppend γ (prependOpt pre (appendOpt (.one d (CHom A B).zero) post))) = (CHom V Y).zero := by
      simpa only [chainAppend_prependOpt] using
        (C.b_multiAdd (Y := Y)).2 (.some (appendOpt γ pre)) d post
    rw [hb, sgnMul_zero_val]

lemma sumPrefix_chainAppend {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ Y : Obj} {G : AbGroup}
    (K : Chain Hom W₀ Y → G.Carrier) :
    ∀ {W X : Obj} (dAcc : Int) (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier)
      (γ : Chain Hom W X) (α : Chain Hom X Y),
      sumPrefix dAcc K bLeft (chainAppend γ α) =
        G.add
          (sumPrefix dAcc (fun σ => K (chainAppend σ α)) bLeft γ)
          (sumPrefix (dAcc + chainDeg γ) K (fun σ => bLeft (chainAppend γ σ)) α)
  | _, _, dAcc, bLeft, .one d x, α => by
    simp only [chainAppend, sumPrefix, chainDeg]
  | _, _, dAcc, bLeft, .cons d x rest, α => by
    simp only [chainAppend, sumPrefix, chainDeg]
    rw [sumPrefix_chainAppend K (dAcc + d) (fun σ => bLeft (.cons d x σ)) rest α]
    rw [← G.add_assoc, show dAcc + d + chainDeg rest = dAcc + (d + chainDeg rest) from by ring]

def sumBridgePre {Obj : Type} {CHom : Obj → Obj → AbGroup} {X₀ Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {X : Obj} (_pre : OptChain CHom X₀ X) (_α : Chain CHom X Y)
      {W : Obj}, (Chain CHom W Y → G.Carrier) → Chain CHom W X₀ → G.Carrier
  | _, pre, α, _, K, .one d x =>
    sumPrefix (d + optDeg pre) K (fun σ => b (.cons d x (prependOpt pre σ))) α
  | _, pre, α, _, K, .cons d x rest =>
    G.add
      (sumPrefix (d + chainDeg rest + optDeg pre) K
        (fun σ => b (.cons d x (chainAppend rest (prependOpt pre σ)))) α)
      (sgnMul d G (sumBridgePre b pre α (fun σ => K (.cons d x σ)) rest))

lemma sumInner_chainAppend {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {W : Obj} (K : Chain CHom W Y → G.Carrier) (γ : Chain CHom W X) (α : Chain CHom X Y),
      sumInner b K (chainAppend γ α) =
        G.add
          (sumInner b (fun σ => K (chainAppend σ α)) γ)
          (G.add
            (sumBridgePre b (.nil X) α K γ)
            (sgnMul (chainDeg γ) G (sumInner b (fun τ => K (chainAppend γ τ)) α)))
  | _, K, .one d x, α => by
    simp only [chainAppend, sumInner, sumPrefix, sumBridgePre, optDeg, prependOpt, chainDeg]
    rw [show d + 0 = d from add_zero d, show (0 : Int) + d = d from zero_add d, G.add_assoc]
  | _, K, .cons d x rest, α => by
    simp only [chainAppend, sumInner, sumPrefix, sumBridgePre, optDeg, prependOpt, chainDeg]
    rw [sumPrefix_chainAppend K (0 + d) (fun σ => b (.cons d x σ)) rest α]
    rw [sumInner_chainAppend b (fun σ => K (.cons d x σ)) rest α]
    rw [sgnMul_add, sgnMul_add, sgnMul_sgnMul]
    rw [show (0 : Int) + d = d from zero_add d, show d + chainDeg rest + 0 = d + chainDeg rest from add_zero _]
    simp only [ab_add_eq]
    abel

lemma sumBridgePre_one {Obj : Type} {CHom : Obj → Obj → AbGroup} {X₀ X Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier)
    (pre : OptChain CHom X₀ X) (d : Int) (a : (CHom X Y).Carrier) :
    ∀ {W : Obj} (K : Chain CHom W Y → G.Carrier) (_hK : IsMultiAddAt (G := G) K)
      (γ : Chain CHom W X₀),
      sumBridgePre b pre (.one d a) K γ =
        sgnMul (chainDeg (prependOpt pre (.one d a)) * (chainDeg γ + 1)) G
          (sumSuffix (chainDeg (prependOpt pre (.one d a)) + 1)
            (fun {A} σ => sgnMul (chainDeg (prependOpt pre (.one d a)) * (chainDeg σ + 1)) (CHom A Y)
              (b (chainAppend σ (prependOpt pre (.one d a))))) K γ)
  | _, K, hK, .one d₀ x₀ => by
    simp only [sumBridgePre, sumPrefix, sumSuffix, chainDeg, chainDeg_prependOpt, chainAppend]
    rw [isMultiAddAt_one_sgnMul hK, sgnMul_sgnMul]
    have hev : ((optDeg pre + d) * (d₀ + 1) + (optDeg pre + d) * (d₀ + 1) - 0) % 2 = 0 := by
      have : (optDeg pre + d) * (d₀ + 1) + (optDeg pre + d) * (d₀ + 1) - 0 =
          2 * ((optDeg pre + d) * (d₀ + 1)) := by ring
      omega
    have hcon := sgnMul_congr hev G
        (K (.one (d₀ + (optDeg pre + d + 1)) (b (.cons d₀ x₀ (prependOpt pre (.one d a))))))
    rw [sgnMul_zero] at hcon
    rw [hcon, show d₀ + (optDeg pre + d + 1) = d₀ + optDeg pre + d + 1 from by ring]
  | _, K, hK, .cons d₀ x₀ rest => by
    simp only [sumBridgePre, sumPrefix, sumSuffix, chainDeg, chainDeg_prependOpt, chainAppend]
    have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d₀ x₀ σ)) :=
      isMultiAddAt_cons_right hK d₀ x₀
    have ih := sumBridgePre_one b pre d a (fun σ => K (.cons d₀ x₀ σ)) hK' rest
    simp only [chainDeg_prependOpt, chainDeg] at ih
    rw [ih, isMultiAddAt_one_sgnMul hK, sgnMul_add, sgnMul_sgnMul, sgnMul_sgnMul, sgnMul_sgnMul]
    congr 1
    · have hev : ((optDeg pre + d) * (d₀ + chainDeg rest + 1) +
          (optDeg pre + d) * (d₀ + chainDeg rest + 1) - 0) % 2 = 0 := by
        have : (optDeg pre + d) * (d₀ + chainDeg rest + 1) +
            (optDeg pre + d) * (d₀ + chainDeg rest + 1) - 0 =
            2 * ((optDeg pre + d) * (d₀ + chainDeg rest + 1)) := by ring
        omega
      have hcon := sgnMul_congr hev G
          (K (.one (d₀ + chainDeg rest + (optDeg pre + d + 1))
            (b (.cons d₀ x₀ (chainAppend rest (prependOpt pre (.one d a)))))))
      rw [sgnMul_zero] at hcon
      rw [hcon, show d₀ + chainDeg rest + (optDeg pre + d + 1) =
          d₀ + chainDeg rest + optDeg pre + d + 1 from by ring]
    · apply sgnMul_congr
      have : (d₀ + (optDeg pre + d) * (chainDeg rest + 1)) -
          ((optDeg pre + d) * (d₀ + chainDeg rest + 1) + (optDeg pre + d + 1) * d₀) =
          -(2 * ((optDeg pre + d) * d₀)) := by ring
      omega

def sumSplitC {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Z Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier)
    (α₁ : Chain CHom X Z) (α₂ : Chain CHom Z Y) :
    ∀ {W : Obj}, (Chain CHom W Y → G.Carrier) → Chain CHom W X → G.Carrier
  | _, K, .one d x =>
    K (.cons (d + chainDeg α₁ + 1) (b (chainAppend (.one d x) α₁)) α₂)
  | _, K, .cons d x rest =>
    G.add
      (K (.cons (d + chainDeg rest + chainDeg α₁ + 1) (b (chainAppend (.cons d x rest) α₁)) α₂))
      (sgnMul d G (sumSplitC b α₁ α₂ (fun σ => K (.cons d x σ)) rest))

lemma sumBridgePre_cons_eq {Obj : Type} {CHom : Obj → Obj → AbGroup} {X₀ X Z Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier)
    (pre : OptChain CHom X₀ X) (d : Int) (a : (CHom X Z).Carrier) (rest : Chain CHom Z Y) :
    ∀ {W : Obj} (K : Chain CHom W Y → G.Carrier) (γ : Chain CHom W X₀),
      sumBridgePre b pre (.cons d a rest) K γ =
        G.add
          (sumSplitC b (prependOpt pre (.one d a)) rest K γ)
          (sumBridgePre b (.some (prependOpt pre (.one d a))) rest K γ)
  | _, K, .one d₀ x₀ => by
    simp only [sumBridgePre, sumSplitC, sumPrefix, chainAppend, chainDeg_prependOpt, chainDeg]
    have hfn : (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (prependOpt pre (.cons d a σ)))) =
        (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (chainAppend (prependOpt pre (.one d a)) σ))) := by
      funext B σ
      rw [prependOpt_cons_eq]
      rfl
    have hpre2 : (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (prependOpt (.some (prependOpt pre (.one d a))) σ))) =
        (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (chainAppend (prependOpt pre (.one d a)) σ))) := rfl
    rw [hfn, hpre2, optDeg_some_prependOpt_one, show d₀ + optDeg pre + d = d₀ + (optDeg pre + d) from by ring]
  | _, K, .cons d₀ x₀ γrest => by
    simp only [sumBridgePre, sumSplitC, sumPrefix, chainAppend, chainDeg_prependOpt, chainDeg]
    have ih := sumBridgePre_cons_eq b pre d a rest (fun σ => K (.cons d₀ x₀ σ)) γrest
    have hfn : (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (chainAppend γrest (prependOpt pre (.cons d a σ))))) =
        (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (chainAppend γrest (chainAppend (prependOpt pre (.one d a)) σ)))) := by
      funext B σ
      rw [prependOpt_cons_eq]
      rfl
    have hpre2 : (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (chainAppend γrest (prependOpt (.some (prependOpt pre (.one d a))) σ)))) =
        (fun {B : Obj} (σ : Chain CHom Z B) => b (.cons d₀ x₀ (chainAppend γrest (chainAppend (prependOpt pre (.one d a)) σ)))) := rfl
    rw [hfn, hpre2, optDeg_some_prependOpt_one, ih, sgnMul_add]
    rw [show d₀ + chainDeg γrest + (optDeg pre + d) = d₀ + chainDeg γrest + optDeg pre + d from by ring]
    simp only [ab_add_eq]
    abel

lemma sumSplitC_eq_comp {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Z Y : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier)
    (α₁ : Chain CHom X Z) (α₂ : Chain CHom Z Y) :
    ∀ {W : Obj} (K : Chain CHom W Y → G.Carrier) (_hK : IsMultiAddAt (G := G) K)
      (γ : Chain CHom W X),
      sgnMul (chainDeg α₂ * (chainDeg α₁ + 1)) G
        (sumSuffix (chainDeg α₁ + 1)
          (fun {A} σ => sgnMul (chainDeg α₁ * (chainDeg σ + 1)) (CHom A Z) (b (chainAppend σ α₁)))
          (fun σ => sgnMul (chainDeg α₂ * (chainDeg σ + 1)) G (K (chainAppend σ α₂))) γ) =
      sgnMul ((chainDeg α₁ + chainDeg α₂) * (chainDeg γ + 1)) G (sumSplitC b α₁ α₂ K γ)
  | _, K, hK, .one d x => by
    simp only [sumSuffix, sumSplitC, chainDeg, chainAppend]
    rw [isMultiAddAt_cons_head_sgnMul hK, sgnMul_sgnMul, sgnMul_sgnMul]
    rw [show d + (chainDeg α₁ + 1) = d + chainDeg α₁ + 1 from by ring]
    apply sgnMul_congr
    have hdiff : chainDeg α₂ * (chainDeg α₁ + 1) + chainDeg α₂ * (d + chainDeg α₁ + 1 + 1) +
        chainDeg α₁ * (d + 1) - (chainDeg α₁ + chainDeg α₂) * (d + 1) =
        2 * (chainDeg α₂ * (chainDeg α₁ + 1)) := by ring
    rw [hdiff]
    omega
  | _, K, hK, .cons d x rest => by
    simp only [sumSuffix, sumSplitC, chainDeg, chainAppend]
    have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d x σ)) :=
      isMultiAddAt_cons_right hK d x
    have ih := sumSplitC_eq_comp b α₁ α₂ (fun σ => K (.cons d x σ)) hK' rest
    have hfn : (fun σ : Chain CHom _ Z =>
          sgnMul (chainDeg α₂ * (d + chainDeg σ + 1)) G (K (.cons d x (chainAppend σ α₂)))) =
        (fun σ => sgnMul (chainDeg α₂ * d) G
          (sgnMul (chainDeg α₂ * (chainDeg σ + 1)) G (K (.cons d x (chainAppend σ α₂))))) := by
      funext σ
      rw [sgnMul_sgnMul]
      apply sgnMul_congr
      have : chainDeg α₂ * (d + chainDeg σ + 1) - (chainDeg α₂ * d + chainDeg α₂ * (chainDeg σ + 1)) = 0 := by ring
      omega
    rw [hfn, sumSuffix_sgnMul_g, sgnMul_sgnMul, sgnMul_add, sgnMul_sgnMul]
    rw [isMultiAddAt_cons_head_sgnMul hK, sgnMul_sgnMul, sgnMul_sgnMul]
    rw [sgnMul_add, sgnMul_sgnMul]
    congr 1
    · rw [show d + chainDeg rest + (chainDeg α₁ + 1) = d + chainDeg rest + chainDeg α₁ + 1 from by ring]
      apply sgnMul_congr
      have hdiff : chainDeg α₂ * (chainDeg α₁ + 1) + chainDeg α₂ * (d + chainDeg rest + chainDeg α₁ + 1 + 1) +
          chainDeg α₁ * (d + chainDeg rest + 1) -
          (chainDeg α₁ + chainDeg α₂) * (d + chainDeg rest + 1) =
          2 * (chainDeg α₂ * (chainDeg α₁ + 1)) := by ring
      rw [hdiff]
      omega
    · have hreorder : sgnMul (chainDeg α₂ * (chainDeg α₁ + 1) + ((chainDeg α₁ + 1) * d + chainDeg α₂ * d)) G
          (sumSuffix (chainDeg α₁ + 1)
            (fun {A} σ => sgnMul (chainDeg α₁ * (chainDeg σ + 1)) (CHom A Z) (b (chainAppend σ α₁)))
            (fun σ => sgnMul (chainDeg α₂ * (chainDeg σ + 1)) G (K (.cons d x (chainAppend σ α₂)))) rest) =
          sgnMul ((chainDeg α₁ + chainDeg α₂) * d + d) G
            (sgnMul (chainDeg α₂ * (chainDeg α₁ + 1)) G
              (sumSuffix (chainDeg α₁ + 1)
                (fun {A} σ => sgnMul (chainDeg α₁ * (chainDeg σ + 1)) (CHom A Z) (b (chainAppend σ α₁)))
                (fun σ => sgnMul (chainDeg α₂ * (chainDeg σ + 1)) G (K (.cons d x (chainAppend σ α₂)))) rest)) := by
        rw [sgnMul_sgnMul]
        apply sgnMul_congr
        have : (chainDeg α₂ * (chainDeg α₁ + 1) + ((chainDeg α₁ + 1) * d + chainDeg α₂ * d)) -
            ((chainDeg α₁ + chainDeg α₂) * d + d + chainDeg α₂ * (chainDeg α₁ + 1)) = 0 := by ring
        omega
      rw [hreorder, ih, sgnMul_sgnMul]
      apply sgnMul_congr
      have : ((chainDeg α₁ + chainDeg α₂) * d + d + (chainDeg α₁ + chainDeg α₂) * (chainDeg rest + 1)) -
          ((chainDeg α₁ + chainDeg α₂) * (d + chainDeg rest + 1) + d) = 0 := by ring
      omega

lemma sumBridgePre_eq {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X₀ Y : Obj} :
    ∀ {X : Obj} (pre : OptChain CHom X₀ X) (α : Chain CHom X Y) {W : Obj} (γ : Chain CHom W X₀),
      sgnMul (chainDeg (prependOpt pre α) * (chainDeg γ + 1)) (CHom W Y)
        (sumBridgePre C.b pre α C.b γ) =
      (CHom W Y).add
        (sumSuffix (chainDeg (prependOpt pre α) + 1) (yMap C (prependOpt pre α)).fn C.b γ)
        ((sumFunctorSplits (yDGCategory C) (yMap C) (optDeg pre)
          (fun σ => yMap C (prependOpt pre σ)) α).fn γ)
  | _, pre, .one d a, W, γ => by
    simp only [sumFunctorSplits, yHomAbGroup]
    rw [(CHom W Y).add_zero, sumBridgePre_one C.b pre d a C.b (isMultiAdd_at (C.b_multiAdd (Y := Y))) γ]
    rw [sgnMul_sgnMul]
    have hev : (chainDeg (prependOpt pre (.one d a)) * (chainDeg γ + 1) +
        chainDeg (prependOpt pre (.one d a)) * (chainDeg γ + 1) - 0) % 2 = 0 := by
      have : chainDeg (prependOpt pre (.one d a)) * (chainDeg γ + 1) +
          chainDeg (prependOpt pre (.one d a)) * (chainDeg γ + 1) - 0 =
          2 * (chainDeg (prependOpt pre (.one d a)) * (chainDeg γ + 1)) := by ring
      omega
    rw [sgnMul_congr hev, sgnMul_zero]
    rfl
  | _, pre, .cons d a rest, W, γ => by
    have ih := sumBridgePre_eq C (.some (prependOpt pre (.one d a))) rest γ
    have hpre : prependOpt (.some (prependOpt pre (.one d a))) rest = prependOpt pre (.cons d a rest) := by
      rw [prependOpt_cons_eq]
    rw [hpre] at ih
    have hopt : optDeg (.some (prependOpt pre (.one d a))) = optDeg pre + d :=
      optDeg_some_prependOpt_one pre d a
    have hfn_eq : (fun {B : Obj} (σ : Chain CHom _ B) => yMap C (prependOpt (.some (prependOpt pre (.one d a))) σ)) =
        (fun {B : Obj} (σ : Chain CHom _ B) => yMap C (prependOpt pre (.cons d a σ))) := by
      funext B σ
      rw [prependOpt_cons_eq]
    rw [hopt, hfn_eq] at ih
    rw [sumBridgePre_cons_eq C.b pre d a rest C.b γ, sgnMul_add]
    have hsplit := sumSplitC_eq_comp C.b (prependOpt pre (.one d a)) rest C.b (isMultiAdd_at (C.b_multiAdd (Y := Y))) γ
    have hdeg_full : chainDeg (prependOpt pre (.one d a)) + chainDeg rest =
        chainDeg (prependOpt pre (.cons d a rest)) := by
      simp only [chainDeg_prependOpt, chainDeg]
      ring
    rw [hdeg_full] at hsplit
    have hcomp_rhs :
        ((sumFunctorSplits (yDGCategory C) (yMap C) (optDeg pre)
          (fun σ => yMap C (prependOpt pre σ)) (.cons d a rest)).fn γ) =
        (CHom W Y).add
          (sgnMul (chainDeg rest * (optDeg pre + d + 1)) (CHom W Y)
            (sumSuffix (optDeg pre + d + 1)
              (fun {A} σ => sgnMul (chainDeg (prependOpt pre (.one d a)) * (chainDeg σ + 1)) (CHom A _)
                (C.b (chainAppend σ (prependOpt pre (.one d a)))))
              (fun σ => sgnMul (chainDeg rest * (chainDeg σ + 1)) (CHom W Y)
                (C.b (chainAppend σ rest))) γ))
          ((sumFunctorSplits (yDGCategory C) (yMap C) (optDeg pre + d)
            (fun σ => yMap C (prependOpt pre (.cons d a σ))) rest).fn γ) := by
      dsimp only [sumFunctorSplits]
      have hadd : ∀ {A B : Obj} (p q : (yHomAbGroup CHom A B).Carrier) (γ : Chain CHom W A),
          ((yHomAbGroup CHom A B).add p q).fn γ = (CHom W B).add (p.fn γ) (q.fn γ) := fun _ _ _ => rfl
      have hsgn : ∀ {A B : Obj} (m : Int) (q : (yHomAbGroup CHom A B).Carrier) (γ : Chain CHom W A),
          (sgnMul m (yHomAbGroup CHom A B) q).fn γ = sgnMul m (CHom W B) (q.fn γ) :=
        fun m q γ => sgnMul_yHom_eval m q γ
      rw [hadd, hsgn]
      rfl
    have hdeg_one : chainDeg (prependOpt pre (.one d a)) = optDeg pre + d := by
      simp only [chainDeg_prependOpt, chainDeg]
    rw [← hsplit, ih, hcomp_rhs, hdeg_one]
    simp only [ab_add_eq]
    abel

lemma sumPrefix_sgnMul_deg {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (s : Int → Int) (dAcc : Int) (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj} (bLeft : ∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) (γ : Chain Hom W X),
      sumPrefix dAcc (fun σ => sgnMul (s (chainDeg σ)) G (K σ)) bLeft γ =
        sgnMul (s (dAcc + chainDeg γ + 1)) G (sumPrefix dAcc K bLeft γ)
  | _, _, .one d x => by
    simp only [sumPrefix, chainDeg]
  | _, bLeft, .cons d x rest => by
    simp only [sumPrefix, chainDeg]
    rw [sumPrefix_sgnMul_deg s (dAcc + d) K (fun σ => bLeft (.cons d x σ)) rest]
    rw [show dAcc + d + 1 + chainDeg rest = dAcc + (d + chainDeg rest) + 1 from by ring,
        show dAcc + d + chainDeg rest + 1 = dAcc + (d + chainDeg rest) + 1 from by ring,
        sgnMul_add]

lemma sumInner_sgnMul_deg {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (s : Int → Int) :
    ∀ {W : Obj} (K : Chain Hom W X → G.Carrier) (γ : Chain Hom W X),
      sumInner b (fun σ => sgnMul (s (chainDeg σ)) G (K σ)) γ =
        sgnMul (s (chainDeg γ + 1)) G (sumInner b K γ)
  | _, K, .one d x => by
    simp only [sumInner, chainDeg]
  | _, K, .cons d x rest => by
    simp only [sumInner, chainDeg]
    rw [sumPrefix_sgnMul_deg s 0 K b (.cons d x rest)]
    simp only [chainDeg]
    rw [sumInner_sgnMul_deg b (fun e => s (d + e)) (fun σ => K (.cons d x σ)) rest]
    rw [show (0 : Int) + (d + chainDeg rest) + 1 = d + chainDeg rest + 1 from by ring,
        show d + (chainDeg rest + 1) = d + chainDeg rest + 1 from by ring]
    rw [sgnMul_sgnMul, show d + s (d + chainDeg rest + 1) = s (d + chainDeg rest + 1) + d from by ring]
    rw [← sgnMul_sgnMul (s (d + chainDeg rest + 1)) d, sgnMul_add]

lemma sumPrefix_yHom_eval {Obj : Type} {CHom : Obj → Obj → AbGroup} {U W₀ X Y W : Obj}
    (dAcc : Int) (K : Chain CHom W₀ X → (yHomAbGroup CHom U Y).Carrier) :
    ∀ {Z : Obj} (bLeft : ∀ {B : Obj}, Chain CHom Z B → (CHom W₀ B).Carrier)
      (α : Chain CHom Z X) (γ : Chain CHom W U),
      (sumPrefix (G := yHomAbGroup CHom U Y) dAcc K bLeft α).fn γ =
        sumPrefix (G := CHom W Y) dAcc (fun σ => (K σ).fn γ) bLeft α
  | _, _, .one _ _, _ => rfl
  | _, bLeft, .cons d a rest, γ => by
    simp only [sumPrefix]
    have hadd : ∀ (p q : (yHomAbGroup CHom U Y).Carrier),
        ((yHomAbGroup CHom U Y).add p q).fn γ = (CHom W Y).add (p.fn γ) (q.fn γ) := fun _ _ => rfl
    rw [hadd, sumPrefix_yHom_eval (dAcc + d) K (fun σ => bLeft (.cons d a σ)) rest γ]

lemma sumInner_yHom_eval {Obj : Type} {CHom : Obj → Obj → AbGroup} {U X Y W : Obj}
    (b : ∀ {A B : Obj}, Chain CHom A B → (CHom A B).Carrier) :
    ∀ {Z : Obj} (K : Chain CHom Z X → (yHomAbGroup CHom U Y).Carrier) (α : Chain CHom Z X) (γ : Chain CHom W U),
      (sumInner (G := yHomAbGroup CHom U Y) b K α).fn γ =
        sumInner (G := CHom W Y) b (fun σ => (K σ).fn γ) α
  | _, K, .one _ _, _ => rfl
  | Z, K, .cons d a rest, γ => by
    simp only [sumInner]
    have hadd : ∀ (p q : (yHomAbGroup CHom U Y).Carrier),
        ((yHomAbGroup CHom U Y).add p q).fn γ = (CHom W Y).add (p.fn γ) (q.fn γ) := fun _ _ => rfl
    have hsgn : ∀ (q : (yHomAbGroup CHom U Y).Carrier),
        (sgnMul d (yHomAbGroup CHom U Y) q).fn γ = sgnMul d (CHom W Y) (q.fn γ) :=
      fun q => sgnMul_yHom_eval d q γ
    rw [hadd,
        sumPrefix_yHom_eval (U := U) (W₀ := Z) 0 K (fun {B} => b (A := Z) (B := B)) (.cons d a rest) γ,
        hsgn,
        sumInner_yHom_eval b (fun σ => K (.cons d a σ)) rest γ]

def yAInfFunctor {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom) :
    AInfFunctorToDG C (yDGCategory C) where
  map := yMap C
  map_multiAdd := yMap_multiAdd C
  functor_eq {X Y} α := yHom_ext fun {W} γ => by
    have hadd : ∀ (p q : (yHomAbGroup CHom X Y).Carrier),
        ((yHomAbGroup CHom X Y).add p q).fn γ = (CHom W Y).add (p.fn γ) (q.fn γ) := fun _ _ => rfl
    have hdiff_eq : ((yDGCategory C).diff (chainDeg α + 1) (yMap C α)).fn γ =
        (CHom W Y).add
          (sumSuffix (chainDeg α + 1) (yMap C α).fn C.b γ)
          ((CHom W Y).neg (sgnMul (chainDeg α + 1) (CHom W Y) (sumInner C.b (yMap C α).fn γ))) := by
      simp only [yDGCategory, yDiff]
    rw [hadd, hdiff_eq]
    have hst := C.stasheff (chainAppend γ α)
    rw [sumInner_chainAppend C.b C.b γ α] at hst
    have hbr := sumBridgePre_eq C (.nil _) α γ
    simp only [prependOpt, optDeg] at hbr
    have hsuf_inn : sumInner C.b (yMap C α).fn γ =
        sgnMul (chainDeg α * (chainDeg γ + 2)) (CHom W Y)
          (sumInner C.b (fun σ => C.b (chainAppend σ α)) γ) := by
      have hfn : (yMap C α).fn (W := W) =
          (fun σ => sgnMul (chainDeg α * (chainDeg σ + 1)) (CHom W Y) (C.b (chainAppend σ α))) := rfl
      rw [hfn, sumInner_sgnMul_deg C.b (fun e => chainDeg α * (e + 1))]
      congr 2
      ring
    have hmap_inn : (sumInner (G := yHomAbGroup CHom X Y) C.b (yMap C) α).fn γ =
        sgnMul ((chainDeg α + 1) * (chainDeg γ + 1)) (CHom W Y)
          (sumInner C.b (fun τ => C.b (chainAppend γ τ)) α) := by
      rw [sumInner_yHom_eval (U := X) C.b (fun σ => yMap C σ) α γ]
      have hfn : (fun σ : Chain CHom X Y => (yMap C σ).fn γ) =
          (fun σ => sgnMul (chainDeg σ * (chainDeg γ + 1)) (CHom W Y) (C.b (chainAppend γ σ))) := rfl
      rw [hfn, sumInner_sgnMul_deg C.b (fun e => e * (chainDeg γ + 1))]
    rw [hsuf_inn, hmap_inn, sgnMul_sgnMul]
    have hst' := congrArg (sgnMul (chainDeg α * (chainDeg γ + 1)) (CHom W Y)) hst
    rw [sgnMul_zero_val, sgnMul_add, sgnMul_add, sgnMul_sgnMul, hbr] at hst'
    have hs1 : ∀ x, (CHom W Y).neg (sgnMul (chainDeg α + 1 + chainDeg α * (chainDeg γ + 2)) (CHom W Y) x) =
        sgnMul (chainDeg α * (chainDeg γ + 1)) (CHom W Y) x := by
      intro x
      symm
      apply sgnMul_neg_congr
      have : chainDeg α * (chainDeg γ + 1) -
          (chainDeg α + 1 + chainDeg α * (chainDeg γ + 2)) = -(2 * chainDeg α + 1) := by ring
      omega
    have hs2 : ∀ x, sgnMul (chainDeg α * (chainDeg γ + 1) + chainDeg γ) (CHom W Y) x =
        (CHom W Y).neg (sgnMul ((chainDeg α + 1) * (chainDeg γ + 1)) (CHom W Y) x) := by
      intro x
      apply sgnMul_neg_congr
      have : (chainDeg α * (chainDeg γ + 1) + chainDeg γ) -
          ((chainDeg α + 1) * (chainDeg γ + 1)) = -1 := by ring
      omega
    rw [hs1]
    rw [hs2] at hst'
    simp only [ab_add_eq, ab_neg_eq, ab_zero_eq] at hst' ⊢
    have hgoal2 :
        sumSuffix (chainDeg α + 1) (yMap C α).fn C.b γ +
          sgnMul (chainDeg α * (chainDeg γ + 1)) (CHom W Y) (sumInner C.b (fun σ => C.b (chainAppend σ α)) γ) +
          (sumFunctorSplits (yDGCategory C) (yMap C) 0 (yMap C) α).fn γ -
        sgnMul ((chainDeg α + 1) * (chainDeg γ + 1)) (CHom W Y)
          (sumInner C.b (fun τ => C.b (chainAppend γ τ)) α) = 0 := by
      rw [← hst']
      abel
    exact sub_eq_zero.mp hgoal2

/-! Evaluation ev, homotopy h, and Part 1 -/

def yEv {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (f : YHom CHom X Y) : (CHom X Y).Carrier :=
  f.fn (.one (-1) (C.unit X))

def yH {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y : Obj} (k : Int) (f : YHom CHom X Y) : YHom CHom X Y where
  fn {W} γ :=
    sgnMul (chainDeg γ + k + 1) (CHom W Y) (f.fn (chainAppend γ (.one (-1) (C.unit X))))
  multiAdd :=
    isMultiAdd_sgnMul_deg
      (isMultiAdd_append_right f.multiAdd (.one (-1) (C.unit X)))
      (fun d => d + k + 1)

lemma h_sum_cancel {Obj : Type} {CHom : Obj → Obj → AbGroup} {X Y : Obj} {G : AbGroup}
    (u : (CHom X X).Carrier) (k : Int)
    (f : ∀ {A : Obj}, Chain CHom A X → (CHom A Y).Carrier) :
    ∀ {W : Obj} (K : Chain CHom W Y → G.Carrier) (_hK : IsMultiAddAt (G := G) K)
      (γ : Chain CHom W X),
      G.add
        (sumSuffix (k - 1) (fun {A} σ => sgnMul (chainDeg σ + k + 1) (CHom A Y)
          (f (chainAppend σ (.one (-1) u)))) K γ)
        (sgnMul (chainDeg γ + k + 2) G (sumSuffix k f K (chainAppend γ (.one (-1) u)))) =
      sgnMul (chainDeg γ + k + 2 + k * chainDeg γ) G
        (K (chainAppend γ (.one (-1 + k) (f (.one (-1) u)))))
  | _, K, hK, .one d x => by
    simp only [sumSuffix, chainAppend, chainDeg]
    rw [isMultiAddAt_one_sgnMul hK, sgnMul_add, sgnMul_sgnMul]
    have hcan : G.add
        (sgnMul (d + k + 1) G (K (.one (d + (k - 1)) (f (.cons d x (.one (-1) u))))))
        (sgnMul (d + k + 2) G (K (.one (d + (-1) + k) (f (.cons d x (.one (-1) u)))))) = G.zero := by
      rw [show d + (k - 1) = d + (-1) + k from by ring]
      exact sgnMul_cancel (by omega) G _
    rw [show d + (k - 1) = d + (-1) + k from by ring] at hcan ⊢
    simp only [ab_add_eq, ab_zero_eq] at hcan ⊢
    rw [show sgnMul (d + k + 1) G (K (.one (d + (-1) + k) (f (.cons d x (.one (-1) u))))) +
        (sgnMul (d + k + 2) G (K (.one (d + (-1) + k) (f (.cons d x (.one (-1) u))))) +
         sgnMul (d + k + 2 + k * d) G (K (.cons d x (.one (-1 + k) (f (.one (-1) u)))))) =
        (sgnMul (d + k + 1) G (K (.one (d + (-1) + k) (f (.cons d x (.one (-1) u))))) +
         sgnMul (d + k + 2) G (K (.one (d + (-1) + k) (f (.cons d x (.one (-1) u)))))) +
         sgnMul (d + k + 2 + k * d) G (K (.cons d x (.one (-1 + k) (f (.one (-1) u))))) from by abel]
    rw [hcan, zero_add]
  | _, K, hK, .cons d x rest => by
    simp only [sumSuffix, chainAppend, chainDeg]
    have hK' : IsMultiAddAt (G := G) (fun σ => K (.cons d x σ)) :=
      isMultiAddAt_cons_right hK d x
    have ih := h_sum_cancel u k f (fun σ => K (.cons d x σ)) hK' rest
    rw [isMultiAddAt_one_sgnMul hK, sgnMul_add, sgnMul_sgnMul]
    have hdeg_one : d + chainDeg rest + (k - 1) = d + (chainDeg rest - 1) + k := by ring
    have hdeg_app : chainDeg (chainAppend rest (.one (-1) u)) = chainDeg rest - 1 := by
      rw [chainDeg_append, chainDeg]; ring
    rw [hdeg_app, hdeg_one]
    have hcan : G.add
        (sgnMul (d + chainDeg rest + k + 1) G
          (K (.one (d + (chainDeg rest - 1) + k) (f (.cons d x (chainAppend rest (.one (-1) u)))))))
        (sgnMul (d + chainDeg rest + k + 2) G
          (K (.one (d + (chainDeg rest - 1) + k) (f (.cons d x (chainAppend rest (.one (-1) u))))))) = G.zero :=
      sgnMul_cancel (by omega) G _
    have hsign_tail :
        sgnMul (d + chainDeg rest + k + 2 + k * d) G
          (sumSuffix k f (fun σ => K (.cons d x σ)) (chainAppend rest (.one (-1) u))) =
        sgnMul ((k - 1) * d) G
          (sgnMul (chainDeg rest + k + 2) G
            (sumSuffix k f (fun σ => K (.cons d x σ)) (chainAppend rest (.one (-1) u)))) := by
      rw [sgnMul_sgnMul]
      apply sgnMul_congr
      have : (d + chainDeg rest + k + 2 + k * d) - ((k - 1) * d + (chainDeg rest + k + 2)) = 2 * d := by ring
      omega
    rw [hsign_tail]
    have h_re :
        G.add
          (G.add
            (sgnMul (d + chainDeg rest + k + 1) G
              (K (.one (d + (chainDeg rest - 1) + k) (f (.cons d x (chainAppend rest (.one (-1) u)))))))
            (sgnMul ((k - 1) * d) G
              (sumSuffix (k - 1) (fun {A} σ => sgnMul (chainDeg σ + k + 1) (CHom A Y)
                (f (chainAppend σ (.one (-1) u)))) (fun σ => K (.cons d x σ)) rest)))
          (G.add
            (sgnMul (d + chainDeg rest + k + 2) G
              (K (.one (d + (chainDeg rest - 1) + k) (f (.cons d x (chainAppend rest (.one (-1) u)))))))
            (sgnMul ((k - 1) * d) G
              (sgnMul (chainDeg rest + k + 2) G
                (sumSuffix k f (fun σ => K (.cons d x σ)) (chainAppend rest (.one (-1) u)))))) =
        G.add
          (G.add
            (sgnMul (d + chainDeg rest + k + 1) G
              (K (.one (d + (chainDeg rest - 1) + k) (f (.cons d x (chainAppend rest (.one (-1) u)))))))
            (sgnMul (d + chainDeg rest + k + 2) G
              (K (.one (d + (chainDeg rest - 1) + k) (f (.cons d x (chainAppend rest (.one (-1) u))))))))
          (sgnMul ((k - 1) * d) G
            (G.add
              (sumSuffix (k - 1) (fun {A} σ => sgnMul (chainDeg σ + k + 1) (CHom A Y)
                (f (chainAppend σ (.one (-1) u)))) (fun σ => K (.cons d x σ)) rest)
              (sgnMul (chainDeg rest + k + 2) G
                (sumSuffix k f (fun σ => K (.cons d x σ)) (chainAppend rest (.one (-1) u)))))) := by
      rw [sgnMul_add]
      simp only [ab_add_eq]
      abel
    rw [h_re, hcan, G.zero_add, ih, sgnMul_sgnMul]
    apply sgnMul_congr
    have : ((k - 1) * d + (chainDeg rest + k + 2 + k * chainDeg rest)) -
        ((d + chainDeg rest) + k + 2 + k * (d + chainDeg rest)) = -(2 * d) := by ring
    omega

lemma one_le_chainLen {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y : Obj} (γ : Chain Hom X Y), 1 ≤ chainLen γ
  | _, _, .one _ _ => by simp [chainLen]
  | _, _, .cons _ _ rest => by simp [chainLen]

lemma sumBridge_unit_right {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {W₀ X Y : Obj} :
    ∀ {W : Obj} (K : Chain CHom W X → (CHom W₀ Y).Carrier)
      (_hK : IsMultiAddAt (G := CHom W₀ Y) K) (γ : Chain CHom W X),
      sumBridgePre C.b (.nil X) (.one (-1) (C.unit X)) K γ =
        (CHom W₀ Y).neg (sgnMul (chainDeg γ) (CHom W₀ Y) (K γ))
  | W, K, hK, .one d x => by
    simp only [sumBridgePre, sumPrefix, optDeg, prependOpt, chainDeg]
    rw [add_zero, show d + (-1) + 1 = d from by ring, C.b_two_unit_right]
    rw [isMultiAddAt_one_neg hK, isMultiAddAt_one_sgnMul hK]
  | W, K, hK, .cons d x rest => by
    simp only [sumBridgePre, sumPrefix, optDeg, prependOpt, chainDeg]
    rw [add_zero]
    have hlen : 3 ≤ chainLen (prependOpt (.some (.cons d x rest)) (appendOpt (.one (-1) (C.unit X)) (.nil X))) := by
      have := one_le_chainLen rest
      simp only [prependOpt, appendOpt, chainAppend, chainLen, chainLen_append]
      omega
    have hb0 : C.b (.cons d x (chainAppend rest (.one (-1) (C.unit X)))) = (CHom W X).zero := by
      simpa only [prependOpt, appendOpt, chainAppend] using
        C.b_higher_unit (.some (.cons d x rest)) (.nil X) hlen
    rw [hb0, isMultiAddAt_one_zero hK, (CHom W₀ Y).zero_add]
    have hK' : IsMultiAddAt (G := CHom W₀ Y) (fun σ => K (.cons d x σ)) :=
      isMultiAddAt_cons_right hK d x
    rw [sumBridge_unit_right C (fun σ => K (.cons d x σ)) hK' rest]
    rw [sgnMul_neg, sgnMul_sgnMul]

/-! Part 2: DGCategory to AInfCat -/

def dgToAInfB {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    ∀ {X Y : Obj}, Chain Hom X Y → (Hom X Y).Carrier
  | _, _, .one d x => D.diff (d + 1) x
  | _, _, .cons d₁ x (.one d₂ y) =>
    (Hom _ _).neg (sgnMul (d₁ + (d₁ + 1) * (d₂ + 1)) (Hom _ _) (D.comp (d₂ + 1) (d₁ + 1) y x))
  | _, _, .cons _ _ (.cons _ _ _) => (Hom _ _).zero

lemma dg_diff_neg {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y : Obj} (k : Int) (f : (Hom X Y).Carrier) :
    D.diff k ((Hom X Y).neg f) = (Hom X Y).neg (D.diff k f) := by
  rw [← ab_add_eq_zero_iff, ← D.diff_add, (Hom X Y).add_comm, (Hom X Y).add_neg, D.diff_zero]

lemma dg_diff_sgnMul {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y : Obj} (m k : Int) (f : (Hom X Y).Carrier) :
    D.diff k (sgnMul m (Hom X Y) f) = sgnMul m (Hom X Y) (D.diff k f) := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · exact dg_diff_neg D k f

lemma dg_comp_neg_left {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y Z : Obj} (k₂ k₁ : Int) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier) :
    D.comp k₂ k₁ ((Hom Y Z).neg g) f = (Hom X Z).neg (D.comp k₂ k₁ g f) := by
  rw [← ab_add_eq_zero_iff, ← D.comp_add_left, (Hom Y Z).add_comm, (Hom Y Z).add_neg, D.comp_zero_left]

lemma dg_comp_neg_right {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y Z : Obj} (k₂ k₁ : Int) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier) :
    D.comp k₂ k₁ g ((Hom X Y).neg f) = (Hom X Z).neg (D.comp k₂ k₁ g f) := by
  rw [← ab_add_eq_zero_iff, ← D.comp_add_right, (Hom X Y).add_comm, (Hom X Y).add_neg, D.comp_zero_right]

lemma dg_comp_sgnMul_left {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y Z : Obj} (m k₂ k₁ : Int) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier) :
    D.comp k₂ k₁ (sgnMul m (Hom Y Z) g) f = sgnMul m (Hom X Z) (D.comp k₂ k₁ g f) := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · exact dg_comp_neg_left D k₂ k₁ g f

lemma dg_comp_sgnMul_right {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {X Y Z : Obj} (m k₂ k₁ : Int) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier) :
    D.comp k₂ k₁ g (sgnMul m (Hom X Y) f) = sgnMul m (Hom X Z) (D.comp k₂ k₁ g f) := by
  simp only [sgnMul]
  split_ifs
  · rfl
  · exact dg_comp_neg_right D k₂ k₁ g f

lemma dgToAInfB_higher {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    ∀ {X Y : Obj} (γ : Chain Hom X Y), 3 ≤ chainLen γ → dgToAInfB D γ = (Hom X Y).zero
  | _, _, .one _ _, h => by simp [chainLen] at h
  | _, _, .cons _ _ (.one _ _), h => by simp [chainLen] at h
  | _, _, .cons _ _ (.cons _ _ _), _ => rfl

lemma dgToAInfB_multiAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom)
    {Y : Obj} :
    IsMultiAdd (G := fun W => Hom W Y) (fun {W} γ => dgToAInfB D (X := W) (Y := Y) γ) := by
  constructor
  · intro W A B pre d x y post
    cases pre with
    | nil =>
      cases post with
      | nil =>
        simp only [prependOpt, appendOpt, dgToAInfB]
        exact D.diff_add (d + 1) x y
      | some postγ =>
        cases postγ with
        | one d₂ z =>
          simp only [prependOpt, appendOpt, chainAppend, dgToAInfB]
          rw [D.comp_add_right, sgnMul_add, ab_neg_add]
        | cons _ _ _ =>
          simp only [prependOpt, appendOpt, chainAppend, dgToAInfB]
          exact ((Hom W Y).zero_add _).symm
    | some preγ =>
      cases preγ with
      | one d₀ f₀ =>
        cases post with
        | nil =>
          simp only [prependOpt, appendOpt, chainAppend, dgToAInfB]
          rw [D.comp_add_left, sgnMul_add, ab_neg_add]
        | some _ =>
          simp only [prependOpt, appendOpt, chainAppend, dgToAInfB]
          exact ((Hom W Y).zero_add _).symm
      | cons d₁ f₁ rest₁ =>
        simp only [prependOpt, chainAppend]
        cases rest₁ <;> simp only [chainAppend, dgToAInfB] <;> exact ((Hom W Y).zero_add _).symm
  · intro W A B pre d post
    cases pre with
    | nil =>
      cases post with
      | nil => exact D.diff_zero (d + 1)
      | some postγ =>
        cases postγ with
        | one d₂ z =>
          simp only [prependOpt, appendOpt, chainAppend, dgToAInfB]
          rw [D.comp_zero_right, sgnMul_zero_val, ab_neg_zero]
        | cons _ _ _ => rfl
    | some preγ =>
      cases preγ with
      | one d₀ f₀ =>
        cases post with
        | nil =>
          simp only [prependOpt, appendOpt, chainAppend, dgToAInfB]
          rw [D.comp_zero_left, sgnMul_zero_val, ab_neg_zero]
        | some _ => rfl
      | cons d₁ f₁ rest₁ =>
        simp only [prependOpt, chainAppend]
        cases rest₁ <;> rfl

lemma sumInner_dg_len2 {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier)
    (hb3 : ∀ {A B : Obj} (σ : Chain Hom A B), 3 ≤ chainLen σ → b σ = (Hom A B).zero) :
    ∀ {W : Obj} (K : Chain Hom W X → G.Carrier) (_hK : IsMultiAddAt (G := G) K)
      (_hK2 : ∀ (σ : Chain Hom W X), 2 ≤ chainLen σ → K σ = G.zero)
      (γ : Chain Hom W X), 3 ≤ chainLen γ → sumInner b K γ = G.zero
  | _, _, _, _, .one _ _, h => by simp [chainLen] at h
  | _, _, _, _, .cons _ _ (.one _ _), h => by simp [chainLen] at h
  | _, K, hK, hK2, .cons d₁ x₁ (.cons d₂ x₂ rest), _ => by
    have hsum : sumInner b K (.cons d₁ x₁ (.cons d₂ x₂ rest)) =
        G.add
          (G.add
            (K (.cons (0 + d₁ + 1) (b (.one d₁ x₁)) (.cons d₂ x₂ rest)))
            (G.add
              (K (.cons (0 + d₁ + d₂ + 1) (b (.cons d₁ x₁ (.one d₂ x₂))) rest))
              (sumPrefix (0 + d₁ + d₂) K (fun σ => b (.cons d₁ x₁ (.cons d₂ x₂ σ))) rest)))
          (sgnMul d₁ G (sumInner b (fun σ => K (.cons d₁ x₁ σ)) (.cons d₂ x₂ rest))) := rfl
    rw [hsum]
    have hrl := one_le_chainLen rest
    have hk1 : K (.cons (0 + d₁ + 1) (b (.one d₁ x₁)) (.cons d₂ x₂ rest)) = G.zero :=
      hK2 _ (by simp [chainLen])
    have hk2 : K (.cons (0 + d₁ + d₂ + 1) (b (.cons d₁ x₁ (.one d₂ x₂))) rest) = G.zero :=
      hK2 _ (by simp [chainLen]; omega)
    have hpre0 : sumPrefix (0 + d₁ + d₂) K (fun σ => b (.cons d₁ x₁ (.cons d₂ x₂ σ))) rest = G.zero := by
      have hfn : (fun {B : Obj} (σ : Chain Hom _ B) => b (.cons d₁ x₁ (.cons d₂ x₂ σ))) =
          (fun {B : Obj} _ => (Hom _ B).zero) := by
        funext B σ
        have := one_le_chainLen σ
        exact hb3 _ (by simp [chainLen]; omega)
      rw [hfn]
      exact sumPrefix_zero_bLeft _ K hK rest
    have hi0 : sumInner b (fun σ => K (.cons d₁ x₁ σ)) (.cons d₂ x₂ rest) = G.zero := by
      have hfn : (fun (σ : Chain Hom _ X) => K (.cons d₁ x₁ σ)) = (fun _ => G.zero) := by
        funext σ
        have := one_le_chainLen σ
        exact hK2 _ (by simp [chainLen]; omega)
      rw [hfn]
      exact sumInner_zero_K b (.cons d₂ x₂ rest)
    rw [hk1, hk2, hpre0, hi0, sgnMul_zero_val]
    simp only [G.zero_add]

lemma dgToAInfB_stasheff {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    ∀ {X Y : Obj} (γ : Chain Hom X Y), sumInner (dgToAInfB D) (dgToAInfB D) γ = (Hom X Y).zero
  | X, Y, .one d x => by
    simp only [sumInner, dgToAInfB]
    exact D.diff_sq (d + 1) x
  | X, Y, .cons d₁ x (.one d₂ y) => by
    simp only [sumInner, sumPrefix, dgToAInfB]
    have h0d : (0 : Int) + d₁ + d₂ + 1 + 1 = (d₁ + 1) + (d₂ + 1) := by ring
    rw [h0d, dg_diff_neg, dg_diff_sgnMul, D.leibniz (d₂ + 1) (d₁ + 1) y x]
    rw [sgnMul_add, ab_neg_add, sgnMul_sgnMul]
    have hc1 : (Hom X Y).add
        ((Hom X Y).neg (sgnMul ((0 + d₁ + 1) + ((0 + d₁ + 1) + 1) * (d₂ + 1)) (Hom X Y)
          (D.comp (d₂ + 1) ((0 + d₁ + 1) + 1) y (D.diff (d₁ + 1) x))))
        ((Hom X Y).neg (sgnMul ((d₁ + (d₁ + 1) * (d₂ + 1)) + (d₂ + 1)) (Hom X Y)
          (D.comp (d₂ + 1) (d₁ + 1 + 1) y (D.diff (d₁ + 1) x)))) = (Hom X Y).zero := by
      have hsub : ((0 + d₁ + 1) + ((0 + d₁ + 1) + 1) * (d₂ + 1)) -
          ((d₁ + (d₁ + 1) * (d₂ + 1)) + (d₂ + 1)) = 1 := by ring
      have hneg : sgnMul ((0 + d₁ + 1) + ((0 + d₁ + 1) + 1) * (d₂ + 1)) (Hom X Y)
            (D.comp (d₂ + 1) ((0 + d₁ + 1) + 1) y (D.diff (d₁ + 1) x)) =
          (Hom X Y).neg (sgnMul ((d₁ + (d₁ + 1) * (d₂ + 1)) + (d₂ + 1)) (Hom X Y)
            (D.comp (d₂ + 1) ((0 + d₁ + 1) + 1) y (D.diff (d₁ + 1) x))) :=
        sgnMul_neg_congr (by rw [hsub]; omega) _ _
      rw [hneg, show (0 + d₁ + 1) + 1 = d₁ + 1 + 1 from by ring, ab_neg_neg]
      simp only [ab_add_eq, ab_neg_eq, ab_zero_eq]
      abel
    have hc2 : (Hom X Y).add
        ((Hom X Y).neg (sgnMul (d₁ + (d₁ + 1) * (d₂ + 1)) (Hom X Y)
          (D.comp (d₂ + 1 + 1) (d₁ + 1) (D.diff (d₂ + 1) y) x)))
        (sgnMul d₁ (Hom X Y) ((Hom X Y).neg (sgnMul (d₁ + (d₁ + 1) * (d₂ + 1 + 1)) (Hom X Y)
          (D.comp (d₂ + 1 + 1) (d₁ + 1) (D.diff (d₂ + 1) y) x)))) = (Hom X Y).zero := by
      rw [sgnMul_neg, sgnMul_sgnMul]
      have hsub : (d₁ + (d₁ + 1) * (d₂ + 1)) - (d₁ + (d₁ + (d₁ + 1) * (d₂ + 1 + 1))) =
          -(2 * d₁ + 1) := by ring
      have hpar : ((d₁ + (d₁ + 1) * (d₂ + 1)) - (d₁ + (d₁ + (d₁ + 1) * (d₂ + 1 + 1)))) % 2 = 1 := by
        rw [hsub]
        omega
      rw [← sgnMul_neg_congr hpar]
      simp only [ab_add_eq, ab_neg_eq, ab_zero_eq]
      abel
    simp only [ab_add_eq, ab_zero_eq] at hc1 hc2 ⊢
    have htot := congrArg₂ (· + ·) hc1 hc2
    simp only [zero_add] at htot
    rw [← htot]
    abel
  | X, Y, .cons d₁ x (.cons d₂ y (.one d₃ z)) => by
    simp only [sumInner, sumPrefix, dgToAInfB]
    simp only [D.diff_zero, sgnMul_zero_val, (Hom _ _).zero_add, (Hom _ _).add_zero]
    rw [dg_comp_neg_right, dg_comp_sgnMul_right, sgnMul_neg, sgnMul_sgnMul]
    rw [dg_comp_neg_left, dg_comp_sgnMul_left, sgnMul_neg, sgnMul_sgnMul, sgnMul_neg, sgnMul_sgnMul]
    rw [show (0 + d₁ + d₂ + 1) + 1 = (d₁ + 1) + (d₂ + 1) from by ring,
        show (0 + d₂ + d₃ + 1) + 1 = (d₂ + 1) + (d₃ + 1) from by ring]
    rw [D.comp_assoc (d₃ + 1) (d₂ + 1) (d₁ + 1) z y x]
    have hsub : ((0 + d₁ + d₂ + 1 + ((d₁ + 1) + (d₂ + 1)) * (d₃ + 1)) + (d₁ + (d₁ + 1) * (d₂ + 1))) -
        (d₁ + ((d₁ + (d₁ + 1) * ((d₂ + 1) + (d₃ + 1))) + (d₂ + (d₂ + 1) * (d₃ + 1)))) = 1 := by
      ring
    have hpar : (((0 + d₁ + d₂ + 1 + ((d₁ + 1) + (d₂ + 1)) * (d₃ + 1)) + (d₁ + (d₁ + 1) * (d₂ + 1))) -
        (d₁ + ((d₁ + (d₁ + 1) * ((d₂ + 1) + (d₃ + 1))) + (d₂ + (d₂ + 1) * (d₃ + 1))))) % 2 = 1 := by
      rw [hsub]
      omega
    rw [sgnMul_neg_congr hpar]
    simp only [ab_add_eq, ab_neg_eq, ab_zero_eq]
    abel
  | X, Y, .cons d₁ x₁ (.cons d₂ x₂ (.cons d₃ x₃ rest)) => by
    have hsum : sumInner (dgToAInfB D) (dgToAInfB D)
          (.cons d₁ x₁ (.cons d₂ x₂ (.cons d₃ x₃ rest))) =
        (Hom X Y).add
          ((Hom X Y).add
            (dgToAInfB D (.cons (0 + d₁ + 1) (dgToAInfB D (.one d₁ x₁)) (.cons d₂ x₂ (.cons d₃ x₃ rest))))
            ((Hom X Y).add
              (dgToAInfB D (.cons (0 + d₁ + d₂ + 1) (dgToAInfB D (.cons d₁ x₁ (.one d₂ x₂))) (.cons d₃ x₃ rest)))
              (sumPrefix (0 + d₁ + d₂) (dgToAInfB D) (fun σ => dgToAInfB D (.cons d₁ x₁ (.cons d₂ x₂ σ)))
                (.cons d₃ x₃ rest))))
          (sgnMul d₁ (Hom X Y)
            (sumInner (dgToAInfB D) (fun σ => dgToAInfB D (.cons d₁ x₁ σ)) (.cons d₂ x₂ (.cons d₃ x₃ rest)))) := rfl
    rw [hsum]
    have h0 : dgToAInfB D (.cons (0 + d₁ + 1) (dgToAInfB D (.one d₁ x₁)) (.cons d₂ x₂ (.cons d₃ x₃ rest))) = (Hom X Y).zero := rfl
    have h1 : dgToAInfB D (.cons (0 + d₁ + d₂ + 1) (dgToAInfB D (.cons d₁ x₁ (.one d₂ x₂))) (.cons d₃ x₃ rest)) = (Hom X Y).zero := rfl
    have hp : sumPrefix (0 + d₁ + d₂) (dgToAInfB D) (fun σ => dgToAInfB D (.cons d₁ x₁ (.cons d₂ x₂ σ))) (.cons d₃ x₃ rest) = (Hom X Y).zero := by
      have hfn : (fun {B : Obj} (σ : Chain Hom _ B) => dgToAInfB D (.cons d₁ x₁ (.cons d₂ x₂ σ))) =
          (fun {B : Obj} _ => (Hom X B).zero) := rfl
      rw [hfn]
      exact sumPrefix_zero_bLeft _ (dgToAInfB D) (isMultiAdd_at (dgToAInfB_multiAdd D)) (.cons d₃ x₃ rest)
    have hi : sumInner (dgToAInfB D) (fun σ => dgToAInfB D (.cons d₁ x₁ σ)) (.cons d₂ x₂ (.cons d₃ x₃ rest)) = (Hom X Y).zero := by
      apply sumInner_dg_len2 (dgToAInfB D) (dgToAInfB_higher D)
      · exact isMultiAddAt_cons_right (isMultiAdd_at (dgToAInfB_multiAdd D)) d₁ x₁
      · intro σ hlen
        cases σ with
        | one _ _ => simp [chainLen] at hlen
        | cons _ _ _ => rfl
      · have := one_le_chainLen rest; simp [chainLen]; omega
    rw [h0, h1, hp, hi, sgnMul_zero_val]
    simp only [(Hom X Y).zero_add]

def dgToAInfCat {Obj : Type} {Hom : Obj → Obj → AbGroup} (D : DGCategory Obj Hom) :
    AInfCat Obj Hom where
  b := dgToAInfB D
  b_multiAdd := dgToAInfB_multiAdd D
  stasheff := dgToAInfB_stasheff D
  unit := D.id
  b_one_unit X := D.diff_id X
  b_two_unit_left d x := by
    simp only [dgToAInfB]
    have hzero : (-1 + 1 : Int) = 0 := by ring
    rw [hzero, zero_mul, add_zero, D.comp_id_right (d + 1) x]
    have hneg : sgnMul (-1) (Hom _ _) x = (Hom _ _).neg x := by
      simp [sgnMul]
    rw [hneg, ab_neg_neg]
  b_two_unit_right d x := by
    simp only [dgToAInfB]
    have hzero : (-1 + 1 : Int) = 0 := by ring
    rw [hzero, mul_zero, add_zero, D.comp_id_left (d + 1) x]
  b_higher_unit pre post hlen := dgToAInfB_higher D _ hlen

lemma yHomotopy_eval {Obj : Type} {CHom : Obj → Obj → AbGroup} (C : AInfCat Obj CHom)
    {X Y W : Obj} (d k : Int) (hk : (k - d) % 2 = 0) (f : YHom CHom X Y) (γ : Chain CHom W X) :
    (CHom W Y).add
      ((yDiff C d (yH C (d + 1) f)).fn γ)
      ((yH C k (yDiff C (d + 1) f)).fn γ) =
    (CHom W Y).add (f.fn γ) ((CHom W Y).neg (yMapFn C (.one d (yEv C f)) γ)) := by
  have hlhs1 : (yDiff C d (yH C (d + 1) f)).fn γ =
      (CHom W Y).add
        (sumSuffix d (fun {A} σ => sgnMul (chainDeg σ + (d + 1) + 1) (CHom A Y)
          (f.fn (chainAppend σ (.one (-1) (C.unit X))))) C.b γ)
        ((CHom W Y).neg (sgnMul d (CHom W Y)
          (sumInner C.b (fun σ => sgnMul (chainDeg σ + (d + 1) + 1) (CHom W Y)
            (f.fn (chainAppend σ (.one (-1) (C.unit X))))) γ))) := by
    simp only [yDiff, yH]
  have hlhs2 : (yH C k (yDiff C (d + 1) f)).fn γ =
      sgnMul (chainDeg γ + k + 1) (CHom W Y)
        ((CHom W Y).add
          (sumSuffix (d + 1) f.fn C.b (chainAppend γ (.one (-1) (C.unit X))))
          ((CHom W Y).neg (sgnMul (d + 1) (CHom W Y)
            (sumInner C.b f.fn (chainAppend γ (.one (-1) (C.unit X))))))) := rfl
  have hrhs : yMapFn C (.one d (yEv C f)) γ =
      sgnMul (d * (chainDeg γ + 1)) (CHom W Y)
        (C.b (chainAppend γ (.one d (f.fn (.one (-1) (C.unit X)))))) := rfl
  rw [hlhs1, hlhs2, hrhs]
  have h1 : d + 1 - 1 = d := by ring
  have hc := h_sum_cancel (C.unit X) (d + 1) (fun {A} σ => f.fn σ) C.b (isMultiAdd_at (C.b_multiAdd (Y := Y))) γ
  rw [h1] at hc
  have hsuf_ev : C.b (chainAppend γ (.one (-1 + (d + 1)) (f.fn (.one (-1) (C.unit X))))) =
      C.b (chainAppend γ (.one d (f.fn (.one (-1) (C.unit X))))) := by
    rw [show (-1 : Int) + (d + 1) = d from by ring]
  rw [hsuf_ev] at hc
  have h_st_f : sumInner C.b f.fn (chainAppend γ (.one (-1) (C.unit X))) =
      (CHom W Y).add
        (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ)
        ((CHom W Y).neg (sgnMul (chainDeg γ) (CHom W Y) (f.fn γ))) := by
    rw [sumInner_chainAppend C.b f.fn γ (.one (-1) (C.unit X))]
    rw [sumBridge_unit_right C f.fn (isMultiAdd_at f.multiAdd) γ]
    have hunit0 : sumInner C.b (fun τ => f.fn (chainAppend γ τ)) (.one (-1) (C.unit X)) = (CHom W Y).zero := by
      simp only [sumInner]
      rw [C.b_one_unit, show (-1 : Int) + 1 = 0 from by ring]
      simpa only [prependOpt, appendOpt] using f.multiAdd.2 (.some γ) 0 (.nil X)
    rw [hunit0, sgnMul_zero_val, (CHom W Y).add_zero]
  have h_inn_h : sumInner C.b (fun σ => sgnMul (chainDeg σ + (d + 1) + 1) (CHom W Y)
        (f.fn (chainAppend σ (.one (-1) (C.unit X))))) γ =
      sgnMul (chainDeg γ + (d + 1) + 2) (CHom W Y)
        (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ) := by
    have htmp := sumInner_sgnMul_deg C.b (fun e => e + (d + 1) + 1)
      (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ
    rwa [show chainDeg γ + 1 + (d + 1) + 1 = chainDeg γ + (d + 1) + 2 from by ring] at htmp
  rw [h_inn_h, h_st_f]
  simp only [sgnMul_add, sgnMul_neg, ab_neg_add, ab_neg_neg, sgnMul_sgnMul]
  have hk_sgn : ∀ x, sgnMul (chainDeg γ + k + 1) (CHom W Y) x =
      sgnMul (chainDeg γ + (d + 1) + 2) (CHom W Y) x := by
    intro x
    apply sgnMul_congr
    have : (chainDeg γ + k + 1) - (chainDeg γ + (d + 1) + 2) = k - d - 2 := by ring
    omega
  have hc_rhs : sgnMul (chainDeg γ + (d + 1) + 2 + (d + 1) * chainDeg γ) (CHom W Y)
      (C.b (chainAppend γ (.one d (f.fn (.one (-1) (C.unit X)))))) =
      (CHom W Y).neg (sgnMul (d * (chainDeg γ + 1)) (CHom W Y)
        (C.b (chainAppend γ (.one d (f.fn (.one (-1) (C.unit X))))))) := by
    apply sgnMul_neg_congr
    have : (chainDeg γ + (d + 1) + 2 + (d + 1) * chainDeg γ) -
        (d * (chainDeg γ + 1)) = 2 * (chainDeg γ + 1) + 1 := by ring
    omega
  rw [hc_rhs] at hc
  have hcancel_inn :
      (CHom W Y).add
        ((CHom W Y).neg (sgnMul (d + (chainDeg γ + (d + 1) + 2)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ)))
        ((CHom W Y).neg (sgnMul (chainDeg γ + k + 1 + (d + 1)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ))) = (CHom W Y).zero := by
    rw [← ab_neg_add]
    have h0 : (CHom W Y).add
        (sgnMul (d + (chainDeg γ + (d + 1) + 2)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ))
        (sgnMul (chainDeg γ + k + 1 + (d + 1)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ)) = (CHom W Y).zero := by
      apply sgnMul_cancel _ (CHom W Y)
      have : (d + (chainDeg γ + (d + 1) + 2)) - (chainDeg γ + k + 1 + (d + 1)) = d - k + 1 := by ring
      omega
    rw [h0, ab_neg_zero]
  have hf_pos : sgnMul (chainDeg γ + k + 1 + (d + 1 + chainDeg γ)) (CHom W Y) (f.fn γ) = f.fn γ := by
    have hev : (chainDeg γ + k + 1 + (d + 1 + chainDeg γ) - 0) % 2 = 0 := by
      have : chainDeg γ + k + 1 + (d + 1 + chainDeg γ) - 0 =
          2 * chainDeg γ + (k - d) + 2 * d + 2 := by ring
      omega
    rw [sgnMul_congr hev, sgnMul_zero]
  rw [hk_sgn, hf_pos]
  simp only [ab_add_eq, ab_neg_eq, ab_zero_eq] at hc hcancel_inn ⊢
  have hstep :
      sumSuffix d (fun {A} σ => sgnMul (chainDeg σ + (d + 1) + 1) (CHom A Y)
          (f.fn (chainAppend σ (.one (-1) (C.unit X))))) C.b γ +
        -sgnMul (d + (chainDeg γ + (d + 1) + 2)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ) +
        (sgnMul (chainDeg γ + (d + 1) + 2) (CHom W Y)
            (sumSuffix (d + 1) f.fn C.b (chainAppend γ (.one (-1) (C.unit X)))) +
          (-sgnMul (chainDeg γ + k + 1 + (d + 1)) (CHom W Y)
              (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ) + f.fn γ)) =
      (sumSuffix d (fun {A} σ => sgnMul (chainDeg σ + (d + 1) + 1) (CHom A Y)
          (f.fn (chainAppend σ (.one (-1) (C.unit X))))) C.b γ +
        sgnMul (chainDeg γ + (d + 1) + 2) (CHom W Y)
          (sumSuffix (d + 1) f.fn C.b (chainAppend γ (.one (-1) (C.unit X))))) +
      (-sgnMul (d + (chainDeg γ + (d + 1) + 2)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ) +
        -sgnMul (chainDeg γ + k + 1 + (d + 1)) (CHom W Y)
          (sumInner C.b (fun σ => f.fn (chainAppend σ (.one (-1) (C.unit X)))) γ)) +
      f.fn γ := by abel
  rw [hstep, hc, hcancel_inn]
  abel

end OMA.P_mo_249303

theorem OMA.solution : type_of% @OMA.S_mo_249303.main := by
  open OMA.P_mo_249303 in
  constructor
  · intro Obj CHom C
    refine ⟨yHomAbGroup CHom, yDGCategory C, yAInfFunctor C, yEv C, yH C, ?_, ?_, ?_, ?_⟩
    · intro X Y f g
      rfl
    · intro X Y d f
      have hlhs : yEv C ((yDGCategory C).diff (d + 1) f) =
          (CHom X Y).add
            (C.b (.one (-1 + (d + 1)) (f.fn (.one (-1) (C.unit X)))))
            ((CHom X Y).neg (sgnMul (d + 1) (CHom X Y)
              (f.fn (.one (-1 + 1) (C.b (.one (-1) (C.unit X))))))) := by
        simp only [yEv, yDGCategory, yDiff, sumSuffix, sumInner]
      change yEv C ((yDGCategory C).diff (d + 1) f) = C.b (.one d (yEv C f))
      rw [hlhs, C.b_one_unit]
      have hz : f.fn (.one (-1 + 1) (CHom X X).zero) = (CHom X Y).zero :=
        isMultiAddAt_one_zero (isMultiAdd_at f.multiAdd) (-1 + 1)
      rw [hz, sgnMul_zero_val, ab_neg_zero, (CHom X Y).add_zero]
      have hd : (-1 : Int) + (d + 1) = d := by ring
      rw [hd]
      rfl
    · intro X Y d a
      dsimp only [yEv, yAInfFunctor, yMap]
      simp only [yMapFn, chainDeg, chainAppend]
      rw [show d * (-1 + 1) = 0 from by ring, sgnMul_zero, C.b_two_unit_left]
    · intro X Y d f
      dsimp only [yHomAbGroup] at f
      apply yHom_ext
      intro W γ
      dsimp only [yHomAbGroup, yDGCategory, yAInfFunctor, yMap]
      exact yHomotopy_eval C d (d + 1 + 1) (by omega) f γ
  · intro Obj Hom D
    refine ⟨dgToAInfCat D, ?_, ?_, ?_, ?_⟩
    · intro X; rfl
    · intro X Y d x; rfl
    · intro X Y Z d₁ d₂ x y; rfl
    · intro X Y γ hlen; exact dgToAInfB_higher D γ hlen

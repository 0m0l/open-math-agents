import OMAStatements.S_mo_383711
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Complex.AbsMax

namespace OMA.Mo383711

open Set Filter Topology OMA.S_mo_383711

section FormalFirstOrderSplitting

private def infConst (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ) (U : Set Z) (c : ℂ) :
    InfSection S Z m U :=
  ⟨fun q => Ideal.Quotient.mk _ (stalkConst S q.1.1 c),
    fun _ => ⟨univ, S.topo.isOpen_univ, trivial, fun _ => c, S.isReg_const _ c, fun _ _ => rfl⟩⟩

private def infNeg {S : CVarietySpace} {Z : Set S.Carrier} {m : ℕ} {U : Set Z}
    (a : InfSection S Z m U) : InfSection S Z m U :=
  ⟨fun q => -(a.1 q), fun q =>
    let ⟨W, hW, hq, f, hf, he⟩ := a.2 q
    ⟨W, hW, hq, -f, S.isReg_neg W f hf, fun q' hq' => congrArg Neg.neg (he q' hq')⟩⟩

private def infSub {S : CVarietySpace} {Z : Set S.Carrier} {m : ℕ} {U : Set Z}
    (a b : InfSection S Z m U) : InfSection S Z m U :=
  infAdd a (infNeg b)

private def infPow {S : CVarietySpace} {Z : Set S.Carrier} {m : ℕ} {U : Set Z}
    (a : InfSection S Z m U) : ℕ → InfSection S Z m U
  | 0 => infConst S Z m U 1
  | r + 1 => infMul (infPow a r) a

private lemma infPow_val {S : CVarietySpace} {Z : Set S.Carrier} {m : ℕ} {U : Set Z}
    (a : InfSection S Z m U) (r : ℕ) (q : U) : (infPow a r).1 q = (a.1 q) ^ r := by
  induction r with
  | zero => rw [pow_zero]; rfl
  | succ r ih => change (infPow a r).1 q * a.1 q = _; rw [ih, pow_succ]

private def infStep (S : CVarietySpace) (Z : Set S.Carrier) (k : ℕ) (U : Set Z)
    (s : InfSection S Z (k + 2) U) : InfSection S Z (k + 1) U :=
  ⟨fun q => Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (k + 1))) (s.1 q),
    fun q =>
      let ⟨W, hW, hq, f, hf, he⟩ := s.2 q
      ⟨W, hW, hq, f, hf, fun q' hq' =>
        congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (k + 1))))
          (he q' hq')⟩⟩

private def infRes (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ)
    {U V : Set Z} (h : V ⊆ U) (s : InfSection S Z m U) : InfSection S Z m V :=
  ⟨fun q => s.1 ⟨q.1, h q.2⟩,
    fun q =>
      let ⟨W, hW, hq, f, hf, he⟩ := s.2 ⟨q.1, h q.2⟩
      ⟨W, hW, hq, f, hf, fun q' hq' => he ⟨q'.1, h q'.2⟩ hq'⟩⟩

private def formalZero (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z) :
    FormalSection S Z U := formalConst S Z U 0

private def formalOne (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z) :
    FormalSection S Z U := formalConst S Z U 1

private def formalNeg {S : CVarietySpace} {Z : Set S.Carrier} {U : Set Z}
    (a : FormalSection S Z U) : FormalSection S Z U :=
  ⟨fun k => infNeg (a.1 k), fun k q =>
    (map_neg _ ((a.1 (k + 1)).1 q)).trans (congrArg Neg.neg (a.2 k q))⟩

private def formalSub {S : CVarietySpace} {Z : Set S.Carrier} {U : Set Z}
    (a b : FormalSection S Z U) : FormalSection S Z U :=
  formalAdd a (formalNeg b)

private def formalPow {S : CVarietySpace} {Z : Set S.Carrier} {U : Set Z}
    (a : FormalSection S Z U) : ℕ → FormalSection S Z U
  | 0 => formalOne S Z U
  | m + 1 => formalMul (formalPow a m) a

private def formalRes (S : CVarietySpace) (Z : Set S.Carrier)
    {U V : Set Z} (h : V ⊆ U) (s : FormalSection S Z U) : FormalSection S Z V :=
  ⟨fun k => infRes S Z (k + 1) h (s.1 k), fun k q => s.2 k ⟨q.1, h q.2⟩⟩

private lemma pullback_sub {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U)
    (a b : FormalSection S₂ Z₂ U) :
    Φ.pullback U hU (formalSub a b) = formalSub (Φ.pullback U hU a) (Φ.pullback U hU b) := by
  have hneg : formalAdd (Φ.pullback U hU b) (Φ.pullback U hU (formalNeg b)) =
      formalZero S₁ Z₁ (Φ.toEquiv ⁻¹' U) := by
    rw [← Φ.pullback_add]
    change Φ.pullback U hU _ = formalConst S₁ Z₁ _ 0
    rw [← Φ.pullback_const U hU 0]
    congr 1
    exact Subtype.ext (funext fun k => Subtype.ext (funext fun q => add_neg_cancel ((b.1 k).1 q)))
  have hneg_eq : Φ.pullback U hU (formalNeg b) = formalNeg (Φ.pullback U hU b) :=
    Subtype.ext (funext fun k => Subtype.ext (funext fun q =>
      eq_neg_of_add_eq_zero_right
        (congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val hneg) k)) q)))
  rw [formalSub, Φ.pullback_add, hneg_eq]; rfl

private lemma pullback_pow {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U)
    (a : FormalSection S₂ Z₂ U) (m : ℕ) :
    Φ.pullback U hU (formalPow a m) = formalPow (Φ.pullback U hU a) m := by
  induction m with
  | zero => exact Φ.pullback_const U hU 1
  | succ m ih => simp only [formalPow, Φ.pullback_mul, ih]

private lemma pullback_res_eq {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂)
    {U V : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U) (hV : (subTopo S₂ Z₂).IsOpen V)
    (hVU : V ⊆ U) (s : FormalSection S₂ Z₂ U) :
    formalRes S₁ Z₁ (preimage_mono hVU) (Φ.pullback U hU s) =
      Φ.pullback V hV (formalRes S₂ Z₂ hVU s) :=
  Subtype.ext (funext fun k => Subtype.ext (funext fun q =>
    Φ.pullback_restrict U V hU hV hVU s (formalRes S₂ Z₂ hVU s) (fun _ _ => rfl) k q))

private def IsLocPrinNZD (S : CVarietySpace) (Z : Set S.Carrier) : Prop :=
  ∀ p ∈ Z, ∃ (V : Set S.Carrier) (hV : S.topo.IsOpen V), p ∈ V ∧
    ∃ (t : S.Carrier → ℂ) (ht : S.isReg V t),
      (∀ q ∈ V ∩ Z, t q = 0) ∧
      ∀ (q : S.Carrier) (hq : q ∈ V), q ∈ Z →
        idealStalk S Z q = Ideal.span {mkStalk S hV hq t ht} ∧
        ∀ x : regStalk S q, mkStalk S hV hq t ht * x = 0 → x = 0

private lemma evalStalk_mkStalk (S : CVarietySpace) {W : Set S.Carrier} (hW : S.topo.IsOpen W)
    {p : S.Carrier} (hp : p ∈ W) (f : S.Carrier → ℂ) (hf : S.isReg W f) :
    evalStalk S p (mkStalk S hW hp f hf) = f p := rfl

private lemma evalStalk_mul (S : CVarietySpace) (p : S.Carrier) (a b : regStalk S p) :
    evalStalk S p (a * b) = evalStalk S p a * evalStalk S p b := by
  rcases a with ⟨_, _, _, _, _, _, rfl⟩
  rcases b with ⟨_, _, _, _, _, _, rfl⟩
  rfl

private lemma evalStalk_add (S : CVarietySpace) (p : S.Carrier) (a b : regStalk S p) :
    evalStalk S p (a + b) = evalStalk S p a + evalStalk S p b := by
  rcases a with ⟨_, _, _, _, _, _, rfl⟩; rcases b with ⟨_, _, _, _, _, _, rfl⟩; rfl

private lemma evalStalk_neg (S : CVarietySpace) (p : S.Carrier) (a : regStalk S p) :
    evalStalk S p (-a) = -evalStalk S p a := by
  rcases a with ⟨_, _, _, _, _, _, rfl⟩; rfl

private lemma evalStalk_sub (S : CVarietySpace) (p : S.Carrier) (a b : regStalk S p) :
    evalStalk S p (a - b) = evalStalk S p a - evalStalk S p b := by
  rw [sub_eq_add_neg, evalStalk_add, evalStalk_neg, sub_eq_add_neg]

private lemma evalStalk_one (S : CVarietySpace) (p : S.Carrier) :
    evalStalk S p 1 = 1 := rfl

private lemma evalStalk_pow (S : CVarietySpace) (p : S.Carrier) (a : regStalk S p) (m : ℕ) :
    evalStalk S p (a ^ m) = (evalStalk S p a) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, evalStalk_mul, ih, pow_succ]

private lemma evalStalk_eq_zero_of_mem_ideal (S : CVarietySpace) (Z : Set S.Carrier)
    {p : S.Carrier} (hp : p ∈ Z) {a : regStalk S p} (ha : a ∈ idealStalk S Z p) :
    evalStalk S p a = 0 := by
  rcases ha with ⟨W, _, hpW, f, _, hz, heq⟩
  change evalGerm S p a.1 = 0
  rw [heq]; exact hz p ⟨hpW, hp⟩

private lemma mkStalk_eq_of_eqOn_aux {α : Type} [TopologicalSpace α]
    {W₃ : Set α} (hW₃ : IsOpen W₃) {p : α} (hp₃ : p ∈ W₃)
    {f₁ f₂ : α → ℂ} (heq : ∀ q ∈ W₃, f₁ q = f₂ q) :
    (f₁ : Filter.Germ (nhds p) ℂ) = (f₂ : Filter.Germ (nhds p) ℂ) :=
  Filter.Germ.coe_eq.mpr (Filter.mem_of_superset (hW₃.mem_nhds hp₃) heq)

private lemma mkStalk_eq_of_eqOn (S : CVarietySpace) {W₁ W₂ W₃ : Set S.Carrier}
    (hW₁ : S.topo.IsOpen W₁) (hW₂ : S.topo.IsOpen W₂) (hW₃ : S.topo.IsOpen W₃)
    {p : S.Carrier} (hp₁ : p ∈ W₁) (hp₂ : p ∈ W₂) (hp₃ : p ∈ W₃)
    {f₁ f₂ : S.Carrier → ℂ} (hf₁ : S.isReg W₁ f₁) (hf₂ : S.isReg W₂ f₂)
    (heq : ∀ q ∈ W₃, f₁ q = f₂ q) :
    mkStalk S hW₁ hp₁ f₁ hf₁ = mkStalk S hW₂ hp₂ f₂ hf₂ :=
  Subtype.ext (@mkStalk_eq_of_eqOn_aux S.Carrier S.topo W₃ hW₃ p hp₃ f₁ f₂ heq)

private lemma eq_on_open_of_germ_eq_aux {α : Type} [TopologicalSpace α]
    {W₁ W₂ : Set α} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    {p : α} (hp₁ : p ∈ W₁) (hp₂ : p ∈ W₂) {f₁ f₂ : α → ℂ}
    (h : (f₁ : Filter.Germ (nhds p) ℂ) = (f₂ : Filter.Germ (nhds p) ℂ)) :
    ∃ W₃ : Set α, IsOpen W₃ ∧ p ∈ W₃ ∧ W₃ ⊆ W₁ ∩ W₂ ∧ ∀ q ∈ W₃, f₁ q = f₂ q := by
  rcases mem_nhds_iff.mp (Filter.Germ.coe_eq.mp h) with ⟨W₀, hsub, hopen, hp₀⟩
  exact ⟨W₀ ∩ (W₁ ∩ W₂), hopen.inter (hW₁.inter hW₂), ⟨hp₀, hp₁, hp₂⟩,
    inter_subset_right, fun _ hq => hsub hq.1⟩

private lemma eq_on_open_of_stalk_eq (S : CVarietySpace) {W₁ W₂ : Set S.Carrier}
    (hW₁ : S.topo.IsOpen W₁) (hW₂ : S.topo.IsOpen W₂)
    {p : S.Carrier} (hp₁ : p ∈ W₁) (hp₂ : p ∈ W₂)
    {f₁ f₂ : S.Carrier → ℂ} (hf₁ : S.isReg W₁ f₁) (hf₂ : S.isReg W₂ f₂)
    (h : mkStalk S hW₁ hp₁ f₁ hf₁ = mkStalk S hW₂ hp₂ f₂ hf₂) :
    ∃ W₃ : Set S.Carrier, S.topo.IsOpen W₃ ∧ p ∈ W₃ ∧ W₃ ⊆ W₁ ∩ W₂ ∧
      ∀ q ∈ W₃, f₁ q = f₂ q :=
  @eq_on_open_of_germ_eq_aux S.Carrier S.topo W₁ W₂ hW₁ hW₂ p hp₁ hp₂ f₁ f₂
    (congrArg Subtype.val h)

private lemma subTopo_isOpen_iff (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z) :
    (subTopo S Z).IsOpen U ↔
      ∃ W : Set S.Carrier, S.topo.IsOpen W ∧ U = Subtype.val ⁻¹' W := by
  let _ : TopologicalSpace S.Carrier := S.topo
  exact ⟨fun ⟨W, hW, h⟩ => ⟨W, hW, h.symm⟩, fun ⟨W, hW, h⟩ => ⟨W, hW, h.symm⟩⟩

private lemma pi_bot_tendsto_aux {β : ℕ → Type} [tb : ∀ k, TopologicalSpace (β k)]
    (hbot : ∀ k, tb k = ⊥) {α : Type} (v : α → ∀ k, β k)
    (g : ℕ → α) (z : α) :
    Tendsto g atTop (@nhds α (TopologicalSpace.induced v inferInstance) z) ↔
      ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, v (g m) k = v z k := by
  rw [@nhds_induced _ _ inferInstance v z, tendsto_comap_iff, tendsto_pi_nhds]
  refine forall_congr' fun k => ?_
  have hd : DiscreteTopology (β k) := ⟨hbot k⟩
  rw [nhds_discrete, tendsto_pure]; rfl

private lemma induced_pi_bot_tendsto {β : ℕ → Type} {α : Type} (v : α → ∀ k, β k)
    (g : ℕ → α) (z : α) :
    Tendsto g atTop (@nhds α
      (TopologicalSpace.induced v (@Pi.topologicalSpace ℕ β (fun _ => ⊥))) z) ↔
      ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, v (g m) k = v z k :=
  @pi_bot_tendsto_aux β (fun _ => ⊥) (fun _ => rfl) α v g z

private lemma induced_pi_bot_continuous {β₁ β₂ : ℕ → Type} {α₁ α₂ : Type}
    (v₁ : α₁ → ∀ k, β₁ k) (v₂ : α₂ → ∀ k, β₂ k) (F : α₁ → α₂)
    (hcoord : ∀ k : ℕ, ∃ g : β₁ k → β₂ k, ∀ x : α₁, v₂ (F x) k = g (v₁ x k)) :
    @Continuous α₁ α₂
      (TopologicalSpace.induced v₁ (@Pi.topologicalSpace ℕ β₁ (fun _ => ⊥)))
      (TopologicalSpace.induced v₂ (@Pi.topologicalSpace ℕ β₂ (fun _ => ⊥))) F := by
  let t₁ : TopologicalSpace α₁ :=
    TopologicalSpace.induced v₁ (@Pi.topologicalSpace ℕ β₁ (fun _ => ⊥))
  let _ : TopologicalSpace α₁ := t₁
  let _ : ∀ k, TopologicalSpace (β₂ k) := fun _ => ⊥
  refine continuous_induced_rng.mpr (continuous_pi fun k => ?_)
  let _ : ∀ j, TopologicalSpace (β₁ j) := fun _ => ⊥
  rcases hcoord k with ⟨g, hg⟩
  have h1 : @Continuous α₁ (β₁ k) t₁ ⊥ (fun x => v₁ x k) :=
    (@continuous_apply ℕ β₁ (fun _ => ⊥) k).comp
      (@continuous_induced_dom _ _ v₁ (@Pi.topologicalSpace ℕ β₁ (fun _ => ⊥)))
  have h2 : @Continuous (β₁ k) (β₂ k) ⊥ ⊥ g := by
    let _ : TopologicalSpace (β₁ k) := ⊥; let _ : TopologicalSpace (β₂ k) := ⊥
    exact continuous_bot
  have heq : (fun x => (v₂ ∘ F) x k) = g ∘ fun x => v₁ x k := funext hg
  rw [heq]
  exact @Continuous.comp _ _ _ t₁ ⊥ ⊥ _ _ h2 h1

private def isTopNilpotent (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z)
    (a : FormalSection S Z U) : Prop :=
  Tendsto (fun m : ℕ => formalPow a m) atTop (@nhds _ (formalTopo S Z U) (formalZero S Z U))

private lemma formal_proj_zero (S : CVarietySpace) (Z : Set S.Carrier) {U : Set Z}
    (a : FormalSection S Z U) (k : ℕ) (q : U) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_pos k)) ((a.1 k).1 q) =
      (a.1 0).1 q := by
  induction k with
  | zero => rcases Quotient.exists_rep ((a.1 0).1 q) with ⟨x, hx⟩; rw [← hx]; rfl
  | succ k ih =>
    rw [← ih, ← a.2 k q]
    rcases Quotient.exists_rep ((a.1 (k + 1)).1 q) with ⟨x, hx⟩; rw [← hx]; rfl

private lemma isTopNilpotent_iff (S : CVarietySpace) (Z : Set S.Carrier)
    {U : Set Z} (hU : (subTopo S Z).IsOpen U) (a : FormalSection S Z U) :
    isTopNilpotent S Z U a ↔ a.1 0 = infConst S Z 1 U 0 := by
  have hpow : ∀ (k m : ℕ) (q : U), ((formalPow a m).1 k).1 q = ((a.1 k).1 q) ^ m :=
    fun k m q => by
      induction m with
      | zero => rw [pow_zero]; rfl
      | succ m ih =>
        exact (congrArg (· * (a.1 k).1 q) ih).trans (pow_succ ((a.1 k).1 q) m).symm
  have htd := induced_pi_bot_tendsto (β := fun k => InfSection S Z (k + 1) U)
    (α := FormalSection S Z U) Subtype.val (fun m => formalPow a m) (formalZero S Z U)
  change Tendsto _ _ _ ↔ _
  rw [htd]
  constructor
  · intro h
    rcases (h 0).exists with ⟨m, hm⟩
    rcases (subTopo_isOpen_iff S Z U).mp hU with ⟨WU, hWU, rfl⟩
    apply Subtype.ext; funext q
    rcases (a.1 0).2 q with ⟨W, hW, hqW, f, hf, he⟩
    have hvan : ∀ r ∈ (W ∩ WU) ∩ Z, f r = 0 := by
      rintro r ⟨⟨hrW, hrU⟩, hrZ⟩
      let q' : (Subtype.val ⁻¹' WU : Set Z) := ⟨⟨r, hrZ⟩, hrU⟩
      have h0 : ((a.1 0).1 q') ^ m = 0 := by
        rw [← hpow 0 m q']
        exact congrFun (congrArg Subtype.val hm) q'
      rw [he q' hrW, ← map_pow] at h0
      have hmem : (mkStalk S hW hrW f hf) ^ m ∈ idealStalk S Z r := by
        simpa only [zero_add, pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hev := evalStalk_eq_zero_of_mem_ideal S Z hrZ hmem
      rw [evalStalk_pow, evalStalk_mkStalk] at hev
      exact eq_zero_of_pow_eq_zero hev
    change (a.1 0).1 q = 0
    rw [he q hqW, Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one]
    exact ⟨W ∩ WU, S.topo.isOpen_inter W WU hW hWU, ⟨hqW, q.2⟩, f,
      S.isReg_mono W _ f inter_subset_left hf, hvan, rfl⟩
  · intro h0 k
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun m hm => Subtype.ext (funext fun q => ?_)⟩
    rw [hpow k m q]
    rcases Quotient.exists_rep ((a.1 k).1 q) with ⟨x, hx⟩
    have hfac := formal_proj_zero S Z a k q
    rw [h0] at hfac
    have hx0 : Ideal.Quotient.mk ((idealStalk S Z q.1.1) ^ 1) x = 0 := by
      have hf' : Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (I := idealStalk S Z q.1.1) (Nat.succ_pos k))
          (Ideal.Quotient.mk ((idealStalk S Z q.1.1) ^ (k + 1)) x) = 0 :=
        (congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_pos k))) hx).trans hfac
      exact hf'
    have hxI : x ∈ idealStalk S Z q.1.1 := by
      simpa only [zero_add, pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hx0
    change ((a.1 k).1 q) ^ m = 0
    rw [← hx]
    exact (map_pow (Ideal.Quotient.mk ((idealStalk S Z q.1.1) ^ (k + 1))) x m).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hxI m)))

private def isLocNilSq (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z)
    (a : FormalSection S Z U) : Prop :=
  ∀ q : U, ∃ (U' : Set Z), (subTopo S Z).IsOpen U' ∧ ∃ (hsub : U' ⊆ U),
    q.1 ∈ U' ∧ ∃ b c : FormalSection S Z U',
      isTopNilpotent S Z U' b ∧ isTopNilpotent S Z U' c ∧
      formalRes S Z hsub a = formalMul b c

private def liftRegFormal (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z)
    {W : Set S.Carrier} (hW : S.topo.IsOpen W) (hUW : ∀ q : U, q.1.1 ∈ W)
    (f : S.Carrier → ℂ) (hf : S.isReg W f) : FormalSection S Z U :=
  ⟨fun _ => ⟨fun q => Ideal.Quotient.mk _ (mkStalk S hW (hUW q) f hf),
      fun q => ⟨W, hW, hUW q, f, hf, fun _ _ => rfl⟩⟩,
    fun _ _ => rfl⟩

private lemma nzd_cancel_mod_pow {R : Type} [CommRing R] {t : R}
    (hnzd : ∀ x : R, t * x = 0 → x = 0) {I : Ideal R} (hI : I = Ideal.span {t})
    (m : ℕ) {x y : R} (h : t * x - t * y ∈ I ^ (m + 1)) : x - y ∈ I ^ m := by
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  rcases h with ⟨z, hz⟩
  refine ⟨z, sub_eq_zero.mp (hnzd _ ?_)⟩
  have h1 : t * (x - y - t ^ m * z) = t * x - t * y - t ^ (m + 1) * z := by
    rw [pow_succ']; ring
  rw [h1, hz, sub_self]

private lemma isLocNilSq_iff (S : CVarietySpace) (Z : Set S.Carrier)
    (hLP : IsLocPrinNZD S Z) {U : Set Z} (hU : (subTopo S Z).IsOpen U)
    (a : FormalSection S Z U) :
    isLocNilSq S Z U a ↔ a.1 1 = infConst S Z 2 U 0 := by
  constructor
  · intro h
    apply Subtype.ext; funext q
    rcases h q with ⟨U', hU', _, hq', b, c, hb, hc, heq⟩
    have hb0 := (isTopNilpotent_iff S Z hU' b).mp hb
    have hc0 := (isTopNilpotent_iff S Z hU' c).mp hc
    let q' : U' := ⟨q.1, hq'⟩
    have hval : (a.1 1).1 q = ((b.1 1).1 q') * ((c.1 1).1 q') :=
      congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val heq) 1)) q'
    rcases Quotient.exists_rep ((b.1 1).1 q') with ⟨xb, hxb⟩
    rcases Quotient.exists_rep ((c.1 1).1 q') with ⟨xc, hxc⟩
    have hxbI : xb ∈ idealStalk S Z q.1.1 := by
      have hf := formal_proj_zero S Z b 1 q'; rw [hb0, ← hxb] at hf
      have hf' : Ideal.Quotient.mk ((idealStalk S Z q.1.1) ^ 1) xb = 0 := hf
      simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hf'
    have hxcI : xc ∈ idealStalk S Z q.1.1 := by
      have hf := formal_proj_zero S Z c 1 q'; rw [hc0, ← hxc] at hf
      have hf' : Ideal.Quotient.mk ((idealStalk S Z q.1.1) ^ 1) xc = 0 := hf
      simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hf'
    change (a.1 1).1 q = 0
    rw [hval, ← hxb, ← hxc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul hxbI hxcI)
  · intro ha1 q
    rcases hLP q.1.1 q.1.2 with ⟨V, hV, hqV, t, ht, hvt, hgen⟩
    let U' : Set Z := U ∩ Subtype.val ⁻¹' V
    have hU' : (subTopo S Z).IsOpen U' :=
      (subTopo S Z).isOpen_inter _ _ hU ((subTopo_isOpen_iff S Z _).mpr ⟨V, hV, rfl⟩)
    let a' := formalRes S Z (inter_subset_left : U' ⊆ U) a
    have ha'1 : ∀ p : U', (a'.1 1).1 p = 0 := fun p =>
      congrFun (congrArg Subtype.val ha1) ⟨p.1, p.2.1⟩
    have ha'0 : ∀ p : U', (a'.1 0).1 p = 0 := fun p => by rw [← a'.2 0 p, ha'1 p]; rfl
    let b := liftRegFormal S Z U' hV (fun p => p.2.2) t ht
    have hb0 : b.1 0 = infConst S Z 1 U' 0 := Subtype.ext (funext fun p => by
      change Ideal.Quotient.mk _ (mkStalk S hV p.2.2 t ht) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one]
      exact ⟨V, hV, p.2.2, t, ht, hvt, rfl⟩)
    have hex : ∀ (k : ℕ) (p : U'), ∃ y : regStalk S p.1.1,
        (a'.1 (k + 1)).1 p = Ideal.Quotient.mk _ (mkStalk S hV p.2.2 t ht * y) := by
      intro k p
      rcases Quotient.exists_rep ((a'.1 (k + 1)).1 p) with ⟨x, hx⟩
      have hf := formal_proj_zero S Z a' (k + 1) p; rw [ha'0 p, ← hx] at hf
      have hf' : Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ 1) x = 0 := hf
      have hxI : x ∈ idealStalk S Z p.1.1 := by
        simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hf'
      rw [(hgen p.1.1 p.2.2 p.1.2).1, Ideal.mem_span_singleton] at hxI
      rcases hxI with ⟨y, rfl⟩; exact ⟨y, hx.symm⟩
    have huniq : ∀ (k : ℕ) (p : U') (y₁ y₂ : regStalk S p.1.1),
        (Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ (k + 2))
          (mkStalk S hV p.2.2 t ht * y₁)) =
        (Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ (k + 2))
          (mkStalk S hV p.2.2 t ht * y₂)) →
        (Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ (k + 1)) y₁) =
        (Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ (k + 1)) y₂) := fun k p _ _ he => by
      rw [Ideal.Quotient.eq] at he ⊢
      exact nzd_cancel_mod_pow (hgen p.1.1 p.2.2 p.1.2).2 (hgen p.1.1 p.2.2 p.1.2).1 (k + 1) he
    let cfun : ∀ k : ℕ, InfSection S Z (k + 1) U' := fun k =>
      ⟨fun p => Ideal.Quotient.mk _ (Classical.choose (hex k p)),
        fun p => by
          rcases (a'.1 (k + 1)).2 p with ⟨W, hW, hpW, f, hf, hef⟩
          have hf0 := formal_proj_zero S Z a' (k + 1) p; rw [ha'0 p, hef p hpW] at hf0
          have hf0' : Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ 1)
              (mkStalk S hW hpW f hf) = 0 := hf0
          have hfI : mkStalk S hW hpW f hf ∈ idealStalk S Z p.1.1 := by
            simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hf0'
          rw [(hgen p.1.1 p.2.2 p.1.2).1, Ideal.mem_span_singleton] at hfI
          rcases hfI with ⟨⟨_, Wg, hWg, hpg, g, hg, rfl⟩, hfg⟩
          rcases eq_on_open_of_stalk_eq S hW (S.topo.isOpen_inter V Wg hV hWg)
            hpW ⟨p.2.2, hpg⟩ hf
            (S.isReg_mul _ _ _ (S.isReg_mono V _ t inter_subset_left ht)
              (S.isReg_mono Wg _ g inter_subset_right hg)) hfg with ⟨W₃, hW₃, hp₃, hsub₃, heq₃⟩
          have hg₃ := S.isReg_mono Wg W₃ g (fun r hr => (hsub₃ hr).2.2) hg
          refine ⟨W₃, hW₃, hp₃, g, hg₃, fun p' hp' => huniq k p' _ _ ?_⟩
          rw [← Classical.choose_spec (hex k p'), hef p' (hsub₃ hp').1]; congr 1
          exact mkStalk_eq_of_eqOn S hW (S.topo.isOpen_inter V W₃ hV hW₃) hW₃
            (hsub₃ hp').1 ⟨p'.2.2, hp'⟩ hp' hf
            (S.isReg_mul _ _ _ (S.isReg_mono V _ t inter_subset_left ht)
              (S.isReg_mono W₃ _ g inter_subset_right hg₃)) heq₃⟩
    let c : FormalSection S Z U' := ⟨cfun, fun k p => huniq k p _ _ (by
      have h1 : (a'.1 (k + 2)).1 p =
          Ideal.Quotient.mk _ (mkStalk S hV p.2.2 t ht * Classical.choose (hex (k + 1) p)) :=
        Classical.choose_spec (hex (k + 1) p)
      have h2 := Classical.choose_spec (hex k p)
      have hst : Ideal.Quotient.factor _ ((a'.1 (k + 2)).1 p) = (a'.1 (k + 1)).1 p :=
        a'.2 (k + 1) p
      have h3 : (Ideal.Quotient.mk ((idealStalk S Z p.1.1) ^ (k + 2))
          (mkStalk S hV p.2.2 t ht * Classical.choose (hex (k + 1) p))) = (a'.1 (k + 1)).1 p :=
        (congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (k + 2))))
          h1.symm).trans hst
      exact h3.trans h2)⟩
    have hc0 : c.1 0 = infConst S Z 1 U' 0 := Subtype.ext (funext fun p =>
      huniq 0 p _ (stalkConst S p.1.1 0) (by
        have h0m : mkStalk S hV p.2.2 t ht * stalkConst S p.1.1 0 = 0 := mul_zero _
        rw [h0m, ← Classical.choose_spec (hex 0 p), ha'1 p]; rfl))
    have hbc : a' = formalMul b c := Subtype.ext (funext fun k => Subtype.ext (funext fun p => by
      rw [← a'.2 k p, Classical.choose_spec (hex k p)]; rfl))
    exact ⟨U', hU', inter_subset_left, ⟨q.2, hqV⟩, b, c,
      (isTopNilpotent_iff S Z hU' b).mpr hb0, (isTopNilpotent_iff S Z hU' c).mpr hc0, hbc⟩

private lemma pullback_nilpotent_iff {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U) (a : FormalSection S₂ Z₂ U) :
    isTopNilpotent S₁ Z₁ (Φ.toEquiv ⁻¹' U) (Φ.pullback U hU a) ↔
      isTopNilpotent S₂ Z₂ U a := by
  constructor
  · intro h
    have hz : (Φ.pullback U hU).symm (formalZero S₁ Z₁ (Φ.toEquiv ⁻¹' U)) =
        formalZero S₂ Z₂ U := (Φ.pullback U hU).symm_apply_eq.mpr (Φ.pullback_const U hU 0).symm
    have hc := (@Continuous.tendsto _ _ (formalTopo S₁ Z₁ (Φ.toEquiv ⁻¹' U))
      (formalTopo S₂ Z₂ U) (Φ.pullback U hU).symm (Φ.continuous_pullback_symm U hU) _).comp h
    rw [hz] at hc
    exact hc.congr fun m => by
      simp only [Function.comp_def, ← pullback_pow Φ hU, Equiv.symm_apply_apply]
  · intro h
    have hc := (@Continuous.tendsto _ _ (formalTopo S₂ Z₂ U)
      (formalTopo S₁ Z₁ (Φ.toEquiv ⁻¹' U)) (Φ.pullback U hU)
      (Φ.continuous_pullback U hU) _).comp h
    rw [show Φ.pullback U hU (formalZero S₂ Z₂ U) = formalZero S₁ Z₁ _ from
      Φ.pullback_const U hU 0] at hc
    exact hc.congr fun m => by simp only [Function.comp_def, pullback_pow Φ hU]

private lemma preimage_open {S₁ S₂ : CVarietySpace} {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    {f : Z₁ → Z₂} (hf : @Continuous Z₁ Z₂ (subTopo S₁ Z₁) (subTopo S₂ Z₂) f)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U) :
    (subTopo S₁ Z₁).IsOpen (f ⁻¹' U) :=
  @IsOpen.preimage Z₁ Z₂ (subTopo S₁ Z₁) (subTopo S₂ Z₂) f hf U hU

private def symm_formalCompletionIso {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) :
    FormalCompletionIso S₂ Z₂ S₁ Z₁ where
  toEquiv := Φ.toEquiv.symm
  continuous_toFun := Φ.continuous_invFun
  continuous_invFun := Φ.continuous_toFun
  pullback U hU :=
    let U₂ : Set Z₂ := Φ.toEquiv.symm ⁻¹' U
    have hsub₁ : Φ.toEquiv ⁻¹' U₂ ⊆ U := fun _ hx => by simpa [U₂] using hx
    have hsub₂ : U ⊆ Φ.toEquiv ⁻¹' U₂ := fun _ hx => by simpa [U₂] using hx
    let eqU : FormalSection S₁ Z₁ U ≃ FormalSection S₁ Z₁ (Φ.toEquiv ⁻¹' U₂) :=
      { toFun := formalRes S₁ Z₁ hsub₁
        invFun := formalRes S₁ Z₁ hsub₂
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    eqU.trans (Φ.pullback U₂ (preimage_open Φ.continuous_invFun hU)).symm
  pullback_add U hU a b := by
    apply (Φ.pullback _ (preimage_open Φ.continuous_invFun hU)).injective
    simp only [Equiv.trans_apply, Φ.pullback_add, Equiv.apply_symm_apply]; rfl
  pullback_mul U hU a b := by
    apply (Φ.pullback _ (preimage_open Φ.continuous_invFun hU)).injective
    simp only [Equiv.trans_apply, Φ.pullback_mul, Equiv.apply_symm_apply]; rfl
  pullback_const U hU c := by
    apply (Φ.pullback _ (preimage_open Φ.continuous_invFun hU)).injective
    simp only [Equiv.trans_apply, Φ.pullback_const, Equiv.apply_symm_apply]; rfl
  continuous_pullback U hU := by
    let U₂ : Set Z₂ := Φ.toEquiv.symm ⁻¹' U
    have hsub₁ : Φ.toEquiv ⁻¹' U₂ ⊆ U := fun _ hx => by simpa [U₂] using hx
    refine @Continuous.comp _ _ _ (formalTopo S₁ Z₁ U)
      (formalTopo S₁ Z₁ (Φ.toEquiv ⁻¹' U₂)) (formalTopo S₂ Z₂ U₂) _ _
      (Φ.continuous_pullback_symm U₂ (preimage_open Φ.continuous_invFun hU)) ?_
    exact induced_pi_bot_continuous (β₁ := fun k => InfSection S₁ Z₁ (k + 1) U)
      (β₂ := fun k => InfSection S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' U₂))
      Subtype.val Subtype.val (formalRes S₁ Z₁ hsub₁)
      fun k => ⟨infRes S₁ Z₁ (k + 1) hsub₁, fun _ => rfl⟩
  continuous_pullback_symm U hU := by
    let U₂ : Set Z₂ := Φ.toEquiv.symm ⁻¹' U
    have hsub₂ : U ⊆ Φ.toEquiv ⁻¹' U₂ := fun _ hx => by simpa [U₂] using hx
    have hc1 := Φ.continuous_pullback U₂ (preimage_open Φ.continuous_invFun hU)
    have hc2 : @Continuous (FormalSection S₁ Z₁ (Φ.toEquiv ⁻¹' U₂)) (FormalSection S₁ Z₁ U)
        (formalTopo S₁ Z₁ (Φ.toEquiv ⁻¹' U₂)) (formalTopo S₁ Z₁ U) (formalRes S₁ Z₁ hsub₂) :=
      induced_pi_bot_continuous
        (β₁ := fun k => InfSection S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' U₂))
        (β₂ := fun k => InfSection S₁ Z₁ (k + 1) U)
        Subtype.val Subtype.val (formalRes S₁ Z₁ hsub₂)
        fun k => ⟨infRes S₁ Z₁ (k + 1) hsub₂, fun _ => rfl⟩
    exact @Continuous.comp _ _ _ (formalTopo S₂ Z₂ U₂)
      (formalTopo S₁ Z₁ (Φ.toEquiv ⁻¹' U₂)) (formalTopo S₁ Z₁ U) _ _ hc2 hc1
  pullback_restrict U V hU hV hVU s t hts k q := by
    have hteq : t = formalRes S₁ Z₁ hVU s :=
      Subtype.ext (funext fun j => Subtype.ext (funext fun r => hts j r))
    subst hteq
    have hU₂ := preimage_open Φ.continuous_invFun hU
    have hV₂ := preimage_open Φ.continuous_invFun hV
    suffices h : formalRes S₂ Z₂ (preimage_mono hVU)
        ((Φ.pullback _ hU₂).symm (formalRes S₁ Z₁ (fun _ hx => by simpa using hx) s)) =
        (Φ.pullback _ hV₂).symm (formalRes S₁ Z₁ (fun _ hx => by simpa using hx)
          (formalRes S₁ Z₁ hVU s)) from
      congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val h) k)) q
    apply (Φ.pullback _ hV₂).injective
    rw [← pullback_res_eq Φ hU₂ hV₂ (preimage_mono hVU),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl

private lemma pullback_locNilSq {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U) {a : FormalSection S₂ Z₂ U}
    (h : isLocNilSq S₂ Z₂ U a) :
    isLocNilSq S₁ Z₁ (Φ.toEquiv ⁻¹' U) (Φ.pullback U hU a) := by
  intro q₁
  rcases h ⟨Φ.toEquiv q₁.1, q₁.2⟩ with ⟨U₂, hU₂, hsub₂, hq₂, b₂, c₂, hb₂, hc₂, heq₂⟩
  refine ⟨Φ.toEquiv ⁻¹' U₂, preimage_open Φ.continuous_toFun hU₂, preimage_mono hsub₂, hq₂,
    Φ.pullback U₂ hU₂ b₂, Φ.pullback U₂ hU₂ c₂,
    (pullback_nilpotent_iff Φ hU₂ b₂).mpr hb₂,
    (pullback_nilpotent_iff Φ hU₂ c₂).mpr hc₂, ?_⟩
  rw [pullback_res_eq Φ hU hU₂ hsub₂ a, heq₂, Φ.pullback_mul]

private structure FirstOrderRetraction (S : CVarietySpace) (Z : Set S.Carrier) where
  app : ∀ (U : Set Z), (subTopo S Z).IsOpen U → InfSection S Z 1 U → InfSection S Z 2 U
  map_add : ∀ U hU a b, app U hU (infAdd a b) = infAdd (app U hU a) (app U hU b)
  map_mul : ∀ U hU a b, app U hU (infMul a b) = infMul (app U hU a) (app U hU b)
  map_const : ∀ U hU (c : ℂ), app U hU (infConst S Z 1 U c) = infConst S Z 2 U c
  step : ∀ U hU s, infStep S Z 0 U (app U hU s) = s
  res : ∀ U V hU hV (hVU : V ⊆ U) s,
    infRes S Z 2 hVU (app U hU s) = app V hV (infRes S Z 1 hVU s)

private lemma exists_local_formal_lift (S : CVarietySpace) (Z : Set S.Carrier) (k : ℕ)
    {U : Set Z} (hU : (subTopo S Z).IsOpen U) (s : InfSection S Z (k + 1) U) (q : U) :
    ∃ (U' : Set Z), (subTopo S Z).IsOpen U' ∧ ∃ (hsub : U' ⊆ U),
      q.1 ∈ U' ∧ ∃ a : FormalSection S Z U', a.1 k = infRes S Z (k + 1) hsub s := by
  rcases s.2 q with ⟨W, hW, hqW, f, hf, he⟩
  let U' : Set Z := U ∩ Subtype.val ⁻¹' W
  refine ⟨U', (subTopo S Z).isOpen_inter _ _ hU ((subTopo_isOpen_iff S Z _).mpr ⟨W, hW, rfl⟩),
    inter_subset_left, ⟨q.2, hqW⟩, liftRegFormal S Z U' hW (fun p => p.2.2) f hf,
    Subtype.ext (funext fun p => (he ⟨p.1, p.2.1⟩ p.2.2).symm)⟩

private lemma isInfSection_of_local (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ)
    {U : Set Z} (val : ∀ q : U, InfStalk S Z m q.1.1)
    (hloc : ∀ q : U, ∃ (U' : Set Z), (subTopo S Z).IsOpen U' ∧ ∃ (hsub : U' ⊆ U),
      q.1 ∈ U' ∧ ∃ s' : InfSection S Z m U',
        ∀ p : U', val ⟨p.1, hsub p.2⟩ = s'.1 p) :
    IsInfSection S Z m U val := by
  intro q
  rcases hloc q with ⟨U', hU', hsub, hq', s', hs'⟩
  rcases (subTopo_isOpen_iff S Z U').mp hU' with ⟨WU, hWU, hUeq⟩
  rcases s'.2 ⟨q.1, hq'⟩ with ⟨W, hW, hqW, f, hf, hef⟩
  have hqWU : q.1.1 ∈ WU := by change q.1 ∈ Subtype.val ⁻¹' WU; rwa [← hUeq]
  refine ⟨W ∩ WU, S.topo.isOpen_inter W WU hW hWU, ⟨hqW, hqWU⟩, f,
    S.isReg_mono W _ f inter_subset_left hf, fun q' hq'' => ?_⟩
  have hq'U' : q'.1 ∈ U' := by rw [hUeq]; exact hq''.2
  exact (hs' ⟨q'.1, hq'U'⟩).trans (hef ⟨q'.1, hq'U'⟩ hq''.1)

private noncomputable def descendVal {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) (k : ℕ)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U)
    (s : InfSection S₂ Z₂ (k + 1) U) (q : Φ.toEquiv ⁻¹' U) :
    InfStalk S₁ Z₁ (k + 1) q.1.1 :=
  let h := exists_local_formal_lift S₂ Z₂ k hU s ⟨Φ.toEquiv q.1, q.2⟩
  let hV := (Classical.choose_spec h).1
  let h2 := (Classical.choose_spec h).2
  ((Φ.pullback _ hV (Classical.choose (Classical.choose_spec h2).2)).1 k).1
    ⟨q.1, (Classical.choose_spec h2).1⟩

private lemma descendVal_eq {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) {k : ℕ}
    (hker : ∀ (V : Set Z₂) (hV : (subTopo S₂ Z₂).IsOpen V) (a : FormalSection S₂ Z₂ V),
      a.1 k = infConst S₂ Z₂ (k + 1) V 0 →
      (Φ.pullback V hV a).1 k = infConst S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' V) 0)
    {U V : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U) (hV : (subTopo S₂ Z₂).IsOpen V)
    (hs : V ⊆ U) (s : InfSection S₂ Z₂ (k + 1) U) (a : FormalSection S₂ Z₂ V)
    (ha : a.1 k = infRes S₂ Z₂ (k + 1) hs s)
    (q : Φ.toEquiv ⁻¹' U) (hq : Φ.toEquiv q.1 ∈ V) :
    descendVal Φ k hU s q = ((Φ.pullback V hV a).1 k).1 ⟨q.1, hq⟩ := by
  let h := exists_local_formal_lift S₂ Z₂ k hU s ⟨Φ.toEquiv q.1, q.2⟩
  let V₁ := Classical.choose h
  let hV₁ := (Classical.choose_spec h).1
  let h2 := (Classical.choose_spec h).2
  let hs₁ := Classical.choose h2
  let hq₁ := (Classical.choose_spec h2).1
  let a₁ := Classical.choose (Classical.choose_spec h2).2
  have ha₁ : a₁.1 k = infRes S₂ Z₂ (k + 1) hs₁ s :=
    Classical.choose_spec (Classical.choose_spec h2).2
  let W := V₁ ∩ V
  have hW : (subTopo S₂ Z₂).IsOpen W := (subTopo S₂ Z₂).isOpen_inter V₁ V hV₁ hV
  let d := formalSub (formalRes S₂ Z₂ (inter_subset_left : W ⊆ V₁) a₁)
    (formalRes S₂ Z₂ (inter_subset_right : W ⊆ V) a)
  have hd0 : d.1 k = infConst S₂ Z₂ (k + 1) W 0 := Subtype.ext (funext fun p => by
    have e₁ : (a₁.1 k).1 ⟨p.1, p.2.1⟩ = s.1 ⟨p.1, hs₁ p.2.1⟩ :=
      congrFun (congrArg Subtype.val ha₁) ⟨p.1, p.2.1⟩
    have e₂ : (a.1 k).1 ⟨p.1, p.2.2⟩ = s.1 ⟨p.1, hs p.2.2⟩ :=
      congrFun (congrArg Subtype.val ha) ⟨p.1, p.2.2⟩
    have e₁₂ : (a₁.1 k).1 ⟨p.1, p.2.1⟩ = (a.1 k).1 ⟨p.1, p.2.2⟩ := e₁.trans e₂.symm
    exact (congrArg (· + -((a.1 k).1 ⟨p.1, p.2.2⟩)) e₁₂).trans (add_neg_cancel _))
  have hp0 : ((Φ.pullback W hW d).1 k).1 ⟨q.1, hq₁, hq⟩ = 0 :=
    congrFun (congrArg Subtype.val (hker W hW d hd0)) ⟨q.1, hq₁, hq⟩
  have hr : Φ.pullback W hW d = formalSub
      (formalRes S₁ Z₁ (preimage_mono (inter_subset_left : W ⊆ V₁)) (Φ.pullback V₁ hV₁ a₁))
      (formalRes S₁ Z₁ (preimage_mono (inter_subset_right : W ⊆ V)) (Φ.pullback V hV a)) := by
    dsimp only [d]
    rw [pullback_sub Φ hW,
      pullback_res_eq Φ hV₁ hW (inter_subset_left : W ⊆ V₁) a₁,
      pullback_res_eq Φ hV hW (inter_subset_right : W ⊆ V) a]
  rw [hr] at hp0
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hp0)

private noncomputable def descendMap {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) {k : ℕ}
    (hker : ∀ (V : Set Z₂) (hV : (subTopo S₂ Z₂).IsOpen V) (a : FormalSection S₂ Z₂ V),
      a.1 k = infConst S₂ Z₂ (k + 1) V 0 →
      (Φ.pullback V hV a).1 k = infConst S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' V) 0)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U)
    (s : InfSection S₂ Z₂ (k + 1) U) : InfSection S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' U) :=
  ⟨descendVal Φ k hU s, isInfSection_of_local S₁ Z₁ (k + 1) _ fun q => by
    rcases exists_local_formal_lift S₂ Z₂ k hU s ⟨Φ.toEquiv q.1, q.2⟩ with
      ⟨V, hV, hs, hq, a, ha⟩
    exact ⟨Φ.toEquiv ⁻¹' V, preimage_open Φ.continuous_toFun hV, preimage_mono hs, hq,
      (Φ.pullback V hV a).1 k,
      fun p => descendVal_eq Φ hker hU hV hs s a ha ⟨p.1, hs p.2⟩ p.2⟩⟩

private lemma descendMap_add {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) {k : ℕ}
    (hker : ∀ (V : Set Z₂) (hV : (subTopo S₂ Z₂).IsOpen V) (a : FormalSection S₂ Z₂ V),
      a.1 k = infConst S₂ Z₂ (k + 1) V 0 →
      (Φ.pullback V hV a).1 k = infConst S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' V) 0)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U)
    (s₁ s₂ : InfSection S₂ Z₂ (k + 1) U) :
    descendMap Φ hker hU (infAdd s₁ s₂) =
      infAdd (descendMap Φ hker hU s₁) (descendMap Φ hker hU s₂) :=
  Subtype.ext (funext fun q => by
    rcases exists_local_formal_lift S₂ Z₂ k hU s₁ ⟨Φ.toEquiv q.1, q.2⟩ with
      ⟨V₁, hV₁, hs₁, hq₁, a₁, ha₁⟩
    rcases exists_local_formal_lift S₂ Z₂ k hU s₂ ⟨Φ.toEquiv q.1, q.2⟩ with
      ⟨V₂, hV₂, hs₂, hq₂, a₂, ha₂⟩
    let V := V₁ ∩ V₂
    have hV : (subTopo S₂ Z₂).IsOpen V := (subTopo S₂ Z₂).isOpen_inter V₁ V₂ hV₁ hV₂
    let b₁ := formalRes S₂ Z₂ (inter_subset_left : V ⊆ V₁) a₁
    let b₂ := formalRes S₂ Z₂ (inter_subset_right : V ⊆ V₂) a₂
    have hsum : (formalAdd b₁ b₂).1 k =
        infRes S₂ Z₂ (k + 1) (inter_subset_left.trans hs₁) (infAdd s₁ s₂) :=
      Subtype.ext (funext fun p => congrArg₂ (· + ·)
        (congrFun (congrArg Subtype.val ha₁) ⟨p.1, p.2.1⟩)
        (congrFun (congrArg Subtype.val ha₂) ⟨p.1, p.2.2⟩))
    have hb₁ : b₁.1 k = infRes S₂ Z₂ (k + 1) (inter_subset_left.trans hs₁) s₁ :=
      Subtype.ext (funext fun p => congrFun (congrArg Subtype.val ha₁) ⟨p.1, p.2.1⟩)
    have hb₂ : b₂.1 k = infRes S₂ Z₂ (k + 1) (inter_subset_right.trans hs₂) s₂ :=
      Subtype.ext (funext fun p => congrFun (congrArg Subtype.val ha₂) ⟨p.1, p.2.2⟩)
    change descendVal Φ k hU (infAdd s₁ s₂) q = descendVal Φ k hU s₁ q + descendVal Φ k hU s₂ q
    rw [descendVal_eq Φ hker hU hV _ (infAdd s₁ s₂) (formalAdd b₁ b₂) hsum q ⟨hq₁, hq₂⟩,
      descendVal_eq Φ hker hU hV _ s₁ b₁ hb₁ q ⟨hq₁, hq₂⟩,
      descendVal_eq Φ hker hU hV _ s₂ b₂ hb₂ q ⟨hq₁, hq₂⟩, Φ.pullback_add]; rfl)

private lemma descendMap_mul {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂) {k : ℕ}
    (hker : ∀ (V : Set Z₂) (hV : (subTopo S₂ Z₂).IsOpen V) (a : FormalSection S₂ Z₂ V),
      a.1 k = infConst S₂ Z₂ (k + 1) V 0 →
      (Φ.pullback V hV a).1 k = infConst S₁ Z₁ (k + 1) (Φ.toEquiv ⁻¹' V) 0)
    {U : Set Z₂} (hU : (subTopo S₂ Z₂).IsOpen U)
    (s₁ s₂ : InfSection S₂ Z₂ (k + 1) U) :
    descendMap Φ hker hU (infMul s₁ s₂) =
      infMul (descendMap Φ hker hU s₁) (descendMap Φ hker hU s₂) :=
  Subtype.ext (funext fun q => by
    rcases exists_local_formal_lift S₂ Z₂ k hU s₁ ⟨Φ.toEquiv q.1, q.2⟩ with
      ⟨V₁, hV₁, hs₁, hq₁, a₁, ha₁⟩
    rcases exists_local_formal_lift S₂ Z₂ k hU s₂ ⟨Φ.toEquiv q.1, q.2⟩ with
      ⟨V₂, hV₂, hs₂, hq₂, a₂, ha₂⟩
    let V := V₁ ∩ V₂
    have hV : (subTopo S₂ Z₂).IsOpen V := (subTopo S₂ Z₂).isOpen_inter V₁ V₂ hV₁ hV₂
    let b₁ := formalRes S₂ Z₂ (inter_subset_left : V ⊆ V₁) a₁
    let b₂ := formalRes S₂ Z₂ (inter_subset_right : V ⊆ V₂) a₂
    have hprd : (formalMul b₁ b₂).1 k =
        infRes S₂ Z₂ (k + 1) (inter_subset_left.trans hs₁) (infMul s₁ s₂) :=
      Subtype.ext (funext fun p => congrArg₂ (· * ·)
        (congrFun (congrArg Subtype.val ha₁) ⟨p.1, p.2.1⟩)
        (congrFun (congrArg Subtype.val ha₂) ⟨p.1, p.2.2⟩))
    have hb₁ : b₁.1 k = infRes S₂ Z₂ (k + 1) (inter_subset_left.trans hs₁) s₁ :=
      Subtype.ext (funext fun p => congrFun (congrArg Subtype.val ha₁) ⟨p.1, p.2.1⟩)
    have hb₂ : b₂.1 k = infRes S₂ Z₂ (k + 1) (inter_subset_right.trans hs₂) s₂ :=
      Subtype.ext (funext fun p => congrFun (congrArg Subtype.val ha₂) ⟨p.1, p.2.2⟩)
    change descendVal Φ k hU (infMul s₁ s₂) q = descendVal Φ k hU s₁ q * descendVal Φ k hU s₂ q
    rw [descendVal_eq Φ hker hU hV _ (infMul s₁ s₂) (formalMul b₁ b₂) hprd q ⟨hq₁, hq₂⟩,
      descendVal_eq Φ hker hU hV _ s₁ b₁ hb₁ q ⟨hq₁, hq₂⟩,
      descendVal_eq Φ hker hU hV _ s₂ b₂ hb₂ q ⟨hq₁, hq₂⟩, Φ.pullback_mul]; rfl)

private noncomputable def firstOrderRetraction_of_iso {S₁ S₂ : CVarietySpace}
    {Z₁ : Set S₁.Carrier} {Z₂ : Set S₂.Carrier}
    (hLP₁ : IsLocPrinNZD S₁ Z₁) (hLP₂ : IsLocPrinNZD S₂ Z₂)
    (Φ : FormalCompletionIso S₁ Z₁ S₂ Z₂)
    (R₂ : FirstOrderRetraction S₂ Z₂) :
    FirstOrderRetraction S₁ Z₁ :=
  let Ψ := symm_formalCompletionIso Φ
  have hker0 : ∀ (V : Set Z₂) (hV : (subTopo S₂ Z₂).IsOpen V) (a : FormalSection S₂ Z₂ V),
      a.1 0 = infConst S₂ Z₂ 1 V 0 →
      (Φ.pullback V hV a).1 0 = infConst S₁ Z₁ 1 (Φ.toEquiv ⁻¹' V) 0 := fun V hV a ha =>
    (isTopNilpotent_iff S₁ Z₁ (preimage_open Φ.continuous_toFun hV) _).mp
      ((pullback_nilpotent_iff Φ hV a).mpr ((isTopNilpotent_iff S₂ Z₂ hV a).mpr ha))
  have hker1 : ∀ (V : Set Z₂) (hV : (subTopo S₂ Z₂).IsOpen V) (a : FormalSection S₂ Z₂ V),
      a.1 1 = infConst S₂ Z₂ 2 V 0 →
      (Φ.pullback V hV a).1 1 = infConst S₁ Z₁ 2 (Φ.toEquiv ⁻¹' V) 0 := fun V hV a ha =>
    (isLocNilSq_iff S₁ Z₁ hLP₁ (preimage_open Φ.continuous_toFun hV) _).mp
      (pullback_locNilSq Φ hV ((isLocNilSq_iff S₂ Z₂ hLP₂ hV a).mpr ha))
  have hkerΨ0 : ∀ (V : Set Z₁) (hV : (subTopo S₁ Z₁).IsOpen V) (a : FormalSection S₁ Z₁ V),
      a.1 0 = infConst S₁ Z₁ 1 V 0 →
      (Ψ.pullback V hV a).1 0 = infConst S₂ Z₂ 1 (Ψ.toEquiv ⁻¹' V) 0 := fun V hV a ha =>
    (isTopNilpotent_iff S₂ Z₂ (preimage_open Ψ.continuous_toFun hV) _).mp
      ((pullback_nilpotent_iff Ψ hV a).mpr ((isTopNilpotent_iff S₁ Z₁ hV a).mpr ha))
  let fn (U : Set Z₁) (hU : (subTopo S₁ Z₁).IsOpen U) (s : InfSection S₁ Z₁ 1 U) :
      InfSection S₁ Z₁ 2 U :=
    infRes S₁ Z₁ 2 (fun _ hx => by simpa using hx)
      (descendMap Φ hker1 (preimage_open Φ.continuous_invFun hU)
        (R₂.app _ (preimage_open Φ.continuous_invFun hU) (descendMap Ψ hkerΨ0 hU s)))
  { app := fn
    map_add := fun U hU a b => Subtype.ext (funext fun q => by
      let U₂ : Set Z₂ := Φ.toEquiv.symm ⁻¹' U
      have hU₂ : (subTopo S₂ Z₂).IsOpen U₂ := preimage_open Φ.continuous_invFun hU
      let da := descendMap Ψ hkerΨ0 hU a
      let db := descendMap Ψ hkerΨ0 hU b
      have hq₂ : Φ.toEquiv q.1 ∈ U₂ := by simp [U₂, q.2]
      have e1 : descendMap Ψ hkerΨ0 hU (infAdd a b) = infAdd da db :=
        descendMap_add Ψ hkerΨ0 hU a b
      have e2 : R₂.app U₂ hU₂ (descendMap Ψ hkerΨ0 hU (infAdd a b)) =
          infAdd (R₂.app U₂ hU₂ da) (R₂.app U₂ hU₂ db) :=
        (congrArg (R₂.app U₂ hU₂) e1).trans (R₂.map_add U₂ hU₂ da db)
      have e3 := (congrArg (descendMap Φ hker1 hU₂) e2).trans
        (descendMap_add Φ hker1 hU₂ (R₂.app U₂ hU₂ da) (R₂.app U₂ hU₂ db))
      exact congrFun (congrArg Subtype.val e3) ⟨q.1, hq₂⟩)
    map_mul := fun U hU a b => Subtype.ext (funext fun q => by
      let U₂ : Set Z₂ := Φ.toEquiv.symm ⁻¹' U
      have hU₂ : (subTopo S₂ Z₂).IsOpen U₂ := preimage_open Φ.continuous_invFun hU
      let da := descendMap Ψ hkerΨ0 hU a
      let db := descendMap Ψ hkerΨ0 hU b
      have hq₂ : Φ.toEquiv q.1 ∈ U₂ := by simp [U₂, q.2]
      have e1 : descendMap Ψ hkerΨ0 hU (infMul a b) = infMul da db :=
        descendMap_mul Ψ hkerΨ0 hU a b
      have e2 : R₂.app U₂ hU₂ (descendMap Ψ hkerΨ0 hU (infMul a b)) =
          infMul (R₂.app U₂ hU₂ da) (R₂.app U₂ hU₂ db) :=
        (congrArg (R₂.app U₂ hU₂) e1).trans (R₂.map_mul U₂ hU₂ da db)
      have e3 := (congrArg (descendMap Φ hker1 hU₂) e2).trans
        (descendMap_mul Φ hker1 hU₂ (R₂.app U₂ hU₂ da) (R₂.app U₂ hU₂ db))
      exact congrFun (congrArg Subtype.val e3) ⟨q.1, hq₂⟩)
    map_const := fun U hU c => Subtype.ext (funext fun q => by
      let U₂ := Φ.toEquiv.symm ⁻¹' U
      have hU₂ := preimage_open Φ.continuous_invFun hU
      have hψ : descendMap Ψ hkerΨ0 hU (infConst S₁ Z₁ 1 U c) = infConst S₂ Z₂ 1 U₂ c :=
        Subtype.ext (funext fun p => by
          change descendVal Ψ 0 hU _ p = _
          rw [descendVal_eq Ψ hkerΨ0 hU hU Subset.rfl _ (formalConst S₁ Z₁ U c) rfl p p.2,
            Ψ.pullback_const]; rfl)
      have hq₂ : Φ.toEquiv q.1 ∈ U₂ := by simp [U₂, q.2]
      change descendVal Φ 1 hU₂ (R₂.app U₂ hU₂ (descendMap Ψ hkerΨ0 hU _)) ⟨q.1, hq₂⟩ = _
      rw [hψ, R₂.map_const U₂ hU₂ c,
        descendVal_eq Φ hker1 hU₂ hU₂ Subset.rfl _ (formalConst S₂ Z₂ U₂ c) rfl _ hq₂,
        Φ.pullback_const]; rfl)
    step := fun U hU s => Subtype.ext (funext fun q => by
      let U₂ := Φ.toEquiv.symm ⁻¹' U
      have hU₂ := preimage_open Φ.continuous_invFun hU
      let s₂ := descendMap Ψ hkerΨ0 hU s
      let t₂ := R₂.app U₂ hU₂ s₂
      have hq₂ : Φ.toEquiv q.1 ∈ U₂ := by simp [U₂, q.2]
      rcases exists_local_formal_lift S₂ Z₂ 1 hU₂ t₂ ⟨Φ.toEquiv q.1, hq₂⟩ with
        ⟨V₂, hV₂, hs₂, hqV₂, a₂, ha₂⟩
      change Ideal.Quotient.factor _ (descendVal Φ 1 hU₂ t₂ ⟨q.1, hq₂⟩) = s.1 q
      rw [descendVal_eq Φ hker1 hU₂ hV₂ hs₂ t₂ a₂ ha₂ ⟨q.1, hq₂⟩ hqV₂,
        (Φ.pullback V₂ hV₂ a₂).2 0 ⟨q.1, hqV₂⟩]
      have ha₂0 : a₂.1 0 = infRes S₂ Z₂ 1 hs₂ s₂ := Subtype.ext (funext fun p => by
        rw [← a₂.2 0 p, ha₂]
        exact congrFun (congrArg Subtype.val (R₂.step U₂ hU₂ s₂)) ⟨p.1, hs₂ p.2⟩)
      rw [← descendVal_eq Φ hker0 hU₂ hV₂ hs₂ s₂ a₂ ha₂0 ⟨q.1, hq₂⟩ hqV₂]
      rcases exists_local_formal_lift S₁ Z₁ 0 hU s q with ⟨V₁, hV₁, hs₁, hqV₁, a₁, ha₁⟩
      let W₂ := Φ.toEquiv.symm ⁻¹' V₁
      have hW₂ := preimage_open Φ.continuous_invFun hV₁
      have hψa : (Ψ.pullback V₁ hV₁ a₁).1 0 = infRes S₂ Z₂ 1 (preimage_mono hs₁) s₂ :=
        Subtype.ext (funext fun p =>
          (descendVal_eq Ψ hkerΨ0 hU hV₁ hs₁ s a₁ ha₁ ⟨p.1, hs₁ p.2⟩ p.2).symm)
      have hqW₂ : Φ.toEquiv q.1 ∈ W₂ := by simpa [W₂] using hqV₁
      rw [descendVal_eq Φ hker0 hU₂ hW₂ (preimage_mono hs₁) s₂
        (Ψ.pullback V₁ hV₁ a₁) hψa ⟨q.1, hq₂⟩ hqW₂]
      have hinv : Φ.pullback W₂ hW₂ (Ψ.pullback V₁ hV₁ a₁) =
          formalRes S₁ Z₁ (fun _ hx => by simpa [W₂] using hx) a₁ :=
        (Φ.pullback W₂ hW₂).apply_symm_apply _
      rw [hinv]
      exact congrFun (congrArg Subtype.val ha₁) ⟨q.1, hqV₁⟩)
    res := fun U V hU hV hVU s => Subtype.ext (funext fun q => by
      let U₂ := Φ.toEquiv.symm ⁻¹' U
      let V₂ := Φ.toEquiv.symm ⁻¹' V
      have hU₂ := preimage_open Φ.continuous_invFun hU
      have hV₂ := preimage_open Φ.continuous_invFun hV
      have hVU₂ : V₂ ⊆ U₂ := preimage_mono hVU
      have hψres : infRes S₂ Z₂ 1 hVU₂ (descendMap Ψ hkerΨ0 hU s) =
          descendMap Ψ hkerΨ0 hV (infRes S₁ Z₁ 1 hVU s) :=
        Subtype.ext (funext fun p => by
          rcases exists_local_formal_lift S₁ Z₁ 0 hV (infRes S₁ Z₁ 1 hVU s)
            ⟨Φ.toEquiv.symm p.1, p.2⟩ with ⟨W, hW, hWV, hpW, a, ha⟩
          change descendVal Ψ 0 hU s ⟨p.1, hVU p.2⟩ = descendVal Ψ 0 hV _ p
          rw [descendVal_eq Ψ hkerΨ0 hU hW (hWV.trans hVU) s a ha ⟨p.1, hVU p.2⟩ hpW,
            descendVal_eq Ψ hkerΨ0 hV hW hWV _ a ha p hpW])
      have hqV₂ : Φ.toEquiv q.1 ∈ V₂ := by simp [V₂, q.2]
      rcases exists_local_formal_lift S₂ Z₂ 1 hV₂
        (R₂.app V₂ hV₂ (descendMap Ψ hkerΨ0 hV (infRes S₁ Z₁ 1 hVU s)))
        ⟨Φ.toEquiv q.1, hqV₂⟩ with ⟨W₂, hW₂, hWV₂, hqW₂, a₂, ha₂⟩
      have ha₂U : a₂.1 1 = infRes S₂ Z₂ 2 (hWV₂.trans hVU₂)
          (R₂.app U₂ hU₂ (descendMap Ψ hkerΨ0 hU s)) := by
        refine Subtype.ext (funext fun r => ?_)
        have e1 := congrFun (congrArg Subtype.val ha₂) r
        have e2 := congrFun (congrArg Subtype.val
          (congrArg (R₂.app V₂ hV₂) hψres.symm)) ⟨r.1, hWV₂ r.2⟩
        have e3 := congrFun (congrArg Subtype.val
          (R₂.res U₂ V₂ hU₂ hV₂ hVU₂ (descendMap Ψ hkerΨ0 hU s)).symm) ⟨r.1, hWV₂ r.2⟩
        exact e1.trans (e2.trans e3)
      let tU := R₂.app U₂ hU₂ (descendMap Ψ hkerΨ0 hU s)
      let tV := R₂.app V₂ hV₂ (descendMap Ψ hkerΨ0 hV (infRes S₁ Z₁ 1 hVU s))
      have eU := descendVal_eq Φ hker1 hU₂ hW₂ (hWV₂.trans hVU₂) tU a₂ ha₂U
        ⟨q.1, hVU₂ hqV₂⟩ hqW₂
      have eV := descendVal_eq Φ hker1 hV₂ hW₂ hWV₂ tV a₂ ha₂ ⟨q.1, hqV₂⟩ hqW₂
      exact eU.trans eV.symm) }

private def mkInf (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ)
    {W : Set S.Carrier} (hW : S.topo.IsOpen W) (f : S.Carrier → ℂ) (hf : S.isReg W f) :
    InfSection S Z m (Subtype.val ⁻¹' W) :=
  ⟨fun q => Ideal.Quotient.mk _ (mkStalk S hW q.2 f hf),
    fun q => ⟨W, hW, q.2, f, hf, fun _ _ => rfl⟩⟩

private structure ConormalDerivation (S : CVarietySpace) (Z : Set S.Carrier) where
  app : ∀ (W : Set S.Carrier), S.topo.IsOpen W → ∀ f : S.Carrier → ℂ,
    S.isReg W f → InfSection S Z 2 (Subtype.val ⁻¹' W)
  in_ker : ∀ W hW f hf (q : (Subtype.val ⁻¹' W : Set Z)),
    (infStep S Z 0 (Subtype.val ⁻¹' W) (app W hW f hf)).1 q = 0
  map_const : ∀ W hW (c : ℂ) (q : (Subtype.val ⁻¹' W : Set Z)),
    (app W hW (fun _ => c) (S.isReg_const W c)).1 q = 0
  map_add : ∀ W hW f g hf hg (q : (Subtype.val ⁻¹' W : Set Z)),
    (app W hW (f + g) (S.isReg_add W f g hf hg)).1 q =
      (app W hW f hf).1 q + (app W hW g hg).1 q
  map_mul : ∀ W hW f g hf hg (q : (Subtype.val ⁻¹' W : Set Z)),
    (app W hW (f * g) (S.isReg_mul W f g hf hg)).1 q =
      (mkInf S Z 2 hW f hf).1 q * (app W hW g hg).1 q +
      (mkInf S Z 2 hW g hg).1 q * (app W hW f hf).1 q
  map_vanish : ∀ W hW f hf, (∀ q ∈ W ∩ Z, f q = 0) →
    ∀ q : (Subtype.val ⁻¹' W : Set Z),
      (app W hW f hf).1 q = (mkInf S Z 2 hW f hf).1 q
  map_res : ∀ W₁ W₂ hW₁ hW₂ (hsub : W₂ ⊆ W₁) f hf (q : (Subtype.val ⁻¹' W₂ : Set Z)),
    (app W₂ hW₂ f (S.isReg_mono W₁ W₂ f hsub hf)).1 q =
      (app W₁ hW₁ f hf).1 ⟨q.1, hsub q.2⟩

private lemma stalk_ker_mul_zero (S : CVarietySpace) (Z : Set S.Carrier) (p : S.Carrier)
    {a b : InfStalk S Z 2 p}
    (ha : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1)) a = 0)
    (hb : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1)) b = 0) :
    a * b = 0 := by
  rcases Quotient.exists_rep a with ⟨xa, rfl⟩
  rcases Quotient.exists_rep b with ⟨xb, rfl⟩
  have h1 : xa ∈ idealStalk S Z p := by
    simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp ha
  have h2 : xb ∈ idealStalk S Z p := by
    simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hb
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul h1 h2)

private noncomputable def conormalDerivation_of_retraction (S : CVarietySpace)
    (Z : Set S.Carrier) (R : FirstOrderRetraction S Z) :
    ConormalDerivation S Z :=
  have hUo : ∀ {W : Set S.Carrier}, S.topo.IsOpen W →
      (subTopo S Z).IsOpen (Subtype.val ⁻¹' W) := fun hW =>
    (subTopo_isOpen_iff S Z _).mpr ⟨_, hW, rfl⟩
  let δ (W : Set S.Carrier) (hW : S.topo.IsOpen W) (f : S.Carrier → ℂ) (hf : S.isReg W f) :=
    infSub (mkInf S Z 2 hW f hf) (R.app _ (hUo hW) (mkInf S Z 1 hW f hf))
  have hker : ∀ W hW f hf (q : (Subtype.val ⁻¹' W : Set Z)),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1))
        ((δ W hW f hf).1 q) = 0 := fun W hW f hf q => by
    change Ideal.Quotient.factor _
      ((mkInf S Z 2 hW f hf).1 q + -((R.app _ (hUo hW) (mkInf S Z 1 hW f hf)).1 q)) = 0
    rw [map_add, map_neg]
    have hst := congrFun (congrArg Subtype.val (R.step _ (hUo hW) (mkInf S Z 1 hW f hf))) q
    change _ + -((infStep S Z 0 _ _).1 q) = 0
    rw [hst]; exact add_neg_cancel _
  { app := δ
    in_ker := hker
    map_const := fun W hW c q => by
      have h0 : mkInf S Z 1 hW (fun _ => c) (S.isReg_const W c) = infConst S Z 1 _ c :=
        Subtype.ext (funext fun r => congrArg _
          (mkStalk_eq_of_eqOn S hW S.topo.isOpen_univ hW r.2 trivial r.2 _ _ fun _ _ => rfl))
      have h1 : (mkInf S Z 2 hW (fun _ => c) (S.isReg_const W c)).1 q =
          (infConst S Z 2 _ c).1 q := congrArg _
        (mkStalk_eq_of_eqOn S hW S.topo.isOpen_univ hW q.2 trivial q.2 _ _ fun _ _ => rfl)
      change (mkInf S Z 2 hW _ _).1 q + -((R.app _ (hUo hW) _).1 q) = 0
      rw [h0, h1, R.map_const]; exact add_neg_cancel _
    map_add := fun W hW f g hf hg q => by
      have h0 : mkInf S Z 1 hW (f + g) (S.isReg_add W f g hf hg) =
          infAdd (mkInf S Z 1 hW f hf) (mkInf S Z 1 hW g hg) := rfl
      change ((mkInf S Z 2 hW f hf).1 q + (mkInf S Z 2 hW g hg).1 q) +
        -((R.app _ (hUo hW) (mkInf S Z 1 hW (f + g) _)).1 q) =
        ((mkInf S Z 2 hW f hf).1 q + -((R.app _ (hUo hW) (mkInf S Z 1 hW f hf)).1 q)) +
        ((mkInf S Z 2 hW g hg).1 q + -((R.app _ (hUo hW) (mkInf S Z 1 hW g hg)).1 q))
      rw [h0, R.map_add]
      change _ + -(_ + _) = _; ring
    map_mul := fun W hW f g hf hg q => by
      have h0 : mkInf S Z 1 hW (f * g) (S.isReg_mul W f g hf hg) =
          infMul (mkInf S Z 1 hW f hf) (mkInf S Z 1 hW g hg) := rfl
      let rf := (R.app _ (hUo hW) (mkInf S Z 1 hW f hf)).1 q
      let rg := (R.app _ (hUo hW) (mkInf S Z 1 hW g hg)).1 q
      let df := (δ W hW f hf).1 q
      let dg := (δ W hW g hg).1 q
      have hfe : (mkInf S Z 2 hW f hf).1 q = rf + df := by
        change _ = rf + (_ + -rf); ring
      have hge : (mkInf S Z 2 hW g hg).1 q = rg + dg := by
        change _ = rg + (_ + -rg); ring
      have hdd : df * dg = 0 :=
        stalk_ker_mul_zero S Z q.1.1 (hker W hW f hf q) (hker W hW g hg q)
      have hdfd : df * dg = 0 := hdd
      have hdgd : dg * df = 0 := by rw [mul_comm, hdfd]
      change (mkInf S Z 2 hW f hf).1 q * (mkInf S Z 2 hW g hg).1 q +
        -((R.app _ (hUo hW) (mkInf S Z 1 hW (f * g) _)).1 q) =
        (mkInf S Z 2 hW f hf).1 q * dg + (mkInf S Z 2 hW g hg).1 q * df
      rw [h0, R.map_mul]
      change (mkInf S Z 2 hW f hf).1 q * (mkInf S Z 2 hW g hg).1 q + -(rf * rg) = _
      rw [hfe, hge]
      linear_combination -hdfd
    map_vanish := fun W hW f hf hvan q => by
      have h0 : mkInf S Z 1 hW f hf = infConst S Z 1 _ 0 := Subtype.ext (funext fun r => by
        change Ideal.Quotient.mk _ (mkStalk S hW r.2 f hf) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
        exact ⟨W, hW, r.2, f, hf, hvan, rfl⟩)
      change (mkInf S Z 2 hW f hf).1 q + -((R.app _ (hUo hW) (mkInf S Z 1 hW f hf)).1 q) = _
      rw [h0, R.map_const]
      change _ + -(0 : InfStalk S Z 2 q.1.1) = _; simp
    map_res := fun W₁ W₂ hW₁ hW₂ hsub f hf q => by
      have h0 : mkInf S Z 1 hW₂ f (S.isReg_mono W₁ W₂ f hsub hf) =
          infRes S Z 1 (preimage_mono hsub) (mkInf S Z 1 hW₁ f hf) :=
        Subtype.ext (funext fun r => congrArg _
          (mkStalk_eq_of_eqOn S hW₂ hW₁ hW₂ r.2 (hsub r.2) r.2 _ _ fun _ _ => rfl))
      have h1 : (mkInf S Z 2 hW₂ f (S.isReg_mono W₁ W₂ f hsub hf)).1 q =
          (mkInf S Z 2 hW₁ f hf).1 ⟨q.1, hsub q.2⟩ := congrArg _
        (mkStalk_eq_of_eqOn S hW₂ hW₁ hW₂ q.2 (hsub q.2) q.2 _ _ fun _ _ => rfl)
      change (mkInf S Z 2 hW₂ f _).1 q + -((R.app _ (hUo hW₂) (mkInf S Z 1 hW₂ f _)).1 q) =
        (mkInf S Z 2 hW₁ f hf).1 ⟨q.1, hsub q.2⟩ +
          -((R.app _ (hUo hW₁) (mkInf S Z 1 hW₁ f hf)).1 ⟨q.1, hsub q.2⟩)
      rw [h0, h1, ← R.res _ _ (hUo hW₁) (hUo hW₂) (preimage_mono hsub)]; rfl }

end FormalFirstOrderSplitting

section NormalBundleRetraction

private def HasSmoothLocalGenerators (n : ℕ) (X Y : Set (ProjSpace n)) : Prop :=
  let S := varietySpace n X
  let Z := subvarietySet X Y
  ∀ p : Z, ∃ L : LocalGenerator n X Y, p.1 ∈ L.dom ∧
    ∀ (q : X) (hq : q ∈ L.dom), q ∈ Z →
      (∀ x : regStalk S q, mkStalk S L.isOpen_dom hq L.gen L.isReg_gen * x = 0 → x = 0) ∧
      ∃ D₀ : tangentModule S q, D₀.1 (mkStalk S L.isOpen_dom hq L.gen L.isReg_gen) = 1

private lemma normalBasicOpen_isOpen {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) {V : Set X} (hsub : V ⊆ L.dom)
    (hV : (varietySpace n X).topo.IsOpen V)
    (P : Polynomial (regSubring (varietySpace n X) V)) :
    (normalZariski n X Y).IsOpen (normalBasicOpen L V P) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, V, hsub, hV, P, rfl⟩

private lemma mem_normalBasicOpen_one {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) {V : Set X} (hsub : V ⊆ L.dom)
    {w : NormalBundle n X Y} :
    w ∈ normalBasicOpen L V 1 ↔ w.1.1 ∈ V := by
  refine ⟨fun h => h.1, fun h => ⟨h, hsub h, ?_⟩⟩
  rw [evalNormalPoly, Polynomial.eval₂_one]
  exact one_ne_zero

private lemma fiberCoord_zero {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) (p : subvarietySet X Y) (hp : p.1 ∈ L.dom) :
    fiberCoord L ⟨p, 0⟩ hp = 0 := rfl

private lemma evalNormalPoly_at_zero {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) (V : Set X)
    (P : Polynomial (regSubring (varietySpace n X) V))
    (p : subvarietySet X Y) (hp : p.1 ∈ L.dom) :
    evalNormalPoly L V P ⟨p, 0⟩ hp = (P.coeff 0).1 p.1 := by
  change Polynomial.eval₂ _ _ P = _; rw [fiberCoord_zero, Polynomial.eval₂_at_zero]; rfl

private noncomputable def zeroProj {n : ℕ} {X Y : Set (ProjSpace n)}
    (w : NormalBundle n X Y) : NormalBundle n X Y :=
  ⟨w.1, 0⟩

private lemma zeroProj_preimage_open {n : ℕ} {X Y : Set (ProjSpace n)}
    {W : Set (NormalBundle n X Y)} (hW : (normalZariski n X Y).IsOpen W) :
    (normalZariski n X Y).IsOpen (zeroProj ⁻¹' W) := by
  induction hW with
  | basic B hB =>
    rcases hB with ⟨L, V, hsub, hV, P, rfl⟩
    have heq : zeroProj ⁻¹' normalBasicOpen L V P =
        normalBasicOpen L V (Polynomial.C (P.coeff 0)) := by
      ext w
      simp only [mem_preimage, zeroProj, normalBasicOpen]
      refine and_congr_right fun _ => exists_congr fun hw => ?_
      rw [evalNormalPoly_at_zero, evalNormalPoly, Polynomial.eval₂_C]; rfl
    rw [heq]
    exact normalBasicOpen_isOpen L hsub hV _
  | univ => exact (normalZariski n X Y).isOpen_univ
  | inter _ _ _ _ ih₁ ih₂ => exact (normalZariski n X Y).isOpen_inter _ _ ih₁ ih₂
  | sUnion _ _ ih =>
    rw [preimage_sUnion]
    exact @isOpen_biUnion _ _ (normalZariski n X Y) _ _ ih

private lemma projReg_nonvanish_open {n : ℕ} {X : Set (ProjSpace n)}
    {V : Set X} (hV : (varietySpace n X).topo.IsOpen V)
    {f : X → ℂ} (hf : (varietySpace n X).isReg V f) :
    (varietySpace n X).topo.IsOpen { q ∈ V | f q ≠ 0 } := by
  let S := varietySpace n X
  have hloc : ∀ p ∈ { q ∈ V | f q ≠ 0 },
      ∃ U : Set X, S.topo.IsOpen U ∧ p ∈ U ∧ U ⊆ { q ∈ V | f q ≠ 0 } := by
    rintro p ⟨hpV, hfp⟩
    rcases hf p hpV with ⟨d, P, Q, hP, _, W, hW, hpW, he⟩
    let WP : Set (ProjSpace n) := { r | MvPolynomial.eval r.rep P ≠ 0 }
    have hWP : (projZariski n).IsOpen WP :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨{(d, P)}, fun q hq => by rw [mem_singleton_iff.mp hq]; exact hP, by
          ext r; simp [WP, vanishesAt]⟩
    have hpP : p.1 ∈ WP := by
      intro h0
      have hv := (he p hpV hpW).2
      rw [h0, zero_div] at hv
      exact hfp hv
    have hsubW : S.topo.IsOpen (V ∩ Subtype.val ⁻¹' (W ∩ WP)) :=
      S.topo.isOpen_inter _ _ hV
        (@isOpen_induced _ _ (projZariski n) Subtype.val _
          ((projZariski n).isOpen_inter _ _ hW hWP))
    refine ⟨V ∩ Subtype.val ⁻¹' (W ∩ WP), hsubW, ⟨hpV, hpW, hpP⟩, ?_⟩
    rintro q ⟨hqV, hqW, hqP⟩
    refine ⟨hqV, ?_⟩
    rw [(he q hqV hqW).2]
    exact div_ne_zero hqP (he q hqV hqW).1
  have heq : { q ∈ V | f q ≠ 0 } =
      ⋃₀ { U : Set X | S.topo.IsOpen U ∧ U ⊆ { q ∈ V | f q ≠ 0 } } := by
    ext p; constructor
    · intro hp; rcases hloc p hp with ⟨U, hU, hpU, hs⟩; exact ⟨U, ⟨hU, hs⟩, hpU⟩
    · rintro ⟨U, ⟨_, hs⟩, hpU⟩; exact hs hpU
  exact heq ▸ S.topo.isOpen_sUnion _ fun _ h => h.1

private lemma zeroSection_preimage_open {n : ℕ} {X Y : Set (ProjSpace n)}
    {W : Set (NormalBundle n X Y)} (hW : (normalZariski n X Y).IsOpen W)
    (p : subvarietySet X Y) (hp : (⟨p, 0⟩ : NormalBundle n X Y) ∈ W) :
    ∃ V : Set X, (varietySpace n X).topo.IsOpen V ∧ p.1 ∈ V ∧
      ∀ q : subvarietySet X Y, q.1 ∈ V → (⟨q, 0⟩ : NormalBundle n X Y) ∈ W := by
  let S := varietySpace n X
  have hall : (subTopo S (subvarietySet X Y)).IsOpen
      { q : subvarietySet X Y | (⟨q, 0⟩ : NormalBundle n X Y) ∈ W } := by
    clear hp
    induction hW with
    | basic B hB =>
      rcases hB with ⟨L, V, hsub, hV, P, rfl⟩
      let V' : Set X := { r ∈ V | (P.coeff 0).1 r ≠ 0 }
      have hV' : S.topo.IsOpen V' := projReg_nonvanish_open hV (P.coeff 0).2
      refine (subTopo_isOpen_iff S _ _).mpr ⟨V', hV', ?_⟩
      ext q
      change (⟨q, 0⟩ : NormalBundle n X Y) ∈ normalBasicOpen L V P ↔
        q.1 ∈ V ∧ (P.coeff 0).1 q.1 ≠ 0
      change (_ ∧ _) ↔ _
      refine and_congr_right fun hqV => ?_
      constructor
      · rintro ⟨hqL, hn⟩; exact fun h0 => hn ((evalNormalPoly_at_zero L V P q hqL).trans h0)
      · intro hn
        exact ⟨hsub hqV, fun h0 =>
          hn ((evalNormalPoly_at_zero L V P q (hsub hqV)).symm.trans h0)⟩
    | univ => exact (subTopo S _).isOpen_univ
    | inter _ _ _ _ ih₁ ih₂ => exact (subTopo S _).isOpen_inter _ _ ih₁ ih₂
    | sUnion C _ ih =>
      have heq : { q : subvarietySet X Y | (⟨q, 0⟩ : NormalBundle n X Y) ∈ ⋃₀ C } =
          ⋃₀ ((fun t => { q : subvarietySet X Y | (⟨q, 0⟩ : NormalBundle n X Y) ∈ t }) '' C) := by
        ext q; simp
      exact heq ▸ (subTopo S _).isOpen_sUnion _ (by rintro _ ⟨t, ht, rfl⟩; exact ih t ht)
  rcases (subTopo_isOpen_iff S _ _).mp hall with ⟨V, hV, heq⟩
  refine ⟨V, hV, ?_, fun q hq => ?_⟩
  · exact (Set.ext_iff.mp heq p).mp hp
  · exact (Set.ext_iff.mp heq q).mpr hq

private noncomputable def normalBundle_firstOrderRetraction (n : ℕ)
    (X Y : Set (ProjSpace n)) :
    FirstOrderRetraction (normalBundleSpace n X Y) (zeroSection n X Y) := by
  let N := normalBundleSpace n X Y
  let Z₀ := zeroSection n X Y
  have hzp_eq : ∀ q : Z₀, zeroProj q.1 = q.1 := fun ⟨⟨_, _⟩, h⟩ => by
    dsimp [zeroProj]; congr 1; exact h.symm
  have hzp_reg : ∀ {W : Set (NormalBundle n X Y)} (hW : N.topo.IsOpen W)
      {F : NormalBundle n X Y → ℂ} (hF : N.isReg W F),
      N.isReg (zeroProj ⁻¹' W) (F ∘ zeroProj) := by
    intro W _ F hF w hw L hwL
    rcases hF (zeroProj w) hw L hwL with ⟨V, hsub, hoV, hwV, W', hW', hm', P, Q, he⟩
    refine ⟨V, hsub, hoV, hwV, zeroProj ⁻¹' W', zeroProj_preimage_open hW', hm',
      Polynomial.C (P.coeff 0), Polynomial.C (Q.coeff 0), fun w' hw' hV' => ?_⟩
    rcases he (zeroProj w') hw' hV' with ⟨hn, hv⟩
    have hQ0 := evalNormalPoly_at_zero L V Q w'.1 (hsub hV')
    have hP0 := evalNormalPoly_at_zero L V P w'.1 (hsub hV')
    change evalNormalPoly L V Q ⟨w'.1, 0⟩ _ ≠ 0 at hn
    change F (zeroProj w') =
      evalNormalPoly L V P ⟨w'.1, 0⟩ _ / evalNormalPoly L V Q ⟨w'.1, 0⟩ _ at hv
    rw [hQ0] at hn; rw [hP0, hQ0] at hv
    simp only [evalNormalPoly, Polynomial.eval₂_C]
    exact ⟨hn, hv⟩
  have hagree : ∀ {U : Set Z₀} (q : U)
      {W₁ : Set (NormalBundle n X Y)} (hW₁ : N.topo.IsOpen W₁) (hq₁ : q.1.1 ∈ W₁)
      {F₁ : NormalBundle n X Y → ℂ} (hF₁ : N.isReg W₁ F₁)
      {W₂ : Set (NormalBundle n X Y)} (hW₂ : N.topo.IsOpen W₂) (hq₂ : q.1.1 ∈ W₂)
      {F₂ : NormalBundle n X Y → ℂ} (hF₂ : N.isReg W₂ F₂),
      (Ideal.Quotient.mk ((idealStalk N Z₀ q.1.1) ^ 1) (mkStalk N hW₁ hq₁ F₁ hF₁)) =
        Ideal.Quotient.mk _ (mkStalk N hW₂ hq₂ F₂ hF₂) →
      mkStalk N (zeroProj_preimage_open hW₁) (by change zeroProj q.1 ∈ W₁; rw [hzp_eq q]; exact hq₁)
        (F₁ ∘ zeroProj) (hzp_reg hW₁ hF₁) =
      mkStalk N (zeroProj_preimage_open hW₂) (by change zeroProj q.1 ∈ W₂; rw [hzp_eq q]; exact hq₂)
        (F₂ ∘ zeroProj) (hzp_reg hW₂ hF₂) := by
    intro U q W₁ hW₁ hq₁ F₁ hF₁ W₂ hW₂ hq₂ F₂ hF₂ heq
    have hmem : mkStalk N hW₁ hq₁ F₁ hF₁ - mkStalk N hW₂ hq₂ F₂ hF₂ ∈ idealStalk N Z₀ q.1.1 := by
      simpa only [pow_one] using Ideal.Quotient.eq.mp heq
    rcases hmem with ⟨W₃, hW₃, hq₃, G, hG, hvan, hge⟩
    have hdiff : mkStalk N (N.topo.isOpen_inter W₁ W₂ hW₁ hW₂) ⟨hq₁, hq₂⟩ (F₁ - F₂)
        (by
          rw [sub_eq_add_neg]
          exact N.isReg_add _ _ _ (N.isReg_mono W₁ _ F₁ inter_subset_left hF₁)
            (N.isReg_neg _ _ (N.isReg_mono W₂ _ F₂ inter_subset_right hF₂))) =
        mkStalk N hW₃ hq₃ G hG := Subtype.ext hge
    rcases eq_on_open_of_stalk_eq N (N.topo.isOpen_inter W₁ W₂ hW₁ hW₂) hW₃ ⟨hq₁, hq₂⟩ hq₃
      (N.isReg_add _ _ _ (N.isReg_mono W₁ _ F₁ inter_subset_left hF₁)
        (N.isReg_neg _ _ (N.isReg_mono W₂ _ F₂ inter_subset_right hF₂))) hG hdiff with
      ⟨W₄, hW₄, hq₄, hsub₄, heq₄⟩
    refine mkStalk_eq_of_eqOn N _ _ (zeroProj_preimage_open hW₄) _ _
      (by change zeroProj q.1.1 ∈ W₄; rw [hzp_eq q.1]; exact hq₄) _ _ fun w hw => ?_
    have hz : zeroProj w ∈ W₃ ∩ Z₀ := ⟨(hsub₄ hw).2, rfl⟩
    exact sub_eq_zero.mp ((heq₄ (zeroProj w) hw).trans (hvan (zeroProj w) hz))
  let rVal : ∀ {U : Set Z₀}, InfSection N Z₀ 1 U → ∀ q : U, InfStalk N Z₀ 2 q.1.1 :=
    fun s q =>
      let h := s.2 q
      let hW := Classical.choose (Classical.choose_spec h)
      let h2 := Classical.choose_spec (Classical.choose_spec h)
      let hq := h2.1
      let F := Classical.choose h2.2
      let hF := Classical.choose (Classical.choose_spec h2.2)
      Ideal.Quotient.mk _ (mkStalk N (zeroProj_preimage_open hW)
        (by change zeroProj q.1.1 ∈ h.choose; rw [hzp_eq q.1]; exact hq)
        (F ∘ zeroProj) (hzp_reg hW hF))
  have hrVal_eq : ∀ {U : Set Z₀} (s : InfSection N Z₀ 1 U) (q : U)
      {W : Set (NormalBundle n X Y)} (hW : N.topo.IsOpen W) (hq : q.1.1 ∈ W)
      {F : NormalBundle n X Y → ℂ} (hF : N.isReg W F),
      s.1 q = Ideal.Quotient.mk _ (mkStalk N hW hq F hF) →
      rVal s q = Ideal.Quotient.mk _ (mkStalk N (zeroProj_preimage_open hW)
        (by change zeroProj q.1.1 ∈ W; rw [hzp_eq q.1]; exact hq)
        (F ∘ zeroProj) (hzp_reg hW hF)) := by
    intro U s q W hW hq F hF hsq
    let h := s.2 q
    let hW₁ := Classical.choose (Classical.choose_spec h)
    let h2 := Classical.choose_spec (Classical.choose_spec h)
    let hF₁ := Classical.choose (Classical.choose_spec h2.2)
    have he₁ := (Classical.choose_spec (Classical.choose_spec h2.2)) q h2.1
    exact congrArg _ (hagree q hW₁ h2.1 hF₁ hW hq hF (he₁.symm.trans hsq))
  let r : ∀ (U : Set Z₀), (subTopo N Z₀).IsOpen U →
      InfSection N Z₀ 1 U → InfSection N Z₀ 2 U := fun _ _ s =>
    ⟨rVal s, fun q => by
        rcases s.2 q with ⟨W, hW, hq, F, hF, he⟩
        refine ⟨zeroProj ⁻¹' W, zeroProj_preimage_open hW,
          by change zeroProj q.1.1 ∈ W; rw [hzp_eq q.1]; exact hq, F ∘ zeroProj, hzp_reg hW hF,
          fun q' hq' => ?_⟩
        have hq'W : q'.1.1 ∈ W := (hzp_eq q'.1) ▸ hq'
        exact hrVal_eq s q' hW hq'W hF (he q' hq'W)⟩
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro U _ s₁ s₂; apply Subtype.ext; funext q
    rcases s₁.2 q with ⟨W₁, hW₁, hq₁, F₁, hF₁, he₁⟩
    rcases s₂.2 q with ⟨W₂, hW₂, hq₂, F₂, hF₂, he₂⟩
    have hW := N.topo.isOpen_inter W₁ W₂ hW₁ hW₂
    have hF := N.isReg_add _ _ _ (N.isReg_mono W₁ _ F₁ inter_subset_left hF₁)
      (N.isReg_mono W₂ _ F₂ inter_subset_right hF₂)
    change rVal (infAdd s₁ s₂) q = rVal s₁ q + rVal s₂ q
    rw [hrVal_eq (infAdd s₁ s₂) q hW ⟨hq₁, hq₂⟩ hF
        (congrArg₂ (· + ·) (he₁ q hq₁) (he₂ q hq₂)),
      hrVal_eq s₁ q hW₁ hq₁ hF₁ (he₁ q hq₁),
      hrVal_eq s₂ q hW₂ hq₂ hF₂ (he₂ q hq₂)]; rfl
  · intro U _ s₁ s₂; apply Subtype.ext; funext q
    rcases s₁.2 q with ⟨W₁, hW₁, hq₁, F₁, hF₁, he₁⟩
    rcases s₂.2 q with ⟨W₂, hW₂, hq₂, F₂, hF₂, he₂⟩
    have hW := N.topo.isOpen_inter W₁ W₂ hW₁ hW₂
    have hF := N.isReg_mul _ _ _ (N.isReg_mono W₁ _ F₁ inter_subset_left hF₁)
      (N.isReg_mono W₂ _ F₂ inter_subset_right hF₂)
    change rVal (infMul s₁ s₂) q = rVal s₁ q * rVal s₂ q
    rw [hrVal_eq (infMul s₁ s₂) q hW ⟨hq₁, hq₂⟩ hF
        (congrArg₂ (· * ·) (he₁ q hq₁) (he₂ q hq₂)),
      hrVal_eq s₁ q hW₁ hq₁ hF₁ (he₁ q hq₁),
      hrVal_eq s₂ q hW₂ hq₂ hF₂ (he₂ q hq₂)]; rfl
  · intro U _ c; apply Subtype.ext; funext q
    exact hrVal_eq _ q N.topo.isOpen_univ trivial (N.isReg_const _ c) rfl
  · intro U _ s; apply Subtype.ext; funext q
    rcases s.2 q with ⟨W, hW, hq, F, hF, he⟩
    change Ideal.Quotient.factor _ (rVal s q) = s.1 q
    rw [hrVal_eq s q hW hq hF (he q hq), he q hq]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, pow_one]
    refine ⟨zeroProj ⁻¹' W ∩ W, N.topo.isOpen_inter _ _ (zeroProj_preimage_open hW) hW,
      ⟨by change zeroProj q.1.1 ∈ W; rw [hzp_eq q.1]; exact hq, hq⟩,
      (fun r => F (zeroProj r) + -F r), ?_, ?_, rfl⟩
    · exact N.isReg_add _ _ _ (N.isReg_mono _ _ _ inter_subset_left (hzp_reg hW hF))
        (N.isReg_neg _ _ (N.isReg_mono _ _ _ inter_subset_right hF))
    · rintro u ⟨_, huZ⟩
      change F (zeroProj u) - F u = 0
      rw [hzp_eq ⟨u, huZ⟩, sub_self]
  · intro U V _ _ hVU s; apply Subtype.ext; funext q
    rcases s.2 ⟨q.1, hVU q.2⟩ with ⟨W, hW, hq, F, hF, he⟩
    change rVal s ⟨q.1, hVU q.2⟩ = rVal (infRes N Z₀ 1 hVU s) q
    rw [hrVal_eq s ⟨q.1, hVU q.2⟩ hW hq hF (he _ hq),
      hrVal_eq _ q hW hq hF (he _ hq)]

private lemma localGen_transition {n : ℕ} {X Y : Set (ProjSpace n)}
    (L₁ L₂ : LocalGenerator n X Y) {p : X} (hp₁ : p ∈ L₁.dom) (hp₂ : p ∈ L₂.dom)
    (hpY : p ∈ subvarietySet X Y) :
    ∃ (V : Set X), V ⊆ L₁.dom ∩ L₂.dom ∧ (varietySpace n X).topo.IsOpen V ∧ p ∈ V ∧
      ∃ (u : X → ℂ), (varietySpace n X).isReg V u ∧
        ∀ (w : NormalBundle n X Y) (_ : w.1.1 ∈ V) (h₁ : w.1.1 ∈ L₁.dom) (h₂ : w.1.1 ∈ L₂.dom),
          fiberCoord L₁ w h₁ = u w.1.1 * fiberCoord L₂ w h₂ := by
  let S := varietySpace n X
  have hmem : mkStalk S L₁.isOpen_dom hp₁ L₁.gen L₁.isReg_gen ∈
      idealStalk S (subvarietySet X Y) p :=
    ⟨L₁.dom, L₁.isOpen_dom, hp₁, L₁.gen, L₁.isReg_gen, L₁.vanish, rfl⟩
  rw [L₂.span_eq p hp₂ hpY, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨⟨_, Vu, hVu, hpu, u, hu, rfl⟩, heq⟩
  have hmul : mkStalk S L₂.isOpen_dom hp₂ L₂.gen L₂.isReg_gen * mkStalk S hVu hpu u hu =
      mkStalk S (S.topo.isOpen_inter L₂.dom Vu L₂.isOpen_dom hVu) ⟨hp₂, hpu⟩
        (fun r => L₂.gen r * u r)
        (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left L₂.isReg_gen)
          (S.isReg_mono _ _ _ inter_subset_right hu)) := rfl
  rcases eq_on_open_of_stalk_eq S L₁.isOpen_dom
    (S.topo.isOpen_inter L₂.dom Vu L₂.isOpen_dom hVu) hp₁ ⟨hp₂, hpu⟩ L₁.isReg_gen
    (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left L₂.isReg_gen)
      (S.isReg_mono _ _ _ inter_subset_right hu))
    (heq.trans hmul) with ⟨V, hV, hpV, hsub, hfg⟩
  have huV : S.isReg V u := S.isReg_mono Vu V u (fun r hr => (hsub hr).2.2) hu
  refine ⟨V, fun r hr => ⟨(hsub hr).1, (hsub hr).2.1⟩, hV, hpV, u, huV, fun w hw _ _ => ?_⟩
  rcases Quotient.exists_rep w.2 with ⟨D, hD⟩
  have hst : mkStalk S L₁.isOpen_dom (hsub hw).1 L₁.gen L₁.isReg_gen =
      mkStalk S hV hw u huV * mkStalk S L₂.isOpen_dom (hsub hw).2.1 L₂.gen L₂.isReg_gen :=
    mkStalk_eq_of_eqOn S _ (S.topo.isOpen_inter V L₂.dom hV L₂.isOpen_dom) hV _
      ⟨hw, (hsub hw).2.1⟩ hw _
      (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left huV)
        (S.isReg_mono _ _ _ inter_subset_right L₂.isReg_gen))
      fun r hr => (hfg r hr).trans (mul_comm _ _)
  dsimp only [fiberCoord]
  rw [← hD]
  change D.1 (mkStalk S L₁.isOpen_dom (hsub hw).1 L₁.gen L₁.isReg_gen) =
    u w.1.1 * D.1 (mkStalk S L₂.isOpen_dom (hsub hw).2.1 L₂.gen L₂.isReg_gen)
  rw [hst, D.2.2.2, evalStalk_mkStalk S hV hw u huV,
    evalStalk_mkStalk S L₂.isOpen_dom (hsub hw).2.1 L₂.gen L₂.isReg_gen,
    L₂.vanish w.1.1 ⟨(hsub hw).2.1, w.1.2⟩, zero_mul, add_zero]

private lemma normalReg_of_single_gen {n : ℕ} {X Y : Set (ProjSpace n)}
    (L₁ : LocalGenerator n X Y) {V₁ : Set X} (hsub₁ : V₁ ⊆ L₁.dom)
    (hV₁ : (varietySpace n X).topo.IsOpen V₁)
    {W : Set (NormalBundle n X Y)} (hW : (normalZariski n X Y).IsOpen W)
    (hWV : ∀ w ∈ W, w.1.1 ∈ V₁)
    (P Q : Polynomial (regSubring (varietySpace n X) V₁))
    (hQ : ∀ (w) (hw : w ∈ W), evalNormalPoly L₁ V₁ Q w (hsub₁ (hWV w hw)) ≠ 0)
    (F : NormalBundle n X Y → ℂ)
    (hF : ∀ (w) (hw : w ∈ W), F w = evalNormalPoly L₁ V₁ P w (hsub₁ (hWV w hw)) /
      evalNormalPoly L₁ V₁ Q w (hsub₁ (hWV w hw))) :
    (normalBundleSpace n X Y).isReg W F := by
  intro w hw L₂ hwL₂
  rcases localGen_transition L₁ L₂ (hsub₁ (hWV w hw)) hwL₂ w.1.2 with
    ⟨Vt, hVt, hVto, hwVt, u, hu, htr⟩
  let V := V₁ ∩ Vt
  have hVo : (varietySpace n X).topo.IsOpen V :=
    (varietySpace n X).topo.isOpen_inter V₁ Vt hV₁ hVto
  have hVL₂ : V ⊆ L₂.dom := fun r hr => (hVt hr.2).2
  let ur : regSubring (varietySpace n X) V :=
    ⟨u, (varietySpace n X).isReg_mono Vt V u inter_subset_right hu⟩
  let lin : Polynomial (regSubring (varietySpace n X) V) := Polynomial.C ur * Polynomial.X
  let P₂ := (polyRes (S := varietySpace n X) (inter_subset_left : V ⊆ V₁) P).comp lin
  let Q₂ := (polyRes (S := varietySpace n X) (inter_subset_left : V ⊆ V₁) Q).comp lin
  have heval : ∀ (R : Polynomial (regSubring (varietySpace n X) V₁))
      (w' : NormalBundle n X Y) (hw' : w'.1.1 ∈ V),
      evalNormalPoly L₂ V
        ((polyRes (S := varietySpace n X) (inter_subset_left : V ⊆ V₁) R).comp lin)
        w' (hVL₂ hw') =
        evalNormalPoly L₁ V₁ R w' (hsub₁ hw'.1) := by
    intro R w' hw'
    simp only [evalNormalPoly, lin, polyRes, Polynomial.coe_mapRingHom]
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    congr 1
    exact (htr w' hw'.2 _ _).symm
  refine ⟨V, hVL₂, hVo, ⟨hWV w hw, hwVt⟩, W, hW, hw, P₂, Q₂, fun w' hw' hV' => ?_⟩
  rw [heval Q w' hV', heval P w' hV']
  exact ⟨hQ w' hw'.1, hF w' hw'.1⟩

private lemma normalFiber_mk_span {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) {q : X} (hq : q ∈ L.dom) (hqY : q ∈ subvarietySet X Y)
    {D₀ : tangentModule (varietySpace n X) q}
    (hD₀ : D₀.1 (mkStalk (varietySpace n X) L.isOpen_dom hq L.gen L.isReg_gen) = 1)
    (v : NormalFiber n X Y q) (c : ℂ)
    (hc : fiberCoord L ⟨⟨q, hqY⟩, v⟩ hq = c) :
    v = Submodule.Quotient.mk (c • D₀) := by
  rcases Quotient.exists_rep v with ⟨D, rfl⟩
  change Submodule.Quotient.mk D = Submodule.Quotient.mk (c • D₀)
  rw [Submodule.Quotient.eq]
  intro g hg
  rw [L.span_eq q hq hqY, Ideal.mem_span_singleton] at hg
  rcases hg with ⟨a, rfl⟩
  let t := mkStalk (varietySpace n X) L.isOpen_dom hq L.gen L.isReg_gen
  have hDc : D.1 t = c := hc
  have ht0 : evalStalk (varietySpace n X) q t = 0 := L.vanish q ⟨hq, hqY⟩
  change D.1 (t * a) - c * D₀.1 (t * a) = 0
  rw [D.2.2.2 t a, D₀.2.2.2 t a, ht0, hDc, hD₀]; ring

private lemma normalOpen_fiber_cofinite {n : ℕ} {X Y : Set (ProjSpace n)}
    (p : subvarietySet X Y)
    (D₀ : tangentModule (varietySpace n X) p.1)
    {W : Set (NormalBundle n X Y)} (hW : (normalZariski n X Y).IsOpen W)
    (h0 : (⟨p, 0⟩ : NormalBundle n X Y) ∈ W) :
    Set.Finite { c : ℂ | (⟨p, Submodule.Quotient.mk (c • D₀)⟩ : NormalBundle n X Y) ∉ W } := by
  let ℓ : ℂ → NormalBundle n X Y := fun c => ⟨p, Submodule.Quotient.mk (c • D₀)⟩
  have h0' : ℓ 0 ∈ W := by dsimp [ℓ]; simpa using h0
  clear h0
  revert h0'
  induction hW with
  | basic B hB =>
    intro hB0
    rcases hB with ⟨L', V', hsub', _, P', rfl⟩
    have hpV' : p.1 ∈ V' := hB0.1
    have hpL' : p.1 ∈ L'.dom := hsub' hpV'
    let α : ℂ := D₀.1 (mkStalk (varietySpace n X) L'.isOpen_dom hpL' L'.gen L'.isReg_gen)
    let Q : Polynomial ℂ :=
      (P'.map (evalRegHom (varietySpace n X) V' p.1)).comp (Polynomial.C α * Polynomial.X)
    have hQev : ∀ c : ℂ, Q.eval c = evalNormalPoly L' V' P' (ℓ c) hpL' := by
      intro c
      dsimp only [Q, evalNormalPoly]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_map]
      have harg : α * c = fiberCoord L' (ℓ c) hpL' := by
        change α * c =
          (c • D₀).1 (mkStalk (varietySpace n X) L'.isOpen_dom hpL' L'.gen L'.isReg_gen)
        change α * c = c * α; ring
      rw [harg]
    have hQne : Q ≠ 0 := by
      intro h0'
      rcases hB0.2 with ⟨_, hn⟩
      exact hn (by have := hQev 0; rw [h0', Polynomial.eval_zero] at this; exact this.symm)
    refine Q.roots.toFinset.finite_toSet.subset fun c hc => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
    by_contra hne
    exact hc ⟨hpV', hpL', fun h0 => hne ((hQev c).trans h0)⟩
  | univ => intro _; simp
  | inter U₁ U₂ _ _ ih₁ ih₂ =>
    intro h12
    exact ((ih₁ h12.1).union (ih₂ h12.2)).subset fun c hc =>
      @dite _ (ℓ c ∈ U₁) (Classical.propDecidable _)
        (fun h1 => Or.inr fun h2 => hc ⟨h1, h2⟩) (fun h1 => Or.inl h1)
  | sUnion C _ ih =>
    rintro ⟨t, htC, ht0⟩
    exact (ih t htC ht0).subset fun c hc hct => hc ⟨t, htC, hct⟩

private lemma normalBundle_isLocPrinNZD (n : ℕ) (X Y : Set (ProjSpace n))
    (hLG : HasSmoothLocalGenerators n X Y) :
    IsLocPrinNZD (normalBundleSpace n X Y) (zeroSection n X Y) := by
  let S := varietySpace n X
  let N := normalBundleSpace n X Y
  let Z₀ := zeroSection n X Y
  rintro w₀ hw₀
  rcases hLG w₀.1 with ⟨L, hwL, hgen⟩
  let WL : Set (NormalBundle n X Y) := normalBasicOpen L L.dom 1
  have hWL : N.topo.IsOpen WL := normalBasicOpen_isOpen L Subset.rfl L.isOpen_dom 1
  have hw₀WL : w₀ ∈ WL := (mem_normalBasicOpen_one L Subset.rfl).mpr hwL
  let ξ : NormalBundle n X Y → ℂ := fun w =>
    @dite ℂ (w.1.1 ∈ L.dom) (Classical.propDecidable _) (fun hw => fiberCoord L w hw) (fun _ => 0)
  have hξ : N.isReg WL ξ := normalReg_of_single_gen L Subset.rfl L.isOpen_dom hWL
    (fun _ h => h.1) Polynomial.X 1
    (fun _ _ => by rw [evalNormalPoly, Polynomial.eval₂_one]; exact one_ne_zero) ξ
    (fun w hw => by
      simp only [ξ, @dif_pos (w.1.1 ∈ L.dom) _ hw.1, evalNormalPoly, Polynomial.eval₂_X,
        Polynomial.eval₂_one, div_one])
  have hξ_van : ∀ w ∈ WL ∩ Z₀, ξ w = 0 := by
    rintro ⟨p, v⟩ ⟨hw, hv⟩
    change v = 0 at hv; subst hv
    simp only [ξ, @dif_pos _ _ hw.1]; exact fiberCoord_zero L p hw.1
  refine ⟨WL, hWL, hw₀WL, ξ, hξ, hξ_van, fun w hw hz => ?_⟩
  have hwz : w = ⟨w.1, 0⟩ := by
    rcases w with ⟨a, b⟩; change b = 0 at hz; exact congrArg (Sigma.mk a) hz
  constructor
  · apply le_antisymm
    · rintro a ⟨W, hW, hwW, F, hF, hvan, ha⟩
      rcases hF w hwW L hw.1 with ⟨V, hsub, hoV, hwV, W', hW', hwW', P, Q, he⟩
      let W₀ := (W ∩ W') ∩ normalBasicOpen L V 1
      have hW₀ : N.topo.IsOpen W₀ := N.topo.isOpen_inter _ _
        (N.topo.isOpen_inter _ _ hW hW') (normalBasicOpen_isOpen L hsub hoV 1)
      have hwW₀ : w ∈ W₀ := ⟨⟨hwW, hwW'⟩, (mem_normalBasicOpen_one L hsub).mpr hwV⟩
      rcases zeroSection_preimage_open hW₀ w.1 (by rwa [← hwz]) with ⟨V₁, hV₁, hwV₁, hV₁W⟩
      let V₂ := V ∩ V₁
      have hV₂o : S.topo.IsOpen V₂ := S.topo.isOpen_inter V V₁ hoV hV₁
      have hV₂L : V₂ ⊆ L.dom := inter_subset_left.trans hsub
      have hc0 : ∀ q : subvarietySet X Y, q.1 ∈ V₂ → (P.coeff 0).1 q.1 = 0 := by
        intro q hq
        have hq0 : (⟨q, 0⟩ : NormalBundle n X Y) ∈ W₀ := hV₁W q hq.2
        rcases he ⟨q, 0⟩ hq0.1 hq.1 with ⟨hn, hv⟩
        rw [evalNormalPoly_at_zero L V Q q (hsub hq.1)] at hn
        rw [evalNormalPoly_at_zero L V P q (hsub hq.1),
          evalNormalPoly_at_zero L V Q q (hsub hq.1)] at hv
        have hF0 : F ⟨q, 0⟩ = 0 := hvan ⟨q, 0⟩ ⟨hq0.1.1, rfl⟩
        rw [hF0] at hv
        exact (div_eq_zero_iff.mp hv.symm).resolve_right hn
      let W₁ := W₀ ∩ normalBasicOpen L V₂ 1
      have hW₁ : N.topo.IsOpen W₁ :=
        N.topo.isOpen_inter _ _ hW₀ (normalBasicOpen_isOpen L hV₂L hV₂o 1)
      have hwW₁ : w ∈ W₁ :=
        ⟨hwW₀, (mem_normalBasicOpen_one L hV₂L).mpr ⟨hwV, hwV₁⟩⟩
      let G : NormalBundle n X Y → ℂ := fun u =>
        @dite ℂ (u.1.1 ∈ V) (Classical.propDecidable _)
          (fun hu => evalNormalPoly L V P.divX u (hsub hu) / evalNormalPoly L V Q u (hsub hu))
          (fun _ => 0)
      have hGreg : N.isReg W₁ G := normalReg_of_single_gen L hsub hoV hW₁
        (fun _ hu => hu.2.1.1) P.divX Q
        (fun u hu => (he u hu.1.1 hu.2.1.1).1) G
        (fun u hu => dif_pos hu.2.1.1)
      rw [Ideal.mem_span_singleton]
      refine ⟨mkStalk N hW₁ hwW₁ G hGreg, ?_⟩
      have haeq : a = mkStalk N hW hwW F hF := Subtype.ext ha
      rw [haeq]
      refine mkStalk_eq_of_eqOn N hW (N.topo.isOpen_inter WL W₁ hWL hW₁) hW₁
        hwW ⟨hw, hwW₁⟩ hwW₁ hF
        (N.isReg_mul _ _ _ (N.isReg_mono _ _ _ inter_subset_left hξ)
          (N.isReg_mono _ _ _ inter_subset_right hGreg)) fun u hu => ?_
      have huV₂ : u.1.1 ∈ V₂ := hu.2.1
      have hFv := (he u hu.1.1 huV₂.1).2
      have hPsplit : evalNormalPoly L V P u (hsub huV₂.1) =
          fiberCoord L u (hsub huV₂.1) * evalNormalPoly L V P.divX u (hsub huV₂.1) := by
        conv_lhs => rw [← Polynomial.X_mul_divX_add P]
        simp only [evalNormalPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        have hz0 : evalRegHom S V u.1.1 (P.coeff 0) = 0 := hc0 u.1 huV₂
        rw [hz0, add_zero]
      rw [hFv, hPsplit, mul_div_assoc]
      change _ = ξ u * G u
      dsimp only [ξ, G]
      rw [dif_pos (hsub huV₂.1), dif_pos huV₂.1]
    · rw [Ideal.span_le, singleton_subset_iff]
      exact ⟨WL, hWL, hw, ξ, hξ, hξ_van, rfl⟩
  · rintro ⟨_, Wx, hWx, hwx, G, hG, rfl⟩ hmul0
    rcases eq_on_open_of_stalk_eq N (N.topo.isOpen_inter WL Wx hWL hWx) N.topo.isOpen_univ
      ⟨hw, hwx⟩ trivial
      (N.isReg_mul _ _ _ (N.isReg_mono _ _ _ inter_subset_left hξ)
        (N.isReg_mono _ _ _ inter_subset_right hG))
      (N.isReg_const _ 0) hmul0 with ⟨W₀, hW₀, hwW₀, hsub₀, heq₀⟩
    rcases hG w hwx L hw.1 with ⟨V, hsub, hoV, hwV, W', hW', hwW', P, Q, he⟩
    let W₁ := (W₀ ∩ W') ∩ normalBasicOpen L V 1
    have hW₁ : N.topo.IsOpen W₁ := N.topo.isOpen_inter _ _
      (N.topo.isOpen_inter _ _ hW₀ hW') (normalBasicOpen_isOpen L hsub hoV 1)
    have hwW₁ : w ∈ W₁ := ⟨⟨hwW₀, hwW'⟩, (mem_normalBasicOpen_one L hsub).mpr hwV⟩
    refine mkStalk_eq_of_eqOn N hWx N.topo.isOpen_univ hW₁ hwx trivial hwW₁ hG
      (N.isReg_const _ 0) fun u hu => ?_
    have huL : u.1.1 ∈ L.dom := hsub hu.2.1
    by_cases hξu : fiberCoord L u huL = 0
    · rcases (hgen u.1.1 huL u.1.2).2 with ⟨D₀, hD₀⟩
      have hu0 : u = ⟨u.1, 0⟩ := Sigma.ext rfl (by
        simpa using normalFiber_mk_span L huL u.1.2 hD₀ u.2 0 hξu)
      have hfin := normalOpen_fiber_cofinite u.1 D₀ hW₁ (hu0 ▸ hu)
      let R : Polynomial ℂ := P.map (evalRegHom S V u.1.1)
      have hR0 : R = 0 := by
        by_contra hRne
        have hinf : Set.Infinite ({ c : ℂ |
            (⟨u.1, Submodule.Quotient.mk (c • D₀)⟩ : NormalBundle n X Y) ∈ W₁ } \ {0}) :=
          ((Set.infinite_univ.sdiff hfin).sdiff (Set.finite_singleton 0)).mono
            fun c hc => ⟨Classical.not_not.mp hc.1.2, hc.2⟩
        rcases (hinf.sdiff R.roots.toFinset.finite_toSet).nonempty with ⟨c, ⟨hcW, hc0⟩, hcr⟩
        let uc : NormalBundle n X Y := ⟨u.1, Submodule.Quotient.mk (c • D₀)⟩
        have hfc : fiberCoord L uc huL = c := by
          change (c • D₀).1 _ = c
          change c * D₀.1 _ = c
          rw [hD₀, mul_one]
        have hmulc : ξ uc * G uc = 0 := heq₀ uc hcW.1.1
        dsimp only [ξ] at hmulc; rw [@dif_pos _ _ huL, hfc] at hmulc
        have hGc : G uc = 0 := (mul_eq_zero.mp hmulc).resolve_left hc0
        rcases he uc ⟨(hsub₀ hcW.1.1).1.2, hcW.1.2⟩ hu.2.1 with ⟨hQc, hGv⟩
        rw [hGc] at hGv
        have hPc : R.eval c = 0 := by
          simp only [R, Polynomial.eval_map]
          rw [← hfc]
          exact (div_eq_zero_iff.mp hGv.symm).resolve_right hQc
        exact hcr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr hPc))
      have hGu := (he u ⟨(hsub₀ hu.1.1).1.2, hu.1.2⟩ hu.2.1).2
      rw [hGu]
      have hP0 : evalNormalPoly L V P u huL = R.eval 0 := by
        simp only [R, Polynomial.eval_map, evalNormalPoly]; rw [hξu]
      rw [hP0, hR0, Polynomial.eval_zero, zero_div]
    · have hm : ξ u * G u = 0 := heq₀ u hu.1.1
      dsimp only [ξ] at hm; rw [@dif_pos _ _ huL] at hm
      exact (mul_eq_zero.mp hm).resolve_left hξu

private noncomputable def conormalDerivation_of_formalIso {n : ℕ} {X Y : Set (ProjSpace n)}
    (hLG : HasSmoothLocalGenerators n X Y)
    (Φ : FormalCompletionIso (varietySpace n X) (subvarietySet X Y)
      (normalBundleSpace n X Y) (zeroSection n X Y)) :
    ConormalDerivation (varietySpace n X) (subvarietySet X Y) :=
  have hLP₁ : IsLocPrinNZD (varietySpace n X) (subvarietySet X Y) := fun p hp =>
    let ⟨L, hpL, hgen⟩ := hLG ⟨p, hp⟩
    ⟨L.dom, L.isOpen_dom, hpL, L.gen, L.isReg_gen, L.vanish,
      fun q hq hqY => ⟨L.span_eq q hq hqY, (hgen q hq hqY).1⟩⟩
  conormalDerivation_of_retraction _ _
    (firstOrderRetraction_of_iso hLP₁ (normalBundle_isLocPrinNZD n X Y hLG) Φ
      (normalBundle_firstOrderRetraction n X Y))

end NormalBundleRetraction

section ProjZariskiAndDivisor

private lemma eval_smul_homog {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous d) (c : ℂ) (v : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • v) P = c ^ d * MvPolynomial.eval v P :=
by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ j : Fin (n + 1), s j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using
      hP (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  ring

private lemma vanishesAt_mk {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous d) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    vanishesAt P (Projectivization.mk ℂ v hv) ↔ MvPolynomial.eval v P = 0 := by
  rcases Projectivization.mk_eq_mk_iff ℂ _ _ (Projectivization.rep_nonzero _) hv |>.mp
    (Projectivization.mk_rep (Projectivization.mk ℂ v hv)) with ⟨u, hu⟩
  change MvPolynomial.eval _ P = 0 ↔ MvPolynomial.eval v P = 0
  rw [← hu, Units.smul_def, eval_smul_homog hP (u : ℂ), mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero d u.ne_zero), fun h => Or.inr h⟩

private lemma isProjClosed_empty (n : ℕ) : IsProjClosed (∅ : Set (ProjSpace n)) :=
  ⟨{(0, 1)}, fun q hq => by rw [mem_singleton_iff.mp hq]; exact MvPolynomial.isHomogeneous_one _ _,
    by ext p; simp [vanishesAt]⟩

private lemma isProjClosed_univ (n : ℕ) : IsProjClosed (univ : Set (ProjSpace n)) :=
  ⟨∅, fun _ h => False.elim h, by ext p; simp⟩

private lemma isProjClosed_union {n : ℕ} {Z₁ Z₂ : Set (ProjSpace n)}
    (h₁ : IsProjClosed Z₁) (h₂ : IsProjClosed Z₂) : IsProjClosed (Z₁ ∪ Z₂) := by
  rcases h₁ with ⟨S₁, hS₁, rfl⟩
  rcases h₂ with ⟨S₂, hS₂, rfl⟩
  refine ⟨{ r | ∃ q₁ ∈ S₁, ∃ q₂ ∈ S₂, r = (q₁.1 + q₂.1, q₁.2 * q₂.2) }, ?_, ?_⟩
  · rintro _ ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    exact (hS₁ q₁ hq₁).mul (hS₂ q₂ hq₂)
  · ext p; simp only [mem_union, vanishesAt, vanishesAt]
    constructor
    · rintro (h | h) <;> rintro _ ⟨q₁, hq₁, q₂, hq₂, rfl⟩ <;>
        simp [map_mul, h _ (by assumption)]
    · intro h
      by_contra hnot
      rcases not_or.mp hnot with ⟨hn₁, hn₂⟩
      rcases not_forall.mp hn₁ with ⟨q₁, hq₁⟩
      rcases Classical.not_imp.mp hq₁ with ⟨hm₁, hv₁⟩
      rcases not_forall.mp hn₂ with ⟨q₂, hq₂⟩
      rcases Classical.not_imp.mp hq₂ with ⟨hm₂, hv₂⟩
      have hmul := h (q₁.1 + q₂.1, q₁.2 * q₂.2) ⟨q₁, hm₁, q₂, hm₂, rfl⟩
      rw [map_mul] at hmul
      exact mul_ne_zero hv₁ hv₂ hmul

private lemma isProjClosed_sInter {n : ℕ} {C : Set (Set (ProjSpace n))}
    (hC : ∀ Z ∈ C, IsProjClosed Z) : IsProjClosed (⋂₀ C) := by
  refine ⟨{ q | q.2.IsHomogeneous q.1 ∧ ∃ Z ∈ C, ∀ p ∈ Z, vanishesAt q.2 p },
    fun _ h => h.1, ?_⟩
  ext p; constructor
  · intro hp q ⟨_, Z, hZ, hv⟩; exact hv p (hp Z hZ)
  · intro hp Z hZ
    rcases hC Z hZ with ⟨S, hS, hZeq⟩
    rw [hZeq]
    intro q hq
    exact hp q ⟨hS q hq, Z, hZ, fun r hr => by rw [hZeq] at hr; exact hr q hq⟩

private lemma projZariski_isOpen_iff {n : ℕ} (U : Set (ProjSpace n)) :
    (projZariski n).IsOpen U ↔ IsProjClosed Uᶜ := by
  refine ⟨fun h => ?_, fun h => TopologicalSpace.isOpen_generateFrom_of_mem h⟩
  induction h with
  | basic _ h => exact h
  | univ => rw [compl_univ]; exact isProjClosed_empty n
  | inter _ _ _ _ ih₁ ih₂ => rw [compl_inter]; exact isProjClosed_union ih₁ ih₂
  | sUnion S _ ih =>
    rw [compl_sUnion]
    exact isProjClosed_sInter fun Z ⟨U, hU, hZ⟩ => hZ ▸ ih U hU

private lemma projZariski_isClosed_iff {n : ℕ} (Z : Set (ProjSpace n)) :
    @IsClosed (ProjSpace n) (projZariski n) Z ↔ IsProjClosed Z := by
  have h1 : @IsClosed (ProjSpace n) (projZariski n) Z ↔ (projZariski n).IsOpen Zᶜ :=
    (@isOpen_compl_iff (ProjSpace n) Z (projZariski n)).symm
  rw [h1, projZariski_isOpen_iff, compl_compl]

private lemma projBasicOpen_isOpen {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous d) :
    (projZariski n).IsOpen { p : ProjSpace n | ¬ vanishesAt P p } :=
  (projZariski_isOpen_iff _).mpr
    ⟨{(d, P)}, fun q hq => by rw [mem_singleton_iff.mp hq]; exact hP, by ext p; simp⟩

private lemma stdChart_isOpen (n : ℕ) (i : Fin (n + 1)) :
    (projZariski n).IsOpen (stdChart n i) := by
  have heq : stdChart n i = { p | ¬ vanishesAt (MvPolynomial.X i) p } := by
    ext p; simp [stdChart, vanishesAt]
  rw [heq]
  exact projBasicOpen_isOpen (MvPolynomial.isHomogeneous_X ℂ i)

private lemma exists_stdChart {n : ℕ} (p : ProjSpace n) :
    ∃ i : Fin (n + 1), p ∈ stdChart n i := by
  by_contra h
  exact p.rep_nonzero (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)

private def affineVec {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.insertNth i 1 y

private lemma affineVec_ne_zero {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℂ) :
    affineVec i y ≠ 0 := fun h =>
  one_ne_zero
    (by simpa only [affineVec, Fin.insertNth_apply_same, Pi.zero_apply] using congrFun h i)

private noncomputable def fromAffine (n : ℕ) (i : Fin (n + 1)) (y : Fin n → ℂ) :
    ProjSpace n :=
  Projectivization.mk ℂ (affineVec i y) (affineVec_ne_zero i y)

private lemma fromAffine_mem_stdChart (n : ℕ) (i : Fin (n + 1)) (y : Fin n → ℂ) :
    fromAffine n i y ∈ stdChart n i := by
  intro h0
  have hv : vanishesAt (MvPolynomial.X i) (fromAffine n i y) := by simpa [vanishesAt] using h0
  rw [fromAffine, vanishesAt_mk (MvPolynomial.isHomogeneous_X ℂ i)] at hv
  exact one_ne_zero
    (by simpa only [affineVec, Fin.insertNth_apply_same, MvPolynomial.eval_X] using hv)

private lemma toAffine_mk {n : ℕ} (i : Fin (n + 1)) {v : Fin (n + 1) → ℂ}
    (hv : v ≠ 0) :
    toAffine n i (Projectivization.mk ℂ v hv) = fun j => v (i.succAbove j) / v i := by
  rcases (Projectivization.mk_eq_mk_iff ℂ _ _ (Projectivization.rep_nonzero _) hv).mp
    (Projectivization.mk_rep (Projectivization.mk ℂ v hv)) with ⟨u, hu⟩
  funext j
  simp only [toAffine, ← hu, Pi.smul_apply, Units.smul_def, smul_eq_mul,
    mul_div_mul_left _ _ u.ne_zero]

private lemma toAffine_fromAffine (n : ℕ) (i : Fin (n + 1)) (y : Fin n → ℂ) :
    toAffine n i (fromAffine n i y) = y := by
  rw [fromAffine, toAffine_mk i _]
  funext j; simp [affineVec]

private lemma fromAffine_toAffine {n : ℕ} (i : Fin (n + 1)) {p : ProjSpace n}
    (hp : p ∈ stdChart n i) : fromAffine n i (toAffine n i p) = p := by
  have hmk : Projectivization.mk ℂ p.rep (Projectivization.rep_nonzero p) = p :=
    Projectivization.mk_rep p
  conv_rhs => rw [← hmk]
  rw [fromAffine, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.rep i)⁻¹ (inv_ne_zero hp), funext fun k => ?_⟩
  refine i.succAboveCases ?_ ?_ k
  · change (p.rep i)⁻¹ * p.rep i = affineVec i (toAffine n i p) i
    simp [affineVec, inv_mul_cancel₀ hp]
  · intro j
    change (p.rep i)⁻¹ * p.rep (i.succAbove j) = affineVec i (toAffine n i p) (i.succAbove j)
    simp [affineVec, toAffine, div_eq_inv_mul]

private lemma rep_eq_smul_affineVec {n : ℕ} (i : Fin (n + 1)) {p : ProjSpace n}
    (hp : p ∈ stdChart n i) : p.rep = p.rep i • affineVec i (toAffine n i p) := by
  funext k
  refine i.succAboveCases (by simp [affineVec]) (fun j => ?_) k
  simp only [affineVec, Fin.insertNth_apply_succAbove, toAffine, Pi.smul_apply,
    smul_eq_mul, mul_div_cancel₀ _ hp]

private noncomputable def dehomog {n : ℕ} (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (Fin.insertNth i 1 MvPolynomial.X) P

private lemma eval_dehomog {n : ℕ} (i : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (y : Fin n → ℂ) :
    MvPolynomial.eval y (dehomog i P) = MvPolynomial.eval (affineVec i y) P := by
  rw [dehomog, MvPolynomial.eval₂_eq', map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1; refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow]; congr 1
  refine i.succAboveCases (by simp [affineVec]) (fun j => by simp [affineVec]) k

private lemma eval_rep_eq_dehomog {n d : ℕ} (i : Fin (n + 1))
    {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P.IsHomogeneous d)
    {p : ProjSpace n} (hp : p ∈ stdChart n i) :
    MvPolynomial.eval p.rep P =
      (p.rep i) ^ d * MvPolynomial.eval (toAffine n i p) (dehomog i P) := by
  conv_lhs => rw [rep_eq_smul_affineVec i hp]
  rw [eval_smul_homog hP, eval_dehomog]

private noncomputable def homogPoly {n : ℕ} (i : Fin (n + 1)) (d : ℕ)
    (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ s ∈ P.support,
    MvPolynomial.C (P.coeff s) *
      (MvPolynomial.X i) ^ (d - ∑ j : Fin n, s j) *
      ∏ j : Fin n, (MvPolynomial.X (i.succAbove j)) ^ (s j)

private lemma homogPoly_isHomogeneous {n : ℕ} (i : Fin (n + 1)) {d : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hd : P.totalDegree ≤ d) :
    (homogPoly i d P).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hsle : ∑ j : Fin n, s j ≤ d :=
    (le_trans (by simp [Finsupp.sum_fintype]) (MvPolynomial.le_totalDegree hs)).trans hd
  have h1 : (MvPolynomial.C (P.coeff s) *
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (d - ∑ j, s j)).IsHomogeneous
      (0 + (d - ∑ j, s j)) :=
    (MvPolynomial.isHomogeneous_C _ _).mul
      (by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow (d - ∑ j, s j))
  have h2 : (∏ j : Fin n,
      (MvPolynomial.X (i.succAbove j) : MvPolynomial (Fin (n + 1)) ℂ) ^ (s j)).IsHomogeneous
      (∑ j : Fin n, s j) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j : Fin n => (MvPolynomial.X (i.succAbove j) : MvPolynomial (Fin (n + 1)) ℂ) ^ s j)
      (fun j => s j) fun j _ => by
        simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ _).pow (s j)
  convert h1.mul h2 using 1
  omega

private lemma eval_homogPoly {n : ℕ} (i : Fin (n + 1)) {d : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hd : P.totalDegree ≤ d)
    {p : ProjSpace n} (hp : p ∈ stdChart n i) :
    MvPolynomial.eval p.rep (homogPoly i d P) =
      (p.rep i) ^ d * MvPolynomial.eval (toAffine n i p) P := by
  rw [homogPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : ∑ j : Fin n, s j ≤ d :=
    (le_trans (by simp [Finsupp.sum_fintype]) (MvPolynomial.le_totalDegree hs)).trans hd
  simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, toAffine]
  have hprod : ∏ j : Fin n, p.rep (i.succAbove j) ^ s j =
      (p.rep i) ^ (∑ j : Fin n, s j) *
        ∏ j : Fin n, (p.rep (i.succAbove j) / p.rep i) ^ s j := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hp)]
  rw [hprod]
  have hpow : p.rep i ^ (d - ∑ j, s j) * p.rep i ^ (∑ j, s j) = p.rep i ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hsle]
  calc P.coeff s * p.rep i ^ (d - ∑ j, s j) *
        (p.rep i ^ (∑ j, s j) * ∏ j, (p.rep (i.succAbove j) / p.rep i) ^ s j)
      = P.coeff s * (p.rep i ^ (d - ∑ j, s j) * p.rep i ^ (∑ j, s j)) *
        ∏ j, (p.rep (i.succAbove j) / p.rep i) ^ s j := by ring
    _ = p.rep i ^ d * (P.coeff s * ∏ j, (p.rep (i.succAbove j) / p.rep i) ^ s j) := by
        rw [hpow]; ring

private def affineBasicOpen {n : ℕ} (i : Fin (n + 1)) (Q : MvPolynomial (Fin n) ℂ) :
    Set (ProjSpace n) :=
  { p ∈ stdChart n i | MvPolynomial.eval (toAffine n i p) Q ≠ 0 }

private lemma affineBasicOpen_isOpen {n : ℕ} (i : Fin (n + 1)) (Q : MvPolynomial (Fin n) ℂ) :
    (projZariski n).IsOpen (affineBasicOpen i Q) := by
  have heq : affineBasicOpen i Q =
      stdChart n i ∩ { p | ¬ vanishesAt (homogPoly i Q.totalDegree Q) p } := by
    ext p; change (_ ∧ _) ↔ _ ∧ ¬ MvPolynomial.eval p.rep _ = 0
    refine and_congr_right fun hp => ?_
    rw [eval_homogPoly i le_rfl hp, ← ne_eq, mul_ne_zero_iff]
    exact ⟨fun h => ⟨pow_ne_zero _ hp, h⟩, fun h => h.2⟩
  rw [heq]
  exact (projZariski n).isOpen_inter _ _ (stdChart_isOpen n i)
    (projBasicOpen_isOpen (homogPoly_isHomogeneous i le_rfl))

private lemma affineFrac_isProjReg {n : ℕ} (X : Set (ProjSpace n)) (i : Fin (n + 1))
    (P Q : MvPolynomial (Fin n) ℂ) :
    (varietySpace n X).isReg (Subtype.val ⁻¹' affineBasicOpen i Q)
      (fun q => MvPolynomial.eval (toAffine n i q.1) P /
        MvPolynomial.eval (toAffine n i q.1) Q) := by
  rintro p ⟨hpi, hpQ⟩
  let d := max P.totalDegree Q.totalDegree
  refine ⟨d, homogPoly i d P, homogPoly i d Q,
    homogPoly_isHomogeneous i (le_max_left _ _),
    homogPoly_isHomogeneous i (le_max_right _ _),
    affineBasicOpen i Q, affineBasicOpen_isOpen i Q, ⟨hpi, hpQ⟩,
    fun q _ ⟨hqi, hqQ⟩ => ?_⟩
  rw [eval_homogPoly i (le_max_left _ _) hqi, eval_homogPoly i (le_max_right _ _) hqi]
  exact ⟨mul_ne_zero (pow_ne_zero d hqi) hqQ,
    (mul_div_mul_left _ _ (pow_ne_zero d hqi)).symm⟩

private lemma affinePoly_isProjReg {n : ℕ} (X : Set (ProjSpace n)) (i : Fin (n + 1))
    (P : MvPolynomial (Fin n) ℂ) :
    (varietySpace n X).isReg (Subtype.val ⁻¹' stdChart n i)
      (fun q => MvPolynomial.eval (toAffine n i q.1) P) := by
  rintro p hpi
  let d := P.totalDegree
  refine ⟨d, homogPoly i d P, (MvPolynomial.X i) ^ d,
    homogPoly_isHomogeneous i le_rfl,
    (by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow d),
    stdChart n i, stdChart_isOpen n i, hpi, fun q _ hqi => ?_⟩
  rw [eval_homogPoly i le_rfl hqi, map_pow, MvPolynomial.eval_X]
  exact ⟨pow_ne_zero d hqi, (mul_div_cancel_left₀ _ (pow_ne_zero d hqi)).symm⟩

private lemma exists_affineBasicOpen_sub {n : ℕ} {i : Fin (n + 1)}
    {W : Set (ProjSpace n)} (hW : (projZariski n).IsOpen W)
    {p : ProjSpace n} (hpi : p ∈ stdChart n i) (hpW : p ∈ W) :
    ∃ C : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval (toAffine n i p) C ≠ 0 ∧ affineBasicOpen i C ⊆ W := by
  rcases (projZariski_isOpen_iff W).mp hW with ⟨S, hS, hWc⟩
  have hnot : p ∉ Wᶜ := fun hc => hc hpW
  rw [hWc] at hnot
  change ¬ ∀ q ∈ S, _ at hnot; simp only [not_forall] at hnot
  rcases hnot with ⟨q, hqS, hnq⟩
  refine ⟨dehomog i q.2, ?_, fun r ⟨hri, hrC⟩ => ?_⟩
  · intro h0
    apply hnq
    change MvPolynomial.eval p.rep q.2 = 0
    rw [eval_rep_eq_dehomog i (hS q hqS) hpi, h0, mul_zero]
  · by_contra hrW
    have hrc : r ∈ Wᶜ := hrW
    rw [hWc] at hrc
    have hv : MvPolynomial.eval r.rep q.2 = 0 := hrc q hqS
    rw [eval_rep_eq_dehomog i (hS q hqS) hri] at hv
    exact hrC ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hri))

private lemma varietyOpen_affineBasic {n : ℕ} {X : Set (ProjSpace n)}
    {i : Fin (n + 1)} {V : Set X} (hV : (varietySpace n X).topo.IsOpen V)
    {p : X} (hpi : p.1 ∈ stdChart n i) (hpV : p ∈ V) :
    ∃ C : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval (toAffine n i p.1) C ≠ 0 ∧
      (Subtype.val ⁻¹' affineBasicOpen i C : Set X) ⊆ V := by
  rcases (by
    let _ : TopologicalSpace (ProjSpace n) := projZariski n
    exact isOpen_induced_iff.mp hV :
    ∃ W, (projZariski n).IsOpen W ∧ Subtype.val ⁻¹' W = V) with ⟨W, hW, rfl⟩
  rcases exists_affineBasicOpen_sub hW hpi hpV with ⟨C, hC, hsub⟩
  exact ⟨C, hC, preimage_mono hsub⟩

private lemma projReg_local_affineFrac {n : ℕ} {X : Set (ProjSpace n)}
    {i : Fin (n + 1)} {V : Set X} (hV : (varietySpace n X).topo.IsOpen V)
    {f : X → ℂ} (hf : (varietySpace n X).isReg V f)
    {p : X} (hpi : p.1 ∈ stdChart n i) (hpV : p ∈ V) :
    ∃ A B C : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval (toAffine n i p.1) B ≠ 0 ∧
      MvPolynomial.eval (toAffine n i p.1) C ≠ 0 ∧
      (Subtype.val ⁻¹' affineBasicOpen i C : Set X) ⊆ V ∧
      ∀ q : X, q.1 ∈ affineBasicOpen i (B * C) →
        f q = MvPolynomial.eval (toAffine n i q.1) A /
          MvPolynomial.eval (toAffine n i q.1) B := by
  rcases hf p hpV with ⟨d, P, Q, hP, hQ, W, hW, hpW, he⟩
  rcases (by
    let _ : TopologicalSpace (ProjSpace n) := projZariski n
    exact isOpen_induced_iff.mp hV :
    ∃ WV, (projZariski n).IsOpen WV ∧ Subtype.val ⁻¹' WV = V) with ⟨WV, hWV, rfl⟩
  rcases exists_affineBasicOpen_sub ((projZariski n).isOpen_inter WV W hWV hW) hpi
    ⟨hpV, hpW⟩ with ⟨C, hC, hsub⟩
  refine ⟨dehomog i P, dehomog i Q, C, ?_, hC,
    fun q hq => (hsub hq).1, fun q ⟨hqi, hqBC⟩ => ?_⟩
  · intro h0
    have hn := (he p hpV hpW).1
    rw [eval_rep_eq_dehomog i hQ hpi, h0, mul_zero] at hn
    exact hn rfl
  · rw [map_mul] at hqBC
    have hqB : MvPolynomial.eval (toAffine n i q.1) (dehomog i Q) ≠ 0 :=
      left_ne_zero_of_mul hqBC
    have hqC : MvPolynomial.eval (toAffine n i q.1) C ≠ 0 := right_ne_zero_of_mul hqBC
    have hqVW := hsub ⟨hqi, hqC⟩
    rw [(he q hqVW.1 hqVW.2).2, eval_rep_eq_dehomog i hP hqi,
      eval_rep_eq_dehomog i hQ hqi, mul_div_mul_left _ _ (pow_ne_zero d hqi)]

private lemma local_ideal_uniform_denom {n : ℕ} (A : Set (Fin n → ℂ)) (x : Fin n → ℂ)
    (J : Ideal (MvPolynomial (Fin n) ℂ))
    (hloc : ∀ P : MvPolynomial (Fin n) ℂ, (∀ y ∈ A, MvPolynomial.eval y P = 0) →
      ∃ Q : MvPolynomial (Fin n) ℂ, MvPolynomial.eval x Q ≠ 0 ∧ Q * P ∈ J) :
    ∃ Q₀ : MvPolynomial (Fin n) ℂ, MvPolynomial.eval x Q₀ ≠ 0 ∧
      ∀ P : MvPolynomial (Fin n) ℂ, (∀ y ∈ A, MvPolynomial.eval y P = 0) →
        Q₀ * P ∈ J := by
  let IA : Ideal (MvPolynomial (Fin n) ℂ) :=
    { carrier := { P | ∀ y ∈ A, MvPolynomial.eval y P = 0 }
      add_mem' := fun h₁ h₂ y hy => by simp [map_add, h₁ y hy, h₂ y hy]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c _ h y hy => by simp [smul_eq_mul, map_mul, h y hy] }
  rcases (IsNoetherian.noetherian IA) with ⟨G, hG⟩
  have hch : ∀ g : { a // a ∈ G }, ∃ Q : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval x Q ≠ 0 ∧ Q * g.1 ∈ J := fun g => by
    have hIA : g.1 ∈ IA := hG ▸ Ideal.subset_span g.2
    exact hloc g.1 hIA
  let qfn : { a // a ∈ G } → MvPolynomial (Fin n) ℂ := fun g => Classical.choose (hch g)
  let Q₀ : MvPolynomial (Fin n) ℂ := Finset.prod G.attach qfn
  have hQ₀ : MvPolynomial.eval x Q₀ ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun g _ => (Classical.choose_spec (hch g)).1
  refine ⟨Q₀, hQ₀, fun P hP => ?_⟩
  have hIA : P ∈ IA := hP
  rw [← hG] at hIA
  refine Submodule.span_induction (fun g hg => ?_) (by simp)
    (fun a b _ _ ha hb => by rw [mul_add]; exact J.add_mem ha hb)
    (fun c a _ ha => by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c ha) hIA
  have hdvd : qfn ⟨g, hg⟩ ∣ Q₀ :=
    Finset.dvd_prod_of_mem qfn (Finset.mem_attach G ⟨g, hg⟩)
  rcases hdvd with ⟨R, hR⟩
  rw [hR, mul_comm _ R, mul_assoc]
  exact J.mul_mem_left R (Classical.choose_spec (hch ⟨g, hg⟩)).2

private lemma affineClosed_of_projClosed {n : ℕ} (i : Fin (n + 1))
    {Z : Set (ProjSpace n)} (hZ : @IsClosed (ProjSpace n) (projZariski n) Z)
    {y : Fin n → ℂ}
    (hvan : ∀ P : MvPolynomial (Fin n) ℂ,
      (∀ z ∈ toAffine n i '' (Z ∩ stdChart n i), MvPolynomial.eval z P = 0) →
      MvPolynomial.eval y P = 0) :
    fromAffine n i y ∈ Z ∩ stdChart n i := by
  refine ⟨?_, fromAffine_mem_stdChart n i y⟩
  rcases (projZariski_isClosed_iff Z).mp hZ with ⟨S, hS, rfl⟩
  intro q hq
  change MvPolynomial.eval (fromAffine n i y).rep q.2 = 0
  rw [eval_rep_eq_dehomog i (hS q hq) (fromAffine_mem_stdChart n i y),
    toAffine_fromAffine]
  suffices h0 : MvPolynomial.eval y (dehomog i q.2) = 0 by rw [h0, mul_zero]
  refine hvan (dehomog i q.2) ?_
  rintro _ ⟨r, ⟨hrZ, hri⟩, rfl⟩
  have hrv : MvPolynomial.eval r.rep q.2 = 0 := hrZ q hq
  rw [eval_rep_eq_dehomog i (hS q hq) hri] at hrv
  exact (mul_eq_zero.mp hrv).resolve_left (pow_ne_zero _ hri)

private lemma mvPoly_hasStrictFDerivAt {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) :
    HasStrictFDerivAt (fun y : Fin n → ℂ => MvPolynomial.eval y P)
      (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j P) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.C c)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        exact ContinuousLinearMap.ext fun v => by simp
    rw [h0]
    simpa only [MvPolynomial.eval_C] using
      hasStrictFDerivAt_const (𝕜 := ℂ) c x
  | add P₁ P₂ ih₁ ih₂ =>
    have hsum : (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (P₁ + P₂)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) =
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j P₁) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) +
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j P₂) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ContinuousLinearMap.ext fun v => by simp [add_mul]
    rw [hsum]
    have hfn : (fun y : Fin n → ℂ => MvPolynomial.eval y (P₁ + P₂)) =
        (fun y => MvPolynomial.eval y P₁ + MvPolynomial.eval y P₂) :=
      funext fun y => map_add (MvPolynomial.eval y) P₁ P₂
    have h12 := HasStrictFDerivAt.add ih₁ ih₂
    have hfn' : (fun y : Fin n → ℂ => MvPolynomial.eval y P₁ + MvPolynomial.eval y P₂) =
        (fun y => MvPolynomial.eval y (P₁ + P₂)) := hfn.symm
    exact hfn' ▸ h12
  | mul_X P k ih =>
    have hk : HasStrictFDerivAt (fun y : Fin n → ℂ => y k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).hasStrictFDerivAt
    have hmul := ih.mul hk
    have hmul_fn : ((fun y : Fin n → ℂ => MvPolynomial.eval y P) * (fun y => y k)) =
        (fun y => MvPolynomial.eval y (P * MvPolynomial.X k)) :=
      funext fun y => by change MvPolynomial.eval y P * y k = _; rw [map_mul, MvPolynomial.eval_X]
    rw [hmul_fn] at hmul
    have hderiv_eq :
        (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (P * MvPolynomial.X k)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) =
        MvPolynomial.eval x P •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k +
        x k • ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j P) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hpd : ∀ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (P * MvPolynomial.X k)) =
          (if k = j then MvPolynomial.eval x P else 0) +
            x k * MvPolynomial.eval x (MvPolynomial.pderiv j P) := fun j => by
        rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hkj : k = j <;> simp [hkj, smul_eq_mul]
      simp only [hpd, sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
      congr 1
      rw [show (∑ j : Fin n, (if k = j then MvPolynomial.eval x P else 0) * v j) =
          ∑ j : Fin n, if k = j then MvPolynomial.eval x P * v j else 0 from
        Finset.sum_congr rfl fun j _ => by by_cases h : k = j <;> simp [h],
        Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]
    rwa [hderiv_eq]

private lemma polyTuple_hasStrictFDerivAt {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasStrictFDerivAt (fun (y : Fin n → ℂ) (k : Fin m) => MvPolynomial.eval y (F k))
      (ContinuousLinearMap.pi fun k : Fin m =>
        ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (F k)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) x :=
  hasStrictFDerivAt_pi.mpr fun k => mvPoly_hasStrictFDerivAt (F k) x

private lemma clm_surjective_of_rows_linIndep {n m : ℕ} (M : Fin m → Fin n → ℂ)
    (hli : LinearIndependent ℂ M) :
    LinearMap.range ((ContinuousLinearMap.pi fun k : Fin m =>
      ∑ j : Fin n, M k j •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).toLinearMap) = ⊤ := by
  rw [LinearMap.range_eq_top]
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    (ContinuousLinearMap.pi fun k : Fin m =>
      ∑ j : Fin n, M k j •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).toLinearMap
  let Lt : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c j => ∑ k : Fin m, c k * M k j
      map_add' := fun a b => funext fun j => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => funext fun j => by simp [mul_assoc, Finset.mul_sum] }
  have hLt_inj : Function.Injective Lt := by
    intro a b hab
    have h0 : ∑ k : Fin m, (a k - b k) • M k = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Pi.zero_apply]
      exact sub_eq_zero.mpr (congrFun hab j)
    have heq := Fintype.linearIndependent_iff.mp hli (a - b) h0
    exact funext fun k => sub_eq_zero.mp (heq k)
  by_contra hns
  have hlt : LinearMap.range L < ⊤ :=
    lt_top_iff_ne_top.mpr (fun h => hns (LinearMap.range_eq_top.mp h))
  rcases Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance with ⟨φ, hφne, hφ0⟩
  let c : Fin m → ℂ := fun k => φ (Pi.single k 1)
  have hcne : c ≠ 0 := by
    intro hc0; apply hφne; refine LinearMap.ext fun w => ?_
    have hw : w = ∑ k : Fin m, w k • Pi.single k (1 : ℂ) := by
      funext k; simp [Pi.single_apply]
    rw [hw, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, show φ (Pi.single k 1) = c k from rfl, hc0, Pi.zero_apply, smul_zero]
  have hLtc : Lt c = 0 := by
    funext j
    have hj : φ (L (Pi.single j 1)) = 0 := by
      exact (Submodule.eq_bot_iff _).mp hφ0 (φ (L (Pi.single j 1)))
        ⟨L (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, rfl⟩
    have hLj : L (Pi.single j 1) = ∑ k : Fin m, M k j • Pi.single k (1 : ℂ) := by
      funext k; simp [L, Pi.single_apply]
    rw [hLj, map_sum] at hj
    simpa [Lt, c, mul_comm] using hj
  exact hcne (hLt_inj (hLtc.trans (map_zero Lt).symm))

private lemma exists_nonvanish_on_X {n d : ℕ} {X : Set (ProjSpace n)}
    (i : Fin (n + 1)) (hXcl : @IsClosed (ProjSpace n) (projZariski n) X)
    {x : Fin n → ℂ} (f : Fin (n - d) → MvPolynomial (Fin n) ℂ) (g : MvPolynomial (Fin n) ℂ)
    (hfx : ∀ k, MvPolynomial.eval x (f k) = 0) (hgx : MvPolynomial.eval x g = 0)
    (hXloc : ∀ P : MvPolynomial (Fin n) ℂ,
      (∀ y ∈ toAffine n i '' (X ∩ stdChart n i), MvPolynomial.eval y P = 0) →
      ∃ Q : MvPolynomial (Fin n) ℂ,
        MvPolynomial.eval x Q ≠ 0 ∧ Q * P ∈ Ideal.span (Set.range f))
    (hli : LinearIndependent ℂ (Fin.snoc
      (fun (k : Fin (n - d)) (j : Fin n) => MvPolynomial.eval x (MvPolynomial.pderiv j (f k)))
      (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g)))) :
    ∃ q ∈ X ∩ stdChart n i, MvPolynomial.eval (toAffine n i q) g ≠ 0 := by
  rcases local_ideal_uniform_denom _ x (Ideal.span (Set.range f)) hXloc with
    ⟨Q₀, hQ₀, hQ₀mem⟩
  let F : Fin (n - d + 1) → MvPolynomial (Fin n) ℂ := Fin.snoc f g
  let M : Fin (n - d + 1) → Fin n → ℂ := fun k j =>
    MvPolynomial.eval x (MvPolynomial.pderiv j (F k))
  have hM : M = Fin.snoc
      (fun (k : Fin (n - d)) (j : Fin n) => MvPolynomial.eval x (MvPolynomial.pderiv j (f k)))
      (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g)) := by
    funext k j; refine Fin.lastCases (by simp [M, F]) (fun r => by simp [M, F]) k
  let f' := ContinuousLinearMap.pi fun k : Fin (n - d + 1) =>
    ∑ j : Fin n, M k j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j
  have hfd : HasStrictFDerivAt (fun (y : Fin n → ℂ) k => MvPolynomial.eval y (F k)) f' x :=
    polyTuple_hasStrictFDerivAt F x
  have hsurj : LinearMap.range f'.toLinearMap = ⊤ :=
    clm_surjective_of_rows_linIndep M (hM ▸ hli)
  have hcomp : (LinearMap.ker f'.toLinearMap).ClosedComplemented :=
    let ⟨Q, hQ⟩ := (LinearMap.ker f'.toLinearMap).exists_isCompl
    ⟨((LinearMap.ker f'.toLinearMap).projectionOnto Q hQ).toContinuousLinearMap,
      (LinearMap.ker f'.toLinearMap).projectionOnto_apply_left hQ⟩
  let idat := hfd.implicitFunctionDataOfComplemented _ f' hsurj hcomp
  have hFx0 : (fun k => MvPolynomial.eval x (F k)) = 0 := by
    funext k; refine Fin.lastCases (by simpa [F] using hgx) (fun r => by simpa [F] using hfx r) k
  have hQcont : Continuous (fun y : Fin n → ℂ => MvPolynomial.eval y Q₀) :=
    continuous_iff_continuousAt.mpr fun z => (mvPoly_hasStrictFDerivAt Q₀ z).continuousAt
  have hQnhds : { y : Fin n → ℂ | MvPolynomial.eval y Q₀ ≠ 0 } ∈ nhds x :=
    (isOpen_ne.preimage hQcont).mem_nhds hQ₀
  have hmap : Filter.map idat.leftFun (nhds x) = nhds (0 : Fin (n - d + 1) → ℂ) := by
    simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hFx0] using idat.map_nhds_eq
  have himg : idat.leftFun '' { y | MvPolynomial.eval y Q₀ ≠ 0 } ∈
      nhds (0 : Fin (n - d + 1) → ℂ) := by
    rw [← hmap]; exact Filter.image_mem_map hQnhds
  rcases Metric.mem_nhds_iff.mp himg with ⟨ε, hε, hball⟩
  let w : Fin (n - d + 1) → ℂ := Fin.snoc 0 ((ε / 2 : ℝ) : ℂ)
  have hw : w ∈ Metric.ball (0 : Fin (n - d + 1) → ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro k; refine Fin.lastCases ?_ (fun r => by simp [w, hε]) k
    simp only [w, Fin.snoc_last, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  rcases hball hw with ⟨y, hyQ, hyF⟩
  have hyf : ∀ r : Fin (n - d), MvPolynomial.eval y (f r) = 0 := fun r => by
    simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F, w]
      using congrFun hyF r.castSucc
  have hyg : MvPolynomial.eval y g = ((ε / 2 : ℝ) : ℂ) := by
    simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F, w]
      using congrFun hyF (Fin.last (n - d))
  have hyX : fromAffine n i y ∈ X ∩ stdChart n i :=
    affineClosed_of_projClosed i hXcl fun P hP => by
      have hm := hQ₀mem P hP
      have hz : MvPolynomial.eval y (Q₀ * P) = 0 :=
        Submodule.span_induction (by rintro _ ⟨r, rfl⟩; exact hyf r) (by simp)
          (fun _ _ _ _ h1 h2 => by simp [map_add, h1, h2])
          (fun c _ _ h1 => by simp [smul_eq_mul, map_mul, h1]) hm
      rw [map_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hyQ
  refine ⟨fromAffine n i y, hyX, ?_⟩
  rw [toAffine_fromAffine, hyg]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε))

private lemma exists_derivation_on_gen {n d : ℕ} {X : Set (ProjSpace n)}
    (i : Fin (n + 1)) {q : X} (hqi : q.1 ∈ stdChart n i)
    (f : Fin (n - d) → MvPolynomial (Fin n) ℂ) (g : MvPolynomial (Fin n) ℂ)
    (hQ₀ : MvPolynomial (Fin n) ℂ)
    (hQ₀q : MvPolynomial.eval (toAffine n i q.1) hQ₀ ≠ 0)
    (hQ₀mem : ∀ P : MvPolynomial (Fin n) ℂ,
      (∀ z ∈ toAffine n i '' (X ∩ stdChart n i), MvPolynomial.eval z P = 0) →
      hQ₀ * P ∈ Ideal.span (Set.range f))
    (hfx : ∀ k, MvPolynomial.eval (toAffine n i q.1) (f k) = 0)
    (v : Fin n → ℂ)
    (hvf : ∀ k : Fin (n - d),
      ∑ j : Fin n, MvPolynomial.eval (toAffine n i q.1) (MvPolynomial.pderiv j (f k)) * v j = 0)
    (hvg : ∑ j : Fin n, MvPolynomial.eval (toAffine n i q.1) (MvPolynomial.pderiv j g) * v j = 1)
    {V : Set X} (hV : (varietySpace n X).topo.IsOpen V) (hqV : q ∈ V)
    (hVsub : V ⊆ Subtype.val ⁻¹' stdChart n i) :
    ∃ D₀ : tangentModule (varietySpace n X) q,
      D₀.1 (mkStalk (varietySpace n X) hV hqV
        (fun r => MvPolynomial.eval (toAffine n i r.1) g)
        ((varietySpace n X).isReg_mono _ V _ hVsub (affinePoly_isProjReg X i g))) = 1 := by
  let S := varietySpace n X
  let y := toAffine n i q.1
  let dp : MvPolynomial (Fin n) ℂ → ℂ := fun P =>
    ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j P) * v j
  have hdp_add : ∀ P₁ P₂, dp (P₁ + P₂) = dp P₁ + dp P₂ := fun P₁ P₂ => by
    simp [dp, map_add, add_mul, Finset.sum_add_distrib]
  have hdp_mul : ∀ P₁ P₂,
      dp (P₁ * P₂) = MvPolynomial.eval y P₁ * dp P₂ + MvPolynomial.eval y P₂ * dp P₁ :=
    fun P₁ P₂ => by
      simp only [dp, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hdp_C : ∀ c : ℂ, dp (MvPolynomial.C c) = 0 := fun c => by simp [dp]
  have hdp_span : ∀ P ∈ Ideal.span (Set.range f),
      MvPolynomial.eval y P = 0 ∧ dp P = 0 := fun P hP =>
    Submodule.span_induction
      (by rintro _ ⟨k, rfl⟩; exact ⟨hfx k, hvf k⟩)
      ⟨by simp, by simp [dp]⟩
      (fun a b _ _ ha hb => by simp [map_add, hdp_add, ha, hb])
      (fun c a _ ha => by simp [smul_eq_mul, map_mul, hdp_mul, ha]) hP
  have hdp_van : ∀ P : MvPolynomial (Fin n) ℂ,
      (∀ z ∈ toAffine n i '' (X ∩ stdChart n i), MvPolynomial.eval z P = 0) →
      MvPolynomial.eval y P = 0 ∧ dp P = 0 := fun P hP => by
    have ⟨hev, hd⟩ := hdp_span (hQ₀ * P) (hQ₀mem P hP)
    rw [map_mul] at hev
    have hP0 : MvPolynomial.eval y P = 0 := (mul_eq_zero.mp hev).resolve_left hQ₀q
    rw [hdp_mul, hP0, zero_mul, add_zero] at hd
    exact ⟨hP0, (mul_eq_zero.mp hd).resolve_left hQ₀q⟩
  let dfrac (A B : MvPolynomial (Fin n) ℂ) : ℂ :=
    (dp A * MvPolynomial.eval y B - MvPolynomial.eval y A * dp B) /
      (MvPolynomial.eval y B) ^ 2
  have hdfrac_eq : ∀ A₁ B₁ A₂ B₂ C : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval y B₁ ≠ 0 → MvPolynomial.eval y B₂ ≠ 0 → MvPolynomial.eval y C ≠ 0 →
      (∀ r : X, r.1 ∈ affineBasicOpen i (B₁ * B₂ * C) →
        MvPolynomial.eval (toAffine n i r.1) A₁ / MvPolynomial.eval (toAffine n i r.1) B₁ =
        MvPolynomial.eval (toAffine n i r.1) A₂ / MvPolynomial.eval (toAffine n i r.1) B₂) →
      dfrac A₁ B₁ = dfrac A₂ B₂ := by
    intro A₁ B₁ A₂ B₂ C hB₁ hB₂ hC heq
    let P := B₁ * B₂ * C * (A₁ * B₂ - A₂ * B₁)
    have hPvan : ∀ z ∈ toAffine n i '' (X ∩ stdChart n i), MvPolynomial.eval z P = 0 := by
      rintro _ ⟨r, ⟨hrX, hri⟩, rfl⟩
      simp only [P, map_mul, map_sub]
      by_cases hnz : MvPolynomial.eval (toAffine n i r) (B₁ * B₂ * C) = 0
      · simp only [map_mul] at hnz; rw [hnz, zero_mul]
      · have hr := heq ⟨r, hrX⟩ ⟨hri, hnz⟩
        simp only [map_mul] at hnz
        have hr1 : MvPolynomial.eval (toAffine n i r) B₁ ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
        have hr2 : MvPolynomial.eval (toAffine n i r) B₂ ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
        rw [div_eq_div_iff hr1 hr2] at hr
        rw [sub_eq_zero.mpr hr, mul_zero]
    have ⟨hev, hd⟩ := hdp_van P hPvan
    have hbbc : MvPolynomial.eval y (B₁ * B₂ * C) ≠ 0 := by
      simp only [map_mul]; exact mul_ne_zero (mul_ne_zero hB₁ hB₂) hC
    have hdiff0 : MvPolynomial.eval y (A₁ * B₂ - A₂ * B₁) = 0 := by
      change MvPolynomial.eval y ((B₁ * B₂ * C) * (A₁ * B₂ - A₂ * B₁)) = 0 at hev
      rw [map_mul] at hev; exact (mul_eq_zero.mp hev).resolve_left hbbc
    have hddiff0 : dp (A₁ * B₂ - A₂ * B₁) = 0 := by
      change dp ((B₁ * B₂ * C) * (A₁ * B₂ - A₂ * B₁)) = 0 at hd
      rw [hdp_mul, hdiff0, zero_mul, add_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hbbc
    have hdp_sub : dp (A₁ * B₂ - A₂ * B₁) = dp (A₁ * B₂) - dp (A₂ * B₁) := by
      have := hdp_add (A₁ * B₂ - A₂ * B₁) (A₂ * B₁)
      rw [sub_add_cancel] at this; linear_combination this.symm
    rw [hdp_sub, hdp_mul, hdp_mul] at hddiff0
    simp only [map_sub, map_mul] at hdiff0
    have hAB : MvPolynomial.eval y A₁ * MvPolynomial.eval y B₂ =
        MvPolynomial.eval y A₂ * MvPolynomial.eval y B₁ := sub_eq_zero.mp hdiff0
    simp only [dfrac]
    rw [div_eq_div_iff (pow_ne_zero 2 hB₁) (pow_ne_zero 2 hB₂)]
    linear_combination (MvPolynomial.eval y B₁ * MvPolynomial.eval y B₂) * hddiff0 -
      (dp B₁ * MvPolynomial.eval y B₂ + MvPolynomial.eval y B₁ * dp B₂) * hdiff0
  have hrep : ∀ a : regStalk S q, ∃ A B C : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval y B ≠ 0 ∧ MvPolynomial.eval y C ≠ 0 ∧
      ∃ (W : Set X) (hW : S.topo.IsOpen W) (hqW : q ∈ W) (f : X → ℂ) (hf : S.isReg W f),
        a = mkStalk S hW hqW f hf ∧
        (Subtype.val ⁻¹' affineBasicOpen i C : Set X) ⊆ W ∧
        ∀ r : X, r.1 ∈ affineBasicOpen i (B * C) →
          f r = MvPolynomial.eval (toAffine n i r.1) A /
            MvPolynomial.eval (toAffine n i r.1) B := by
    rintro ⟨_, W, hW, hqW, f, hf, rfl⟩
    rcases projReg_local_affineFrac hW hf hqi hqW with ⟨A, B, C, hB, hC, hsub, he⟩
    exact ⟨A, B, C, hB, hC, W, hW, hqW, f, hf, rfl, hsub, he⟩
  let Dfn : regStalk S q → ℂ := fun a =>
    dfrac (Classical.choose (hrep a)) (Classical.choose (Classical.choose_spec (hrep a)))
  have hDfn_eq : ∀ (a : regStalk S q) (A B C : MvPolynomial (Fin n) ℂ)
      (hB : MvPolynomial.eval y B ≠ 0) (hC : MvPolynomial.eval y C ≠ 0)
      (W : Set X) (hW : S.topo.IsOpen W) (hqW : q ∈ W) (f : X → ℂ) (hf : S.isReg W f),
      a = mkStalk S hW hqW f hf →
      (∀ r : X, r.1 ∈ affineBasicOpen i (B * C) →
        f r = MvPolynomial.eval (toAffine n i r.1) A /
          MvPolynomial.eval (toAffine n i r.1) B) →
      Dfn a = dfrac A B := by
    intro a A B C hB hC W hW hqW f hf ha he
    let h := hrep a
    let A₁ := Classical.choose h
    let B₁ := Classical.choose (Classical.choose_spec h)
    let h2 := Classical.choose_spec (Classical.choose_spec h)
    let C₁ := Classical.choose h2
    rcases Classical.choose_spec h2 with
      ⟨hB₁, hC₁, W₁, hW₁, hqW₁, f₁, hf₁, ha₁, _, he₁⟩
    rcases eq_on_open_of_stalk_eq S hW₁ hW hqW₁ hqW hf₁ hf (ha₁.symm.trans ha) with
      ⟨W₃, hW₃, hq₃, _, heq₃⟩
    rcases varietyOpen_affineBasic hW₃ hqi hq₃ with ⟨C₃, hC₃, hsub₃⟩
    refine hdfrac_eq A₁ B₁ A B (C₁ * C * C₃) hB₁ hB
      (by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero hC₁ hC) hC₃)
      fun r ⟨hri, hnz⟩ => ?_
    simp only [map_mul] at hnz
    have hrB₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hrB := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
    have hrcc := right_ne_zero_of_mul hnz
    have hrC₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hrcc)
    have hrC := right_ne_zero_of_mul (left_ne_zero_of_mul hrcc)
    have hrC₃ := right_ne_zero_of_mul hrcc
    rw [← he₁ r ⟨hri, by rw [map_mul]; exact mul_ne_zero hrB₁ hrC₁⟩,
      ← he r ⟨hri, by rw [map_mul]; exact mul_ne_zero hrB hrC⟩]
    exact heq₃ r (hsub₃ ⟨hri, hrC₃⟩)
  have hD_der : IsStalkDerivation S q Dfn := by
    refine ⟨fun a₁ a₂ => ?_, fun c a => ?_, fun a₁ a₂ => ?_⟩
    · rcases hrep a₁ with ⟨A₁, B₁, C₁, hB₁, hC₁, W₁, hW₁, hq₁, f₁, hf₁, ha₁, _, he₁⟩
      rcases hrep a₂ with ⟨A₂, B₂, C₂, hB₂, hC₂, W₂, hW₂, hq₂, f₂, hf₂, ha₂, _, he₂⟩
      rw [hDfn_eq a₁ A₁ B₁ C₁ hB₁ hC₁ W₁ hW₁ hq₁ f₁ hf₁ ha₁ he₁,
        hDfn_eq a₂ A₂ B₂ C₂ hB₂ hC₂ W₂ hW₂ hq₂ f₂ hf₂ ha₂ he₂,
        hDfn_eq (a₁ + a₂) (A₁ * B₂ + A₂ * B₁) (B₁ * B₂) (C₁ * C₂)
          (by simp [map_mul, hB₁, hB₂]) (by simp [map_mul, hC₁, hC₂])
          (W₁ ∩ W₂) (S.topo.isOpen_inter W₁ W₂ hW₁ hW₂) ⟨hq₁, hq₂⟩ (f₁ + f₂)
          (S.isReg_add _ _ _ (S.isReg_mono _ _ _ inter_subset_left hf₁)
            (S.isReg_mono _ _ _ inter_subset_right hf₂))
          (by rw [ha₁, ha₂]; rfl) (fun r ⟨hri, hnz⟩ => by
            simp only [map_mul] at hnz
            have hrB₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
            have hrB₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
            have hrC₁ := left_ne_zero_of_mul (right_ne_zero_of_mul hnz)
            have hrC₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hnz)
            change f₁ r + f₂ r = _
            rw [he₁ r ⟨hri, by simp [map_mul, hrB₁, hrC₁]⟩,
              he₂ r ⟨hri, by simp [map_mul, hrB₂, hrC₂]⟩,
              div_add_div _ _ hrB₁ hrB₂]
            simp [map_add, map_mul]; ring)]
      simp only [dfrac, hdp_add, hdp_mul, map_add, map_mul]
      field_simp [hB₁, hB₂]; ring
    · rcases hrep a with ⟨A, B, C, hB, hC, W, hW, hqW, f, hf, ha, _, he⟩
      rw [hDfn_eq a A B C hB hC W hW hqW f hf ha he,
        hDfn_eq (stalkConst S q c * a) (MvPolynomial.C c * A) B C hB hC W hW hqW
          (fun r => c * f r) (S.isReg_mul _ _ _ (S.isReg_const W c) hf)
          (by
            rw [ha]
            exact mkStalk_eq_of_eqOn S (S.topo.isOpen_inter univ W S.topo.isOpen_univ hW)
              hW hW ⟨trivial, hqW⟩ hqW hqW
              (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left (S.isReg_const univ c))
                (S.isReg_mono _ _ _ inter_subset_right hf))
              (S.isReg_mul _ _ _ (S.isReg_const W c) hf)
              (fun _ _ => rfl))
          (fun r hr => by
            rw [he r hr, map_mul, MvPolynomial.eval_C, mul_div_assoc])]
      simp only [dfrac, hdp_mul, hdp_C, map_mul, MvPolynomial.eval_C, mul_zero, add_zero]
      ring
    · rcases hrep a₁ with ⟨A₁, B₁, C₁, hB₁, hC₁, W₁, hW₁, hq₁, f₁, hf₁, ha₁, hs₁, he₁⟩
      rcases hrep a₂ with ⟨A₂, B₂, C₂, hB₂, hC₂, W₂, hW₂, hq₂, f₂, hf₂, ha₂, hs₂, he₂⟩
      have hev₁ : evalStalk S q a₁ = MvPolynomial.eval y A₁ / MvPolynomial.eval y B₁ := by
        rw [ha₁]; exact he₁ q ⟨hqi, by rw [map_mul]; exact mul_ne_zero hB₁ hC₁⟩
      have hev₂ : evalStalk S q a₂ = MvPolynomial.eval y A₂ / MvPolynomial.eval y B₂ := by
        rw [ha₂]; exact he₂ q ⟨hqi, by rw [map_mul]; exact mul_ne_zero hB₂ hC₂⟩
      rw [hev₁, hev₂,
        hDfn_eq a₁ A₁ B₁ C₁ hB₁ hC₁ W₁ hW₁ hq₁ f₁ hf₁ ha₁ he₁,
        hDfn_eq a₂ A₂ B₂ C₂ hB₂ hC₂ W₂ hW₂ hq₂ f₂ hf₂ ha₂ he₂,
        hDfn_eq (a₁ * a₂) (A₁ * A₂) (B₁ * B₂) (C₁ * C₂)
          (by simp [map_mul, hB₁, hB₂]) (by simp [map_mul, hC₁, hC₂])
          (W₁ ∩ W₂) (S.topo.isOpen_inter W₁ W₂ hW₁ hW₂) ⟨hq₁, hq₂⟩ (f₁ * f₂)
          (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left hf₁)
            (S.isReg_mono _ _ _ inter_subset_right hf₂))
          (by rw [ha₁, ha₂]; rfl) (fun r ⟨hri, hnz⟩ => by
            simp only [map_mul] at hnz
            have hrB₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
            have hrB₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
            have hrC₁ := left_ne_zero_of_mul (right_ne_zero_of_mul hnz)
            have hrC₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hnz)
            change f₁ r * f₂ r = _
            rw [he₁ r ⟨hri, by simp [map_mul, hrB₁, hrC₁]⟩,
              he₂ r ⟨hri, by simp [map_mul, hrB₂, hrC₂]⟩,
              div_mul_div_comm, map_mul, map_mul])]
      simp only [dfrac, hdp_mul, map_mul]
      field_simp [hB₁, hB₂]; ring
  refine ⟨⟨Dfn, hD_der⟩, ?_⟩
  rcases varietyOpen_affineBasic hV hqi hqV with ⟨C, hC, _⟩
  let gg : X → ℂ := fun r => MvPolynomial.eval (toAffine n i r.1) g
  have hgg : S.isReg V gg := S.isReg_mono _ V gg hVsub (affinePoly_isProjReg X i g)
  change Dfn (mkStalk S hV hqV gg hgg) = 1
  rw [hDfn_eq (mkStalk S hV hqV gg hgg) g 1 C (by simp) hC V hV hqV gg hgg rfl
    (fun r _ => by simp [gg])]
  have hdp1 : dp 1 = 0 := hdp_C 1
  simp only [dfrac, map_one, hdp1, mul_one, mul_zero, sub_zero, one_pow, div_one]
  exact hvg

private lemma exists_dual_last {n m : ℕ} (M : Fin (m + 1) → Fin n → ℂ)
    (hli : LinearIndependent ℂ M) :
    ∃ v : Fin n → ℂ,
      (∀ k : Fin m, ∑ j : Fin n, M k.castSucc j * v j = 0) ∧
      ∑ j : Fin n, M (Fin.last m) j * v j = 1 := by
  have hsurj := LinearMap.range_eq_top.mp (clm_surjective_of_rows_linIndep M hli)
  rcases hsurj (Pi.single (Fin.last m) 1) with ⟨v, hv⟩
  refine ⟨v, fun k => ?_, ?_⟩
  · simpa [Pi.single_apply, ne_of_lt (Fin.castSucc_lt_last k)] using congrFun hv k.castSucc
  · simpa [Pi.single_apply] using congrFun hv (Fin.last m)

private lemma hasSmoothLocalGenerators_of_smoothDivisor {n d : ℕ}
    {X Y : Set (ProjSpace n)}
    (hX : IsSmoothProjVariety n d X) (hY : IsSmoothDivisor n d X Y) :
    HasSmoothLocalGenerators n X Y := by
  let S := varietySpace n X
  let Z := subvarietySet X Y
  intro p
  rcases exists_stdChart p.1.1 with ⟨i, hpi⟩
  rcases hY.2.2.2.2.2 p.1.1 p.2 i hpi with ⟨f, g, hfX, hXloc, hgY, hYloc, hli⟩
  let x := toAffine n i p.1.1
  rcases local_ideal_uniform_denom _ x (Ideal.span (Set.range f)) hXloc with
    ⟨QX, hQX, hQXmem⟩
  rcases local_ideal_uniform_denom _ x (Ideal.span (insert g (Set.range f))) hYloc with
    ⟨QY, hQY, hQYmem⟩
  rcases exists_dual_last (Fin.snoc
    (fun (k : Fin (n - d)) (j : Fin n) => MvPolynomial.eval x (MvPolynomial.pderiv j (f k)))
    (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g))) hli with ⟨v₀, _, _⟩
  let Mpoly : Fin (n - d + 1) → Fin n → MvPolynomial (Fin n) ℂ :=
    Fin.snoc (fun k j => MvPolynomial.pderiv j (f k)) (fun j => MvPolynomial.pderiv j g)
  rcases Fintype.linearIndependent_iff.mp hli with _
  have hsub_inj : ∃ emb : Fin (n - d + 1) ↪ Fin n,
      Matrix.det (fun k l : Fin (n - d + 1) => MvPolynomial.eval x (Mpoly k (emb l))) ≠ 0 := by
    let A : Matrix (Fin (n - d + 1)) (Fin n) ℂ :=
      fun k j => MvPolynomial.eval x (Mpoly k j)
    have hA : LinearIndependent ℂ A := by
      have heqA : A = Fin.snoc
          (fun (k : Fin (n - d)) (j : Fin n) =>
            MvPolynomial.eval x (MvPolynomial.pderiv j (f k)))
          (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g)) := by
        funext k j
        exact Fin.lastCases (by dsimp [A, Mpoly, x]; simp)
          (fun r => by dsimp [A, Mpoly, x]; simp) k
      exact heqA ▸ hli
    have hspan_cols : Submodule.span ℂ (Set.range fun j : Fin n => fun k => A k j) = ⊤ := by
      by_contra hne
      rcases Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
        with ⟨φ, hφne, hφ0⟩
      let c : Fin (n - d + 1) → ℂ := fun k => φ (Pi.single k 1)
      have hrel : ∑ k, c k • A k = 0 := by
        funext j
        have hmem : (fun k => A k j) ∈
            Submodule.span ℂ (Set.range fun j' => fun k => A k j') :=
          Submodule.subset_span ⟨j, rfl⟩
        have h0 : φ (fun k => A k j) = 0 :=
          (Submodule.eq_bot_iff _).mp hφ0 _ ⟨_, hmem, rfl⟩
        have hsum : (fun k => A k j) = ∑ k, A k j • Pi.single k (1 : ℂ) := by
          funext k; simp [Pi.single_apply]
        rw [hsum, map_sum] at h0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← h0]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hc0 : ∀ k, c k = 0 := Fintype.linearIndependent_iff.mp hA c hrel
      apply hφne; refine LinearMap.ext fun w => ?_
      have hw : w = ∑ k, w k • Pi.single k (1 : ℂ) := by funext k; simp [Pi.single_apply]
      rw [hw, map_sum]
      exact Finset.sum_eq_zero fun k _ => by
        rw [map_smul, show φ (Pi.single k 1) = c k from rfl, hc0 k, smul_zero]
    rcases exists_linearIndependent ℂ (Set.range fun j : Fin n => fun k => A k j) with
      ⟨Bset, hBsub, hBspan, hBli⟩
    have hBtop : Submodule.span ℂ Bset = ⊤ := by rw [hBspan, hspan_cols]
    have hBfin : Bset.Finite := Set.Finite.subset (Set.finite_range _) hBsub
    let _ : Fintype Bset := hBfin.fintype
    have hBcard : Fintype.card Bset = n - d + 1 := by
      have hfr : Module.finrank ℂ (Submodule.span ℂ (Set.range (Subtype.val : Bset → _))) =
          Fintype.card Bset := finrank_span_eq_card hBli
      rw [Subtype.range_coe, hBtop, finrank_top, Module.finrank_pi (R := ℂ),
        Fintype.card_fin] at hfr
      exact hfr.symm
    let eB : Fin (n - d + 1) ≃ Bset := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hBcard])
    let embfn : Fin (n - d + 1) → Fin n := fun l => Classical.choose (hBsub (eB l).2)
    have hemb : ∀ l, (fun k => A k (embfn l)) = (eB l).1 :=
      fun l => Classical.choose_spec (hBsub (eB l).2)
    have hemb_inj : Function.Injective embfn := fun l₁ l₂ he =>
      eB.injective (Subtype.ext
        ((hemb l₁).symm.trans ((congrArg (fun j k => A k j) he).trans (hemb l₂))))
    let emb : Fin (n - d + 1) ↪ Fin n := ⟨embfn, hemb_inj⟩
    refine ⟨emb, ?_⟩
    let B : Matrix (Fin (n - d + 1)) (Fin (n - d + 1)) ℂ := fun k l => A k (emb l)
    have hBt : LinearIndependent ℂ B.transpose := by
      have h1 : B.transpose = fun l => (eB l).1 := funext fun l => hemb l
      rw [h1]; exact hBli.comp eB eB.injective
    have hdt : B.transpose.det ≠ 0 := by
      have hmul_inj : Function.Injective B.transpose.vecMul := fun u v huv => by
        have h0 := Fintype.linearIndependent_iff.mp hBt (u - v) (by
          funext k
          have hk := congrFun huv k
          simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply,
            Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, smul_eq_mul, Pi.zero_apply] at hk ⊢
          exact sub_eq_zero.mpr hk)
        exact funext fun l => sub_eq_zero.mp (h0 l)
      let Lbt : (Fin (n - d + 1) → ℂ) →ₗ[ℂ] (Fin (n - d + 1) → ℂ) :=
        { toFun := B.transpose.vecMul
          map_add' := fun u v => by
            funext k; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by simp [Matrix.smul_vecMul] }
      have hsurj_bt : Function.Surjective Lbt := LinearMap.injective_iff_surjective.mp hmul_inj
      let C : Matrix (Fin (n - d + 1)) (Fin (n - d + 1)) ℂ :=
        fun r => Classical.choose (hsurj_bt (Pi.single r 1))
      have hCB : C * B.transpose = 1 :=
        Matrix.ext fun r k => by
          have hk := congrFun (Classical.choose_spec (hsurj_bt (Pi.single r 1))) k
          rw [Matrix.mul_apply, Matrix.one_apply]
          simpa only [C, Lbt, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
            Pi.single_apply, eq_comm] using hk
      have hdet1 : C.det * B.transpose.det = 1 := by rw [← Matrix.det_mul, hCB, Matrix.det_one]
      exact right_ne_zero_of_mul_eq_one hdet1
    rwa [Matrix.det_transpose] at hdt
  rcases hsub_inj with ⟨emb, hdet⟩
  let detPoly : MvPolynomial (Fin n) ℂ :=
    Matrix.det (fun k l : Fin (n - d + 1) => Mpoly k (emb l))
  have hdetx : MvPolynomial.eval x detPoly ≠ 0 := by
    have hm : MvPolynomial.eval x detPoly =
        Matrix.det (fun k l : Fin (n - d + 1) => MvPolynomial.eval x (Mpoly k (emb l))) :=
      RingHom.map_det (MvPolynomial.eval x) (Matrix.of fun k l => Mpoly k (emb l))
    exact hm ▸ hdet
  let Qtot : MvPolynomial (Fin n) ℂ := QX * QY * detPoly
  have hQtotx : MvPolynomial.eval x Qtot ≠ 0 := by
    simp only [Qtot, map_mul]; exact mul_ne_zero (mul_ne_zero hQX hQY) hdetx
  let dom : Set X := Subtype.val ⁻¹' affineBasicOpen i Qtot
  have hdom : S.topo.IsOpen dom :=
    @isOpen_induced _ _ (projZariski n) Subtype.val _ (affineBasicOpen_isOpen i Qtot)
  have hpdom : p.1 ∈ dom := ⟨hpi, hQtotx⟩
  let gen : X → ℂ := fun q => MvPolynomial.eval (toAffine n i q.1) g
  have hgen_reg : S.isReg dom gen :=
    S.isReg_mono _ dom gen (fun _ h => h.1) (affinePoly_isProjReg X i g)
  have hvan : ∀ q ∈ dom ∩ Z, gen q = 0 := fun q hq =>
    hgY _ ⟨q.1, ⟨hq.2, hq.1.1⟩, rfl⟩
  have hspan : ∀ (q : X) (hq : q ∈ dom), q ∈ Z →
      idealStalk S Z q = Ideal.span {mkStalk S hdom hq gen hgen_reg} := by
    intro q hq hqZ
    have hqQY : MvPolynomial.eval (toAffine n i q.1) QY ≠ 0 := by
      have h := hq.2; simp only [Qtot, map_mul] at h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
    apply le_antisymm
    · rintro a ⟨W, hW, hqW, r, hr, hrvan, ha⟩
      rcases projReg_local_affineFrac hW hr hq.1 hqW with ⟨A, B, C, hB, hC, hCW, hreq⟩
      have hBCA : ∀ z ∈ toAffine n i '' (Y ∩ stdChart n i),
          MvPolynomial.eval z (B * C * A) = 0 := by
        rintro _ ⟨u, ⟨huY, hui⟩, rfl⟩
        simp only [map_mul]
        by_cases hbc : MvPolynomial.eval (toAffine n i u) (B * C) = 0
        · simp only [map_mul] at hbc; rw [hbc, zero_mul]
        · have huX : u ∈ X := hY.2.2.1 huY
          have hr0 : r ⟨u, huX⟩ = 0 :=
            hrvan ⟨u, huX⟩ ⟨hCW ⟨hui, right_ne_zero_of_mul (by rwa [map_mul] at hbc)⟩, huY⟩
          have hrv := hreq ⟨u, huX⟩ ⟨hui, hbc⟩
          rw [hr0] at hrv
          have huB : MvPolynomial.eval (toAffine n i u) B ≠ 0 :=
            left_ne_zero_of_mul (by rwa [map_mul] at hbc)
          rw [(div_eq_zero_iff.mp hrv.symm).resolve_right huB, mul_zero]
      have hmem := hQYmem (B * C * A) hBCA
      rw [Ideal.mem_span_insert] at hmem
      rcases hmem with ⟨R, T, hT, hRT⟩
      have hTvan : ∀ z ∈ toAffine n i '' (X ∩ stdChart n i), MvPolynomial.eval z T = 0 :=
        fun z hz => Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hfX k z hz)
          (by simp) (fun _ _ _ _ h1 h2 => by simp [map_add, h1, h2])
          (fun c _ _ h1 => by simp [smul_eq_mul, map_mul, h1]) hT
      let D := QY * B ^ 2 * C
      have hDq : MvPolynomial.eval (toAffine n i q.1) D ≠ 0 := by
        simp only [D, map_mul, map_pow]
        exact mul_ne_zero (mul_ne_zero hqQY (pow_ne_zero 2 hB)) hC
      let VD : Set X := Subtype.val ⁻¹' affineBasicOpen i D
      have hVD : S.topo.IsOpen VD :=
        @isOpen_induced _ _ (projZariski n) Subtype.val _ (affineBasicOpen_isOpen i D)
      have hRD : S.isReg VD
          (fun u => MvPolynomial.eval (toAffine n i u.1) R /
            MvPolynomial.eval (toAffine n i u.1) D) := affineFrac_isProjReg X i R D
      rw [Ideal.mem_span_singleton]
      refine ⟨mkStalk S hVD ⟨hq.1, hDq⟩ _ hRD, ?_⟩
      rw [show a = mkStalk S hW hqW r hr from Subtype.ext ha]
      let V₃ := dom ∩ (W ∩ VD)
      have hV₃ : S.topo.IsOpen V₃ := S.topo.isOpen_inter _ _ hdom (S.topo.isOpen_inter _ _ hW hVD)
      refine mkStalk_eq_of_eqOn S hW (S.topo.isOpen_inter dom VD hdom hVD) hV₃
        hqW ⟨hq, hq.1, hDq⟩ ⟨hq, hqW, hq.1, hDq⟩ hr
        (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left hgen_reg)
          (S.isReg_mono _ _ _ inter_subset_right hRD)) fun u hu => ?_
      have huD : MvPolynomial.eval (toAffine n i u.1) D ≠ 0 := hu.2.2.2
      simp only [D, map_mul, map_pow] at huD
      have huQY := left_ne_zero_of_mul (left_ne_zero_of_mul huD)
      have huB : MvPolynomial.eval (toAffine n i u.1) B ≠ 0 := fun h0 =>
        (right_ne_zero_of_mul (left_ne_zero_of_mul huD)) (by rw [h0]; norm_num)
      have huC := right_ne_zero_of_mul huD
      have hru := hreq u ⟨hu.1.1, by rw [map_mul]; exact mul_ne_zero huB huC⟩
      have hev := congrArg (MvPolynomial.eval (toAffine n i u.1)) hRT
      simp only [map_mul, map_add, hTvan _ ⟨u.1, ⟨u.2, hu.1.1⟩, rfl⟩, add_zero] at hev
      change r u = gen u * (MvPolynomial.eval (toAffine n i u.1) R /
        MvPolynomial.eval (toAffine n i u.1) D)
      rw [hru]
      simp only [gen, D, map_mul, map_pow]
      field_simp [huQY, huB, huC]
      linear_combination hev
    · rw [Ideal.span_le, singleton_subset_iff]
      exact ⟨dom, hdom, hq, gen, hgen_reg, hvan, rfl⟩
  let L : LocalGenerator n X Y := ⟨dom, hdom, gen, hgen_reg, hvan, hspan⟩
  refine ⟨L, hpdom, fun q hq hqZ => ?_⟩
  have hqt := hq.2; simp only [Qtot, map_mul] at hqt
  have hqQX : MvPolynomial.eval (toAffine n i q.1) QX ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hqt)
  have hqdet : MvPolynomial.eval (toAffine n i q.1) detPoly ≠ 0 := right_ne_zero_of_mul hqt
  have hli_q : LinearIndependent ℂ (Fin.snoc
      (fun (k : Fin (n - d)) (j : Fin n) =>
        MvPolynomial.eval (toAffine n i q.1) (MvPolynomial.pderiv j (f k)))
      (fun j : Fin n => MvPolynomial.eval (toAffine n i q.1) (MvPolynomial.pderiv j g))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let B : Matrix (Fin (n - d + 1)) (Fin (n - d + 1)) ℂ :=
      fun k l => MvPolynomial.eval (toAffine n i q.1) (Mpoly k (emb l))
    have hBdet : B.det ≠ 0 :=
      (RingHom.map_det (MvPolynomial.eval (toAffine n i q.1))
        (Matrix.of fun k l => Mpoly k (emb l))) ▸ hqdet
    have hBt_mul : B.vecMul c = 0 := by
      funext l
      have hl := congrFun hc (emb l)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [← hl]; refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Fin.lastCases (by simp [B, Mpoly]) (fun r => by simp [B, Mpoly]) k
    have hBu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hBdet.isUnit
    exact congrFun
      (Matrix.vecMul_injective_of_isUnit hBu (hBt_mul.trans (Matrix.zero_vecMul B).symm))
  constructor
  · rintro ⟨_, Wx, hWx, hqx, r, hr, rfl⟩ hmul0
    rcases eq_on_open_of_stalk_eq S (S.topo.isOpen_inter dom Wx hdom hWx) S.topo.isOpen_univ
      ⟨hq, hqx⟩ trivial
      (S.isReg_mul _ _ _ (S.isReg_mono _ _ _ inter_subset_left hgen_reg)
        (S.isReg_mono _ _ _ inter_subset_right hr))
      (S.isReg_const _ 0) hmul0 with ⟨W₀, hW₀, hq₀, hsub₀, heq₀⟩
    rcases exists_nonvanish_on_X i hX.2.1 f g
      (fun k => hfX k _ ⟨p.1.1, ⟨p.1.2, hpi⟩, rfl⟩)
      (hgY _ ⟨p.1.1, ⟨p.2, hpi⟩, rfl⟩) hXloc hli with ⟨q₁, hq₁, hq₁g⟩
    let Ug : Set X := { u ∈ Subtype.val ⁻¹' stdChart n i | gen u ≠ 0 }
    have hUg : S.topo.IsOpen Ug := projReg_nonvanish_open
      (@isOpen_induced _ _ (projZariski n) Subtype.val _ (stdChart_isOpen n i))
      (affinePoly_isProjReg X i g)
    have hUg_ne : Ug.Nonempty := ⟨⟨q₁, hq₁.1⟩, hq₁.2, hq₁g⟩
    have hXirr : @IsPreirreducible X S.topo univ := by
      intro U₁ U₂ hU₁ hU₂ h1 h2
      rcases (by
        let _ : TopologicalSpace (ProjSpace n) := projZariski n
        exact isOpen_induced_iff.mp hU₁ :
        ∃ O₁, (projZariski n).IsOpen O₁ ∧ Subtype.val ⁻¹' O₁ = U₁) with ⟨O₁, hO₁, rfl⟩
      rcases (by
        let _ : TopologicalSpace (ProjSpace n) := projZariski n
        exact isOpen_induced_iff.mp hU₂ :
        ∃ O₂, (projZariski n).IsOpen O₂ ∧ Subtype.val ⁻¹' O₂ = U₂) with ⟨O₂, hO₂, rfl⟩
      rcases h1 with ⟨a₁, _, ha₁⟩
      rcases h2 with ⟨a₂, _, ha₂⟩
      rcases hX.2.2.1.2 O₁ O₂ hO₁ hO₂ ⟨a₁.1, a₁.2, ha₁⟩ ⟨a₂.1, a₂.2, ha₂⟩ with
        ⟨b, hbX, hb₁, hb₂⟩
      exact ⟨⟨b, hbX⟩, trivial, hb₁, hb₂⟩
    refine mkStalk_eq_of_eqOn S hWx S.topo.isOpen_univ hW₀ hqx trivial hq₀ hr
      (S.isReg_const _ 0) fun u hu => ?_
    by_contra hru
    let Ur : Set X := { a ∈ W₀ | r a ≠ 0 }
    have hUr : S.topo.IsOpen Ur :=
      projReg_nonvanish_open hW₀ (S.isReg_mono Wx W₀ r (fun _ h => (hsub₀ h).1.2) hr)
    rcases hXirr Ur Ug hUr hUg ⟨u, trivial, hu, hru⟩
      (let ⟨a, ha⟩ := hUg_ne; ⟨a, trivial, ha⟩) with ⟨b, _, ⟨hbW₀, hbr⟩, _, hbg⟩
    exact mul_ne_zero hbg hbr (heq₀ b hbW₀)
  · rcases exists_dual_last _ hli_q with ⟨v, hvf, hvg⟩
    exact exists_derivation_on_gen i hq.1 f g QX hqQX hQXmem
      (fun k => hfX k _ ⟨q.1, ⟨q.2, hq.1⟩, rfl⟩) v
      (fun k => by simpa [Mpoly, Fin.snoc] using hvf k)
      (by simpa [Mpoly, Fin.snoc] using hvg)
      hdom hq (fun _ h => h.1)

private lemma gen_not_mem_ideal_sq {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) {q : X} (hq : q ∈ L.dom) (hqY : q ∈ subvarietySet X Y)
    {D₀ : tangentModule (varietySpace n X) q}
    (hD₀ : D₀.1 (mkStalk (varietySpace n X) L.isOpen_dom hq L.gen L.isReg_gen) = 1) :
    mkStalk (varietySpace n X) L.isOpen_dom hq L.gen L.isReg_gen ∉
      (idealStalk (varietySpace n X) (subvarietySet X Y) q) ^ 2 := by
  intro hmem
  rw [L.span_eq q hq hqY, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨a, ha⟩
  let t := mkStalk (varietySpace n X) L.isOpen_dom hq L.gen L.isReg_gen
  have ht0 : evalStalk (varietySpace n X) q t = 0 := L.vanish q ⟨hq, hqY⟩
  have h1 : D₀.1 (t ^ 2 * a) = 0 := by
    have htm : evalStalk (varietySpace n X) q (t * a) = 0 := by
      rw [evalStalk_mul (varietySpace n X) q t a, ht0, zero_mul]
    rw [sq, mul_assoc, D₀.2.2.2 t (t * a), ht0, htm, zero_mul, zero_mul, add_zero]
  have h2 : D₀.1 t = 0 := (congrArg D₀.1 ha).trans h1
  exact one_ne_zero (hD₀.symm.trans h2)

private lemma smoothDivisor_holomorphic_chart {n : ℕ} {X Y : Set (ProjSpace n)}
    (hY : IsSmoothDivisor n 2 X Y) {p : ProjSpace n} (hpY : p ∈ Y)
    {i : Fin (n + 1)} (hpi : p ∈ stdChart n i) :
    let x := toAffine n i p
    ∃ (ε : ℝ) (γ : ℂ → (Fin n → ℂ)),
      0 < ε ∧
      DifferentiableOn ℂ γ (Metric.ball 0 ε) ∧
      γ 0 = x ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ε, z ≠ 0 → γ z ≠ x) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ε, fromAffine n i (γ z) ∈ Y ∩ stdChart n i) ∧
      (∀ ε' : ℝ, 0 < ε' → ∃ r : ℝ, 0 < r ∧
        ∀ y ∈ toAffine n i '' (Y ∩ stdChart n i), ‖y - x‖ < r →
          ∃ z ∈ Metric.ball (0 : ℂ) ε', γ z = y) := by
  intro x
  have hn2 : 2 ≤ n := hY.2.1
  rcases hY.2.2.2.2.2 p hpY i hpi with ⟨f₁, g₁, hf₁X, _, hg₁Y, hY₁loc, hli₁⟩
  rcases local_ideal_uniform_denom _ x (Ideal.span (insert g₁ (Set.range f₁))) hY₁loc with
    ⟨QY, hQY, hQYmem⟩
  let F : Fin (n - 2 + 1) → MvPolynomial (Fin n) ℂ := Fin.snoc f₁ g₁
  let M : Fin (n - 2 + 1) → Fin n → ℂ := fun k j =>
    MvPolynomial.eval x (MvPolynomial.pderiv j (F k))
  have hM : M = Fin.snoc
      (fun (k : Fin (n - 2)) (j : Fin n) =>
        MvPolynomial.eval x (MvPolynomial.pderiv j (f₁ k)))
      (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g₁)) := by
    funext k j; refine Fin.lastCases (by simp [M, F]) (fun r => by simp [M, F]) k
  let f' := ContinuousLinearMap.pi fun k : Fin (n - 2 + 1) =>
    ∑ j : Fin n, M k j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j
  have hfd : HasStrictFDerivAt (fun (y : Fin n → ℂ) k => MvPolynomial.eval y (F k)) f' x :=
    polyTuple_hasStrictFDerivAt F x
  have hsurj : LinearMap.range f'.toLinearMap = ⊤ :=
    clm_surjective_of_rows_linIndep M (hM ▸ hli₁)
  let K := LinearMap.ker f'.toLinearMap
  have hKdim : Module.finrank ℂ K = 1 := by
    have hrr := LinearMap.finrank_range_add_finrank_ker f'.toLinearMap
    have h1 : Module.finrank ℂ (LinearMap.range f'.toLinearMap) = n - 2 + 1 := by
      rw [hsurj, finrank_top, Module.finrank_pi (R := ℂ), Fintype.card_fin]
    have h2 : Module.finrank ℂ (Fin n → ℂ) = n := by
      rw [Module.finrank_pi (R := ℂ), Fintype.card_fin]
    change Module.finrank ℂ (LinearMap.range f'.toLinearMap) + Module.finrank ℂ K =
      Module.finrank ℂ (Fin n → ℂ) at hrr
    omega
  have hcomp : K.ClosedComplemented :=
    let ⟨Q, hQ⟩ := K.exists_isCompl
    ⟨(K.projectionOnto Q hQ).toContinuousLinearMap,
      K.projectionOnto_apply_left hQ⟩
  let idat := hfd.implicitFunctionDataOfComplemented _ f' hsurj hcomp
  have hFx0 : idat.leftFun x = 0 := by
    funext k
    refine Fin.lastCases
      (by
        simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F] using
          hg₁Y x ⟨p, ⟨hpY, hpi⟩, rfl⟩)
      (fun r => by
        simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F] using
          hf₁X r x ⟨p, ⟨hY.2.2.1 hpY, hpi⟩, rfl⟩) k
  have hK1 : ∃ v : K, v ≠ 0 := by
    have hpos : 0 < Module.finrank ℂ K := by omega
    exact (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos
  rcases hK1 with ⟨v₀, hv₀⟩
  let eK : ℂ →L[ℂ] K := (ContinuousLinearMap.id ℂ ℂ).smulRight v₀
  have heK_surj : Function.Surjective eK := by
    intro w
    have hsp : Submodule.span ℂ ({v₀} : Set K) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv₀).trans hKdim.symm)
    have hm : w ∈ Submodule.span ℂ ({v₀} : Set K) := hsp ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  let ψ : K → Fin n → ℂ := idat.implicitFunction 0
  let z₀ : K := idat.rightFun x
  have hz₀ : z₀ = 0 := by
    simp [z₀, idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented]
  let γ : ℂ → Fin n → ℂ := fun z => ψ (eK z)
  have hpt : idat.pt = x := rfl
  have hrfx : idat.rightFun x = 0 := hz₀
  have hψ0 : ψ 0 = x := by
    have h0 := idat.implicitFunction_apply_image.self_of_nhds
    simpa only [ψ, hpt, hFx0, hrfx] using h0
  let oph := idat.toOpenPartialHomeomorph
  have hmem_t : ((0 : Fin (n - 2 + 1) → ℂ), (0 : K)) ∈ oph.target := by
    have hmap := oph.map_source idat.pt_mem_toOpenPartialHomeomorph_source
    have hval : oph idat.pt = ((0 : Fin (n - 2 + 1) → ℂ), (0 : K)) := Prod.ext hFx0 hrfx
    exact hval ▸ hmap
  have hψ_left : ∀ᶠ u : K in nhds 0, idat.leftFun (ψ u) = 0 ∧ idat.rightFun (ψ u) = u := by
    have hnhds_t : oph.target ∈ nhds (0 : Fin (n - 2 + 1) → ℂ) ×ˢ nhds (0 : K) := by
      rw [← nhds_prod_eq]; exact oph.open_target.mem_nhds hmem_t
    rcases Filter.mem_prod_iff.mp hnhds_t with ⟨A, hA, B, hB, hAB⟩
    refine Filter.mem_of_superset hB fun u hu => ?_
    have hp : (idat.leftFun (ψ u), idat.rightFun (ψ u)) = (0, u) :=
      oph.right_inv (hAB ⟨mem_of_mem_nhds hA, hu⟩)
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have hψ_cont : ContinuousAt ψ 0 :=
    (oph.continuousAt_symm hmem_t).comp (continuousAt_const.prodMk continuousAt_id)
  have hψ_diff : ∀ᶠ u : K in nhds 0, DifferentiableAt ℂ ψ u := by
    let rL : (Fin n → ℂ) →L[ℂ] K := idat.rightDeriv
    let Dmap : (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] (Fin (n - 2 + 1) → ℂ) × K) := fun y =>
      (ContinuousLinearMap.pi fun k : Fin (n - 2 + 1) =>
        ∑ j : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv j (F k)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).prod rL
    have hDcont : Continuous Dmap := by
      let gfn (k : Fin (n - 2 + 1)) (j : Fin n) (y : Fin n → ℂ) : ℂ :=
        MvPolynomial.eval y (MvPolynomial.pderiv j (F k))
      have hgc : ∀ k j, Continuous (gfn k j) := fun k j =>
        continuous_iff_continuousAt.mpr fun z =>
          (mvPoly_hasStrictFDerivAt (MvPolynomial.pderiv j (F k)) z).continuousAt
      have hlip : ∀ y₁ y₂ : Fin n → ℂ,
          ‖Dmap y₁ - Dmap y₂‖ ≤
            ∑ k : Fin (n - 2 + 1), ∑ j : Fin n, ‖gfn k j y₁ - gfn k j y₂‖ :=
        fun y₁ y₂ => ContinuousLinearMap.opNorm_le_bound _
          (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
          fun v => by
            have h2 : ((Dmap y₁ - Dmap y₂) v).2 = 0 := sub_self (rL v)
            rw [Prod.norm_def, h2, norm_zero, max_eq_left (norm_nonneg _)]
            refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ =>
              Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg v))).mpr fun k₀ => ?_
            have h1 : ((Dmap y₁ - Dmap y₂) v).1 k₀ =
                ∑ j : Fin n, (gfn k₀ j y₁ - gfn k₀ j y₂) * v j := by
              have h1a : ((Dmap y₁ - Dmap y₂) v).1 k₀ =
                  (Dmap y₁ v).1 k₀ - (Dmap y₂ v).1 k₀ := rfl
              have h1b : ∀ y : Fin n → ℂ, (Dmap y v).1 k₀ = ∑ j : Fin n, gfn k₀ j y * v j :=
                fun y => by
                  change (∑ j : Fin n, gfn k₀ j y •
                    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) v = _
                  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
              rw [h1a, h1b, h1b, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
            rw [h1]
            have hstep1 : (∑ j : Fin n, ‖(gfn k₀ j y₁ - gfn k₀ j y₂) * v j‖) ≤
                (∑ j : Fin n, ‖gfn k₀ j y₁ - gfn k₀ j y₂‖) * ‖v‖ := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j)
                  (norm_nonneg _)
            have hstep2 : (∑ j : Fin n, ‖gfn k₀ j y₁ - gfn k₀ j y₂‖) * ‖v‖ ≤
                (∑ k : Fin (n - 2 + 1), ∑ j : Fin n, ‖gfn k j y₁ - gfn k j y₂‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (Finset.single_le_sum
                  (f := fun k => ∑ j : Fin n, ‖gfn k j y₁ - gfn k j y₂‖)
                  (fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
                  (Finset.mem_univ k₀)) (norm_nonneg v)
            exact le_trans (norm_sum_le _ _) (le_trans hstep1 hstep2)
      refine continuous_iff_continuousAt.mpr fun y₀ => ?_
      have hsum_c : Continuous (fun y : Fin n → ℂ =>
          ∑ k : Fin (n - 2 + 1), ∑ j : Fin n, ‖gfn k j y - gfn k j y₀‖) :=
        continuous_finsetSum Finset.univ fun k _ =>
          continuous_finsetSum Finset.univ fun j _ =>
            ((hgc k j).sub continuous_const).norm
      have h0 : (∑ k : Fin (n - 2 + 1), ∑ j : Fin n, ‖gfn k j y₀ - gfn k j y₀‖) = 0 := by
        simp only [sub_self, norm_zero, Finset.sum_const_zero]
      exact (@tendsto_iff_norm_sub_tendsto_zero (Fin n → ℂ)
        ((Fin n → ℂ) →L[ℂ] (Fin (n - 2 + 1) → ℂ) × K) _ Dmap (nhds y₀) (Dmap y₀)).mpr
        (squeeze_zero (fun y => @norm_nonneg
            ((Fin n → ℂ) →L[ℂ] (Fin (n - 2 + 1) → ℂ) × K) _ (Dmap y - Dmap y₀))
          (fun y => hlip y y₀) (h0 ▸ hsum_c.tendsto y₀))
    have hinj0 : Function.Injective (Dmap x).toLinearMap := fun v₁ v₂ hv => by
      have hsub0 : Dmap x (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv
      have hk : v₁ - v₂ ∈ K := congrArg Prod.fst hsub0
      have h2 : rL (v₁ - v₂) = 0 := congrArg Prod.snd hsub0
      have hproj : (⟨v₁ - v₂, hk⟩ : K) = 0 := by
        simpa only [rL, idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented,
          hcomp.choose_spec ⟨v₁ - v₂, hk⟩] using h2
      exact sub_eq_zero.mp (congrArg Subtype.val hproj)
    have hdim0 : Module.finrank ℂ (Fin n → ℂ) =
        Module.finrank ℂ ((Fin (n - 2 + 1) → ℂ) × K) := by
      rw [Module.finrank_prod, Module.finrank_pi (R := ℂ), Module.finrank_pi (R := ℂ),
        Fintype.card_fin, Fintype.card_fin, hKdim]; omega
    let e₀ : (Fin n → ℂ) ≃L[ℂ] (Fin (n - 2 + 1) → ℂ) × K :=
      (LinearEquiv.ofBijective (Dmap x).toLinearMap
        ⟨hinj0, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim0).mp hinj0⟩
      ).toContinuousLinearEquiv
    have hinv_open : ∀ᶠ y : Fin n → ℂ in nhds x,
        IsUnit (e₀.symm.toContinuousLinearMap.comp (Dmap y)) := by
      have hc : Continuous (fun y => e₀.symm.toContinuousLinearMap.comp (Dmap y)) :=
        (ContinuousLinearMap.compL ℂ (Fin n → ℂ) ((Fin (n - 2 + 1) → ℂ) × K) (Fin n → ℂ)
          e₀.symm.toContinuousLinearMap).continuous.comp hDcont
      have hx1 : e₀.symm.toContinuousLinearMap.comp (Dmap x) = ContinuousLinearMap.id ℂ _ :=
        ContinuousLinearMap.ext fun v => e₀.symm_apply_apply v
      let toMat : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) → Matrix (Fin n) (Fin n) ℂ :=
        fun T i j => T (Pi.single j 1) i
      have htoMat_cont : Continuous toMat := continuous_pi fun i => continuous_pi fun j => by
        let vj : Fin n → ℂ := Pi.single j 1
        exact (continuous_apply i).comp ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) vj).continuous)
      have hM_cont : Continuous (fun y => toMat (e₀.symm.toContinuousLinearMap.comp (Dmap y))) :=
        htoMat_cont.comp hc
      have hdet_cont : Continuous (fun y =>
          (toMat (e₀.symm.toContinuousLinearMap.comp (Dmap y))).det) := by
        have hentry : ∀ a b : Fin n,
            Continuous (fun y => toMat (e₀.symm.toContinuousLinearMap.comp (Dmap y)) a b) :=
          fun a b => (continuous_apply b).comp ((continuous_apply a).comp hM_cont)
        have hfn : (fun y => (toMat (e₀.symm.toContinuousLinearMap.comp (Dmap y))).det) =
            fun y => ∑ σ : Equiv.Perm (Fin n),
              (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
                ∏ i : Fin n, toMat (e₀.symm.toContinuousLinearMap.comp (Dmap y)) (σ i) i :=
          funext fun y => by
            rw [Matrix.det_apply]
            exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
        rw [hfn]
        exact continuous_finsetSum Finset.univ fun σ _ =>
          continuous_const.mul (continuous_finsetProd Finset.univ fun i _ => hentry (σ i) i)
      have hdet_x : (toMat (e₀.symm.toContinuousLinearMap.comp (Dmap x))).det ≠ 0 := by
        have h1 : toMat (e₀.symm.toContinuousLinearMap.comp (Dmap x)) = 1 := by
          rw [hx1]; ext i j; simp [toMat, Matrix.one_apply, Pi.single_apply]
        rw [h1, Matrix.det_one]; exact one_ne_zero
      refine (hdet_cont.continuousAt.eventually (isOpen_ne.mem_nhds hdet_x)).mono fun y hdy => ?_
      let Ty := e₀.symm.toContinuousLinearMap.comp (Dmap y)
      have hTy_apply : ∀ v : Fin n → ℂ, Ty v = (toMat Ty).mulVec v := fun v => by
        have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
          funext i; simp [Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]; funext i
        simp [toMat, Matrix.mulVec, dotProduct, mul_comm]
      have hinj_y : Function.Injective Ty.toLinearMap := fun u w huw => by
        have h0 : (toMat Ty).mulVec (u - w) = 0 := by
          rw [← hTy_apply, map_sub]; exact sub_eq_zero.mpr huw
        exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdy h0)
      let ey : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
        (LinearEquiv.ofBijective Ty.toLinearMap
          ⟨hinj_y, LinearMap.injective_iff_surjective.mp hinj_y⟩).toContinuousLinearEquiv
      exact ⟨⟨Ty, ey.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun v => ey.apply_symm_apply v,
        ContinuousLinearMap.ext fun v => ey.symm_apply_apply v⟩, rfl⟩
    have hu_y : ∀ᶠ u : K in nhds 0,
        IsUnit (e₀.symm.toContinuousLinearMap.comp (Dmap (ψ u))) := by
      have hinv' : ∀ᶠ y : Fin n → ℂ in nhds (ψ 0),
          IsUnit (e₀.symm.toContinuousLinearMap.comp (Dmap y)) := by
        rw [hψ0]; exact hinv_open
      exact hψ_cont.eventually hinv'
    have hnhds_t : oph.target ∈ nhds (0 : Fin (n - 2 + 1) → ℂ) ×ˢ nhds (0 : K) := by
      rw [← nhds_prod_eq]; exact oph.open_target.mem_nhds hmem_t
    rcases Filter.mem_prod_iff.mp hnhds_t with ⟨At, hAt, Bt, hBt, hABt⟩
    have h0At : (0 : Fin (n - 2 + 1) → ℂ) ∈ At := mem_of_mem_nhds hAt
    refine (hu_y.and hBt).mono fun u ⟨hu_u, hu_bt⟩ => ?_
    rcases hu_u with ⟨U, hU⟩
    let eu_lin : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
      { toLinearEquiv :=
          { toFun := (U : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
            map_add' := map_add (U : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
            map_smul' := map_smul (U : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
            invFun := ((↑U⁻¹ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
            left_inv := fun v => DFunLike.congr_fun U.inv_mul v
            right_inv := fun v => DFunLike.congr_fun U.mul_inv v }
        continuous_toFun := (U : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).continuous
        continuous_invFun := ((↑U⁻¹ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))).continuous }
    let eu : (Fin n → ℂ) ≃L[ℂ] (Fin (n - 2 + 1) → ℂ) × K := eu_lin.trans e₀
    have heu_coe : (eu : (Fin n → ℂ) →L[ℂ] (Fin (n - 2 + 1) → ℂ) × K) = Dmap (ψ u) :=
      ContinuousLinearMap.ext fun v =>
        (congrArg e₀ (DFunLike.congr_fun hU v)).trans (e₀.apply_symm_apply _)
    have hr_fd : HasFDerivAt idat.rightFun rL (ψ u) := by
      have h1 : HasFDerivAt (fun y => rL (y - x))
          (rL.comp (ContinuousLinearMap.id ℂ (Fin n → ℂ))) (ψ u) :=
        rL.hasFDerivAt.comp (ψ u) ((hasFDerivAt_id (ψ u)).sub_const x)
      exact h1
    have hpf_fd : HasFDerivAt idat.prodFun (eu : _ →L[ℂ] _) (ψ u) := by
      rw [heu_coe]
      exact (polyTuple_hasStrictFDerivAt F (ψ u)).hasFDerivAt.prodMk hr_fd
    have hqt : ((0 : Fin (n - 2 + 1) → ℂ), u) ∈ oph.target := hABt ⟨h0At, hu_bt⟩
    have hsymm_eq : oph.symm (0, u) = ψ u := rfl
    have hsymm_fd : HasFDerivAt oph.symm (eu.symm : _ →L[ℂ] _) (0, u) :=
      HasFDerivAt.of_local_left_inverse (oph.continuousAt_symm hqt)
        (by rw [hsymm_eq]; exact hpf_fd)
        (Filter.Eventually.mono (oph.open_target.mem_nhds hqt) fun q hq => oph.right_inv hq)
    exact hsymm_fd.differentiableAt.comp u
      (differentiableAt_const (0 : Fin (n - 2 + 1) → ℂ) |>.prodMk differentiableAt_id)
  have hQcont : Continuous (fun y : Fin n → ℂ => MvPolynomial.eval y QY) :=
    continuous_iff_continuousAt.mpr fun z => (mvPoly_hasStrictFDerivAt QY z).continuousAt
  have hψ_Q : ∀ᶠ u : K in nhds 0, MvPolynomial.eval (ψ u) QY ≠ 0 :=
    hψ_cont.eventually (by rw [hψ0]; exact (isOpen_ne.preimage hQcont).mem_nhds hQY)
  have hall : ∀ᶠ z : ℂ in nhds 0,
      DifferentiableAt ℂ γ z ∧
      (idat.leftFun (γ z) = 0 ∧ idat.rightFun (γ z) = eK z) ∧
      MvPolynomial.eval (γ z) QY ≠ 0 := by
    have heK0 : ContinuousAt eK 0 := eK.continuous.continuousAt
    have h0e : eK 0 = 0 := map_zero eK
    have hcomb := (hψ_diff.and (hψ_left.and hψ_Q))
    have hpre : ∀ᶠ z : ℂ in nhds 0, _ := heK0.eventually (h0e ▸ hcomb)
    refine hpre.mono fun z ⟨hd, hl, hq⟩ => ?_
    exact ⟨hd.comp z eK.differentiableAt, hl, hq⟩
  rcases Metric.eventually_nhds_iff.mp hall with ⟨ε, hε, hεall⟩
  have hsurj_ball : ∀ ε' : ℝ, 0 < ε' → ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ toAffine n i '' (Y ∩ stdChart n i), ‖y - x‖ < r →
        ∃ z ∈ Metric.ball (0 : ℂ) ε', γ z = y := fun ε' hε' => by
    have himg := idat.implicitFunction_apply_image
    have heK_inj : Function.Injective eK := fun a b hab => smul_left_injective ℂ hv₀ hab
    let eK_eq : ℂ ≃L[ℂ] K :=
      (LinearEquiv.ofBijective eK.toLinearMap ⟨heK_inj, heK_surj⟩).toContinuousLinearEquiv
    have hball_open : IsOpen (eK '' Metric.ball (0 : ℂ) ε') :=
      eK_eq.toHomeomorph.isOpenMap _ Metric.isOpen_ball
    have h0mem : (0 : K) ∈ eK '' Metric.ball (0 : ℂ) ε' :=
      ⟨0, Metric.mem_ball_self hε', map_zero eK⟩
    have hr_cont : ContinuousAt idat.rightFun x :=
      (hcomp.choose.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    have hinv_pre := himg.and (hr_cont.eventually (hrfx.symm ▸ hball_open.mem_nhds h0mem))
    rcases Metric.eventually_nhds_iff.mp hinv_pre with ⟨r, hr, hrall⟩
    refine ⟨r, hr, fun y hy hdist => ?_⟩
    have ⟨heq, ⟨z, hz, hze⟩⟩ := @hrall y (by rwa [dist_eq_norm])
    have hly : idat.leftFun y = 0 := funext fun k =>
      Fin.lastCases
        (by
          simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F]
            using hg₁Y y hy)
        (fun k' => by
          rcases hy with ⟨q, ⟨hqY, hqi⟩, rfl⟩
          simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F]
            using hf₁X k' _ ⟨q, ⟨hY.2.2.1 hqY, hqi⟩, rfl⟩) k
    refine ⟨z, hz, ?_⟩
    change idat.implicitFunction 0 (eK z) = y
    rw [hze, ← hly, heq]
  refine ⟨ε, γ, hε,
    fun z hz => (hεall (by simpa using hz)).1.differentiableWithinAt,
    by simp [γ, hψ0], ?_, ?_, ?_⟩
  · intro z hz hzne hγx
    have hrz := (hεall (by simpa using hz)).2.1.2
    rw [hγx, hrfx] at hrz
    exact hzne (smul_left_injective ℂ hv₀ (hrz.symm.trans (map_zero eK).symm))
  · intro z hz
    have ⟨_, ⟨hlz, _⟩, hqz⟩ := @hεall z (by simpa using hz)
    refine affineClosed_of_projClosed i hY.2.2.2.1 fun P hP => ?_
    have hm := hQYmem P hP
    have hzero : MvPolynomial.eval (γ z) (QY * P) = 0 :=
      Submodule.span_induction
        (by
          rintro u (rfl | ⟨k, rfl⟩)
          · simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F]
              using congrFun hlz (Fin.last (n - 2))
          · simpa [idat, HasStrictFDerivAt.implicitFunctionDataOfComplemented, F]
              using congrFun hlz k.castSucc)
        (by simp)
        (fun _ _ _ _ h1 h2 => by simp [map_add, h1, h2])
        (fun c _ _ h1 => by simp [smul_eq_mul, map_mul, h1]) hm
    rw [map_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hqz
  · exact hsurj_ball

end ProjZariskiAndDivisor

section EllipticProductSurface

open OMA.S_mo_383711 Set

private def idxPred {n : ℕ} (i k : Fin (n + 1)) (hk : k ≠ i) : Fin n :=
  if hlt : k.1 < i.1 then ⟨k.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.2)⟩
  else ⟨k.1 - 1, by have := k.2; have := i.2; have := Fin.val_ne_of_ne hk; omega⟩

private lemma succAbove_idxPred {n : ℕ} (i k : Fin (n + 1)) (hk : k ≠ i) :
    i.succAbove (idxPred i k hk) = k := by
  have hne : k.1 ≠ i.1 := Fin.val_ne_of_ne hk
  dsimp only [idxPred, Fin.succAbove]
  by_cases hlt : k.1 < i.1
  · rw [dif_pos hlt]
    have h2 : (⟨k.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.2)⟩ : Fin n).castSucc < i :=
      Fin.lt_def.mpr hlt
    rw [if_pos h2]; exact Fin.ext rfl
  · rw [dif_neg hlt]
    have h2 : ¬ (⟨k.1 - 1, by have := k.2; have := i.2; omega⟩ : Fin n).castSucc < i := by
      change ¬ k.1 - 1 < i.1; omega
    rw [if_neg h2]; exact Fin.ext (by change k.1 - 1 + 1 = k.1; omega)

private lemma idxPred_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    idxPred i (i.succAbove j) (i.succAbove_ne j) = j :=
  i.succAbove_right_injective (succAbove_idxPred i (i.succAbove j) (i.succAbove_ne j))

private noncomputable def ellCubic : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3 +
    MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2

private lemma ellCubic_homog : ellCubic.IsHomogeneous 3 := by
  have hx : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X ℂ i
  have h1 : (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    by simpa using ((hx 1).pow 2).mul (hx 2)
  have h2 : (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    by simpa using (hx 0).pow 3
  have h3 : (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    by simpa using (hx 0).mul ((hx 2).pow 2)
  exact (h1.sub h2).add h3

private def ellCurve : Set (ProjSpace 2) :=
  { p : ProjSpace 2 | vanishesAt ellCubic p }

private lemma mem_ellCurve_mk {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ ellCurve ↔
      v 1 ^ 2 * v 2 - v 0 ^ 3 + v 0 * v 2 ^ 2 = 0 := by
  change vanishesAt ellCubic _ ↔ _
  rw [vanishesAt_mk ellCubic_homog hv]
  simp [ellCubic]

private noncomputable def ellInf : ProjSpace 2 :=
  Projectivization.mk ℂ ![0, 1, 0] (fun h => one_ne_zero (congrFun h 1))

private lemma ellInf_mem : ellInf ∈ ellCurve := by
  rw [ellInf, mem_ellCurve_mk]; simp

private lemma ellCurve_chart_cover {p : ProjSpace 2} (hp : p ∈ ellCurve) :
    p ∈ stdChart 2 2 ∨ p ∈ stdChart 2 1 := by
  by_contra h
  have h2 : p.rep 2 = 0 := Classical.not_not.mp (not_or.mp h).1
  have h1 : p.rep 1 = 0 := Classical.not_not.mp (not_or.mp h).2
  have hc : p.rep 1 ^ 2 * p.rep 2 - p.rep 0 ^ 3 + p.rep 0 * p.rep 2 ^ 2 = 0 := by
    have h' : MvPolynomial.eval p.rep ellCubic = 0 := hp
    simpa [ellCubic] using h'
  rw [h1, h2] at hc
  have h0 : p.rep 0 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -hc : p.rep 0 ^ 3 = 0)
  apply Projectivization.rep_nonzero p
  funext i; fin_cases i <;> assumption

private noncomputable def ellAff (a : Fin 3) : MvPolynomial (Fin 2) ℂ :=
  dehomog a ellCubic

private lemma ellAff_eval_2 (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (ellAff 2) = y 1 ^ 2 - y 0 ^ 3 + y 0 := by
  rw [ellAff, eval_dehomog]
  have h0 : affineVec (2 : Fin 3) y 0 = y 0 := rfl
  have h1 : affineVec (2 : Fin 3) y 1 = y 1 := rfl
  have h2 : affineVec (2 : Fin 3) y 2 = 1 := rfl
  simp [ellCubic, h0, h1, h2]

private lemma ellAff_eval_1 (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (ellAff 1) = y 1 - y 0 ^ 3 + y 0 * y 1 ^ 2 := by
  rw [ellAff, eval_dehomog]
  have h0 : affineVec (1 : Fin 3) y 0 = y 0 := rfl
  have h1 : affineVec (1 : Fin 3) y 1 = 1 := rfl
  have h2 : affineVec (1 : Fin 3) y 2 = y 1 := rfl
  simp [ellCubic, h0, h1, h2]

private lemma ellAff_eval_0 (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (ellAff 0) = y 0 ^ 2 * y 1 - 1 + y 1 ^ 2 := by
  rw [ellAff, eval_dehomog]
  have h0 : affineVec (0 : Fin 3) y 0 = 1 := rfl
  have h1 : affineVec (0 : Fin 3) y 1 = y 0 := rfl
  have h2 : affineVec (0 : Fin 3) y 2 = y 1 := rfl
  simp [ellCubic, h0, h1, h2]

private lemma dehomog_eq_hom {n : ℕ} (i : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℂ) :
    dehomog i P = MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.insertNth i 1 MvPolynomial.X) P := rfl

private lemma ellAff_eq_2 :
    ellAff 2 = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 := by
  rw [ellAff, dehomog_eq_hom, ellCubic]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X']
  have h0 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 2 1 MvPolynomial.X 0 =
      MvPolynomial.X 0 := by
    simpa using @Fin.insertNth_apply_succAbove 2 (fun _ => MvPolynomial (Fin 2) ℂ) 2 1
      MvPolynomial.X 0
  have h1 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 2 1 MvPolynomial.X 1 =
      MvPolynomial.X 1 :=
    @Fin.insertNth_apply_succAbove 2 (fun _ => MvPolynomial (Fin 2) ℂ) 2 1 MvPolynomial.X 1
  have h2 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 2 1 MvPolynomial.X 2 = 1 :=
    @Fin.insertNth_apply_same 2 (fun _ => MvPolynomial (Fin 2) ℂ) 2 1 MvPolynomial.X
  rw [h0, h1, h2]; ring

private lemma ellAff_eq_1 :
    ellAff 1 = MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [ellAff, dehomog_eq_hom, ellCubic]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X']
  have h0 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 1 1 MvPolynomial.X 0 =
      MvPolynomial.X 0 := by
    simpa using @Fin.insertNth_apply_succAbove 2 (fun _ => MvPolynomial (Fin 2) ℂ) 1 1
      MvPolynomial.X 0
  have h1 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 1 1 MvPolynomial.X 1 = 1 :=
    @Fin.insertNth_apply_same 2 (fun _ => MvPolynomial (Fin 2) ℂ) 1 1 MvPolynomial.X
  have h2 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 1 1 MvPolynomial.X 2 =
      MvPolynomial.X 1 := by
    simpa using @Fin.insertNth_apply_succAbove 2 (fun _ => MvPolynomial (Fin 2) ℂ) 1 1
      MvPolynomial.X 1
  rw [h0, h1, h2]; ring

private lemma ellAff_eq_0 :
    ellAff 0 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - 1 + MvPolynomial.X 1 ^ 2 := by
  rw [ellAff, dehomog_eq_hom, ellCubic]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X']
  have h0 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 0 1 MvPolynomial.X 0 = 1 :=
    @Fin.insertNth_apply_same 2 (fun _ => MvPolynomial (Fin 2) ℂ) 0 1 MvPolynomial.X
  have h1 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 0 1 MvPolynomial.X 1 =
      MvPolynomial.X 0 :=
    @Fin.insertNth_apply_succAbove 2 (fun _ => MvPolynomial (Fin 2) ℂ) 0 1 MvPolynomial.X 0
  have h2 : @Fin.insertNth 2 (fun _ => MvPolynomial (Fin 2) ℂ) 0 1 MvPolynomial.X 2 =
      MvPolynomial.X 1 :=
    @Fin.insertNth_apply_succAbove 2 (fun _ => MvPolynomial (Fin 2) ℂ) 0 1 MvPolynomial.X 1
  rw [h0, h1, h2]; ring

private lemma mem_ellCurve_aff_iff (a : Fin 3) (y : Fin 2 → ℂ) :
    y ∈ toAffine 2 a '' (ellCurve ∩ stdChart 2 a) ↔ MvPolynomial.eval y (ellAff a) = 0 := by
  constructor
  · rintro ⟨p, ⟨hp, hpa⟩, rfl⟩
    have hc : MvPolynomial.eval p.rep ellCubic = 0 := hp
    rw [eval_rep_eq_dehomog a ellCubic_homog hpa] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero 3 hpa)
  · intro hy
    refine ⟨fromAffine 2 a y, ⟨?_, fromAffine_mem_stdChart 2 a y⟩, toAffine_fromAffine 2 a y⟩
    change MvPolynomial.eval (fromAffine 2 a y).rep ellCubic = 0
    rw [eval_rep_eq_dehomog a ellCubic_homog (fromAffine_mem_stdChart 2 a y),
      toAffine_fromAffine, show dehomog a ellCubic = ellAff a from rfl, hy, mul_zero]

private lemma ellAff_grad_ne_zero (a : Fin 3) {y : Fin 2 → ℂ}
    (hy : MvPolynomial.eval y (ellAff a) = 0) :
    (fun j : Fin 2 => MvPolynomial.eval y (MvPolynomial.pderiv j (ellAff a))) ≠ 0 := by
  intro h0
  have hd0 := congrFun h0 0
  have hd1 := congrFun h0 1
  simp only [Pi.zero_apply] at hd0 hd1
  have hpx00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 1 :=
    by simp [MvPolynomial.pderiv_X]
  have hpx01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = 0 :=
    by simp [MvPolynomial.pderiv_X]
  have hpx10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 0 :=
    by simp [MvPolynomial.pderiv_X]
  have hpx11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = 1 :=
    by simp [MvPolynomial.pderiv_X]
  have hp1 : ∀ j : Fin 2, MvPolynomial.pderiv j (1 : MvPolynomial (Fin 2) ℂ) = 0 :=
    fun _ => Derivation.map_one_eq_zero _
  have pderiv_eval : ∀ P : MvPolynomial (Fin 2) ℂ,
      P = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - 1 + MvPolynomial.X 1 ^ 2 →
      MvPolynomial.eval y (MvPolynomial.pderiv 0 P) = 2 * y 0 * y 1 ∧
      MvPolynomial.eval y (MvPolynomial.pderiv 1 P) = y 0 ^ 2 + 2 * y 1 := by
    rintro _ rfl; constructor <;>
      (simp only [sq, map_add, map_sub, Derivation.leibniz, hpx00, hpx01, hpx10, hpx11, hp1,
        smul_eq_mul, map_mul, map_one, map_zero, MvPolynomial.eval_X]; ring)
  fin_cases a
  · change MvPolynomial.eval y (ellAff 0) = 0 at hy
    change MvPolynomial.eval y (MvPolynomial.pderiv 0 (ellAff 0)) = 0 at hd0
    change MvPolynomial.eval y (MvPolynomial.pderiv 1 (ellAff 0)) = 0 at hd1
    rw [ellAff_eval_0] at hy
    rw [(pderiv_eval _ ellAff_eq_0).1] at hd0
    rw [(pderiv_eval _ ellAff_eq_0).2] at hd1
    have hy1 : y 1 ≠ 0 := fun h => by rw [h] at hy; norm_num at hy
    have h2y : 2 * y 0 * y 1 = 0 := by linear_combination hd0
    have hy0 : y 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h2y).resolve_right hy1)).resolve_left two_ne_zero
    have h2y1 : 2 * y 1 = 0 := by rw [hy0] at hd1; linear_combination hd1
    exact hy1 ((mul_eq_zero.mp h2y1).resolve_left two_ne_zero)
  · change MvPolynomial.eval y (ellAff 1) = 0 at hy
    change MvPolynomial.eval y (MvPolynomial.pderiv 0 (ellAff 1)) = 0 at hd0
    change MvPolynomial.eval y (MvPolynomial.pderiv 1 (ellAff 1)) = 0 at hd1
    rw [ellAff_eval_1] at hy
    rw [ellAff_eq_1] at hd0 hd1
    simp only [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_zero, one_mul, map_add, map_sub,
      Derivation.leibniz, hpx00, hpx01, hpx10, hpx11, smul_eq_mul, map_mul, map_one, map_zero,
      MvPolynomial.eval_X] at hd0 hd1
    have eq0 : y 1 ^ 2 = 3 * y 0 ^ 2 := by linear_combination hd0
    have eq1 : 2 * y 0 * y 1 = -1 := by linear_combination hd1
    have h4' : 12 * y 0 ^ 4 = 1 := by
      linear_combination (2 * y 0 * y 1 - 1) * eq1 - 4 * y 0 ^ 2 * eq0
    have hbad : (0 : ℂ) = 1 := by
      linear_combination (12 * y 0 * hy - (3 + 6 * y 0 * y 1) * eq1 + h4') / 4
    exact zero_ne_one hbad
  · change MvPolynomial.eval y (ellAff 2) = 0 at hy
    change MvPolynomial.eval y (MvPolynomial.pderiv 0 (ellAff 2)) = 0 at hd0
    change MvPolynomial.eval y (MvPolynomial.pderiv 1 (ellAff 2)) = 0 at hd1
    rw [ellAff_eval_2] at hy
    rw [ellAff_eq_2] at hd0 hd1
    simp only [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_zero, one_mul, map_add, map_sub,
      Derivation.leibniz, hpx00, hpx01, hpx10, hpx11, smul_eq_mul, map_mul, map_one, map_zero,
      MvPolynomial.eval_X] at hd0 hd1
    have hy1 : y 1 = 0 := (mul_eq_zero.mp (by linear_combination hd1 : 2 * y 1 = 0)).resolve_left
      two_ne_zero
    have eq0 : 3 * y 0 ^ 2 = 1 := by linear_combination -hd0
    have eqy : y 0 * (1 - y 0 ^ 2) = 0 := by rw [hy1] at hy; linear_combination hy
    rcases mul_eq_zero.mp eqy with h | h
    · rw [h] at eq0; norm_num at eq0
    · have : y 0 ^ 2 = 1 := by linear_combination -h
      rw [this] at eq0; norm_num at eq0

private noncomputable def liftPoly0 (A : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) A

private lemma eval_liftPoly0 (A : Polynomial ℂ) (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (liftPoly0 A) = A.eval (y 0) := by
  rw [liftPoly0, Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [map_mul, map_pow]

private lemma ellAff2_mod (P : MvPolynomial (Fin 2) ℂ) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, ∃ A B : Polynomial ℂ,
      P = Q * ellAff 2 + liftPoly0 A + liftPoly0 B * MvPolynomial.X 1 := by
  let R : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.X
  have hstep : liftPoly0 R = MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 := by
    simp [R, liftPoly0, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, Polynomial.C c, 0, by simp [liftPoly0]⟩
  | add P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨Q₁, A₁, B₁, rfl⟩
    rcases ih₂ with ⟨Q₂, A₂, B₂, rfl⟩
    refine ⟨Q₁ + Q₂, A₁ + A₂, B₁ + B₂, ?_⟩
    simp only [liftPoly0, Polynomial.eval₂_add]; ring
  | mul_X P j ih =>
    rcases ih with ⟨Q, A, B, rfl⟩
    fin_cases j
    · refine ⟨Q * MvPolynomial.X 0, A * Polynomial.X, B * Polynomial.X, ?_⟩
      change _ * MvPolynomial.X 0 = _
      simp only [liftPoly0, Polynomial.eval₂_mul, Polynomial.eval₂_X]; ring
    · refine ⟨Q * MvPolynomial.X 1 + liftPoly0 B, B * R, A, ?_⟩
      change _ * MvPolynomial.X 1 = _
      have hm : liftPoly0 (B * R) = liftPoly0 B * liftPoly0 R := by
        simp [liftPoly0, Polynomial.eval₂_mul]
      rw [hm, hstep, ellAff_eq_2]; ring

private lemma poly_eq_zero_of_cofinite {A : Polynomial ℂ} {S : Set ℂ} (hS : S.Finite)
    (hvan : ∀ u : ℂ, u ∉ S → A.eval u = 0) : A = 0 := by
  by_contra hne
  have hinf : (Sᶜ : Set ℂ).Infinite := hS.infinite_compl
  have hsub : Sᶜ ⊆ (A.roots.toFinset : Set ℂ) := fun u hu => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hvan u hu
  exact hinf (A.roots.toFinset.finite_toSet.subset hsub)

private lemma mvPoly_eq_zero_of_eval_zero : ∀ {n' : ℕ} (F : MvPolynomial (Fin n') ℂ),
    (∀ w : Fin n' → ℂ, MvPolynomial.eval w F = 0) → F = 0
  | 0, F, hF => by
    have h0 : MvPolynomial.eval Fin.elim0 (MvPolynomial.C (MvPolynomial.coeff 0 F)) = 0 := by
      rw [← MvPolynomial.eq_C_of_isEmpty F]; exact hF Fin.elim0
    rw [MvPolynomial.eval_C] at h0
    rw [MvPolynomial.eq_C_of_isEmpty F, h0, map_zero]
  | n' + 1, F, hF => by
    apply (MvPolynomial.finSuccEquiv ℂ n').injective
    rw [map_zero]
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    refine mvPoly_eq_zero_of_eval_zero _ fun w => ?_
    have hp : Polynomial.map (MvPolynomial.eval w) (MvPolynomial.finSuccEquiv ℂ n' F) = 0 :=
      poly_eq_zero_of_cofinite Set.finite_empty fun t _ => by
        simpa [MvPolynomial.eval_eq_eval_mv_eval'] using hF (Fin.cons t w)
    simpa using congrArg (fun q => Polynomial.coeff q k) hp

private lemma mvPoly3_eq_zero_of_chart2 {G : MvPolynomial (Fin 3) ℂ}
    (hG : ∀ v : Fin 3 → ℂ, v 2 ≠ 0 → MvPolynomial.eval v G = 0) : G = 0 := by
  refine mvPoly_eq_zero_of_eval_zero G fun v => ?_
  by_cases hv2 : v 2 = 0
  · have hcont : Continuous (fun t : ℂ => MvPolynomial.eval (Function.update v 2 t) G) :=
      (continuous_iff_continuousAt.mpr fun z =>
        (mvPoly_hasStrictFDerivAt G z).continuousAt).comp
        (continuous_pi fun k => by
          by_cases hk : k = 2
          · subst hk
            have he : (fun t : ℂ => Function.update v 2 t 2) = id :=
              funext fun _ => Function.update_self 2 _ v
            rw [he]; exact continuous_id
          · have he : (fun t : ℂ => Function.update v 2 t k) = fun _ => v k :=
              funext fun _ => Function.update_of_ne hk _ v
            rw [he]; exact continuous_const)
    have hrt : Filter.Tendsto (fun m' : ℕ => (1 : ℝ) / ((m' : ℝ) + 1))
        Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Filter.Tendsto (fun m' : ℕ => (((1 : ℝ) / ((m' : ℝ) + 1) : ℝ) : ℂ))
        Filter.atTop (nhds 0) := by
      have hc0 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hrt
      simpa only [Function.comp_def, Complex.ofReal_zero] using hc0
    have hlim : Filter.Tendsto (fun m' : ℕ =>
        MvPolynomial.eval (Function.update v 2 (((1 : ℝ) / ((m' : ℝ) + 1) : ℝ) : ℂ)) G)
        Filter.atTop (nhds (MvPolynomial.eval (Function.update v 2 0) G)) :=
      hcont.continuousAt.tendsto.comp htend
    have hev0 : (fun m' : ℕ =>
        MvPolynomial.eval (Function.update v 2 (((1 : ℝ) / ((m' : ℝ) + 1) : ℝ) : ℂ)) G) =
        fun _ => 0 := funext fun m' => hG _ (by
      rw [Function.update_self]
      exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Nat.cast_add_one_ne_zero m')))
    rw [hev0] at hlim
    have h0v : Function.update v 2 0 = v := funext fun k => by
      by_cases hk : k = 2
      · subst hk; simp [hv2]
      · simp [hk]
    rw [← h0v]
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · exact hG v hv2

private lemma ellAff2_rem_zero {A B : Polynomial ℂ}
    (hvan : ∀ y : Fin 2 → ℂ, MvPolynomial.eval y (ellAff 2) = 0 →
      A.eval (y 0) + B.eval (y 0) * y 1 = 0) : A = 0 ∧ B = 0 := by
  have hex : ∀ u : ℂ, ∃ v : ℂ, v ^ 2 = u ^ 3 - u := fun u => by
    let z := u ^ 3 - u
    by_cases hz : z = 0
    · exact ⟨0, by change (0 : ℂ) ^ 2 = z; rw [hz]; norm_num⟩
    · refine ⟨z ^ ((1 : ℂ) / 2), ?_⟩
      rw [sq, ← Complex.cpow_add _ _ hz]
      have h12 : (1 : ℂ) / 2 + 1 / 2 = 1 := by norm_num
      rw [h12, Complex.cpow_one]
  have hA : A = 0 := poly_eq_zero_of_cofinite Set.finite_empty fun u _ => by
    rcases hex u with ⟨v, hv⟩
    have h1 : A.eval u + B.eval u * v = 0 :=
      hvan ![u, v] (by rw [ellAff_eval_2]; simp; linear_combination hv)
    have h2 : A.eval u + B.eval u * (-v) = 0 :=
      hvan ![u, -v] (by rw [ellAff_eval_2]; simp; linear_combination hv)
    have h2A : 2 * A.eval u = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp h2A).resolve_left two_ne_zero
  refine ⟨hA, ?_⟩
  let S : Set ℂ := ({0, 1, -1} : Set ℂ)
  have hSf : S.Finite := by simp [S]
  refine poly_eq_zero_of_cofinite hSf fun u hu => ?_
  rcases hex u with ⟨v, hv⟩
  have hne : u ^ 3 - u ≠ 0 := by
    have hfac : u ^ 3 - u = u * (u - 1) * (u + 1) := by ring
    rw [hfac]
    have h0 : u ≠ 0 := fun h => hu (Or.inl h)
    have h1 : u - 1 ≠ 0 := fun h => hu (Or.inr (Or.inl (sub_eq_zero.mp h)))
    have h2 : u + 1 ≠ 0 := fun h =>
      hu (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linear_combination h))))
    exact mul_ne_zero (mul_ne_zero h0 h1) h2
  have hvne : v ≠ 0 := fun h => hne (by rw [← hv, h]; norm_num)
  have h1 : A.eval u + B.eval u * v = 0 :=
    hvan ![u, v] (by rw [ellAff_eval_2]; simp; linear_combination hv)
  rw [hA, Polynomial.eval_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_right hvne

private lemma ellAff2_dvd_of_vanish {P : MvPolynomial (Fin 2) ℂ}
    (hvan : ∀ y : Fin 2 → ℂ, MvPolynomial.eval y (ellAff 2) = 0 → MvPolynomial.eval y P = 0) :
    ellAff 2 ∣ P := by
  rcases ellAff2_mod P with ⟨Q, A, B, hP⟩
  have ⟨hA, hB⟩ := ellAff2_rem_zero (A := A) (B := B) fun y hy => by
    have h0 := hvan y hy
    rw [hP, map_add, map_add, map_mul, map_mul, eval_liftPoly0, eval_liftPoly0,
      MvPolynomial.eval_X, hy, mul_zero, zero_add] at h0
    exact h0
  exact ⟨Q, by rw [hP, hA, hB]; simp [liftPoly0, mul_comm]⟩

private lemma ellAff2_dvd_mul {P₁ P₂ : MvPolynomial (Fin 2) ℂ}
    (h : ellAff 2 ∣ P₁ * P₂) : ellAff 2 ∣ P₁ ∨ ellAff 2 ∣ P₂ := by
  rcases ellAff2_mod P₁ with ⟨Q₁, A₁, B₁, hP₁⟩
  rcases ellAff2_mod P₂ with ⟨Q₂, A₂, B₂, hP₂⟩
  let R : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.X
  have ⟨hc0, hc1⟩ := ellAff2_rem_zero (A := A₁ * A₂ + B₁ * B₂ * R)
      (B := A₁ * B₂ + A₂ * B₁) fun y hy => by
    rcases h with ⟨Q, hQ⟩
    have hv := congrArg (MvPolynomial.eval y) hQ
    rw [hP₁, hP₂] at hv; simp only [map_mul, hy, zero_mul] at hv
    simp only [map_add, map_mul, eval_liftPoly0, MvPolynomial.eval_X, hy, mul_zero,
      zero_add, Polynomial.eval_add, Polynomial.eval_mul, R, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] at hv ⊢
    have hy2 : y 1 ^ 2 = y 0 ^ 3 - y 0 := by rw [ellAff_eval_2] at hy; linear_combination hy
    linear_combination hv - B₁.eval (y 0) * B₂.eval (y 0) * hy2
  have hnorm : (A₁ ^ 2 - B₁ ^ 2 * R) * (A₂ ^ 2 - B₂ ^ 2 * R) = 0 := by
    have hid : (A₁ ^ 2 - B₁ ^ 2 * R) * (A₂ ^ 2 - B₂ ^ 2 * R) =
        (A₁ * A₂ + B₁ * B₂ * R) ^ 2 - (A₁ * B₂ + A₂ * B₁) ^ 2 * R := by ring
    rw [hid, hc0, hc1]; ring
  have hRdeg : R.natDegree = 3 := by
    dsimp only [R]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hRne : R ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hRdeg; omega
  have hkill : ∀ A B : Polynomial ℂ, A ^ 2 - B ^ 2 * R = 0 → A = 0 ∧ B = 0 := by
    intro A B heq
    have heq' : A ^ 2 = B ^ 2 * R := sub_eq_zero.mp heq
    have hB : B = 0 := by
      by_contra hBne
      have hAne : A ≠ 0 := fun h0 => by
        rw [h0, zero_pow two_ne_zero] at heq'
        exact mul_ne_zero (pow_ne_zero 2 hBne) hRne heq'.symm
      have hd := congrArg Polynomial.natDegree heq'
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hBne) hRne,
        Polynomial.natDegree_pow, hRdeg] at hd
      omega
    rw [hB] at heq'
    exact ⟨eq_zero_of_pow_eq_zero (by simpa using heq' : A ^ 2 = 0), hB⟩
  rcases mul_eq_zero.mp hnorm with h1 | h2
  · rcases hkill A₁ B₁ h1 with ⟨rfl, rfl⟩
    exact Or.inl ⟨Q₁, by rw [hP₁]; simp [liftPoly0, mul_comm]⟩
  · rcases hkill A₂ B₂ h2 with ⟨rfl, rfl⟩
    exact Or.inr ⟨Q₂, by rw [hP₂]; simp [liftPoly0, mul_comm]⟩

private lemma cancel_X2_ellCubic : ∀ (m : ℕ) {F : MvPolynomial (Fin 3) ℂ},
    ellCubic ∣ MvPolynomial.X 2 ^ m * F → ellCubic ∣ F
  | 0, _, h => by simpa using h
  | m + 1, F, ⟨B, hB⟩ => by
    apply cancel_X2_ellCubic m
    let ev0 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
    have hev := congrArg ev0 hB
    rw [pow_succ', mul_assoc, map_mul, show ev0 (MvPolynomial.X 2) = 0 by simp [ev0],
      zero_mul, map_mul, show ev0 ellCubic = -(MvPolynomial.X 0 ^ 3) by simp [ev0, ellCubic]]
      at hev
    have hne : -(MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun h0 => by
      have := congrArg (MvPolynomial.eval ![1, 0]) h0; norm_num at this
    have hB0 : ev0 B = 0 := (mul_eq_zero.mp hev.symm).resolve_left hne
    have sp : ∀ G : MvPolynomial (Fin 3) ℂ, ∃ G₁,
        G = MvPolynomial.X 2 * G₁ + MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0, MvPolynomial.X 1] (ev0 G) := fun G => by
      induction G using MvPolynomial.induction_on with
      | C c => exact ⟨0, by simp [ev0]⟩
      | add G₁ G₂ i1 i2 =>
        rcases i1 with ⟨C₁, h1⟩; rcases i2 with ⟨C₂, h2⟩
        refine ⟨C₁ + C₂, ?_⟩
        rw [map_add ev0 G₁ G₂, MvPolynomial.eval₂_add]
        conv_lhs => rw [h1, h2]
        ring
      | mul_X G k ik =>
        rcases ik with ⟨C₁, h1⟩; fin_cases k
        · refine ⟨C₁ * MvPolynomial.X 0, ?_⟩
          have he : ev0 (G * MvPolynomial.X 0) = ev0 G * MvPolynomial.X 0 := by simp [ev0]
          change G * MvPolynomial.X 0 = MvPolynomial.X 2 * (C₁ * MvPolynomial.X 0) +
            MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]
              (ev0 (G * MvPolynomial.X 0))
          rw [he, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
          conv_lhs => rw [h1]
          simp only [Matrix.cons_val_zero]; ring
        · refine ⟨C₁ * MvPolynomial.X 1, ?_⟩
          have he : ev0 (G * MvPolynomial.X 1) = ev0 G * MvPolynomial.X 1 := by simp [ev0]
          change G * MvPolynomial.X 1 = MvPolynomial.X 2 * (C₁ * MvPolynomial.X 1) +
            MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]
              (ev0 (G * MvPolynomial.X 1))
          rw [he, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
          conv_lhs => rw [h1]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        · refine ⟨C₁ * MvPolynomial.X 2 + MvPolynomial.eval₂ MvPolynomial.C
            ![MvPolynomial.X 0, MvPolynomial.X 1] (ev0 G), ?_⟩
          have he : ev0 (G * MvPolynomial.X 2) = 0 := by simp [ev0]
          change G * MvPolynomial.X 2 = MvPolynomial.X 2 * _ +
            MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]
              (ev0 (G * MvPolynomial.X 2))
          rw [he, MvPolynomial.eval₂_zero, add_zero]
          conv_lhs => rw [h1]
          ring
    rcases sp B with ⟨B₁, hB₁⟩
    rw [hB0, MvPolynomial.eval₂_zero, add_zero] at hB₁
    exact ⟨B₁, mul_left_cancel₀ (MvPolynomial.X_ne_zero 2)
      (by rw [pow_succ', hB₁] at hB; linear_combination hB)⟩

private lemma ellCubic_dvd_of_vanish_chart2 {d : ℕ} {H : MvPolynomial (Fin 3) ℂ}
    (hH : H.IsHomogeneous d) (hvan : ∀ p ∈ ellCurve ∩ stdChart 2 2, vanishesAt H p) :
    ellCubic ∣ H := by
  have hdvd : ellAff 2 ∣ dehomog 2 H := ellAff2_dvd_of_vanish fun y hy => by
    rcases (mem_ellCurve_aff_iff 2 y).mpr hy with ⟨p, hp, rfl⟩
    have hv : MvPolynomial.eval p.rep H = 0 := hvan p hp
    rw [eval_rep_eq_dehomog 2 hH hp.2] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero d hp.2)
  rcases hdvd with ⟨Q, hQ⟩
  let QH := homogPoly 2 Q.totalDegree Q
  have hprod : MvPolynomial.X 2 ^ (Q.totalDegree + 3) * H =
      ellCubic * (MvPolynomial.X 2 ^ d * QH) := by
    refine sub_eq_zero.mp (mvPoly3_eq_zero_of_chart2 fun v hv2 => ?_)
    have hv : v ≠ 0 := fun h => hv2 (congrFun h 2)
    let p : ProjSpace 2 := Projectivization.mk ℂ v hv
    rcases (Projectivization.mk_eq_mk_iff ℂ _ _
      (Projectivization.rep_nonzero p) hv).mp (Projectivization.mk_rep p) with ⟨u, hu⟩
    have hp2 : p ∈ stdChart 2 2 :=
      fun hp0 => hv2 (by
        have h2 := congrFun hu 2
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h2
        have hp0' : p.rep 2 = 0 := hp0
        rw [hp0'] at h2
        exact (mul_eq_zero.mp h2).resolve_left (Units.ne_zero u))
    have hGH : (MvPolynomial.X 2 ^ (Q.totalDegree + 3) * H -
        ellCubic * (MvPolynomial.X 2 ^ d * QH)).IsHomogeneous (Q.totalDegree + 3 + d) := by
      have h1 : (MvPolynomial.X 2 ^ (Q.totalDegree + 3) * H).IsHomogeneous
          (Q.totalDegree + 3 + d) := by
        simpa only [one_mul] using ((MvPolynomial.isHomogeneous_X ℂ 2).pow _).mul hH
      have h2 : (ellCubic * (MvPolynomial.X 2 ^ d * QH)).IsHomogeneous
          (3 + (d + Q.totalDegree)) := by
        simpa only [one_mul] using ellCubic_homog.mul
          (((MvPolynomial.isHomogeneous_X ℂ 2).pow d).mul (homogPoly_isHomogeneous 2 le_rfl))
      have hdeg : 3 + (d + Q.totalDegree) = Q.totalDegree + 3 + d := by omega
      exact h1.sub (hdeg ▸ h2)
    have hsm := eval_smul_homog hGH (u : ℂ) v
    have hup : (u : ℂ) • v = p.rep := hu
    rw [hup] at hsm
    suffices h0 : (u : ℂ) ^ (Q.totalDegree + 3 + d) *
        MvPolynomial.eval v (MvPolynomial.X 2 ^ (Q.totalDegree + 3) * H -
          ellCubic * (MvPolynomial.X 2 ^ d * QH)) = 0 from
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Units.ne_zero u))
    rw [← hsm]
    simp only [QH, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
      eval_rep_eq_dehomog 2 hH hp2, eval_rep_eq_dehomog 2 ellCubic_homog hp2,
      eval_homogPoly 2 (le_rfl : Q.totalDegree ≤ Q.totalDegree) hp2,
      show dehomog 2 ellCubic = ellAff 2 from rfl, hQ]
    ring
  exact cancel_X2_ellCubic (Q.totalDegree + 3) ⟨MvPolynomial.X 2 ^ d * QH, hprod⟩

private lemma ellAff_dvd_of_vanish (a : Fin 3) {P : MvPolynomial (Fin 2) ℂ}
    (hvan : ∀ y : Fin 2 → ℂ, MvPolynomial.eval y (ellAff a) = 0 → MvPolynomial.eval y P = 0) :
    ellAff a ∣ P := by
  let H := homogPoly a P.totalDegree P
  have hH : H.IsHomogeneous P.totalDegree := homogPoly_isHomogeneous a le_rfl
  rcases ellCubic_dvd_of_vanish_chart2 ((MvPolynomial.isHomogeneous_X ℂ a).mul hH)
      (fun p ⟨hp, _⟩ => by
        change MvPolynomial.eval p.rep (MvPolynomial.X a * H) = 0
        rw [map_mul, MvPolynomial.eval_X]
        by_cases hpa : p.rep a = 0
        · rw [hpa, zero_mul]
        · rw [eval_homogPoly a le_rfl hpa,
            hvan _ ((mem_ellCurve_aff_iff a _).mp ⟨p, ⟨hp, hpa⟩, rfl⟩), mul_zero, mul_zero])
    with ⟨B, hB⟩
  have hdeh : dehomog a (MvPolynomial.X a * H) = P := by
    rw [dehomog_eq_hom, map_mul, MvPolynomial.eval₂Hom_X', Fin.insertNth_apply_same, one_mul]
    dsimp only [H, homogPoly]
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum P]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, one_pow, mul_one,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hd2 := congrArg (dehomog a) hB
  rw [hdeh, dehomog_eq_hom, map_mul, ← dehomog_eq_hom, ← dehomog_eq_hom] at hd2
  exact ⟨dehomog a B, hd2⟩

private lemma ellCurve_isIrreducible : @IsIrreducible (ProjSpace 2) (projZariski 2) ellCurve := by
  refine ⟨⟨ellInf, ellInf_mem⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ ⟨p₁, hp₁E, hp₁U⟩ ⟨p₂, hp₂E, hp₂U⟩
  have hcl : ∀ U : Set (ProjSpace 2), (projZariski 2).IsOpen U → (ellCurve ∩ U).Nonempty →
      (ellCurve ∩ stdChart 2 2 ∩ U).Nonempty := fun U hU ⟨p, hpE, hpU⟩ => by
    by_contra hem
    have hclU : @IsClosed (ProjSpace 2) (projZariski 2) Uᶜ :=
      (@isClosed_compl_iff (ProjSpace 2) (projZariski 2) U).mpr hU
    rcases (projZariski_isClosed_iff Uᶜ).mp hclU with ⟨S, hS, hUc⟩
    have hpnot : p ∉ Uᶜ := fun h => h hpU
    rw [hUc] at hpnot
    have ⟨q, hqS, hnq⟩ : ∃ q ∈ S, ¬ vanishesAt q.2 p := by
      by_contra hall; apply hpnot; intro q hq
      exact Classical.not_not.mp fun hn => hall ⟨q, hq, hn⟩
    rcases ellCubic_dvd_of_vanish_chart2 (hS q hqS) (fun r hr => by
      have hrc : r ∈ Uᶜ := fun hrU => hem ⟨r, hr, hrU⟩
      rw [hUc] at hrc; exact hrc q hqS) with ⟨A, hA⟩
    apply hnq
    change MvPolynomial.eval p.rep q.2 = 0
    rw [hA, map_mul, show MvPolynomial.eval p.rep ellCubic = 0 from hpE, zero_mul]
  rcases hcl U₁ hU₁ ⟨p₁, hp₁E, hp₁U⟩ with ⟨r₁, ⟨hr₁E, hr₁2⟩, hr₁U⟩
  rcases hcl U₂ hU₂ ⟨p₂, hp₂E, hp₂U⟩ with ⟨r₂, ⟨hr₂E, hr₂2⟩, hr₂U⟩
  by_contra hem
  rcases exists_affineBasicOpen_sub hU₁ hr₁2 hr₁U with ⟨C₁, hC₁, hs₁⟩
  rcases exists_affineBasicOpen_sub hU₂ hr₂2 hr₂U with ⟨C₂, hC₂, hs₂⟩
  have hdvd : ellAff 2 ∣ C₁ * C₂ := ellAff2_dvd_of_vanish fun y hy => by
    rw [map_mul]
    by_contra hne
    rcases (mem_ellCurve_aff_iff 2 y).mpr hy with ⟨r, ⟨hrE, hr2⟩, rfl⟩
    exact hem ⟨r, hrE, hs₁ ⟨hr2, left_ne_zero_of_mul hne⟩, hs₂ ⟨hr2, right_ne_zero_of_mul hne⟩⟩
  rcases ellAff2_dvd_mul hdvd with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · exact hC₁ (by
      rw [hQ, map_mul, (mem_ellCurve_aff_iff 2 _).mp ⟨r₁, ⟨hr₁E, hr₁2⟩, rfl⟩, zero_mul])
  · exact hC₂ (by
      rw [hQ, map_mul, (mem_ellCurve_aff_iff 2 _).mp ⟨r₂, ⟨hr₂E, hr₂2⟩, rfl⟩, zero_mul])

private def segreIdx (a b : Fin 3) : Fin 9 := ⟨3 * a.1 + b.1, by omega⟩

private lemma segreIdx_inj {a₁ b₁ a₂ b₂ : Fin 3} (h : segreIdx a₁ b₁ = segreIdx a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hv : 3 * a₁.1 + b₁.1 = 3 * a₂.1 + b₂.1 := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private def segreFst (i : Fin 9) : Fin 3 := ⟨i.1 / 3, by omega⟩
private def segreSnd (i : Fin 9) : Fin 3 := ⟨i.1 % 3, by omega⟩

private lemma segreIdx_eta (i : Fin 9) : segreIdx (segreFst i) (segreSnd i) = i :=
  Fin.ext (by dsimp [segreIdx, segreFst, segreSnd]; omega)

private lemma segreFst_idx (a b : Fin 3) : segreFst (segreIdx a b) = a :=
  Fin.ext (by dsimp [segreFst, segreIdx]; omega)

private lemma segreSnd_idx (a b : Fin 3) : segreSnd (segreIdx a b) = b :=
  Fin.ext (by dsimp [segreSnd, segreIdx]; omega)

private def segreVec (v w : Fin 3 → ℂ) : Fin 9 → ℂ :=
  fun i => v (segreFst i) * w (segreSnd i)

private lemma segreVec_apply (v w : Fin 3 → ℂ) (a b : Fin 3) :
    segreVec v w (segreIdx a b) = v a * w b := by
  simp [segreVec, segreFst_idx, segreSnd_idx]

private lemma segreVec_ne_zero {v w : Fin 3 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    segreVec v w ≠ 0 := by
  have ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h; exact hv (funext fun a => Classical.not_not.mp (not_exists.mp h a))
  have ⟨b, hb⟩ : ∃ b, w b ≠ 0 := by
    by_contra h; exact hw (funext fun b => Classical.not_not.mp (not_exists.mp h b))
  intro h0
  exact mul_ne_zero ha hb (by simpa [segreVec_apply] using congrFun h0 (segreIdx a b))

private noncomputable def segreMap (p q : ProjSpace 2) : ProjSpace 8 :=
  Projectivization.mk ℂ (segreVec p.rep q.rep)
    (segreVec_ne_zero (Projectivization.rep_nonzero p) (Projectivization.rep_nonzero q))

private lemma segreMap_rep_scale (p q : ProjSpace 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a b : Fin 3,
      (segreMap p q).rep (segreIdx a b) = c * (p.rep a * q.rep b) := by
  rcases (Projectivization.mk_eq_mk_iff ℂ _ _
    (Projectivization.rep_nonzero (segreMap p q))
    (segreVec_ne_zero (Projectivization.rep_nonzero p) (Projectivization.rep_nonzero q))).mp
    (Projectivization.mk_rep (segreMap p q)) with ⟨u, hu⟩
  refine ⟨(u : ℂ), u.ne_zero, fun a b => ?_⟩
  have h := congrFun hu (segreIdx a b)
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply] at h
  exact h.symm

private lemma segreMap_mem_stdChart (p q : ProjSpace 2) (a b : Fin 3) :
    segreMap p q ∈ stdChart 8 (segreIdx a b) ↔ p ∈ stdChart 2 a ∧ q ∈ stdChart 2 b := by
  rcases segreMap_rep_scale p q with ⟨c, hc, hrep⟩
  change (segreMap p q).rep (segreIdx a b) ≠ 0 ↔ p.rep a ≠ 0 ∧ q.rep b ≠ 0
  rw [hrep a b, mul_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

private lemma homog_finset_prod {m : ℕ} {ι : Type} (S : Finset ι)
    (g : ι → MvPolynomial (Fin m) ℂ) (deg : ι → ℕ)
    (hg : ∀ i ∈ S, (g i).IsHomogeneous (deg i)) :
    (∏ i ∈ S, g i).IsHomogeneous (∑ i ∈ S, deg i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin m) ℂ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma segreMap_sep_continuous_left (q : ProjSpace 2) :
    @Continuous (ProjSpace 2) (ProjSpace 8) (projZariski 2) (projZariski 8)
      (fun p => segreMap p q) := by
  let _ : TopologicalSpace (ProjSpace 2) := projZariski 2
  let _ : TopologicalSpace (ProjSpace 8) := projZariski 8
  refine continuous_iff_isClosed.mpr fun Z hZ => ?_
  rcases (projZariski_isClosed_iff Z).mp hZ with ⟨S, hS, rfl⟩
  let φ : MvPolynomial (Fin 9) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.C (q.rep (segreSnd i)) * MvPolynomial.X (segreFst i))
  have hφ_hom : ∀ {d : ℕ} {P : MvPolynomial (Fin 9) ℂ}, P.IsHomogeneous d →
      (φ P).IsHomogeneous d := fun {d P} hP => by
    rw [show φ P = ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) *
        ∏ i : Fin 9, (MvPolynomial.C (q.rep (segreSnd i)) * MvPolynomial.X (segreFst i)) ^ s i
      from MvPolynomial.eval₂_eq' _ _ P]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hsd : ∑ i : Fin 9, s i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using
        hP (MvPolynomial.mem_support_iff.mp hs)
    have hpr : (∏ i : Fin 9, (MvPolynomial.C (q.rep (segreSnd i)) *
        MvPolynomial.X (segreFst i)) ^ s i).IsHomogeneous (∑ i : Fin 9, s i) :=
      homog_finset_prod Finset.univ _ (fun i => s i) fun i _ => by
        simpa only [zero_add, one_mul] using
          ((MvPolynomial.isHomogeneous_C (Fin 3) (q.rep (segreSnd i))).mul
            (MvPolynomial.isHomogeneous_X ℂ (segreFst i))).pow (s i)
    rw [hsd] at hpr
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (P.coeff s)).mul hpr
  refine (projZariski_isClosed_iff _).mpr
    ⟨(fun r : ℕ × MvPolynomial (Fin 9) ℂ => (r.1, φ r.2)) '' S,
      by rintro _ ⟨r, hr, rfl⟩; exact hφ_hom (hS r hr), ?_⟩
  ext p; simp only [mem_preimage, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun r hr => ?_
  have hev : MvPolynomial.eval p.rep (φ r.2) = MvPolynomial.eval (segreVec p.rep q.rep) r.2 := by
    rw [show φ r.2 = MvPolynomial.eval₂ MvPolynomial.C _ r.2 from rfl,
      MvPolynomial.eval_eval₂, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [segreVec, mul_comm]
  change vanishesAt r.2 (segreMap p q) ↔ MvPolynomial.eval p.rep (φ r.2) = 0
  rw [hev, segreMap, vanishesAt_mk (hS r hr)]

private lemma segreMap_sep_continuous_right (p : ProjSpace 2) :
    @Continuous (ProjSpace 2) (ProjSpace 8) (projZariski 2) (projZariski 8)
      (fun q => segreMap p q) := by
  let _ : TopologicalSpace (ProjSpace 2) := projZariski 2
  let _ : TopologicalSpace (ProjSpace 8) := projZariski 8
  refine continuous_iff_isClosed.mpr fun Z hZ => ?_
  rcases (projZariski_isClosed_iff Z).mp hZ with ⟨S, hS, rfl⟩
  let φ : MvPolynomial (Fin 9) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.C (p.rep (segreFst i)) * MvPolynomial.X (segreSnd i))
  have hφ_hom : ∀ {d : ℕ} {P : MvPolynomial (Fin 9) ℂ}, P.IsHomogeneous d →
      (φ P).IsHomogeneous d := fun {d P} hP => by
    rw [show φ P = ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) *
        ∏ i : Fin 9, (MvPolynomial.C (p.rep (segreFst i)) * MvPolynomial.X (segreSnd i)) ^ s i
      from MvPolynomial.eval₂_eq' _ _ P]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hsd : ∑ i : Fin 9, s i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using
        hP (MvPolynomial.mem_support_iff.mp hs)
    have hpr : (∏ i : Fin 9, (MvPolynomial.C (p.rep (segreFst i)) *
        MvPolynomial.X (segreSnd i)) ^ s i).IsHomogeneous (∑ i : Fin 9, s i) :=
      homog_finset_prod Finset.univ _ (fun i => s i) fun i _ => by
        simpa only [zero_add, one_mul] using
          ((MvPolynomial.isHomogeneous_C (Fin 3) (p.rep (segreFst i))).mul
            (MvPolynomial.isHomogeneous_X ℂ (segreSnd i))).pow (s i)
    rw [hsd] at hpr
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (P.coeff s)).mul hpr
  refine (projZariski_isClosed_iff _).mpr
    ⟨(fun r : ℕ × MvPolynomial (Fin 9) ℂ => (r.1, φ r.2)) '' S,
      by rintro _ ⟨r, hr, rfl⟩; exact hφ_hom (hS r hr), ?_⟩
  ext q; simp only [mem_preimage, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun r hr => ?_
  have hev : MvPolynomial.eval q.rep (φ r.2) = MvPolynomial.eval (segreVec p.rep q.rep) r.2 := by
    rw [show φ r.2 = MvPolynomial.eval₂ MvPolynomial.C _ r.2 from rfl,
      MvPolynomial.eval_eval₂, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [segreVec]
  change vanishesAt r.2 (segreMap p q) ↔ MvPolynomial.eval q.rep (φ r.2) = 0
  rw [hev, segreMap, vanishesAt_mk (hS r hr)]

private def counterSurface : Set (ProjSpace 8) :=
  { z : ProjSpace 8 | ∃ p ∈ ellCurve, ∃ q ∈ ellCurve, segreMap p q = z }

private lemma counterSurface_isClosed :
    @IsClosed (ProjSpace 8) (projZariski 8) counterSurface := by
  let minor (a b a' b' : Fin 3) : MvPolynomial (Fin 9) ℂ :=
    MvPolynomial.X (segreIdx a b) * MvPolynomial.X (segreIdx a' b') -
      MvPolynomial.X (segreIdx a b') * MvPolynomial.X (segreIdx a' b)
  let rowCub (b : Fin 3) : MvPolynomial (Fin 9) ℂ :=
    MvPolynomial.X (segreIdx 1 b) ^ 2 * MvPolynomial.X (segreIdx 2 b) -
      MvPolynomial.X (segreIdx 0 b) ^ 3 +
      MvPolynomial.X (segreIdx 0 b) * MvPolynomial.X (segreIdx 2 b) ^ 2
  let colCub (a : Fin 3) : MvPolynomial (Fin 9) ℂ :=
    MvPolynomial.X (segreIdx a 1) ^ 2 * MvPolynomial.X (segreIdx a 2) -
      MvPolynomial.X (segreIdx a 0) ^ 3 +
      MvPolynomial.X (segreIdx a 0) * MvPolynomial.X (segreIdx a 2) ^ 2
  let S : Set (ℕ × MvPolynomial (Fin 9) ℂ) :=
    { r | ∃ a b a' b' : Fin 3, r = (2, minor a b a' b') } ∪
    { r | ∃ b : Fin 3, r = (3, rowCub b) } ∪
    { r | ∃ a : Fin 3, r = (3, colCub a) }
  refine (projZariski_isClosed_iff _).mpr ⟨S, ?_, ?_⟩
  · rintro _ ((⟨a, b, a', b', rfl⟩ | ⟨b, rfl⟩) | ⟨a, rfl⟩)
    · exact ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
        ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))
    · have hx : ∀ a : Fin 3,
          (MvPolynomial.X (segreIdx a b) : MvPolynomial (Fin 9) ℂ).IsHomogeneous 1 :=
        fun _ => MvPolynomial.isHomogeneous_X ℂ _
      have t1 : (MvPolynomial.X (segreIdx 1 b) ^ 2 *
          MvPolynomial.X (segreIdx 2 b) : MvPolynomial (Fin 9) ℂ).IsHomogeneous 3 :=
        by simpa using ((hx 1).pow 2).mul (hx 2)
      have t2 : (MvPolynomial.X (segreIdx 0 b) ^ 3 : MvPolynomial (Fin 9) ℂ).IsHomogeneous 3 :=
        by simpa using (hx 0).pow 3
      have t3 : (MvPolynomial.X (segreIdx 0 b) *
          MvPolynomial.X (segreIdx 2 b) ^ 2 : MvPolynomial (Fin 9) ℂ).IsHomogeneous 3 :=
        by simpa using (hx 0).mul ((hx 2).pow 2)
      exact (t1.sub t2).add t3
    · have hx : ∀ b : Fin 3,
          (MvPolynomial.X (segreIdx a b) : MvPolynomial (Fin 9) ℂ).IsHomogeneous 1 :=
        fun _ => MvPolynomial.isHomogeneous_X ℂ _
      have t1 : (MvPolynomial.X (segreIdx a 1) ^ 2 *
          MvPolynomial.X (segreIdx a 2) : MvPolynomial (Fin 9) ℂ).IsHomogeneous 3 :=
        by simpa using ((hx 1).pow 2).mul (hx 2)
      have t2 : (MvPolynomial.X (segreIdx a 0) ^ 3 : MvPolynomial (Fin 9) ℂ).IsHomogeneous 3 :=
        by simpa using (hx 0).pow 3
      have t3 : (MvPolynomial.X (segreIdx a 0) *
          MvPolynomial.X (segreIdx a 2) ^ 2 : MvPolynomial (Fin 9) ℂ).IsHomogeneous 3 :=
        by simpa using (hx 0).mul ((hx 2).pow 2)
      exact (t1.sub t2).add t3
  · ext z; constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      rcases segreMap_rep_scale p q with ⟨c, _, hrep⟩
      rintro _ ((⟨a, b, a', b', rfl⟩ | ⟨b, rfl⟩) | ⟨a, rfl⟩)
      · change MvPolynomial.eval (segreMap p q).rep (minor a b a' b') = 0
        simp only [minor, map_sub, map_mul, MvPolynomial.eval_X, hrep]; ring
      · change MvPolynomial.eval (segreMap p q).rep (rowCub b) = 0
        have hp0 : p.rep 1 ^ 2 * p.rep 2 - p.rep 0 ^ 3 + p.rep 0 * p.rep 2 ^ 2 = 0 := by
          have h' : MvPolynomial.eval p.rep ellCubic = 0 := hp; simpa [ellCubic] using h'
        simp only [rowCub, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, hrep]
        linear_combination (c * q.rep b) ^ 3 * hp0
      · change MvPolynomial.eval (segreMap p q).rep (colCub a) = 0
        have hq0 : q.rep 1 ^ 2 * q.rep 2 - q.rep 0 ^ 3 + q.rep 0 * q.rep 2 ^ 2 = 0 := by
          have h' : MvPolynomial.eval q.rep ellCubic = 0 := hq; simpa [ellCubic] using h'
        simp only [colCub, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, hrep]
        linear_combination (c * p.rep a) ^ 3 * hq0
    · intro hall
      have ⟨i₀, hi₀⟩ : ∃ i : Fin 9, z.rep i ≠ 0 := by
        by_contra h
        exact Projectivization.rep_nonzero z
          (funext fun i => Classical.not_not.mp (not_exists.mp h i))
      let a₀ := segreFst i₀; let b₀ := segreSnd i₀
      have hz0 : z.rep (segreIdx a₀ b₀) ≠ 0 := by rwa [segreIdx_eta]
      let v : Fin 3 → ℂ := fun a => z.rep (segreIdx a b₀)
      let w : Fin 3 → ℂ := fun b => z.rep (segreIdx a₀ b)
      have hv : v ≠ 0 := fun h => hz0 (congrFun h a₀)
      have hw : w ≠ 0 := fun h => hz0 (congrFun h b₀)
      have hpE : Projectivization.mk ℂ v hv ∈ ellCurve := by
        rw [mem_ellCurve_mk]
        have hr : MvPolynomial.eval z.rep (rowCub b₀) = 0 :=
          hall (3, rowCub b₀) (Or.inl (Or.inr ⟨b₀, rfl⟩))
        simpa [rowCub, v] using hr
      have hqE : Projectivization.mk ℂ w hw ∈ ellCurve := by
        rw [mem_ellCurve_mk]
        have hc : MvPolynomial.eval z.rep (colCub a₀) = 0 :=
          hall (3, colCub a₀) (Or.inr ⟨a₀, rfl⟩)
        simpa [colCub, w] using hc
      refine ⟨Projectivization.mk ℂ v hv, hpE, Projectivization.mk ℂ w hw, hqE, ?_⟩
      rcases (Projectivization.mk_eq_mk_iff ℂ _ _
        (Projectivization.rep_nonzero (Projectivization.mk ℂ v hv)) hv).mp
        (Projectivization.mk_rep (Projectivization.mk ℂ v hv)) with ⟨uv, huv⟩
      rcases (Projectivization.mk_eq_mk_iff ℂ _ _
        (Projectivization.rep_nonzero (Projectivization.mk ℂ w hw)) hw).mp
        (Projectivization.mk_rep (Projectivization.mk ℂ w hw)) with ⟨uw, huw⟩
      conv_rhs => rw [← Projectivization.mk_rep z]
      rw [segreMap, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 ((uv : ℂ) * (uw : ℂ) * z.rep (segreIdx a₀ b₀))
        (mul_ne_zero (mul_ne_zero uv.ne_zero uw.ne_zero) hz0), funext fun i => ?_⟩
      rw [← segreIdx_eta i]
      let a := segreFst i; let b := segreSnd i
      have hm : MvPolynomial.eval z.rep (minor a b a₀ b₀) = 0 :=
        hall (2, minor a b a₀ b₀) (Or.inl (Or.inl ⟨a, b, a₀, b₀, rfl⟩))
      simp only [minor, map_sub, map_mul, MvPolynomial.eval_X] at hm
      have hva := congrFun huv a
      have hwb := congrFun huw b
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, v, w] at hva hwb
      change ((uv : ℂ) * (uw : ℂ) * z.rep (segreIdx a₀ b₀)) * z.rep (segreIdx a b) =
        segreVec _ _ (segreIdx a b)
      rw [segreVec_apply]
      have ea : (Projectivization.mk ℂ v hv).rep a = (uv : ℂ) * z.rep (segreIdx a b₀) := hva.symm
      have eb : (Projectivization.mk ℂ w hw).rep b = (uw : ℂ) * z.rep (segreIdx a₀ b) := hwb.symm
      rw [ea, eb]
      linear_combination (uv : ℂ) * (uw : ℂ) * hm

private lemma counterSurface_isIrreducible :
    @IsIrreducible (ProjSpace 8) (projZariski 8) counterSurface := by
  refine ⟨⟨segreMap ellInf ellInf, ellInf, ellInf_mem, ellInf, ellInf_mem, rfl⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ ⟨_, ⟨p₁, hp₁, q₁, hq₁, rfl⟩, h1⟩ ⟨_, ⟨p₂, hp₂, q₂, hq₂, rfl⟩, h2⟩
  let V₁ : Set (ProjSpace 2) := { p | ∃ q ∈ ellCurve, segreMap p q ∈ U₁ }
  let V₂ : Set (ProjSpace 2) := { p | ∃ q ∈ ellCurve, segreMap p q ∈ U₂ }
  have hV₁ : (projZariski 2).IsOpen V₁ := by
    have heq : V₁ = ⋃₀ ((fun q => (fun p => segreMap p q) ⁻¹' U₁) '' ellCurve) := by
      ext p; simp [V₁]
    rw [heq]; refine (projZariski 2).isOpen_sUnion _ ?_
    rintro _ ⟨q, _, rfl⟩
    exact @IsOpen.preimage _ _ (projZariski 2) (projZariski 8) _
      (segreMap_sep_continuous_left q) _ hU₁
  have hV₂ : (projZariski 2).IsOpen V₂ := by
    have heq : V₂ = ⋃₀ ((fun q => (fun p => segreMap p q) ⁻¹' U₂) '' ellCurve) := by
      ext p; simp [V₂]
    rw [heq]; refine (projZariski 2).isOpen_sUnion _ ?_
    rintro _ ⟨q, _, rfl⟩
    exact @IsOpen.preimage _ _ (projZariski 2) (projZariski 8) _
      (segreMap_sep_continuous_left q) _ hU₂
  rcases ellCurve_isIrreducible.2 V₁ V₂ hV₁ hV₂
    ⟨p₁, hp₁, q₁, hq₁, h1⟩ ⟨p₂, hp₂, q₂, hq₂, h2⟩ with
    ⟨p₀, hp₀, ⟨q₁', hq₁', h1'⟩, ⟨q₂', hq₂', h2'⟩⟩
  have hW₁ := @IsOpen.preimage _ _ (projZariski 2) (projZariski 8) _
    (segreMap_sep_continuous_right p₀) _ hU₁
  have hW₂ := @IsOpen.preimage _ _ (projZariski 2) (projZariski 8) _
    (segreMap_sep_continuous_right p₀) _ hU₂
  rcases ellCurve_isIrreducible.2 _ _ hW₁ hW₂ ⟨q₁', hq₁', h1'⟩ ⟨q₂', hq₂', h2'⟩ with
    ⟨q₀, hq₀, hg₁, hg₂⟩
  exact ⟨segreMap p₀ q₀, ⟨p₀, hp₀, q₀, hq₀, rfl⟩, hg₁, hg₂⟩

private lemma product_ideal_span (a₀ b₀ : Fin 3)
    (P : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ)
    (hvan : ∀ (u v : Fin 2 → ℂ),
      MvPolynomial.eval u (ellAff a₀) = 0 → MvPolynomial.eval v (ellAff b₀) = 0 →
      MvPolynomial.eval (Sum.elim u v) P = 0) :
    P ∈ Ideal.span ({MvPolynomial.rename Sum.inl (ellAff a₀),
      MvPolynomial.rename Sum.inr (ellAff b₀)} : Set (MvPolynomial (Fin 2 ⊕ Fin 2) ℂ)) := by
  let e := MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin 2)
  let Q : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) := e (MvPolynomial.rename
    (Equiv.sumComm (Fin 2) (Fin 2)) P)
  let Ib : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {ellAff b₀}
  let π : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ Ib) :=
    { toFun := Ideal.Quotient.mk Ib
      map_add' := map_add _
      map_smul' := fun c r => by
        exact congrArg (Ideal.Quotient.mk Ib) rfl }
  let mons : Set (MvPolynomial (Fin 2) ℂ) :=
    (fun s : Fin 2 →₀ ℕ => MvPolynomial.monomial s (1 : ℂ)) '' (Q.support : Set (Fin 2 →₀ ℕ))
  rcases exists_linearIndependent ℂ (π '' mons) with ⟨B, hBsub, hBspan, hBli⟩
  have hBfin : B.Finite := Set.Finite.subset ((Q.support.finite_toSet.image _).image π) hBsub
  let Bf : Finset (MvPolynomial (Fin 2) ℂ ⧸ Ib) := hBfin.toFinset
  let liftB : B → MvPolynomial (Fin 2) ℂ := fun b => Classical.choose (hBsub b.2)
  have hliftB : ∀ b : B, π (liftB b) = b.1 := fun b => (Classical.choose_spec (hBsub b.2)).2
  have hmon_decomp : ∀ s ∈ Q.support, ∃ (c : B → ℂ) (R : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.monomial s (1 : ℂ) = R * ellAff b₀ +
        ∑ b ∈ Bf.attach, MvPolynomial.C (c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) *
          liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩ := by
    intro s hs
    have hm : π (MvPolynomial.monomial s 1) ∈ Submodule.span ℂ B := by
      have : π (MvPolynomial.monomial s 1) ∈ Submodule.span ℂ (π '' mons) :=
        Submodule.subset_span ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rwa [← hBspan] at this
    let _ : Fintype B := hBfin.fintype
    have hsr : Submodule.span ℂ (Set.range (Subtype.val : B → _)) = Submodule.span ℂ B := by
      rw [Subtype.range_coe]
    rw [← hsr, Finsupp.mem_span_range_iff_exists_finsupp] at hm
    rcases hm with ⟨cf, hcf⟩
    let c : B → ℂ := fun b => cf b
    have hc : ∑ b : B, c b • (b : MvPolynomial (Fin 2) ℂ ⧸ Ib) = π (MvPolynomial.monomial s 1) :=
      (Finsupp.sum_fintype cf (fun b a => a • (b : MvPolynomial (Fin 2) ℂ ⧸ Ib))
        (fun _ => zero_smul _ _)).symm.trans hcf
    have hdiff : π (MvPolynomial.monomial s 1 -
        ∑ b ∈ Bf.attach, MvPolynomial.C (c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) *
          liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero, ← hc]
      refine Eq.symm ?_
      have hsum_eq : ∑ b : B, c b • (b : MvPolynomial (Fin 2) ℂ ⧸ Ib) =
          ∑ b ∈ Bf.attach, c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩ • b.1 :=
        Finset.sum_bij (fun (b : B) _ => ⟨b.1, hBfin.mem_toFinset.mpr b.2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun (b₁ : B) _ (b₂ : B) _ h => Subtype.ext (congrArg (fun z : { x // x ∈ Bf } => z.1) h))
          (fun b _ => ⟨⟨b.1, hBfin.mem_toFinset.mp b.2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]; refine Finset.sum_congr rfl fun b _ => ?_
      have hsm : MvPolynomial.C (c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) *
          liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩ =
          c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩ • liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩ :=
        MvPolynomial.C_mul'
      rw [hsm, map_smul, hliftB]
    have hIb : MvPolynomial.monomial s 1 -
        ∑ b ∈ Bf.attach, MvPolynomial.C (c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) *
          liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩ ∈ Ib :=
      Ideal.Quotient.eq_zero_iff_mem.mp hdiff
    rw [Ideal.mem_span_singleton] at hIb
    rcases hIb with ⟨R, hR⟩
    exact ⟨c, R, by linear_combination hR⟩
  let inl : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
    (MvPolynomial.rename Sum.inl).toRingHom
  let inr : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
    (MvPolynomial.rename Sum.inr).toRingHom
  have hPeq : P = ∑ s ∈ Q.support, inl (Q.coeff s) * inr (MvPolynomial.monomial s 1) := by
    have h1 : MvPolynomial.rename (Equiv.sumComm (Fin 2) (Fin 2)) P = e.symm Q :=
      (e.symm_apply_apply _).symm
    have h2 : P = MvPolynomial.rename (Equiv.sumComm (Fin 2) (Fin 2)) (e.symm Q) := by
      rw [← h1, MvPolynomial.rename_rename]
      have hid : (⇑(Equiv.sumComm (Fin 2) (Fin 2)) ∘ ⇑(Equiv.sumComm (Fin 2) (Fin 2))) = id :=
        funext fun x => by cases x <;> rfl
      rw [hid, MvPolynomial.rename_id]; rfl
    have hCsym : ∀ A : MvPolynomial (Fin 2) ℂ,
        e.symm (MvPolynomial.C A) = MvPolynomial.rename Sum.inr A := fun A =>
      e.injective (by
        rw [e.apply_symm_apply]
        induction A using MvPolynomial.induction_on with
        | C c => simp [e]
        | add a b i1 i2 => simp [map_add, i1, i2]
        | mul_X a k ik => simp [map_mul, ik, e])
    have hXsym : ∀ j : Fin 2, e.symm (MvPolynomial.X j) = MvPolynomial.X (Sum.inl j) :=
      fun j => e.injective (by simp [e])
    conv_lhs => rw [h2, MvPolynomial.as_sum Q]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, hCsym, MvPolynomial.rename_rename,
      show (⇑(Equiv.sumComm (Fin 2) (Fin 2)) ∘ Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) = Sum.inl from rfl]
    congr 1
    conv_lhs => rw [Finsupp.prod_fintype s _ (fun _ => pow_zero _), map_prod, map_prod]
    conv_rhs => rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype s _ (fun _ => pow_zero _), map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, map_pow, map_pow, hXsym]; simp [inr]
  have hPi : ∀ s : { s // s ∈ Q.support },
      ∃ (c : B → ℂ) (R : MvPolynomial (Fin 2) ℂ),
        inr (MvPolynomial.monomial s.1 1) = inr R * inr (ellAff b₀) +
          ∑ b ∈ Bf.attach, inl (MvPolynomial.C (c ⟨b.1, hBfin.mem_toFinset.mp b.2⟩)) *
            inr (liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) := fun s => by
    rcases hmon_decomp s.1 s.2 with ⟨c, R, hR⟩
    refine ⟨c, R, ?_⟩
    rw [hR, map_add, map_mul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]; congr 1
    change MvPolynomial.rename Sum.inr (MvPolynomial.C _) =
      MvPolynomial.rename Sum.inl (MvPolynomial.C _)
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
  rcases Classical.axiomOfChoice hPi with ⟨cfn, hPi'⟩
  rcases Classical.axiomOfChoice (fun s => (hPi' s)) with ⟨Rfn, hspec⟩
  let coeffB (b : { x // x ∈ Bf }) : MvPolynomial (Fin 2) ℂ :=
    ∑ s ∈ Q.support.attach, Q.coeff s.1 * MvPolynomial.C (cfn s ⟨b.1, hBfin.mem_toFinset.mp b.2⟩)
  have hPsplit : P =
      (∑ s ∈ Q.support.attach, inl (Q.coeff s.1) * inr (Rfn s)) * inr (ellAff b₀) +
      ∑ b ∈ Bf.attach, inl (coeffB b) * inr (liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩) := by
    rw [hPeq, ← Finset.sum_attach Q.support]
    have h1 : ∑ s ∈ Q.support.attach, inl (Q.coeff s.1) * inr (MvPolynomial.monomial s.1 1) =
        ∑ s ∈ Q.support.attach, (inl (Q.coeff s.1) * inr (Rfn s) * inr (ellAff b₀) +
          ∑ b ∈ Bf.attach, inl (Q.coeff s.1 *
            MvPolynomial.C (cfn s ⟨b.1, hBfin.mem_toFinset.mp b.2⟩)) *
            inr (liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩)) :=
      Finset.sum_congr rfl fun s _ => by
        rw [hspec s, mul_add, Finset.mul_sum]
        exact congrArg₂ (· + ·) (mul_assoc _ _ _).symm
          (Finset.sum_congr rfl fun b _ => by rw [map_mul, mul_assoc])
    rw [h1, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_comm]
    exact congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun b _ => by simp only [coeffB, map_sum, Finset.sum_mul])
  have hcoeff_dvd : ∀ b : { x // x ∈ Bf }, ellAff a₀ ∣ coeffB b := by
    intro b₀'
    refine ellAff_dvd_of_vanish a₀ fun u hu => ?_
    let pol : MvPolynomial (Fin 2) ℂ :=
      ∑ b ∈ Bf.attach, MvPolynomial.C (MvPolynomial.eval u (coeffB b)) *
        liftB ⟨b.1, hBfin.mem_toFinset.mp b.2⟩
    have hpol_van : ∀ v : Fin 2 → ℂ, MvPolynomial.eval v (ellAff b₀) = 0 →
        MvPolynomial.eval v pol = 0 := fun v hv => by
      have h0 := hvan u v hu hv
      rw [hPsplit, map_add, map_mul, map_sum] at h0
      have hinl : ∀ A, MvPolynomial.eval (Sum.elim u v) (inl A) = MvPolynomial.eval u A :=
        fun A => by simp [inl, MvPolynomial.eval_rename]
      have hinr : ∀ A, MvPolynomial.eval (Sum.elim u v) (inr A) = MvPolynomial.eval v A :=
        fun A => by simp [inr, MvPolynomial.eval_rename]
      rw [hinr (ellAff b₀), hv, mul_zero, zero_add] at h0
      simp only [pol, map_sum, map_mul, MvPolynomial.eval_C]
      rw [← h0, map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, hinl, hinr]
    have hπ0 : π pol = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (ellAff_dvd_of_vanish b₀ hpol_van))
    simp only [pol, map_sum] at hπ0
    let _ : Fintype B := hBfin.fintype
    have hrel : ∑ b : B, MvPolynomial.eval u (coeffB ⟨b.1, hBfin.mem_toFinset.mpr b.2⟩) •
        (b : MvPolynomial (Fin 2) ℂ ⧸ Ib) = 0 := by
      rw [← hπ0]
      refine Finset.sum_bij (fun (b : B) _ => ⟨b.1, hBfin.mem_toFinset.mpr b.2⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun (b₁ : B) _ (b₂ : B) _ h => Subtype.ext (congrArg (fun z : { x // x ∈ Bf } => z.1) h))
        (fun b _ => ⟨⟨b.1, hBfin.mem_toFinset.mp b.2⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ => ?_)
      have hsm : MvPolynomial.C (MvPolynomial.eval u
          (coeffB ⟨b.1, hBfin.mem_toFinset.mpr b.2⟩)) * liftB b =
          MvPolynomial.eval u (coeffB ⟨b.1, hBfin.mem_toFinset.mpr b.2⟩) • liftB b :=
        MvPolynomial.C_mul'
      rw [hsm, map_smul, hliftB]
    simpa using Fintype.linearIndependent_iff.mp hBli _ hrel
      ⟨b₀'.1, hBfin.mem_toFinset.mp b₀'.2⟩
  rw [hPsplit]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))) ?_
  refine Ideal.sum_mem _ fun b _ => ?_
  rcases hcoeff_dvd b with ⟨A, hA⟩
  rw [hA, map_mul, mul_comm (inl (ellAff a₀)), mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl)))

private def predIdx (i k : Fin 9) (hk : k ≠ i) : Fin 8 := idxPred i k hk

private lemma succAbove_predIdx (i k : Fin 9) (hk : k ≠ i) :
    i.succAbove (predIdx i k hk) = k := succAbove_idxPred i k hk

private lemma counterSurface_isSmoothProjVariety :
    IsSmoothProjVariety 8 2 counterSurface := by
  refine ⟨by omega, counterSurface_isClosed, counterSurface_isIrreducible, ?_⟩
  intro z hz i hzi
  let a₀ := segreFst i; let b₀ := segreSnd i
  have hi : segreIdx a₀ b₀ = i := segreIdx_eta i
  let uIdx (r : Fin 2) : Fin 8 :=
    predIdx i (segreIdx (a₀.succAbove r) b₀) (fun h =>
      a₀.succAbove_ne r (segreIdx_inj (h.trans hi.symm)).1)
  let vIdx (s : Fin 2) : Fin 8 :=
    predIdx i (segreIdx a₀ (b₀.succAbove s)) (fun h =>
      b₀.succAbove_ne s (segreIdx_inj (h.trans hi.symm)).2)
  let cIdx (r s : Fin 2) : Fin 8 :=
    predIdx i (segreIdx (a₀.succAbove r) (b₀.succAbove s)) (fun h =>
      a₀.succAbove_ne r (segreIdx_inj (h.trans hi.symm)).1)
  have hu_sa (r : Fin 2) : i.succAbove (uIdx r) = segreIdx (a₀.succAbove r) b₀ :=
    succAbove_predIdx _ _ _
  have hv_sa (s : Fin 2) : i.succAbove (vIdx s) = segreIdx a₀ (b₀.succAbove s) :=
    succAbove_predIdx _ _ _
  have hc_sa (r s : Fin 2) : i.succAbove (cIdx r s) = segreIdx (a₀.succAbove r) (b₀.succAbove s) :=
    succAbove_predIdx _ _ _
  let f : Fin (8 - 2) → MvPolynomial (Fin 8) ℂ := fun k =>
    match k with
    | ⟨0, _⟩ => MvPolynomial.X (cIdx 0 0) - MvPolynomial.X (uIdx 0) * MvPolynomial.X (vIdx 0)
    | ⟨1, _⟩ => MvPolynomial.X (cIdx 0 1) - MvPolynomial.X (uIdx 0) * MvPolynomial.X (vIdx 1)
    | ⟨2, _⟩ => MvPolynomial.X (cIdx 1 0) - MvPolynomial.X (uIdx 1) * MvPolynomial.X (vIdx 0)
    | ⟨3, _⟩ => MvPolynomial.X (cIdx 1 1) - MvPolynomial.X (uIdx 1) * MvPolynomial.X (vIdx 1)
    | ⟨4, _⟩ => MvPolynomial.rename uIdx (ellAff a₀)
    | ⟨5, _⟩ => MvPolynomial.rename vIdx (ellAff b₀)
  have hparam : ∀ y : Fin 8 → ℂ,
      y ∈ toAffine 8 i '' (counterSurface ∩ stdChart 8 i) ↔
        MvPolynomial.eval (y ∘ uIdx) (ellAff a₀) = 0 ∧
        MvPolynomial.eval (y ∘ vIdx) (ellAff b₀) = 0 ∧
        ∀ r s : Fin 2, y (cIdx r s) = y (uIdx r) * y (vIdx s) := by
    intro y; constructor
    · rintro ⟨w, ⟨⟨p, hp, q, hq, rfl⟩, hwi⟩, rfl⟩
      rw [← hi] at hwi
      have ⟨hpa, hqb⟩ := (segreMap_mem_stdChart p q a₀ b₀).mp hwi
      rcases segreMap_rep_scale p q with ⟨c, hc, hrep⟩
      have hpa' : p.rep a₀ ≠ 0 := hpa
      have hqb' : q.rep b₀ ≠ 0 := hqb
      have hu_eq : toAffine 8 i (segreMap p q) ∘ uIdx = toAffine 2 a₀ p := funext fun r => by
        dsimp only [Function.comp_apply, toAffine]
        rw [hu_sa, ← hi, hrep, hrep]; field_simp [hc, hpa', hqb']
      have hv_eq : toAffine 8 i (segreMap p q) ∘ vIdx = toAffine 2 b₀ q := funext fun s => by
        dsimp only [Function.comp_apply, toAffine]
        rw [hv_sa, ← hi, hrep, hrep]; field_simp [hc, hpa', hqb']
      refine ⟨?_, ?_, fun r s => ?_⟩
      · rw [hu_eq]; exact (mem_ellCurve_aff_iff a₀ _).mp ⟨p, ⟨hp, hpa⟩, rfl⟩
      · rw [hv_eq]; exact (mem_ellCurve_aff_iff b₀ _).mp ⟨q, ⟨hq, hqb⟩, rfl⟩
      · dsimp only [toAffine]
        rw [hc_sa, hu_sa, hv_sa, ← hi, hrep, hrep, hrep, hrep]
        field_simp [hc, hpa, hqb]
    · rintro ⟨hu0, hv0, hcross⟩
      rcases (mem_ellCurve_aff_iff a₀ _).mpr hu0 with ⟨p, ⟨hp, hpa⟩, hp_eq⟩
      rcases (mem_ellCurve_aff_iff b₀ _).mpr hv0 with ⟨q, ⟨hq, hqb⟩, hq_eq⟩
      have hwi : segreMap p q ∈ stdChart 8 i := by
        rw [← hi]; exact (segreMap_mem_stdChart p q a₀ b₀).mpr ⟨hpa, hqb⟩
      refine ⟨segreMap p q, ⟨⟨p, hp, q, hq, rfl⟩, hwi⟩, funext fun j => ?_⟩
      rcases segreMap_rep_scale p q with ⟨c, hc, hrep⟩
      let k := i.succAbove j
      have hki : k ≠ i := i.succAbove_ne j
      have hj_pred : predIdx i k hki = j := idxPred_succAbove i j
      let a := segreFst k; let b := segreSnd k
      have hk : segreIdx a b = k := segreIdx_eta k
      by_cases ha : a = a₀
      · have hb : b ≠ b₀ := fun hb => hki (by rw [← hk, ha, hb, hi])
        let s : Fin 2 := idxPred b₀ b hb
        have hbs : b₀.succAbove s = b := succAbove_idxPred _ b hb
        have hjeq : j = vIdx s := by
          rw [← hj_pred]; dsimp only [vIdx, predIdx]; congr 2; rw [hbs, ← ha, hk]
        rw [hjeq]
        have hs := congrFun hq_eq s
        dsimp only [Function.comp_apply, toAffine] at hs ⊢
        have hpa' : p.rep a₀ ≠ 0 := hpa; have hqb' : q.rep b₀ ≠ 0 := hqb
        rw [hv_sa, ← hi, hrep, hrep, ← hs]; field_simp [hc, hpa', hqb']
      · let r : Fin 2 := idxPred a₀ a ha
        have har : a₀.succAbove r = a := succAbove_idxPred _ a ha
        by_cases hb : b = b₀
        · have hjeq : j = uIdx r := by
            rw [← hj_pred]; dsimp only [uIdx, predIdx]; congr 2; rw [har, ← hb, hk]
          rw [hjeq]
          have hr := congrFun hp_eq r
          dsimp only [Function.comp_apply, toAffine] at hr ⊢
          have hpa' : p.rep a₀ ≠ 0 := hpa; have hqb' : q.rep b₀ ≠ 0 := hqb
          rw [hu_sa, ← hi, hrep, hrep, ← hr]; field_simp [hc, hpa', hqb']
        · let s : Fin 2 := idxPred b₀ b hb
          have hbs : b₀.succAbove s = b := succAbove_idxPred _ b hb
          have hjeq : j = cIdx r s := by
            rw [← hj_pred]; dsimp only [cIdx, predIdx]; congr 2; rw [har, hbs, hk]
          rw [hjeq, hcross r s]
          have hr : y (uIdx r) = toAffine 2 a₀ p r := (congrFun hp_eq r).symm
          have hs : y (vIdx s) = toAffine 2 b₀ q s := (congrFun hq_eq s).symm
          rw [hr, hs]; dsimp only [toAffine]
          have hpa' : p.rep a₀ ≠ 0 := hpa; have hqb' : q.rep b₀ ≠ 0 := hqb
          rw [hc_sa, ← hi, hrep, hrep]; field_simp [hc, hpa', hqb']
  have hdisj_uv : ∀ r s, uIdx r ≠ vIdx s := fun r s h =>
    a₀.succAbove_ne r
      (segreIdx_inj ((hu_sa r).symm.trans ((congrArg i.succAbove h).trans (hv_sa s)))).1
  have hdisj_uc : ∀ r r' s', uIdx r ≠ cIdx r' s' := fun r r' s' h =>
    (b₀.succAbove_ne s')
      (segreIdx_inj ((hu_sa r).symm.trans ((congrArg i.succAbove h).trans (hc_sa r' s')))).2.symm
  have hdisj_vc : ∀ s r' s', vIdx s ≠ cIdx r' s' := fun s r' s' h =>
    (a₀.succAbove_ne r')
      (segreIdx_inj ((hv_sa s).symm.trans ((congrArg i.succAbove h).trans (hc_sa r' s')))).1.symm
  have hu_inj : Function.Injective uIdx := fun r₁ r₂ h =>
    a₀.succAbove_right_injective
      (segreIdx_inj ((hu_sa r₁).symm.trans ((congrArg i.succAbove h).trans (hu_sa r₂)))).1
  have hv_inj : Function.Injective vIdx := fun s₁ s₂ h =>
    b₀.succAbove_right_injective
      (segreIdx_inj ((hv_sa s₁).symm.trans ((congrArg i.succAbove h).trans (hv_sa s₂)))).2
  have hc_inj : ∀ r₁ s₁ r₂ s₂, cIdx r₁ s₁ = cIdx r₂ s₂ → r₁ = r₂ ∧ s₁ = s₂ :=
    fun r₁ s₁ r₂ s₂ h =>
      let ⟨h1, h2⟩ :=
        segreIdx_inj ((hc_sa r₁ s₁).symm.trans ((congrArg i.succAbove h).trans (hc_sa r₂ s₂)))
      ⟨a₀.succAbove_right_injective h1, b₀.succAbove_right_injective h2⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k y hy
    rcases (hparam y).mp hy with ⟨hu0, hv0, hcr⟩
    fin_cases k
    · simp [f, hcr 0 0]
    · simp [f, hcr 0 1]
    · simp [f, hcr 1 0]
    · simp [f, hcr 1 1]
    · simpa [f, MvPolynomial.eval_rename] using hu0
    · simpa [f, MvPolynomial.eval_rename] using hv0
  · intro P hP
    refine ⟨1, by simp, ?_⟩
    rw [one_mul]
    let J := Ideal.span (Set.range f)
    have hc_mod : ∀ r s : Fin 2,
        MvPolynomial.X (cIdx r s) - MvPolynomial.X (uIdx r) * MvPolynomial.X (vIdx s) ∈ J := by
      intro r s; fin_cases r <;> fin_cases s
      · exact Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩
      · exact Ideal.subset_span ⟨⟨1, by omega⟩, rfl⟩
      · exact Ideal.subset_span ⟨⟨2, by omega⟩, rfl⟩
      · exact Ideal.subset_span ⟨⟨3, by omega⟩, rfl⟩
    let redVar : Fin 8 → MvPolynomial (Fin 2 ⊕ Fin 2) ℂ := fun j =>
      if ha : segreFst (i.succAbove j) = a₀ then
        MvPolynomial.X (Sum.inr (idxPred b₀ (segreSnd (i.succAbove j))
          (fun hb => i.succAbove_ne j (by rw [← segreIdx_eta (i.succAbove j), ha, hb, hi]))))
      else if hb : segreSnd (i.succAbove j) = b₀ then
        MvPolynomial.X (Sum.inl (idxPred a₀ (segreFst (i.succAbove j)) ha))
      else
        MvPolynomial.X (Sum.inl (idxPred a₀ (segreFst (i.succAbove j)) ha)) *
          MvPolynomial.X (Sum.inr (idxPred b₀ (segreSnd (i.succAbove j)) hb))
    let back : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →+* MvPolynomial (Fin 8) ℂ :=
      (MvPolynomial.rename (Sum.elim uIdx vIdx)).toRingHom
    let red : MvPolynomial (Fin 8) ℂ →+* MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      MvPolynomial.eval₂Hom MvPolynomial.C redVar
    have hvar_diff : ∀ j : Fin 8, MvPolynomial.X j - back (redVar j) ∈ J := fun j => by
      let k := i.succAbove j
      have hki : k ≠ i := i.succAbove_ne j
      have hjp : predIdx i k hki = j := idxPred_succAbove i j
      let a := segreFst k; let b := segreSnd k
      have hk : segreIdx a b = k := segreIdx_eta k
      dsimp only [redVar]
      by_cases ha : a = a₀
      · rw [dif_pos ha]
        have hb : b ≠ b₀ := fun hb => hki (by rw [← hk, ha, hb, hi])
        have hjeq : j = vIdx (idxPred b₀ b hb) := by
          rw [← hjp]; dsimp only [vIdx, predIdx]; congr 2
          rw [succAbove_idxPred _ b hb, ← ha, hk]
        have hbk : back (MvPolynomial.X (Sum.inr (idxPred b₀ b hb))) =
            MvPolynomial.X (vIdx (idxPred b₀ b hb)) :=
          MvPolynomial.rename_X (Sum.elim uIdx vIdx) (Sum.inr (idxPred b₀ b hb))
        rw [hbk, ← hjeq, sub_self]; exact J.zero_mem
      · rw [dif_neg ha]
        by_cases hb : b = b₀
        · rw [dif_pos hb]
          have hjeq : j = uIdx (idxPred a₀ a ha) := by
            rw [← hjp]; dsimp only [uIdx, predIdx]; congr 2
            rw [succAbove_idxPred _ a ha, ← hb, hk]
          have hbk : back (MvPolynomial.X (Sum.inl (idxPred a₀ a ha))) =
              MvPolynomial.X (uIdx (idxPred a₀ a ha)) :=
            MvPolynomial.rename_X (Sum.elim uIdx vIdx) (Sum.inl (idxPred a₀ a ha))
          rw [hbk, ← hjeq, sub_self]; exact J.zero_mem
        · rw [dif_neg hb]
          have hjeq : j = cIdx (idxPred a₀ a ha) (idxPred b₀ b hb) := by
            rw [← hjp]; dsimp only [cIdx, predIdx]; congr 2
            rw [succAbove_idxPred _ a ha, succAbove_idxPred _ b hb, hk]
          rw [map_mul]
          have hbk1 : back (MvPolynomial.X (Sum.inl (idxPred a₀ a ha))) =
              MvPolynomial.X (uIdx (idxPred a₀ a ha)) :=
            MvPolynomial.rename_X (Sum.elim uIdx vIdx) (Sum.inl (idxPred a₀ a ha))
          have hbk2 : back (MvPolynomial.X (Sum.inr (idxPred b₀ b hb))) =
              MvPolynomial.X (vIdx (idxPred b₀ b hb)) :=
            MvPolynomial.rename_X (Sum.elim uIdx vIdx) (Sum.inr (idxPred b₀ b hb))
          rw [hbk1, hbk2]
          have hm := hc_mod (idxPred a₀ a ha) (idxPred b₀ b hb)
          rwa [← hjeq] at hm
    have hP_diff : ∀ Q : MvPolynomial (Fin 8) ℂ, Q - back (red Q) ∈ J := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C c => simp [red, back]
      | add P₁ P₂ i1 i2 =>
        rw [map_add, map_add, show P₁ + P₂ - (back (red P₁) + back (red P₂)) =
          (P₁ - back (red P₁)) + (P₂ - back (red P₂)) by ring]
        exact J.add_mem i1 i2
      | mul_X Q j ih =>
        have hsplit : Q * MvPolynomial.X j - back (red (Q * MvPolynomial.X j)) =
            (Q - back (red Q)) * MvPolynomial.X j +
            back (red Q) * (MvPolynomial.X j - back (redVar j)) := by
          simp only [map_mul, red, MvPolynomial.eval₂Hom_X']; ring
        rw [hsplit]
        exact J.add_mem (J.mul_mem_right _ ih) (J.mul_mem_left _ (hvar_diff j))
    have hred_van : ∀ u v : Fin 2 → ℂ,
        MvPolynomial.eval u (ellAff a₀) = 0 → MvPolynomial.eval v (ellAff b₀) = 0 →
        MvPolynomial.eval (Sum.elim u v) (red P) = 0 := fun u v hu0 hv0 => by
      let y : Fin 8 → ℂ := fun j => MvPolynomial.eval (Sum.elim u v) (redVar j)
      have hyu : y ∘ uIdx = u := funext fun r => by
        have h1 : segreFst (i.succAbove (uIdx r)) = a₀.succAbove r := by rw [hu_sa, segreFst_idx]
        have h2 : segreSnd (i.succAbove (uIdx r)) = b₀ := by rw [hu_sa, segreSnd_idx]
        have hna : segreFst (i.succAbove (uIdx r)) ≠ a₀ := h1 ▸ a₀.succAbove_ne r
        dsimp only [Function.comp_apply, y, redVar]
        rw [dif_neg hna, dif_pos h2, MvPolynomial.eval_X, Sum.elim_inl]
        have hidx : idxPred a₀ (segreFst (i.succAbove (uIdx r))) hna = r := by
          revert hna; rw [h1]; intro _; exact idxPred_succAbove a₀ r
        rw [hidx]
      have hyv : y ∘ vIdx = v := funext fun s => by
        have h1 : segreFst (i.succAbove (vIdx s)) = a₀ := by rw [hv_sa, segreFst_idx]
        have h2 : segreSnd (i.succAbove (vIdx s)) = b₀.succAbove s := by rw [hv_sa, segreSnd_idx]
        dsimp only [Function.comp_apply, y, redVar]
        rw [dif_pos h1, MvPolynomial.eval_X, Sum.elim_inr]
        have hidx : ∀ hp, idxPred b₀ (segreSnd (i.succAbove (vIdx s))) hp = s := by
          rw [h2]; intro _; exact idxPred_succAbove b₀ s
        rw [hidx]
      have hyc : ∀ r s, y (cIdx r s) = y (uIdx r) * y (vIdx s) := fun r s => by
        change y (cIdx r s) = (y ∘ uIdx) r * (y ∘ vIdx) s
        rw [hyu, hyv]
        have h1 : segreFst (i.succAbove (cIdx r s)) = a₀.succAbove r := by rw [hc_sa, segreFst_idx]
        have h2 : segreSnd (i.succAbove (cIdx r s)) = b₀.succAbove s := by rw [hc_sa, segreSnd_idx]
        have hna : segreFst (i.succAbove (cIdx r s)) ≠ a₀ := h1 ▸ a₀.succAbove_ne r
        have hnb : segreSnd (i.succAbove (cIdx r s)) ≠ b₀ := h2 ▸ b₀.succAbove_ne s
        dsimp only [y, redVar]
        rw [dif_neg hna, dif_neg hnb, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
          Sum.elim_inl, Sum.elim_inr]
        have hi1 : ∀ hp, idxPred a₀ (segreFst (i.succAbove (cIdx r s))) hp = r := by
          rw [h1]; intro _; exact idxPred_succAbove a₀ r
        have hi2 : ∀ hp, idxPred b₀ (segreSnd (i.succAbove (cIdx r s))) hp = s := by
          rw [h2]; intro _; exact idxPred_succAbove b₀ s
        rw [hi1, hi2]
      have hyP : MvPolynomial.eval y P = 0 :=
        hP y ((hparam y).mpr ⟨hyu.symm ▸ hu0, hyv.symm ▸ hv0, hyc⟩)
      have hrev : ∀ Q : MvPolynomial (Fin 8) ℂ,
          MvPolynomial.eval (Sum.elim u v) (red Q) = MvPolynomial.eval y Q := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C c => simp [red]
        | add Q₁ Q₂ i1 i2 => simp [map_add, i1, i2]
        | mul_X Q j ih => rw [map_mul, map_mul, ih]; simp [red, y]
      exact (hrev P).trans hyP
    have hback_mem : back (red P) ∈ J :=
      Submodule.span_induction
        (by
          rintro _ (rfl | rfl)
          · have he : back (MvPolynomial.rename Sum.inl (ellAff a₀)) = f ⟨4, by omega⟩ := by
              change MvPolynomial.rename (Sum.elim uIdx vIdx)
                (MvPolynomial.rename Sum.inl (ellAff a₀)) = MvPolynomial.rename uIdx (ellAff a₀)
              rw [MvPolynomial.rename_rename]; rfl
            exact he ▸ Ideal.subset_span ⟨⟨4, by omega⟩, rfl⟩
          · have he : back (MvPolynomial.rename Sum.inr (ellAff b₀)) = f ⟨5, by omega⟩ := by
              change MvPolynomial.rename (Sum.elim uIdx vIdx)
                (MvPolynomial.rename Sum.inr (ellAff b₀)) = MvPolynomial.rename vIdx (ellAff b₀)
              rw [MvPolynomial.rename_rename]; rfl
            exact he ▸ Ideal.subset_span ⟨⟨5, by omega⟩, rfl⟩)
        (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact J.add_mem h1 h2)
        (fun a _ _ h1 => by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ h1)
        (product_ideal_span a₀ b₀ (red P) hred_van)
    rw [show P = (P - back (red P)) + back (red P) by ring]
    exact J.add_mem (hP_diff P) hback_mem
  · refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    let x := toAffine 8 i z
    rcases (hparam x).mp ⟨z, ⟨hz, hzi⟩, rfl⟩ with ⟨hxu, hxv, _⟩
    have hpderiv_out : ∀ (g : Fin 2 → Fin 8) (Q : MvPolynomial (Fin 2) ℂ) (j : Fin 8),
        (∀ t : Fin 2, g t ≠ j) → MvPolynomial.pderiv j (MvPolynomial.rename g Q) = 0 := by
      intro g Q j hj
      induction Q using MvPolynomial.induction_on with
      | C _ => simp
      | add _ _ i1 i2 => simp [map_add, i1, i2]
      | mul_X Q t it =>
        simp [map_mul, Derivation.leibniz, it, MvPolynomial.pderiv_X, (hj t).symm]
    have hpderiv_in : ∀ (g : Fin 2 → Fin 8), Function.Injective g →
        ∀ (Q : MvPolynomial (Fin 2) ℂ) (t : Fin 2),
        MvPolynomial.pderiv (g t) (MvPolynomial.rename g Q) =
          MvPolynomial.rename g (MvPolynomial.pderiv t Q) := by
      intro g hg Q t
      induction Q using MvPolynomial.induction_on with
      | C _ => simp
      | add _ _ i1 i2 => simp [map_add, i1, i2]
      | mul_X Q t' it =>
        simp only [map_mul, Derivation.leibniz, it, MvPolynomial.rename_X, MvPolynomial.pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add]
        by_cases htt : t' = t
        · subst htt; simp
        · have hne : g t' ≠ g t := fun h => htt (hg h)
          simp [htt, hne]
    have hpd_cross : ∀ (r₀ s₀ r s : Fin 2),
        MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s)
          (MvPolynomial.X (cIdx r₀ s₀) - MvPolynomial.X (uIdx r₀) * MvPolynomial.X (vIdx s₀))) =
          if r₀ = r ∧ s₀ = s then 1 else 0 := fun r₀ s₀ r s => by
      simp only [map_sub, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        if_neg (hdisj_uc r₀ r s), if_neg (hdisj_vc s₀ r s), smul_eq_mul,
        mul_zero, add_zero, sub_zero]
      by_cases hrs : r₀ = r ∧ s₀ = s
      · rcases hrs with ⟨rfl, rfl⟩; simp
      · have hne : cIdx r₀ s₀ ≠ cIdx r s := fun h =>
          hrs ⟨(hc_inj r₀ s₀ r s h).1, (hc_inj r₀ s₀ r s h).2⟩
        simp [hrs, hne]
    have hkill : ∀ (r s : Fin 2),
        c 0 * (if (0 : Fin 2) = r ∧ (0 : Fin 2) = s then 1 else 0) +
        c 1 * (if (0 : Fin 2) = r ∧ (1 : Fin 2) = s then 1 else 0) +
        c 2 * (if (1 : Fin 2) = r ∧ (0 : Fin 2) = s then 1 else 0) +
        c 3 * (if (1 : Fin 2) = r ∧ (1 : Fin 2) = s then 1 else 0) = 0 := fun r s => by
      have hj := congrFun hc (cIdx r s)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [show (∑ k : Fin 6, c k * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f k))) =
        c 0 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 0)) +
        c 1 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 1)) +
        c 2 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 2)) +
        c 3 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 3)) +
        c 4 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 4)) +
        c 5 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 5)) from
        Fin.sum_univ_six _] at hj
      have h4 : MvPolynomial.pderiv (cIdx r s) (f 4) = 0 :=
        hpderiv_out uIdx _ _ (fun t => hdisj_uc t r s)
      have h5 : MvPolynomial.pderiv (cIdx r s) (f 5) = 0 :=
        hpderiv_out vIdx _ _ (fun t => hdisj_vc t r s)
      rw [h4, h5, map_zero, mul_zero, mul_zero, add_zero, add_zero] at hj
      change c 0 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 0)) +
        c 1 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 1)) +
        c 2 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 2)) +
        c 3 * MvPolynomial.eval x (MvPolynomial.pderiv (cIdx r s) (f 3)) = 0 at hj
      have hf0 : f 0 =
          MvPolynomial.X (cIdx 0 0) - MvPolynomial.X (uIdx 0) * MvPolynomial.X (vIdx 0) := rfl
      have hf1 : f 1 =
          MvPolynomial.X (cIdx 0 1) - MvPolynomial.X (uIdx 0) * MvPolynomial.X (vIdx 1) := rfl
      have hf2 : f 2 =
          MvPolynomial.X (cIdx 1 0) - MvPolynomial.X (uIdx 1) * MvPolynomial.X (vIdx 0) := rfl
      have hf3 : f 3 =
          MvPolynomial.X (cIdx 1 1) - MvPolynomial.X (uIdx 1) * MvPolynomial.X (vIdx 1) := rfl
      rw [hf0, hf1, hf2, hf3, hpd_cross, hpd_cross, hpd_cross, hpd_cross] at hj
      exact hj
    have hc0 : c 0 = 0 := by simpa using hkill 0 0
    have hc1 : c 1 = 0 := by simpa using hkill 0 1
    have hc2 : c 2 = 0 := by simpa using hkill 1 0
    have hc3 : c 3 = 0 := by simpa using hkill 1 1
    have hc4 : c 4 = 0 := by
      by_contra hne
      apply ellAff_grad_ne_zero a₀ hxu
      funext r
      have hj := congrFun hc (uIdx r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [show (∑ k : Fin 6, c k * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f k))) =
        c 0 * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f 0)) +
        c 1 * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f 1)) +
        c 2 * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f 2)) +
        c 3 * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f 3)) +
        c 4 * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f 4)) +
        c 5 * MvPolynomial.eval x (MvPolynomial.pderiv (uIdx r) (f 5)) from
        Fin.sum_univ_six _] at hj
      simp only [hc0, hc1, hc2, hc3, zero_mul, zero_add] at hj
      change c 4 * MvPolynomial.eval x
          (MvPolynomial.pderiv (uIdx r) (MvPolynomial.rename uIdx (ellAff a₀))) +
        c 5 * MvPolynomial.eval x
          (MvPolynomial.pderiv (uIdx r) (MvPolynomial.rename vIdx (ellAff b₀))) = 0 at hj
      rw [hpderiv_out vIdx _ _ (fun s => (hdisj_uv r s).symm),
        hpderiv_in uIdx hu_inj _ r, map_zero, mul_zero, add_zero, MvPolynomial.eval_rename] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    have hc5 : c 5 = 0 := by
      by_contra hne
      apply ellAff_grad_ne_zero b₀ hxv
      funext s
      have hj := congrFun hc (vIdx s)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [show (∑ k : Fin 6, c k * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f k))) =
        c 0 * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f 0)) +
        c 1 * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f 1)) +
        c 2 * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f 2)) +
        c 3 * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f 3)) +
        c 4 * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f 4)) +
        c 5 * MvPolynomial.eval x (MvPolynomial.pderiv (vIdx s) (f 5)) from
        Fin.sum_univ_six _] at hj
      simp only [hc0, hc1, hc2, hc3, hc4, zero_mul, zero_add] at hj
      change c 5 * MvPolynomial.eval x
        (MvPolynomial.pderiv (vIdx s) (MvPolynomial.rename vIdx (ellAff b₀))) = 0 at hj
      rw [hpderiv_in vIdx hv_inj _ s, MvPolynomial.eval_rename] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    intro k; fin_cases k <;> assumption

private noncomputable def csFst (q : counterSurface) : ProjSpace 2 := Classical.choose q.2
private noncomputable def csSnd (q : counterSurface) : ProjSpace 2 :=
  Classical.choose (Classical.choose_spec q.2).2

private lemma csFst_mem (q : counterSurface) : csFst q ∈ ellCurve := (Classical.choose_spec q.2).1
private lemma csSnd_mem (q : counterSurface) : csSnd q ∈ ellCurve :=
  (Classical.choose_spec (Classical.choose_spec q.2).2).1
private lemma cs_segre (q : counterSurface) : segreMap (csFst q) (csSnd q) = q.1 :=
  (Classical.choose_spec (Classical.choose_spec q.2).2).2

private noncomputable abbrev CS : CVarietySpace := varietySpace 8 counterSurface

private lemma factorPt_mem (side : Fin 2) (r : counterSurface) :
    (if side = 0 then csFst r else csSnd r) ∈ ellCurve := by
  by_cases h : side = 0
  · rw [if_pos h]; exact csFst_mem r
  · rw [if_neg h]; exact csSnd_mem r

private def factorOpen (side : Fin 2) (a : Fin 3) : Set counterSurface :=
  { q | (if side = 0 then csFst q else csSnd q) ∈ stdChart 2 a }

private lemma factorOpen_isOpen (side : Fin 2) (a : Fin 3) :
    CS.topo.IsOpen (factorOpen side a) := by
  have heq : factorOpen side a = ⋃₀ ((fun t : Fin 3 =>
      (Subtype.val ⁻¹' stdChart 8
        (if side = 0 then segreIdx a t else segreIdx t a) : Set counterSurface)) '' univ) := by
    ext q; simp only [factorOpen, mem_sUnion, mem_image, mem_univ, true_and]
    fin_cases side
    · simp only [Fin.zero_eta, Fin.isValue, if_true]
      refine ⟨fun ha => ?_, fun ⟨_, ⟨b, rfl⟩, h⟩ => ?_⟩
      · have ⟨b, hb⟩ : ∃ b, (csSnd q).rep b ≠ 0 := by
          by_contra h; exact Projectivization.rep_nonzero (csSnd q)
            (funext fun b => Classical.not_not.mp (not_exists.mp h b))
        have hq8 : q.1 ∈ stdChart 8 (segreIdx a b) :=
          cs_segre q ▸ (segreMap_mem_stdChart _ _ a b).mpr ⟨ha, hb⟩
        exact ⟨_, ⟨b, rfl⟩, hq8⟩
      · have hq8 : q.1 ∈ stdChart 8 (segreIdx a b) := h
        rw [← cs_segre q] at hq8
        exact ((segreMap_mem_stdChart _ _ a b).mp hq8).1
    · have h10 : (1 : Fin 2) ≠ 0 := by omega
      simp only [Fin.mk_one, Fin.isValue, if_neg h10]
      refine ⟨fun hb => ?_, fun ⟨_, ⟨a', rfl⟩, h⟩ => ?_⟩
      · have ⟨a', ha'⟩ : ∃ a', (csFst q).rep a' ≠ 0 := by
          by_contra h; exact Projectivization.rep_nonzero (csFst q)
            (funext fun a' => Classical.not_not.mp (not_exists.mp h a'))
        have hq8 : q.1 ∈ stdChart 8 (segreIdx a' a) :=
          cs_segre q ▸ (segreMap_mem_stdChart _ _ a' a).mpr ⟨ha', hb⟩
        exact ⟨_, ⟨a', rfl⟩, hq8⟩
      · have hq8 : q.1 ∈ stdChart 8 (segreIdx a' a) := h
        rw [← cs_segre q] at hq8
        exact ((segreMap_mem_stdChart _ _ a' a).mp hq8).2
  rw [heq]; refine CS.topo.isOpen_sUnion _ ?_
  rintro _ ⟨_, _, rfl⟩
  exact @isOpen_induced _ _ (projZariski 8) Subtype.val _ (stdChart_isOpen 8 _)

private noncomputable def factorCoord (side : Fin 2) (num den : Fin 3)
    (q : counterSurface) : ℂ :=
  (if side = 0 then csFst q else csSnd q).rep num /
    (if side = 0 then csFst q else csSnd q).rep den

private lemma factorCoord_isReg (side : Fin 2) (num den : Fin 3) :
    CS.isReg (factorOpen side den) (factorCoord side num den) := by
  intro q hq
  fin_cases side
  · have ⟨b, hb⟩ : ∃ b, (csSnd q).rep b ≠ 0 := by
      by_contra h; exact Projectivization.rep_nonzero (csSnd q)
        (funext fun b => Classical.not_not.mp (not_exists.mp h b))
    have hq0 : csFst q ∈ stdChart 2 den := hq
    refine ⟨1, MvPolynomial.X (segreIdx num b), MvPolynomial.X (segreIdx den b),
      MvPolynomial.isHomogeneous_X ℂ _, MvPolynomial.isHomogeneous_X ℂ _,
      stdChart 8 (segreIdx den b), stdChart_isOpen 8 _,
      cs_segre q ▸ (segreMap_mem_stdChart _ _ den b).mpr ⟨hq0, hb⟩,
      fun r _ hri => ⟨by rw [MvPolynomial.eval_X]; exact hri, ?_⟩⟩
    have ⟨hrd, hrb⟩ := (segreMap_mem_stdChart _ _ den b).mp ((cs_segre r).symm ▸ hri)
    have hrd' : (csFst r).rep den ≠ 0 := hrd
    have hrb' : (csSnd r).rep b ≠ 0 := hrb
    rcases segreMap_rep_scale (csFst r) (csSnd r) with ⟨c, hc, hrep⟩
    rw [MvPolynomial.eval_X, MvPolynomial.eval_X]
    change (csFst r).rep num / (csFst r).rep den =
      r.1.rep (segreIdx num b) / r.1.rep (segreIdx den b)
    rw [← cs_segre r, hrep, hrep]; field_simp [hc, hrd', hrb']
  · have ⟨a, ha⟩ : ∃ a, (csFst q).rep a ≠ 0 := by
      by_contra h; exact Projectivization.rep_nonzero (csFst q)
        (funext fun a => Classical.not_not.mp (not_exists.mp h a))
    have hq1 : csSnd q ∈ stdChart 2 den := hq
    refine ⟨1, MvPolynomial.X (segreIdx a num), MvPolynomial.X (segreIdx a den),
      MvPolynomial.isHomogeneous_X ℂ _, MvPolynomial.isHomogeneous_X ℂ _,
      stdChart 8 (segreIdx a den), stdChart_isOpen 8 _,
      cs_segre q ▸ (segreMap_mem_stdChart _ _ a den).mpr ⟨ha, hq1⟩,
      fun r _ hri => ⟨by rw [MvPolynomial.eval_X]; exact hri, ?_⟩⟩
    have ⟨hra, hrd⟩ := (segreMap_mem_stdChart _ _ a den).mp ((cs_segre r).symm ▸ hri)
    have hra' : (csFst r).rep a ≠ 0 := hra
    have hrd' : (csSnd r).rep den ≠ 0 := hrd
    rcases segreMap_rep_scale (csFst r) (csSnd r) with ⟨c, hc, hrep⟩
    rw [MvPolynomial.eval_X, MvPolynomial.eval_X]
    change (csSnd r).rep num / (csSnd r).rep den =
      r.1.rep (segreIdx a num) / r.1.rep (segreIdx a den)
    rw [← cs_segre r, hrep, hrep]; field_simp [hc, hra', hrd']

private lemma csReg_inv {O : Set counterSurface}
    {g : counterSurface → ℂ} (hg : CS.isReg O g) (hnz : ∀ r ∈ O, g r ≠ 0) :
    CS.isReg O (fun r => (g r)⁻¹) := fun r hr => by
  rcases hg r hr with ⟨d, P, Q, hP, hQ, W, hW, hrW, he⟩
  have hrP : ¬ vanishesAt P r.1 := fun h0 => hnz r hr (by
    rw [(he r hr hrW).2, show MvPolynomial.eval r.1.rep P = 0 from h0, zero_div])
  refine ⟨d, Q, P, hQ, hP, W ∩ { z | ¬ vanishesAt P z },
    (projZariski 8).isOpen_inter _ _ hW (projBasicOpen_isOpen hP), ⟨hrW, hrP⟩,
    fun r' hr' hrW' => ⟨hrW'.2, ?_⟩⟩
  change (g r')⁻¹ = _
  rw [(he r' hr' hrW'.1).2, inv_div]

private lemma csStalk_exists_inv {q : counterSurface} {x : regStalk CS q}
    (hx : evalStalk CS q x ≠ 0) : ∃ y : regStalk CS q, y * x = 1 := by
  rcases x with ⟨_, W, hW, hqW, f, hf, rfl⟩
  have hfq : f q ≠ 0 := hx
  let W' : Set counterSurface := { r ∈ W | f r ≠ 0 }
  have hW' : CS.topo.IsOpen W' := projReg_nonvanish_open hW hf
  have hinv_r : CS.isReg W' (fun r => (f r)⁻¹) :=
    csReg_inv (CS.isReg_mono W W' f (fun _ h => h.1) hf) (fun _ h => h.2)
  refine ⟨mkStalk CS hW' ⟨hqW, hfq⟩ (fun r => (f r)⁻¹) hinv_r, ?_⟩
  exact mkStalk_eq_of_eqOn CS (CS.topo.isOpen_inter W' W hW' hW) CS.topo.isOpen_univ hW'
    ⟨⟨hqW, hfq⟩, hqW⟩ trivial ⟨hqW, hfq⟩
    (CS.isReg_mul _ _ _ (CS.isReg_mono W' _ _ inter_subset_left hinv_r)
      (CS.isReg_mono W _ f inter_subset_right hf))
    (CS.isReg_const _ 1) (fun r hr => inv_mul_cancel₀ hr.2)

private noncomputable def csStalkInv {q : counterSurface} {x : regStalk CS q}
    (hx : evalStalk CS q x ≠ 0) : regStalk CS q := Classical.choose (csStalk_exists_inv hx)

private lemma csStalkInv_mul {q : counterSurface} {x : regStalk CS q}
    (hx : evalStalk CS q x ≠ 0) : csStalkInv hx * x = 1 :=
  Classical.choose_spec (csStalk_exists_inv hx)

private lemma mkStalk_res {U V : Set counterSurface}
    (hU : CS.topo.IsOpen U) (hV : CS.topo.IsOpen V) (hsub : V ⊆ U)
    {q : counterSurface} (hq : q ∈ V) (f : counterSurface → ℂ) (hf : CS.isReg U f) :
    mkStalk CS hV hq f (CS.isReg_mono U V f hsub hf) = mkStalk CS hU (hsub hq) f hf :=
  mkStalk_eq_of_eqOn CS hV hU hV hq (hsub hq) hq
    (CS.isReg_mono U V f hsub hf) hf (fun _ _ => rfl)

private lemma mkStalk_mul_eq {W : Set counterSurface} (hW : CS.topo.IsOpen W)
    {q : counterSurface} (hq : q ∈ W) {f g : counterSurface → ℂ}
    (hf : CS.isReg W f) (hg : CS.isReg W g) :
    mkStalk CS hW hq (f * g) (CS.isReg_mul W f g hf hg) =
      mkStalk CS hW hq f hf * mkStalk CS hW hq g hg := rfl

private noncomputable def rScale {Y : Set (ProjSpace 8)}
    (q : counterSurface) (x : regStalk CS q)
    (d : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    InfStalk CS (subvarietySet counterSurface Y) 2 q :=
  Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q) ^ 2) x * d

private lemma rScale_add_left {Y : Set (ProjSpace 8)}
    (q : counterSurface) (x₁ x₂ : regStalk CS q)
    (d : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    rScale q (x₁ + x₂) d = rScale q x₁ d + rScale q x₂ d := by
  dsimp only [rScale]; rw [map_add, add_mul]

private lemma rScale_add_right {Y : Set (ProjSpace 8)}
    (q : counterSurface) (x : regStalk CS q)
    (d₁ d₂ : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    rScale q x (d₁ + d₂) = rScale q x d₁ + rScale q x d₂ := mul_add _ _ _

private lemma rScale_mul {Y : Set (ProjSpace 8)}
    (q : counterSurface) (x₁ x₂ : regStalk CS q)
    (d : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    rScale q (x₁ * x₂) d = rScale q x₁ (rScale q x₂ d) := by
  dsimp only [rScale]; rw [map_mul, mul_assoc]

private lemma rScale_one {Y : Set (ProjSpace 8)}
    (q : counterSurface) (d : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    rScale q 1 d = d := by
  dsimp only [rScale]; rw [map_one, one_mul]

private lemma rScale_zero {Y : Set (ProjSpace 8)}
    (q : counterSurface) (d : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    rScale q 0 d = 0 := by
  dsimp only [rScale]; rw [map_zero, zero_mul]

private lemma rScale_neg {Y : Set (ProjSpace 8)}
    (q : counterSurface) (x : regStalk CS q)
    (d : InfStalk CS (subvarietySet counterSurface Y) 2 q) :
    rScale q (-x) d = -rScale q x d := by
  dsimp only [rScale]; rw [map_neg, neg_mul]

private lemma rScale_vanish {Y : Set (ProjSpace 8)}
    {W : Set counterSurface} (hW : CS.topo.IsOpen W) {f : counterSurface → ℂ} (hf : CS.isReg W f)
    (hvan : ∀ r ∈ W ∩ subvarietySet counterSurface Y, f r = 0)
    {q : counterSurface} (hqW : q ∈ W)
    {d : InfStalk CS (subvarietySet counterSurface Y) 2 q}
    (hd : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1)) d = 0) :
    rScale q (mkStalk CS hW hqW f hf) d = 0 := by
  have hf1 : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1))
      (Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q) ^ 2)
        (mkStalk CS hW hqW f hf)) = 0 := by
    change Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q) ^ 1)
      (mkStalk CS hW hqW f hf) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact ⟨W, hW, hqW, f, hf, hvan, rfl⟩
  exact stalk_ker_mul_zero CS (subvarietySet counterSurface Y) q hf1 hd

private lemma deriv_at_mul {Y : Set (ProjSpace 8)}
    (δ : ConormalDerivation CS (subvarietySet counterSurface Y))
    {W : Set counterSurface} (hW : CS.topo.IsOpen W)
    {f g : counterSurface → ℂ} (hf : CS.isReg W f) (hg : CS.isReg W g)
    (q : (Subtype.val ⁻¹' W : Set (subvarietySet counterSurface Y))) :
    (δ.app W hW (f * g) (CS.isReg_mul W f g hf hg)).1 q =
      rScale q.1.1 (mkStalk CS hW q.2 f hf) ((δ.app W hW g hg).1 q) +
      rScale q.1.1 (mkStalk CS hW q.2 g hg) ((δ.app W hW f hf).1 q) :=
  δ.map_mul W hW f g hf hg q

private lemma deriv_at_eq_of_eqOn {Y : Set (ProjSpace 8)}
    (δ : ConormalDerivation CS (subvarietySet counterSurface Y))
    {W : Set counterSurface} (hW : CS.topo.IsOpen W)
    {f g : counterSurface → ℂ} (hf : CS.isReg W f) (hg : CS.isReg W g)
    (heq : ∀ r ∈ W, f r = g r)
    (q : (Subtype.val ⁻¹' W : Set (subvarietySet counterSurface Y))) :
    (δ.app W hW f hf).1 q = (δ.app W hW g hg).1 q := by
  have hng : CS.isReg W (-g) := CS.isReg_neg W g hg
  have hneg : (δ.app W hW (-g) hng).1 q = -((δ.app W hW g hg).1 q) := by
    have hgg : CS.isReg W (g + -g) := CS.isReg_add W g (-g) hg hng
    have he0 : (δ.app W hW (g + -g) hgg).1 q = 0 := by
      refine (δ.map_vanish W hW (g + -g) hgg
        (fun r _ => show g r + -g r = 0 from add_neg_cancel (g r)) q).trans ?_
      change Ideal.Quotient.mk _ _ = 0
      rw [mkStalk_eq_of_eqOn CS hW CS.topo.isOpen_univ hW q.2 trivial q.2 hgg (CS.isReg_const _ 0)
        (fun r _ => show g r + -g r = 0 from add_neg_cancel (g r))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.zero_mem _)
    exact eq_neg_of_add_eq_zero_right ((δ.map_add W hW g (-g) hg hng q).symm.trans he0)
  have hfg : CS.isReg W (f + -g) := CS.isReg_add W f (-g) hf hng
  have h0 : (δ.app W hW (f + -g) hfg).1 q = 0 := by
    refine (δ.map_vanish W hW (f + -g) hfg
      (fun r hr => by change f r + -g r = 0; rw [heq r hr.1, add_neg_cancel]) q).trans ?_
    change Ideal.Quotient.mk _ _ = 0
    rw [mkStalk_eq_of_eqOn CS hW CS.topo.isOpen_univ hW q.2 trivial q.2 hfg (CS.isReg_const _ 0)
      (fun r hr => by change f r + -g r = 0; rw [heq r hr, add_neg_cancel])]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.zero_mem _)
  have h0' := (δ.map_add W hW f (-g) hf hng q).symm.trans h0
  rw [hneg] at h0'
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

private lemma deriv_at_sub {Y : Set (ProjSpace 8)}
    (δ : ConormalDerivation CS (subvarietySet counterSurface Y))
    {W : Set counterSurface} (hW : CS.topo.IsOpen W)
    {f g : counterSurface → ℂ} (hf : CS.isReg W f) (hg : CS.isReg W g)
    (q : (Subtype.val ⁻¹' W : Set (subvarietySet counterSurface Y))) :
    (δ.app W hW (f + -g) (CS.isReg_add W f (-g) hf (CS.isReg_neg W g hg))).1 q =
      (δ.app W hW f hf).1 q - (δ.app W hW g hg).1 q := by
  have hfg : CS.isReg W (f + -g) := CS.isReg_add W f (-g) hf (CS.isReg_neg W g hg)
  have he := deriv_at_eq_of_eqOn δ hW
    (CS.isReg_add W (f + -g) g hfg hg) hf
    (fun r _ => by change (f r + -g r) + g r = f r; ring) q
  rw [δ.map_add W hW (f + -g) g hfg hg q] at he
  exact eq_sub_of_add_eq he

private structure GlobalConormal (Y : Set (ProjSpace 8)) where
  val : ∀ q : subvarietySet counterSurface Y,
    InfStalk CS (subvarietySet counterSurface Y) 2 q.1
  in_ker : ∀ q : subvarietySet counterSurface Y,
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1)) (val q) = 0
  isLocal : ∀ p : subvarietySet counterSurface Y,
    ∃ (W : Set counterSurface) (hW : CS.topo.IsOpen W), p.1 ∈ W ∧
      ∃ (g : counterSurface → ℂ) (hg : CS.isReg W g),
        (∀ r ∈ W ∩ subvarietySet counterSurface Y, g r = 0) ∧
        ∀ (q : subvarietySet counterSurface Y) (hq : q.1 ∈ W),
          val q = Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q.1) ^ 2)
            (mkStalk CS hW hq g hg)

private lemma infSection_local_vanish {Y : Set (ProjSpace 8)}
    {W : Set counterSurface} (hW : CS.topo.IsOpen W)
    (s : InfSection CS (subvarietySet counterSurface Y) 2 (Subtype.val ⁻¹' W))
    (hker : ∀ q : (Subtype.val ⁻¹' W : Set (subvarietySet counterSurface Y)),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1)) (s.1 q) = 0)
    (p : subvarietySet counterSurface Y) (hpW : p.1 ∈ W) :
    ∃ (W' : Set counterSurface) (hW' : CS.topo.IsOpen W') (hsub : W' ⊆ W), p.1 ∈ W' ∧
      ∃ (g : counterSurface → ℂ) (hg : CS.isReg W' g),
        (∀ r ∈ W' ∩ subvarietySet counterSurface Y, g r = 0) ∧
        ∀ (q : subvarietySet counterSurface Y) (hq : q.1 ∈ W'),
          s.1 ⟨q, hsub hq⟩ =
            Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q.1) ^ 2)
              (mkStalk CS hW' hq g hg) := by
  rcases s.2 ⟨p, hpW⟩ with ⟨V, hV, hpV, g, hg, hge⟩
  let W' := W ∩ V
  have hW' : CS.topo.IsOpen W' := CS.topo.isOpen_inter W V hW hV
  have hg' : CS.isReg W' g := CS.isReg_mono V W' g inter_subset_right hg
  refine ⟨W', hW', inter_subset_left, ⟨hpW, hpV⟩, g, hg', ?_, fun q hq => ?_⟩
  · rintro r ⟨⟨hrW, hrV⟩, hrY⟩
    let qr : (Subtype.val ⁻¹' W : Set (subvarietySet counterSurface Y)) := ⟨⟨r, hrY⟩, hrW⟩
    have hk := hker qr
    have hqr : s.1 qr = Ideal.Quotient.mk
        ((idealStalk CS (subvarietySet counterSurface Y) r) ^ 2)
        (mkStalk CS hV hrV g hg) := hge qr hrV
    rw [hqr] at hk
    have hmem : mkStalk CS hV hrV g hg ∈ idealStalk CS (subvarietySet counterSurface Y) r := by
      change Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) r) ^ 1) _ = 0 at hk
      simpa only [pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp hk
    exact evalStalk_eq_zero_of_mem_ideal CS _ hrY hmem
  · have hq0 : s.1 ⟨q, hq.1⟩ = Ideal.Quotient.mk
        ((idealStalk CS (subvarietySet counterSurface Y) q.1) ^ 2)
        (mkStalk CS hV hq.2 g hg) := hge ⟨q, hq.1⟩ hq.2
    rw [hq0, ← mkStalk_res hV hW' inter_subset_right hq g hg]

private lemma build_factor_conormal {Y : Set (ProjSpace 8)}
    (δ : ConormalDerivation CS (subvarietySet counterSurface Y)) (side : Fin 2) :
    ∃ τ : GlobalConormal Y,
      (∀ (q : subvarietySet counterSurface Y) (hq : q.1 ∈ factorOpen side 2),
        (∃ c : regStalk CS q.1,
          (δ.app (factorOpen side 2) (factorOpen_isOpen side 2) (factorCoord side 0 2)
            (factorCoord_isReg side 0 2)).1 ⟨q, hq⟩ =
            rScale (Y := Y) q.1 c (τ.val q)) ∧
        (∃ c : regStalk CS q.1,
          (δ.app (factorOpen side 2) (factorOpen_isOpen side 2) (factorCoord side 1 2)
            (factorCoord_isReg side 1 2)).1 ⟨q, hq⟩ =
            rScale (Y := Y) q.1 c (τ.val q))) ∧
      (∀ (q : subvarietySet counterSurface Y) (hq : q.1 ∈ factorOpen side 1),
        1 + 2 * factorCoord side 0 1 q.1 * factorCoord side 2 1 q.1 ≠ 0 →
        (∃ c : regStalk CS q.1,
          (δ.app (factorOpen side 1) (factorOpen_isOpen side 1) (factorCoord side 0 1)
            (factorCoord_isReg side 0 1)).1 ⟨q, hq⟩ =
            rScale (Y := Y) q.1 c (τ.val q)) ∧
        (∃ c : regStalk CS q.1,
          (δ.app (factorOpen side 1) (factorOpen_isOpen side 1) (factorCoord side 2 1)
            (factorCoord_isReg side 2 1)).1 ⟨q, hq⟩ =
            rScale (Y := Y) q.1 c (τ.val q))) := by
  let Z := subvarietySet counterSurface Y
  let U2 := factorOpen side 2
  let U1 := factorOpen side 1
  have hU2 : CS.topo.IsOpen U2 := factorOpen_isOpen side 2
  have hU1 : CS.topo.IsOpen U1 := factorOpen_isOpen side 1
  let u := factorCoord side 0 2
  let v := factorCoord side 1 2
  let s := factorCoord side 0 1
  let w := factorCoord side 2 1
  have hu : CS.isReg U2 u := factorCoord_isReg side 0 2
  have hv : CS.isReg U2 v := factorCoord_isReg side 1 2
  have hs : CS.isReg U1 s := factorCoord_isReg side 0 1
  have hw : CS.isReg U1 w := factorCoord_isReg side 2 1
  let uSt (q : counterSurface) (hq : q ∈ U2) : regStalk CS q := mkStalk CS hU2 hq u hu
  let vSt (q : counterSurface) (hq : q ∈ U2) : regStalk CS q := mkStalk CS hU2 hq v hv
  let sSt (q : counterSurface) (hq : q ∈ U1) : regStalk CS q := mkStalk CS hU1 hq s hs
  let wSt (q : counterSurface) (hq : q ∈ U1) : regStalk CS q := mkStalk CS hU1 hq w hw
  have huv_eq : ∀ r ∈ U2, v r ^ 2 - u r ^ 3 + u r = 0 := fun r hr => by
    let p := if side = 0 then csFst r else csSnd r
    have hpE : p ∈ ellCurve := factorPt_mem side _
    have hev := (mem_ellCurve_aff_iff 2 (toAffine 2 2 p)).mp ⟨p, ⟨hpE, hr⟩, rfl⟩
    rw [ellAff_eval_2] at hev
    have h0 : toAffine 2 2 p 0 = u r := rfl
    have h1 : toAffine 2 2 p 1 = v r := rfl
    rw [h0, h1] at hev; linear_combination hev
  have hsw_eq : ∀ r ∈ U1, w r - s r ^ 3 + s r * w r ^ 2 = 0 := fun r hr => by
    let p := if side = 0 then csFst r else csSnd r
    have hpE : p ∈ ellCurve := factorPt_mem side _
    have hev := (mem_ellCurve_aff_iff 1 (toAffine 2 1 p)).mp ⟨p, ⟨hpE, hr⟩, rfl⟩
    rw [ellAff_eval_1] at hev
    have h0 : toAffine 2 1 p 0 = s r := rfl
    have h1 : toAffine 2 1 p 1 = w r := rfl
    rw [h0, h1] at hev; linear_combination hev
  have huv_st : ∀ (q : counterSurface) (hq : q ∈ U2),
      vSt q hq ^ 2 - uSt q hq ^ 3 + uSt q hq = 0 := fun q hq => by
    have htot : CS.isReg U2 ((v * v + -(u * (u * u))) + u) :=
      CS.isReg_add U2 _ u
        (CS.isReg_add U2 _ _ (CS.isReg_mul U2 v v hv hv)
          (CS.isReg_neg U2 _ (CS.isReg_mul U2 u _ hu (CS.isReg_mul U2 u u hu hu)))) hu
    have h0 : mkStalk CS hU2 hq _ htot = 0 :=
      mkStalk_eq_of_eqOn CS hU2 CS.topo.isOpen_univ hU2 hq trivial hq htot
        (CS.isReg_const _ 0) (fun r hr => by
          change (v r * v r + -(u r * (u r * u r))) + u r = 0
          linear_combination huv_eq r hr)
    have he : mkStalk CS hU2 hq _ htot =
        (vSt q hq * vSt q hq + -(uSt q hq * (uSt q hq * uSt q hq))) + uSt q hq := rfl
    rw [he] at h0; linear_combination h0
  let fA : counterSurface → ℂ := (fun _ => (2 : ℂ)) * v
  let fB : counterSurface → ℂ := (fun _ => (3 : ℂ)) * (u * u) + -(fun _ => (1 : ℂ))
  let fC : counterSurface → ℂ := -((fun _ => (1 : ℂ)) + (fun _ => (2 : ℂ)) * (s * w))
  have hfA : CS.isReg U2 fA := CS.isReg_mul U2 _ v (CS.isReg_const U2 2) hv
  have hfB : CS.isReg U2 fB := CS.isReg_add U2 _ _
    (CS.isReg_mul U2 _ _ (CS.isReg_const U2 3) (CS.isReg_mul U2 u u hu hu))
    (CS.isReg_neg U2 _ (CS.isReg_const U2 1))
  have hfC : CS.isReg U1 fC := CS.isReg_neg U1 _ (CS.isReg_add U1 _ _ (CS.isReg_const U1 1)
    (CS.isReg_mul U1 _ _ (CS.isReg_const U1 2) (CS.isReg_mul U1 s w hs hw)))
  have hfA_eq : ∀ r, fA r = 2 * v r := fun _ => rfl
  have hfB_eq : ∀ r, fB r = 3 * u r ^ 2 - 1 := fun r => by
    change 3 * (u r * u r) + -1 = 3 * u r ^ 2 - 1; ring
  have hfC_eq : ∀ r, fC r = -(1 + 2 * s r * w r) := fun r => by
    change -(1 + 2 * (s r * w r)) = -(1 + 2 * s r * w r); ring
  have hfA_st : ∀ (q : counterSurface) (hq : q ∈ U2),
      mkStalk CS hU2 hq fA hfA = 2 * vSt q hq := fun q hq => by
    have he1 : mkStalk CS hU2 hq fA hfA =
        mkStalk CS hU2 hq (v + v) (CS.isReg_add U2 v v hv hv) :=
      mkStalk_eq_of_eqOn CS hU2 hU2 hU2 hq hq hq hfA (CS.isReg_add U2 v v hv hv)
        (fun r _ => two_mul (v r))
    have he2 : mkStalk CS hU2 hq (v + v) (CS.isReg_add U2 v v hv hv) =
        vSt q hq + vSt q hq := rfl
    rw [he1, he2, two_mul]
  have hfB_st : ∀ (q : counterSurface) (hq : q ∈ U2),
      mkStalk CS hU2 hq fB hfB = 3 * uSt q hq ^ 2 - 1 := fun q hq => by
    have hu2 := CS.isReg_mul U2 u u hu hu
    have h3u := CS.isReg_add U2 _ _ (CS.isReg_add U2 _ _ hu2 hu2) hu2
    have h1r := CS.isReg_const U2 1
    have hrhs := CS.isReg_add U2 _ _ h3u (CS.isReg_neg U2 _ h1r)
    have he1 : mkStalk CS hU2 hq fB hfB = mkStalk CS hU2 hq _ hrhs :=
      mkStalk_eq_of_eqOn CS hU2 hU2 hU2 hq hq hq hfB hrhs (fun r _ => by
        change 3 * (u r * u r) + -1 = (u r * u r + u r * u r + u r * u r) + -1; ring)
    have he2 : mkStalk CS hU2 hq _ hrhs =
        (uSt q hq * uSt q hq + uSt q hq * uSt q hq + uSt q hq * uSt q hq) +
          -(1 : regStalk CS q) := rfl
    rw [he1, he2]; ring
  have hfC_st : ∀ (q : counterSurface) (hq : q ∈ U1),
      mkStalk CS hU1 hq fC hfC = -(1 + 2 * sSt q hq * wSt q hq) := fun q hq => by
    have hsw := CS.isReg_mul U1 s w hs hw
    have hrhs := CS.isReg_neg U1 _ (CS.isReg_add U1 _ _ (CS.isReg_const U1 1)
      (CS.isReg_add U1 _ _ hsw hsw))
    have he1 : mkStalk CS hU1 hq fC hfC = mkStalk CS hU1 hq _ hrhs :=
      mkStalk_eq_of_eqOn CS hU1 hU1 hU1 hq hq hq hfC hrhs (fun r _ => by
        change -(1 + 2 * (s r * w r)) = -(1 + (s r * w r + s r * w r)); ring)
    have he2 : mkStalk CS hU1 hq _ hrhs =
        -((1 : regStalk CS q) + (sSt q hq * wSt q hq + sSt q hq * wSt q hq)) := rfl
    rw [he1, he2]; ring
  have hrel2 : ∀ (q : Z) (hq : q.1 ∈ U2),
      rScale q.1 (2 * vSt q.1 hq) ((δ.app U2 hU2 v hv).1 ⟨q, hq⟩) =
        rScale q.1 (3 * uSt q.1 hq ^ 2 - 1) ((δ.app U2 hU2 u hu).1 ⟨q, hq⟩) := fun q hq => by
    have hv2 := CS.isReg_mul U2 v v hv hv
    have hu2 := CS.isReg_mul U2 u u hu hu
    have hu3 := CS.isReg_mul U2 u (u * u) hu hu2
    have hrhs := CS.isReg_add U2 (u * (u * u)) (-u) hu3 (CS.isReg_neg U2 u hu)
    have he := deriv_at_eq_of_eqOn δ hU2 hv2 hrhs
      (fun r hr => by
        change v r * v r = u r * (u r * u r) + -u r; linear_combination huv_eq r hr) ⟨q, hq⟩
    let du := (δ.app U2 hU2 u hu).1 ⟨q, hq⟩
    let dv := (δ.app U2 hU2 v hv).1 ⟨q, hq⟩
    have he_l : (δ.app U2 hU2 (v * v) hv2).1 ⟨q, hq⟩ =
        rScale q.1 (vSt q.1 hq) dv + rScale q.1 (vSt q.1 hq) dv :=
      deriv_at_mul δ hU2 hv hv ⟨q, hq⟩
    have he_r : (δ.app U2 hU2 (u * (u * u) + -u) hrhs).1 ⟨q, hq⟩ =
        (rScale q.1 (uSt q.1 hq) (rScale q.1 (uSt q.1 hq) du + rScale q.1 (uSt q.1 hq) du) +
          rScale q.1 (uSt q.1 hq * uSt q.1 hq) du) - du :=
      (deriv_at_sub δ hU2 hu3 hu ⟨q, hq⟩).trans (congrArg (· - du)
        ((deriv_at_mul δ hU2 hu hu2 ⟨q, hq⟩).trans
          (congrArg (fun x => rScale q.1 (uSt q.1 hq) x +
              rScale q.1 (uSt q.1 hq * uSt q.1 hq) du)
            (deriv_at_mul δ hU2 hu hu ⟨q, hq⟩))))
    have he' := he_l.symm.trans (he.trans he_r)
    clear he; rename' he' => he
    have hlhs : rScale q.1 (vSt q.1 hq) ((δ.app U2 hU2 v hv).1 ⟨q, hq⟩) +
        rScale q.1 (vSt q.1 hq) ((δ.app U2 hU2 v hv).1 ⟨q, hq⟩) =
        rScale q.1 (2 * vSt q.1 hq) ((δ.app U2 hU2 v hv).1 ⟨q, hq⟩) := by
      rw [← rScale_add_left]; exact congrArg (fun c => rScale q.1 c _) (by ring)
    have hrhs' : (rScale q.1 (uSt q.1 hq)
          (rScale q.1 (uSt q.1 hq) ((δ.app U2 hU2 u hu).1 ⟨q, hq⟩) +
            rScale q.1 (uSt q.1 hq) ((δ.app U2 hU2 u hu).1 ⟨q, hq⟩)) +
          rScale q.1 (uSt q.1 hq * uSt q.1 hq) ((δ.app U2 hU2 u hu).1 ⟨q, hq⟩)) -
          (δ.app U2 hU2 u hu).1 ⟨q, hq⟩ =
        rScale q.1 (3 * uSt q.1 hq ^ 2 - 1) ((δ.app U2 hU2 u hu).1 ⟨q, hq⟩) := by
      conv_lhs =>
        rw [← rScale_add_left, ← rScale_mul, ← rScale_add_left, sub_eq_add_neg]
        arg 2; arg 1; rw [← rScale_one q.1 ((δ.app U2 hU2 u hu).1 ⟨q, hq⟩)]
      rw [← rScale_neg, ← rScale_add_left]
      exact congrArg (fun c => rScale q.1 c _) (by ring)
    rw [← hlhs, ← hrhs']; exact he
  have hrel1 : ∀ (q : Z) (hq : q.1 ∈ U1),
      rScale q.1 (1 + 2 * sSt q.1 hq * wSt q.1 hq) ((δ.app U1 hU1 w hw).1 ⟨q, hq⟩) =
        rScale q.1 (3 * sSt q.1 hq ^ 2 - wSt q.1 hq ^ 2) ((δ.app U1 hU1 s hs).1 ⟨q, hq⟩) :=
    fun q hq => by
      have hs2 := CS.isReg_mul U1 s s hs hs
      have hs3 := CS.isReg_mul U1 s (s * s) hs hs2
      have hw2 := CS.isReg_mul U1 w w hw hw
      have hsw2 := CS.isReg_mul U1 s (w * w) hs hw2
      have hrhs := CS.isReg_add U1 (s * (s * s)) (-(s * (w * w))) hs3 (CS.isReg_neg U1 _ hsw2)
      have he := deriv_at_eq_of_eqOn δ hU1 hw hrhs
        (fun r hr => by
          change w r = s r * (s r * s r) + -(s r * (w r * w r))
          linear_combination hsw_eq r hr) ⟨q, hq⟩
      let ds := (δ.app U1 hU1 s hs).1 ⟨q, hq⟩
      let dw := (δ.app U1 hU1 w hw).1 ⟨q, hq⟩
      have he_1 : (δ.app U1 hU1 (s * (s * s)) hs3).1 ⟨q, hq⟩ =
          rScale q.1 (sSt q.1 hq) (rScale q.1 (sSt q.1 hq) ds + rScale q.1 (sSt q.1 hq) ds) +
            rScale q.1 (sSt q.1 hq * sSt q.1 hq) ds :=
        (deriv_at_mul δ hU1 hs hs2 ⟨q, hq⟩).trans
          (congrArg (fun x => rScale q.1 (sSt q.1 hq) x +
              rScale q.1 (sSt q.1 hq * sSt q.1 hq) ds)
            (deriv_at_mul δ hU1 hs hs ⟨q, hq⟩))
      have he_2 : (δ.app U1 hU1 (s * (w * w)) hsw2).1 ⟨q, hq⟩ =
          rScale q.1 (sSt q.1 hq) (rScale q.1 (wSt q.1 hq) dw + rScale q.1 (wSt q.1 hq) dw) +
            rScale q.1 (wSt q.1 hq * wSt q.1 hq) ds :=
        (deriv_at_mul δ hU1 hs hw2 ⟨q, hq⟩).trans
          (congrArg (fun x => rScale q.1 (sSt q.1 hq) x +
              rScale q.1 (wSt q.1 hq * wSt q.1 hq) ds)
            (deriv_at_mul δ hU1 hw hw ⟨q, hq⟩))
      have he' : dw = _ :=
        he.trans ((deriv_at_sub δ hU1 hs3 hsw2 ⟨q, hq⟩).trans (congrArg₂ (· - ·) he_1 he_2))
      clear he; rename' he' => he
      simp only [← rScale_add_left, ← rScale_mul] at he
      have hlhs : rScale q.1 (1 + 2 * sSt q.1 hq * wSt q.1 hq) dw =
          dw + rScale q.1 (sSt q.1 hq * (wSt q.1 hq + wSt q.1 hq)) dw := by
        conv_rhs => arg 1; rw [← rScale_one q.1 dw]
        rw [← rScale_add_left]
        exact congrArg (fun c => rScale q.1 c dw) (by ring)
      rw [hlhs]
      conv_lhs => arg 1; rw [he]
      have hsub : ∀ (a b c : InfStalk CS Z 2 q.1), a - (b + c) + b = a + -c :=
        fun _ _ _ => by ring
      rw [hsub, ← rScale_neg, ← rScale_add_left]
      exact congrArg (fun c => rScale q.1 c ds) (by ring)
  let WA : Set counterSurface := { r ∈ U2 | fA r ≠ 0 }
  let WB : Set counterSurface := { r ∈ U2 | fB r ≠ 0 }
  let WC : Set counterSurface := { r ∈ U1 | fC r ≠ 0 }
  have hWA : CS.topo.IsOpen WA := projReg_nonvanish_open hU2 hfA
  have hWB : CS.topo.IsOpen WB := projReg_nonvanish_open hU2 hfB
  have hWC : CS.topo.IsOpen WC := projReg_nonvanish_open hU1 hfC
  let invA (q : counterSurface) (h : q ∈ WA) : regStalk CS q :=
    mkStalk CS hWA h (fun r => (fA r)⁻¹)
      (csReg_inv (CS.isReg_mono U2 WA fA (fun _ h => h.1) hfA) (fun _ h => h.2))
  let invB (q : counterSurface) (h : q ∈ WB) : regStalk CS q :=
    mkStalk CS hWB h (fun r => (fB r)⁻¹)
      (csReg_inv (CS.isReg_mono U2 WB fB (fun _ h => h.1) hfB) (fun _ h => h.2))
  let invC (q : counterSurface) (h : q ∈ WC) : regStalk CS q :=
    mkStalk CS hWC h (fun r => (fC r)⁻¹)
      (csReg_inv (CS.isReg_mono U1 WC fC (fun _ h => h.1) hfC) (fun _ h => h.2))
  have hinvA_mul : ∀ (q : counterSurface) (h : q ∈ WA),
      invA q h * (2 * vSt q h.1) = 1 := fun q h => by
    rw [← hfA_st q h.1]
    exact mkStalk_eq_of_eqOn CS (CS.topo.isOpen_inter WA U2 hWA hU2) CS.topo.isOpen_univ hWA
      ⟨h, h.1⟩ trivial h
      (CS.isReg_mul _ _ _
        (CS.isReg_mono WA _ _ inter_subset_left
          (csReg_inv (CS.isReg_mono U2 WA fA (fun _ h => h.1) hfA) (fun _ h => h.2)))
        (CS.isReg_mono U2 _ fA inter_subset_right hfA))
      (CS.isReg_const _ 1) (fun r hr => inv_mul_cancel₀ hr.2)
  have hinvB_mul : ∀ (q : counterSurface) (h : q ∈ WB),
      invB q h * (3 * uSt q h.1 ^ 2 - 1) = 1 := fun q h => by
    rw [← hfB_st q h.1]
    exact mkStalk_eq_of_eqOn CS (CS.topo.isOpen_inter WB U2 hWB hU2) CS.topo.isOpen_univ hWB
      ⟨h, h.1⟩ trivial h
      (CS.isReg_mul _ _ _
        (CS.isReg_mono WB _ _ inter_subset_left
          (csReg_inv (CS.isReg_mono U2 WB fB (fun _ h => h.1) hfB) (fun _ h => h.2)))
        (CS.isReg_mono U2 _ fB inter_subset_right hfB))
      (CS.isReg_const _ 1) (fun r hr => inv_mul_cancel₀ hr.2)
  have hinvC_mul : ∀ (q : counterSurface) (h : q ∈ WC),
      invC q h * (-(1 + 2 * sSt q h.1 * wSt q h.1)) = 1 := fun q h => by
    rw [← hfC_st q h.1]
    exact mkStalk_eq_of_eqOn CS (CS.topo.isOpen_inter WC U1 hWC hU1) CS.topo.isOpen_univ hWC
      ⟨h, h.1⟩ trivial h
      (CS.isReg_mul _ _ _
        (CS.isReg_mono WC _ _ inter_subset_left
          (csReg_inv (CS.isReg_mono U1 WC fC (fun _ h => h.1) hfC) (fun _ h => h.2)))
        (CS.isReg_mono U1 _ fC inter_subset_right hfC))
      (CS.isReg_const _ 1) (fun r hr => inv_mul_cancel₀ hr.2)
  let tA (q : Z) (hq : q.1 ∈ WA) : InfStalk CS Z 2 q.1 :=
    rScale q.1 (invA q.1 hq) ((δ.app U2 hU2 u hu).1 ⟨q, hq.1⟩)
  let tB (q : Z) (hq : q.1 ∈ WB) : InfStalk CS Z 2 q.1 :=
    rScale q.1 (invB q.1 hq) ((δ.app U2 hU2 v hv).1 ⟨q, hq.1⟩)
  let tC (q : Z) (hq : q.1 ∈ WC) : InfStalk CS Z 2 q.1 :=
    rScale q.1 (invC q.1 hq) ((δ.app U1 hU1 s hs).1 ⟨q, hq.1⟩)
  have hAB : ∀ (q : Z) (hA : q.1 ∈ WA) (hB : q.1 ∈ WB), tA q hA = tB q hB := fun q hA hB => by
    have hr := congrArg (rScale q.1 (invA q.1 hA * invB q.1 hB)) (hrel2 q hA.1)
    rw [← rScale_mul, ← rScale_mul,
      show invA q.1 hA * invB q.1 hB * (2 * vSt q.1 hA.1) =
        (invA q.1 hA * (2 * vSt q.1 hA.1)) * invB q.1 hB by ring,
      hinvA_mul q.1 hA, one_mul,
      show invA q.1 hA * invB q.1 hB * (3 * uSt q.1 hA.1 ^ 2 - 1) =
        (invB q.1 hB * (3 * uSt q.1 hB.1 ^ 2 - 1)) * invA q.1 hA by ring,
      hinvB_mul q.1 hB, one_mul] at hr
    exact hr.symm
  have hAC : ∀ (q : Z) (hA : q.1 ∈ WA) (hC : q.1 ∈ WC), tA q hA = tC q hC := fun q hA hC => by
    let U12 := U2 ∩ U1
    have hU12 : CS.topo.IsOpen U12 := CS.topo.isOpen_inter U2 U1 hU2 hU1
    have hq12 : q.1 ∈ U12 := ⟨hA.1, hC.1⟩
    have hsuw : ∀ r ∈ U12, s r = u r * w r := fun r ⟨hr2, hr1⟩ => by
      dsimp only [s, u, w, factorCoord]
      have h1 : (if side = 0 then csFst r else csSnd r).rep 1 ≠ 0 := hr1
      have h2 : (if side = 0 then csFst r else csSnd r).rep 2 ≠ 0 := hr2
      field_simp [h1, h2]
    have hvw : ∀ r ∈ U12, v r * w r = 1 := fun r ⟨hr2, hr1⟩ => by
      dsimp only [v, w, factorCoord]
      have h1 : (if side = 0 then csFst r else csSnd r).rep 1 ≠ 0 := hr1
      have h2 : (if side = 0 then csFst r else csSnd r).rep 2 ≠ 0 := hr2
      field_simp [h1, h2]
    have hsuw_st : sSt q.1 hC.1 = uSt q.1 hA.1 * wSt q.1 hC.1 := by
      dsimp only [sSt, uSt, wSt]
      rw [← mkStalk_res hU1 hU12 inter_subset_right hq12 s hs,
        ← mkStalk_res hU2 hU12 inter_subset_left hq12 u hu,
        ← mkStalk_res hU1 hU12 inter_subset_right hq12 w hw, ← mkStalk_mul_eq]
      exact mkStalk_eq_of_eqOn CS hU12 hU12 hU12 hq12 hq12 hq12
        (CS.isReg_mono U1 U12 s inter_subset_right hs)
        (CS.isReg_mul U12 u w (CS.isReg_mono U2 U12 u inter_subset_left hu)
          (CS.isReg_mono U1 U12 w inter_subset_right hw)) hsuw
    have hvw_st : vSt q.1 hA.1 * wSt q.1 hC.1 = 1 := by
      dsimp only [vSt, wSt]
      rw [← mkStalk_res hU2 hU12 inter_subset_left hq12 v hv,
        ← mkStalk_res hU1 hU12 inter_subset_right hq12 w hw, ← mkStalk_mul_eq]
      exact mkStalk_eq_of_eqOn CS hU12 CS.topo.isOpen_univ hU12 hq12 trivial hq12
        (CS.isReg_mul U12 v w (CS.isReg_mono U2 U12 v inter_subset_left hv)
          (CS.isReg_mono U1 U12 w inter_subset_right hw))
        (CS.isReg_const _ 1) hvw
    have he := deriv_at_eq_of_eqOn δ hU12 (CS.isReg_mono U1 U12 s inter_subset_right hs)
      (CS.isReg_mul U12 u w (CS.isReg_mono U2 U12 u inter_subset_left hu)
        (CS.isReg_mono U1 U12 w inter_subset_right hw)) hsuw ⟨q, hq12⟩
    let ds := (δ.app U1 hU1 s hs).1 ⟨q, hC.1⟩
    let du := (δ.app U2 hU2 u hu).1 ⟨q, hA.1⟩
    let dw := (δ.app U1 hU1 w hw).1 ⟨q, hC.1⟩
    have he' : ds = rScale q.1 (uSt q.1 hA.1) dw + rScale q.1 (wSt q.1 hC.1) du := by
      have hL : (δ.app U12 hU12 s (CS.isReg_mono U1 U12 s inter_subset_right hs)).1 ⟨q, hq12⟩ =
          ds := δ.map_res U1 U12 hU1 hU12 inter_subset_right s hs ⟨q, hq12⟩
      have hR := deriv_at_mul δ hU12 (CS.isReg_mono U2 U12 u inter_subset_left hu)
        (CS.isReg_mono U1 U12 w inter_subset_right hw) ⟨q, hq12⟩
      have huR : mkStalk CS hU12 hq12 u (CS.isReg_mono U2 U12 u inter_subset_left hu) =
          uSt q.1 hA.1 := mkStalk_res hU2 hU12 inter_subset_left hq12 u hu
      have hwR : mkStalk CS hU12 hq12 w (CS.isReg_mono U1 U12 w inter_subset_right hw) =
          wSt q.1 hC.1 := mkStalk_res hU1 hU12 inter_subset_right hq12 w hw
      have hduR := δ.map_res U2 U12 hU2 hU12 inter_subset_left u hu ⟨q, hq12⟩
      have hdwR := δ.map_res U1 U12 hU1 hU12 inter_subset_right w hw ⟨q, hq12⟩
      exact hL.symm.trans (he.trans (hR.trans (congrArg₂ (· + ·)
        (congrArg₂ (rScale q.1) huR hdwR) (congrArg₂ (rScale q.1) hwR hduR))))
    clear he; rename' he' => he
    let κ : regStalk CS q.1 := 1 + 2 * sSt q.1 hC.1 * wSt q.1 hC.1
    have hinvC_κ : invC q.1 hC * (-κ) = 1 := hinvC_mul q.1 hC
    have he2 := congrArg (rScale q.1 κ) he
    rw [rScale_add_right, ← rScale_mul, ← rScale_mul,
      show κ * uSt q.1 hA.1 = uSt q.1 hA.1 * κ from mul_comm _ _,
      rScale_mul, hrel1 q hC.1, ← rScale_mul] at he2
    have hcoef : κ - uSt q.1 hA.1 * (3 * sSt q.1 hC.1 ^ 2 - wSt q.1 hC.1 ^ 2) = -2 := by
      have h3 := huv_st q.1 hA.1
      dsimp only [κ]; rw [hsuw_st]
      linear_combination 3 * wSt q.1 hC.1 ^ 2 * h3 -
        3 * (vSt q.1 hA.1 * wSt q.1 hC.1 + 1) * hvw_st
    have hcomb : rScale q.1 (κ * wSt q.1 hC.1) du = rScale q.1 (-2) ds := by
      have h' : rScale q.1 (-2) ds =
          rScale q.1 κ ds + -rScale q.1
            (uSt q.1 hA.1 * (3 * sSt q.1 hC.1 ^ 2 - wSt q.1 hC.1 ^ 2)) ds := by
        rw [← hcoef, sub_eq_add_neg, rScale_add_left, rScale_neg]
      rw [h', he2]; ring
    have hmul := congrArg (rScale q.1 (vSt q.1 hA.1 * invA q.1 hA * invC q.1 hC)) hcomb
    rw [← rScale_mul, ← rScale_mul] at hmul
    have eL : vSt q.1 hA.1 * invA q.1 hA * invC q.1 hC * (κ * wSt q.1 hC.1) = -invA q.1 hA := by
      linear_combination invA q.1 hA * (invC q.1 hC * κ) * hvw_st - invA q.1 hA * hinvC_κ
    have eR : vSt q.1 hA.1 * invA q.1 hA * invC q.1 hC * (-2) = -invC q.1 hC := by
      linear_combination -invC q.1 hC * (hinvA_mul q.1 hA)
    rw [eL, eR, rScale_neg, rScale_neg] at hmul
    exact neg_injective hmul
  have hBC : ∀ (q : Z) (hB : q.1 ∈ WB) (hC : q.1 ∈ WC), tB q hB = tC q hC := fun q hB hC => by
    have hA : q.1 ∈ WA := ⟨hB.1, mul_ne_zero two_ne_zero (div_ne_zero hC.1 hB.1)⟩
    exact (hAB q hA hB).symm.trans (hAC q hA hC)
  have hcover : ∀ q : Z, q.1 ∈ WA ∨ q.1 ∈ WB ∨ q.1 ∈ WC := fun q => by
    by_cases h2 : q.1 ∈ U2
    · by_cases hv0 : fA q.1 = 0
      · refine Or.inr (Or.inl ⟨h2, fun hu0 => ?_⟩)
        rw [hfB_eq] at hu0
        have hvz : v q.1 = 0 := (mul_eq_zero.mp hv0).resolve_left two_ne_zero
        have he := huv_eq q.1 h2; rw [hvz] at he
        rcases mul_eq_zero.mp (by linear_combination -he : u q.1 * (u q.1 ^ 2 - 1) = 0) with h | h
        · rw [h] at hu0; norm_num at hu0
        · rw [sub_eq_zero.mp h] at hu0; norm_num at hu0
      · exact Or.inl ⟨h2, hv0⟩
    · refine Or.inr (Or.inr ?_)
      let p := if side = 0 then csFst q.1 else csSnd q.1
      have hpE : p ∈ ellCurve := factorPt_mem side _
      have hp1 : q.1 ∈ U1 := (ellCurve_chart_cover hpE).resolve_left h2
      have hw0 : w q.1 = 0 := by
        have hp20 : p.rep 2 = 0 := Classical.not_not.mp h2
        change p.rep 2 / p.rep 1 = 0; rw [hp20, zero_div]
      refine ⟨hp1, ?_⟩
      rw [hfC_eq, hw0]; norm_num
  have htval_ex : ∃ tval : ∀ q : Z, InfStalk CS Z 2 q.1,
      (∀ (q : Z) (h : q.1 ∈ WA), tval q = tA q h) ∧
      (∀ (q : Z) (h : q.1 ∈ WB), tval q = tB q h) ∧
      (∀ (q : Z) (h : q.1 ∈ WC), tval q = tC q h) := by
    refine ⟨fun q =>
      @dite _ (q.1 ∈ WA) (Classical.propDecidable _) (fun h => tA q h) fun hnA =>
        @dite _ (q.1 ∈ WB) (Classical.propDecidable _) (fun h => tB q h) fun hnB =>
          tC q (((hcover q).resolve_left hnA).resolve_left hnB),
      fun q h => dif_pos h, fun q h => ?_, fun q h => ?_⟩
    · dsimp only
      by_cases hA : q.1 ∈ WA
      · rw [dif_pos hA]; exact hAB q hA h
      · rw [dif_neg hA, dif_pos h]
    · dsimp only
      by_cases hA : q.1 ∈ WA
      · rw [dif_pos hA]; exact hAC q hA h
      · rw [dif_neg hA]
        by_cases hB : q.1 ∈ WB
        · rw [dif_pos hB]; exact hBC q hB h
        · rw [dif_neg hB]
  rcases htval_ex with ⟨tval, htA, htB, htC⟩
  have hloc_helper : ∀ (O U : Set counterSurface) (hO : CS.topo.IsOpen O)
      (hU : CS.topo.IsOpen U) (hsub : O ⊆ U) (f denom : counterSurface → ℂ)
      (hf : CS.isReg U f) (hd : CS.isReg O denom) (hdnz : ∀ r ∈ O, denom r ≠ 0)
      (hteq : ∀ (q : Z) (hq : q.1 ∈ O),
        tval q = rScale q.1
          (mkStalk CS hO hq (fun r => (denom r)⁻¹) (csReg_inv hd hdnz))
          ((δ.app U hU f hf).1 ⟨q, hsub hq⟩))
      (p : Z) (hp : p.1 ∈ O),
      ∃ (W' : Set counterSurface) (hW' : CS.topo.IsOpen W'), p.1 ∈ W' ∧
        ∃ (g : counterSurface → ℂ) (hg : CS.isReg W' g),
          (∀ r ∈ W' ∩ Z, g r = 0) ∧
          ∀ (q : Z) (hq : q.1 ∈ W'),
            tval q = Ideal.Quotient.mk ((idealStalk CS Z q.1) ^ 2) (mkStalk CS hW' hq g hg) := by
    intro O U hO hU hsub f denom hf hd hdnz hteq p hp
    rcases infSection_local_vanish hU (δ.app U hU f hf) (δ.in_ker U hU f hf) p (hsub hp)
      with ⟨W₁, hW₁, hs₁, hp₁, g₁, hg₁, hv₁, he₁⟩
    let W' := O ∩ W₁
    have hW' : CS.topo.IsOpen W' := CS.topo.isOpen_inter O W₁ hO hW₁
    have hdinv : CS.isReg W' (fun r => (denom r)⁻¹) :=
      CS.isReg_mono O W' _ inter_subset_left (csReg_inv hd hdnz)
    have hg₁' : CS.isReg W' g₁ := CS.isReg_mono W₁ W' g₁ inter_subset_right hg₁
    let g : counterSurface → ℂ := (fun r => (denom r)⁻¹) * g₁
    have hg : CS.isReg W' g := CS.isReg_mul W' _ g₁ hdinv hg₁'
    refine ⟨W', hW', ⟨hp, hp₁⟩, g, hg,
      fun r ⟨hr, hrY⟩ => by change (denom r)⁻¹ * g₁ r = 0; rw [hv₁ r ⟨hr.2, hrY⟩, mul_zero],
      fun q hq => ?_⟩
    have hm : mkStalk CS hW' hq g hg =
        mkStalk CS hO hq.1 (fun r => (denom r)⁻¹) (csReg_inv hd hdnz) *
          mkStalk CS hW₁ hq.2 g₁ hg₁ :=
      congrArg₂ (· * ·)
        (mkStalk_res hO hW' inter_subset_left hq (fun r => (denom r)⁻¹) (csReg_inv hd hdnz))
        (mkStalk_res hW₁ hW' inter_subset_right hq g₁ hg₁)
    rw [hteq q hq.1, hm, map_mul, ← he₁ q hq.2]; rfl
  refine ⟨{
    val := tval
    in_ker := fun q => by
      rcases hcover q with h | h | h
      · rw [htA q h]; dsimp only [tA, rScale]
        have hk : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1))
            ((δ.app U2 hU2 u hu).1 ⟨q, h.1⟩) = 0 := δ.in_ker U2 hU2 u hu ⟨q, h.1⟩
        rw [map_mul, hk, mul_zero]
      · rw [htB q h]; dsimp only [tB, rScale]
        have hk : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1))
            ((δ.app U2 hU2 v hv).1 ⟨q, h.1⟩) = 0 := δ.in_ker U2 hU2 v hv ⟨q, h.1⟩
        rw [map_mul, hk, mul_zero]
      · rw [htC q h]; dsimp only [tC, rScale]
        have hk : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ 1))
            ((δ.app U1 hU1 s hs).1 ⟨q, h.1⟩) = 0 := δ.in_ker U1 hU1 s hs ⟨q, h.1⟩
        rw [map_mul, hk, mul_zero]
    isLocal := fun p => by
      rcases hcover p with h | h | h
      · exact hloc_helper WA U2 hWA hU2 (fun _ h => h.1) u fA hu
          (CS.isReg_mono U2 WA fA (fun _ h => h.1) hfA) (fun _ h => h.2) htA p h
      · exact hloc_helper WB U2 hWB hU2 (fun _ h => h.1) v fB hv
          (CS.isReg_mono U2 WB fB (fun _ h => h.1) hfB) (fun _ h => h.2) htB p h
      · exact hloc_helper WC U1 hWC hU1 (fun _ h => h.1) s fC hs
          (CS.isReg_mono U1 WC fC (fun _ h => h.1) hfC) (fun _ h => h.2) htC p h }, ?_, ?_⟩
  · intro q hq
    have hA_case : ∀ hA : q.1 ∈ WA,
        (δ.app U2 hU2 u hu).1 ⟨q, hq⟩ = rScale q.1 (2 * vSt q.1 hq) (tval q) ∧
        (δ.app U2 hU2 v hv).1 ⟨q, hq⟩ = rScale q.1 (3 * uSt q.1 hq ^ 2 - 1) (tval q) :=
      fun hA => by
        rw [htA q hA]; dsimp only [tA]
        refine ⟨?_, ?_⟩
        · rw [← rScale_mul, mul_comm, hinvA_mul q.1 hA, rScale_one]
        · have hr := congrArg (rScale q.1 (invA q.1 hA)) (hrel2 q hq)
          rw [← rScale_mul, ← rScale_mul, hinvA_mul q.1 hA, rScale_one, mul_comm, rScale_mul] at hr
          exact hr
    by_cases hv0 : fA q.1 ≠ 0
    · exact ⟨⟨_, (hA_case ⟨hq, hv0⟩).1⟩, ⟨_, (hA_case ⟨hq, hv0⟩).2⟩⟩
    · have hB : q.1 ∈ WB := ((hcover q).resolve_left (fun hA => hv0 hA.2)).resolve_right
        fun hC => hv0 (mul_ne_zero two_ne_zero (div_ne_zero hC.1 hq))
      refine ⟨⟨2 * vSt q.1 hq, ?_⟩, ⟨3 * uSt q.1 hq ^ 2 - 1, ?_⟩⟩
      · change _ = rScale q.1 (2 * vSt q.1 hq) (tval q)
        rw [htB q hB]; dsimp only [tB]
        have hr := congrArg (rScale q.1 (invB q.1 hB)) (hrel2 q hq)
        have hib : invB q.1 hB * (3 * uSt q.1 hq ^ 2 - 1) = 1 := hinvB_mul q.1 hB
        have hia : invB q.1 hB * (2 * vSt q.1 hq) = (2 * vSt q.1 hq) * invB q.1 hB :=
          mul_comm _ _
        rw [← rScale_mul, ← rScale_mul, hia, rScale_mul, hib, rScale_one] at hr
        exact hr.symm
      · change _ = rScale q.1 (3 * uSt q.1 hq ^ 2 - 1) (tval q)
        rw [htB q hB]; dsimp only [tB]
        rw [← rScale_mul, mul_comm, hinvB_mul q.1 hB, rScale_one]
  · intro q hq hnz
    have hC : q.1 ∈ WC := ⟨hq, by rw [hfC_eq]; exact neg_ne_zero.mpr hnz⟩
    refine ⟨⟨-(1 + 2 * sSt q.1 hq * wSt q.1 hq), ?_⟩,
      ⟨-(3 * sSt q.1 hq ^ 2 - wSt q.1 hq ^ 2), ?_⟩⟩
    · change _ = rScale q.1 (-(1 + 2 * sSt q.1 hq * wSt q.1 hq)) (tval q)
      rw [htC q hC]; dsimp only [tC]
      rw [← rScale_mul, mul_comm, hinvC_mul q.1 hC, rScale_one]
    · change _ = rScale q.1 (-(3 * sSt q.1 hq ^ 2 - wSt q.1 hq ^ 2)) (tval q)
      rw [htC q hC]; dsimp only [tC]
      have hr := congrArg (rScale q.1 (-invC q.1 hC)) (hrel1 q hq)
      rw [← rScale_mul, ← rScale_mul,
        show -invC q.1 hC * (1 + 2 * sSt q.1 hq * wSt q.1 hq) =
          invC q.1 hC * (-(1 + 2 * sSt q.1 hq * wSt q.1 hq)) by ring,
        hinvC_mul q.1 hC, rScale_one,
        show -invC q.1 hC * (3 * sSt q.1 hq ^ 2 - wSt q.1 hq ^ 2) =
          -(3 * sSt q.1 hq ^ 2 - wSt q.1 hq ^ 2) * invC q.1 hC by ring,
        rScale_mul] at hr
      exact hr

private lemma conormal_local_coeff {Y : Set (ProjSpace 8)}
    (τ : GlobalConormal Y) (L : LocalGenerator 8 counterSurface Y)
    (p : subvarietySet counterSurface Y) (hp : p.1 ∈ L.dom) :
    ∃ (V : Set counterSurface) (hV : CS.topo.IsOpen V) (hsub : V ⊆ L.dom), p.1 ∈ V ∧
      ∃ (a : counterSurface → ℂ) (ha : CS.isReg V a),
        ∀ (q : subvarietySet counterSurface Y) (hq : q.1 ∈ V),
          τ.val q = Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q.1) ^ 2)
            (mkStalk CS hV hq a ha * mkStalk CS L.isOpen_dom (hsub hq) L.gen L.isReg_gen) := by
  let Z := subvarietySet counterSurface Y
  rcases τ.isLocal p with ⟨W, hW, hpW, g, hg, hvan, hge⟩
  have hmem : mkStalk CS hW hpW g hg ∈ idealStalk CS Z p.1 :=
    ⟨W, hW, hpW, g, hg, hvan, rfl⟩
  rw [L.span_eq p.1 hp p.2, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨⟨_, Va, hVa, hpa, a, ha, rfl⟩, heq⟩
  have hLa_reg : CS.isReg (L.dom ∩ Va) (fun r => L.gen r * a r) :=
    CS.isReg_mul _ _ _ (CS.isReg_mono _ _ _ inter_subset_left L.isReg_gen)
      (CS.isReg_mono _ _ _ inter_subset_right ha)
  have hmul : mkStalk CS L.isOpen_dom hp L.gen L.isReg_gen * mkStalk CS hVa hpa a ha =
      mkStalk CS (CS.topo.isOpen_inter L.dom Va L.isOpen_dom hVa) ⟨hp, hpa⟩
        (fun r => L.gen r * a r) hLa_reg := rfl
  rcases eq_on_open_of_stalk_eq CS hW (CS.topo.isOpen_inter L.dom Va L.isOpen_dom hVa)
    hpW ⟨hp, hpa⟩ hg hLa_reg (heq.trans hmul) with ⟨V, hV, hpV, hsub, hfg⟩
  have haV : CS.isReg V a := CS.isReg_mono Va V a (fun r hr => (hsub hr).2.2) ha
  have hLV : CS.isReg V L.gen := CS.isReg_mono L.dom V L.gen (fun r hr => (hsub hr).2.1) L.isReg_gen
  have haL_reg : CS.isReg V (fun r => a r * L.gen r) := CS.isReg_mul V a L.gen haV hLV
  refine ⟨V, hV, fun r hr => (hsub hr).2.1, hpV, a, haV, fun q hq => ?_⟩
  rw [hge q (hsub hq).1]; congr 1
  rw [← mkStalk_res L.isOpen_dom hV (fun r hr => (hsub hr).2.1) hq L.gen L.isReg_gen,
    ← mkStalk_mul_eq hV hq haV hLV]
  exact mkStalk_eq_of_eqOn CS hW hV hV (hsub hq).1 hq hq hg haL_reg
    (fun r hr => (hfg r hr).trans (mul_comm _ _))

private lemma exists_nonvanishing_global_conormal {Y : Set (ProjSpace 8)}
    (hLG : HasSmoothLocalGenerators 8 counterSurface Y)
    (δ : ConormalDerivation CS (subvarietySet counterSurface Y))
    (p₀ : subvarietySet counterSurface Y) :
    ∃ (τ : GlobalConormal Y) (L₀ : LocalGenerator 8 counterSurface Y) (_ : p₀.1 ∈ L₀.dom)
      (V : Set counterSurface) (hV : CS.topo.IsOpen V) (hsub : V ⊆ L₀.dom) (_ : p₀.1 ∈ V)
      (a : counterSurface → ℂ) (ha : CS.isReg V a),
      a p₀.1 ≠ 0 ∧
      ∀ (q : subvarietySet counterSurface Y) (hq : q.1 ∈ V),
        τ.val q = Ideal.Quotient.mk ((idealStalk CS (subvarietySet counterSurface Y) q.1) ^ 2)
          (mkStalk CS hV hq a ha * mkStalk CS L₀.isOpen_dom (hsub hq) L₀.gen L₀.isReg_gen) := by
  let Z := subvarietySet counterSurface Y
  rcases build_factor_conormal δ 0 with ⟨τ₀, hτ₀2, hτ₀1⟩
  rcases build_factor_conormal δ 1 with ⟨τ₁, hτ₁2, hτ₁1⟩
  let span01 : Set (InfStalk CS Z 2 p₀.1) :=
    { d | ∃ α β : regStalk CS p₀.1,
      d = rScale (Y := Y) p₀.1 α (τ₀.val p₀) + rScale (Y := Y) p₀.1 β (τ₁.val p₀) }
  have hsp_zero : (0 : InfStalk CS Z 2 p₀.1) ∈ span01 :=
    ⟨0, 0, by rw [rScale_zero (Y := Y), rScale_zero (Y := Y), add_zero]⟩
  have hsp_add : ∀ {d₁ d₂}, d₁ ∈ span01 → d₂ ∈ span01 → d₁ + d₂ ∈ span01 := by
    rintro _ _ ⟨α₁, β₁, rfl⟩ ⟨α₂, β₂, rfl⟩
    exact ⟨α₁ + α₂, β₁ + β₂, by rw [rScale_add_left (Y := Y), rScale_add_left (Y := Y)]; ring⟩
  have hsp_scale : ∀ (c : regStalk CS p₀.1) {d},
      d ∈ span01 → rScale (Y := Y) p₀.1 c d ∈ span01 := by
    rintro c _ ⟨α, β, rfl⟩
    exact ⟨c * α, c * β,
      by rw [rScale_add_right (Y := Y), rScale_mul (Y := Y), rScale_mul (Y := Y)]⟩
  have hfactor_chart : ∀ side : Fin 2, ∃ (a : Fin 3) (ha : p₀.1 ∈ factorOpen side a),
      ∀ r : Fin 2,
        (δ.app _ (factorOpen_isOpen side a) (factorCoord side (a.succAbove r) a)
          (factorCoord_isReg side (a.succAbove r) a)).1 ⟨p₀, ha⟩ ∈ span01 := fun side => by
    by_cases h2 : p₀.1 ∈ factorOpen side 2
    · refine ⟨2, h2, fun r => ?_⟩
      fin_cases side <;> fin_cases r
      · rcases (hτ₀2 p₀ h2).1 with ⟨c, hc⟩
        exact ⟨c, 0, hc.trans (by rw [rScale_zero (Y := Y), add_zero])⟩
      · rcases (hτ₀2 p₀ h2).2 with ⟨c, hc⟩
        exact ⟨c, 0, hc.trans (by rw [rScale_zero (Y := Y), add_zero])⟩
      · rcases (hτ₁2 p₀ h2).1 with ⟨c, hc⟩
        exact ⟨0, c, hc.trans (by rw [rScale_zero (Y := Y), zero_add])⟩
      · rcases (hτ₁2 p₀ h2).2 with ⟨c, hc⟩
        exact ⟨0, c, hc.trans (by rw [rScale_zero (Y := Y), zero_add])⟩
    · let p := if side = 0 then csFst p₀.1 else csSnd p₀.1
      have hpE : p ∈ ellCurve := factorPt_mem side _
      have h1 : p₀.1 ∈ factorOpen side 1 := (ellCurve_chart_cover hpE).resolve_left h2
      have hnz : 1 + 2 * factorCoord side 0 1 p₀.1 * factorCoord side 2 1 p₀.1 ≠ 0 := by
        have hw0 : factorCoord side 2 1 p₀.1 = 0 := by
          have hp20 : p.rep 2 = 0 := Classical.not_not.mp h2
          change p.rep 2 / p.rep 1 = 0; rw [hp20, zero_div]
        rw [hw0]; norm_num
      refine ⟨1, h1, fun r => ?_⟩
      fin_cases side <;> fin_cases r
      · rcases (hτ₀1 p₀ h1 hnz).1 with ⟨c, hc⟩
        exact ⟨c, 0, hc.trans (by rw [rScale_zero (Y := Y), add_zero])⟩
      · rcases (hτ₀1 p₀ h1 hnz).2 with ⟨c, hc⟩
        exact ⟨c, 0, hc.trans (by rw [rScale_zero (Y := Y), add_zero])⟩
      · rcases (hτ₁1 p₀ h1 hnz).1 with ⟨c, hc⟩
        exact ⟨0, c, hc.trans (by rw [rScale_zero (Y := Y), zero_add])⟩
      · rcases (hτ₁1 p₀ h1 hnz).2 with ⟨c, hc⟩
        exact ⟨0, c, hc.trans (by rw [rScale_zero (Y := Y), zero_add])⟩
  rcases hfactor_chart 0 with ⟨a₁, ha₁, hda₁⟩
  rcases hfactor_chart 1 with ⟨a₂, ha₂, hda₂⟩
  let i₀ := segreIdx a₁ a₂
  let Ui : Set counterSurface := Subtype.val ⁻¹' stdChart 8 i₀
  have hUi : CS.topo.IsOpen Ui :=
    @isOpen_induced _ _ (projZariski 8) Subtype.val _ (stdChart_isOpen 8 i₀)
  have hpUi : p₀.1 ∈ Ui := show p₀.1.1 ∈ stdChart 8 (segreIdx a₁ a₂) from
    cs_segre p₀.1 ▸ (segreMap_mem_stdChart _ _ a₁ a₂).mpr ⟨ha₁, ha₂⟩
  have hsub1 : Ui ⊆ factorOpen 0 a₁ := fun r hr => by
    have hr' : r.1 ∈ stdChart 8 (segreIdx a₁ a₂) := hr
    rw [← cs_segre r] at hr'; exact ((segreMap_mem_stdChart _ _ a₁ a₂).mp hr').1
  have hsub2 : Ui ⊆ factorOpen 1 a₂ := fun r hr => by
    have hr' : r.1 ∈ stdChart 8 (segreIdx a₁ a₂) := hr
    rw [← cs_segre r] at hr'; exact ((segreMap_mem_stdChart _ _ a₁ a₂).mp hr').2
  have hpoly_span : ∀ P : MvPolynomial (Fin 8) ℂ,
      (δ.app Ui hUi (fun r => MvPolynomial.eval (toAffine 8 i₀ r.1) P)
        (affinePoly_isProjReg counterSurface i₀ P)).1 ⟨p₀, hpUi⟩ ∈ span01 := by
    intro P; induction P using MvPolynomial.induction_on with
    | C c =>
      have he := (deriv_at_eq_of_eqOn δ hUi
        (affinePoly_isProjReg counterSurface i₀ (MvPolynomial.C c)) (CS.isReg_const Ui c)
        (fun _ _ => MvPolynomial.eval_C c) ⟨p₀, hpUi⟩).trans (δ.map_const Ui hUi c ⟨p₀, hpUi⟩)
      exact he.symm ▸ hsp_zero
    | add P₁ P₂ i1 i2 =>
      have h1 := affinePoly_isProjReg counterSurface i₀ P₁
      have h2 := affinePoly_isProjReg counterSurface i₀ P₂
      have he := (deriv_at_eq_of_eqOn δ hUi
        (affinePoly_isProjReg counterSurface i₀ (P₁ + P₂))
        (CS.isReg_add Ui _ _ h1 h2) (fun _ _ => map_add _ _ _) ⟨p₀, hpUi⟩).trans
        (δ.map_add Ui hUi _ _ h1 h2 ⟨p₀, hpUi⟩)
      exact he.symm ▸ hsp_add i1 i2
    | mul_X P j ih =>
      have h1 := affinePoly_isProjReg counterSurface i₀ P
      have h2 := affinePoly_isProjReg counterSurface i₀ (MvPolynomial.X j)
      have he := (deriv_at_eq_of_eqOn δ hUi
        (affinePoly_isProjReg counterSurface i₀ (P * MvPolynomial.X j))
        (CS.isReg_mul Ui _ _ h1 h2) (fun _ _ => map_mul _ _ _) ⟨p₀, hpUi⟩).trans
        (deriv_at_mul δ hUi h1 h2 ⟨p₀, hpUi⟩)
      refine he.symm ▸ ?_
      refine hsp_add (hsp_scale _ ?_) (hsp_scale _ ih)
      let k := i₀.succAbove j
      have hki : k ≠ i₀ := i₀.succAbove_ne j
      let a := segreFst k; let b := segreSnd k
      have hk : segreIdx a b = k := segreIdx_eta k
      by_cases ha : a = a₁
      · have hb : b ≠ a₂ := fun hb => hki (by rw [← hk, ha, hb])
        let s : Fin 2 := idxPred a₂ b hb
        have hbs : a₂.succAbove s = b := succAbove_idxPred _ b hb
        refine ((deriv_at_eq_of_eqOn δ hUi h2
          (CS.isReg_mono _ Ui _ hsub2 (factorCoord_isReg 1 (a₂.succAbove s) a₂))
          (fun r hr => by
            have hr8 : r.1 ∈ stdChart 8 i₀ := hr
            have ⟨h1, h2⟩ := (segreMap_mem_stdChart _ _ a₁ a₂).mp ((cs_segre r).symm ▸ hr8)
            have h1' : (csFst r).rep a₁ ≠ 0 := h1
            have h2' : (csSnd r).rep a₂ ≠ 0 := h2
            rcases segreMap_rep_scale (csFst r) (csSnd r) with ⟨c, hc, hrep⟩
            rw [MvPolynomial.eval_X]
            change r.1.rep (i₀.succAbove j) / r.1.rep i₀ =
              (csSnd r).rep (a₂.succAbove s) / (csSnd r).rep a₂
            have hij : i₀.succAbove j = segreIdx a₁ (a₂.succAbove s) := by rw [hbs, ← ha, hk]
            rw [hij, show i₀ = segreIdx a₁ a₂ from rfl, ← cs_segre r, hrep, hrep]
            field_simp [hc, h1', h2']) ⟨p₀, hpUi⟩).trans
          (δ.map_res _ Ui _ hUi hsub2 _ _ ⟨p₀, hpUi⟩)).symm ▸ hda₂ s
      · let r' : Fin 2 := idxPred a₁ a ha
        have har : a₁.succAbove r' = a := succAbove_idxPred _ a ha
        by_cases hb : b = a₂
        · refine ((deriv_at_eq_of_eqOn δ hUi h2
            (CS.isReg_mono _ Ui _ hsub1 (factorCoord_isReg 0 (a₁.succAbove r') a₁))
            (fun r hr => by
              have hr8 : r.1 ∈ stdChart 8 i₀ := hr
              have ⟨h1, h2⟩ := (segreMap_mem_stdChart _ _ a₁ a₂).mp ((cs_segre r).symm ▸ hr8)
              have h1' : (csFst r).rep a₁ ≠ 0 := h1
              have h2' : (csSnd r).rep a₂ ≠ 0 := h2
              rcases segreMap_rep_scale (csFst r) (csSnd r) with ⟨c, hc, hrep⟩
              rw [MvPolynomial.eval_X]
              change r.1.rep (i₀.succAbove j) / r.1.rep i₀ =
                (csFst r).rep (a₁.succAbove r') / (csFst r).rep a₁
              have hij : i₀.succAbove j = segreIdx (a₁.succAbove r') a₂ := by rw [har, ← hb, hk]
              rw [hij, show i₀ = segreIdx a₁ a₂ from rfl, ← cs_segre r, hrep, hrep]
              field_simp [hc, h1', h2']) ⟨p₀, hpUi⟩).trans
            (δ.map_res _ Ui _ hUi hsub1 _ _ ⟨p₀, hpUi⟩)).symm ▸ hda₁ r'
        · let s : Fin 2 := idxPred a₂ b hb
          have hbs : a₂.succAbove s = b := succAbove_idxPred _ b hb
          have hf1 := CS.isReg_mono _ Ui _ hsub1 (factorCoord_isReg 0 (a₁.succAbove r') a₁)
          have hf2 := CS.isReg_mono _ Ui _ hsub2 (factorCoord_isReg 1 (a₂.succAbove s) a₂)
          have hcr := (deriv_at_eq_of_eqOn δ hUi h2 (CS.isReg_mul Ui _ _ hf1 hf2)
            (fun r hr => by
              have hr8 : r.1 ∈ stdChart 8 i₀ := hr
              have ⟨h1, h2⟩ := (segreMap_mem_stdChart _ _ a₁ a₂).mp ((cs_segre r).symm ▸ hr8)
              have h1' : (csFst r).rep a₁ ≠ 0 := h1
              have h2' : (csSnd r).rep a₂ ≠ 0 := h2
              rcases segreMap_rep_scale (csFst r) (csSnd r) with ⟨c, hc, hrep⟩
              rw [MvPolynomial.eval_X]
              change r.1.rep (i₀.succAbove j) / r.1.rep i₀ =
                ((csFst r).rep (a₁.succAbove r') / (csFst r).rep a₁) *
                ((csSnd r).rep (a₂.succAbove s) / (csSnd r).rep a₂)
              have hij : i₀.succAbove j = segreIdx (a₁.succAbove r') (a₂.succAbove s) := by
                rw [har, hbs, hk]
              rw [hij, show i₀ = segreIdx a₁ a₂ from rfl, ← cs_segre r, hrep, hrep]
              field_simp [hc, h1', h2']) ⟨p₀, hpUi⟩).trans
            (deriv_at_mul δ hUi hf1 hf2 ⟨p₀, hpUi⟩)
          have hr1 := δ.map_res (factorOpen 0 a₁) Ui (factorOpen_isOpen 0 a₁) hUi hsub1
            (factorCoord 0 (a₁.succAbove r') a₁)
            (factorCoord_isReg 0 (a₁.succAbove r') a₁) ⟨p₀, hpUi⟩
          have hr2 := δ.map_res (factorOpen 1 a₂) Ui (factorOpen_isOpen 1 a₂) hUi hsub2
            (factorCoord 1 (a₂.succAbove s) a₂)
            (factorCoord_isReg 1 (a₂.succAbove s) a₂) ⟨p₀, hpUi⟩
          exact hcr.symm ▸ hsp_add (hsp_scale _ (hr2.symm ▸ hda₂ s))
            (hsp_scale _ (hr1.symm ▸ hda₁ r'))
  rcases hLG p₀ with ⟨L₀, hpL₀, hsm₀⟩
  rcases projReg_local_affineFrac L₀.isOpen_dom L₀.isReg_gen hpUi hpL₀ with
    ⟨A, B, C, hB, hC, hBCsub, hBCeq⟩
  let UBC : Set counterSurface := Subtype.val ⁻¹' affineBasicOpen i₀ (B * C)
  have hUBC : CS.topo.IsOpen UBC :=
    @isOpen_induced _ _ (projZariski 8) Subtype.val _ (affineBasicOpen_isOpen i₀ (B * C))
  have hpUBC : p₀.1 ∈ UBC := ⟨hpUi, by rw [map_mul]; exact mul_ne_zero hB hC⟩
  have hUBC_L : UBC ⊆ L₀.dom := fun r hr => hBCsub ⟨hr.1, right_ne_zero_of_mul (by
    have hbc : MvPolynomial.eval (toAffine 8 i₀ r.1) (B * C) ≠ 0 := hr.2
    rwa [map_mul] at hbc)⟩
  have hLspan : (δ.app L₀.dom L₀.isOpen_dom L₀.gen L₀.isReg_gen).1 ⟨p₀, hpL₀⟩ ∈ span01 := by
    have hLres := CS.isReg_mono L₀.dom UBC L₀.gen hUBC_L L₀.isReg_gen
    have hBres := CS.isReg_mono Ui UBC _ (fun _ h => h.1) (affinePoly_isProjReg counterSurface i₀ B)
    have hLB := CS.isReg_mul UBC L₀.gen _ hLres hBres
    have hAreg := CS.isReg_mono Ui UBC _ (fun _ h => h.1) (affinePoly_isProjReg counterSurface i₀ A)
    have he := deriv_at_eq_of_eqOn δ hUBC hLB hAreg (fun r hr => by
      change L₀.gen r * MvPolynomial.eval (toAffine 8 i₀ r.1) B = _
      have hbc : MvPolynomial.eval (toAffine 8 i₀ r.1) (B * C) ≠ 0 := hr.2
      rw [map_mul] at hbc
      rw [hBCeq r hr, div_mul_cancel₀ _ (left_ne_zero_of_mul hbc)]) ⟨p₀, hpUBC⟩
    have he_mul := deriv_at_mul δ hUBC hLres hBres ⟨p₀, hpUBC⟩
    have he_z : rScale p₀.1 (mkStalk CS hUBC hpUBC L₀.gen hLres)
        ((δ.app UBC hUBC _ hBres).1 ⟨p₀, hpUBC⟩) = 0 :=
      rScale_vanish hUBC hLres (fun r ⟨hr, hrY⟩ => L₀.vanish r ⟨hUBC_L hr, hrY⟩) hpUBC
        (δ.in_ker UBC hUBC _ hBres ⟨p₀, hpUBC⟩)
    have he_L := δ.map_res L₀.dom UBC L₀.isOpen_dom hUBC hUBC_L L₀.gen L₀.isReg_gen ⟨p₀, hpUBC⟩
    have he_A := δ.map_res Ui UBC hUi hUBC (fun _ h => h.1) _
      (affinePoly_isProjReg counterSurface i₀ A) ⟨p₀, hpUBC⟩
    have he' : rScale p₀.1 (mkStalk CS hUBC hpUBC _ hBres)
        ((δ.app L₀.dom L₀.isOpen_dom L₀.gen L₀.isReg_gen).1 ⟨p₀, hpL₀⟩) =
        (δ.app Ui hUi _ (affinePoly_isProjReg counterSurface i₀ A)).1 ⟨p₀, hpUi⟩ := by
      have h1 := he_mul.symm.trans (he.trans he_A)
      have h2 : rScale p₀.1 (mkStalk CS hUBC hpUBC _ hBres)
          ((δ.app UBC hUBC L₀.gen hLres).1 ⟨p₀, hpUBC⟩) =
          rScale p₀.1 (mkStalk CS hUBC hpUBC L₀.gen hLres)
            ((δ.app UBC hUBC _ hBres).1 ⟨p₀, hpUBC⟩) +
          rScale p₀.1 (mkStalk CS hUBC hpUBC _ hBres)
            ((δ.app UBC hUBC L₀.gen hLres).1 ⟨p₀, hpUBC⟩) := by
        rw [he_z, zero_add]
      exact (congrArg (rScale p₀.1 (mkStalk CS hUBC hpUBC _ hBres)) he_L.symm).trans
        (h2.trans h1)
    clear he; rename' he' => he
    have hBnz : evalStalk CS p₀.1 (mkStalk CS hUBC hpUBC _ hBres) ≠ 0 := hB
    have hm := congrArg (rScale p₀.1 (csStalkInv hBnz)) he
    rw [← rScale_mul, csStalkInv_mul hBnz, rScale_one] at hm
    rw [hm]; exact hsp_scale _ (hpoly_span A)
  rcases hLspan with ⟨α, β, hαβ⟩
  rw [δ.map_vanish L₀.dom L₀.isOpen_dom L₀.gen L₀.isReg_gen L₀.vanish ⟨p₀, hpL₀⟩] at hαβ
  rcases conormal_local_coeff τ₀ L₀ p₀ hpL₀ with ⟨V₀, hV₀, hs₀, hpV₀, a₀, ha₀, he₀⟩
  rcases conormal_local_coeff τ₁ L₀ p₀ hpL₀ with ⟨V₁, hV₁, hs₁, hpV₁, a₁', ha₁', he₁⟩
  by_cases h0 : a₀ p₀.1 ≠ 0
  · exact ⟨τ₀, L₀, hpL₀, V₀, hV₀, hs₀, hpV₀, a₀, ha₀, h0, he₀⟩
  · have ha₀0 : a₀ p₀.1 = 0 := Classical.not_not.mp h0
    have h1 : a₁' p₀.1 ≠ 0 := by
      intro ha₁0
      rw [he₀ p₀ hpV₀, he₁ p₀ hpV₁] at hαβ
      dsimp only [rScale] at hαβ
      rw [← map_mul, ← map_mul, ← map_add] at hαβ
      have hmem := Ideal.Quotient.eq.mp hαβ
      let gSt := mkStalk CS L₀.isOpen_dom hpL₀ L₀.gen L₀.isReg_gen
      let w : regStalk CS p₀.1 :=
        1 - (α * mkStalk CS hV₀ hpV₀ a₀ ha₀ + β * mkStalk CS hV₁ hpV₁ a₁' ha₁')
      have hfac : gSt - (α * (mkStalk CS hV₀ hpV₀ a₀ ha₀ * gSt) +
          β * (mkStalk CS hV₁ hpV₁ a₁' ha₁' * gSt)) = w * gSt := by
        dsimp only [w, gSt]; ring
      rw [hfac] at hmem
      have hwnz : evalStalk CS p₀.1 w ≠ 0 := by
        dsimp only [w]
        rw [evalStalk_sub CS p₀.1, evalStalk_one CS p₀.1, evalStalk_add CS p₀.1,
          evalStalk_mul CS p₀.1, evalStalk_mul CS p₀.1,
          evalStalk_mkStalk CS hV₀ hpV₀ a₀ ha₀, evalStalk_mkStalk CS hV₁ hpV₁ a₁' ha₁',
          ha₀0, ha₁0, mul_zero, mul_zero, add_zero, sub_zero]
        exact one_ne_zero
      have hgsq := Ideal.mul_mem_left ((idealStalk CS Z p₀.1) ^ 2) (csStalkInv hwnz) hmem
      rw [← mul_assoc, csStalkInv_mul hwnz, one_mul] at hgsq
      rcases (hsm₀ p₀.1 hpL₀ p₀.2).2 with ⟨D₀, hD₀⟩
      exact gen_not_mem_ideal_sq L₀ hpL₀ p₀.2 hD₀ hgsq
    exact ⟨τ₁, L₀, hpL₀, V₁, hV₁, hs₁, hpV₁, a₁', ha₁', h1, he₁⟩

end EllipticProductSurface

section AmpleObstructionAndDisproof

open OMA.S_mo_383711 Set

private abbrev NzVec : Type := { v : Fin 9 → ℂ // v ≠ 0 }

private noncomputable def projMk (v : NzVec) : ProjSpace 8 :=
  Projectivization.mk ℂ v.1 v.2

private noncomputable abbrev eucProj : TopologicalSpace (ProjSpace 8) :=
  TopologicalSpace.coinduced projMk inferInstance

private lemma projMk_cont : @Continuous NzVec (ProjSpace 8) inferInstance eucProj projMk :=
  continuous_coinduced_rng

private lemma eucProj_isCompact_univ : @IsCompact (ProjSpace 8) eucProj univ := by
  let _ : TopologicalSpace (ProjSpace 8) := eucProj
  let S : Set (Fin 9 → ℂ) := Metric.sphere 0 1
  have hSc : IsCompact S := isCompact_sphere (0 : Fin 9 → ℂ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let f : S → ProjSpace 8 := fun v => projMk ⟨v.1, fun h => by
    have hv := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at hv; norm_num at hv⟩
  have hsnz : ∀ x : S, x.1 ≠ 0 := fun x h0 => by
    have h1 := mem_sphere_zero_iff_norm.mp x.2; rw [h0, norm_zero] at h1; norm_num at h1
  have hf : Continuous f := projMk_cont.comp (Continuous.subtype_mk continuous_subtype_val hsnz)
  have hsurj : f '' univ = univ := by
    ext p; simp only [mem_image, mem_univ, true_and, iff_true]
    have hn : ‖p.rep‖ ≠ 0 := norm_ne_zero_iff.mpr (Projectivization.rep_nonzero p)
    let w : Fin 9 → ℂ := ((‖p.rep‖ : ℂ)⁻¹) • p.rep
    have hw : w ∈ S := by
      rw [mem_sphere_zero_iff_norm]
      simp only [w, norm_smul, norm_inv, Complex.norm_real, norm_norm]
      exact inv_mul_cancel₀ hn
    refine ⟨⟨w, hw⟩, ?_⟩
    dsimp only [f, projMk, w]
    conv_rhs => rw [← Projectivization.mk_rep p]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨(Units.mk0 (‖p.rep‖ : ℂ) (Complex.ofReal_ne_zero.mpr hn))⁻¹, rfl⟩
  rw [← hsurj]; exact isCompact_univ.image hf

private lemma eucProj_isClosed_of_zariski {Z : Set (ProjSpace 8)}
    (hZ : @IsClosed (ProjSpace 8) (projZariski 8) Z) :
    @IsClosed (ProjSpace 8) eucProj Z := by
  rcases (projZariski_isClosed_iff Z).mp hZ with ⟨S, hS, rfl⟩
  let _ : TopologicalSpace (ProjSpace 8) := eucProj
  rw [isClosed_coinduced]
  have heq : projMk ⁻¹' { p | ∀ q ∈ S, vanishesAt q.2 p } =
      ⋂ q ∈ S, { v : NzVec | MvPolynomial.eval v.1 q.2 = 0 } := by
    ext v; simp only [mem_preimage, mem_iInter, projMk]
    exact forall₂_congr fun q hq => vanishesAt_mk (hS q hq) v.2
  rw [heq]
  exact isClosed_biInter fun q _ => isClosed_eq
    ((continuous_iff_continuousAt.mpr fun z =>
      (mvPoly_hasStrictFDerivAt q.2 z).continuousAt).comp continuous_subtype_val)
    continuous_const

private lemma eucProj_isOpen_of_zariski {U : Set (ProjSpace 8)}
    (hU : (projZariski 8).IsOpen U) : eucProj.IsOpen U := by
  have hcl : @IsClosed (ProjSpace 8) (projZariski 8) Uᶜ :=
    (@isClosed_compl_iff (ProjSpace 8) (projZariski 8) U).mpr hU
  let _ : TopologicalSpace (ProjSpace 8) := eucProj
  have ho : IsOpen Uᶜᶜ := (eucProj_isClosed_of_zariski hcl).isOpen_compl
  rwa [compl_compl] at ho

private lemma eucProj_fromAffine_cont (i : Fin 9) :
    @Continuous (Fin 8 → ℂ) (ProjSpace 8) inferInstance eucProj (fromAffine 8 i) := by
  let _ : TopologicalSpace (ProjSpace 8) := eucProj
  have hcv : Continuous (fun y : Fin 8 → ℂ => @affineVec 8 i y) := by
    refine continuous_pi fun k => ?_
    refine Fin.succAboveCases i ?_ ?_ k
    · have h : (fun y : Fin 8 → ℂ => @affineVec 8 i y i) = fun _ => 1 :=
        funext fun y => by simp [affineVec]
      rw [h]; exact continuous_const
    · intro j
      have h : (fun y : Fin 8 → ℂ => @affineVec 8 i y (i.succAbove j)) = fun y => y j :=
        funext fun y => by simp [affineVec]
      rw [h]; exact continuous_apply j
  exact projMk_cont.comp (Continuous.subtype_mk hcv (fun y => @affineVec_ne_zero 8 i y))

private lemma eucProj_toAffine_preimage_open (i : Fin 9) {O : Set (Fin 8 → ℂ)} (hO : IsOpen O) :
    eucProj.IsOpen { p ∈ stdChart 8 i | toAffine 8 i p ∈ O } := by
  change IsOpen (projMk ⁻¹' { p ∈ stdChart 8 i | toAffine 8 i p ∈ O })
  have heq : projMk ⁻¹' { p ∈ stdChart 8 i | toAffine 8 i p ∈ O } =
      { v : NzVec | v.1 i ≠ 0 ∧ (fun j : Fin 8 => v.1 (i.succAbove j) / v.1 i) ∈ O } := by
    ext v
    change (Projectivization.mk ℂ v.1 v.2 ∈ stdChart 8 i ∧
      toAffine 8 i (Projectivization.mk ℂ v.1 v.2) ∈ O) ↔
      v.1 i ≠ 0 ∧ (fun j : Fin 8 => v.1 (i.succAbove j) / v.1 i) ∈ O
    rcases (Projectivization.mk_eq_mk_iff ℂ _ _
      (Projectivization.rep_nonzero (Projectivization.mk ℂ v.1 v.2)) v.2).mp
      (Projectivization.mk_rep (Projectivization.mk ℂ v.1 v.2)) with ⟨u, hu⟩
    have hi : (Projectivization.mk ℂ v.1 v.2).rep i ≠ 0 ↔ v.1 i ≠ 0 := by
      have h := congrFun hu i
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h
      rw [← h, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨u.ne_zero, h⟩⟩
    by_cases hvi : v.1 i = 0
    · have hni : ¬ (Projectivization.mk ℂ v.1 v.2).rep i ≠ 0 := fun h => hi.mp h hvi
      exact ⟨fun h => False.elim (hni h.1), fun h => False.elim (h.1 hvi)⟩
    · have hta : toAffine 8 i (Projectivization.mk ℂ v.1 v.2) =
          fun j => v.1 (i.succAbove j) / v.1 i := funext fun j => by
        have h1 := congrFun hu (i.succAbove j)
        have h2 := congrFun hu i
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h1 h2
        dsimp only [toAffine]; rw [← h1, ← h2, mul_div_mul_left _ _ u.ne_zero]
      rw [hta]; exact and_congr_left' hi
  rw [heq]
  let U0 : Set NzVec := { v : NzVec | v.1 i ≠ 0 }
  have hU0 : IsOpen U0 := isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  let g : U0 → (Fin 8 → ℂ) := fun v j => v.1.1 (i.succAbove j) / v.1.1 i
  have hg : Continuous g := continuous_pi fun j =>
    (((continuous_apply (i.succAbove j)).comp continuous_subtype_val).comp
      continuous_subtype_val).div
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val)
      (fun v => v.2)
  have heq2 : { v : NzVec | v.1 i ≠ 0 ∧ (fun j : Fin 8 => v.1 (i.succAbove j) / v.1 i) ∈ O } =
      Subtype.val '' (g ⁻¹' O) := by
    ext v; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨v, h1⟩, h2, rfl⟩
    · rintro ⟨⟨_, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩
  rw [heq2]; exact hU0.isOpenMap_subtype_val _ (hO.preimage hg)

private lemma csReg_eucContinuousAt {V : Set counterSurface} (hV : CS.topo.IsOpen V)
    {f : counterSurface → ℂ} (hf : CS.isReg V f) {p : counterSurface} (hpV : p ∈ V) :
    @ContinuousAt counterSurface ℂ (TopologicalSpace.induced Subtype.val eucProj) inferInstance
      f p := by
  have ⟨i, hpi⟩ : ∃ i : Fin 9, p.1 ∈ stdChart 8 i := by
    by_contra h
    exact Projectivization.rep_nonzero p.1
      (funext fun i => Classical.not_not.mp (not_exists.mp h i))
  rcases projReg_local_affineFrac hV hf hpi hpV with ⟨A, B, C, hB, hC, _, heq⟩
  let _ : TopologicalSpace (ProjSpace 8) := eucProj
  have hpbc : MvPolynomial.eval (toAffine 8 i p.1) (B * C) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hB hC
  let W : Set (Fin 8 → ℂ) := { y | MvPolynomial.eval y (B * C) ≠ 0 }
  have hW : IsOpen W := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun z => (mvPoly_hasStrictFDerivAt (B * C) z).continuousAt)
  let g : W → ℂ := fun y => MvPolynomial.eval y.1 A / MvPolynomial.eval y.1 B
  have hg : Continuous g :=
    ((continuous_iff_continuousAt.mpr fun z =>
      (mvPoly_hasStrictFDerivAt A z).continuousAt).comp continuous_subtype_val).div
      ((continuous_iff_continuousAt.mpr fun z =>
        (mvPoly_hasStrictFDerivAt B z).continuousAt).comp continuous_subtype_val)
      (fun y => left_ne_zero_of_mul (by
        have hy : MvPolynomial.eval y.1 (B * C) ≠ 0 := y.2
        rwa [map_mul] at hy))
  rw [continuousAt_def]
  intro M hM
  rcases mem_nhds_iff.mp hM with ⟨O, hOM, hO, hfpO⟩
  have hWO : IsOpen { y : Fin 8 → ℂ | MvPolynomial.eval y (B * C) ≠ 0 ∧
      MvPolynomial.eval y A / MvPolynomial.eval y B ∈ O } := by
    have heqW : { y : Fin 8 → ℂ | MvPolynomial.eval y (B * C) ≠ 0 ∧
        MvPolynomial.eval y A / MvPolynomial.eval y B ∈ O } =
        Subtype.val '' (g ⁻¹' O) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2, rfl⟩
      · rintro ⟨⟨_, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩
    rw [heqW]; exact hW.isOpenMap_subtype_val _ (hO.preimage hg)
  have hGo : @IsOpen counterSurface (TopologicalSpace.induced Subtype.val eucProj)
      (Subtype.val ⁻¹' { q ∈ stdChart 8 i |
        MvPolynomial.eval (toAffine 8 i q) (B * C) ≠ 0 ∧
        MvPolynomial.eval (toAffine 8 i q) A / MvPolynomial.eval (toAffine 8 i q) B ∈ O }) :=
    isOpen_induced (eucProj_toAffine_preimage_open i hWO)
  have hpO : MvPolynomial.eval (toAffine 8 i p.1) A / MvPolynomial.eval (toAffine 8 i p.1) B ∈ O :=
    heq p ⟨hpi, hpbc⟩ ▸ hfpO
  exact Filter.mem_of_superset (hGo.mem_nhds ⟨hpi, hpbc, hpO⟩)
    (fun q ⟨hqi, hqbc, hqO⟩ => hOM ((heq q ⟨hqi, hqbc⟩).symm ▸ hqO))

private lemma csReg_holomorphic_comp {V : Set counterSurface} (hV : CS.topo.IsOpen V)
    {f : counterSurface → ℂ} (hf : CS.isReg V f)
    {i : Fin 9} {ε : ℝ} {γ : ℂ → Fin 8 → ℂ} (hε : 0 < ε)
    (hγ : DifferentiableOn ℂ γ (Metric.ball 0 ε))
    (hγX : ∀ z ∈ Metric.ball (0 : ℂ) ε, fromAffine 8 i (γ z) ∈ counterSurface)
    (h0V : (⟨fromAffine 8 i (γ 0), hγX 0 (Metric.mem_ball_self hε)⟩ : counterSurface) ∈ V) :
    ∃ (ε' : ℝ) (hle : ε' ≤ ε), 0 < ε' ∧
      (∀ (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ε'),
        (⟨fromAffine 8 i (γ z), hγX z (Metric.ball_subset_ball hle hz)⟩ :
          counterSurface) ∈ V) ∧
      DifferentiableOn ℂ (fun z =>
        @dite ℂ (z ∈ Metric.ball (0 : ℂ) ε) (Classical.propDecidable _)
          (fun hz => f ⟨fromAffine 8 i (γ z), hγX z hz⟩) (fun _ => 0))
        (Metric.ball 0 ε') := by
  have hpi : fromAffine 8 i (γ 0) ∈ stdChart 8 i := fromAffine_mem_stdChart 8 i (γ 0)
  rcases projReg_local_affineFrac hV hf hpi h0V with ⟨A, B, C, hB, hC, hsub, heq⟩
  rw [toAffine_fromAffine] at hB hC
  have hγ0 : ContinuousAt γ 0 :=
    (hγ.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).continuousAt
  have hbc_cont : Continuous (fun y : Fin 8 → ℂ => MvPolynomial.eval y (B * C)) :=
    continuous_iff_continuousAt.mpr fun z => (mvPoly_hasStrictFDerivAt (B * C) z).continuousAt
  have hbc0 : MvPolynomial.eval (γ 0) (B * C) ≠ 0 := by
    have hB0 : MvPolynomial.eval (γ 0) B ≠ 0 := by simpa only [toAffine_fromAffine] using hB
    have hC0 : MvPolynomial.eval (γ 0) C ≠ 0 := by simpa only [toAffine_fromAffine] using hC
    rw [map_mul]; exact mul_ne_zero hB0 hC0
  have hev : ∀ᶠ z : ℂ in nhds 0, MvPolynomial.eval (γ z) (B * C) ≠ 0 :=
    hγ0.eventually ((isOpen_ne.preimage hbc_cont).mem_nhds hbc0)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hδbc⟩
  let ε' := min ε δ
  have hle : ε' ≤ ε := min_le_left ε δ
  have hpoly_diff : ∀ P : MvPolynomial (Fin 8) ℂ, ∀ z ∈ Metric.ball (0 : ℂ) ε',
      DifferentiableAt ℂ (fun w => MvPolynomial.eval (γ w) P) z := fun P z hz =>
    (mvPoly_hasStrictFDerivAt P (γ z)).differentiableAt.comp z
      (hγ.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hle hz)))
  refine ⟨ε', hle, lt_min hε hδ, fun z hz => hsub ⟨fromAffine_mem_stdChart 8 i (γ z), by
      rw [toAffine_fromAffine]
      have hbc := @hδbc z (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right ε δ))
      rw [map_mul] at hbc; exact right_ne_zero_of_mul hbc⟩, ?_⟩
  have hfrac : DifferentiableOn ℂ
      (fun w => MvPolynomial.eval (γ w) A / MvPolynomial.eval (γ w) B) (Metric.ball 0 ε') :=
    fun z hz => ((hpoly_diff A z hz).div (hpoly_diff B z hz)
      (left_ne_zero_of_mul (by
        simpa only [map_mul] using
          @hδbc z
            (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right ε δ))))).differentiableWithinAt
  refine hfrac.congr fun z hz => ?_
  have hzε : z ∈ Metric.ball (0 : ℂ) ε := Metric.ball_subset_ball hle hz
  rw [dif_pos hzε]
  have hbc : MvPolynomial.eval (γ z) (B * C) ≠ 0 :=
    @hδbc z (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right ε δ))
  simpa only [toAffine_fromAffine] using heq ⟨fromAffine 8 i (γ z), hγX z hzε⟩
    ⟨fromAffine_mem_stdChart 8 i (γ z), by rwa [toAffine_fromAffine]⟩

private lemma stalk_pow_reg {m : ℕ} {V : Set counterSurface}
    {g : counterSurface → ℂ} (hg : CS.isReg V g) :
    CS.isReg V (fun r => g r ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using CS.isReg_const V 1
  | succ m ihm =>
    have hm : CS.isReg V (fun r => g r ^ m * g r) := CS.isReg_mul V (fun r => g r ^ m) g ihm hg
    simpa only [pow_succ] using hm

private lemma mkStalk_pow_eq {m : ℕ} {V : Set counterSurface} (hV : CS.topo.IsOpen V)
    {q : counterSurface} (hq : q ∈ V) {g : counterSurface → ℂ} (hg : CS.isReg V g) :
    mkStalk CS hV hq (fun r => g r ^ m) (stalk_pow_reg hg) =
      (mkStalk CS hV hq g hg) ^ m := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    have hm : mkStalk CS hV hq (fun r => g r ^ m) (stalk_pow_reg hg) *
        mkStalk CS hV hq g hg =
        mkStalk CS hV hq (fun r => g r ^ (m + 1)) (stalk_pow_reg hg) := by
      rw [← mkStalk_mul_eq hV hq (stalk_pow_reg hg) hg]
      exact mkStalk_eq_of_eqOn CS hV hV hV hq hq hq
        (CS.isReg_mul V (fun r => g r ^ m) g (stalk_pow_reg hg) hg)
        (stalk_pow_reg hg) (fun r _ => (pow_succ (g r) m).symm)
    rw [pow_succ, ← ihm, hm]

private lemma globalSection_eval_scale {Y : Set (ProjSpace 8)} {m : ℕ}
    (s : GlobalSectionOMultiple 8 counterSurface Y m) (q : counterSurface)
    {t₁ t₂ : regStalk CS q}
    (ht₁ : t₁ ∈ idealStalk CS (subvarietySet counterSurface Y) q)
    (ht₂ : t₂ ∈ idealStalk CS (subvarietySet counterSurface Y) q)
    {u : regStalk CS q} (heq : t₁ = u * t₂) :
    evalStalk CS q (s.toMap q ⟨t₁ ^ m, Ideal.pow_mem_pow ht₁ m⟩) =
      (evalStalk CS q u) ^ m *
        evalStalk CS q (s.toMap q ⟨t₂ ^ m, Ideal.pow_mem_pow ht₂ m⟩) := by
  have hsm : (⟨t₁ ^ m, Ideal.pow_mem_pow ht₁ m⟩ :
      ((idealStalk CS (subvarietySet counterSurface Y) q) ^ m : Ideal (regStalk CS q))) =
      (u ^ m) • ⟨t₂ ^ m, Ideal.pow_mem_pow ht₂ m⟩ :=
    Subtype.ext (by change t₁ ^ m = u ^ m * t₂ ^ m; rw [heq, mul_pow])
  rw [hsm, map_smul, smul_eq_mul, evalStalk_mul CS q, evalStalk_pow CS q]

private lemma counterSurface_no_formal_ample_divisor :
    ¬ ∃ Y : Set (ProjSpace 8),
      IsSmoothDivisor 8 2 counterSurface Y ∧
      IsAmpleDivisor 8 counterSurface Y ∧
      Nonempty (FormalCompletionIso
        (varietySpace 8 counterSurface) (subvarietySet counterSurface Y)
        (normalBundleSpace 8 counterSurface Y) (zeroSection 8 counterSurface Y)) := by
  rintro ⟨Y, hY, ⟨m, _, N, s, φ, hφ_ci, hφ_rep⟩, ⟨Φ⟩⟩
  have hLG : HasSmoothLocalGenerators 8 counterSurface Y :=
    hasSmoothLocalGenerators_of_smoothDivisor counterSurface_isSmoothProjVariety hY
  let Z := subvarietySet counterSurface Y
  let δ : ConormalDerivation CS Z := conormalDerivation_of_formalIso hLG Φ
  rcases hY.2.2.2.2.1 with ⟨p₀raw, hp₀Y⟩
  let p₀ : Z := ⟨⟨p₀raw, hY.2.2.1 hp₀Y⟩, hp₀Y⟩
  rcases exists_nonvanishing_global_conormal hLG δ p₀ with
    ⟨τ, L₀, hpL₀, V₀, hV₀, hs₀, hpV₀, a₀, ha₀, ha₀_ne, he₀⟩
  let _ : TopologicalSpace (ProjSpace 8) := eucProj
  have hYcl : IsClosed Y := eucProj_isClosed_of_zariski hY.2.2.2.1
  let C : Set (ProjSpace 8) := connectedComponentIn Y p₀raw
  have hp₀C : p₀raw ∈ C := mem_connectedComponentIn hp₀Y
  have hCY : C ⊆ Y := connectedComponentIn_subset Y p₀raw
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCcl : IsClosed C := isClosed_of_closure_subset fun z hz =>
    IsPreconnected.subset_connectedComponentIn hCpre.closure
      (subset_closure (mem_connectedComponentIn hp₀Y))
      (closure_minimal hCY hYcl) hz
  have hCcomp : IsCompact C :=
    eucProj_isCompact_univ.of_isClosed_subset hCcl (subset_univ C)
  have ⟨i₀, hpi₀⟩ : ∃ i : Fin 9, p₀raw ∈ stdChart 8 i := by
    by_contra h
    exact Projectivization.rep_nonzero p₀raw
      (funext fun i => Classical.not_not.mp (not_exists.mp h i))
  rcases smoothDivisor_holomorphic_chart hY hp₀Y hpi₀ with
    ⟨ε₀, γ₀, hε₀, hγ₀_diff, hγ₀_0, hγ₀_ne, hγ₀_Y, _⟩
  let z₁ : ℂ := ((ε₀ / 2 : ℝ) : ℂ)
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) ε₀ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz₁_ne : z₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let q₀raw : ProjSpace 8 := fromAffine 8 i₀ (γ₀ z₁)
  have hq₀Y : q₀raw ∈ Y := (hγ₀_Y z₁ hz₁_ball).1
  have hq₀C : q₀raw ∈ C := by
    let curve : ℂ → ProjSpace 8 := fun z => fromAffine 8 i₀ (γ₀ z)
    have hcurve_cont : ContinuousOn curve (Metric.ball 0 ε₀) :=
      (eucProj_fromAffine_cont i₀).comp_continuousOn hγ₀_diff.continuousOn
    have himg_pre : IsPreconnected (curve '' Metric.ball 0 ε₀) :=
      (convex_ball (0 : ℂ) ε₀).isPreconnected.image curve hcurve_cont
    have himg_sub : curve '' Metric.ball 0 ε₀ ⊆ Y := by
      rintro _ ⟨z, hz, rfl⟩; exact (hγ₀_Y z hz).1
    have hp₀_img : p₀raw ∈ curve '' Metric.ball 0 ε₀ :=
      ⟨0, Metric.mem_ball_self hε₀, by dsimp [curve]; rw [hγ₀_0, fromAffine_toAffine i₀ hpi₀]⟩
    exact IsPreconnected.subset_connectedComponentIn himg_pre hp₀_img himg_sub
      ⟨z₁, hz₁_ball, rfl⟩
  have hqp_ne : q₀raw ≠ p₀raw := fun heq =>
    hγ₀_ne z₁ hz₁_ball hz₁_ne (by
      have h := congrArg (toAffine 8 i₀) heq
      rwa [toAffine_fromAffine] at h)
  let q₀ : Z := ⟨⟨q₀raw, hY.2.2.1 hq₀Y⟩, hq₀Y⟩
  have hgen_mem : ∀ (L : LocalGenerator 8 counterSurface Y) (r : counterSurface) (hr : r ∈ L.dom),
      mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen ∈ idealStalk CS Z r :=
    fun L r hr => ⟨L.dom, L.isOpen_dom, hr, L.gen, L.isReg_gen, L.vanish, rfl⟩
  let sEval (j : Fin (N + 1)) (L : LocalGenerator 8 counterSurface Y)
      (r : counterSurface) (hr : r ∈ L.dom) : ℂ :=
    evalStalk CS r ((s j).toMap r
      ⟨(mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen) ^ m,
        Ideal.pow_mem_pow (hgen_mem L r hr) m⟩)
  have hφ_L : ∀ (L : LocalGenerator 8 counterSurface Y) (r : Z) (hr : r.1 ∈ L.dom),
      ∃ hne : (fun j : Fin (N + 1) => sEval j L r.1 hr) ≠ 0,
        φ r.1 = Projectivization.mk ℂ _ hne := fun L r hr => by
    rcases hφ_rep r.1 with ⟨Vt, hVt, hrt, t, ht, htspan, htm, hne_t, hφt⟩
    have hL_in : mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen ∈
        Ideal.span {mkStalk CS hVt hrt t ht} := htspan ▸ hgen_mem L r.1 hr
    have ht_in : mkStalk CS hVt hrt t ht ∈
        Ideal.span {mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen} :=
      L.span_eq r.1 hr r.2 ▸ htm
    rw [Ideal.mem_span_singleton] at hL_in ht_in
    rcases hL_in with ⟨u, hu⟩
    rcases ht_in with ⟨v, hv⟩
    have huv : evalStalk CS r.1 u ≠ 0 := by
      intro hu0
      rcases hLG r with ⟨Lr, hrr, hsmr⟩
      rcases (hsmr r.1 hrr r.2).2 with ⟨D₀, hD₀⟩
      have hLr_in : mkStalk CS Lr.isOpen_dom hrr Lr.gen Lr.isReg_gen ∈
          Ideal.span {mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen} :=
        L.span_eq r.1 hr r.2 ▸ hgen_mem Lr r.1 hrr
      rw [Ideal.mem_span_singleton] at hLr_in
      rcases hLr_in with ⟨w, hw⟩
      have heq_w : mkStalk CS Lr.isOpen_dom hrr Lr.gen Lr.isReg_gen =
          (w * u * v) * mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen := by
        conv_lhs => rw [hw, hu, hv]
        ring
      have hd := congrArg D₀.1 heq_w
      have hwuv0 : evalStalk CS r.1 (w * u * v) = 0 := by
        rw [evalStalk_mul CS r.1, evalStalk_mul CS r.1, hu0, mul_zero, zero_mul]
      have hL0 : evalStalk CS r.1 (mkStalk CS L.isOpen_dom hr L.gen L.isReg_gen) = 0 :=
        L.vanish r.1 ⟨hr, r.2⟩
      rw [hD₀, D₀.2.2.2, hwuv0, hL0, zero_mul, zero_mul, add_zero] at hd
      exact one_ne_zero hd
    have hscale : (fun j => sEval j L r.1 hr) = (evalStalk CS r.1 u ^ m) •
        (fun j => evalStalk CS r.1 ((s j).toMap r.1
          ⟨(mkStalk CS hVt hrt t ht) ^ m, Ideal.pow_mem_pow htm m⟩)) :=
      funext fun j => globalSection_eval_scale (s j) r.1 (hgen_mem L r.1 hr) htm
        (by rw [hu, mul_comm])
    have hum : evalStalk CS r.1 u ^ m ≠ 0 := pow_ne_zero m huv
    refine ⟨by rw [hscale]; exact smul_ne_zero hum hne_t, ?_⟩
    rw [hφt, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (evalStalk CS r.1 u ^ m) hum)⁻¹, funext fun j => ?_⟩
    have hj : sEval j L r.1 hr = evalStalk CS r.1 u ^ m *
        evalStalk CS r.1 ((s j).toMap r.1
          ⟨(mkStalk CS hVt hrt t ht) ^ m, Ideal.pow_mem_pow htm m⟩) := congrFun hscale j
    change (evalStalk CS r.1 u ^ m)⁻¹ * sEval j L r.1 hr = _
    rw [hj, inv_mul_cancel_left₀ hum]
  rcases hLG q₀ with ⟨Lq, hqLq, _⟩
  rcases hφ_L L₀ p₀ hpL₀ with ⟨hne_p, hφp⟩
  rcases hφ_L Lq q₀ hqLq with ⟨hne_q, hφq⟩
  let vp : Fin (N + 1) → ℂ := fun j => sEval j L₀ p₀.1 hpL₀
  let vq : Fin (N + 1) → ℂ := fun j => sEval j Lq q₀.1 hqLq
  have ⟨j₀, hj₀⟩ : ∃ j : Fin (N + 1), vq j ≠ 0 := by
    by_contra h; exact hne_q (funext fun j => Classical.not_not.mp (not_exists.mp h j))
  have ⟨j₁, hj₁⟩ : ∃ j : Fin (N + 1), vq j₀ * vp j - vq j * vp j₀ ≠ 0 := by
    by_contra hall
    have hφeq : φ p₀.1 = φ q₀.1 := by
      rw [hφp, hφq, Projectivization.mk_eq_mk_iff]
      have hne_c : vp j₀ / vq j₀ ≠ 0 := fun hc0 => by
        have hvp0 : vp j₀ = 0 := (div_eq_zero_iff.mp hc0).resolve_right hj₀
        apply hne_p; funext j
        have hz : vq j₀ * vp j - vq j * vp j₀ = 0 := Classical.not_not.mp (not_exists.mp hall j)
        rw [hvp0, mul_zero, sub_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left hj₀
      refine ⟨Units.mk0 (vp j₀ / vq j₀) hne_c, funext fun j => ?_⟩
      have hz : vq j₀ * vp j - vq j * vp j₀ = 0 := Classical.not_not.mp (not_exists.mp hall j)
      change (vp j₀ / vq j₀) * vq j = vp j
      rw [div_mul_eq_mul_div, div_eq_iff hj₀]; linear_combination -hz
    exact hqp_ne (congrArg Subtype.val (hφ_ci.1 hφeq)).symm
  let c₁ : ℂ := vq j₀
  let c₀ : ℂ := -vq j₁
  let bVal (L : LocalGenerator 8 counterSurface Y) (r : counterSurface) (hr : r ∈ L.dom) : ℂ :=
    c₁ * sEval j₁ L r hr + c₀ * sEval j₀ L r hr
  have hbp : bVal L₀ p₀.1 hpL₀ ≠ 0 := by dsimp only [bVal, c₁, c₀]; convert hj₁ using 1; ring
  have hbq : bVal Lq q₀.1 hqLq = 0 := by dsimp only [bVal, c₁, c₀, vq]; ring
  have hb_local : ∀ (L : LocalGenerator 8 counterSurface Y) (r : Z) (hr : r.1 ∈ L.dom),
      ∃ (Vb : Set counterSurface) (hVb : CS.topo.IsOpen Vb) (hsb : Vb ⊆ L.dom), r.1 ∈ Vb ∧
        ∃ (bfn : counterSurface → ℂ) (hbfn : CS.isReg Vb bfn),
          ∀ (q : counterSurface) (hq : q ∈ Vb), bfn q = bVal L q (hsb hq) := by
    intro L r hr
    have hgm : ∀ (q : counterSurface) (hq : q ∈ L.dom),
        mkStalk CS L.isOpen_dom hq (fun u => L.gen u ^ m) (stalk_pow_reg L.isReg_gen) ∈
          (idealStalk CS Z q) ^ m := fun q hq => by
      rw [mkStalk_pow_eq]; exact Ideal.pow_mem_pow (hgen_mem L q hq) m
    rcases (s j₁).isLocalReg r.1 L.dom L.isOpen_dom hr _
      (stalk_pow_reg L.isReg_gen) hgm with ⟨V₁, hs₁, ho₁, hr₁, h₁, hh₁, he₁⟩
    rcases (s j₀).isLocalReg r.1 L.dom L.isOpen_dom hr _
      (stalk_pow_reg L.isReg_gen) hgm with ⟨V₂, hs₂, ho₂, hr₂, h₂, hh₂, he₂⟩
    let Vb := V₁ ∩ V₂
    have hVb : CS.topo.IsOpen Vb := CS.topo.isOpen_inter V₁ V₂ ho₁ ho₂
    let bfn : counterSurface → ℂ := fun q => c₁ * h₁ q + c₀ * h₂ q
    have hbfn : CS.isReg Vb bfn := CS.isReg_add Vb _ _
      (CS.isReg_mul Vb _ _ (CS.isReg_const Vb c₁) (CS.isReg_mono V₁ Vb h₁ inter_subset_left hh₁))
      (CS.isReg_mul Vb _ _ (CS.isReg_const Vb c₀) (CS.isReg_mono V₂ Vb h₂ inter_subset_right hh₂))
    refine ⟨Vb, hVb, inter_subset_left.trans hs₁, ⟨hr₁, hr₂⟩, bfn, hbfn, fun q hq => ?_⟩
    have eq1 : sEval j₁ L q (hs₁ hq.1) = h₁ q := by
      have hm : (⟨(mkStalk CS L.isOpen_dom (hs₁ hq.1) L.gen L.isReg_gen) ^ m,
          Ideal.pow_mem_pow (hgen_mem L q (hs₁ hq.1)) m⟩ :
          ((idealStalk CS Z q) ^ m : Ideal (regStalk CS q))) =
        ⟨mkStalk CS L.isOpen_dom (hs₁ hq.1) (fun u => L.gen u ^ m)
          (stalk_pow_reg L.isReg_gen), hgm q (hs₁ hq.1)⟩ :=
        Subtype.ext (mkStalk_pow_eq L.isOpen_dom (hs₁ hq.1) L.isReg_gen).symm
      dsimp only [sEval]; rw [hm, he₁ q hq.1, evalStalk_mkStalk CS ho₁ hq.1 h₁ hh₁]
    have eq2 : sEval j₀ L q (hs₁ hq.1) = h₂ q := by
      have hm : (⟨(mkStalk CS L.isOpen_dom (hs₂ hq.2) L.gen L.isReg_gen) ^ m,
          Ideal.pow_mem_pow (hgen_mem L q (hs₂ hq.2)) m⟩ :
          ((idealStalk CS Z q) ^ m : Ideal (regStalk CS q))) =
        ⟨mkStalk CS L.isOpen_dom (hs₂ hq.2) (fun u => L.gen u ^ m)
          (stalk_pow_reg L.isReg_gen), hgm q (hs₂ hq.2)⟩ :=
        Subtype.ext (mkStalk_pow_eq L.isOpen_dom (hs₂ hq.2) L.isReg_gen).symm
      dsimp only [sEval]; rw [hm, he₂ q hq.2, evalStalk_mkStalk CS ho₂ hq.2 h₂ hh₂]
    dsimp only [bfn, bVal]; rw [eq1, eq2]
  have hinv : ∀ (q : Z)
      (L₁ : LocalGenerator 8 counterSurface Y) (hq₁ : q.1 ∈ L₁.dom)
      (V₁ : Set counterSurface) (hV₁ : CS.topo.IsOpen V₁) (hqV₁ : q.1 ∈ V₁)
      (a₁ : counterSurface → ℂ) (ha₁ : CS.isReg V₁ a₁)
      (he₁ : τ.val q = Ideal.Quotient.mk ((idealStalk CS Z q.1) ^ 2)
        (mkStalk CS hV₁ hqV₁ a₁ ha₁ * mkStalk CS L₁.isOpen_dom hq₁ L₁.gen L₁.isReg_gen))
      (L₂ : LocalGenerator 8 counterSurface Y) (hq₂ : q.1 ∈ L₂.dom)
      (V₂ : Set counterSurface) (hV₂ : CS.topo.IsOpen V₂) (hqV₂ : q.1 ∈ V₂)
      (a₂ : counterSurface → ℂ) (ha₂ : CS.isReg V₂ a₂)
      (he₂ : τ.val q = Ideal.Quotient.mk ((idealStalk CS Z q.1) ^ 2)
        (mkStalk CS hV₂ hqV₂ a₂ ha₂ * mkStalk CS L₂.isOpen_dom hq₂ L₂.gen L₂.isReg_gen)),
      (∀ (r : counterSurface) (hr : r ∈ L₂.dom), r ∈ Z →
        ∃ D₀ : tangentModule CS r, D₀.1 (mkStalk CS L₂.isOpen_dom hr L₂.gen L₂.isReg_gen) = 1) →
      bVal L₁ q.1 hq₁ * (a₁ q.1) ^ m = bVal L₂ q.1 hq₂ * (a₂ q.1) ^ m := by
    intro q L₁ hq₁ V₁ hV₁ hqV₁ a₁ ha₁ he₁ L₂ hq₂ V₂ hV₂ hqV₂ a₂ ha₂ he₂ hsm₂
    have hmem : mkStalk CS L₁.isOpen_dom hq₁ L₁.gen L₁.isReg_gen ∈
        Ideal.span {mkStalk CS L₂.isOpen_dom hq₂ L₂.gen L₂.isReg_gen} :=
      L₂.span_eq q.1 hq₂ q.2 ▸ hgen_mem L₁ q.1 hq₁
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨u, hu⟩
    have hu' : mkStalk CS L₁.isOpen_dom hq₁ L₁.gen L₁.isReg_gen =
        u * mkStalk CS L₂.isOpen_dom hq₂ L₂.gen L₂.isReg_gen := by rw [hu, mul_comm]
    have hb_tr : bVal L₁ q.1 hq₁ = (evalStalk CS q.1 u) ^ m * bVal L₂ q.1 hq₂ := by
      dsimp only [bVal, sEval]
      rw [globalSection_eval_scale (s j₁) q.1 (hgen_mem L₁ q.1 hq₁) (hgen_mem L₂ q.1 hq₂) hu',
        globalSection_eval_scale (s j₀) q.1 (hgen_mem L₁ q.1 hq₁) (hgen_mem L₂ q.1 hq₂) hu']
      ring
    have ha_tr : a₁ q.1 * evalStalk CS q.1 u = a₂ q.1 := by
      by_contra hne
      have heq12 := Ideal.Quotient.eq.mp (he₁.symm.trans he₂)
      have hfac : mkStalk CS hV₁ hqV₁ a₁ ha₁ * mkStalk CS L₁.isOpen_dom hq₁ L₁.gen L₁.isReg_gen -
          mkStalk CS hV₂ hqV₂ a₂ ha₂ * mkStalk CS L₂.isOpen_dom hq₂ L₂.gen L₂.isReg_gen =
          (mkStalk CS hV₁ hqV₁ a₁ ha₁ * u - mkStalk CS hV₂ hqV₂ a₂ ha₂) *
            mkStalk CS L₂.isOpen_dom hq₂ L₂.gen L₂.isReg_gen := by rw [hu']; ring
      rw [hfac] at heq12
      let w := mkStalk CS hV₁ hqV₁ a₁ ha₁ * u - mkStalk CS hV₂ hqV₂ a₂ ha₂
      have hwev : evalStalk CS q.1 w ≠ 0 := by
        dsimp only [w]
        rw [evalStalk_sub CS q.1, evalStalk_mul CS q.1,
          evalStalk_mkStalk CS hV₁ hqV₁ a₁ ha₁, evalStalk_mkStalk CS hV₂ hqV₂ a₂ ha₂]
        exact sub_ne_zero.mpr hne
      have hgen_sq : mkStalk CS L₂.isOpen_dom hq₂ L₂.gen L₂.isReg_gen ∈
          (idealStalk CS Z q.1) ^ 2 := by
        have hm := Ideal.mul_mem_left ((idealStalk CS Z q.1) ^ 2) (csStalkInv hwev) heq12
        rwa [← mul_assoc, csStalkInv_mul hwev, one_mul] at hm
      rcases hsm₂ q.1 hq₂ q.2 with ⟨D₀, hD₀⟩
      exact gen_not_mem_ideal_sq L₂ hq₂ q.2 hD₀ hgen_sq
    rw [hb_tr, ← ha_tr, mul_pow]; ring
  have hpatch : ∀ r : Z, ∃ (W : Set counterSurface) (hW : CS.topo.IsOpen W), r.1 ∈ W ∧
      ∃ (F : counterSurface → ℂ) (hF : CS.isReg W F)
        (L : LocalGenerator 8 counterSurface Y) (hsL : W ⊆ L.dom)
        (a : counterSurface → ℂ) (ha : CS.isReg W a),
        (∀ (q : counterSurface) (hq : q ∈ W), F q = bVal L q (hsL hq) * (a q) ^ m) ∧
        (∀ (q : Z) (hq : q.1 ∈ W),
          τ.val q = Ideal.Quotient.mk ((idealStalk CS Z q.1) ^ 2)
            (mkStalk CS hW hq a ha * mkStalk CS L.isOpen_dom (hsL hq) L.gen L.isReg_gen)) ∧
        (∀ (q : counterSurface) (hq : q ∈ L.dom), q ∈ Z →
          ∃ D₀ : tangentModule CS q, D₀.1 (mkStalk CS L.isOpen_dom hq L.gen L.isReg_gen) = 1) := by
    intro r
    rcases hLG r with ⟨L, hrL, hsm⟩
    rcases conormal_local_coeff τ L r hrL with ⟨Va, hVa, hsa, hrVa, a, ha, hea⟩
    rcases hb_local L r hrL with ⟨Vb, hVb, hsb, hrVb, bfn, hbfn, heb⟩
    let W := Va ∩ Vb
    have hW : CS.topo.IsOpen W := CS.topo.isOpen_inter Va Vb hVa hVb
    have haW : CS.isReg W a := CS.isReg_mono Va W a inter_subset_left ha
    have hbW : CS.isReg W bfn := CS.isReg_mono Vb W bfn inter_subset_right hbfn
    let F : counterSurface → ℂ := fun q => bfn q * (a q) ^ m
    have hF : CS.isReg W F := CS.isReg_mul W _ _ hbW (stalk_pow_reg haW)
    refine ⟨W, hW, ⟨hrVa, hrVb⟩, F, hF, L, inter_subset_left.trans hsa, a, haW,
      fun q hq => by dsimp only [F]; rw [heb q hq.2],
      fun q hq => hea q hq.1, fun q hq hqY => (hsm q hq hqY).2⟩
  have hhfn_ex : ∃ hfn : ProjSpace 8 → ℂ,
      ∀ (q : Z) {W : Set counterSurface} (hW : CS.topo.IsOpen W) (hqW : q.1 ∈ W)
        {L : LocalGenerator 8 counterSurface Y} (hsL : W ⊆ L.dom)
        {a : counterSurface → ℂ} (ha : CS.isReg W a),
        τ.val q = Ideal.Quotient.mk ((idealStalk CS Z q.1) ^ 2)
          (mkStalk CS hW hqW a ha * mkStalk CS L.isOpen_dom (hsL hqW) L.gen L.isReg_gen) →
        hfn q.1.1 = bVal L q.1 (hsL hqW) * (a q.1) ^ m := by
    have hval_ex : ∀ r : Z, ∃ c : ℂ,
        ∀ {W : Set counterSurface} (hW : CS.topo.IsOpen W) (hrW : r.1 ∈ W)
          {L : LocalGenerator 8 counterSurface Y} (hsL : W ⊆ L.dom)
          {a : counterSurface → ℂ} (ha : CS.isReg W a),
          τ.val r = Ideal.Quotient.mk ((idealStalk CS Z r.1) ^ 2)
            (mkStalk CS hW hrW a ha * mkStalk CS L.isOpen_dom (hsL hrW) L.gen L.isReg_gen) →
          c = bVal L r.1 (hsL hrW) * (a r.1) ^ m := fun r => by
      rcases hpatch r with ⟨Wp, hWp, hrWp, _, _, Lp, hsLp, ap, hap, _, haeq, hsmp⟩
      exact ⟨bVal Lp r.1 (hsLp hrWp) * (ap r.1) ^ m, fun {_} hW hrW {_} hsL {_} ha hea =>
        (hinv r _ (hsL hrW) _ hW hrW _ ha hea Lp (hsLp hrWp) Wp hWp hrWp ap hap
          (haeq r hrWp) hsmp).symm⟩
    rcases Classical.axiomOfChoice hval_ex with ⟨vfn, hvfn⟩
    have hsubYX : Y ⊆ counterSurface := hY.2.2.1
    refine ⟨fun z => @dite ℂ (z ∈ Y) (Classical.propDecidable _)
      (fun hz => vfn ⟨⟨z, hsubYX hz⟩, hz⟩) (fun _ => 0), ?_⟩
    intro q W hW hqW L hsL a ha hea
    have hqY : q.1.1 ∈ Y := q.2
    change (@dite ℂ (q.1.1 ∈ Y) (Classical.propDecidable _)
      (fun hz => vfn ⟨⟨q.1.1, hsubYX hz⟩, hz⟩) (fun _ => 0)) = _
    rw [dif_pos hqY]
    exact hvfn q hW hqW hsL ha hea
  rcases hhfn_ex with ⟨hfn, hhfn_eq⟩
  have hhfn_p0 : hfn p₀raw ≠ 0 := by
    rw [hhfn_eq p₀ hV₀ hpV₀ hs₀ ha₀ (he₀ p₀ hpV₀)]
    exact mul_ne_zero hbp (pow_ne_zero m ha₀_ne)
  have hhfn_q0 : hfn q₀raw = 0 := by
    rcases conormal_local_coeff τ Lq q₀ hqLq with ⟨Vq, hVq, hsq, hqVq, aq, haq, heq⟩
    rw [hhfn_eq q₀ hVq hqVq hsq haq (heq q₀ hqVq), hbq, zero_mul]
  have hhfn_cont : ContinuousOn hfn C := by
    intro z hzC
    have hzY : z ∈ Y := hCY hzC
    let r : Z := ⟨⟨z, hY.2.2.1 hzY⟩, hzY⟩
    rcases hpatch r with ⟨W, hW, hrW, F, hF, L, hsL, a, ha, hFeq, haeq, _⟩
    have hFc := csReg_eucContinuousAt hW hF hrW
    rw [ContinuousWithinAt]
    intro M hM
    have hFr : F r.1 = hfn z :=
      (hFeq r.1 hrW).trans (hhfn_eq r hW hrW hsL ha (haeq r hrW)).symm
    have hpre := hFc (hFr.symm ▸ hM)
    have hWo : @IsOpen counterSurface (TopologicalSpace.induced Subtype.val eucProj) W := by
      rcases (by
        let _ : TopologicalSpace (ProjSpace 8) := projZariski 8
        exact isOpen_induced_iff.mp hW :
        ∃ O, (projZariski 8).IsOpen O ∧ Subtype.val ⁻¹' O = W) with ⟨O, hO, rfl⟩
      exact isOpen_induced (eucProj_isOpen_of_zariski hO)
    let _ : TopologicalSpace counterSurface := TopologicalSpace.induced Subtype.val eucProj
    have hcomb : F ⁻¹' M ∩ W ∈ nhds r.1 := Filter.inter_mem hpre (hWo.mem_nhds hrW)
    rw [nhds_induced, Filter.mem_comap] at hcomb
    rcases hcomb with ⟨U, hU, hUsub⟩
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem_inf hU (Filter.mem_principal_self C)) ?_
    rintro w ⟨hwU, hwC⟩
    have hwY : w ∈ Y := hCY hwC
    let qw : Z := ⟨⟨w, hY.2.2.1 hwY⟩, hwY⟩
    have ⟨hwM, hwW⟩ := hUsub (a := qw.1) hwU
    have hFw : hfn w = F qw.1 :=
      (hhfn_eq qw hW hwW hsL ha (haeq qw hwW)).trans (hFeq qw.1 hwW).symm
    change hfn w ∈ M; rwa [hFw]
  rcases hCcomp.exists_isMaxOn ⟨p₀raw, hp₀C⟩ hhfn_cont.norm with ⟨zm, hzmC, hmax⟩
  let Mset : Set (ProjSpace 8) := { z ∈ C | hfn z = hfn zm }
  have hM_open : ∀ z ∈ Mset, ∃ U : Set (ProjSpace 8), IsOpen U ∧ z ∈ U ∧ U ∩ C ⊆ Mset := by
    rintro z ⟨hzC, hzeq⟩
    have hzY : z ∈ Y := hCY hzC
    have ⟨i, hzi⟩ : ∃ i : Fin 9, z ∈ stdChart 8 i := by
      by_contra h
      exact Projectivization.rep_nonzero z
        (funext fun i => Classical.not_not.mp (not_exists.mp h i))
    rcases smoothDivisor_holomorphic_chart hY hzY hzi with
      ⟨ε, γ, hε, hγ_diff, hγ0, _, hγY, hγ_surj⟩
    let rz : Z := ⟨⟨z, hY.2.2.1 hzY⟩, hzY⟩
    rcases hpatch rz with ⟨W, hW, hrW, F, hF, L, hsL, a, ha, hFeq, haeq, _⟩
    have hγX : ∀ w ∈ Metric.ball (0 : ℂ) ε, fromAffine 8 i (γ w) ∈ counterSurface :=
      fun w hw => hY.2.2.1 (hγY w hw).1
    have h0eq : fromAffine 8 i (γ 0) = z := by rw [hγ0, fromAffine_toAffine i hzi]
    have h0W : (⟨fromAffine 8 i (γ 0), hγX 0 (Metric.mem_ball_self hε)⟩ : counterSurface) ∈ W :=
      (Subtype.ext h0eq : (⟨fromAffine 8 i (γ 0), _⟩ : counterSurface) = rz.1).symm ▸ hrW
    rcases csReg_holomorphic_comp hW hF hε hγ_diff hγX h0W with ⟨ε', hle, hε', hγW, hg_diff⟩
    let g : ℂ → ℂ := fun w => hfn (fromAffine 8 i (γ w))
    have hg_holo : DifferentiableOn ℂ g (Metric.ball 0 ε') := hg_diff.congr fun w hw => by
      have hwε := Metric.ball_subset_ball hle hw
      rw [dif_pos hwε]
      let qw : Z := ⟨⟨fromAffine 8 i (γ w), hγX w hwε⟩, (hγY w hwε).1⟩
      exact (hhfn_eq qw hW (hγW w hw) hsL ha (haeq qw (hγW w hw))).trans (hFeq qw.1 (hγW w hw)).symm
    have hγC : ∀ w ∈ Metric.ball (0 : ℂ) ε', fromAffine 8 i (γ w) ∈ C := fun w hw => by
      let curve : ℂ → ProjSpace 8 := fun t => fromAffine 8 i (γ t)
      have hc : ContinuousOn curve (Metric.ball 0 ε') :=
        (eucProj_fromAffine_cont i).comp_continuousOn
          (hγ_diff.mono (Metric.ball_subset_ball hle)).continuousOn
      have hpre : IsPreconnected (curve '' Metric.ball 0 ε') :=
        (convex_ball (0 : ℂ) ε').isPreconnected.image curve hc
      have hsubY : curve '' Metric.ball 0 ε' ⊆ Y := by
        rintro _ ⟨t, ht, rfl⟩; exact (hγY t (Metric.ball_subset_ball hle ht)).1
      have hsub_z : curve '' Metric.ball 0 ε' ⊆ connectedComponentIn Y z :=
        IsPreconnected.subset_connectedComponentIn hpre
          ⟨0, Metric.mem_ball_self hε', h0eq⟩ hsubY
      have hcc_eq : connectedComponentIn Y z = C := (connectedComponentIn_eq hzC).symm
      exact hcc_eq ▸ hsub_z ⟨w, hw, rfl⟩
    have hg0 : g 0 = hfn zm := by dsimp [g]; rw [h0eq, hzeq]
    have hg_max : IsMaxOn (norm ∘ g) (Metric.ball 0 ε') 0 := fun w hw => by
      change ‖g w‖ ≤ ‖g 0‖; rw [hg0]; exact hmax (hγC w hw)
    have hg_const : Set.EqOn g (fun _ => g 0) (Metric.ball 0 ε') :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) ε').isPreconnected Metric.isOpen_ball hg_holo
        (Metric.mem_ball_self hε') hg_max
    rcases hγ_surj ε' hε' with ⟨ρ, hρ, hρ_surj⟩
    refine ⟨{ w ∈ stdChart 8 i | toAffine 8 i w ∈ Metric.ball (toAffine 8 i z) ρ },
      eucProj_toAffine_preimage_open i Metric.isOpen_ball,
      ⟨hzi, Metric.mem_ball_self hρ⟩, ?_⟩
    rintro w ⟨⟨hwi, hwb⟩, hwC⟩
    refine ⟨hwC, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hwb
    rcases hρ_surj (toAffine 8 i w) ⟨w, ⟨hCY hwC, hwi⟩, rfl⟩ hwb with ⟨t, ht, hteq⟩
    have hw_eq : fromAffine 8 i (γ t) = w := by rw [hteq, fromAffine_toAffine i hwi]
    have hgt : hfn (fromAffine 8 i (γ t)) = g 0 := hg_const ht
    rw [hw_eq, hg0] at hgt; exact hgt
  have hMc_open : ∀ z ∈ C \ Mset,
      ∃ U : Set (ProjSpace 8), IsOpen U ∧ z ∈ U ∧ U ∩ C ⊆ C \ Mset := by
    rintro z ⟨hzC, hzn⟩
    have hne : hfn z ≠ hfn zm := fun h => hzn ⟨hzC, h⟩
    have hpre : hfn ⁻¹' { y : ℂ | y ≠ hfn zm } ∈ nhdsWithin z C :=
      hhfn_cont z hzC (isOpen_ne.mem_nhds hne)
    rcases mem_nhdsWithin.mp hpre with ⟨U, hUo, hzU, hUsub⟩
    exact ⟨U, hUo, hzU, fun w ⟨hwU, hwC⟩ => ⟨hwC, fun hm => hUsub ⟨hwU, hwC⟩ hm.2⟩⟩
  let U1 : Set (ProjSpace 8) := ⋃₀ { U : Set (ProjSpace 8) | IsOpen U ∧ U ∩ C ⊆ Mset }
  let U2 : Set (ProjSpace 8) := ⋃₀ { U : Set (ProjSpace 8) | IsOpen U ∧ U ∩ C ⊆ C \ Mset }
  have hU1o : IsOpen U1 := isOpen_sUnion fun _ h => h.1
  have hU2o : IsOpen U2 := isOpen_sUnion fun _ h => h.1
  have hC_sub : C ⊆ U1 ∪ U2 := fun z hzC => by
    by_cases hzM : z ∈ Mset
    · rcases hM_open z hzM with ⟨U, hUo, hzU, hsub⟩
      exact Or.inl ⟨U, ⟨hUo, hsub⟩, hzU⟩
    · rcases hMc_open z ⟨hzC, hzM⟩ with ⟨U, hUo, hzU, hsub⟩
      exact Or.inr ⟨U, ⟨hUo, hsub⟩, hzU⟩
  have hCU1_ne : (C ∩ U1).Nonempty := by
    rcases hM_open zm ⟨hzmC, rfl⟩ with ⟨U, hUo, hzmU, hsub⟩
    exact ⟨zm, hzmC, U, ⟨hUo, hsub⟩, hzmU⟩
  have hCU2_empty : ¬ (C ∩ U2).Nonempty := fun hne => by
    rcases hCpre U1 U2 hU1o hU2o hC_sub hCU1_ne hne with
      ⟨z, hzC, ⟨Ua, ⟨_, hsa⟩, hza⟩, ⟨Ub, ⟨_, hsb⟩, hzb⟩⟩
    exact (hsb ⟨hzb, hzC⟩).2 (hsa ⟨hza, hzC⟩)
  have hC_const : ∀ z ∈ C, hfn z = hfn zm := fun z hzC => by
    by_contra hne
    rcases hMc_open z ⟨hzC, fun hm => hne hm.2⟩ with ⟨U, hUo, hzU, hsub⟩
    exact hCU2_empty ⟨z, hzC, U, ⟨hUo, hsub⟩, hzU⟩
  exact hhfn_p0 (((hC_const p₀raw hp₀C).trans (hC_const q₀raw hq₀C).symm).trans hhfn_q0)

end AmpleObstructionAndDisproof

end OMA.Mo383711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383711.main) := fun h =>
  OMA.Mo383711.counterSurface_no_formal_ample_divisor
    (h 8 2 (by omega) OMA.Mo383711.counterSurface
      OMA.Mo383711.counterSurface_isSmoothProjVariety)

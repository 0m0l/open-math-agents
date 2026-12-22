import OMAStatements.S_mo_416066
import Mathlib

-- Problem: mo-416066
-- Upstream: https://mathoverflow.net/questions/416066
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P416066
open OMA.S_mo_416066

section basics
variable {K : Type} [DecField K]

noncomputable instance cr : CommRing K :=
  letI : Add K := ⟨DecField.add⟩
  letI : Mul K := ⟨DecField.mul⟩
  letI : Neg K := ⟨DecField.neg⟩
  letI : Zero K := ⟨DecField.zero⟩
  letI : One K := ⟨DecField.one⟩
  CommRing.ofMinimalAxioms DecField.add_assoc DecField.zero_add DecField.add_left_neg
    DecField.mul_assoc DecField.mul_comm DecField.one_mul DecField.left_distrib

theorem e_neg (a : K) : DecField.neg a = -a := rfl
theorem e_zero : (DecField.zero : K) = 0 := rfl
theorem e_one : (DecField.one : K) = 1 := rfl
theorem e_two : (natCast 2 : K) = 2 := by
  change ((0 : K) + 1) + 1 = 2
  rw [zero_add, one_add_one_eq_two]

theorem isF : IsField K where
  exists_pair_ne := ⟨DecField.zero, DecField.one, DecField.zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} h => ⟨DecField.inv a, DecField.mul_inv_cancel a h⟩

noncomputable instance fld : Field K := isF.toField

noncomputable instance acg (V : VSpace K) : AddCommGroup V.Carrier :=
  letI : Add V.Carrier := ⟨V.add⟩
  letI : Neg V.Carrier := ⟨V.neg⟩
  letI : Zero V.Carrier := ⟨V.zero⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with
    add_comm := V.add_comm }

noncomputable instance md (V : VSpace K) : Module K V.Carrier :=
  letI : SMul K V.Carrier := ⟨V.smul⟩
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

def lin {U V : VSpace K} (f : LinMap U V) : U.Carrier →ₗ[K] V.Carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_smul' := f.map_smul

def finE (n : Nat) : (FinSpace K n).Carrier ≃ₗ[K] (Fin n → K) where
  toFun := fun f => f
  invFun := fun f => f
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def eqvE {U V : VSpace K} (f : LinEquiv U V) : U.Carrier ≃ₗ[K] V.Carrier :=
  { lin f.toLinMap with
    invFun := f.invFun
    left_inv := f.left_inv
    right_inv := f.right_inv }

noncomputable def dm (V : VSpace K) : Nat := Module.finrank K V.Carrier

theorem finDim_iff (V : VSpace K) (n : Nat) :
    FinDim V n ↔ Module.Finite K V.Carrier ∧ dm V = n := by
  constructor
  · rintro ⟨e⟩
    have e' := (eqvE e).trans (finE n)
    exact ⟨Module.Finite.equiv e'.symm, by
      unfold dm; rw [e'.finrank_eq]; simp⟩
  · rintro ⟨h, hn⟩
    have b := Module.finBasisOfFinrankEq K V.Carrier hn
    have e := b.equivFun.trans (finE n).symm
    exact ⟨⟨⟨e, e.map_add, e.map_smul⟩, e.symm, e.left_inv, e.right_inv⟩⟩

theorem has_iff (V : VSpace K) : HasFinDim V ↔ Module.Finite K V.Carrier :=
  ⟨fun ⟨n, h⟩ => ((finDim_iff V n).1 h).1, fun h => ⟨_, (finDim_iff V _).2 ⟨h, rfl⟩⟩⟩

theorem fin_sub (V : VSpace K) (h : ∀ v : V.Carrier, v = V.zero) : Module.Finite K V.Carrier :=
  Module.Finite.of_surjective (0 : K →ₗ[K] V.Carrier) (fun v => ⟨0, (h v).symm⟩)

theorem dm_sub (V : VSpace K) (h : ∀ v : V.Carrier, v = V.zero) : dm V = 0 := by
  haveI : Subsingleton V.Carrier := ⟨fun a b => (h a).trans (h b).symm⟩
  exact Module.finrank_zero_of_subsingleton

def scE : (scalarSpace K).Carrier ≃ₗ[K] K where
  toFun := fun f => f
  invFun := fun f => f
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem sc1 : FinDim (scalarSpace K) 1 :=
  (finDim_iff _ _).2 ⟨Module.Finite.equiv scE.symm, by
    unfold dm; rw [scE.finrank_eq]; simp⟩

theorem ext_fin {A B C : VSpace K} (i : LinMap A B) (p : LinMap B C)
    (hp : ∀ c, ∃ b, p.toFun b = c)
    (he : ∀ b, p.toFun b = C.zero ↔ ∃ a, i.toFun a = b)
    (hA : Module.Finite K A.Carrier) (hC : Module.Finite K C.Carrier) :
    Module.Finite K B.Carrier := by
  obtain ⟨s, hs⟩ := (lin p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  refine Module.Finite.of_surjective ((lin i).coprod s) (fun b => ?_)
  have h0 : (lin p) (b - s (lin p b)) = 0 := by
    have := LinearMap.congr_fun hs (lin p b)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [map_sub, this, sub_self]
  obtain ⟨a, ha⟩ := (he _).1 h0
  refine ⟨(a, lin p b), ?_⟩
  have ha' : lin i a = b - s (lin p b) := ha
  rw [LinearMap.coprod_apply, ha']
  simp

theorem ext_dm {A B C : VSpace K} (i : LinMap A B) (p : LinMap B C)
    (hi : ∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂)
    (hp : ∀ c, ∃ b, p.toFun b = c)
    (he : ∀ b, p.toFun b = C.zero ↔ ∃ a, i.toFun a = b)
    (hB : Module.Finite K B.Carrier) : dm B = dm A + dm C := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (lin p)
  have h2 : LinearMap.range (lin p) = ⊤ := LinearMap.range_eq_top.2 hp
  have h3 : LinearMap.ker (lin p) = LinearMap.range (lin i) := by
    ext b; exact he b
  have h4 : Module.finrank K (LinearMap.range (lin i)) = Module.finrank K A.Carrier :=
    LinearMap.finrank_range_of_inj (fun a b h => hi a b h)
  rw [h2, h3, h4, finrank_top] at h1
  unfold dm
  omega

def prodL (U V : VSpace K) : (U.Carrier × V.Carrier) →ₗ[K] (vProd U V).Carrier where
  toFun := fun x => x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def kerL {U V : VSpace K} (f : LinMap U V) : (vKer f).Carrier →ₗ[K] U.Carrier where
  toFun := fun x => x.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def cokL {U V : VSpace K} (f : LinMap U V) : V.Carrier →ₗ[K] (vCoker f).Carrier where
  toFun := fun x => Quot.mk _ x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem castW_zero {W : Type} (S : W → VSpace K) {a b : W} (h : a = b) :
    castW S h (S a).zero = (S b).zero := by cases h; rfl

theorem castW_const {W : Type} (X : VSpace K) {a b : W} (h : a = b) (v : X.Carrier) :
    castW (fun _ : W => X) h v = v := by cases h; rfl

end basics

section chars
variable {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}

noncomputable def ch {Sub : GTMod L → Prop} : K0Expr Sub → W → Int
  | .gen M _ => fun w => (dm (M.space w) : Int)
  | .zero => fun _ => 0
  | .add a b => fun w => ch a w + ch b w
  | .neg a => fun w => - ch a w

theorem ch_rel {Sub : GTMod L → Prop} (hS : ∀ M, Sub M → IsWeightFin M) {a b : K0Expr Sub}
    (h : K0Rel Sub a b) : ch a = ch b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => funext w; simp only [ch, ih₁, ih₂]
  | neg_congr _ ih => funext w; simp only [ch, ih]
  | add_assoc _ _ _ => funext w; simp only [ch]; ring
  | add_comm _ _ => funext w; simp only [ch]; ring
  | zero_add _ => funext w; simp only [ch]; ring
  | add_left_neg _ => funext w; simp only [ch]; ring
  | ses hA hB hC i p hs =>
    funext w
    simp only [ch]
    have := ext_dm (i.map w) (p.map w) (hs w).1 (hs w).2.1 (hs w).2.2 ((has_iff _).1 (hS _ hB w))
    rw [this]; push_cast; rfl

noncomputable def cq (x : K0 (IsWeightFin (L := L))) : W → Int :=
  Quot.lift ch (fun _ _ h => ch_rel (fun _ h => h) h) x

theorem hce_eq {e : K0Expr (IsWeightFin (L := L))} {χ : W → Int} (h : HasCharExpr e χ) :
    χ = ch e := by
  induction h with
  | gen M hM χ hc =>
    funext w
    obtain ⟨n, h1, h2⟩ := hc w
    rw [h2]
    simp only [ch]
    rw [((finDim_iff _ _).1 h1).2]; rfl
  | zero => rfl
  | add _ _ h1 h2 => subst h1 h2; rfl
  | neg _ h => subst h; rfl

theorem hce_ch (e : K0Expr (IsWeightFin (L := L))) : HasCharExpr e (ch e) := by
  induction e with
  | gen M hM =>
    exact .gen M hM _ (fun w => ⟨_, (finDim_iff _ _).2 ⟨(has_iff _).1 (hM w), rfl⟩, rfl⟩)
  | zero => exact .zero
  | add _ _ h1 h2 => exact .add h1 h2
  | neg _ h => exact .neg h

theorem hc_iff (x : K0 (IsWeightFin (L := L))) (χ : W → Int) : HasChar x χ ↔ χ = cq x := by
  constructor
  · rintro ⟨e, rfl, h⟩; exact hce_eq h
  · rintro rfl
    induction x using Quot.ind with | _ e => exact ⟨e, rfl, hce_ch e⟩

theorem cq_add (x y : K0 (IsWeightFin (L := L))) : cq (K0.add x y) = fun w => cq x w + cq y w := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y => rfl

theorem cq_neg (x : K0 (IsWeightFin (L := L))) : cq (K0.neg x) = fun w => - cq x w := by
  induction x using Quot.ind with | _ x => rfl

variable {Sub : GTMod L → Prop} (h : ∀ M, Sub M → IsWeightFin M)

theorem kmap_add (x y : K0 Sub) : K0.map h (K0.add x y) = K0.add (K0.map h x) (K0.map h y) := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y => rfl

theorem kmap_neg (x : K0 Sub) : K0.map h (K0.neg x) = K0.neg (K0.map h x) := by
  induction x using Quot.ind with | _ x => rfl

theorem cq_ns (n : Nat) (x : K0 Sub) (w : W) :
    cq (K0.map h (k0NSmul n x)) w = n * cq (K0.map h x) w := by
  induction n with
  | zero => simp only [k0NSmul]; change (0 : Int) = _; simp
  | succ n ih => simp only [k0NSmul]; rw [kmap_add, cq_add]; simp only [ih]; push_cast; ring

theorem cq_zs (n : Int) (x : K0 Sub) (w : W) :
    cq (K0.map h (k0ZSmul n x)) w = n * cq (K0.map h x) w := by
  cases n with
  | ofNat n => exact cq_ns h n x w
  | negSucc n =>
    simp only [k0ZSmul]; rw [kmap_neg, cq_neg]; simp only [cq_ns]
    rw [Int.negSucc_eq]; push_cast; ring

theorem cq_fold (V : Nat → GTMod L) (hV : ∀ d, Sub (V d)) (c : Nat → Int) (w : W) (N : Nat) :
    cq (K0.map h ((List.range N).foldl
      (fun acc d => K0.add acc (k0ZSmul (c d) (K0.of (V d) (hV d)))) K0.zero)) w
      = ∑ d ∈ Finset.range N, c d * (dm ((V d).space w) : Int) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [kmap_add, cq_add]
    simp only [cq_zs]
    rfl

end chars

section swindle
variable {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}

def powS (V : VSpace K) : VSpace K where
  Carrier := Nat → V.Carrier
  zero := fun _ => V.zero
  add := fun f g i => V.add (f i) (g i)
  neg := fun f i => V.neg (f i)
  smul := fun a f i => V.smul a (f i)
  add_assoc := fun f g h => funext fun i => V.add_assoc (f i) (g i) (h i)
  add_comm := fun f g => funext fun i => V.add_comm (f i) (g i)
  zero_add := fun f => funext fun i => V.zero_add (f i)
  add_left_neg := fun f => funext fun i => V.add_left_neg (f i)
  smul_add := fun a f g => funext fun i => V.smul_add a (f i) (g i)
  add_smul := fun a b f => funext fun i => V.add_smul a b (f i)
  mul_smul := fun a b f => funext fun i => V.mul_smul a b (f i)
  one_smul := fun f => funext fun i => V.one_smul (f i)

theorem castW_pow (S : W → VSpace K) {a b : W} (h : a = b) (v : (powS (S a)).Carrier) (i : Nat) :
    castW (fun w => powS (S w)) h v i = castW S h (v i) := by cases h; rfl

def powM (M : GTMod L) : GTMod L where
  space := fun w => powS (M.space w)
  act := fun α w x v i => M.act α w x (v i)
  act_add_left := fun α w x₁ x₂ v => funext fun i => M.act_add_left α w x₁ x₂ (v i)
  act_smul_left := fun α w a x v => funext fun i => M.act_smul_left α w a x (v i)
  act_add_right := fun α w x v₁ v₂ => funext fun i => M.act_add_right α w x (v₁ i) (v₂ i)
  act_smul_right := fun α w a x v => funext fun i => M.act_smul_right α w a x (v i)
  act_bracket := fun α β w x y v => funext fun i => by
    refine (M.act_bracket α β w x y (v i)).trans ?_
    exact congrArg₂ (fun a b => (M.space _).add a ((M.space _).neg b))
      (castW_pow M.space (WeightGroup.add_assoc α β w).symm
        (fun i => M.act α (WeightGroup.add β w) x (M.act β w y (v i))) i).symm
      (castW_pow M.space
        (by rw [← WeightGroup.add_assoc β α w, WeightGroup.add_comm β α])
        (fun i => M.act β (WeightGroup.add α w) y (M.act α w x (v i))) i).symm

theorem act_zero (M : GTMod L) (α w : W) (x) : M.act α w x (M.space w).zero = (M.space _).zero := by
  have h := M.act_add_right α w x (M.space w).zero (M.space w).zero
  rw [(M.space w).zero_add] at h
  exact left_eq_add.1 (h : M.act α w x (M.space w).zero =
    M.act α w x (M.space w).zero + M.act α w x (M.space w).zero)

def inj0 (M : GTMod L) : GTMap M (powM M) where
  map := fun w =>
    { toFun := fun v i => Nat.casesOn i v (fun _ => (M.space w).zero)
      map_add := fun x y => funext fun i => by
        cases i with
        | zero => rfl
        | succ i => exact ((M.space w).zero_add _).symm
      map_smul := fun a x => funext fun i => by
        cases i with
        | zero => rfl
        | succ i => exact (smul_zero (M := K) (A := (M.space w).Carrier) a).symm }
  act_comm := fun α w x v => funext fun i => by
    cases i with
    | zero => rfl
    | succ i => exact (act_zero M α w x).symm

def shft (M : GTMod L) : GTMap (powM M) (powM M) where
  map := fun w =>
    { toFun := fun v i => v (i + 1)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  act_comm := fun _ _ _ _ => rfl

theorem sw_ses (M : GTMod L) : IsSES (inj0 M) (shft M) := fun w => by
  refine ⟨fun a b h => congrFun h 0, fun c =>
    ⟨fun i => Nat.casesOn i (M.space w).zero c, rfl⟩,
    fun b => ⟨fun h => ⟨b 0, funext fun i => ?_⟩, ?_⟩⟩
  · cases i with
    | zero => rfl
    | succ i => exact (congrFun h i).symm
  · rintro ⟨a, rfl⟩; rfl

theorem swindle (M : GTMod L) : K0.of (Sub := IsAllMod (L := L)) M trivial = K0.zero := by
  apply Quot.sound
  have h := K0Rel.ses (Sub := IsAllMod (L := L)) (A := M) (B := powM M) (C := powM M)
    trivial trivial trivial (inj0 M) (shft M) (sw_ses M)
  refine .trans (.symm (.zero_add _)) ?_
  refine .trans (.add_congr (.symm (.add_left_neg (.gen (powM M) trivial))) (.refl _)) ?_
  refine .trans (.add_assoc _ _ _) ?_
  refine .trans (.add_congr (.refl _) (.trans (.add_comm _ _) (.symm h))) ?_
  exact .add_left_neg _

end swindle

section sl2
variable {K : Type} [DecField K]

def triv (S : Int → VSpace K) : GTMod (sl2LieAlg K) where
  space := S
  act := fun α w _ _ => (S (WeightGroup.add α w)).zero
  act_add_left := fun _ _ _ _ _ => ((S _).zero_add _).symm
  act_smul_left := fun _ w a _ _ => (smul_zero (M := K) (A := (S _).Carrier) a).symm
  act_add_right := fun _ _ _ _ _ => ((S _).zero_add _).symm
  act_smul_right := fun _ w a _ _ => (smul_zero (M := K) (A := (S _).Carrier) a).symm
  act_bracket := fun α β w x y v => by
    rw [castW_zero, castW_zero, (S _).add_comm, (S _).add_left_neg]

theorem rB_add (b : Bool) (u v : (sl2SpaceB K b).Carrier) :
    sl2ReadB b ((sl2SpaceB K b).add u v) = sl2ReadB b u + sl2ReadB b v := by
  cases b with
  | true => rfl
  | false => exact (zero_add (0 : K)).symm

theorem rB_smul (b : Bool) (a : K) (u : (sl2SpaceB K b).Carrier) :
    sl2ReadB b ((sl2SpaceB K b).smul a u) = a * sl2ReadB b u := by
  cases b with
  | true => rfl
  | false => exact (mul_zero a).symm

theorem rB_write (b : Bool) (c : K) :
    sl2ReadB b (sl2WriteB b c) = if b then c else 0 := by cases b <;> rfl

theorem r_br (α β : Int) (x : (sl2Space K α).Carrier) (y : (sl2Space K β).Carrier) :
    sl2Read (WeightGroup.add α β) ((sl2LieAlg K).bracket α β x y) =
      if isSl2Root (α + β) then sl2Coeff K α β * (sl2Read α x * sl2Read β y) else 0 :=
  rB_write (isSl2Root (α + β)) _

noncomputable def cc (w : Int) : K := ((w / 2 : Int) : K)

noncomputable def kap (α w : Int) : K :=
  if α = 2 then 1 else if α = 0 then 2 * cc w else if α = -2 then - (cc w * (cc w - 1)) else 0

theorem cc_up (w : Int) : (cc (2 + w) : K) = cc w + 1 := by
  unfold cc
  have : (2 + w) / 2 = w / 2 + 1 := by omega
  rw [this]; push_cast; rfl

theorem cc_dn (w : Int) : (cc (-2 + w) : K) = cc w - 1 := by
  unfold cc
  have : (-2 + w) / 2 = w / 2 - 1 := by omega
  rw [this]; push_cast; rfl

theorem kap_id (α β w : Int) (r s : K) :
    kap (α + β) w * (if isSl2Root (α + β) then sl2Coeff K α β * (r * s) else 0) =
      kap α (β + w) * r * (kap β w * s) - kap β (α + w) * s * (kap α w * r) := by
  have hc : ∀ p q : Int, ¬ (p = 0 ∨ p = 2 ∨ p = -2) → sl2Coeff K p q = 0 ∧ sl2Coeff K q p = 0 := by
    intro p q hp
    have h0 : p ≠ 0 := fun h => hp (Or.inl h)
    have h2 : p ≠ 2 := fun h => hp (Or.inr (Or.inl h))
    have hm : p ≠ -2 := fun h => hp (Or.inr (Or.inr h))
    unfold sl2Coeff
    constructor <;> simp [h0, h2, hm, e_zero]
  have hk : ∀ p q : Int, ¬ (p = 0 ∨ p = 2 ∨ p = -2) → (kap p q : K) = 0 := by
    intro p q hp
    have h0 : p ≠ 0 := fun h => hp (Or.inl h)
    have h2 : p ≠ 2 := fun h => hp (Or.inr (Or.inl h))
    have hm : p ≠ -2 := fun h => hp (Or.inr (Or.inr h))
    simp [kap, h0, h2, hm]
  by_cases hα : α = 0 ∨ α = 2 ∨ α = -2
  · by_cases hβ : β = 0 ∨ β = 2 ∨ β = -2
    · rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
        simp [isSl2Root, sl2Coeff, kap, e_two, e_zero, e_one, e_neg, cc_up, cc_dn] <;> ring
    · rw [(hc β α hβ).2, hk β _ hβ, hk β _ hβ]; simp
  · rw [(hc α β hα).1, hk α _ hα, hk α _ hα]; simp

abbrev X (K : Type) [DecField K] : VSpace K := powS (scalarSpace K)

noncomputable def big : GTMod (sl2LieAlg K) where
  space := fun _ => X K
  act := fun α w x v => (X K).smul (kap α w * sl2Read α x) v
  act_add_left := fun α w x₁ x₂ v => by
    have h : sl2Read α (((sl2LieAlg K).space α).add x₁ x₂) = sl2Read α x₁ + sl2Read α x₂ :=
      rB_add _ _ _
    rw [h, mul_add]; exact (X K).add_smul _ _ _
  act_smul_left := fun α w a x v => by
    have h : sl2Read α (((sl2LieAlg K).space α).smul a x) = a * sl2Read α x := rB_smul _ _ _
    rw [h, mul_left_comm]; exact (X K).mul_smul _ _ _
  act_add_right := fun α w x v₁ v₂ => (X K).smul_add _ _ _
  act_smul_right := fun α w a x v =>
    smul_comm (kap α w * sl2Read α x : K) a (v : (X K).Carrier)
  act_bracket := fun α β w x y v => by
    rw [castW_const, castW_const]
    have h :=kap_id α β w (sl2Read α x) (sl2Read β y)
    have h' : ∀ a b c d e : K, a = b * c - d * e → (X K).smul a v =
        (X K).add ((X K).smul b ((X K).smul c v)) ((X K).neg ((X K).smul d ((X K).smul e v))) := by
      intro a b c d e h
      change a • v = b • c • v + -(d • e • v)
      rw [h, sub_smul, mul_smul, mul_smul, sub_eq_add_neg]
    exact h' _ _ _ _ _ ((congrArg (fun t : K => kap (α + β) w * t) (r_br α β x y)).trans h)

noncomputable def ee (w : Int) : K := if w < 2 then 1 else 0

noncomputable def mulE (w : Int) : LinMap (X K) (X K) where
  toFun := fun v => (X K).smul (ee w) v
  map_add := fun _ _ => (X K).smul_add _ _ _
  map_smul := fun a v => smul_comm (ee w : K) a (v : (X K).Carrier)

theorem ee_kap (α w : Int) (h : ¬ w < 2) : (ee (α + w) * kap α w : K) = 0 := by
  unfold ee
  split_ifs with h1
  · by_cases ha : α = -2
    · subst ha
      have : w / 2 = 1 := by omega
      simp [kap, cc, this]
    · have h2 : α ≠ 2 := by omega
      have h0 : α ≠ 0 := by omega
      simp [kap, ha, h2, h0]
  · simp

theorem kerE {w : Int} (h : w < 2) (v : (X K).Carrier) (hv : (mulE w).toFun v = (X K).zero) :
    v = (X K).zero := by
  have h1 : (ee w : K) • v = 0 := hv
  have h2 : (ee w : K) = 1 := by simp [ee, h]
  rw [h2, one_smul] at h1
  exact h1

theorem kerE' {w : Int} (h : ¬ w < 2) (v : (X K).Carrier) : (mulE w).toFun v = (X K).zero := by
  change (ee w : K) • v = 0
  have h2 : (ee w : K) = 0 := by simp [ee, h]
  rw [h2, zero_smul]

theorem stab (α w : Int) (r : K) (v : (X K).Carrier) (hv : (mulE w).toFun v = (X K).zero) :
    (mulE (α + w)).toFun ((X K).smul (kap α w * r) v) = (X K).zero := by
  change (ee (α + w) : K) • (kap α w * r) • v = 0
  by_cases h : w < 2
  · have : v = 0 := kerE h v hv
    rw [this, smul_zero, smul_zero]
  · rw [smul_smul, ← mul_assoc, ee_kap α w h, zero_mul, zero_smul]

theorem castW_ker {a b : Int} (h : a = b) (v : (vKer (mulE (K := K) a)).Carrier) :
    (castW (fun w => vKer (mulE (K := K) w)) h v).1 = castW (big (K := K)).space h v.1 := by
  cases h; rfl

noncomputable def small : GTMod (sl2LieAlg K) where
  space := fun w => vKer (mulE w)
  act := fun α w x v => ⟨(big (K := K)).act α w x v.1, stab α w _ v.1 v.2⟩
  act_add_left := fun α w x₁ x₂ v => Subtype.ext (big.act_add_left α w x₁ x₂ v.1)
  act_smul_left := fun α w a x v => Subtype.ext (big.act_smul_left α w a x v.1)
  act_add_right := fun α w x v₁ v₂ => Subtype.ext (big.act_add_right α w x v₁.1 v₂.1)
  act_smul_right := fun α w a x v => Subtype.ext (big.act_smul_right α w a x v.1)
  act_bracket := fun α β w x y v => Subtype.ext (by
    refine (big.act_bracket α β w x y v.1).trans ?_
    exact congrArg₂ (fun a b => (X K).add a ((X K).neg b))
      (castW_ker (WeightGroup.add_assoc α β w).symm
        ⟨(big (K := K)).act α (WeightGroup.add β w) x ((big (K := K)).act β w y v.1),
          stab α (WeightGroup.add β w) _ _ (stab β w _ v.1 v.2)⟩).symm
      (castW_ker (show β + (α + w) = (α + β) + w by omega)
        ⟨(big (K := K)).act β (WeightGroup.add α w) y ((big (K := K)).act α w x v.1),
          stab β (WeightGroup.add α w) _ _ (stab α w _ v.1 v.2)⟩).symm)

noncomputable def inc : GTMap (small (K := K)) big where
  map := fun w =>
    { toFun := fun v => v.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  act_comm := fun _ _ _ _ => rfl

theorem bigE (w : Int) (v : (X K).Carrier) :
    (big (K := K)).act 2 w (sl2Write 2 DecField.one) v = v := by
  change ((kap 2 w : K) * 1) • v = v
  have h : (kap 2 w : K) = 1 := by simp [kap]
  rw [h, mul_one, one_smul]

theorem big_fin : HasFinDimBEigenspace (big (K := K)) := fun w =>
  (has_iff _).2 (fin_sub _ (fun v => Subtype.ext ((bigE w v.1).symm.trans v.2)))

theorem small_fin : HasFinDimBEigenspace (small (K := K)) := fun w =>
  (has_iff _).2 (fin_sub _ (fun v => Subtype.ext (Subtype.ext
    ((bigE w v.1.1).symm.trans (congrArg Subtype.val v.2)))))

theorem X_inf : ¬ Module.Finite K (X K).Carrier := by
  intro h
  let f : (ℕ →₀ K) →ₗ[K] (X K).Carrier :=
    { toFun := fun g i => g i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b h => Finsupp.ext (fun i => congrFun h i)
  haveI := Module.Finite.of_injective f hf
  haveI := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ K (ℕ →₀ K))
  exact not_finite ℕ

noncomputable def retr : (sl2BEigenspace (gtCoker (inc (K := K))) 0).Carrier →ₗ[K] (X K).Carrier where
  toFun := fun q => Quot.lift (r := CokerRel ((inc (K := K)).map 0)) (fun v => v)
    (fun a b ⟨x, hx⟩ => by
      have h1 : x.1 = (X K).zero := kerE (by norm_num) x.1 x.2
      have h2 : x.1 = (X K).add a ((X K).neg b) := hx
      rw [h1] at h2
      have h3 : (0 : (X K).Carrier) = (a : (X K).Carrier) + -(b : (X K).Carrier) := h2
      exact (add_neg_eq_zero.1 h3.symm : (a : (X K).Carrier) = b)) q.1
  map_add' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b => rfl
  map_smul' := by
    rintro c ⟨a, ha⟩
    induction a using Quot.ind with | _ a => rfl

theorem cok_inf : ¬ HasFinDimBEigenspace (gtCoker (inc (K := K))) := by
  intro h
  haveI := (has_iff _).1 (h 0)
  refine X_inf (K := K) (Module.Finite.of_surjective retr (fun v => ⟨⟨Quot.mk _ v, ?_⟩, rfl⟩))
  refine Quot.sound ⟨⟨(X K).add ((big (K := K)).act 2 0 (sl2Write 2 DecField.one) v)
    ((X K).neg (X K).zero), kerE' (w := 2 + 0) (by norm_num) _⟩, rfl⟩

theorem vd_fin (b : Bool) : Module.Finite K (sl2SpaceB K b).Carrier := by
  cases b with
  | true => exact ((finDim_iff _ _).1 sc1).1
  | false => exact fin_sub _ (fun _ => rfl)

theorem vd_dm (b : Bool) : dm (sl2SpaceB K b) = if b then 1 else 0 := by
  cases b with
  | true => exact ((finDim_iff _ _).1 sc1).2
  | false => exact dm_sub _ (fun _ => rfl)

theorem b_zero (b : Bool) (h : b = false) (v : (sl2SpaceB K b).Carrier) :
    v = (sl2SpaceB K b).zero := by subst h; rfl

def Vd (d : Nat) : GTMod (sl2LieAlg K) := triv (fun w => sl2SpaceB K (decide (w = (d : Int))))

theorem Vd_fin (d : Nat) : IsFinDimMod (Vd (K := K) d) := by
  refine ⟨⟨[(d : Int)], fun w ⟨v, hv⟩ => ?_⟩, fun w => (has_iff _).2 (vd_fin _)⟩
  by_contra h
  exact hv (b_zero _ (by simpa using h) v)

end sl2

theorem exF : Nonempty (DecField (ZMod 2)) := ⟨{
    zero := 0, one := 1, add := (· + ·), neg := fun a => -a, mul := (· * ·), inv := fun a => a
    decEq := inferInstance
    add_assoc := by decide
    add_comm := by decide
    zero_add := by decide
    add_left_neg := by decide
    mul_assoc := by decide
    mul_comm := by decide
    one_mul := by decide
    left_distrib := by decide
    zero_ne_one := by decide
    mul_inv_cancel := by decide }⟩

end P416066

open OMA.S_mo_416066 P416066

theorem OMA.solution : type_of% @OMA.S_mo_416066.main := by
  refine ⟨⟨ZMod 2, exF⟩, ?_⟩
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W _ L
    refine ⟨fun w => (has_iff _).2 (fin_sub _ (fun _ => rfl)), ?_, ?_, ?_, fun M h => h.2⟩
    · intro M N hM hN w
      haveI := (has_iff _).1 (hM w)
      haveI := (has_iff _).1 (hN w)
      exact (has_iff _).2 (Module.Finite.of_surjective (prodL (M.space w) (N.space w))
        (fun x => ⟨x, rfl⟩))
    · intro M N f hM hN
      constructor
      · intro w
        haveI := (has_iff _).1 (hM w)
        exact (has_iff _).2 (Module.Finite.of_injective (kerL (f.map w))
          (fun a b h => Subtype.ext h))
      · intro w
        haveI := (has_iff _).1 (hN w)
        exact (has_iff _).2 (Module.Finite.of_surjective (cokL (f.map w)) Quot.exists_rep)
    · intro A B C i p hA hC hs w
      exact (has_iff _).2 (ext_fin (i.map w) (p.map w) (hs w).2.1 (hs w).2.2
        ((has_iff _).1 (hA w)) ((has_iff _).1 (hC w)))
  · intro W _ L
    refine ⟨fun x => ⟨cq x, (hc_iff _ _).2 rfl, fun χ' h => (hc_iff _ _).1 h⟩,
      (hc_iff _ _).2 rfl, ?_, ?_, ?_⟩
    · intro x y a b ha hb
      rw [hc_iff] at *
      subst ha hb
      exact (cq_add x y).symm
    · intro x a ha
      rw [hc_iff] at *
      subst ha
      exact (cq_neg x).symm
    · intro M hM χ w n h hn
      rw [hc_iff] at h
      subst h
      change ((dm (M.space w) : Nat) : Int) = _
      rw [((finDim_iff _ _).1 hn).2]; rfl
  · refine ⟨Vd, Vd_fin, ?_, ?_⟩
    · intro d
      constructor
      · refine (finDim_iff _ _).2 ⟨vd_fin _, (vd_dm _).trans ?_⟩
        simp
      · intro w hw v
        refine b_zero _ ?_ v
        have hw' : (d : Int) < w := hw
        simp only [decide_eq_false_iff_not]
        omega
    · intro N c h d hd
      have h1 := congrFun (congrArg cq h) (d : Int)
      rw [cq_fold] at h1
      have h2 : ∀ e : Nat, (dm ((Vd (K := K) e).space (d : Int)) : Int) = if d = e then 1 else 0 := by
        intro e
        have := vd_dm (K := K) (decide ((d : Int) = (e : Int)))
        change ((dm (sl2SpaceB K (decide ((d : Int) = (e : Int)))) : Nat) : Int) = _
        rw [this]; simp
      simp only [h2] at h1
      have h3 : cq (L := sl2LieAlg K) K0.zero (d : Int) = 0 := rfl
      rw [h3] at h1
      simpa [hd] using h1
  · refine ⟨triv (fun _ => scalarSpace K), fun w => ⟨1, sc1⟩, ?_, fun n => sc1⟩
    rintro ⟨-, N, h⟩
    exact DecField.zero_ne_one (K := K) (h (N + 1) (by omega) (@DecField.one K _)).symm
  · intro W _ L M
    exact swindle M
  · exact ⟨small, big, inc, small_fin, big_fin, cok_inf⟩

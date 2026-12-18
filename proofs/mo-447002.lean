import OMAStatements.S_mo_447002
import Mathlib

open OMA.S_mo_447002
open scoped BigOperators

namespace OMA.P_mo_447002

def grp (G : Grp) : Group G.Carrier where
  one := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

def abgrp (G : Grp) (hc : ∀ a b, G.mul a b = G.mul b a) : CommGroup G.Carrier :=
  { grp G with mul_comm := hc }

lemma hom_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  letI := grp G
  letI := grp H
  exact (MonoidHom.mk' f.toFun f.map_mul).map_one

lemma evmap {G H : Grp} (f : GrpHom G H) (ρ : Nat → G.Carrier) (w : Word) :
    f.toFun (evalWord G ρ w) = evalWord H (fun i => f.toFun (ρ i)) w := by
  letI := grp G
  letI := grp H
  let F : G.Carrier →* H.Carrier := MonoidHom.mk' f.toFun f.map_mul
  induction w with
  | one => exact F.map_one
  | var i => rfl
  | inv w ih =>
    change F ((evalWord G ρ w)⁻¹) = _
    rw [map_inv, show F (evalWord G ρ w) = _ from ih]
    rfl
  | mul u v hu hv => exact (f.map_mul _ _).trans (congrArg₂ H.mul hu hv)

lemma quotLaw {G H : Grp} (f : GrpHom G H) (hf : Function.Surjective f.toFun)
    (w : Word) (hw : HoldsIn G w) : HoldsIn H w := by
  intro ρ
  choose σ hσ using fun i => hf (ρ i)
  have e := evmap f σ w
  rw [hw σ, hom_one] at e
  simpa only [hσ] using e.symm

lemma subLaw {G H : Grp} (f : GrpHom G H) (hf : Function.Injective f.toFun)
    (w : Word) (hw : HoldsIn H w) : HoldsIn G w := by
  intro ρ
  apply hf
  rw [evmap, hw, hom_one]

lemma product (G H : Grp) (w : Word) :
    HoldsIn (prodGrp G H) w ↔ HoldsIn G w ∧ HoldsIn H w := by
  let f : GrpHom (prodGrp G H) G := ⟨Prod.fst, fun _ _ => rfl⟩
  let g : GrpHom (prodGrp G H) H := ⟨Prod.snd, fun _ _ => rfl⟩
  constructor
  · intro hw
    exact ⟨quotLaw f (fun a => ⟨(a,H.one),rfl⟩) w hw,
      quotLaw g (fun b => ⟨(G.one,b),rfl⟩) w hw⟩
  · rintro ⟨hu,hv⟩ ρ
    exact Prod.ext ((evmap f ρ w).trans (hu _)) ((evmap g ρ w).trans (hv _))

lemma commlaw (G : Grp) (u v : Word) (ρ : Nat → G.Carrier)
    (h : evalWord G ρ u = G.one ∨ evalWord G ρ v = G.one) :
    evalWord G ρ (commWord u v) = G.one := by
  letI := grp G
  change (evalWord G ρ u)⁻¹ * (evalWord G ρ v)⁻¹ *
    evalWord G ρ u * evalWord G ρ v = 1
  rcases h with h | h
  · change evalWord G ρ u = (1 : G.Carrier) at h
    rw [h]; simp
  · change evalWord G ρ v = (1 : G.Carrier) at h
    rw [h]; simp

lemma subeval (G : Grp) (ρ : Nat → G.Carrier) (u : Word) (σ : Nat → Word) :
    evalWord G ρ (substWord u σ) = evalWord G (fun i => evalWord G ρ (σ i)) u := by
  induction u <;> simp_all [substWord, evalWord]

def vars : Word → Finset Nat
  | .one => ∅
  | .var i => {i}
  | .inv w => vars w
  | .mul u v => vars u ∪ vars v

lemma evalprod (G : Grp) (hc : ∀ a b, G.mul a b = G.mul b a)
    (ρ : Nat → G.Carrier) (w : Word) (s : Finset Nat) (hs : vars w ⊆ s) :
    letI := abgrp G hc
    evalWord G ρ w = ∏ i ∈ s, ρ i ^ expSum i w := by
  letI := abgrp G hc
  induction w with
  | one => simp [expSum, evalWord]; rfl
  | var j =>
    have hj : j ∈ s := hs (by simp [vars])
    rw [Finset.prod_eq_single_of_mem j hj]
    · simp [expSum, evalWord]
    · intro i hi hij
      simp [expSum, Ne.symm hij]
  | inv w ih =>
    change (evalWord G ρ w)⁻¹ = _
    rw [ih hs, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp [expSum]
  | mul u v hu hv =>
    have h₁ : vars u ⊆ s := Finset.subset_union_left.trans hs
    have h₂ : vars v ⊆ s := Finset.subset_union_right.trans hs
    change evalWord G ρ u * evalWord G ρ v = _
    rw [hu h₁, hv h₂, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp [expSum, zpow_add]

lemma poweval (G : Grp) (ρ : Nat → G.Carrier) (w : Word) (n : Nat) :
    letI := grp G
    evalWord G ρ (powWord w n) = evalWord G ρ w ^ n := by
  letI := grp G
  induction n with
  | zero => rfl
  | succ n ih =>
    change evalWord G ρ (powWord w n) * evalWord G ρ w = _
    rw [ih, pow_succ]

lemma abLaw (G : Grp) (hc : ∀ a b, G.mul a b = G.mul b a) (n : Nat)
    (hp : HoldsIn G (powWord (.var 0) n)) (w : Word)
    (hd : ∀ i, (n : Int) ∣ expSum i w) : HoldsIn G w := by
  letI := abgrp G hc
  intro ρ
  change evalWord G ρ w = 1
  rw [evalprod G hc ρ w (vars w) (Finset.Subset.refl _)]
  apply Finset.prod_eq_one
  intro i hi
  obtain ⟨k, hk⟩ := hd i
  have h := hp (fun _ => ρ i)
  rw [poweval] at h
  change ρ i ^ n = 1 at h
  rw [hk, zpow_mul, zpow_natCast, h, one_zpow]

abbrev zG (m : Nat) : Grp where
  Carrier := Multiplicative (ZMod m)
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

def zf (m : Nat) (hm : 0 < m) : GrpHom (zmodGrp m hm) (zG m) where
  toFun := fun a => Multiplicative.ofAdd (a.val : ZMod m)
  map_mul := by
    intro a b
    change Multiplicative.ofAdd (((a.val + b.val) % m : Nat) : ZMod m) =
      Multiplicative.ofAdd ((a.val : ZMod m) + (b.val : ZMod m))
    congr 1
    rw [ZMod.natCast_mod, Nat.cast_add]

lemma zfinj (m : Nat) (hm : 0 < m) : Function.Injective (zf m hm).toFun := by
  intro a b h
  apply Fin.ext
  have h' := congrArg (fun x : Multiplicative (ZMod m) => x.toAdd.val) h
  change (a.val : ZMod m).val = (b.val : ZMod m).val at h'
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h'

lemma zfsurj (m : Nat) (hm : 0 < m) : Function.Surjective (zf m hm).toFun := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro a
  change Multiplicative (ZMod m) at a
  refine ⟨⟨a.toAdd.val, ZMod.val_lt a.toAdd⟩, ?_⟩
  change Multiplicative.ofAdd (a.toAdd.val : ZMod m) = a
  simp

lemma expEval (m : Nat) (i : Nat) (w : Word) :
    evalWord (zG m) (fun j => @Multiplicative.ofAdd (ZMod m) (if j = i then 1 else 0)) w =
      Multiplicative.ofAdd (expSum i w : ZMod m) := by
  induction w with
  | one =>
    change (0 : ZMod m) = ((0 : Int) : ZMod m)
    simp
  | var j => by_cases h : j = i <;> simp [evalWord, expSum, h]
  | inv w ih =>
    change -(@Multiplicative.toAdd (ZMod m) (evalWord (zG m) _ w)) =
      (expSum i (.inv w) : ZMod m)
    rw [ih, expSum, Int.cast_neg]
    rfl
  | mul u v hu hv =>
    change (@Multiplicative.toAdd (ZMod m) (evalWord (zG m) _ u)) +
      (@Multiplicative.toAdd (ZMod m) (evalWord (zG m) _ v)) =
        (expSum i (.mul u v) : ZMod m)
    rw [hu, hv, expSum, Int.cast_add]
    rfl

lemma zlaw (m : Nat) (hm : 0 < m) (w : Word) :
    HoldsIn (zmodGrp m hm) w ↔ ∀ i, (m : Int) ∣ expSum i w := by
  constructor
  · intro h i
    have h' := quotLaw (zf m hm) (zfsurj m hm) w h
      (fun j => @Multiplicative.ofAdd (ZMod m) (if j = i then 1 else 0))
    rw [expEval] at h'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  · intro h
    apply subLaw (zf m hm) (zfinj m hm) w
    apply abLaw (zG m) (fun a b => mul_comm (a : Multiplicative (ZMod m)) (b : Multiplicative (ZMod m))) m _ w h
    intro ρ
    let a : ZMod m := @Multiplicative.toAdd (ZMod m) (ρ 0)
    have e : ∀ k : Nat, evalWord (zG m) ρ (powWord (.var 0) k) =
        @Multiplicative.ofAdd (ZMod m) ((k : ZMod m) * a) := by
      intro k
      induction k with
      | zero =>
        change (0 : ZMod m) = (0 : Nat) * a
        simp
      | succ k ih =>
        change (@Multiplicative.toAdd (ZMod m) (evalWord (zG m) ρ (powWord (.var 0) k))) + a =
          ((k + 1 : Nat) : ZMod m) * a
        rw [ih]
        change (k : ZMod m) * a + a = ((k + 1 : Nat) : ZMod m) * a
        push_cast
        ring
    rw [e]
    change (m : ZMod m) * a = 0
    simp [ZMod.natCast_self]

lemma comm_of_law (G : Grp) (h : HoldsIn G (commWord (.var 0) (.var 1))) :
    ∀ a b, G.mul a b = G.mul b a := by
  letI := grp G
  intro a b
  have he := h (fun i => if i = 0 then a else b)
  change (a⁻¹ * b⁻¹ * a * b : G.Carrier) = 1 at he
  change a * b = b * a
  have hh := congrArg (fun x => b * (a * x)) he
  simpa [mul_assoc] using hh

lemma semi (N H : Grp) (φ : GrpAction H N) (u : Word) (σ : Nat → Word)
    (hu : HoldsIn N u) (hv : ∀ i, HoldsIn H (σ i)) :
    HoldsIn (semidirectGrp N H φ) (substWord u σ) := by
  let S := semidirectGrp N H φ
  let f : GrpHom S H := ⟨Prod.snd, fun _ _ => rfl⟩
  let g : GrpHom N S := ⟨fun n => (n,H.one), fun a b => by
    apply Prod.ext
    · change N.mul a b = N.mul a (φ.act H.one b)
      rw [φ.act_one]
    · exact (H.one_mul _).symm⟩
  intro ρ
  rw [subeval]
  let r : Nat → N.Carrier := fun i => (evalWord S ρ (σ i)).1
  have he : ∀ i, g.toFun (r i) = evalWord S ρ (σ i) := by
    intro i
    exact Prod.ext rfl ((evmap f ρ (σ i)).trans (hv i _)).symm
  have e := evmap g r u
  rw [hu, hom_one] at e
  simpa only [he] using e.symm

end OMA.P_mo_447002

open OMA.P_mo_447002

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_447002.main := by
  letI : DecidableEq (zmodGrp 2 (by decide)).Carrier := inferInstanceAs (DecidableEq (Fin 2))
  letI : DecidableEq (zmodGrp 3 (by decide)).Carrier := inferInstanceAs (DecidableEq (Fin 3))
  letI : DecidableEq s3Grp.Carrier := inferInstanceAs (DecidableEq (Fin 3 × Fin 2))
  refine ⟨product, ?_, ?_, ?_, semi, ?_, ?_, ⟨@quotLaw, @subLaw⟩, ?_⟩
  · intro G H u v hu hv
    apply (product G H _).mpr
    exact ⟨fun ρ => commlaw G u v ρ (Or.inl (hu ρ)),
      fun ρ => commlaw H u v ρ (Or.inr (hv ρ))⟩
  · intro m n hm hn
    have hl : ∀ w, HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w ↔
        ∀ i, (m : Int) ∣ expSum i w ∧ (n : Int) ∣ expSum i w := by
      intro w
      rw [product, zlaw, zlaw]
      exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
    refine ⟨hl, ?_⟩
    intro K hc hp w hw
    apply abLaw K (comm_of_law K hc) (Nat.lcm m n) hp w
    intro i
    obtain ⟨h₁,h₂⟩ := (hl w).mp hw i
    exact Int.coe_lcm_dvd h₁ h₂
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ
      simp only [commWord, powWord, evalWord]
      generalize ρ 0 = a
      change Fin 2 at a
      fin_cases a <;> rfl
    · intro ρ
      simp only [commWord, powWord, evalWord]
      generalize ρ 0 = a
      change Fin 3 at a
      fin_cases a <;> rfl
    · intro h
      have e := ((product _ _ _).mp h).2 (fun _ => (1 : Fin 3))
      exact (by decide : ¬ _ ) e
    · intro h
      have e := ((product _ _ _).mp h).1 (fun _ => (1 : Fin 2))
      exact (by decide : ¬ _ ) e
  · refine ⟨?_, ?_, ?_⟩
    · intro ρ
      simp only [commWord, powWord, evalWord]
      generalize ρ 0 = a, ρ 1 = b, ρ 2 = c, ρ 3 = d
      change Fin 3 × Fin 2 at a b c d
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
    · intro ρ
      simp only [commWord, powWord, evalWord]
      generalize ρ 0 = a
      change Fin 3 × Fin 2 at a
      fin_cases a <;> rfl
    · intro ρ
      simp only [commWord, powWord, evalWord]
      generalize ρ 0 = a, ρ 1 = b
      change Fin 3 × Fin 2 at a b
      fin_cases a <;> fin_cases b <;> rfl
  · constructor
    · intro ρ
      simp only [commWord, powWord, evalWord]
      generalize ρ 0 = a, ρ 1 = b
      change Fin 3 × Fin 2 at a b
      fin_cases a <;> fin_cases b <;> rfl
    · intro h
      have e := h (fun i => if i = 0 then ((1 : Fin 3),(0 : Fin 2)) else ((0 : Fin 3),(1 : Fin 2)))
      exact (by decide : ¬ _) e
  · constructor
    · rfl
    · intro h
      have e := h (fun _ => ((1 : Fin 3),(0 : Fin 2)))
      exact (by decide : ¬ _) e

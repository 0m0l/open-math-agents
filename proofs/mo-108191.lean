import OMAStatements.S_mo_108191
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_108191

namespace X96M108191

def toI : (b : Bool) → (boolZMod b).carrier → Int
  | true, a => a
  | false, _ => 0

def ofI : (b : Bool) → Int → (boolZMod b).carrier
  | true, n => n
  | false, _ => ()

def mulH (n : Int) : (b1 b2 : Bool) → ZModHom (boolZMod b1) (boolZMod b2)
  | true, true =>
    { toFun := fun (a : Int) => (n * a : Int)
      map_zero := Int.mul_zero n
      map_add := fun (a b : Int) => Int.mul_add n a b
      map_neg := fun (a : Int) => Int.mul_neg n a }
  | b1, b2 => boolZModHom b1 b2

theorem zhom_ext {A B : ZModObj} (f g : ZModHom A B) (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  have : (fun a => h a) = (fun a => h a) := rfl
  simp only [ZModHom.mk.injEq]
  funext a; exact h a

theorem rephom_ext {P : DecPoset} {F G : PosetRep P} (η θ : RepHom F G)
    (h : ∀ w a, (η.app w).toFun a = (θ.app w).toFun a) : η = θ := by
  cases η; cases θ
  simp only [RepHom.mk.injEq]
  funext w
  exact zhom_ext _ _ (h w)

theorem int_hom (f : Int → Int) (hadd : ∀ x y : Int, f (x + y) = f x + f y)
    (hneg : ∀ x : Int, f (-x) = -f x) (hz : f 0 = 0) (a : Int) : f a = a * f 1 := by
  induction a using Int.induction_on with
  | zero => simp [hz]
  | succ k ih => rw [hadd, ih]; ring
  | pred k ih =>
    rw [sub_eq_add_neg, hadd, ih, hneg]; ring

theorem decToBool_iff {p : Prop} (d : Decidable p) : decToBool d = true ↔ p := by
  cases d <;> simp [decToBool, *]

theorem unit_eq {b : Bool} (hb : b = false) (a c : (boolZMod b).carrier) : a = c := by
  subst hb; rfl

theorem comp_lem (b1 b1' b2 b2' : Bool) (hw : ZModHom (boolZMod b1) (boolZMod b1'))
    (hy : ZModHom (boolZMod b2) (boolZMod b2')) (hb2 : b2 = true) (hb2' : b2' = true)
    (hnat : b1 = true → b1' = true → ∀ a, hy.toFun ((boolZModHom b1 b2).toFun a) =
      (boolZModHom b1' b2').toFun (hw.toFun a)) (a : (boolZMod b1).carrier) :
    (mulH (toI b2' (hy.toFun (ofI b2 1))) b1 b1').toFun a = hw.toFun a := by
  subst hb2 hb2'
  cases b1' with
  | false => cases b1 <;> rfl
  | true =>
    cases b1 with
    | false =>
      have := hw.map_zero
      exact this.symm
    | true =>
      have h1 := hnat rfl rfl
      let f : Int → Int := hw.toFun
      let g : Int → Int := hy.toFun
      have e : ∀ a : Int, g a = f a := fun a => h1 a
      have hi := int_hom f hw.map_add hw.map_neg hw.map_zero
      revert a
      change ∀ a : Int, g 1 * a = f a
      intro a
      rw [e, hi a, Int.mul_comm]

theorem right_lem (n : Int) (b2 b2' : Bool) (hb2 : b2 = true) (hb2' : b2' = true) :
    toI b2' ((mulH n b2 b2').toFun (ofI b2 1)) = n := by
  subst hb2 hb2'
  exact Int.mul_one n

theorem van_lem (b1 b1' b2 b2' : Bool) (hw : ZModHom (boolZMod b1) (boolZMod b1'))
    (hy : ZModHom (boolZMod b2) (boolZMod b2')) (hb2 : b2 = false) (hb2' : b2' = true)
    (hnat : b1 = true → b1' = true → ∀ a, hy.toFun ((boolZModHom b1 b2).toFun a) =
      (boolZModHom b1' b2').toFun (hw.toFun a)) (a : (boolZMod b1).carrier) :
    hw.toFun a = (boolZMod b1').zero := by
  subst hb2 hb2'
  cases b1' with
  | false => rfl
  | true =>
    cases b1 with
    | false => exact hw.map_zero
    | true =>
      have h1 := hnat rfl rfl a
      have hz := hy.map_zero
      exact (h1.symm.trans hz)

theorem nat1 (n : Int) (b1 b2 b1' b2' : Bool) (h1 : b2 = true → b1 = true)
    (h2 : b2' = true → b1' = true) (h3 : b1' = true → b1 = true) (h4 : b2' = true → b2 = true)
    (a : (boolZMod b1).carrier) :
    (mulH n b2 b2').toFun ((boolZModHom b1 b2).toFun a) =
      (boolZModHom b1' b2').toFun ((mulH n b1 b1').toFun a) := by
  cases b1 <;> cases b2 <;> cases b1' <;> cases b2' <;> simp at h1 h2 h3 h4 <;> rfl

theorem nat2 (n : Int) (b1 b2 b1' b2' : Bool) (h1 : b1 = true → b1' = true)
    (h2 : b2 = true → b2' = true) (h3 : b2' = true → b1' = true)
    (h4 : b1 = true → b2' = true → b2 = true)
    (a : (boolZMod b1).carrier) :
    (mulH n b2 b2').toFun ((boolZModHom b1 b2).toFun a) =
      (boolZModHom b1' b2').toFun ((mulH n b1 b1').toFun a) := by
  cases b1 <;> cases b2 <;> cases b1' <;> cases b2' <;> simp at h1 h2 h3 h4 <;>
    first | rfl | exact Int.mul_zero n

theorem clause1 (P : DecPoset) (x y : P.carrier) :
    (P.le y x → Nonempty (RepHom (stdInjective P x) (stdInjective P y) ≃ Int)) ∧
    (¬ P.le y x → ∀ (η : RepHom (stdInjective P x) (stdInjective P y)) (w : P.carrier) (a),
      (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  constructor
  · intro hyx
    refine ⟨{ toFun := fun η => toI _ ((η.app y).toFun (ofI _ 1))
              invFun := fun n => { app := fun w => mulH n _ _
                                   naturality := fun {w1 w2} h a => ?_ }
              left_inv := ?_
              right_inv := ?_ }⟩
    · apply nat1
      · intro h2; exact (decToBool_iff _).2 (P.le_trans h ((decToBool_iff _).1 h2))
      · intro h2; exact (decToBool_iff _).2 (P.le_trans h ((decToBool_iff _).1 h2))
      · intro h2; exact (decToBool_iff _).2 (P.le_trans ((decToBool_iff _).1 h2) hyx)
      · intro h2; exact (decToBool_iff _).2 (P.le_trans ((decToBool_iff _).1 h2) hyx)
    · intro η
      apply rephom_ext
      intro w a
      apply comp_lem
      · exact (decToBool_iff _).2 hyx
      · exact (decToBool_iff _).2 (P.le_refl y)
      · intro _ hb a
        exact η.naturality ((decToBool_iff _).1 hb) a
    · intro n
      apply right_lem
      · exact (decToBool_iff _).2 hyx
      · exact (decToBool_iff _).2 (P.le_refl y)
  · intro hyx η w a
    apply van_lem _ _ _ _ (η.app w) (η.app y)
    · cases h : P.decLe y x with
      | isTrue h' => exact absurd h' hyx
      | isFalse _ => rfl
    · exact (decToBool_iff _).2 (P.le_refl y)
    · intro _ hb a
      exact η.naturality ((decToBool_iff _).1 hb) a

theorem clause2 (P : DecPoset) (x y : P.carrier) :
    (x = y → Nonempty (RepHom (skyscraper P x) (stdInjective P y) ≃ Int)) ∧
    (x ≠ y → ∀ (η : RepHom (skyscraper P x) (stdInjective P y)) (w : P.carrier) (a),
      (η.app w).toFun a = ((stdInjective P y).obj w).zero) := by
  constructor
  · rintro rfl
    refine ⟨{ toFun := fun η => toI _ ((η.app x).toFun (ofI _ 1))
              invFun := fun n => { app := fun w => mulH n _ _
                                   naturality := fun {w1 w2} h a => ?_ }
              left_inv := ?_
              right_inv := ?_ }⟩
    · apply nat2
      · intro h1; exact (decToBool_iff _).2 (((decToBool_iff _).1 h1) ▸ P.le_refl x)
      · intro h1; exact (decToBool_iff _).2 (((decToBool_iff _).1 h1) ▸ P.le_refl x)
      · intro h2; exact (decToBool_iff _).2 (P.le_trans h ((decToBool_iff _).1 h2))
      · intro h1 h2
        have e1 := (decToBool_iff _).1 h1
        have e2 := (decToBool_iff _).1 h2
        subst e1
        exact (decToBool_iff _).2 (P.le_antisymm e2 h)
    · intro η
      apply rephom_ext
      intro w a
      apply comp_lem
      · exact (decToBool_iff _).2 rfl
      · exact (decToBool_iff _).2 (P.le_refl x)
      · intro hb _ a
        have e := (decToBool_iff _).1 hb
        exact η.naturality (e ▸ P.le_refl x) a
    · intro n
      apply right_lem
      · exact (decToBool_iff _).2 rfl
      · exact (decToBool_iff _).2 (P.le_refl x)
  · intro hxy η w a
    apply van_lem _ _ _ _ (η.app w) (η.app y)
    · cases h : P.decEq y x with
      | isTrue h' => exact absurd h'.symm hxy
      | isFalse _ => rfl
    · exact (decToBool_iff _).2 (P.le_refl y)
    · intro ha hb a
      exact η.naturality ((decToBool_iff _).1 hb) a

end X96M108191

namespace X96M108191

theorem chain_ext {P : DecPoset} {x y : P.carrier} {p : Nat} (c d : StrictChain P x y p)
    (h : ∀ k, c.vert k = d.vert k) : c = d := by
  cases c; cases d
  simp only [StrictChain.mk.injEq]
  funext k; exact h k

theorem sumFin_eq : ∀ (n : Nat) (f : Fin n → Int), sumFin n f = ∑ i : Fin n, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [sumFin, sumFin_eq n, Fin.sum_univ_castSucc]
    rfl

theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  split_ifs <;> omega

theorem drop_drop {P : DecPoset} {x y : P.carrier} {p : Nat} (c : StrictChain P x y (p + 2))
    (i : Fin (p + 1)) (j : Fin p) (hij : i.val ≤ j.val) :
    dropInterior (dropInterior c i) j =
      dropInterior (dropInterior c ⟨j.val + 1, by omega⟩) ⟨i.val, by omega⟩ := by
  apply chain_ext
  intro k
  simp only [dropInterior]
  split_ifs <;> (first | rfl | (congr 1; ext; simp only; omega) | omega)

def swp (p : Nat) (z : Fin (p + 1) × Fin p) : Fin (p + 1) × Fin p :=
  if h : z.1.val ≤ z.2.val then (⟨z.2.val + 1, by omega⟩, ⟨z.1.val, by omega⟩)
  else (⟨z.2.val, by omega⟩, ⟨z.1.val - 1, by omega⟩)

theorem dd_zero (P : DecPoset) (x y : P.carrier) (p : Nat) (f : IntervalCochain P x y p)
    (c : StrictChain P x y (p + 2)) :
    intervalDiff (p + 1) (intervalDiff p f) c = 0 := by
  unfold intervalDiff
  rw [sumFin_eq]
  simp only [sumFin_eq, Finset.mul_sum]
  rw [← Finset.sum_product' (f := fun i j => altSign i.val * (altSign j.val *
    f (dropInterior (dropInterior c i) j)))]
  apply Finset.sum_involution (fun z _ => swp p z)
  · rintro ⟨i, j⟩ _
    simp only [swp]
    split_ifs with h
    · simp only
      rw [← drop_drop c i j h, altSign_succ]; ring
    · simp only
      have h' : j.val ≤ i.val - 1 := by omega
      have := drop_drop c ⟨j.val, by omega⟩ ⟨i.val - 1, by omega⟩ h'
      have e : (⟨i.val - 1 + 1, by omega⟩ : Fin (p + 1)) = i := by ext; simp only; omega
      rw [e] at this
      have e2 : (⟨j.val, by omega⟩ : Fin p) = j := rfl
      rw [e2] at this
      rw [this]
      have hs : altSign i.val = - altSign (i.val - 1) := by
        rw [← altSign_succ]; congr 1; omega
      rw [hs]; ring
  · rintro ⟨i, j⟩ _ _ heq
    simp only [swp] at heq
    split_ifs at heq with h
    · have := congrArg (fun z => z.1.val) heq; simp only at this; omega
    · have := congrArg (fun z => z.1.val) heq; simp only at this; omega
  · intros; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ _
    simp only [swp]
    split_ifs with h1 h2 h2 <;> simp only at h1 h2 ⊢ <;>
      (first | (ext <;> simp only <;> omega) | omega)

end X96M108191

namespace X96M108191

theorem rank_le {P : DecPoset} {x y : P.carrier} {p : Nat} (rk : P.carrier → Nat)
    (hrk : ∀ a b, P.lt a b → rk a < rk b) (c : StrictChain P x y p) : rk x + p ≤ rk y := by
  have key : ∀ k (hk : k ≤ p), rk (c.vert ⟨k, by omega⟩) + k ≤ rk y := by
    intro k
    induction k with
    | zero => intro _; rw [c.start_eq]; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hrk _ _ (c.strict_desc ⟨k, by omega⟩)
      simp only at h2
      omega
  have := key p le_rfl
  rw [c.end_eq] at this
  exact this

theorem cob_of_empty {P : DecPoset} {x y : P.carrier} {p : Nat}
    (h : StrictChain P x y p → False) (f : IntervalCochain P x y p) :
    IsIntervalCoboundary P x y p f := by
  cases p with
  | zero => intro c; exact (h c).elim
  | succ p => exact ⟨fun _ => 0, fun c => (h c).elim⟩

def chain0 (P : DecPoset) (x : P.carrier) : StrictChain P x x 0 where
  vert := fun _ => x
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => i.elim0

def chain1 (P : DecPoset) (x y : P.carrier) (h : P.lt x y) : StrictChain P x y 1 where
  vert := fun k => if k.val = 0 then y else x
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    have : i.val = 0 := by omega
    simp [this]; exact h

theorem chain0_uniq {P : DecPoset} {x y : P.carrier} (c : StrictChain P x y 0) : x = y :=
  c.end_eq.symm.trans c.start_eq

theorem chain0_eq {P : DecPoset} {x : P.carrier} (c : StrictChain P x x 0) : c = chain0 P x := by
  apply chain_ext; intro k
  have : k = ⟨0, by omega⟩ := by ext; omega
  subst this; exact c.end_eq

theorem chain1_eq {P : DecPoset} {x y : P.carrier} (h : P.lt x y) (c : StrictChain P x y 1) :
    c = chain1 P x y h := by
  apply chain_ext; intro k
  rcases k with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact c.start_eq
  · exact c.end_eq

theorem eqv0 {P : DecPoset} {x : P.carrier}
    (hnext : StrictChain P x x 1 → False) :
    Nonempty (IntervalCohomology P x x 0 ≃ Int) := by
  refine ⟨{ toFun := Quot.lift (fun f => f.val (chain0 P x)) ?_
            invFun := fun n => Quot.mk _ ⟨fun _ => n, fun c => (hnext c).elim⟩
            left_inv := ?_
            right_inv := fun n => rfl }⟩
  · intro f1 f2 hr
    have := hr (chain0 P x)
    simp only at this
    omega
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      intro c
      rw [chain0_eq c]
      simp

theorem eqv1 {P : DecPoset} {x y : P.carrier} (h : P.lt x y)
    (hnext : StrictChain P x y 2 → False) :
    Nonempty (IntervalCohomology P x y 1 ≃ Int) := by
  refine ⟨{ toFun := Quot.lift (fun f => f.val (chain1 P x y h)) ?_
            invFun := fun n => Quot.mk _ ⟨fun _ => n, fun c => (hnext c).elim⟩
            left_inv := ?_
            right_inv := fun n => rfl }⟩
  · intro f1 f2 hr
    obtain ⟨g, hg⟩ := hr
    have := hg (chain1 P x y h)
    simp only [intervalDiff, sumFin] at this
    omega
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨fun _ => 0, fun c => ?_⟩
      rw [chain1_eq h c]
      simp [intervalDiff, sumFin]

end X96M108191

namespace X96M108191

theorem dia_lt (a b : DiamondElem) (h : diamondPoset.lt a b) : diamondRank a < diamondRank b := by
  obtain ⟨h1, h2⟩ := h
  change diamondLe a b at h1
  cases a <;> cases b <;> simp_all [diamondLe, diamondRank] <;> exact h2 rfl

theorem dia_rank {x y : DiamondElem} {p : Nat} (c : StrictChain diamondPoset x y p) :
    diamondRank x + p ≤ diamondRank y := rank_le diamondRank dia_lt c

theorem dbt : diamondPoset.lt DiamondElem.bot DiamondElem.top := ⟨trivial, by intro h; cases h⟩

def cL : StrictChain diamondPoset DiamondElem.bot DiamondElem.top 2 where
  vert := fun k => if k.val = 0 then .top else if k.val = 1 then .left else .bot
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    rcases i with ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · show diamondPoset.lt DiamondElem.left DiamondElem.top
      exact ⟨trivial, by intro h; cases h⟩
    · show diamondPoset.lt DiamondElem.bot DiamondElem.left
      exact ⟨trivial, by intro h; cases h⟩

def cR : StrictChain diamondPoset DiamondElem.bot DiamondElem.top 2 where
  vert := fun k => if k.val = 0 then .top else if k.val = 1 then .right else .bot
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    rcases i with ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · show diamondPoset.lt DiamondElem.right DiamondElem.top
      exact ⟨trivial, by intro h; cases h⟩
    · show diamondPoset.lt DiamondElem.bot DiamondElem.right
      exact ⟨trivial, by intro h; cases h⟩

theorem classify (c : StrictChain diamondPoset DiamondElem.bot DiamondElem.top 2) :
    c = cL ∨ c = cR := by
  have h0 := c.start_eq
  have h2 := c.end_eq
  have s0 := c.strict_desc ⟨0, by omega⟩
  have s1 := c.strict_desc ⟨1, by omega⟩
  simp only at s0 s1
  have e0 : c.vert ⟨0, by omega⟩ = .top := h0
  have e2 : c.vert ⟨2, by omega⟩ = .bot := h2
  rw [e0] at s0
  rw [e2] at s1
  have hv : c.vert ⟨1, by omega⟩ = .left ∨ c.vert ⟨1, by omega⟩ = .right := by
    obtain ⟨a1, a2⟩ := s0
    obtain ⟨b1, b2⟩ := s1
    revert a1 a2 b1 b2
    generalize c.vert ⟨1, by omega⟩ = v
    cases v <;> simp [diamondPoset, diamondLe]
  have key : ∀ k : Fin 3, k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
    intro k; rcases k with ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp
  rcases hv with hv | hv
  · left; apply chain_ext; intro k
    rcases key k with rfl | rfl | rfl
    · exact e0
    · exact hv
    · exact e2
  · right; apply chain_ext; intro k
    rcases key k with rfl | rfl | rfl
    · exact e0
    · exact hv
    · exact e2

theorem cL_ne : cL.vert ⟨1, by omega⟩ = .left := rfl
theorem cR_ne : cR.vert ⟨1, by omega⟩ = .right := rfl
theorem cL_ne' : cL.vert 1 = .left := rfl
theorem cR_ne' : cR.vert 1 = .right := rfl

def sel : DiamondElem → Int → Int
  | .left, n => n
  | _, _ => 0

theorem bt2 : Nonempty (IntervalCohomology diamondPoset DiamondElem.bot DiamondElem.top 2 ≃ Int) := by
  refine ⟨{ toFun := Quot.lift (fun f => f.val cL - f.val cR) ?_
            invFun := fun n => Quot.mk _ ⟨fun c => sel (c.vert ⟨1, by omega⟩) n,
              fun c => (by have := dia_rank c; simp [diamondRank] at this)⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro f1 f2 hr
    obtain ⟨g, hg⟩ := hr
    have a := hg cL
    have b := hg cR
    simp only [intervalDiff, sumFin] at a b
    rw [chain1_eq dbt (dropInterior cL _)] at a
    rw [chain1_eq dbt (dropInterior cR _)] at b
    omega
  · intro q
    induction q using Quot.ind with
    | mk f =>
      apply Quot.sound
      refine ⟨fun _ => -(f.val cR), fun c => ?_⟩
      rcases classify c with rfl | rfl
      · simp [intervalDiff, sumFin, altSign, cL_ne, cL_ne', sel]
      · simp [intervalDiff, sumFin, altSign, cR_ne, cR_ne', sel]
  · intro n
    exact Int.sub_zero n

theorem bt1 (f : IntervalCocycle diamondPoset DiamondElem.bot DiamondElem.top 1) :
    IsIntervalCoboundary diamondPoset DiamondElem.bot DiamondElem.top 1 f.val := by
  refine ⟨fun _ => 0, fun c => ?_⟩
  have h := f.property cL
  simp only [intervalDiff, sumFin] at h
  rw [chain1_eq dbt (dropInterior cL _)] at h
  rw [chain1_eq dbt c]
  simp [intervalDiff, sumFin, altSign] at h ⊢
  exact h.symm

theorem clause4 : ∀ (x y : DiamondElem), diamondPoset.le x y →
        Nonempty (IntervalCohomology diamondPoset x y (diamondRank y - diamondRank x) ≃ Int) ∧
        ∀ (p : Nat), p ≠ diamondRank y - diamondRank x →
          ∀ (f : IntervalCocycle diamondPoset x y p),
            IsIntervalCoboundary diamondPoset x y p f.val := by
  intro x y hxy
  change diamondLe x y at hxy
  cases x <;> cases y <;> simp only [diamondLe] at hxy <;> refine ⟨?_, ?_⟩ <;>
    (try exact eqv0 (fun c => by have := dia_rank c; simp [diamondRank] at this)) <;>
    (try exact eqv1 ⟨trivial, by intro h; cases h⟩ (fun c => by have := dia_rank c; simp [diamondRank] at this)) <;>
    (try exact bt2) <;>
    (intro p hp f
     rcases p with _ | _ | p
     all_goals first
       | exact absurd rfl hp
       | exact cob_of_empty (fun c => by have := dia_rank c; have h' := hp; simp only [diamondRank] at this h'; omega) _
       | exact cob_of_empty (fun c => by have := chain0_uniq c; cases this) _
       | exact bt1 f)

end X96M108191

namespace X96M108191

theorem c3_lt (a b : chain3Poset.carrier) (h : chain3Poset.lt a b) : a.val < b.val := by
  obtain ⟨h1, h2⟩ := h
  change a.val ≤ b.val at h1
  have : a.val ≠ b.val := fun e => h2 (Fin.ext e)
  omega

theorem c3_02 : chain3Poset.lt (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩ :=
  ⟨(by show (0 : Nat) ≤ 2; omega), by intro h; cases h⟩

def c3two : StrictChain chain3Poset (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩ 2 where
  vert := fun k => if k.val = 0 then ⟨2, by decide⟩ else if k.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  start_eq := rfl
  end_eq := rfl
  strict_desc := fun i => by
    rcases i with ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · show chain3Poset.lt (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩
      exact ⟨(by show (1 : Nat) ≤ 2; omega), by intro h; cases h⟩
    · show chain3Poset.lt (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩
      exact ⟨(by show (0 : Nat) ≤ 1; omega), by intro h; cases h⟩

theorem c3two_eq (c : StrictChain chain3Poset (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩ 2) :
    c = c3two := by
  have h0 := c.start_eq
  have h2 := c.end_eq
  have s0 : (c.vert ⟨1, by omega⟩).val < (c.vert ⟨0, by omega⟩).val :=
    c3_lt _ _ (c.strict_desc ⟨0, by omega⟩)
  have s1 : (c.vert ⟨2, by omega⟩).val < (c.vert ⟨1, by omega⟩).val :=
    c3_lt _ _ (c.strict_desc ⟨1, by omega⟩)
  have e0 : c.vert ⟨0, by omega⟩ = ⟨2, by decide⟩ := h0
  have e2 : c.vert ⟨2, by omega⟩ = ⟨0, by decide⟩ := h2
  rw [e0] at s0
  rw [e2] at s1
  have e1 : c.vert ⟨1, by omega⟩ = ⟨1, by decide⟩ := by
    apply Fin.ext; simp only at s0 s1 ⊢; omega
  apply chain_ext; intro k
  rcases k with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

theorem clause5 :
    Nonempty (PosetIso chain3Poset chain3Poset.op) ∧
      Nonempty (RepHom (stdInjective chain3Poset.op ⟨0, by decide⟩)
        (stdInjective chain3Poset.op ⟨2, by decide⟩) ≃ Int) ∧
      ∀ (p : Nat) (f : IntervalCocycle chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p),
        IsIntervalCoboundary chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p f.val := by
  refine ⟨⟨{ toEquiv := Fin.revPerm, map_le_iff := ?_ }⟩, ?_, ?_⟩
  · intro a b
    revert a b
    change ∀ a b : Fin 3, (Fin.rev b).val ≤ (Fin.rev a).val ↔ a.val ≤ b.val
    intro a b
    simp only [Fin.val_rev]
    omega
  · exact (clause1 chain3Poset.op _ _).1 (show (0 : Nat) ≤ 2 by omega)
  · intro p f
    rcases p with _ | _ | _ | p
    · exact cob_of_empty (fun c => by have := chain0_uniq c; cases this) _
    · refine ⟨fun _ => 0, fun c => ?_⟩
      have h := f.property c3two
      simp only [intervalDiff, sumFin] at h
      rw [chain1_eq c3_02 (dropInterior c3two _)] at h
      rw [chain1_eq c3_02 c]
      simp [intervalDiff, sumFin, altSign] at h ⊢
      exact h.symm
    · refine ⟨fun _ => f.val c3two, fun c => ?_⟩
      rw [c3two_eq c]
      simp [intervalDiff, sumFin, altSign]
    · exact cob_of_empty (fun c => by
        have := rank_le (fun a => Fin.val (n := 3) a) c3_lt c
        simp only at this
        omega) _

end X96M108191

theorem OMA.solution : type_of% @OMA.S_mo_108191.main :=
  ⟨X96M108191.clause1, X96M108191.clause2, X96M108191.dd_zero, X96M108191.clause4,
    X96M108191.clause5⟩

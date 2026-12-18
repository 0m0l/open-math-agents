import OMAStatements.S_mo_310736

/-!
# Proof of MathOverflow 310736: k-invariants as extension classes

Purely constructive (`[propext, Quot.sound]`, zero `Classical.choice`) proof of
`OMA.S_mo_310736.main`.
-/

namespace OMA.P_mo_310736

open OMA.S_mo_310736

/-! ### Section 1: `ℤ[G]`-Module Algebra, Quotients, Cohomology, and Projective Lifting -/

section GModLemmas

variable {G : Type} [Group G]

private lemma gmod_add_zero (M : GMod G) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma gmod_add_neg_cancel (M : GMod G) (x : M.carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private lemma gmod_neg_zero (M : GMod G) : M.neg M.zero = M.zero := by
  have h := M.neg_add_cancel M.zero
  rw [gmod_add_zero] at h
  exact h

private lemma gmod_neg_neg (M : GMod G) (x : M.carrier) : M.neg (M.neg x) = x := by
  have h := congrArg (M.add (M.neg (M.neg x))) (M.neg_add_cancel x)
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, gmod_add_zero] at h
  exact h.symm

private lemma gmod_neg_add (M : GMod G) (a b : M.carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have hsum : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc (M.neg a) b,
        gmod_add_neg_cancel, gmod_add_zero, gmod_add_neg_cancel]
  have h := congrArg (M.add (M.neg (M.add a b))) hsum
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, gmod_add_zero] at h
  exact h.symm

private lemma gmod_act_zero (M : GMod G) (g : G) : M.act g M.zero = M.zero := by
  have h := M.act_add g M.zero M.zero
  rw [M.zero_add] at h
  have h' := congrArg (M.add (M.neg (M.act g M.zero))) h
  rw [M.neg_add_cancel, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h'
  exact h'.symm

private lemma gmod_act_neg (M : GMod G) (g : G) (x : M.carrier) :
    M.act g (M.neg x) = M.neg (M.act g x) := by
  have h := M.act_add g (M.neg x) x
  rw [M.neg_add_cancel, gmod_act_zero] at h
  have h' := congrArg (M.add (M.neg (M.act g x))) h
  rw [gmod_add_zero, M.add_comm (M.act g (M.neg x)), ← M.add_assoc, M.neg_add_cancel,
      M.zero_add] at h'
  exact h'.symm

private def gmodHom_cast {A₁ A₂ B₁ B₂ : GMod G} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : GModHom A₁ B₁) : GModHom A₂ B₂ := by
  subst hA; subst hB; exact f

private def gmodHom_comp {A B C : GMod G} (g : GModHom B C) (f : GModHom A B) : GModHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]
  map_act := fun r x => by rw [f.map_act, g.map_act]

private def gmodHom_zero (A B : GMod G) : GModHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => (gmod_neg_zero B).symm
  map_act := fun g _ => (gmod_act_zero B g).symm

private def gmodHom_add {A B : GMod G} (f g : GModHom A B) : GModHom A B where
  toFun := fun x => B.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, B.zero_add]
  map_add := fun x y => by
    rw [f.map_add, g.map_add, B.add_assoc, ← B.add_assoc (f.toFun y),
        B.add_comm (f.toFun y) (g.toFun x), B.add_assoc (g.toFun x), ← B.add_assoc]
  map_neg := fun x => by rw [f.map_neg, g.map_neg, gmod_neg_add]
  map_act := fun r x => by rw [f.map_act, g.map_act, B.act_add]

private def gmodHom_neg {A B : GMod G} (f : GModHom A B) : GModHom A B where
  toFun := fun x => B.neg (f.toFun x)
  map_zero := by rw [f.map_zero, gmod_neg_zero]
  map_add := fun x y => by rw [f.map_add, gmod_neg_add]
  map_neg := fun x => by rw [f.map_neg]
  map_act := fun r x => by rw [f.map_act, gmod_act_neg]

private def gmodHom_sub {A B : GMod G} (f g : GModHom A B) : GModHom A B :=
  gmodHom_add f (gmodHom_neg g)

private lemma gmodQuotRel_refl (M : GMod G) (S : GModSub M) (x : M.carrier) :
    GModQuotRel M S x x := by
  show S.mem (M.add x (M.neg x))
  rw [gmod_add_neg_cancel]
  exact S.zero_mem

private lemma gmodQuotRel_symm (M : GMod G) (S : GModSub M) {x y : M.carrier}
    (h : GModQuotRel M S x y) : GModQuotRel M S y x := by
  show S.mem (M.add y (M.neg x))
  have h1 := S.neg_mem h
  rw [gmod_neg_add, gmod_neg_neg, M.add_comm] at h1
  exact h1

private lemma gmodQuotRel_trans (M : GMod G) (S : GModSub M) {x y z : M.carrier}
    (h₁ : GModQuotRel M S x y) (h₂ : GModQuotRel M S y z) : GModQuotRel M S x z := by
  show S.mem (M.add x (M.neg z))
  have hsum := S.add_mem h₁ h₂
  rw [M.add_assoc, ← M.add_assoc (M.neg y), M.neg_add_cancel, M.zero_add] at hsum
  exact hsum

private lemma gmodQuot_mk_eq_iff (M : GMod G) (S : GModSub M) (x y : M.carrier) :
    Quot.mk (GModQuotRel M S) x = Quot.mk (GModQuotRel M S) y ↔
      S.mem (M.add x (M.neg y)) := by
  constructor
  · intro h
    let pred : Quot (GModQuotRel M S) → Prop :=
      Quot.lift (fun z => GModQuotRel M S x z) (fun _ _ hrel =>
        propext ⟨fun h1 => gmodQuotRel_trans M S h1 hrel,
                 fun h2 => gmodQuotRel_trans M S h2 (gmodQuotRel_symm M S hrel)⟩)
    have hx : pred (Quot.mk (GModQuotRel M S) x) := gmodQuotRel_refl M S x
    rw [h] at hx
    exact hx
  · intro h
    exact Quot.sound h

private lemma cohomologous_refl (P : AugChainComplex G) (M : GMod G) (k : Nat)
    (θ : Cocycle P M (k + 1)) : Cohomologous P M k θ θ :=
  ⟨gmodHom_zero (P.obj k) M, fun x => gmod_add_neg_cancel M (θ.toHom.toFun x)⟩

private lemma cohomologous_symm (P : AugChainComplex G) (M : GMod G) (k : Nat)
    {θ₁ θ₂ : Cocycle P M (k + 1)} (h : Cohomologous P M k θ₁ θ₂) :
    Cohomologous P M k θ₂ θ₁ := by
  rcases h with ⟨α, hα⟩
  refine ⟨gmodHom_neg α, fun x => ?_⟩
  have h1 := congrArg M.neg (hα x)
  rw [gmod_neg_add, gmod_neg_neg, M.add_comm] at h1
  exact h1

private lemma cohomologous_trans (P : AugChainComplex G) (M : GMod G) (k : Nat)
    {θ₁ θ₂ θ₃ : Cocycle P M (k + 1)}
    (h₁ : Cohomologous P M k θ₁ θ₂) (h₂ : Cohomologous P M k θ₂ θ₃) :
    Cohomologous P M k θ₁ θ₃ := by
  rcases h₁ with ⟨α₁, hα₁⟩
  rcases h₂ with ⟨α₂, hα₂⟩
  refine ⟨gmodHom_add α₁ α₂, fun x => ?_⟩
  show M.add (θ₁.toHom.toFun x) (M.neg (θ₃.toHom.toFun x)) =
    M.add (α₁.toFun ((P.d k).toFun x)) (α₂.toFun ((P.d k).toFun x))
  rw [← hα₁ x, ← hα₂ x, M.add_assoc, ← M.add_assoc (M.neg (θ₂.toHom.toFun x)),
      M.neg_add_cancel, M.zero_add]

private lemma cohomClass_eq_iff (P : AugChainComplex G) (M : GMod G) (k : Nat)
    (θ₁ θ₂ : Cocycle P M (k + 1)) :
    cohomClass θ₁ = cohomClass θ₂ ↔ Cohomologous P M k θ₁ θ₂ := by
  constructor
  · intro h
    let pred : Cohomology P M k → Prop :=
      Quot.lift (fun θ => Cohomologous P M k θ₁ θ) (fun _ _ hrel =>
        propext ⟨fun h1 => cohomologous_trans P M k h1 hrel,
                 fun h2 => cohomologous_trans P M k h2 (cohomologous_symm P M k hrel)⟩)
    have h1 : pred (cohomClass θ₁) := cohomologous_refl P M k θ₁
    rw [h] at h1
    exact h1
  · intro h
    exact Quot.sound h

/-- Constructive projective lifting into the image of a homomorphism `p : A → B`. -/
private lemma lift_into_im {P A B : GMod G} (hP : IsProjective P)
    (p : GModHom A B) (f : GModHom P B)
    (hsub : ∀ x, ∃ a, p.toFun a = f.toFun x) :
    ∃ g : GModHom P A, ∀ x, p.toFun (g.toFun x) = f.toFun x := by
  let p' : GModHom A p.im.toGMod :=
    { toFun := fun a => ⟨p.toFun a, ⟨a, rfl⟩⟩
      map_zero := Subtype.ext p.map_zero
      map_add := fun x y => Subtype.ext (p.map_add x y)
      map_neg := fun x => Subtype.ext (p.map_neg x)
      map_act := fun r x => Subtype.ext (p.map_act r x) }
  have hp'_surj : ∀ b : p.im.toGMod.carrier, ∃ a, p'.toFun a = b := fun ⟨_, a, ha⟩ =>
    ⟨a, Subtype.ext ha⟩
  let f' : GModHom P p.im.toGMod :=
    { toFun := fun x => ⟨f.toFun x, hsub x⟩
      map_zero := Subtype.ext f.map_zero
      map_add := fun x y => Subtype.ext (f.map_add x y)
      map_neg := fun x => Subtype.ext (f.map_neg x)
      map_act := fun r x => Subtype.ext (f.map_act r x) }
  rcases hP A p.im.toGMod p' hp'_surj f' with ⟨g, hg⟩
  exact ⟨g, fun x => congrArg Subtype.val (hg x)⟩

end GModLemmas

/-! ### Section 2: Part 1 — Existence & Uniqueness of Yoneda Extension Lifts -/

section YonedaComparison

variable {G : Type} [Group G]

/-- Partial low-degree comparison lift up to degree `k ≤ m`. -/
private structure PartialLift {M : GMod G} {m : Nat}
    (P : AugChainComplex G) (E : YonedaExt G M m) (k : Nat) (hk : k ≤ m) where
  map : (q : Nat) → (hq : q ≤ k) → GModHom (P.obj q) (E.low ⟨q, by omega⟩)
  aug_comm : ∀ x, E.aug.toFun ((map 0 (Nat.zero_le k)).toFun x) = P.aug.toFun x
  low_comm : ∀ (q : Nat) (hq : q < k) x,
    (E.dLow ⟨q, by omega⟩).toFun ((map (q + 1) (by omega)).toFun x) =
      (map q (by omega)).toFun ((P.d q).toFun x)

private lemma exists_partialLift {M : GMod G} {m : Nat}
    (P : AugChainComplex G) (hP : IsProjectiveResolution P)
    (E : YonedaExt G M m) :
    ∀ (k : Nat) (hk : k ≤ m), Nonempty (PartialLift P E k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rcases hP.1 0 (E.low ⟨0, Nat.zero_lt_succ m⟩) (trivZMod G) E.aug E.aug_surj P.aug with ⟨f₀, hf₀⟩
    refine ⟨{
      map := fun q hq =>
        gmodHom_cast (congrArg P.obj (by omega)) (congrArg E.low (Fin.ext (by dsimp only [Fin.succ]; omega))) f₀
      aug_comm := fun x => hf₀ x
      low_comm := fun _ hq => absurd hq (Nat.not_lt_zero _) }⟩
  | succ r ih =>
    intro hk
    have hr : r ≤ m := by omega
    rcases ih hr with ⟨prev⟩
    have hrm : r < m := by omega
    let rhs : GModHom (P.obj (r + 1)) (E.low ⟨r, by omega⟩) :=
      gmodHom_comp (prev.map r (Nat.le_refl r)) (P.d r)
    have hsub : ∀ x, ∃ y, (E.dLow ⟨r, hrm⟩).toFun y = rhs.toFun x := by
      intro x
      cases r with
      | zero =>
        have haug : E.aug.toFun (rhs.toFun x) = (trivZMod G).zero := by
          show E.aug.toFun ((prev.map 0 (Nat.le_refl 0)).toFun ((P.d 0).toFun x)) =
            (trivZMod G).zero
          rw [prev.aug_comm, P.aug_comp_d]
        exact (E.exact_zero_succ hrm (rhs.toFun x)).1 haug
      | succ r' =>
        have hker : (E.dLow ⟨r', by omega⟩).toFun (rhs.toFun x) =
            (E.low ⟨r', by omega⟩).zero := by
          have hcomm := prev.low_comm r' (Nat.lt_succ_self r') ((P.d (r' + 1)).toFun x)
          exact hcomm.trans (by
            rw [P.d_comp_d r' x]
            exact (prev.map r' (by omega)).map_zero)
        exact (E.exact_low r' hrm (rhs.toFun x)).1 hker
    rcases lift_into_im (hP.1 (r + 1)) (E.dLow ⟨r, hrm⟩) rhs hsub with ⟨fnext, hfnext⟩
    refine ⟨{
      map := fun q hq =>
        if hqr : q ≤ r then
          prev.map q hqr
        else
          gmodHom_cast (congrArg P.obj (by omega)) (congrArg E.low (Fin.ext (by dsimp only [Fin.succ]; omega))) fnext
      aug_comm := fun x => by
        have h0 : (0 : Nat) ≤ r := Nat.zero_le r
        simp only [h0, ↓reduceDIte]
        exact prev.aug_comm x
      low_comm := fun q hq x => by
        by_cases hqr : q < r
        · have h1 : q + 1 ≤ r := by omega
          have h2 : q ≤ r := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact prev.low_comm q hqr x
        · have hqeq : q = r := by omega
          subst hqeq
          have h1 : ¬ (q + 1 ≤ q) := by omega
          have h2 : q ≤ q := Nat.le_refl q
          simp only [h1, h2, ↓reduceDIte]
          exact hfnext x }⟩

private lemma exists_extLift {M : GMod G} {m : Nat}
    (P : AugChainComplex G) (hP : IsProjectiveResolution P)
    (E : YonedaExt G M m) : Nonempty (ExtLift P E) := by
  rcases exists_partialLift P hP E m (Nat.le_refl m) with ⟨pl⟩
  let rhsTop : GModHom (P.obj (m + 1)) (E.low (Fin.last m)) :=
    gmodHom_comp (pl.map m (Nat.le_refl m)) (P.d m)
  have hsubTop : ∀ x, ∃ y, E.dTop.toFun y = rhsTop.toFun x := by
    intro x
    cases m with
    | zero =>
      have haug : E.aug.toFun (rhsTop.toFun x) = (trivZMod G).zero := by
        show E.aug.toFun ((pl.map 0 (Nat.le_refl 0)).toFun ((P.d 0).toFun x)) =
          (trivZMod G).zero
        rw [pl.aug_comm, P.aug_comp_d]
      exact (E.exact_zero_base rfl (rhsTop.toFun x)).1 haug
    | succ m' =>
      have hm_pos : 0 < m' + 1 := Nat.zero_lt_succ m'
      have hker : (E.dLow ⟨m', Nat.lt_succ_self m'⟩).toFun (rhsTop.toFun x) =
          (E.low ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m')⟩).zero := by
        have hcomm := pl.low_comm m' (Nat.lt_succ_self m') ((P.d (m' + 1)).toFun x)
        exact hcomm.trans (by
          rw [P.d_comp_d m' x]
          exact (pl.map m' (by omega)).map_zero)
      exact (E.exact_mid_top hm_pos (rhsTop.toFun x)).1 hker
  rcases lift_into_im (hP.1 (m + 1)) E.dTop rhsTop hsubTop with ⟨fTop, hfTop⟩
  let rhsCoc : GModHom (P.obj (m + 2)) E.top := gmodHom_comp fTop (P.d (m + 1))
  have hsubCoc : ∀ x, ∃ a, E.incl.toFun a = rhsCoc.toFun x := by
    intro x
    have hker : E.dTop.toFun (rhsCoc.toFun x) = (E.low (Fin.last m)).zero := by
      show E.dTop.toFun (fTop.toFun ((P.d (m + 1)).toFun x)) = (E.low (Fin.last m)).zero
      rw [hfTop ((P.d (m + 1)).toFun x)]
      show (pl.map m (Nat.le_refl m)).toFun ((P.d m).toFun ((P.d (m + 1)).toFun x)) = _
      rw [P.d_comp_d m x]
      exact (pl.map m (Nat.le_refl m)).map_zero
    exact (E.exact_top (rhsCoc.toFun x)).1 hker
  rcases lift_into_im (hP.1 (m + 2)) E.incl rhsCoc hsubCoc with ⟨θHom, hθHom⟩
  let θ : Cocycle P M (m + 2) :=
    { toHom := θHom
      isCocycle := fun x => E.incl_inj _ _ (by
        rw [hθHom ((P.d (m + 2)).toFun x), E.incl.map_zero]
        show fTop.toFun ((P.d (m + 1)).toFun ((P.d (m + 2)).toFun x)) = E.top.zero
        rw [P.d_comp_d (m + 1) x, fTop.map_zero]) }
  exact ⟨{
    mapLow := fun q => pl.map q.val (by omega)
    mapTop := fTop
    aug_comm := pl.aug_comm
    low_comm := fun q x => pl.low_comm q.val q.isLt x
    top_comm := hfTop
    cocycle := θ
    incl_cocycle := hθHom }⟩

/-- Partial chain homotopy between two lifts `L₁, L₂ : ExtLift P E` up to degree `k < m`. -/
private structure PartialHomotopy {M : GMod G} {m : Nat}
    {P : AugChainComplex G} {E : YonedaExt G M m}
    (L₁ L₂ : ExtLift P E) (k : Nat) (hk : k < m) where
  h : (q : Nat) → (hq : q ≤ k) → GModHom (P.obj q) (E.low ⟨q + 1, by omega⟩)
  h_zero : ∀ x,
    (E.dLow ⟨0, by omega⟩).toFun ((h 0 (Nat.zero_le k)).toFun x) =
      (E.low ⟨0, Nat.zero_lt_succ m⟩).add
        ((L₁.mapLow ⟨0, Nat.zero_lt_succ m⟩).toFun x)
        ((E.low ⟨0, Nat.zero_lt_succ m⟩).neg ((L₂.mapLow ⟨0, Nat.zero_lt_succ m⟩).toFun x))
  h_step : ∀ (q : Nat) (hq : q < k) x,
    (E.low ⟨q + 1, by omega⟩).add
      ((E.dLow ⟨q + 1, by omega⟩).toFun ((h (q + 1) (by omega)).toFun x))
      ((h q (by omega)).toFun ((P.d q).toFun x)) =
    (E.low ⟨q + 1, by omega⟩).add
      ((L₁.mapLow ⟨q + 1, by omega⟩).toFun x)
      ((E.low ⟨q + 1, by omega⟩).neg ((L₂.mapLow ⟨q + 1, by omega⟩).toFun x))

private lemma exists_partialHomotopy {M : GMod G} {m : Nat}
    (P : AugChainComplex G) (hP : IsProjectiveResolution P)
    (E : YonedaExt G M m) (L₁ L₂ : ExtLift P E) :
    ∀ (k : Nat) (hk : k < m), Nonempty (PartialHomotopy L₁ L₂ k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    let δ₀ : GModHom (P.obj 0) (E.low ⟨0, Nat.zero_lt_succ m⟩) :=
      gmodHom_sub (L₁.mapLow ⟨0, Nat.zero_lt_succ m⟩) (L₂.mapLow ⟨0, Nat.zero_lt_succ m⟩)
    have hsub : ∀ x, ∃ y, (E.dLow ⟨0, hk⟩).toFun y = δ₀.toFun x := by
      intro x
      have haug : E.aug.toFun (δ₀.toFun x) = (trivZMod G).zero := by
        show E.aug.toFun ((E.low ⟨0, Nat.zero_lt_succ m⟩).add
          ((L₁.mapLow ⟨0, Nat.zero_lt_succ m⟩).toFun x)
          ((E.low ⟨0, Nat.zero_lt_succ m⟩).neg ((L₂.mapLow ⟨0, Nat.zero_lt_succ m⟩).toFun x))) =
          (trivZMod G).zero
        rw [E.aug.map_add, E.aug.map_neg, L₁.aug_comm, L₂.aug_comm, gmod_add_neg_cancel]
      exact (E.exact_zero_succ hk (δ₀.toFun x)).1 haug
    rcases lift_into_im (hP.1 0) (E.dLow ⟨0, hk⟩) δ₀ hsub with ⟨h₀, hh₀⟩
    refine ⟨{
      h := fun q hq =>
        gmodHom_cast (congrArg P.obj (by omega)) (congrArg E.low (Fin.ext (by dsimp only [Fin.succ]; omega))) h₀
      h_zero := hh₀
      h_step := fun _ hq => absurd hq (Nat.not_lt_zero _) }⟩
  | succ r ih =>
    intro hk
    have hr : r < m := by omega
    rcases ih hr with ⟨prev⟩
    let δr1 : GModHom (P.obj (r + 1)) (E.low ⟨r + 1, by omega⟩) :=
      gmodHom_sub (L₁.mapLow ⟨r + 1, by omega⟩) (L₂.mapLow ⟨r + 1, by omega⟩)
    let u : GModHom (P.obj (r + 1)) (E.low ⟨r + 1, by omega⟩) :=
      gmodHom_sub δr1 (gmodHom_comp (prev.h r (Nat.le_refl r)) (P.d r))
    have hsub : ∀ x, ∃ y, (E.dLow ⟨r + 1, hk⟩).toFun y = u.toFun x := by
      intro x
      have hker : (E.dLow ⟨r, hr⟩).toFun (u.toFun x) = (E.low ⟨r, by omega⟩).zero := by
        have ha1 := (E.dLow ⟨r, hr⟩).map_add
          (δr1.toFun x)
          ((E.low (⟨r, hr⟩ : Fin m).succ).neg ((prev.h r (Nat.le_refl r)).toFun ((P.d r).toFun x)))
        have ha2 := (E.dLow ⟨r, hr⟩).map_add
          ((L₁.mapLow ⟨r + 1, by omega⟩).toFun x)
          ((E.low (⟨r, hr⟩ : Fin m).succ).neg ((L₂.mapLow ⟨r + 1, by omega⟩).toFun x))
        have hn1 := (E.dLow ⟨r, hr⟩).map_neg ((L₂.mapLow ⟨r + 1, by omega⟩).toFun x)
        have hn2 := (E.dLow ⟨r, hr⟩).map_neg ((prev.h r (Nat.le_refl r)).toFun ((P.d r).toFun x))
        have hL1 := L₁.low_comm ⟨r, hr⟩ x
        have hL2 := L₂.low_comm ⟨r, hr⟩ x
        refine ha1.trans ?_
        dsimp only [δr1, gmodHom_sub, gmodHom_add, gmodHom_neg, Fin.succ, Fin.castSucc] at ha2 hn1 hn2 hL1 hL2 ⊢
        rw [ha2, hn1, hn2, hL1, hL2]
        cases r with
        | zero =>
          rw [prev.h_zero ((P.d 0).toFun x)]; exact gmod_add_neg_cancel _ _
        | succ r' =>
          have hstep := prev.h_step r' (Nat.lt_succ_self r') ((P.d (r' + 1)).toFun x)
          have hpd : (prev.h r' (by omega)).toFun ((P.d r').toFun ((P.d (r' + 1)).toFun x)) =
              (E.low ⟨r' + 1, by omega⟩).zero := by
            rw [P.d_comp_d r' x]
            exact (prev.h r' (by omega)).map_zero
          rw [hpd, gmod_add_zero] at hstep
          rw [hstep]; exact gmod_add_neg_cancel _ _
      exact (E.exact_low r hk (u.toFun x)).1 hker
    rcases lift_into_im (hP.1 (r + 1)) (E.dLow ⟨r + 1, hk⟩) u hsub with ⟨hnext, hhnext⟩
    refine ⟨{
      h := fun q hq =>
        if hqr : q ≤ r then
          prev.h q hqr
        else
          gmodHom_cast (congrArg P.obj (by omega)) (congrArg E.low (Fin.ext (by dsimp only [Fin.succ]; omega))) hnext
      h_zero := fun x => by
        have h0 : (0 : Nat) ≤ r := Nat.zero_le r
        simp only [h0, ↓reduceDIte]
        exact prev.h_zero x
      h_step := fun q hq x => by
        by_cases hqr : q < r
        · have h1 : q + 1 ≤ r := by omega
          have h2 : q ≤ r := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact prev.h_step q hqr x
        · have hqeq : q = r := by omega
          subst hqeq
          have h1 : ¬ (q + 1 ≤ q) := by omega
          have h2 : q ≤ q := Nat.le_refl q
          simp only [h1, h2, ↓reduceDIte]
          have hEq := hhnext x
          show (E.low ⟨q + 1, by omega⟩).add
            ((E.dLow ⟨q + 1, hk⟩).toFun (hnext.toFun x))
            ((prev.h q (Nat.le_refl q)).toFun ((P.d q).toFun x)) = _
          rw [hEq]
          show (E.low ⟨q + 1, by omega⟩).add
            ((E.low ⟨q + 1, by omega⟩).add
              (δr1.toFun x)
              ((E.low ⟨q + 1, by omega⟩).neg ((prev.h q (Nat.le_refl q)).toFun ((P.d q).toFun x))))
            ((prev.h q (Nat.le_refl q)).toFun ((P.d q).toFun x)) = _
          rw [(E.low ⟨q + 1, by omega⟩).add_assoc,
              (E.low ⟨q + 1, by omega⟩).neg_add_cancel, gmod_add_zero]; rfl }⟩

/-- Uniqueness of the Yoneda extension class in `H^{n+1}(P_*; M)` across all comparison lifts. -/
private theorem extLift_cohomClass_eq {M : GMod G} {m : Nat}
    (P : AugChainComplex G) (hP : IsProjectiveResolution P)
    (E : YonedaExt G M m) (L₁ L₂ : ExtLift P E) :
    cohomClass L₁.cocycle = cohomClass L₂.cocycle := by
  have hhTop : ∃ hTop : GModHom (P.obj m) E.top, ∀ x,
      E.dTop.toFun (hTop.toFun ((P.d m).toFun x)) =
        (E.low (Fin.last m)).add
          ((L₁.mapLow (Fin.last m)).toFun ((P.d m).toFun x))
          ((E.low (Fin.last m)).neg ((L₂.mapLow (Fin.last m)).toFun ((P.d m).toFun x))) := by
    cases m with
    | zero =>
      let δ₀ : GModHom (P.obj 0) (E.low (Fin.last 0)) :=
        gmodHom_sub (L₁.mapLow (Fin.last 0)) (L₂.mapLow (Fin.last 0))
      have hsub : ∀ x, ∃ y, E.dTop.toFun y = δ₀.toFun x := by
        intro x
        have haug : E.aug.toFun (δ₀.toFun x) = (trivZMod G).zero := by
          show E.aug.toFun ((E.low ⟨0, Nat.zero_lt_succ 0⟩).add
            ((L₁.mapLow ⟨0, Nat.zero_lt_succ 0⟩).toFun x)
            ((E.low ⟨0, Nat.zero_lt_succ 0⟩).neg ((L₂.mapLow ⟨0, Nat.zero_lt_succ 0⟩).toFun x))) =
            (trivZMod G).zero
          rw [E.aug.map_add, E.aug.map_neg, L₁.aug_comm, L₂.aug_comm, gmod_add_neg_cancel]
        exact (E.exact_zero_base rfl (δ₀.toFun x)).1 haug
      rcases lift_into_im (hP.1 0) E.dTop δ₀ hsub with ⟨hTop, hh⟩
      exact ⟨hTop, fun x => hh ((P.d 0).toFun x)⟩
    | succ m' =>
      rcases exists_partialHomotopy P hP E L₁ L₂ m' (Nat.lt_succ_self m') with ⟨ph⟩
      let δm : GModHom (P.obj (m' + 1)) (E.low (Fin.last (m' + 1))) :=
        gmodHom_sub (L₁.mapLow (Fin.last (m' + 1))) (L₂.mapLow (Fin.last (m' + 1)))
      let um : GModHom (P.obj (m' + 1)) (E.low (Fin.last (m' + 1))) :=
        gmodHom_sub δm (gmodHom_comp (ph.h m' (Nat.le_refl m')) (P.d m'))
      have hsub : ∀ x, ∃ y, E.dTop.toFun y = um.toFun x := by
        intro x
        have hker : (E.dLow ⟨m', Nat.lt_succ_self m'⟩).toFun (um.toFun x) =
            (E.low ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m')⟩).zero := by
          have ha1 := (E.dLow ⟨m', Nat.lt_succ_self m'⟩).map_add
            (δm.toFun x)
            ((E.low (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)).succ).neg ((ph.h m' (Nat.le_refl m')).toFun ((P.d m').toFun x)))
          have ha2 := (E.dLow ⟨m', Nat.lt_succ_self m'⟩).map_add
            ((L₁.mapLow (Fin.last (m' + 1))).toFun x)
            ((E.low (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)).succ).neg ((L₂.mapLow (Fin.last (m' + 1))).toFun x))
          have hn1 := (E.dLow ⟨m', Nat.lt_succ_self m'⟩).map_neg ((L₂.mapLow (Fin.last (m' + 1))).toFun x)
          have hn2 := (E.dLow ⟨m', Nat.lt_succ_self m'⟩).map_neg ((ph.h m' (Nat.le_refl m')).toFun ((P.d m').toFun x))
          have hL1 := L₁.low_comm ⟨m', Nat.lt_succ_self m'⟩ x
          have hL2 := L₂.low_comm ⟨m', Nat.lt_succ_self m'⟩ x
          refine ha1.trans ?_
          dsimp only [δm, gmodHom_sub, gmodHom_add, gmodHom_neg, Fin.succ, Fin.castSucc, Fin.last] at ha2 hn1 hn2 hL1 hL2 ⊢
          rw [ha2, hn1, hn2, hL1, hL2]
          cases m' with
          | zero =>
            rw [ph.h_zero ((P.d 0).toFun x)]; exact gmod_add_neg_cancel _ _
          | succ m'' =>
            have hstep := ph.h_step m'' (Nat.lt_succ_self m'') ((P.d (m'' + 1)).toFun x)
            have hpd : (ph.h m'' (by omega)).toFun ((P.d m'').toFun ((P.d (m'' + 1)).toFun x)) =
                (E.low ⟨m'' + 1, by omega⟩).zero := by
              rw [P.d_comp_d m'' x]
              exact (ph.h m'' (by omega)).map_zero
            rw [hpd, gmod_add_zero] at hstep
            rw [hstep]; exact gmod_add_neg_cancel _ _
        exact (E.exact_mid_top (Nat.zero_lt_succ m') (um.toFun x)).1 hker
      rcases lift_into_im (hP.1 (m' + 1)) E.dTop um hsub with ⟨hTop, hh⟩
      refine ⟨hTop, fun x => ?_⟩
      rw [hh ((P.d (m' + 1)).toFun x)]
      show (E.low (Fin.last (m' + 1))).add
        (δm.toFun ((P.d (m' + 1)).toFun x))
        ((E.low (Fin.last (m' + 1))).neg
          ((ph.h m' (Nat.le_refl m')).toFun ((P.d m').toFun ((P.d (m' + 1)).toFun x)))) = _
      rw [P.d_comp_d m' x]
      have hz : (ph.h m' (Nat.le_refl m')).toFun (P.obj m').zero = (E.low (Fin.last (m' + 1))).zero :=
        (ph.h m' (Nat.le_refl m')).map_zero
      rw [hz, gmod_neg_zero, gmod_add_zero]; rfl
  rcases hhTop with ⟨hTop, hhTop_eq⟩
  let v : GModHom (P.obj (m + 1)) E.top :=
    gmodHom_sub (gmodHom_sub L₁.mapTop L₂.mapTop) (gmodHom_comp hTop (P.d m))
  have hsubM : ∀ x, ∃ a, E.incl.toFun a = v.toFun x := by
    intro x
    have hker : E.dTop.toFun (v.toFun x) = (E.low (Fin.last m)).zero := by
      show E.dTop.toFun (E.top.add
        (E.top.add (L₁.mapTop.toFun x) (E.top.neg (L₂.mapTop.toFun x)))
        (E.top.neg (hTop.toFun ((P.d m).toFun x)))) = (E.low (Fin.last m)).zero
      rw [E.dTop.map_add, E.dTop.map_add, E.dTop.map_neg, E.dTop.map_neg,
          L₁.top_comm x, L₂.top_comm x, hhTop_eq x, gmod_add_neg_cancel]
    exact (E.exact_top (v.toFun x)).1 hker
  rcases lift_into_im (hP.1 (m + 1)) E.incl v hsubM with ⟨α, hα⟩
  apply Quot.sound
  refine ⟨α, fun x => E.incl_inj _ _ ?_⟩
  rw [E.incl.map_add, E.incl.map_neg, L₁.incl_cocycle x, L₂.incl_cocycle x,
      hα ((P.d (m + 1)).toFun x)]
  show E.top.add (L₁.mapTop.toFun ((P.d (m + 1)).toFun x))
      (E.top.neg (L₂.mapTop.toFun ((P.d (m + 1)).toFun x))) =
    E.top.add
      (E.top.add (L₁.mapTop.toFun ((P.d (m + 1)).toFun x))
        (E.top.neg (L₂.mapTop.toFun ((P.d (m + 1)).toFun x))))
      (E.top.neg (hTop.toFun ((P.d m).toFun ((P.d (m + 1)).toFun x))))
  rw [P.d_comp_d m x, hTop.map_zero, gmod_neg_zero, gmod_add_zero]

end YonedaComparison

/-! ### Section 3: Part 2 — The Iterated Cellular Extension `E_X` and `[E_X] = k_1(X)` -/

section CellularExtension

variable {G : Type} [Group G]

/-- The exact Yoneda `(n+1)`-extension `0 → Π → C_n/dC_{n+1} → C_{n-1} → ... → C_0 → ℤ → 0`. -/
private def cellularYonedaExt (C : AugChainComplex G) (m : Nat)
    (hconn : IsNMinusOneConnected C m) : YonedaExt G (homologyAt C m) m where
  low := fun q => C.obj q.val
  top := coimAt C m
  incl := homologyIncl C m
  dTop := coimDiff C m
  dLow := fun q => C.d q.val
  aug := C.aug
  incl_inj := fun x y hxy => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have hmem : (C.d (m + 1)).im.mem ((C.obj (m + 1)).add a.1 ((C.obj (m + 1)).neg b.1)) :=
      (gmodQuot_mk_eq_iff (C.obj (m + 1)) (C.d (m + 1)).im a.1 b.1).1 hxy
    exact Quot.sound hmem
  exact_top := fun x => by
    induction x using Quot.ind with | _ c =>
    constructor
    · intro hker
      exact ⟨Quot.mk _ ⟨c, hker⟩, rfl⟩
    · rintro ⟨a, ha⟩
      induction a using Quot.ind with | _ z =>
      have h1 := congrArg (coimDiff C m).toFun ha
      rw [← h1]
      exact z.2
  exact_mid_top := fun hm x => by
    cases m with
    | zero => omega
    | succ m' =>
      constructor
      · intro hker
        rcases hconn.2.2 m' (Nat.lt_succ_self (m' + 1)) x hker with ⟨y, hy⟩
        exact ⟨Quot.mk _ y, hy⟩
      · rintro ⟨y, hy⟩
        induction y using Quot.ind with | _ c =>
        rw [← hy]
        exact C.d_comp_d m' c
  exact_low := fun q hq x => by
    constructor
    · intro hker
      exact hconn.2.2 q (Nat.lt_trans hq (Nat.lt_succ_self m)) x hker
    · rintro ⟨y, hy⟩
      rw [← hy]
      exact C.d_comp_d q y
  exact_zero_succ := fun _ x => by
    constructor
    · intro haug
      exact hconn.2.1 x haug
    · rintro ⟨y, hy⟩
      rw [← hy]
      exact C.aug_comp_d y
  exact_zero_base := fun hm x => by
    subst hm
    constructor
    · intro haug
      rcases hconn.2.1 x haug with ⟨y, hy⟩
      exact ⟨Quot.mk _ y, hy⟩
    · rintro ⟨y, hy⟩
      induction y using Quot.ind with | _ c =>
      have hy' : (C.d 0).toFun c = x := hy
      rw [← hy']
      exact C.aug_comp_d c
  aug_surj := hconn.1

/-- Canonical comparison lift from `P_*` to `E_X` given by `ι_q⁻¹` on the `n`-skeleton,
    whose induced cocycle is literally `kInvariantCocycle C P m adj`. -/
private def canonicalCellLift (C P : AugChainComplex G) (m : Nat)
    (hconn : IsNMinusOneConnected C m) (adj : CellAdjunction C P m) :
    ExtLift P (cellularYonedaExt C m hconn) where
  mapLow := fun q => adj.inv q.val (by omega)
  mapTop := gmodHom_comp (GModQuot.mk (C.obj (m + 1)) (C.d (m + 1)).im)
    (adj.inv (m + 1) (Nat.le_refl (m + 1)))
  aug_comm := fun x => by
    show C.aug.toFun ((adj.inv 0 (Nat.zero_le (m + 1))).toFun x) = P.aug.toFun x
    rw [← adj.inc_aug, adj.inc_inv 0 (Nat.zero_le (m + 1))]
  low_comm := fun q x => by
    show (C.d q.val).toFun ((adj.inv (q.val + 1) (by omega)).toFun x) =
      (adj.inv q.val (by omega)).toFun ((P.d q.val).toFun x)
    have h1 : (adj.inc q.val).toFun ((C.d q.val).toFun ((adj.inv (q.val + 1) (by omega)).toFun x)) =
        (P.d q.val).toFun x := by
      rw [← adj.inc_comm q.val, adj.inc_inv (q.val + 1) (by omega)]
    have h2 := congrArg (adj.inv q.val (by omega)).toFun h1
    rw [adj.inv_inc q.val (by omega)] at h2
    exact h2
  top_comm := fun x => by
    show (C.d m).toFun ((adj.inv (m + 1) (Nat.le_refl (m + 1))).toFun x) =
      (adj.inv m (Nat.le_succ m)).toFun ((P.d m).toFun x)
    have h1 : (adj.inc m).toFun ((C.d m).toFun ((adj.inv (m + 1) (Nat.le_refl (m + 1))).toFun x)) =
        (P.d m).toFun x := by
      rw [← adj.inc_comm m, adj.inc_inv (m + 1) (Nat.le_refl (m + 1))]
    have h2 := congrArg (adj.inv m (Nat.le_succ m)).toFun h1
    rw [adj.inv_inc m (Nat.le_succ m)] at h2
    exact h2
  cocycle := kInvariantCocycle C P m adj
  incl_cocycle := fun _ => rfl

end CellularExtension

/-! ### Section 4: Part 3 — Section-Obstruction Characterization -/

section SectionObstruction

variable {G : Type} [Group G]

private lemma coimDiff_comp_homologyIncl (C : AugChainComplex G) (m : Nat)
    (a : (homologyAt C m).carrier) :
    (coimDiff C m).toFun ((homologyIncl C m).toFun a) = (C.obj m).zero := by
  induction a using Quot.ind with | _ z =>
  exact z.2

private theorem kInvariant_zero_iff_section (C P : AugChainComplex G) (m : Nat)
    (hconn : IsNMinusOneConnected C m) (hP : IsProjectiveResolution P)
    (adj : CellAdjunction C P m) :
    kInvariantClass C P m adj = cohomClass (zeroCocycle P (homologyAt C m) (m + 2)) ↔
      Nonempty (PostnikovSection C P m) := by
  constructor
  · intro hzero
    rcases (cohomClass_eq_iff P (homologyAt C m) (m + 1)
      (kInvariantCocycle C P m adj) (zeroCocycle P (homologyAt C m) (m + 2))).1 hzero with ⟨α, hα⟩
    let L0 := canonicalCellLift C P m hconn adj
    let top0 : GModHom (P.obj (m + 1)) (coimAt C m) :=
      gmodHom_comp (GModQuot.mk (C.obj (m + 1)) (C.d (m + 1)).im)
        (adj.inv (m + 1) (Nat.le_refl (m + 1)))
    refine ⟨{
      sLow := fun q => adj.inv q.val (by omega)
      sTop := gmodHom_sub top0 (gmodHom_comp (homologyIncl C m) α)
      aug_comm := L0.aug_comm
      low_comm := L0.low_comm
      top_comm := fun x => by
        show (coimDiff C m).toFun ((coimAt C m).add (top0.toFun x)
          ((coimAt C m).neg ((homologyIncl C m).toFun (α.toFun x)))) =
          (adj.inv m (Nat.le_succ m)).toFun ((P.d m).toFun x)
        rw [(coimDiff C m).map_add, (coimDiff C m).map_neg, coimDiff_comp_homologyIncl,
            gmod_neg_zero, gmod_add_zero]
        exact L0.top_comm x
      vanish_above := fun x => by
        show (coimAt C m).add (top0.toFun ((P.d (m + 1)).toFun x))
          ((coimAt C m).neg ((homologyIncl C m).toFun (α.toFun ((P.d (m + 1)).toFun x)))) =
          (coimAt C m).zero
        have hθ : (kInvariantCocycle C P m adj).toHom.toFun x = α.toFun ((P.d (m + 1)).toFun x) := by
          have h1 := hα x
          change (homologyAt C m).add ((kInvariantCocycle C P m adj).toHom.toFun x)
            ((homologyAt C m).neg (homologyAt C m).zero) = _ at h1
          rw [gmod_neg_zero, gmod_add_zero] at h1
          exact h1
        have hinc : (homologyIncl C m).toFun ((kInvariantCocycle C P m adj).toHom.toFun x) =
            top0.toFun ((P.d (m + 1)).toFun x) := rfl
        rw [← hθ, hinc, gmod_add_neg_cancel] }⟩
  · rintro ⟨s⟩
    let E := cellularYonedaExt C m hconn
    let Ls : ExtLift P E :=
      { mapLow := s.sLow
        mapTop := s.sTop
        aug_comm := s.aug_comm
        low_comm := s.low_comm
        top_comm := s.top_comm
        cocycle := zeroCocycle P (homologyAt C m) (m + 2)
        incl_cocycle := fun x => by
          show (homologyIncl C m).toFun (homologyAt C m).zero = s.sTop.toFun ((P.d (m + 1)).toFun x)
          rw [(homologyIncl C m).map_zero, s.vanish_above x] }
    let L0 := canonicalCellLift C P m hconn adj
    exact extLift_cohomClass_eq P hP E L0 Ls

end SectionObstruction

/-! ### Section 5: Part 4 — Resolution Independence Across `K(G, 1)` Models -/

section ResolutionIndependence

variable {G : Type} [Group G]

private theorem kInvariant_resolution_indep (C P Q : AugChainComplex G) (m : Nat)
    (hconn : IsNMinusOneConnected C m) (hQ : IsProjectiveResolution Q)
    (adjP : CellAdjunction C P m) (adjQ : CellAdjunction C Q m)
    (φ : AugChainMap Q P) :
    φ.pullbackCohom (m + 1) (kInvariantClass C P m adjP) =
      kInvariantClass C Q m adjQ := by
  let E := cellularYonedaExt C m hconn
  let LP := canonicalCellLift C P m hconn adjP
  let LQ_pull : ExtLift Q E :=
    { mapLow := fun q => gmodHom_comp (LP.mapLow q) (φ.f q.val)
      mapTop := gmodHom_comp LP.mapTop (φ.f (m + 1))
      aug_comm := fun x => by
        show E.aug.toFun ((LP.mapLow ⟨0, Nat.zero_lt_succ m⟩).toFun ((φ.f 0).toFun x)) = Q.aug.toFun x
        rw [LP.aug_comm, φ.aug_comm]
      low_comm := fun q x => by
        show (E.dLow q).toFun ((LP.mapLow q.succ).toFun ((φ.f (q.val + 1)).toFun x)) =
          (LP.mapLow q.castSucc).toFun ((φ.f q.val).toFun ((Q.d q.val).toFun x))
        rw [LP.low_comm q, φ.comm q.val x]
      top_comm := fun x => by
        show E.dTop.toFun (LP.mapTop.toFun ((φ.f (m + 1)).toFun x)) =
          (LP.mapLow (Fin.last m)).toFun ((φ.f m).toFun ((Q.d m).toFun x))
        rw [LP.top_comm, φ.comm m x]
      cocycle := φ.pullbackCocycle (m + 2) (kInvariantCocycle C P m adjP)
      incl_cocycle := fun x =>
        (LP.incl_cocycle ((φ.f (m + 2)).toFun x)).trans
          (congrArg LP.mapTop.toFun (φ.comm (m + 1) x)) }
  let LQ := canonicalCellLift C Q m hconn adjQ
  exact extLift_cohomClass_eq Q hQ E LQ_pull LQ

end ResolutionIndependence

end OMA.P_mo_310736

/-! ### Section 6: Final Assembly (`OMA.solution`) -/

open OMA.S_mo_310736 OMA.P_mo_310736 in
theorem OMA.solution : type_of% @OMA.S_mo_310736.main := by
  intro G _ m C P hconn hP adj
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Existence & uniqueness of Yoneda (n+1)-extension classes
    intro M E'
    exact ⟨exists_extLift P hP E', extLift_cohomClass_eq P hP E'⟩
  · -- (2) Exactness of cellular extension E_X and identification [E_X] = k_1(X)
    let E := cellularYonedaExt C m hconn
    refine ⟨E, rfl, rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl, HEq.rfl, fun L => ?_⟩
    exact extLift_cohomClass_eq P hP E L (canonicalCellLift C P m hconn adj)
  · -- (3) Section-obstruction characterization
    exact kInvariant_zero_iff_section C P m hconn hP adj
  · -- (4) Resolution independence across K(G, 1) models
    intro Q hQ adjQ φ
    exact kInvariant_resolution_indep C P Q m hconn hQ adj adjQ φ

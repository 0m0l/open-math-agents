import OMAStatements.S_mo_256445
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_256445.Pf

open OMA.S_mo_256445

theorem pb_symm {A B C D : Type} {f : A → B} {g : A → C} {h : B → D} {k : C → D}
    (H : IsPullbackSquare f g h k) : IsPullbackSquare g f k h := by
  refine ⟨fun a => (H.1 a).symm, fun c b hcb => ?_⟩
  obtain ⟨a, ⟨h1, h2⟩, hu⟩ := H.2 b c hcb.symm
  exact ⟨a, ⟨h2, h1⟩, fun y hy => hu y ⟨hy.2, hy.1⟩⟩

theorem pb_comp {A B C A' B' C' : Type} {p1 : A → B} {a : A → A'} {b : B → B'} {q1 : A' → B'}
    {p2 : B → C} {c : C → C'} {q2 : B' → C'}
    (HL : IsPullbackSquare p1 a b q1) (HR : IsPullbackSquare p2 b c q2) :
    IsPullbackSquare (fun x => p2 (p1 x)) a c (fun x => q2 (q1 x)) := by
  refine ⟨fun x => by simp only; rw [HR.1, HL.1], fun cc a' hc => ?_⟩
  obtain ⟨bb, ⟨hb1, hb2⟩, hbu⟩ := HR.2 cc (q1 a') hc
  obtain ⟨x, ⟨hx1, hx2⟩, hxu⟩ := HL.2 bb a' hb2
  refine ⟨x, ⟨by simp only; rw [hx1, hb1], hx2⟩, fun y hy => ?_⟩
  apply hxu
  refine ⟨?_, hy.2⟩
  apply hbu
  exact ⟨hy.1, by rw [HL.1, hy.2]⟩

theorem pb_cancel {A B C A' B' C' : Type} {p1 : A → B} {a : A → A'} {b : B → B'} {q1 : A' → B'}
    {p2 : B → C} {c : C → C'} {q2 : B' → C'}
    (HLc : ∀ x, b (p1 x) = q1 (a x)) (HR : IsPullbackSquare p2 b c q2)
    (HO : IsPullbackSquare (fun x => p2 (p1 x)) a c (fun x => q2 (q1 x))) :
    IsPullbackSquare p1 a b q1 := by
  refine ⟨HLc, fun bb a' hb => ?_⟩
  have hc : c (p2 bb) = q2 (q1 a') := by rw [HR.1, hb]
  obtain ⟨x, ⟨hx1, hx2⟩, hxu⟩ := HO.2 (p2 bb) a' hc
  have hpx : p1 x = bb := by
    obtain ⟨z, _, hzu⟩ := HR.2 (p2 bb) (q1 a') hc
    have e1 := hzu (p1 x) ⟨hx1, by rw [HLc, hx2]⟩
    have e2 := hzu bb ⟨rfl, hb⟩
    rw [e1, e2]
  refine ⟨x, ⟨hpx, hx2⟩, fun y hy => ?_⟩
  apply hxu
  exact ⟨by simp only; rw [hy.1], hy.2⟩

theorem ker_mk_pow {T : Type} [CommRing T] (I : Ideal T) (n : ℕ) (h : I ^ n = ⊥) :
    (RingHom.ker (Ideal.Quotient.mk I)) ^ n = ⊥ := by
  rw [Ideal.mk_ker]; exact h

theorem ker_lift_pow {T U : Type} [CommRing T] [CommRing U] (π : T →+* U) (n : ℕ)
    (hle : RingHom.ker π ^ n ≤ RingHom.ker π) :
    (RingHom.ker (Ideal.Quotient.lift (RingHom.ker π ^ n) π (fun _ ha => hle ha))) ^ n = ⊥ := by
  have hle2 : RingHom.ker (Ideal.Quotient.lift (RingHom.ker π ^ n) π (fun a ha => hle ha)) ≤
      Ideal.map (Ideal.Quotient.mk (RingHom.ker π ^ n)) (RingHom.ker π) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ hx
  rw [eq_bot_iff]
  refine le_trans (Ideal.pow_right_mono hle2 n) ?_
  rw [← Ideal.map_pow, ← eq_bot_iff, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

/-- The naturality square of `f` along a ring map `π`. -/
def Sq {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S : NilCommRing}
    (π : R.carrier →+* S.carrier) : Prop :=
  IsPullbackSquare (f.app R) (X.map π) (Y.map π) (f.app S)

theorem sq_comp {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S T : NilCommRing}
    (π1 : R.carrier →+* S.carrier) (π2 : S.carrier →+* T.carrier)
    (h1 : Sq f π1) (h2 : Sq f π2) : Sq f (π2.comp π1) := by
  have H := pb_comp (pb_symm h1) (pb_symm h2)
  unfold Sq
  apply pb_symm
  have e1 : X.map (π2.comp π1) = fun x => X.map π2 (X.map π1 x) := funext (X.map_comp π2 π1)
  have e2 : Y.map (π2.comp π1) = fun x => Y.map π2 (Y.map π1 x) := funext (Y.map_comp π2 π1)
  rw [e1, e2]; exact H

theorem sq_cancel {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S T : NilCommRing}
    (π1 : R.carrier →+* S.carrier) (π2 : S.carrier →+* T.carrier)
    (h2 : Sq f π2) (h12 : Sq f (π2.comp π1)) : Sq f π1 := by
  have e1 : X.map (π2.comp π1) = fun x => X.map π2 (X.map π1 x) := funext (X.map_comp π2 π1)
  have e2 : Y.map (π2.comp π1) = fun x => Y.map π2 (Y.map π1 x) := funext (Y.map_comp π2 π1)
  unfold Sq at h12
  rw [e1, e2] at h12
  apply pb_symm
  exact pb_cancel (fun x => (f.naturality π1 x)) (pb_symm h2) (pb_symm h12)

theorem sq_bij {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S : NilCommRing}
    (π : R.carrier →+* S.carrier) (hπ : Function.Bijective π) : Sq f π := by
  let e := RingEquiv.ofBijective π hπ
  let ψ : S.carrier →+* R.carrier := e.symm.toRingHom
  have h1 : ψ.comp π = RingHom.id R.carrier := by
    ext r; exact e.symm_apply_apply r
  have h2 : π.comp ψ = RingHom.id S.carrier := by
    ext s; exact e.apply_symm_apply s
  refine ⟨fun x => (f.naturality π x).symm, fun b c hbc => ?_⟩
  refine ⟨X.map ψ c, ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [f.naturality, ← hbc, ← Y.map_comp, h1, Y.map_id]
  · rw [← X.map_comp, h2, X.map_id]
  · rw [← hy.2, ← X.map_comp, h1, X.map_id]

theorem deRham_iff_sq {X Y : AlgPresheaf} (f : AlgNatTrans X Y) :
    IsDeRhamEtale f ↔ ∀ R : NilCommRing, Sq f R.redMap := Iff.rfl

theorem redMap_surj (R : NilCommRing) : Function.Surjective R.redMap :=
  Ideal.Quotient.mk_surjective

theorem mapRed_redMap {R S : NilCommRing} (π : R.carrier →+* S.carrier) :
    (NilCommRing.mapRed π).comp R.redMap = S.redMap.comp π := by
  ext r; rfl

theorem redMap_eq_zero {R : NilCommRing} (r : R.carrier) :
    R.redMap r = 0 ↔ IsNilpotent r :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mapRed_bij {R S : NilCommRing} (π : R.carrier →+* S.carrier)
    (hs : Function.Surjective π) (hn : ∃ n : ℕ, (RingHom.ker π) ^ n = ⊥) :
    Function.Bijective (NilCommRing.mapRed π) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := redMap_surj R x
    have h2 : S.redMap (π r) = 0 := by
      rw [← RingHom.comp_apply, ← mapRed_redMap]; exact hx
    rw [redMap_eq_zero] at h2 ⊢
    obtain ⟨k, hk⟩ := h2
    obtain ⟨n, hn⟩ := hn
    refine ⟨k * n, ?_⟩
    have hmem : r ^ k ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_pow, hk]
    have := Ideal.pow_mem_pow hmem n
    rw [hn, Ideal.mem_bot] at this
    rw [pow_mul]; exact this
  · intro y
    obtain ⟨s, rfl⟩ := redMap_surj S y
    obtain ⟨r, rfl⟩ := hs s
    exact ⟨R.redMap r, by rw [← RingHom.comp_apply, mapRed_redMap]; rfl⟩

theorem deRham_sq_of_surj {X Y : AlgPresheaf} (f : AlgNatTrans X Y) (hf : IsDeRhamEtale f)
    {R S : NilCommRing} (π : R.carrier →+* S.carrier)
    (hs : Function.Surjective π) (hn : ∃ n : ℕ, (RingHom.ker π) ^ n = ⊥) : Sq f π := by
  have h1 : Sq f ((NilCommRing.mapRed π).comp R.redMap) :=
    sq_comp f _ _ (hf R) (sq_bij f _ (mapRed_bij π hs hn))
  rw [mapRed_redMap] at h1
  exact sq_cancel f π S.redMap (hf S) h1

theorem sqzero_sq_base {X Y : AlgPresheaf} (f : AlgNatTrans X Y)
    (hf : IsSquareZeroFormallyEtale f)
    {R S : NilCommRing} (π : R.carrier →+* S.carrier)
    (hs : Function.Surjective π) (h2 : (RingHom.ker π) ^ 2 = ⊥) : Sq f π := by
  let Q := quotNilCommRing R (RingHom.ker π) ⟨2, h2⟩
  let e : Q.carrier →+* S.carrier :=
    (RingHom.quotientKerEquivOfSurjective hs).toRingHom
  have he : Function.Bijective e := (RingHom.quotientKerEquivOfSurjective hs).bijective
  have hq : Sq f (R := R) (S := Q) (Ideal.Quotient.mk (RingHom.ker π)) := hf R _ h2
  have hc := sq_comp f _ e hq (sq_bij f e he)
  have heq : e.comp (Ideal.Quotient.mk (RingHom.ker π)) = π := by
    ext r; rfl
  rw [heq] at hc; exact hc

theorem sqzero_sq_gen {X Y : AlgPresheaf} (f : AlgNatTrans X Y)
    (hf : IsSquareZeroFormallyEtale f) (n : ℕ) :
    ∀ {R S : NilCommRing} (π : R.carrier →+* S.carrier),
    Function.Surjective π → (RingHom.ker π) ^ n = ⊥ → Sq f π := by
  induction n with
  | zero =>
    intro R S π hs hn
    apply sqzero_sq_base f hf π hs
    rw [eq_bot_iff, ← hn]; exact Ideal.pow_le_pow_right (by norm_num)
  | succ n ih =>
    intro R S π hs hn
    by_cases hn2 : n + 1 ≤ 2
    · apply sqzero_sq_base f hf π hs
      rw [eq_bot_iff, ← hn]; exact Ideal.pow_le_pow_right hn2
    · push Not at hn2
      set J := RingHom.ker π with hJ
      have hsq : (J ^ n) ^ 2 = ⊥ := by
        rw [← pow_mul, eq_bot_iff, ← hn]; exact Ideal.pow_le_pow_right (by omega)
      let Q := quotNilCommRing R (J ^ n) ⟨2, hsq⟩
      have hle : J ^ n ≤ RingHom.ker π := Ideal.pow_le_self (by omega)
      let π2 : Q.carrier →+* S.carrier := Ideal.Quotient.lift (J ^ n) π (fun a ha => hle ha)
      have h1 : Sq f (R := R) (S := Q) (Ideal.Quotient.mk (J ^ n)) := hf R _ hsq
      have hs2 : Function.Surjective π2 := by
        intro s; obtain ⟨r, rfl⟩ := hs s; exact ⟨Ideal.Quotient.mk _ r, rfl⟩
      have hk : (RingHom.ker π2) ^ n = ⊥ := ker_lift_pow π n hle
      have h2 := ih π2 hs2 hk
      have hc := sq_comp f _ _ h1 h2
      have heq : π2.comp (Ideal.Quotient.mk (J ^ n)) = π := by ext r; rfl
      rw [heq] at hc; exact hc

theorem part3a {X Y : AlgPresheaf} (f : AlgNatTrans X Y) :
    (IsDeRhamEtale f ↔ IsNilpotentFormallyEtale f) ∧
      (IsNilpotentFormallyEtale f ↔ IsSquareZeroFormallyEtale f) := by
  have A : IsDeRhamEtale f → IsNilpotentFormallyEtale f := by
    intro hf R I hI
    have := deRham_sq_of_surj f hf (S := quotNilCommRing R I hI) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (by obtain ⟨n, hn⟩ := hI; exact ⟨n, ker_mk_pow I n hn⟩)
    exact this
  have B : IsNilpotentFormallyEtale f → IsDeRhamEtale f := by
    intro hf R
    exact hf R (nilradicalIdeal R.carrier) R.nilpotent_nilradicalIdeal
  have C : IsNilpotentFormallyEtale f → IsSquareZeroFormallyEtale f := by
    intro hf R I hI
    exact hf R I ⟨2, hI⟩
  have D : IsSquareZeroFormallyEtale f → IsNilpotentFormallyEtale f := by
    intro hf R I hI
    obtain ⟨n, hn⟩ := hI
    have := sqzero_sq_gen f hf n (S := quotNilCommRing R I ⟨n, hn⟩) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (ker_mk_pow I n hn)
    exact this
  exact ⟨⟨A, B⟩, ⟨C, D⟩⟩


theorem part1a (X : SetoidObj) (S : Type) :
    Function.Bijective (fun (g : pi0Obj X → S) =>
      (⟨fun x => g ((pi0Unit X).toFun x), fun h => congrArg g ((pi0Unit X).map_rel h)⟩ :
        SetoidHom X (discObj S))) := by
  constructor
  · intro g1 g2 h
    have h' := congrArg SetoidHom.toFun h
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact congrFun h' x
  · intro φ
    refine ⟨Quotient.lift (s := X.rel) φ.toFun (fun a b h => φ.map_rel h), ?_⟩
    cases φ
    rfl

theorem part1b (X Y : SetoidObj) (f : SetoidHom X Y) :
    IsPullbackSquare f.toFun (pi0Unit X).toFun (pi0Unit Y).toFun (pi0Map f) ↔
      IsTrivialCovering f := by
  constructor
  · intro H x y hxy
    have hc : (pi0Unit Y).toFun y = pi0Map f ((pi0Unit X).toFun x) :=
      Quotient.sound (s := Y.rel) (Y.rel.iseqv.symm hxy)
    obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := H.2 y _ hc
    refine ⟨a, ⟨X.rel.iseqv.symm (Quotient.exact (s := X.rel) ha2), ha1⟩, fun z hz => ?_⟩
    apply hu
    exact ⟨hz.2, Quotient.sound (s := X.rel) (X.rel.iseqv.symm hz.1)⟩
  · intro H
    refine ⟨fun a => rfl, fun y c hyc => ?_⟩
    induction c using Quotient.inductionOn with
    | h x =>
      have hxy : Y.rel.r (f.toFun x) y :=
        Y.rel.iseqv.symm (Quotient.exact (s := Y.rel) hyc)
      obtain ⟨a, ⟨ha1, ha2⟩, hu⟩ := H x y hxy
      refine ⟨a, ⟨ha2, Quotient.sound (s := X.rel) (X.rel.iseqv.symm ha1)⟩, fun z hz => ?_⟩
      apply hu
      exact ⟨X.rel.iseqv.symm (Quotient.exact (s := X.rel) hz.2), hz.1⟩

theorem part2a (R : NilCommRing) (S : RedCommRing) :
    Function.Bijective (fun (g : R.red.carrier →+* S.carrier) => g.comp R.redMap) := by
  constructor
  · intro g1 g2 h
    exact Ideal.Quotient.ringHom_ext h
  · intro φ
    refine ⟨Ideal.Quotient.lift (nilradicalIdeal R.carrier) φ (fun a ha => ?_), ?_⟩
    · exact S.isReduced _ (IsNilpotent.map ha φ)
    · ext r; rfl

theorem map_bij (X : AlgPresheaf) {R S : NilCommRing}
    (π : R.carrier →+* S.carrier) (hπ : Function.Bijective π) : Function.Bijective (X.map π) := by
  let e := RingEquiv.ofBijective π hπ
  let ψ : S.carrier →+* R.carrier := e.symm.toRingHom
  have h1 : ψ.comp π = RingHom.id R.carrier := by
    ext r; exact e.symm_apply_apply r
  have h2 : π.comp ψ = RingHom.id S.carrier := by
    ext s; exact e.apply_symm_apply s
  refine ⟨fun a b hab => ?_, fun c => ⟨X.map ψ c, ?_⟩⟩
  · have := congrArg (X.map ψ) hab
    rwa [← X.map_comp, ← X.map_comp, h1, X.map_id, X.map_id] at this
  · rw [← X.map_comp, h2, X.map_id]

theorem redMap_ker_nil (R : NilCommRing) : ∃ n : ℕ, (RingHom.ker R.redMap) ^ n = ⊥ := by
  obtain ⟨n, hn⟩ := R.nilpotent_nilradicalIdeal
  exact ⟨n, ker_mk_pow _ n hn⟩

theorem part2b (X : AlgPresheaf) : IsDeRhamLocal (deRham X) := by
  intro R
  exact map_bij X _ (mapRed_bij R.redMap (redMap_surj R) (redMap_ker_nil R))

theorem redred (R : NilCommRing) : R.red.toNil.redMap = NilCommRing.mapRed R.redMap := by
  apply Ideal.Quotient.ringHom_ext
  ext r; rfl

theorem algNatTrans_ext {X Y : AlgPresheaf} (g1 g2 : AlgNatTrans X Y)
    (h : ∀ R x, g1.app R x = g2.app R x) : g1 = g2 := by
  cases g1; cases g2
  congr
  funext R x
  exact h R x

theorem key_eta {X Y : AlgPresheaf} (g : AlgNatTrans (deRham X) Y) (R : NilCommRing)
    (y : X.obj R.red.toNil) :
    (deRhamUnit Y).app R (g.app R y) = (g.comp (deRhamUnit X)).app R.red.toNil y := by
  change Y.map R.redMap (g.app R y) = g.app R.red.toNil (X.map R.red.toNil.redMap y)
  rw [redred]
  exact (g.naturality R.redMap y).symm

theorem part2c (X Y : AlgPresheaf) (hY : IsDeRhamLocal Y) :
    Function.Bijective (fun (g : AlgNatTrans (deRham X) Y) => g.comp (deRhamUnit X)) := by
  constructor
  · intro g1 g2 h
    apply algNatTrans_ext
    intro R y
    apply (hY R).1
    exact (key_eta g1 R y).trans ((congrArg (fun t => t.app R.red.toNil y) h).trans
      (key_eta g2 R y).symm)
  · intro h
    let inv : ∀ R : NilCommRing, Y.obj R.red.toNil → Y.obj R :=
      fun R => Function.surjInv (hY R).2
    have hinv1 : ∀ R z, (deRhamUnit Y).app R (inv R z) = z :=
      fun R z => Function.surjInv_eq (hY R).2 z
    have hinv2 : ∀ R w, inv R ((deRhamUnit Y).app R w) = w :=
      fun R w => Function.leftInverse_surjInv (hY R) w
    let g : AlgNatTrans (deRham X) Y :=
      { app := fun R y => inv R (h.app R.red.toNil y)
        naturality := fun {R S} φ (y : X.obj R.red.toNil) => by
          apply (hY S).1
          rw [hinv1]
          change h.app S.red.toNil (X.map (NilCommRing.mapRed φ) y) =
            Y.map S.redMap (Y.map φ (inv R (h.app R.red.toNil y)))
          rw [h.naturality, ← Y.map_comp, ← mapRed_redMap, Y.map_comp]
          congr 1
          exact (hinv1 R _).symm }
    refine ⟨g, ?_⟩
    apply algNatTrans_ext
    intro R x
    change inv R (h.app R.red.toNil (X.map R.redMap x)) = h.app R x
    rw [h.naturality]
    exact hinv2 R (h.app R x)

theorem part3b (X Y Z : AlgPresheaf) (f : AlgNatTrans X Y) (g : AlgNatTrans Y Z)
    (hf : IsDeRhamEtale f) (hg : IsDeRhamEtale g) : IsDeRhamEtale (g.comp f) := by
  intro R
  exact pb_comp (p1 := f.app R) (a := X.map R.redMap) (b := Y.map R.redMap)
    (q1 := f.app R.red.toNil) (p2 := g.app R) (c := Z.map R.redMap)
    (q2 := g.app R.red.toNil) (hf R) (hg R)

theorem part3c (X Y Z : AlgPresheaf) (f : AlgNatTrans X Y) (g : AlgNatTrans Y Z)
    (hg : IsDeRhamEtale g) (hgf : IsDeRhamEtale (g.comp f)) : IsDeRhamEtale f := by
  intro R
  exact pb_cancel (fun x => (f.naturality R.redMap x).symm) (hg R) (hgf R)

theorem part4a (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) :
    IsDeRhamEtale (specMap φ) ↔ RingHomFormallyEtaleOnNil φ := by
  rw [(part3a (specMap φ)).1, (part3a (specMap φ)).2]
  constructor
  · intro H R I hI g hBar heq
    exact (H R I hI).2 g hBar heq.symm
  · intro H R I hI
    refine ⟨fun a => RingHom.ext (fun _ => rfl), fun b c hbc => H R I hI b c hbc.symm⟩

theorem part4b : IsDeRhamEtale invertTwoToTerminal := by
  intro R
  refine ⟨fun _ => rfl, fun b c _ => ?_⟩
  obtain ⟨v, hv⟩ := c
  obtain ⟨w, rfl⟩ := redMap_surj R v
  have hnil : IsNilpotent ((2 : R.carrier) * w - 1) := by
    rw [← redMap_eq_zero, map_sub, map_mul, map_ofNat, map_one, hv, sub_self]
  have hu : IsUnit ((2 : R.carrier) * w) := by
    have := hnil.isUnit_add_one
    rwa [sub_add_cancel] at this
  have h2 : IsUnit (2 : R.carrier) := isUnit_of_mul_isUnit_left hu
  let u : R.carrier := ↑(h2.unit⁻¹)
  have hu2 : (2 : R.carrier) * u = 1 := h2.mul_val_inv
  refine ⟨⟨u, hu2⟩, ⟨rfl, ?_⟩, fun y _ => ?_⟩
  · apply Subtype.ext
    change R.redMap u = R.redMap w
    have e1 : (2 : R.red.toNil.carrier) * R.redMap u = 1 := by
      rw [← map_ofNat R.redMap 2, ← map_mul, hu2, map_one]
    calc R.redMap u = R.redMap u * (2 * R.redMap w) := by rw [hv, mul_one]
      _ = (2 * R.redMap u) * R.redMap w := by ring
      _ = R.redMap w := by rw [e1, one_mul]
  · obtain ⟨y, hy⟩ := y
    apply Subtype.ext
    change y = u
    calc y = y * (2 * u) := by rw [hu2, mul_one]
      _ = (2 * y) * u := by ring
      _ = u := by rw [hy, one_mul]

theorem z4_nil (x : ZMod 4) (hx : IsNilpotent x) : x = 0 ∨ x = 2 := by
  obtain ⟨n, hn⟩ := hx
  have bad : ∀ y : ZMod 4, IsUnit y → y ^ n = 0 → False := by
    intro y hy hyn
    have := hy.pow n
    rw [hyn, isUnit_zero_iff] at this
    exact absurd this (by decide)
  fin_cases x
  · left; rfl
  · exact (bad 1 isUnit_one hn).elim
  · right; rfl
  · exact (bad 3 (⟨⟨3, 3, by decide, by decide⟩, rfl⟩) hn).elim

theorem z4_sq : (nilradicalIdeal (ZMod 4)) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff]
  refine Ideal.mul_le.2 (fun r hr s hs => ?_)
  rcases z4_nil r hr with rfl | rfl <;> rcases z4_nil s hs with rfl | rfl <;>
    exact (Ideal.mem_bot).2 (by decide)

def Z4 : NilCommRing where
  carrier := ZMod 4
  ring := inferInstance
  nilpotent_nilradicalIdeal := ⟨2, z4_sq⟩

theorem part4c : ¬ IsDeRhamEtale affineLineToTerminal := by
  intro H
  obtain ⟨a, _, hu⟩ := (H Z4).2 PUnit.unit (Z4.redMap 0) rfl
  have h0 := hu (0 : ZMod 4) ⟨rfl, rfl⟩
  have h2 := hu (2 : ZMod 4) ⟨rfl, ?_⟩
  · have : (2 : ZMod 4) = 0 := h2.trans h0.symm
    exact absurd this (by decide)
  · change Z4.redMap 2 = Z4.redMap 0
    rw [map_zero, redMap_eq_zero]
    exact ⟨2, by change (2 : ZMod 4) ^ 2 = 0; decide⟩

end OMA.S_mo_256445.Pf

open OMA.S_mo_256445.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_256445.main :=
  ⟨⟨part1a, part1b⟩, ⟨part2a, part2b, part2c⟩, ⟨fun _ _ f => part3a f, part3b, part3c⟩,
    ⟨part4a, part4b, part4c⟩⟩

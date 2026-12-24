import OMAStatements.S_mo_484619

open CategoryTheory
open OMA.S_mo_484619

namespace OMA.P_mo_484619

section Part1To5

private lemma koszulPair_smul {R : Type} [CommRing R] (r : R) (x : KoszulPair R) :
    r • x = ⟨r * x.c0, r * x.c1⟩ := rfl

private lemma koszulPair_add {R : Type} [CommRing R] (x y : KoszulPair R) :
    x + y = ⟨x.c0 + y.c0, x.c1 + y.c1⟩ := rfl

private lemma koszulPair_mul {R : Type} [CommRing R] (x y : KoszulPair R) :
    x * y = ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0⟩ := rfl

private lemma koszulQuad_smul {R : Type} [CommRing R] (r : R) (x : KoszulQuad R) :
    r • x = ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c12⟩ := rfl

private lemma koszulQuad_add {R : Type} [CommRing R] (x y : KoszulQuad R) :
    x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c12 + y.c12⟩ := rfl

private lemma koszulQuad_mul {R : Type} [CommRing R] (x y : KoszulQuad R) :
    x * y = ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c2 * y.c0,
      x.c0 * y.c12 + x.c12 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1⟩ := rfl

private lemma koszulQuad_zero {R : Type} [CommRing R] :
    (0 : KoszulQuad R) = ⟨0, 0, 0, 0⟩ := rfl

private lemma koszulQuad_neg {R : Type} [CommRing R] (x : KoszulQuad R) :
    -x = ⟨-x.c0, -x.c1, -x.c2, -x.c12⟩ := rfl

private lemma koszulRes_grade_free (R : Type) [CommRing R] (π : R) (i : ℤ) :
    Module.Free R ((koszulRes R π).grade i) := by
  by_cases h0 : i = 0
  · subst h0
    let e : R ≃ₗ[R] (koszulRes R π).grade 0 :=
      { toFun := fun r => ⟨⟨r, 0⟩, by
          change KoszulPair.mk r 0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0}
          rw [Submodule.mem_span_singleton]
          exact ⟨r, by rw [koszulPair_smul]; congr 1 <;> ring⟩⟩
        invFun := fun x => x.1.c0
        map_add' := fun r s => by ext; change KoszulPair.mk (r + s) 0 = KoszulPair.mk (r + s) (0 + 0); congr 1 <;> ring
        map_smul' := fun r s => by ext; change KoszulPair.mk (r * s) 0 = KoszulPair.mk (r * s) (r * 0); congr 1 <;> ring
        left_inv := fun _ => rfl
        right_inv := fun x => by
          ext
          let x0 : KoszulPair R := x.1
          have hx : x0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := x.2
          rw [Submodule.mem_span_singleton] at hx
          rcases hx with ⟨r, hr⟩
          change KoszulPair.mk x0.c0 0 = x0
          rw [← hr, koszulPair_smul]
          congr 1 <;> ring }
    exact Module.Free.of_equiv e
  · by_cases h1 : i = -1
    · subst h1
      let e : R ≃ₗ[R] (koszulRes R π).grade (-1) :=
        { toFun := fun r => ⟨⟨0, r⟩, by
            change KoszulPair.mk 0 r ∈
              if (-1 : ℤ) = 0 then Submodule.span R {KoszulPair.mk (1 : R) 0}
              else Submodule.span R {KoszulPair.mk 0 1}
            simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Submodule.mem_span_singleton]
            exact ⟨r, by rw [koszulPair_smul]; congr 1 <;> ring⟩⟩
          invFun := fun x => x.1.c1
          map_add' := fun r s => by ext; change KoszulPair.mk 0 (r + s) = KoszulPair.mk (0 + 0) (r + s); congr 1 <;> ring
          map_smul' := fun r s => by ext; change KoszulPair.mk 0 (r * s) = KoszulPair.mk (r * 0) (r * s); congr 1 <;> ring
          left_inv := fun _ => rfl
          right_inv := fun x => by
            ext
            let x0 : KoszulPair R := x.1
            have hx : x0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
              have hx' : x0 ∈ (koszulRes R π).grade (-1) := x.2
              dsimp only [koszulRes] at hx'
              simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hx'
              exact hx'
            rw [Submodule.mem_span_singleton] at hx
            rcases hx with ⟨r, hr⟩
            change KoszulPair.mk 0 x0.c1 = x0
            rw [← hr, koszulPair_smul]
            congr 1 <;> ring }
      exact Module.Free.of_equiv e
    · have hbot : (koszulRes R π).grade i = ⊥ := by
        dsimp only [koszulRes]
        simp only [h0, h1, ↓reduceIte]
        rfl
      haveI : Subsingleton ((koszulRes R π).grade i) := by
        rw [hbot]
        infer_instance
      exact Module.Free.of_subsingleton R _

private lemma koszulAug_isQuasiIso (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (π : R) (hπ : Irreducible π) :
    (koszulAug R π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit)).IsQuasiIso := by
  have hπ_mem : π ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  intro n
  by_cases h0 : n = 0
  · subst h0
    constructor
    · intro x y hxy
      rcases Quotient.exists_rep x with ⟨a, rfl⟩
      rcases Quotient.exists_rep y with ⟨b, rfl⟩
      change (Submodule.Quotient.mk a : dgAlgCohom (koszulRes R π) 0) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq]
      let a0 : KoszulPair R := a.1.1
      let b0 : KoszulPair R := b.1.1
      have ha : a0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := a.1.2
      have hb : b0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := b.1.2
      rw [Submodule.mem_span_singleton] at ha hb
      rcases ha with ⟨ra, hra⟩
      rcases hb with ⟨rb, hrb⟩
      have hres : IsLocalRing.residue R (a0.c0 - b0.c0) = 0 := by
        have hq : Submodule.Quotient.mk
            (⟨⟨IsLocalRing.residue R a0.c0, trivial⟩, rfl⟩ :
              dgAlgCocycle (asDGAlg R (IsLocalRing.ResidueField R)) 0) =
            Submodule.Quotient.mk
            (⟨⟨IsLocalRing.residue R b0.c0, trivial⟩, rfl⟩ :
              dgAlgCocycle (asDGAlg R (IsLocalRing.ResidueField R)) 0) := hxy
        rw [Submodule.Quotient.eq] at hq
        rcases hq with ⟨u, _, hu⟩
        have hzero : (0 : IsLocalRing.ResidueField R) =
            IsLocalRing.residue R a0.c0 - IsLocalRing.residue R b0.c0 := hu
        rw [map_sub, ← hzero]
      have hmem : a0.c0 - b0.c0 ∈ Ideal.span {π} := by
        rw [← hmax]
        exact (IsLocalRing.residue_eq_zero_iff _).mp hres
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      refine ⟨KoszulPair.mk 0 q, ?_, ?_⟩
      · change KoszulPair.mk 0 q ∈ Submodule.span R {KoszulPair.mk (0 : R) 1}
        rw [Submodule.mem_span_singleton]
        exact ⟨q, by rw [koszulPair_smul]; congr 1 <;> ring⟩
      · change KoszulPair.mk (q * π) 0 = a0 - b0
        have ha0 : a0 = ⟨ra, 0⟩ := by rw [← hra, koszulPair_smul]; congr 1 <;> ring
        have hb0 : b0 = ⟨rb, 0⟩ := by rw [← hrb, koszulPair_smul]; congr 1 <;> ring
        rw [ha0, hb0] at hq ⊢
        change KoszulPair.mk (q * π) 0 = KoszulPair.mk (ra - rb) (0 - 0)
        congr 1
        · rw [hq, mul_comm]
        · ring
    · intro y
      rcases Quotient.exists_rep y with ⟨b, rfl⟩
      rcases IsLocalRing.residue_surjective b.1.1 with ⟨r, hr⟩
      let a : dgAlgCocycle (koszulRes R π) 0 :=
        ⟨⟨⟨r, 0⟩, by
          change KoszulPair.mk r 0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0}
          rw [Submodule.mem_span_singleton]
          exact ⟨r, by rw [koszulPair_smul]; congr 1 <;> ring⟩⟩, by
          change KoszulPair.mk (0 * π) 0 = 0
          rw [zero_mul]; rfl⟩
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      change Submodule.Quotient.mk
        (⟨⟨IsLocalRing.residue R r, trivial⟩, rfl⟩ :
          dgAlgCocycle (asDGAlg R (IsLocalRing.ResidueField R)) 0) = Submodule.Quotient.mk b
      congr 1
      ext
      exact hr
  · by_cases h1 : n = -1
    · subst h1
      have hsub1 : Subsingleton (dgAlgCohom (koszulRes R π) (-1)) := by
        refine ⟨fun x y => ?_⟩
        rcases Quotient.exists_rep x with ⟨a, rfl⟩
        rcases Quotient.exists_rep y with ⟨b, rfl⟩
        congr 1
        ext
        let a0 : KoszulPair R := a.1.1
        let b0 : KoszulPair R := b.1.1
        have ha : a0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
          have hx : a0 ∈ (koszulRes R π).grade (-1) := a.1.2
          dsimp only [koszulRes] at hx
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hx
          exact hx
        have hb : b0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
          have hx : b0 ∈ (koszulRes R π).grade (-1) := b.1.2
          dsimp only [koszulRes] at hx
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hx
          exact hx
        rw [Submodule.mem_span_singleton] at ha hb
        rcases ha with ⟨ra, hra⟩
        rcases hb with ⟨rb, hrb⟩
        have hda : a0.c1 * π = 0 := congrArg KoszulPair.c0 a.2
        have hdb : b0.c1 * π = 0 := congrArg KoszulPair.c0 b.2
        have ha1 : a0.c1 = 0 := (mul_eq_zero.mp hda).resolve_right hπ.ne_zero
        have hb1 : b0.c1 = 0 := (mul_eq_zero.mp hdb).resolve_right hπ.ne_zero
        have ha0 : a0 = 0 := by
          rw [← hra, koszulPair_smul] at ha1 ⊢
          have : ra = 0 := by simpa using ha1
          subst this; congr 1 <;> ring
        have hb0 : b0 = 0 := by
          rw [← hrb, koszulPair_smul] at hb1 ⊢
          have : rb = 0 := by simpa using hb1
          subst this; congr 1 <;> ring
        change a0 = b0
        rw [ha0, hb0]
      have hsub2 : Subsingleton (dgAlgCohom (asDGAlg R (IsLocalRing.ResidueField R)) (-1)) := by
        refine ⟨fun x y => ?_⟩
        rcases Quotient.exists_rep x with ⟨a, rfl⟩
        rcases Quotient.exists_rep y with ⟨b, rfl⟩
        congr 1
        ext
        let a0 : IsLocalRing.ResidueField R := a.1.1
        let b0 : IsLocalRing.ResidueField R := b.1.1
        have ha : a0 = 0 := by
          have hx : a0 ∈ (asDGAlg R (IsLocalRing.ResidueField R)).grade (-1) := a.1.2
          dsimp only [asDGAlg] at hx
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        have hb : b0 = 0 := by
          have hx : b0 ∈ (asDGAlg R (IsLocalRing.ResidueField R)).grade (-1) := b.1.2
          dsimp only [asDGAlg] at hx
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        change a0 = b0
        rw [ha, hb]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hsub1 : Subsingleton (dgAlgCohom (koszulRes R π) n) := by
        refine ⟨fun x y => ?_⟩
        rcases Quotient.exists_rep x with ⟨a, rfl⟩
        rcases Quotient.exists_rep y with ⟨b, rfl⟩
        congr 1
        ext
        let a0 : KoszulPair R := a.1.1
        let b0 : KoszulPair R := b.1.1
        have ha : a0 = 0 := by
          have hx : a0 ∈ (koszulRes R π).grade n := a.1.2
          dsimp only [koszulRes] at hx
          simp only [h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        have hb : b0 = 0 := by
          have hx : b0 ∈ (koszulRes R π).grade n := b.1.2
          dsimp only [koszulRes] at hx
          simp only [h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        change a0 = b0
        rw [ha, hb]
      have hsub2 : Subsingleton (dgAlgCohom (asDGAlg R (IsLocalRing.ResidueField R)) n) := by
        refine ⟨fun x y => ?_⟩
        rcases Quotient.exists_rep x with ⟨a, rfl⟩
        rcases Quotient.exists_rep y with ⟨b, rfl⟩
        congr 1
        ext
        let a0 : IsLocalRing.ResidueField R := a.1.1
        let b0 : IsLocalRing.ResidueField R := b.1.1
        have ha : a0 = 0 := by
          have hx : a0 ∈ (asDGAlg R (IsLocalRing.ResidueField R)).grade n := a.1.2
          dsimp only [asDGAlg] at hx
          simp only [h0, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        have hb : b0 = 0 := by
          have hx : b0 ∈ (asDGAlg R (IsLocalRing.ResidueField R)).grade n := b.1.2
          dsimp only [asDGAlg] at hx
          simp only [h0, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        change a0 = b0
        rw [ha, hb]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

private lemma koszulTensorMap_d (R : Type) [CommRing R] (π : R)
    (a b : (koszulRes R π).carrier) :
    (koszulEnv R π).d (koszulTensorMap R π a b) =
      koszulTensorMap R π ((koszulRes R π).d a) b +
      koszulTensorMap R π ((koszulRes R π).sign a) ((koszulRes R π).d b) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  change KoszulQuad.mk ((a1 * b0 + a0 * b1) * π) (-(a1 * b1 * π)) (a1 * b1 * π) 0 =
    (KoszulQuad.mk (a1 * π * b0) (0 * b0) (a1 * π * b1) (0 * b1) : KoszulQuad R) +
    KoszulQuad.mk (a0 * (b1 * π)) ((-a1) * (b1 * π)) (a0 * 0) ((-a1) * 0)
  rw [koszulQuad_add]
  congr 1 <;> ring

private lemma koszulTensorMap_mul (R : Type) [CommRing R] (π : R) {i j : ℤ}
    (a b c d : (koszulRes R π).carrier)
    (hb : b ∈ (koszulRes R π).grade i) (hc : c ∈ (koszulRes R π).grade j) :
    koszulTensorMap R π a b * koszulTensorMap R π c d =
      (if (i * j) % 2 = 0 then (1 : ℤ) else -1) • koszulTensorMap R π (a * c) (b * d) := by
  let b0 : KoszulPair R := b
  let c0 : KoszulPair R := c
  by_cases hi : i = 0 ∨ i = -1
  · by_cases hj : j = 0 ∨ j = -1
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp only [show (0 : ℤ) * 0 % 2 = 0 by decide, ↓reduceIte, one_smul]
        have hb' : b0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := hb
        have hc' : c0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := hc
        rw [Submodule.mem_span_singleton] at hb' hc'
        rcases hb' with ⟨rb, hrb⟩; rcases hc' with ⟨rc, hrc⟩
        have hb_eq : b = KoszulPair.mk rb 0 := by
          change b0 = _; rw [← hrb, koszulPair_smul]; congr 1 <;> ring
        have hc_eq : c = KoszulPair.mk rc 0 := by
          change c0 = _; rw [← hrc, koszulPair_smul]; congr 1 <;> ring
        rw [hb_eq, hc_eq]
        rcases a with ⟨a0, a1⟩; rcases d with ⟨d0, d1⟩
        change (KoszulQuad.mk (a0 * rb) (a1 * rb) (a0 * 0) (a1 * 0) : KoszulQuad R) *
            KoszulQuad.mk (rc * d0) (0 * d0) (rc * d1) (0 * d1) =
          KoszulQuad.mk ((a0 * rc) * (rb * d0)) ((a0 * 0 + a1 * rc) * (rb * d0))
            ((a0 * rc) * (rb * d1 + 0 * d0)) ((a0 * 0 + a1 * rc) * (rb * d1 + 0 * d0))
        rw [koszulQuad_mul]; congr 1 <;> ring
      · simp only [show (0 : ℤ) * (-1) % 2 = 0 by decide, ↓reduceIte, one_smul]
        have hb' : b0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := hb
        have hc' : c0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
          dsimp only [koszulRes] at hc
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hc
          exact hc
        rw [Submodule.mem_span_singleton] at hb' hc'
        rcases hb' with ⟨rb, hrb⟩; rcases hc' with ⟨rc, hrc⟩
        have hb_eq : b = KoszulPair.mk rb 0 := by
          change b0 = _; rw [← hrb, koszulPair_smul]; congr 1 <;> ring
        have hc_eq : c = KoszulPair.mk 0 rc := by
          change c0 = _; rw [← hrc, koszulPair_smul]; congr 1 <;> ring
        rw [hb_eq, hc_eq]
        rcases a with ⟨a0, a1⟩; rcases d with ⟨d0, d1⟩
        change (KoszulQuad.mk (a0 * rb) (a1 * rb) (a0 * 0) (a1 * 0) : KoszulQuad R) *
            KoszulQuad.mk (0 * d0) (rc * d0) (0 * d1) (rc * d1) =
          KoszulQuad.mk ((a0 * 0) * (rb * d0)) ((a0 * rc + a1 * 0) * (rb * d0))
            ((a0 * 0) * (rb * d1 + 0 * d0)) ((a0 * rc + a1 * 0) * (rb * d1 + 0 * d0))
        rw [koszulQuad_mul]; congr 1 <;> ring
      · simp only [show (-1 : ℤ) * 0 % 2 = 0 by decide, ↓reduceIte, one_smul]
        have hb' : b0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
          dsimp only [koszulRes] at hb
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hb
          exact hb
        have hc' : c0 ∈ Submodule.span R {KoszulPair.mk (1 : R) 0} := hc
        rw [Submodule.mem_span_singleton] at hb' hc'
        rcases hb' with ⟨rb, hrb⟩; rcases hc' with ⟨rc, hrc⟩
        have hb_eq : b = KoszulPair.mk 0 rb := by
          change b0 = _; rw [← hrb, koszulPair_smul]; congr 1 <;> ring
        have hc_eq : c = KoszulPair.mk rc 0 := by
          change c0 = _; rw [← hrc, koszulPair_smul]; congr 1 <;> ring
        rw [hb_eq, hc_eq]
        rcases a with ⟨a0, a1⟩; rcases d with ⟨d0, d1⟩
        change (KoszulQuad.mk (a0 * 0) (a1 * 0) (a0 * rb) (a1 * rb) : KoszulQuad R) *
            KoszulQuad.mk (rc * d0) (0 * d0) (rc * d1) (0 * d1) =
          KoszulQuad.mk ((a0 * rc) * (0 * d0)) ((a0 * 0 + a1 * rc) * (0 * d0))
            ((a0 * rc) * (0 * d1 + rb * d0)) ((a0 * 0 + a1 * rc) * (0 * d1 + rb * d0))
        rw [koszulQuad_mul]; congr 1 <;> ring
      · simp only [show (-1 : ℤ) * (-1) % 2 ≠ 0 by decide, ↓reduceIte, neg_one_zsmul]
        have hb' : b0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
          dsimp only [koszulRes] at hb
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hb
          exact hb
        have hc' : c0 ∈ Submodule.span R {KoszulPair.mk (0 : R) 1} := by
          dsimp only [koszulRes] at hc
          simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hc
          exact hc
        rw [Submodule.mem_span_singleton] at hb' hc'
        rcases hb' with ⟨rb, hrb⟩; rcases hc' with ⟨rc, hrc⟩
        have hb_eq : b = KoszulPair.mk 0 rb := by
          change b0 = _; rw [← hrb, koszulPair_smul]; congr 1 <;> ring
        have hc_eq : c = KoszulPair.mk 0 rc := by
          change c0 = _; rw [← hrc, koszulPair_smul]; congr 1 <;> ring
        rw [hb_eq, hc_eq]
        rcases a with ⟨a0, a1⟩; rcases d with ⟨d0, d1⟩
        change (KoszulQuad.mk (a0 * 0) (a1 * 0) (a0 * rb) (a1 * rb) : KoszulQuad R) *
            KoszulQuad.mk (0 * d0) (rc * d0) (0 * d1) (rc * d1) =
          -(KoszulQuad.mk ((a0 * 0) * (0 * d0)) ((a0 * rc + a1 * 0) * (0 * d0))
            ((a0 * 0) * (0 * d1 + rb * d0)) ((a0 * rc + a1 * 0) * (0 * d1 + rb * d0)) : KoszulQuad R)
        rw [koszulQuad_mul, koszulQuad_neg]; congr 1 <;> ring
    · push Not at hj
      have hc0 : c = 0 := by
        dsimp only [koszulRes] at hc
        simp only [hj.1, hj.2, ↓reduceIte, Submodule.mem_bot] at hc
        exact hc
      subst hc0
      have hL : koszulTensorMap R π 0 d = 0 := by
        rw [map_zero]; rfl
      rw [hL, mul_zero, mul_zero, map_zero, LinearMap.zero_apply, smul_zero]
  · push Not at hi
    have hb0 : b = 0 := by
      dsimp only [koszulRes] at hb
      simp only [hi.1, hi.2, ↓reduceIte, Submodule.mem_bot] at hb
      exact hb
    subst hb0
    rw [map_zero, zero_mul, zero_mul, map_zero, smul_zero]

end Part1To5

section DerivedResolutionFunctor

variable {R : Type} [CommRing R] {π : R}

/-- The degree -1 cocycle `z = e₂ - e₁` in `koszulEnv R π`. -/
def zElem (R : Type) [CommRing R] (π : R) : (koszulEnv R π).carrier :=
  KoszulQuad.mk 0 (-1) 1 0

private lemma zElem_mem (R : Type) [CommRing R] (π : R) :
    zElem R π ∈ (koszulEnv R π).grade (-1) := by
  change KoszulQuad.mk (0 : R) (-1) 1 0 ∈
    if (-1 : ℤ) = 0 then Submodule.span R {KoszulQuad.mk (1 : R) 0 0 0}
    else Submodule.span R {KoszulQuad.mk (0 : R) 1 0 0, KoszulQuad.mk 0 0 1 0}
  simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Submodule.mem_span_pair]
  exact ⟨-1, 1, by simp only [koszulQuad_smul, koszulQuad_add]; congr 1 <;> ring⟩

private lemma zElem_d (R : Type) [CommRing R] (π : R) :
    (koszulEnv R π).d (zElem R π) = 0 := by
  change KoszulQuad.mk ((-1 + 1) * π) (-(0 * π)) (0 * π) 0 = 0
  rw [koszulQuad_zero]
  congr 1 <;> ring

private lemma zElem_sign (R : Type) [CommRing R] (π : R) :
    (koszulEnv R π).sign (zElem R π) = -(zElem R π) := by
  change KoszulQuad.mk (0 : R) (-(-1)) (-1) 0 = -(KoszulQuad.mk 0 (-1) 1 0)
  rw [koszulQuad_neg]
  congr 1 <;> ring

private lemma zElem_sq (R : Type) [CommRing R] (π : R) :
    zElem R π * zElem R π = 0 := by
  change KoszulQuad.mk ((0 : R) * 0) (0 * (-1) + (-1) * 0) (0 * 1 + 1 * 0)
      (0 * 0 + 0 * 0 + (-1) * 1 - 1 * (-1)) = KoszulQuad.mk 0 0 0 0
  congr 1 <;> ring

private lemma zElem_smul_comm (M : DGMod (koszulEnv R π)) (r : R) (m : M.carrier) :
    zElem R π • (r • m) = r • (zElem R π • m) := by
  rw [← algebraMap_smul (koszulEnv R π).carrier r m,
    ← algebraMap_smul (koszulEnv R π).carrier r (zElem R π • m),
    smul_smul, smul_smul, Algebra.commutes]

/-- Degree `i` of the Bar/Tate-style complex `T(M) = ⨁_{n : ℕ} M[2n]`. -/
def tGrade (M : DGMod (koszulEnv R π)) (i : ℤ) : Submodule R (ℕ →₀ M.carrier) where
  carrier := { f | ∀ n : ℕ, f n ∈ M.grade (i + 2 * (n : ℤ)) }
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hx hy n => add_mem (hx n) (hy n)
  smul_mem' := fun r _ hx n => Submodule.smul_mem _ r (hx n)

/-- Differential on `T(M)`: `(d_T f) n = M.d (f n) + z • f (n + 1)`. -/
noncomputable def tDiff (M : DGMod (koszulEnv R π)) : (ℕ →₀ M.carrier) →ₗ[R] (ℕ →₀ M.carrier) where
  toFun f :=
    f.mapRange M.d (map_zero M.d) +
    Finsupp.comapDomain Nat.succ (f.mapRange (fun m => zElem R π • m) (smul_zero _))
      (Nat.succ_injective.injOn)
  map_add' f g := by
    ext n
    simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.comapDomain_apply, map_add,
      smul_add]
    abel
  map_smul' r f := by
    ext n
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      Finsupp.comapDomain_apply, RingHom.id_apply, map_smul, zElem_smul_comm, smul_add]

private lemma tDiff_apply (M : DGMod (koszulEnv R π)) (f : ℕ →₀ M.carrier) (n : ℕ) :
    tDiff M f n = M.d (f n) + zElem R π • f (n + 1) := by
  simp [tDiff, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.comapDomain_apply]

private lemma tDiff_sq (M : DGMod (koszulEnv R π)) (f : ℕ →₀ M.carrier) :
    tDiff M (tDiff M f) = 0 := by
  ext n
  simp only [tDiff_apply, Finsupp.zero_apply, map_add, M.d_sq, zero_add, M.leibniz,
    zElem_d, zero_smul, zElem_sign, neg_smul, smul_add, smul_smul, zElem_sq, add_zero,
    neg_add_cancel]

private lemma tDiff_mem (M : DGMod (koszulEnv R π)) {i : ℤ} {f : ℕ →₀ M.carrier}
    (hf : f ∈ tGrade M i) : tDiff M f ∈ tGrade M (i + 1) := by
  intro n
  rw [tDiff_apply]
  refine add_mem ?_ ?_
  · have h1 : (i + 2 * (n : ℤ)) + 1 = (i + 1) + 2 * (n : ℤ) := by omega
    rw [← h1]
    exact M.d_mem (hf n)
  · have h2 : (-1 : ℤ) + (i + 2 * ((n + 1 : ℕ) : ℤ)) = (i + 1) + 2 * (n : ℤ) := by
      push_cast; omega
    rw [← h2]
    exact M.smul_mem (zElem_mem R π) (hf (n + 1))

private noncomputable def tMap {M N : DGMod (koszulEnv R π)} (φ : M ⟶ N) :
    (ℕ →₀ M.carrier) →ₗ[R] (ℕ →₀ N.carrier) where
  toFun f := f.mapRange φ.toLinearMap (map_zero _)
  map_add' f g := by ext n; simp [map_add]
  map_smul' r f := by
    ext n
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul (koszulEnv R π).carrier r (f n),
      ← algebraMap_smul (koszulEnv R π).carrier r (φ.toLinearMap (f n)),
      map_smul]

private lemma tMap_apply {M N : DGMod (koszulEnv R π)} (φ : M ⟶ N) (f : ℕ →₀ M.carrier) (n : ℕ) :
    tMap φ f n = φ.toLinearMap (f n) := by
  simp [tMap]

private lemma tMap_grade {M N : DGMod (koszulEnv R π)} (φ : M ⟶ N) {i : ℤ}
    {f : ℕ →₀ M.carrier} (hf : f ∈ tGrade M i) : tMap φ f ∈ tGrade N i :=
  fun n => by rw [tMap_apply]; exact φ.grade_mem (hf n)

private lemma tMap_comm_d {M N : DGMod (koszulEnv R π)} (φ : M ⟶ N) (f : ℕ →₀ M.carrier) :
    tMap φ (tDiff M f) = tDiff N (tMap φ f) := by
  ext n
  simp only [tMap_apply, tDiff_apply, map_add, φ.comm_d, map_smul]

/-- Cocycles of `T(M)` in degree `i`. -/
def TCocycle (M : DGMod (koszulEnv R π)) (i : ℤ) : Type :=
  { f : ℕ →₀ M.carrier // f ∈ tGrade M i ∧ tDiff M f = 0 }

/-- Cohomologous relation on `TCocycle M i`. -/
def tCohomSetoid (M : DGMod (koszulEnv R π)) (i : ℤ) : Setoid (TCocycle M i) where
  r a b := ∃ g : ℕ →₀ M.carrier, g ∈ tGrade M (i - 1) ∧ tDiff M g = a.1 - b.1
  iseqv :=
    { refl := fun a => ⟨0, zero_mem _, by rw [map_zero, sub_self]⟩
      symm := fun ⟨g, hg, hgd⟩ => ⟨-g, neg_mem hg, by rw [map_neg, hgd, neg_sub]⟩
      trans := fun ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩ =>
        ⟨g1 + g2, add_mem hg1 hg2, by rw [map_add, h1, h2]; abel⟩ }

/-- Cohomology of `T(M)` in degree `i`. -/
def tCohom (M : DGMod (koszulEnv R π)) (i : ℤ) : Type :=
  Quotient (tCohomSetoid M i)

/-- Induced map on `tCohom` from a morphism of dg modules. -/
noncomputable def tCohomMap {M N : DGMod (koszulEnv R π)} (φ : M ⟶ N) (i : ℤ) :
    tCohom M i → tCohom N i :=
  Quotient.lift
    (fun a => Quotient.mk (tCohomSetoid N i)
      ⟨tMap φ a.1, tMap_grade φ a.2.1, by rw [← tMap_comm_d, a.2.2, map_zero]⟩)
    (fun a b ⟨g, hg, hgd⟩ => Quotient.sound ⟨tMap φ g, tMap_grade φ hg, by
      rw [← tMap_comm_d, hgd, map_sub]⟩)

/-- Functor `M ↦ H^i(T(M))` into `Type`. -/
noncomputable def tCohomFunctor {R : Type} [CommRing R] {π : R} (i : ℤ) :
    DGMod (koszulEnv R π) ⥤ Type where
  obj M := tCohom M i
  map φ := TypeCat.ofHom (tCohomMap φ i)
  map_id M := by
    ext x
    rcases Quotient.exists_rep x with ⟨a, rfl⟩
    change Quotient.mk (tCohomSetoid M i) _ = Quotient.mk (tCohomSetoid M i) a
    apply Quotient.sound
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    have h1 : tMap (𝟙 M) a.1 = a.1 := by ext n; simp [tMap_apply]; rfl
    change (0 : ℕ →₀ M.carrier) = tMap (𝟙 M) a.1 - a.1
    rw [h1, sub_self]
  map_comp φ ψ := by
    ext x
    rcases Quotient.exists_rep x with ⟨a, rfl⟩
    change Quotient.mk (tCohomSetoid _ i) _ = Quotient.mk (tCohomSetoid _ i) _
    apply Quotient.sound
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    have h1 : tMap (φ ≫ ψ) a.1 = tMap ψ (tMap φ a.1) := by ext n; simp [tMap_apply]; rfl
    change (0 : ℕ →₀ _) = tMap (φ ≫ ψ) a.1 - tMap ψ (tMap φ a.1)
    rw [h1, sub_self]

/-! ### Truncated complexes `T_K(M)` and quasi-isomorphism invariance -/

private def IsTrunc {M : DGMod (koszulEnv R π)} (K : ℕ) (f : ℕ →₀ M.carrier) : Prop :=
  ∀ n : ℕ, K ≤ n → f n = 0

private lemma isTrunc_zero {M : DGMod (koszulEnv R π)} (K : ℕ) :
    IsTrunc (M := M) K 0 := fun _ _ => rfl

private lemma isTrunc_add {M : DGMod (koszulEnv R π)} {K : ℕ} {f g : ℕ →₀ M.carrier}
    (hf : IsTrunc K f) (hg : IsTrunc K g) : IsTrunc K (f + g) := by
  intro n hn
  simp [hf n hn, hg n hn]

private lemma isTrunc_sub {M : DGMod (koszulEnv R π)} {K : ℕ} {f g : ℕ →₀ M.carrier}
    (hf : IsTrunc K f) (hg : IsTrunc K g) : IsTrunc K (f - g) := by
  intro n hn
  simp [hf n hn, hg n hn]

private lemma isTrunc_diff {M : DGMod (koszulEnv R π)} {K : ℕ} {f : ℕ →₀ M.carrier}
    (hf : IsTrunc K f) : IsTrunc K (tDiff M f) := by
  intro n hn
  rw [tDiff_apply, hf n hn, hf (n + 1) (by omega), map_zero, smul_zero, add_zero]

private lemma isTrunc_map {M N : DGMod (koszulEnv R π)} (φ : M ⟶ N) {K : ℕ}
    {f : ℕ →₀ M.carrier} (hf : IsTrunc K f) : IsTrunc K (tMap φ f) := by
  intro n hn
  rw [tMap_apply, hf n hn, map_zero]

private lemma isTrunc_mono {M : DGMod (koszulEnv R π)} {K L : ℕ} (hKL : K ≤ L)
    {f : ℕ →₀ M.carrier} (hf : IsTrunc K f) : IsTrunc L f :=
  fun n hn => hf n (le_trans hKL hn)

private lemma isTrunc_single {M : DGMod (koszulEnv R π)} (K : ℕ) (m : M.carrier) :
    IsTrunc (K + 1) (Finsupp.single K m) := by
  intro n hn
  exact Finsupp.single_eq_of_ne (by omega)

private lemma single_mem_tGrade {M : DGMod (koszulEnv R π)} {i : ℤ} {K : ℕ} {m : M.carrier}
    (hm : m ∈ M.grade (i + 2 * (K : ℤ))) : Finsupp.single K m ∈ tGrade M i := by
  intro n
  by_cases h : n = K
  · subst h
    rw [Finsupp.single_eq_same]
    exact hm
  · rw [Finsupp.single_eq_of_ne h]
    exact zero_mem _

private lemma exists_isTrunc {M : DGMod (koszulEnv R π)} (f : ℕ →₀ M.carrier) :
    ∃ K : ℕ, IsTrunc K f := by
  refine ⟨f.support.sup id + 1, fun n hn => ?_⟩
  by_contra hne
  have hmem : n ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hle : n ≤ f.support.sup id := Finset.le_sup (f := id) hmem
  omega

private lemma dgModCohom_surj {M N : DGMod (koszulEnv R π)} {φ : M ⟶ N}
    (hφ : dgModIsQuasiIso (koszulEnv R π) φ) (i : ℤ) {y : N.carrier}
    (hyg : y ∈ N.grade i) (hyd : N.d y = 0) :
    ∃ (m : M.carrier) (u : N.carrier),
      m ∈ M.grade i ∧ M.d m = 0 ∧ u ∈ N.grade (i - 1) ∧ y - φ.toLinearMap m = N.d u := by
  rcases (hφ i).2 (Submodule.Quotient.mk ⟨⟨y, hyg⟩, hyd⟩) with ⟨x, hx⟩
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  have hq : Submodule.Quotient.mk
      (⟨⟨φ.toLinearMap a.1.1, φ.grade_mem a.1.2⟩, by
        change N.d (φ.toLinearMap a.1.1) = 0
        rw [← φ.comm_d, a.2, map_zero]⟩ : dgModCocycle N i) =
      Submodule.Quotient.mk ⟨⟨y, hyg⟩, hyd⟩ := hx
  rw [Submodule.Quotient.eq] at hq
  rcases hq with ⟨u, hu, hdu⟩
  refine ⟨a.1.1, -u, a.1.2, a.2, neg_mem hu, ?_⟩
  have hdu' : N.d u = φ.toLinearMap a.1.1 - y := hdu
  rw [map_neg, hdu', neg_sub]

private lemma dgModCohom_inj {M N : DGMod (koszulEnv R π)} {φ : M ⟶ N}
    (hφ : dgModIsQuasiIso (koszulEnv R π) φ) (i : ℤ) {x : M.carrier} {b : N.carrier}
    (hxg : x ∈ M.grade i) (hxd : M.d x = 0) (hbg : b ∈ N.grade (i - 1))
    (hxb : φ.toLinearMap x = N.d b) :
    ∃ a : M.carrier, a ∈ M.grade (i - 1) ∧ M.d a = x := by
  have hzero : dgModCohomMap φ i (Submodule.Quotient.mk ⟨⟨x, hxg⟩, hxd⟩) = 0 := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0
    rw [Submodule.Quotient.eq]
    refine ⟨b, hbg, ?_⟩
    change N.d b = φ.toLinearMap x - 0
    rw [sub_zero, hxb]
  have hker : (Submodule.Quotient.mk (⟨⟨x, hxg⟩, hxd⟩ : dgModCocycle M i) : dgModCohom M i) = 0 :=
    (hφ i).1 (by rw [hzero, map_zero])
  change Submodule.Quotient.mk (⟨⟨x, hxg⟩, hxd⟩ : dgModCocycle M i) = Submodule.Quotient.mk 0 at hker
  rw [Submodule.Quotient.eq] at hker
  rcases hker with ⟨a, ha, hda⟩
  refine ⟨a, ha, ?_⟩
  change M.d a = x
  have hda' : M.d a = x - 0 := hda
  simpa using hda'

private lemma tTrunc_qiso_ind {M N : DGMod (koszulEnv R π)} {φ : M ⟶ N}
    (hφ : dgModIsQuasiIso (koszulEnv R π) φ) :
    ∀ K : ℕ,
      (∀ (i : ℤ) (y : ℕ →₀ N.carrier),
        y ∈ tGrade N i → IsTrunc K y → tDiff N y = 0 →
        ∃ (x : ℕ →₀ M.carrier) (b : ℕ →₀ N.carrier),
          x ∈ tGrade M i ∧ IsTrunc K x ∧ tDiff M x = 0 ∧
          b ∈ tGrade N (i - 1) ∧ IsTrunc K b ∧ y - tMap φ x = tDiff N b) ∧
      (∀ (i : ℤ) (x : ℕ →₀ M.carrier) (b : ℕ →₀ N.carrier),
        x ∈ tGrade M i → IsTrunc K x → tDiff M x = 0 →
        b ∈ tGrade N (i - 1) → IsTrunc K b → tMap φ x = tDiff N b →
        ∃ a : ℕ →₀ M.carrier, a ∈ tGrade M (i - 1) ∧ IsTrunc K a ∧ tDiff M a = x) := by
  intro K
  induction K with
  | zero =>
    constructor
    · intro i y _ hyK _
      have hy0 : y = 0 := by ext n; exact hyK n (Nat.zero_le n)
      refine ⟨0, 0, zero_mem _, isTrunc_zero 0, map_zero _, zero_mem _, isTrunc_zero 0, ?_⟩
      rw [hy0, map_zero, sub_zero, map_zero]
    · intro i x _ _ hxK _ _ _ _
      have hx0 : x = 0 := by ext n; exact hxK n (Nat.zero_le n)
      exact ⟨0, zero_mem _, isTrunc_zero 0, by rw [hx0, map_zero]⟩
  | succ K ih =>
    rcases ih with ⟨ihSurj, ihInj⟩
    constructor
    · -- Surjectivity for K + 1
      intro i y hyg hyK hyd
      have hyKd : N.d (y K) = 0 := by
        have h := congrArg (fun f => f K) hyd
        rw [tDiff_apply, hyK (K + 1) (le_refl _), smul_zero, add_zero] at h
        exact h
      rcases dgModCohom_surj hφ (i + 2 * (K : ℤ)) (hyg K) hyKd with
        ⟨m, u, hmg, hmd, hug, hmu⟩
      have hug' : u ∈ N.grade ((i - 1) + 2 * (K : ℤ)) := by
        have : (i - 1) + 2 * (K : ℤ) = (i + 2 * (K : ℤ)) - 1 := by omega
        rw [this]; exact hug
      let su : ℕ →₀ N.carrier := Finsupp.single K u
      have hsu_g : su ∈ tGrade N (i - 1) := single_mem_tGrade hug'
      have hsu_K : IsTrunc (K + 1) su := isTrunc_single K u
      let y' : ℕ →₀ N.carrier := y - tDiff N su
      have hy'_g : y' ∈ tGrade N i := by
        have h1 : (i - 1) + 1 = i := by omega
        refine sub_mem hyg ?_
        rw [← h1]
        exact tDiff_mem N hsu_g
      have hy'_K : IsTrunc (K + 1) y' := isTrunc_sub hyK (isTrunc_diff hsu_K)
      have hy'_d : tDiff N y' = 0 := by rw [map_sub, hyd, tDiff_sq, sub_self]
      have hy'K_val : y' K = φ.toLinearMap m := by
        simp only [y', Finsupp.sub_apply, tDiff_apply, su, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by omega : K + 1 ≠ K), smul_zero, add_zero]
        rw [← hmu]
        abel
      let sm : ℕ →₀ M.carrier := Finsupp.single K m
      have hsm_g : sm ∈ tGrade M i := single_mem_tGrade hmg
      have hsm_K : IsTrunc (K + 1) sm := isTrunc_single K m
      let w : ℕ →₀ M.carrier := tDiff M sm
      have hw_g : w ∈ tGrade M (i + 1) := tDiff_mem M hsm_g
      have hw_d : tDiff M w = 0 := tDiff_sq M sm
      have hw_K : IsTrunc K w := by
        intro n hn
        by_cases hEq : n = K
        · subst hEq
          rw [tDiff_apply]
          simp [sm, hmd, Finsupp.single_eq_of_ne (by omega : n + 1 ≠ n)]
        · exact isTrunc_diff hsm_K n (by omega)
      let v : ℕ →₀ N.carrier := tMap φ sm - y'
      have hv_g : v ∈ tGrade N i := sub_mem (tMap_grade φ hsm_g) hy'_g
      have hv_K : IsTrunc K v := by
        intro n hn
        by_cases hEq : n = K
        · subst hEq
          simp [v, tMap_apply, sm, hy'K_val]
        · exact isTrunc_sub (isTrunc_map φ hsm_K) hy'_K n (by omega)
      have hvw : tMap φ w = tDiff N v := by
        simp only [w, v, map_sub, tMap_comm_d, hy'_d, sub_zero]
      have hv_g' : v ∈ tGrade N ((i + 1) - 1) := by
        have : (i + 1) - 1 = i := by omega
        rw [this]; exact hv_g
      rcases ihInj (i + 1) w v hw_g hw_K hw_d hv_g' hv_K hvw with ⟨a, hag, haK, had⟩
      have hag' : a ∈ tGrade M i := by
        have : (i + 1) - 1 = i := by omega
        rw [← this]; exact hag
      let x1 : ℕ →₀ M.carrier := sm - a
      have hx1_g : x1 ∈ tGrade M i := sub_mem hsm_g hag'
      have hx1_K : IsTrunc (K + 1) x1 :=
        isTrunc_sub hsm_K (isTrunc_mono (Nat.le_succ K) haK)
      have hx1_d : tDiff M x1 = 0 := by rw [map_sub, had]; exact sub_self _
      let y'' : ℕ →₀ N.carrier := y' - tMap φ x1
      have hy''_g : y'' ∈ tGrade N i := sub_mem hy'_g (tMap_grade φ hx1_g)
      have hy''_d : tDiff N y'' = 0 := by
        rw [map_sub, hy'_d, ← tMap_comm_d, hx1_d, map_zero, sub_self]
      have hy''_K : IsTrunc K y'' := by
        intro n hn
        by_cases hEq : n = K
        · subst hEq
          change y' n - tMap φ x1 n = 0
          rw [tMap_apply]
          change y' n - φ.toLinearMap (Finsupp.single n m n - a n) = 0
          rw [Finsupp.single_eq_same, haK n (le_refl _), sub_zero, hy'K_val, sub_self]
        · exact isTrunc_sub hy'_K (isTrunc_map φ hx1_K) n (by omega)
      rcases ihSurj i y'' hy''_g hy''_K hy''_d with
        ⟨x2, b2, hx2_g, hx2_K, hx2_d, hb2_g, hb2_K, hxb2⟩
      refine ⟨x1 + x2, su + b2, add_mem hx1_g hx2_g,
        isTrunc_add hx1_K (isTrunc_mono (Nat.le_succ K) hx2_K),
        by rw [map_add, hx1_d, hx2_d, add_zero],
        add_mem hsu_g hb2_g,
        isTrunc_add hsu_K (isTrunc_mono (Nat.le_succ K) hb2_K), ?_⟩
      rw [map_add, map_add, ← hxb2]
      simp only [y'', y']
      abel
    · -- Injectivity for K + 1
      intro i x b hxg hxK hxd hbg hbK hxb
      have hxKd : M.d (x K) = 0 := by
        have h := congrArg (fun f => f K) hxd
        rw [tDiff_apply, hxK (K + 1) (le_refl _), smul_zero, add_zero] at h
        exact h
      have hxbK : φ.toLinearMap (x K) = N.d (b K) := by
        have h := congrArg (fun f => f K) hxb
        rw [tMap_apply, tDiff_apply, hbK (K + 1) (le_refl _), smul_zero, add_zero] at h
        exact h
      have hbgK : b K ∈ N.grade ((i + 2 * (K : ℤ)) - 1) := by
        have : (i + 2 * (K : ℤ)) - 1 = (i - 1) + 2 * (K : ℤ) := by omega
        rw [this]; exact hbg K
      rcases dgModCohom_inj hφ (i + 2 * (K : ℤ)) (hxg K) hxKd hbgK hxbK with ⟨a, hag, had⟩
      have hag' : a ∈ M.grade ((i - 1) + 2 * (K : ℤ)) := by
        have : (i - 1) + 2 * (K : ℤ) = (i + 2 * (K : ℤ)) - 1 := by omega
        rw [this]; exact hag
      let sa : ℕ →₀ M.carrier := Finsupp.single K a
      have hsa_g : sa ∈ tGrade M (i - 1) := single_mem_tGrade hag'
      have hsa_K : IsTrunc (K + 1) sa := isTrunc_single K a
      let x' : ℕ →₀ M.carrier := x - tDiff M sa
      have hx'_g : x' ∈ tGrade M i := by
        have h1 : (i - 1) + 1 = i := by omega
        refine sub_mem hxg ?_
        rw [← h1]
        exact tDiff_mem M hsa_g
      have hx'_d : tDiff M x' = 0 := by rw [map_sub, hxd, tDiff_sq, sub_self]
      have hx'_K : IsTrunc K x' := by
        intro n hn
        by_cases hEq : n = K
        · subst hEq
          simp [x', tDiff_apply, sa, Finsupp.single_eq_of_ne (by omega : n + 1 ≠ n), had]
        · exact isTrunc_sub hxK (isTrunc_diff hsa_K) n (by omega)
      let b' : ℕ →₀ N.carrier := b - tMap φ sa
      have hb'_g : b' ∈ tGrade N (i - 1) := sub_mem hbg (tMap_grade φ hsa_g)
      have hb'_K : IsTrunc (K + 1) b' := isTrunc_sub hbK (isTrunc_map φ hsa_K)
      have hx'b' : tMap φ x' = tDiff N b' := by
        simp only [x', b', map_sub, tMap_comm_d, hxb]
      have hb'Kd : N.d (b' K) = 0 := by
        have h := congrArg (fun f => f K) hx'b'
        rw [tMap_apply, hx'_K K (le_refl _), map_zero, tDiff_apply,
          hb'_K (K + 1) (le_refl _), smul_zero, add_zero] at h
        exact h.symm
      rcases dgModCohom_surj hφ ((i - 1) + 2 * (K : ℤ)) (hb'_g K) hb'Kd with
        ⟨c, v, hcg, hcd, hvg, hcv⟩
      have hvg' : v ∈ N.grade ((i - 2) + 2 * (K : ℤ)) := by
        have : (i - 2) + 2 * (K : ℤ) = ((i - 1) + 2 * (K : ℤ)) - 1 := by omega
        rw [this]; exact hvg
      let sc : ℕ →₀ M.carrier := Finsupp.single K c
      have hsc_g : sc ∈ tGrade M (i - 1) := single_mem_tGrade hcg
      have hsc_K : IsTrunc (K + 1) sc := isTrunc_single K c
      let sv : ℕ →₀ N.carrier := Finsupp.single K v
      have hsv_g : sv ∈ tGrade N (i - 2) := single_mem_tGrade hvg'
      have hsv_K : IsTrunc (K + 1) sv := isTrunc_single K v
      let b'' : ℕ →₀ N.carrier := b' - tMap φ sc - tDiff N sv
      have hb''_g : b'' ∈ tGrade N (i - 1) := by
        have h1 : (i - 2) + 1 = i - 1 := by omega
        refine sub_mem (sub_mem hb'_g (tMap_grade φ hsc_g)) ?_
        rw [← h1]
        exact tDiff_mem N hsv_g
      have hb''_K : IsTrunc K b'' := by
        intro n hn
        by_cases hEq : n = K
        · subst hEq
          simp only [b'', Finsupp.sub_apply, tMap_apply, sc, sv, tDiff_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : n + 1 ≠ n),
            smul_zero, add_zero]
          rw [hcv, sub_self]
        · exact isTrunc_sub (isTrunc_sub hb'_K (isTrunc_map φ hsc_K)) (isTrunc_diff hsv_K) n (by omega)
      let x'' : ℕ →₀ M.carrier := x' - tDiff M sc
      have hx''_g : x'' ∈ tGrade M i := by
        have h1 : (i - 1) + 1 = i := by omega
        refine sub_mem hx'_g ?_
        rw [← h1]
        exact tDiff_mem M hsc_g
      have hx''_d : tDiff M x'' = 0 := by rw [map_sub, hx'_d, tDiff_sq, sub_self]
      have hx''_K : IsTrunc K x'' := by
        intro n hn
        by_cases hEq : n = K
        · subst hEq
          simp [x'', hx'_K n (le_refl _), tDiff_apply, sc,
            Finsupp.single_eq_of_ne (by omega : n + 1 ≠ n), hcd]
        · exact isTrunc_sub (isTrunc_mono (Nat.le_succ K) hx'_K) (isTrunc_diff hsc_K) n (by omega)
      have hx''b'' : tMap φ x'' = tDiff N b'' := by
        simp only [x'', b'', map_sub, tMap_comm_d, hx'b', tDiff_sq, sub_zero]
      rcases ihInj i x'' b'' hx''_g hx''_K hx''_d hb''_g hb''_K hx''b'' with ⟨w, hwg, hwK, hwd⟩
      refine ⟨w + sc + sa, add_mem (add_mem hwg hsc_g) hsa_g,
        isTrunc_add (isTrunc_add (isTrunc_mono (Nat.le_succ K) hwK) hsc_K) hsa_K, ?_⟩
      rw [map_add, map_add, hwd]
      simp only [x'', x']
      abel

private lemma tCohomFunctor_inverts (i : ℤ) :
    (dgModIsQuasiIso (koszulEnv R π)).IsInvertedBy (tCohomFunctor (R := R) (π := π) i) := by
  intro M N φ hφ
  refine (bijective_iff_isIso_ofHom (tCohomMap φ i)).mp ?_
  constructor
  · intro x y hxy
    rcases Quotient.exists_rep x with ⟨a, rfl⟩
    rcases Quotient.exists_rep y with ⟨b, rfl⟩
    have hq : (tCohomSetoid N i).r
        ⟨tMap φ a.1, tMap_grade φ a.2.1, by rw [← tMap_comm_d, a.2.2, map_zero]⟩
        ⟨tMap φ b.1, tMap_grade φ b.2.1, by rw [← tMap_comm_d, b.2.2, map_zero]⟩ :=
      Quotient.exact hxy
    rcases hq with ⟨g, hg, hgd⟩
    have hgd' : tMap φ (a.1 - b.1) = tDiff N g := by
      rw [map_sub, ← hgd]
    rcases exists_isTrunc (a.1 - b.1) with ⟨K1, hK1⟩
    rcases exists_isTrunc g with ⟨K2, hK2⟩
    let K := max K1 K2
    have hK1' : IsTrunc K (a.1 - b.1) := isTrunc_mono (le_max_left K1 K2) hK1
    have hK2' : IsTrunc K g := isTrunc_mono (le_max_right K1 K2) hK2
    rcases (tTrunc_qiso_ind hφ K).2 i (a.1 - b.1) g
      (sub_mem a.2.1 b.2.1) hK1' (by rw [map_sub, a.2.2, b.2.2, sub_self])
      hg hK2' hgd' with ⟨u, hug, _, hud⟩
    exact Quotient.sound ⟨u, hug, hud⟩
  · intro y
    rcases Quotient.exists_rep y with ⟨b, rfl⟩
    rcases exists_isTrunc b.1 with ⟨K, hK⟩
    rcases (tTrunc_qiso_ind hφ K).1 i b.1 b.2.1 hK b.2.2 with
      ⟨x, g, hxg, _, hxd, hgg, _, hxgd⟩
    refine ⟨Quotient.mk (tCohomSetoid M i) ⟨x, hxg, hxd⟩, ?_⟩
    exact Quotient.sound (s := tCohomSetoid N i) ⟨-g, neg_mem hgg, by rw [map_neg, ← hxgd, neg_sub]⟩

/-! ### Boundedness properties of `tCohom` on generators, shifts, cones, and `k` -/

private lemma tCohom_zero_subsingleton (i : ℤ) :
    Subsingleton (tCohom (dgModZero (koszulEnv R π)) i) := by
  refine ⟨fun x y => ?_⟩
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  apply Quotient.sound
  refine ⟨0, zero_mem _, ?_⟩
  ext n
  change (0 : PUnit) = (a.1 n - b.1 n)
  exact Subsingleton.elim _ _

private lemma tCohom_base_subsingleton [IsDomain R] (hπ : π ≠ 0) {i : ℤ} (hi : i < 0) :
    Subsingleton (tCohom (koszulEnv R π).asDGMod i) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ a : TCocycle (koszulEnv R π).asDGMod i,
      ∃ g ∈ tGrade (koszulEnv R π).asDGMod (i - 1), tDiff (koszulEnv R π).asDGMod g = a.1 := by
    intro a
    by_cases heven : i % 2 = 0
    · -- i = -2m - 2 for some m : ℕ
      let m : ℕ := Int.toNat ((-i) / 2 - 1)
      have him : i = -2 * (m : ℤ) - 2 := by omega
      have ha_m : a.1 m ∈ (koszulEnv R π).grade (-2) := by
        have := a.2.1 m
        have heq : i + 2 * (m : ℤ) = -2 := by omega
        rw [heq] at this; exact this
      have ha_m1 : a.1 (m + 1) ∈ (koszulEnv R π).grade 0 := by
        have := a.2.1 (m + 1)
        have heq : i + 2 * ((m + 1 : ℕ) : ℤ) = 0 := by push_cast; omega
        rw [heq] at this; exact this
      have ha_other : ∀ n : ℕ, n ≠ m → n ≠ m + 1 → a.1 n = 0 := by
        intro n hnm hnm1
        have hmem := a.2.1 n
        have h0 : i + 2 * (n : ℤ) ≠ 0 := by omega
        have h1 : i + 2 * (n : ℤ) ≠ -1 := by omega
        have h2 : i + 2 * (n : ℤ) ≠ -2 := by omega
        dsimp only [DGAlg.asDGMod, koszulEnv] at hmem
        simp only [h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hmem
        exact hmem
      let am : KoszulQuad R := a.1 m
      let am1 : KoszulQuad R := a.1 (m + 1)
      have ha_m' : am ∈ Submodule.span R {KoszulQuad.mk (0 : R) 0 0 1} := by
        dsimp only [koszulEnv] at ha_m
        simp only [show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte] at ha_m
        exact ha_m
      have ha_m1' : am1 ∈ Submodule.span R {KoszulQuad.mk (1 : R) 0 0 0} := ha_m1
      rw [Submodule.mem_span_singleton] at ha_m' ha_m1'
      rcases ha_m' with ⟨ra, hra⟩
      rcases ha_m1' with ⟨rb, hrb⟩
      have ham_eq : a.1 m = ⟨0, 0, 0, ra⟩ := by
        change am = _
        rw [← hra, koszulQuad_smul]; congr 1 <;> ring
      have ham1_eq : a.1 (m + 1) = ⟨rb, 0, 0, 0⟩ := by
        change am1 = _
        rw [← hrb, koszulQuad_smul]; congr 1 <;> ring
      have hdm : tDiff (koszulEnv R π).asDGMod a.1 m = 0 := congrArg (fun f => f m) a.2.2
      rw [tDiff_apply, ham_eq, ham1_eq] at hdm
      have hrb_eq : rb = -(ra * π) := by
        have hc2 := congrArg KoszulQuad.c2 hdm
        change (ra * π) + (0 * 0 + 1 * rb) = 0 at hc2
        linear_combination hc2
      let g : ℕ →₀ (koszulEnv R π).asDGMod.carrier := Finsupp.single (m + 1) ⟨0, -ra, 0, 0⟩
      refine ⟨g, ?_, ?_⟩
      · refine single_mem_tGrade ?_
        have heq : (i - 1) + 2 * ((m + 1 : ℕ) : ℤ) = -1 := by push_cast; omega
        rw [heq]
        change KoszulQuad.mk 0 (-ra) 0 0 ∈
          Submodule.span R ({KoszulQuad.mk (0 : R) 1 0 0, KoszulQuad.mk 0 0 1 0} : Set (KoszulQuad R))
        rw [Submodule.mem_span_pair]
        exact ⟨-ra, 0, by simp only [koszulQuad_smul, koszulQuad_add]; congr 1 <;> ring⟩
      · ext n
        refine (tDiff_apply (koszulEnv R π).asDGMod g n).trans ?_
        by_cases hnm : n = m
        · subst hnm
          have hg1 : g m = 0 := Finsupp.single_eq_of_ne (by omega : m ≠ m + 1)
          have hg2 : g (m + 1) = ⟨0, -ra, 0, 0⟩ := Finsupp.single_eq_same
          rw [hg1, hg2, map_zero, zero_add, ham_eq]
          change KoszulQuad.mk (0 : R) (-1) 1 0 * KoszulQuad.mk 0 (-ra) 0 0 =
            KoszulQuad.mk 0 0 0 ra
          rw [koszulQuad_mul]
          congr 1 <;> ring
        · by_cases hnm1 : n = m + 1
          · subst hnm1
            have hg1 : g (m + 1) = ⟨0, -ra, 0, 0⟩ := Finsupp.single_eq_same
            have hg2 : g (m + 1 + 1) = 0 := Finsupp.single_eq_of_ne (by omega : m + 1 + 1 ≠ m + 1)
            rw [hg1, hg2, smul_zero, add_zero, ham1_eq, hrb_eq]
            change KoszulQuad.mk ((-ra + 0) * π) (-(0 * π)) (0 * π) 0 =
              KoszulQuad.mk (-(ra * π)) 0 0 0
            congr 1 <;> ring
          · have hg1 : g n = 0 := Finsupp.single_eq_of_ne (by omega : n ≠ m + 1)
            have hg2 : g (n + 1) = 0 := Finsupp.single_eq_of_ne (by omega : n + 1 ≠ m + 1)
            rw [hg1, hg2, map_zero, smul_zero, add_zero, ha_other n hnm hnm1]
    · -- i = -2m - 1 for some m : ℕ
      let m : ℕ := Int.toNat ((-i - 1) / 2)
      have him : i = -2 * (m : ℤ) - 1 := by omega
      have ha_m : a.1 m ∈ (koszulEnv R π).grade (-1) := by
        have := a.2.1 m
        have heq : i + 2 * (m : ℤ) = -1 := by omega
        rw [heq] at this; exact this
      have ha_other : ∀ n : ℕ, n ≠ m → a.1 n = 0 := by
        intro n hnm
        have hmem := a.2.1 n
        have h0 : i + 2 * (n : ℤ) ≠ 0 := by omega
        have h1 : i + 2 * (n : ℤ) ≠ -1 := by omega
        have h2 : i + 2 * (n : ℤ) ≠ -2 := by omega
        dsimp only [DGAlg.asDGMod, koszulEnv] at hmem
        simp only [h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hmem
        exact hmem
      let am : KoszulQuad R := a.1 m
      have ha_m' : am ∈
          Submodule.span R ({KoszulQuad.mk (0 : R) 1 0 0, KoszulQuad.mk 0 0 1 0} : Set (KoszulQuad R)) := by
        dsimp only [koszulEnv] at ha_m
        simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at ha_m
        exact ha_m
      rw [Submodule.mem_span_pair] at ha_m'
      rcases ha_m' with ⟨r1, r2, hr⟩
      have ham_eq : a.1 m = ⟨0, r1, r2, 0⟩ := by
        change am = _
        rw [← hr, koszulQuad_smul, koszulQuad_smul, koszulQuad_add]; congr 1 <;> ring
      have hdm : tDiff (koszulEnv R π).asDGMod a.1 m = 0 := congrArg (fun f => f m) a.2.2
      rw [tDiff_apply, ha_other (m + 1) (by omega), smul_zero, add_zero, ham_eq] at hdm
      have hsum : (r1 + r2) * π = 0 := congrArg KoszulQuad.c0 hdm
      have hr2 : r2 = -r1 := by
        have h0 := (mul_eq_zero.mp hsum).resolve_right hπ
        linear_combination h0
      let g : ℕ →₀ (koszulEnv R π).asDGMod.carrier := Finsupp.single (m + 1) ⟨-r1, 0, 0, 0⟩
      refine ⟨g, ?_, ?_⟩
      · refine single_mem_tGrade ?_
        have heq : (i - 1) + 2 * ((m + 1 : ℕ) : ℤ) = 0 := by push_cast; omega
        rw [heq]
        change KoszulQuad.mk (-r1) 0 0 0 ∈ Submodule.span R {KoszulQuad.mk (1 : R) 0 0 0}
        rw [Submodule.mem_span_singleton]
        exact ⟨-r1, by rw [koszulQuad_smul]; congr 1 <;> ring⟩
      · ext n
        refine (tDiff_apply (koszulEnv R π).asDGMod g n).trans ?_
        by_cases hnm : n = m
        · subst hnm
          have hg1 : g m = 0 := Finsupp.single_eq_of_ne (by omega : m ≠ m + 1)
          have hg2 : g (m + 1) = ⟨-r1, 0, 0, 0⟩ := Finsupp.single_eq_same
          rw [hg1, hg2, map_zero, zero_add, ham_eq, hr2]
          change KoszulQuad.mk (0 : R) (-1) 1 0 * KoszulQuad.mk (-r1) 0 0 0 =
            KoszulQuad.mk 0 r1 (-r1) 0
          rw [koszulQuad_mul]
          congr 1 <;> ring
        · by_cases hnm1 : n = m + 1
          · subst hnm1
            have hg1 : g (m + 1) = ⟨-r1, 0, 0, 0⟩ := Finsupp.single_eq_same
            have hg2 : g (m + 1 + 1) = 0 := Finsupp.single_eq_of_ne (by omega : m + 1 + 1 ≠ m + 1)
            rw [hg1, hg2, smul_zero, add_zero, ha_other (m + 1) (by omega)]
            change KoszulQuad.mk ((0 + 0) * π) (-(0 * π)) (0 * π) 0 = 0
            rw [koszulQuad_zero]
            congr 1 <;> ring
          · have hg1 : g n = 0 := Finsupp.single_eq_of_ne (by omega : n ≠ m + 1)
            have hg2 : g (n + 1) = 0 := Finsupp.single_eq_of_ne (by omega : n + 1 ≠ m + 1)
            rw [hg1, hg2, map_zero, smul_zero, add_zero, ha_other n hnm]
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  rcases hzero a with ⟨ga, hga, hda⟩
  rcases hzero b with ⟨gb, hgb, hdb⟩
  exact Quotient.sound ⟨ga - gb, sub_mem hga hgb, by rw [map_sub, hda, hdb]⟩

private lemma tDiff_shift (M : DGMod (koszulEnv R π)) (k : ℤ) (f : ℕ →₀ M.carrier) :
    tDiff (dgModShift M k) f = (if k % 2 = 0 then (1 : ℤ) else -1) • tDiff M f := by
  ext n
  let f' : ℕ →₀ (dgModShift M k).carrier := f
  have hL : (tDiff (dgModShift M k) f') n = (dgModShift M k).d (f' n) +
      (dgModShift M k).bMod.smul (zElem R π) (f' (n + 1)) := tDiff_apply (dgModShift M k) f' n
  have hR : (tDiff M f) n = M.d (f n) + zElem R π • f (n + 1) := tDiff_apply M f n
  by_cases hk : k % 2 = 0
  · have hpos : ((if k % 2 = 0 then (1 : ℤ) else -1) • tDiff M f) n = (tDiff M f) n := by
      rw [if_pos hk, one_smul]
    refine hL.trans (Eq.trans ?_ (hpos.trans hR).symm)
    change ((if k % 2 = 0 then (1 : ℤ) else -1) • M.d) (f n) +
      ((if k % 2 = 0 then M.bMod else Module.compHom M.carrier (koszulEnv R π).sign).smul
        (zElem R π) (f (n + 1)) : M.carrier) = M.d (f n) + zElem R π • f (n + 1)
    rw [if_pos hk, one_smul, if_pos hk]
    rfl
  · have hneg : ((if k % 2 = 0 then (1 : ℤ) else -1) • tDiff M f) n = -((tDiff M f) n) := by
      rw [if_neg hk, neg_one_zsmul, Finsupp.neg_apply]
    refine hL.trans (Eq.trans ?_ (hneg.trans (congrArg Neg.neg hR)).symm)
    change ((if k % 2 = 0 then (1 : ℤ) else -1) • M.d) (f n) +
      ((if k % 2 = 0 then M.bMod else Module.compHom M.carrier (koszulEnv R π).sign).smul
        (zElem R π) (f (n + 1)) : M.carrier) = -(M.d (f n) + zElem R π • f (n + 1))
    rw [if_neg hk, LinearMap.smul_apply, neg_one_zsmul, if_neg hk]
    change -M.d (f n) + (koszulEnv R π).sign (zElem R π) • f (n + 1) =
      -(M.d (f n) + zElem R π • f (n + 1))
    rw [zElem_sign, neg_smul, neg_add]

private lemma tCohom_shift_subsingleton (M : DGMod (koszulEnv R π)) (k i : ℤ)
    (h : Subsingleton (tCohom M (i + k))) :
    Subsingleton (tCohom (dgModShift M k) i) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ a : TCocycle (dgModShift M k) i,
      ∃ g ∈ tGrade (dgModShift M k) (i - 1), tDiff (dgModShift M k) g = a.1 := by
    intro a
    let f : ℕ →₀ M.carrier := a.1
    have ha_g : f ∈ tGrade M (i + k) := by
      intro n
      have h1 : (i + 2 * (n : ℤ)) + k = (i + k) + 2 * (n : ℤ) := by omega
      rw [← h1]
      exact a.2.1 n
    have ha_d : tDiff M f = 0 := by
      have hd : tDiff (dgModShift M k) f = 0 := a.2.2
      rw [tDiff_shift] at hd
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, one_smul] at hd
        exact hd
      · rw [if_neg hk, neg_one_zsmul] at hd
        exact neg_eq_zero.mp hd
    have hq : Quotient.mk (tCohomSetoid M (i + k)) ⟨f, ha_g, ha_d⟩ =
        Quotient.mk (tCohomSetoid M (i + k)) ⟨0, zero_mem _, map_zero _⟩ :=
      h.elim _ _
    rcases Quotient.exact hq with ⟨g, hg, hgd⟩
    have hgd' : tDiff M g = f := by
      have h1 : tDiff M g = f - 0 := hgd
      rw [sub_zero] at h1
      exact h1
    have hg_shift : g ∈ tGrade (dgModShift M k) (i - 1) := by
      intro n
      have h1 : ((i - 1) + 2 * (n : ℤ)) + k = ((i + k) - 1) + 2 * (n : ℤ) := by omega
      change g n ∈ M.grade (((i - 1) + 2 * (n : ℤ)) + k)
      rw [h1]
      exact hg n
    by_cases hk : k % 2 = 0
    · refine ⟨g, hg_shift, ?_⟩
      rw [tDiff_shift, if_pos hk, one_smul, hgd']
    · let g' : ℕ →₀ (dgModShift M k).carrier := g
      refine ⟨-g', neg_mem hg_shift, ?_⟩
      have hneg : tDiff (dgModShift M k) (-g') = -(tDiff (dgModShift M k) g') := map_neg _ _
      have hsh : tDiff (dgModShift M k) g = -(tDiff M g) := by
        rw [tDiff_shift, if_neg hk, neg_one_zsmul]
      have hnn : -(-(tDiff M g)) = f := by rw [neg_neg, hgd']
      exact hneg.trans ((congrArg Neg.neg hsh).trans hnn)
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  rcases hzero a with ⟨ga, hga, hda⟩
  rcases hzero b with ⟨gb, hgb, hdb⟩
  exact Quotient.sound ⟨ga - gb, sub_mem hga hgb, by rw [map_sub, hda, hdb]⟩

private lemma tCohom_cone_subsingleton {M N : DGMod (koszulEnv R π)} (f : M ⟶ N) (i : ℤ)
    (hM : Subsingleton (tCohom M (i + 1))) (hN : Subsingleton (tCohom N i)) :
    Subsingleton (tCohom (dgModCone f) i) := by
  have hM1 : Subsingleton (tCohom (dgModShift M 1) i) :=
    tCohom_shift_subsingleton M 1 i hM
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ a : TCocycle (dgModCone f) i,
      ∃ g ∈ tGrade (dgModCone f) (i - 1), tDiff (dgModCone f) g = a.1 := by
    intro a
    let p2 : ℕ →₀ (dgModShift M 1).carrier :=
      Finsupp.mapRange (fun p : (dgModCone f).carrier => p.2) rfl a.1
    have hp2_g : p2 ∈ tGrade (dgModShift M 1) i := by
      intro n
      change (a.1 n).2 ∈ (dgModShift M 1).grade (i + 2 * (n : ℤ))
      exact (a.2.1 n).2
    have hp2_d : tDiff (dgModShift M 1) p2 = 0 := by
      ext n
      have hd := congrArg (fun q => (q n).2) a.2.2
      simp only [tDiff_apply, Finsupp.zero_apply] at hd ⊢
      exact hd
    have hq2 : Quotient.mk (tCohomSetoid (dgModShift M 1) i) ⟨p2, hp2_g, hp2_d⟩ =
        Quotient.mk (tCohomSetoid (dgModShift M 1) i) ⟨0, zero_mem _, map_zero _⟩ :=
      hM1.elim _ _
    rcases Quotient.exact hq2 with ⟨q2, hq2_g, hq2_d⟩
    have hq2_d' : tDiff (dgModShift M 1) q2 = p2 := by simpa using hq2_d
    let g2 : ℕ →₀ (dgModCone f).carrier :=
      Finsupp.mapRange (fun u : (dgModShift M 1).carrier => ((0 : N.carrier), u)) rfl q2
    have hg2_g : g2 ∈ tGrade (dgModCone f) (i - 1) := by
      intro n
      change ((0 : N.carrier), q2 n) ∈ (dgModCone f).grade ((i - 1) + 2 * (n : ℤ))
      exact ⟨zero_mem _, hq2_g n⟩
    let a' : ℕ →₀ (dgModCone f).carrier := a.1 - tDiff (dgModCone f) g2
    have ha'_g : a' ∈ tGrade (dgModCone f) i := by
      have h1 : (i - 1) + 1 = i := by omega
      refine sub_mem a.2.1 ?_
      rw [← h1]
      exact tDiff_mem (dgModCone f) hg2_g
    have ha'_d : tDiff (dgModCone f) a' = 0 := by rw [map_sub, a.2.2, tDiff_sq, sub_self]
    have ha'_snd : ∀ n : ℕ, (a' n).2 = 0 := by
      intro n
      have hq2n := congrArg (fun q => q n) hq2_d'
      have h1 : (a' n).2 = (a.1 n).2 - ((dgModShift M 1).d (q2 n) + zElem R π • q2 (n + 1)) := by
        have ht := congrArg Prod.snd (tDiff_apply (dgModCone f) g2 n)
        change (a.1 n).2 - (tDiff (dgModCone f) g2 n).2 = _
        rw [ht]
        rfl
      have h2 : (dgModShift M 1).d (q2 n) + zElem R π • q2 (n + 1) = (a.1 n).2 := by
        have hp2n : p2 n = (a.1 n).2 :=
          Finsupp.mapRange_apply (f := fun p : (dgModCone f).carrier => p.2)
        rw [← hp2n, ← hq2n, tDiff_apply]
      rw [h1, h2, sub_self]
    let p1 : ℕ →₀ N.carrier :=
      Finsupp.mapRange (fun p : (dgModCone f).carrier => p.1) rfl a'
    have hp1_g : p1 ∈ tGrade N i := by
      intro n
      change (a' n).1 ∈ N.grade (i + 2 * (n : ℤ))
      exact (ha'_g n).1
    have hp1_d : tDiff N p1 = 0 := by
      ext n
      have hd := congrArg (fun q => (q n).1) ha'_d
      simp only [tDiff_apply, Finsupp.zero_apply] at hd ⊢
      have h2n : (a' n).2 = 0 := ha'_snd n
      have hfd : ((dgModCone f).d (a' n)).1 = N.d (a' n).1 := by
        have h0 : f.toLinearMap (a' n).2 = 0 := by rw [h2n]; exact map_zero f.toLinearMap
        change N.d (a' n).1 + f.toLinearMap (a' n).2 = N.d (a' n).1
        rw [h0, add_zero]
      change N.d (a' n).1 + zElem R π • (a' (n + 1)).1 = 0
      change ((dgModCone f).d (a' n)).1 + zElem R π • (a' (n + 1)).1 = 0 at hd
      rw [← hfd]
      exact hd
    have hq1 : Quotient.mk (tCohomSetoid N i) ⟨p1, hp1_g, hp1_d⟩ =
        Quotient.mk (tCohomSetoid N i) ⟨0, zero_mem _, map_zero _⟩ :=
      hN.elim _ _
    rcases Quotient.exact hq1 with ⟨q1, hq1_g, hq1_d⟩
    have hq1_d' : tDiff N q1 = p1 := by
      have h1 : tDiff N q1 = p1 - 0 := hq1_d
      rw [sub_zero] at h1
      exact h1
    let g1 : ℕ →₀ (dgModCone f).carrier :=
      Finsupp.mapRange (fun u : N.carrier => (u, (0 : (dgModShift M 1).carrier))) rfl q1
    have hg1_g : g1 ∈ tGrade (dgModCone f) (i - 1) := by
      intro n
      change (q1 n, (0 : (dgModShift M 1).carrier)) ∈ (dgModCone f).grade ((i - 1) + 2 * (n : ℤ))
      exact ⟨hq1_g n, zero_mem _⟩
    have hg1_d : tDiff (dgModCone f) g1 = a' := by
      apply Finsupp.ext; intro n; apply Prod.ext
      · have hq1n := congrArg (fun q => q n) hq1_d'
        have h1 : (tDiff (dgModCone f) g1 n).1 = N.d (q1 n) + zElem R π • q1 (n + 1) := by
          have ht := congrArg Prod.fst (tDiff_apply (dgModCone f) g1 n)
          rw [ht]
          change (N.d (q1 n) + f.toLinearMap (0 : M.carrier)) + zElem R π • q1 (n + 1) = _
          rw [map_zero f.toLinearMap, add_zero]
        have hp1n : p1 n = (a' n).1 :=
          Finsupp.mapRange_apply (f := fun p : (dgModCone f).carrier => p.1)
        rw [h1, ← hp1n, ← hq1n, tDiff_apply]
      · have ht := congrArg Prod.snd (tDiff_apply (dgModCone f) g1 n)
        rw [ht, ha'_snd n]
        change (dgModShift M 1).d 0 + zElem R π • (0 : (dgModShift M 1).carrier) = 0
        rw [map_zero, smul_zero, add_zero]
    refine ⟨g1 + g2, add_mem hg1_g hg2_g, ?_⟩
    rw [map_add, hg1_d]
    simp only [a']
    abel
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  rcases hzero a with ⟨ga, hga, hda⟩
  rcases hzero b with ⟨gb, hgb, hdb⟩
  exact Quotient.sound ⟨ga - gb, sub_mem hga hgb, by rw [map_sub, hda, hdb]⟩

private lemma tCohom_resField_nontrivial [IsLocalRing R] (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (m : ℕ) : ¬ Subsingleton (tCohom (resFieldDGMod R π hπ) (-2 * (m : ℤ))) := by
  intro hsub
  let M := resFieldDGMod R π hπ
  have hdiff_zero : ∀ f : ℕ →₀ M.carrier, tDiff M f = 0 := by
    intro f
    ext n
    rw [tDiff_apply]
    let x : IsLocalRing.ResidueField R := f (n + 1)
    change (0 : IsLocalRing.ResidueField R) + IsLocalRing.residue R (zElem R π).c0 * x = 0
    change (0 : IsLocalRing.ResidueField R) + IsLocalRing.residue R 0 * x = 0
    simp
  let e : ℕ →₀ M.carrier := Finsupp.single m (1 : IsLocalRing.ResidueField R)
  have he_g : e ∈ tGrade M (-2 * (m : ℤ)) := by
    refine single_mem_tGrade ?_
    have heq : -2 * (m : ℤ) + 2 * (m : ℤ) = 0 := by omega
    rw [heq]
    change (1 : IsLocalRing.ResidueField R) ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule R _) else ⊥)
    simp only [↓reduceIte]
    exact Submodule.mem_top
  have hq : Quotient.mk (tCohomSetoid M (-2 * (m : ℤ))) ⟨e, he_g, hdiff_zero e⟩ =
      Quotient.mk (tCohomSetoid M (-2 * (m : ℤ))) ⟨0, zero_mem _, map_zero _⟩ :=
    hsub.elim _ _
  rcases Quotient.exact hq with ⟨g, _, hgd⟩
  have hgd' : (0 : ℕ →₀ M.carrier) = e := by
    rw [hdiff_zero g, sub_zero] at hgd
    exact hgd
  have h10 : (0 : IsLocalRing.ResidueField R) = 1 := by
    have h := congrArg (fun f => f m) hgd'
    change (0 : IsLocalRing.ResidueField R) = (Finsupp.single m (1 : IsLocalRing.ResidueField R)) m at h
    rw [Finsupp.single_eq_same] at h
    exact h
  exact zero_ne_one h10

end DerivedResolutionFunctor

private lemma not_inThickSpan_resField (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (π : R) (hπ : Irreducible π)
    (D : Type 1) [Category.{0} D] (Q : DGMod (koszulEnv R π) ⥤ D)
    [Q.IsLocalization (dgModIsQuasiIso (koszulEnv R π))] :
    ¬ InThickSpan (koszulEnv R π) D Q
      (Q.obj (resFieldDGMod R π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit))) := by
  let G : ℤ → (D ⥤ Type) := fun i =>
    Localization.lift (tCohomFunctor (R := R) (π := π) i) (tCohomFunctor_inverts (R := R) (π := π) i) Q
  let iso : ∀ i : ℤ, Q ⋙ G i ≅ tCohomFunctor (R := R) (π := π) i := fun i =>
    Localization.fac (tCohomFunctor (R := R) (π := π) i) (tCohomFunctor_inverts (R := R) (π := π) i) Q
  have hiff : ∀ (M : DGMod (koszulEnv R π)) (i : ℤ),
      Subsingleton ((G i).obj (Q.obj M)) ↔ Subsingleton (tCohom M i) := by
    intro M i
    have h1 : (Q ⋙ G i).obj M = (G i).obj (Q.obj M) := rfl
    have h2 : (tCohomFunctor (R := R) (π := π) i).obj M = tCohom M i := rfl
    rw [← h1, ← h2]
    exact (Iso.toEquiv ((iso i).app M)).subsingleton_congr
  let P : D → Prop := fun X => ∃ N : ℤ, ∀ i : ℤ, i < N → Subsingleton ((G i).obj X)
  have hP : ∀ {X : D}, InThickSpan (koszulEnv R π) D Q X → P X := by
    intro X hX
    induction hX with
    | zero =>
      exact ⟨0, fun i _ => (hiff _ i).mpr (tCohom_zero_subsingleton i)⟩
    | base =>
      exact ⟨0, fun i hi => (hiff _ i).mpr (tCohom_base_subsingleton hπ.ne_zero hi)⟩
    | shift k _ ih =>
      rcases ih with ⟨N, hN⟩
      refine ⟨N - k, fun i hi => ?_⟩
      exact (hiff _ i).mpr (tCohom_shift_subsingleton _ k i ((hiff _ (i + k)).mp (hN (i + k) (by omega))))
    | cone f _ _ ihM ihN =>
      rcases ihM with ⟨N1, hN1⟩
      rcases ihN with ⟨N2, hN2⟩
      refine ⟨min (N1 - 1) N2, fun i hi => ?_⟩
      have h1 : i + 1 < N1 := by omega
      have h2 : i < N2 := by omega
      exact (hiff _ i).mpr (tCohom_cone_subsingleton f i
        ((hiff _ (i + 1)).mp (hN1 (i + 1) h1))
        ((hiff _ i).mp (hN2 i h2)))
    | retract ι ρ hιρ _ ihX =>
      rcases ihX with ⟨N, hN⟩
      refine ⟨N, fun i hi => ?_⟩
      have hsubX := hN i hi
      have hinj : Function.Injective ((G i).map ι) := by
        intro a b hab
        have hcomp : ((G i).map ι ≫ (G i).map ρ) = 𝟙 ((G i).obj _) := by
          rw [← CategoryTheory.Functor.map_comp, hιρ, CategoryTheory.Functor.map_id]
        have ha : (G i).map ρ ((G i).map ι a) = a := congrArg (fun f => f a) hcomp
        have hb : (G i).map ρ ((G i).map ι b) = b := congrArg (fun f => f b) hcomp
        rw [← ha, ← hb, hab]
      exact hinj.subsingleton
  intro hmem
  rcases hP hmem with ⟨N, hN⟩
  let m : ℕ := N.natAbs + 1
  have hm : -2 * (m : ℤ) < N := by omega
  exact tCohom_resField_nontrivial ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit) m
    ((hiff _ (-2 * (m : ℤ))).mp (hN (-2 * (m : ℤ)) hm))

end OMA.P_mo_484619

theorem OMA.solution : type_of% @OMA.S_mo_484619.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ _
    exact IsDiscreteValuationRing.exists_irreducible R
  · intro R _ _ _ π hπ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_484619.koszulRes_grade_free R π
    · exact OMA.P_mo_484619.koszulAug_isQuasiIso R π hπ
    · exact OMA.P_mo_484619.koszulTensorMap_d R π
    · exact fun {i j} a b c d hb hc => OMA.P_mo_484619.koszulTensorMap_mul R π a b c d hb hc
    · intro D _ Q _
      exact OMA.P_mo_484619.not_inThickSpan_resField R π hπ D Q

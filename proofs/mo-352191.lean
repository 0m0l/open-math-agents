import OMAStatements.S_mo_352191
import Mathlib

namespace OMA_mo_352191_proof

section StalkHelpers

private def stalkRel {X : Type*} [TopologicalSpace X] (x : X) {R : Type*} [CommRing R]
    (G : TopologicalSpace.Opens X → Type*) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
    (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V)
    (a b : Σ U : { U : TopologicalSpace.Opens X // x ∈ U }, G U.1) : Prop :=
  ∃ (W : TopologicalSpace.Opens X) (_ : x ∈ W) (h1 : W ≤ a.1.1) (h2 : W ≤ b.1.1),
    rG h1 a.2 = rG h2 b.2

private def stalkSetoid {X : Type*} [TopologicalSpace X] (x : X) {R : Type*} [CommRing R]
    (G : TopologicalSpace.Opens X → Type*) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
    (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V)
    (_hres_id : ∀ (U : TopologicalSpace.Opens X) (s : G U), rG le_rfl s = s)
    (hres_comp : ∀ {U V W : TopologicalSpace.Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (s : G U),
      rG h1 (rG h2 s) = rG (h1.trans h2) s) :
    Setoid (Σ U : { U : TopologicalSpace.Opens X // x ∈ U }, G U.1) where
  r := stalkRel x G rG
  iseqv :=
    { refl := fun a => ⟨a.1.1, a.1.2, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨W, hW, h1, h2, h⟩ => ⟨W, hW, h2, h1, h.symm⟩
      trans := fun {a b c} ⟨W1, hW1, h1a, h1b, h1⟩ ⟨W2, hW2, h2b, h2c, h2⟩ =>
        ⟨W1 ⊓ W2, ⟨hW1, hW2⟩, inf_le_left.trans h1a, inf_le_right.trans h2c, by
          rw [← hres_comp inf_le_left h1a, h1, hres_comp inf_le_left h1b,
            ← hres_comp inf_le_right h2b, h2, hres_comp inf_le_right h2c]⟩ }

private lemma exists_stalk {X : Type u} [TopologicalSpace X] (x : X) {R : Type v} [CommRing R]
    (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
    (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V)
    (hres_id : ∀ (U : TopologicalSpace.Opens X) (s : G U), rG le_rfl s = s)
    (hres_comp : ∀ {U V W : TopologicalSpace.Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (s : G U),
      rG h1 (rG h2 s) = rG (h1.trans h2) s) :
    ∃ (S : Type (max u v)) (_ : AddCommGroup S) (_ : Module R S)
      (germ : ∀ U : TopologicalSpace.Opens X, x ∈ U → G U →ₗ[R] S),
      (∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U) (s : G U),
        germ V hV (rG hVU s) = germ U (hVU hV) s) ∧
      (∀ t : S, ∃ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), germ U hU s = t) ∧
      (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U),
        germ U hU s = 0 ↔ ∃ (V : TopologicalSpace.Opens X) (hV : x ∈ V) (hVU : V ≤ U),
          rG hVU s = 0) := by
  let st := stalkSetoid x G rG hres_id hres_comp
  let S := Quotient st
  let mk (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U) : S := Quotient.mk st ⟨⟨U, hU⟩, s⟩
  have hmk_eq : ∀ {U V : TopologicalSpace.Opens X} (hU : x ∈ U) (hV : x ∈ V) (s : G U) (t : G V),
      mk U hU s = mk V hV t ↔ ∃ (W : TopologicalSpace.Opens X) (_ : x ∈ W) (h1 : W ≤ U) (h2 : W ≤ V),
        rG h1 s = rG h2 t := fun _ _ _ _ => Quotient.eq (r := st)
  have hmk_res : ∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U) (s : G U),
      mk V hV (rG hVU s) = mk U (hVU hV) s := fun {U V} hV hVU s =>
    (hmk_eq hV (hVU hV) _ _).mpr ⟨V, hV, le_rfl, hVU, hres_id V _⟩
  let addFn : S → S → S := Quotient.lift₂
    (fun a b => mk (a.1.1 ⊓ b.1.1) (TopologicalSpace.Opens.mem_inf.mpr ⟨a.1.2, b.1.2⟩)
      (rG inf_le_left a.2 + rG inf_le_right b.2))
    (fun a₁ b₁ a₂ b₂ ⟨W1, hW1, ha1, ha2, ha⟩ ⟨W2, hW2, hb1, hb2, hb⟩ => by
      apply (hmk_eq _ _ _ _).mpr
      refine ⟨W1 ⊓ W2, TopologicalSpace.Opens.mem_inf.mpr ⟨hW1, hW2⟩,
        inf_le_inf ha1 hb1, inf_le_inf ha2 hb2, ?_⟩
      simp only [map_add, hres_comp]
      have hA : rG ((inf_le_left : W1 ⊓ W2 ≤ W1).trans ha1) a₁.2 =
          rG ((inf_le_left : W1 ⊓ W2 ≤ W1).trans ha2) a₂.2 :=
        (hres_comp (inf_le_left : W1 ⊓ W2 ≤ W1) ha1 a₁.2).symm.trans
          ((congrArg (rG (inf_le_left : W1 ⊓ W2 ≤ W1)) ha).trans
            (hres_comp (inf_le_left : W1 ⊓ W2 ≤ W1) ha2 a₂.2))
      have hB : rG ((inf_le_right : W1 ⊓ W2 ≤ W2).trans hb1) b₁.2 =
          rG ((inf_le_right : W1 ⊓ W2 ≤ W2).trans hb2) b₂.2 :=
        (hres_comp (inf_le_right : W1 ⊓ W2 ≤ W2) hb1 b₁.2).symm.trans
          ((congrArg (rG (inf_le_right : W1 ⊓ W2 ≤ W2)) hb).trans
            (hres_comp (inf_le_right : W1 ⊓ W2 ≤ W2) hb2 b₂.2))
      rw [hA, hB])
  let zeroEl : S := mk ⊤ (TopologicalSpace.Opens.mem_top x) 0
  let negFn : S → S := Quotient.lift (fun a => mk a.1.1 a.1.2 (-a.2))
    (fun a₁ a₂ ⟨W, hW, h1, h2, h⟩ => (hmk_eq _ _ _ _).mpr ⟨W, hW, h1, h2, by simp [h]⟩)
  let smulFn (c : R) : S → S := Quotient.lift (fun a => mk a.1.1 a.1.2 (c • a.2))
    (fun a₁ a₂ ⟨W, hW, h1, h2, h⟩ => (hmk_eq _ _ _ _).mpr ⟨W, hW, h1, h2, by simp [h]⟩)
  have hadd_mk : ∀ {U V : TopologicalSpace.Opens X} (hU : x ∈ U) (hV : x ∈ V) (s : G U) (t : G V),
      addFn (mk U hU s) (mk V hV t) =
        mk (U ⊓ V) (TopologicalSpace.Opens.mem_inf.mpr ⟨hU, hV⟩)
          (rG inf_le_left s + rG inf_le_right t) := fun _ _ _ _ => rfl
  have hadd_same : ∀ {U : TopologicalSpace.Opens X} (hU : x ∈ U) (s t : G U),
      addFn (mk U hU s) (mk U hU t) = mk U hU (s + t) := by
    intro U hU s t
    rw [hadd_mk]
    refine (hmk_eq _ _ _ _).mpr ⟨U ⊓ U, TopologicalSpace.Opens.mem_inf.mpr ⟨hU, hU⟩,
      le_rfl, inf_le_left, ?_⟩
    simp [hres_id]
  have hzero_mk : ∀ {U : TopologicalSpace.Opens X} (hU : x ∈ U), mk U hU 0 = zeroEl := by
    intro U hU
    exact (hmk_eq hU (TopologicalSpace.Opens.mem_top x) 0 0).mpr ⟨U, hU, le_rfl, le_top, by simp⟩
  letI : Zero S := ⟨zeroEl⟩
  letI : Add S := ⟨addFn⟩
  letI : Neg S := ⟨negFn⟩
  letI addInst : AddCommGroup S :=
    { add := addFn
      zero := zeroEl
      neg := negFn
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        refine Quotient.inductionOn₃ a b c fun x1 x2 x3 => ?_
        apply (hmk_eq _ _ _ _).mpr
        refine ⟨(x1.1.1 ⊓ x2.1.1) ⊓ x3.1.1,
          TopologicalSpace.Opens.mem_inf.mpr
            ⟨TopologicalSpace.Opens.mem_inf.mpr ⟨x1.1.2, x2.1.2⟩, x3.1.2⟩,
          le_rfl,
          le_inf (inf_le_left.trans inf_le_left)
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right), ?_⟩
        simp only [map_add, hres_comp, hres_id, add_assoc]
      zero_add := fun a => by
        refine Quotient.inductionOn a fun x1 => ?_
        rw [show zeroEl = mk x1.1.1 x1.1.2 0 from (hzero_mk x1.1.2).symm]
        exact (hadd_same x1.1.2 0 x1.2).trans (by rw [zero_add])
      add_zero := fun a => by
        refine Quotient.inductionOn a fun x1 => ?_
        rw [show zeroEl = mk x1.1.1 x1.1.2 0 from (hzero_mk x1.1.2).symm]
        exact (hadd_same x1.1.2 x1.2 0).trans (by rw [add_zero])
      neg_add_cancel := fun a => by
        refine Quotient.inductionOn a fun x1 => ?_
        change addFn (mk x1.1.1 x1.1.2 (-x1.2)) (mk x1.1.1 x1.1.2 x1.2) = zeroEl
        rw [hadd_same, neg_add_cancel, hzero_mk]
      add_comm := fun a b => by
        refine Quotient.inductionOn₂ a b fun x1 x2 => ?_
        apply (hmk_eq _ _ _ _).mpr
        refine ⟨x1.1.1 ⊓ x2.1.1, TopologicalSpace.Opens.mem_inf.mpr ⟨x1.1.2, x2.1.2⟩,
          le_rfl, le_inf inf_le_right inf_le_left, ?_⟩
        simp only [map_add, hres_comp, hres_id, add_comm] }
  letI modInst : Module R S :=
    { smul := smulFn
      one_smul := fun a => Quotient.inductionOn a fun x1 => by
        change mk x1.1.1 x1.1.2 ((1 : R) • x1.2) = mk x1.1.1 x1.1.2 x1.2; rw [one_smul]
      mul_smul := fun r s a => Quotient.inductionOn a fun x1 => by
        change mk x1.1.1 x1.1.2 ((r * s) • x1.2) = mk x1.1.1 x1.1.2 (r • (s • x1.2)); rw [mul_smul]
      smul_zero := fun r => by
        change mk ⊤ (TopologicalSpace.Opens.mem_top x) (r • (0 : G ⊤)) =
          mk ⊤ (TopologicalSpace.Opens.mem_top x) 0
        rw [smul_zero]
      smul_add := fun r a b => Quotient.inductionOn₂ a b fun x1 x2 => by
        change mk _ _ (r • (rG inf_le_left x1.2 + rG inf_le_right x2.2)) =
          mk _ _ (rG inf_le_left (r • x1.2) + rG inf_le_right (r • x2.2))
        simp [smul_add]
      add_smul := fun r s a => Quotient.inductionOn a fun x1 => by
        change mk _ _ ((r + s) • x1.2) = addFn (mk _ _ (r • x1.2)) (mk _ _ (s • x1.2))
        rw [hadd_same, add_smul]
      zero_smul := fun a => Quotient.inductionOn a fun x1 => by
        change mk _ _ ((0 : R) • x1.2) = zeroEl; rw [zero_smul, hzero_mk] }
  let germ : ∀ U : TopologicalSpace.Opens X, x ∈ U → G U →ₗ[R] S := fun U hU =>
    { toFun := mk U hU
      map_add' := fun s t => (hadd_same hU s t).symm
      map_smul' := fun _ _ => rfl }
  refine ⟨S, addInst, modInst, germ, hmk_res, ?_, ?_⟩
  · intro t
    refine Quotient.inductionOn t fun a => ⟨a.1.1, a.1.2, a.2, rfl⟩
  · intro U hU s
    change mk U hU s = zeroEl ↔ _
    rw [show zeroEl = mk ⊤ (TopologicalSpace.Opens.mem_top x) 0 from rfl, hmk_eq]
    constructor
    · rintro ⟨W, hW, h1, h2, h⟩
      exact ⟨W, hW, h1, by simpa using h⟩
    · rintro ⟨V, hV, hVU, h0⟩
      exact ⟨V, hV, hVU, le_top, by simp [h0]⟩

private lemma stalk_lift {X : Type*} [TopologicalSpace X] (x : X) {R : Type*} [CommRing R]
    (G : TopologicalSpace.Opens X → Type*) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
    (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V)
    (SG : Type*) [AddCommGroup SG] [Module R SG]
    (gG : ∀ U : TopologicalSpace.Opens X, x ∈ U → G U →ₗ[R] SG)
    (hres : ∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U) (s : G U),
      gG V hV (rG hVU s) = gG U (hVU hV) s)
    (hsurj : ∀ t : SG, ∃ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), gG U hU s = t)
    (hzero : ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U),
      gG U hU s = 0 ↔ ∃ (V : TopologicalSpace.Opens X) (hV : x ∈ V) (hVU : V ≤ U), rG hVU s = 0)
    (T : Type*) [AddCommGroup T] [Module R T]
    (φ : ∀ U : TopologicalSpace.Opens X, x ∈ U → G U →ₗ[R] T)
    (hφ : ∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U) (s : G U),
      φ V hV (rG hVU s) = φ U (hVU hV) s) :
    ∃! ψ : SG →ₗ[R] T, ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U),
      ψ (gG U hU s) = φ U hU s := by
  have hwd : ∀ (U V : TopologicalSpace.Opens X) (hU : x ∈ U) (hV : x ∈ V) (s : G U) (t : G V),
      gG U hU s = gG V hV t → φ U hU s = φ V hV t := by
    intro U V hU hV s t hst
    have hUV : x ∈ U ⊓ V := TopologicalSpace.Opens.mem_inf.mpr ⟨hU, hV⟩
    have hsub : gG (U ⊓ V) hUV (rG inf_le_left s - rG inf_le_right t) = 0 := by
      rw [map_sub, hres hUV inf_le_left, hres hUV inf_le_right, hst, sub_self]
    obtain ⟨W, hW, hWUV, h0⟩ := (hzero _ _ _).mp hsub
    have heq : rG hWUV (rG inf_le_left s) = rG hWUV (rG inf_le_right t) :=
      sub_eq_zero.mp (by rwa [map_sub] at h0)
    calc φ U hU s
        = φ (U ⊓ V) hUV (rG inf_le_left s) := (hφ hUV inf_le_left s).symm
      _ = φ W hW (rG hWUV (rG inf_le_left s)) := (hφ hW hWUV _).symm
      _ = φ W hW (rG hWUV (rG inf_le_right t)) := by rw [heq]
      _ = φ (U ⊓ V) hUV (rG inf_le_right t) := hφ hW hWUV _
      _ = φ V hV t := hφ hUV inf_le_right t
  let fn (t : SG) : T :=
    let h := hsurj t
    φ h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
  have hfn : ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), fn (gG U hU s) = φ U hU s := by
    intro U hU s
    dsimp only [fn]
    have h := hsurj (gG U hU s)
    exact hwd _ U _ hU _ s h.choose_spec.choose_spec.choose_spec
  let ψ : SG →ₗ[R] T :=
    { toFun := fn
      map_add' := fun t1 t2 => by
        obtain ⟨U1, hU1, s1, rfl⟩ := hsurj t1
        obtain ⟨U2, hU2, s2, rfl⟩ := hsurj t2
        have hUV : x ∈ U1 ⊓ U2 := TopologicalSpace.Opens.mem_inf.mpr ⟨hU1, hU2⟩
        have hsum : gG U1 hU1 s1 + gG U2 hU2 s2 =
            gG (U1 ⊓ U2) hUV (rG inf_le_left s1 + rG inf_le_right s2) := by
          rw [map_add, hres hUV inf_le_left, hres hUV inf_le_right]
        rw [hsum, hfn, hfn, hfn, map_add, hφ hUV inf_le_left, hφ hUV inf_le_right]
      map_smul' := fun r t => by
        obtain ⟨U, hU, s, rfl⟩ := hsurj t
        rw [← map_smul, hfn, hfn, map_smul]; rfl }
  refine ⟨ψ, hfn, fun ψ' hψ' => LinearMap.ext fun t => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := hsurj t
  exact (hψ' U hU s).trans (hfn U hU s).symm

end StalkHelpers

theorem main_proof (X : Type u) [TopologicalSpace X] (x : X) (R : Type v) [CommRing R] :
    let isStalk (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
        (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V)
        (S : Type (max u v)) [AddCommGroup S] [Module R S]
        (germ : ∀ U : TopologicalSpace.Opens X, x ∈ U → G U →ₗ[R] S) : Prop :=
      (∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U) (s : G U),
        germ V hV (rG hVU s) = germ U (hVU hV) s) ∧
      (∀ t : S, ∃ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), germ U hU s = t) ∧
      (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U),
        germ U hU s = 0 ↔ ∃ (V : TopologicalSpace.Opens X) (hV : x ∈ V) (hVU : V ≤ U), rG hVU s = 0);
    (∀ (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
      (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V),
      (∀ (U : TopologicalSpace.Opens X) (s : G U), rG le_rfl s = s) →
      (∀ {U V W : TopologicalSpace.Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (s : G U),
        rG h1 (rG h2 s) = rG (h1.trans h2) s) →
      ∃ (S : Type (max u v)) (_ : AddCommGroup S) (_ : Module R S)
        (germ : ∀ U, x ∈ U → G U →ₗ[R] S), isStalk G rG S germ) ∧
    (∀ (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
      (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V)
      (S1 S2 : Type (max u v)) [AddCommGroup S1] [Module R S1] [AddCommGroup S2] [Module R S2]
      (g1 : ∀ U, x ∈ U → G U →ₗ[R] S1) (g2 : ∀ U, x ∈ U → G U →ₗ[R] S2),
      isStalk G rG S1 g1 → isStalk G rG S2 g2 →
      ∃! e : S1 ≃ₗ[R] S2, ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U),
        e (g1 U hU s) = g2 U hU s) ∧
    (∀ (F G H : TopologicalSpace.Opens X → Type (max u v))
      [∀ U, AddCommGroup (F U)] [∀ U, Module R (F U)]
      [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)]
      [∀ U, AddCommGroup (H U)] [∀ U, Module R (H U)]
      (rF : ∀ {U V}, V ≤ U → F U →ₗ[R] F V)
      (rG : ∀ {U V}, V ≤ U → G U →ₗ[R] G V)
      (rH : ∀ {U V}, V ≤ U → H U →ₗ[R] H V)
      (f : ∀ U, F U →ₗ[R] G U) (g : ∀ U, G U →ₗ[R] H U),
      (∀ {U V} (h : V ≤ U) s, rG h (f U s) = f V (rF h s)) →
      (∀ {U V} (h : V ≤ U) s, rH h (g U s) = g V (rG h s)) →
      (∀ U, x ∈ U → LinearMap.range (f U) = LinearMap.ker (g U)) →
      ∀ (SF SG SH : Type (max u v)) [AddCommGroup SF] [Module R SF] [AddCommGroup SG] [Module R SG]
        [AddCommGroup SH] [Module R SH]
        (gF : ∀ U, x ∈ U → F U →ₗ[R] SF) (gG : ∀ U, x ∈ U → G U →ₗ[R] SG)
        (gH : ∀ U, x ∈ U → H U →ₗ[R] SH),
      isStalk F rF SF gF → isStalk G rG SG gG → isStalk H rH SH gH →
      ∃ (fx : SF →ₗ[R] SG) (gx : SG →ₗ[R] SH),
        (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : F U), fx (gF U hU s) = gG U hU (f U s)) ∧
        (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), gx (gG U hU s) = gH U hU (g U s)) ∧
        LinearMap.range fx = LinearMap.ker gx) ∧
    (∀ (F : ℤ → TopologicalSpace.Opens X → Type (max u v))
      [∀ n U, AddCommGroup (F n U)] [∀ n U, Module R (F n U)]
      (rF : ∀ n {U V : TopologicalSpace.Opens X}, V ≤ U → F n U →ₗ[R] F n V)
      (d : ∀ n U, F n U →ₗ[R] F (n + 1) U),
      (∀ n {U V} (h : V ≤ U) s, rF (n + 1) h (d n U s) = d n V (rF n h s)) →
      (∀ n {U V W : TopologicalSpace.Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (s : F n U),
        rF n h1 (rF n h2 s) = rF n (h1.trans h2) s) →
      (∀ n U, (d (n + 1) U).comp (d n U) = 0) →
      ∀ (m : ℤ) (S0 S1 S2 : Type (max u v)) [AddCommGroup S0] [Module R S0]
        [AddCommGroup S1] [Module R S1] [AddCommGroup S2] [Module R S2]
        (g0 : ∀ U, x ∈ U → F m U →ₗ[R] S0)
        (g1 : ∀ U, x ∈ U → F (m + 1) U →ₗ[R] S1)
        (g2 : ∀ U, x ∈ U → F (m + 1 + 1) U →ₗ[R] S2),
      isStalk (F m) (rF m) S0 g0 →
      isStalk (F (m + 1)) (rF (m + 1)) S1 g1 →
      isStalk (F (m + 1 + 1)) (rF (m + 1 + 1)) S2 g2 →
      ∀ (d0 : S0 →ₗ[R] S1) (d1 : S1 →ₗ[R] S2),
      (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : F m U), d0 (g0 U hU s) = g1 U hU (d m U s)) →
      (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : F (m + 1) U),
        d1 (g1 U hU s) = g2 U hU (d (m + 1) U s)) →
      ∀ (SH : Type (max u v)) [AddCommGroup SH] [Module R SH]
        (gH : ∀ U, x ∈ U → (LinearMap.ker (d (m + 1) U) ⧸
          Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) →ₗ[R] SH)
        (rH : ∀ {U V : TopologicalSpace.Opens X} (h : V ≤ U),
          (LinearMap.ker (d (m + 1) U) ⧸
            Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) →ₗ[R]
          (LinearMap.ker (d (m + 1) V) ⧸
            Submodule.comap (LinearMap.ker (d (m + 1) V)).subtype (LinearMap.range (d m V)))),
      (∀ {U V} (h : V ≤ U) (z : LinearMap.ker (d (m + 1) U))
        (hzV : rF (m + 1) h z.1 ∈ LinearMap.ker (d (m + 1) V)),
        rH h (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨rF (m + 1) h z.1, hzV⟩) →
      isStalk (fun U => LinearMap.ker (d (m + 1) U) ⧸
        Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) rH SH gH →
      ∃ e : SH ≃ₗ[R] (LinearMap.ker d1 ⧸
          Submodule.comap (LinearMap.ker d1).subtype (LinearMap.range d0)),
        ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (z : LinearMap.ker (d (m + 1) U))
          (hzS : g1 U hU z.1 ∈ LinearMap.ker d1),
          e (gH U hU (Submodule.Quotient.mk z)) = Submodule.Quotient.mk ⟨g1 U hU z.1, hzS⟩) := by
  intro isStalk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ rG hid hcomp
    exact exists_stalk x G rG hid hcomp
  · intro G _ _ rG S1 S2 _ _ _ _ g1 g2 ⟨h1r, h1s, h1z⟩ ⟨h2r, h2s, h2z⟩
    obtain ⟨f, hf, _⟩ := stalk_lift x G rG S1 g1 h1r h1s h1z S2 g2 h2r
    obtain ⟨g, hg, _⟩ := stalk_lift x G rG S2 g2 h2r h2s h2z S1 g1 h1r
    have hgf : g.comp f = LinearMap.id := LinearMap.ext fun t => by
      obtain ⟨U, hU, s, rfl⟩ := h1s t; simp [hf, hg]
    have hfg : f.comp g = LinearMap.id := LinearMap.ext fun t => by
      obtain ⟨U, hU, s, rfl⟩ := h2s t; simp [hf, hg]
    refine ⟨LinearEquiv.ofLinearMap f g hfg hgf, hf, fun e' he' => ?_⟩
    apply LinearEquiv.ext; intro t
    obtain ⟨U, hU, s, rfl⟩ := h1s t
    exact (he' U hU s).trans (hf U hU s).symm
  · intro F G H _ _ _ _ _ _ rF rG rH f g hf_res hg_res hexact SF SG SH _ _ _ _ _ _ gF gG gH
      ⟨hFr, hFs, hFz⟩ ⟨hGr, hGs, hGz⟩ ⟨hHr, hHs, hHz⟩
    obtain ⟨fx, hfx, _⟩ := stalk_lift x F rF SF gF hFr hFs hFz SG
      (fun U hU => (gG U hU).comp (f U))
      (fun hV hVU s => by simp [← hf_res, hGr hV hVU])
    obtain ⟨gx, hgx, _⟩ := stalk_lift x G rG SG gG hGr hGs hGz SH
      (fun U hU => (gH U hU).comp (g U))
      (fun hV hVU s => by simp [← hg_res, hHr hV hVU])
    refine ⟨fx, gx, hfx, hgx, le_antisymm ?_ ?_⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨U, hU, s, rfl⟩ := hFs a
      rw [LinearMap.mem_ker, hfx, LinearMap.comp_apply, hgx, LinearMap.comp_apply]
      have h0 : g U (f U s) = 0 := LinearMap.mem_ker.mp (hexact U hU ▸ ⟨s, rfl⟩)
      rw [h0, map_zero]
    · intro b hb
      obtain ⟨U, hU, s, rfl⟩ := hGs b
      rw [LinearMap.mem_ker, hgx, LinearMap.comp_apply] at hb
      obtain ⟨V, hV, hVU, h0⟩ := (hHz U hU (g U s)).mp hb
      have hmem : rG hVU s ∈ LinearMap.ker (g V) := by
        rw [LinearMap.mem_ker, ← hg_res, h0]
      rw [← hexact V hV] at hmem
      obtain ⟨t, ht⟩ := hmem
      refine ⟨gF V hV t, ?_⟩
      rw [hfx, LinearMap.comp_apply, ht, hGr hV hVU]
  · intro F _ _ rF d hd_res hF_comp hd2 m S0 S1 S2 _ _ _ _ _ _ g0 g1 g2
      ⟨h0r, h0s, h0z⟩ ⟨h1r, h1s, h1z⟩ ⟨h2r, h2s, h2z⟩ d0 d1 hd0 hd1
      SH _ _ gH rH hrH ⟨hHr, hHs, hHz⟩
    let B_S := Submodule.comap (LinearMap.ker d1).subtype (LinearMap.range d0)
    let φU (U : TopologicalSpace.Opens X) (hU : x ∈ U) :
        (LinearMap.ker (d (m + 1) U) ⧸
          Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) →ₗ[R]
        (LinearMap.ker d1 ⧸ B_S) :=
      Submodule.liftQ _
        { toFun := fun z => Submodule.Quotient.mk ⟨g1 U hU z.1, by
            rw [LinearMap.mem_ker, hd1, LinearMap.mem_ker.mp z.2, map_zero]⟩
          map_add' := fun a b => by
            rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ a.1 b.1)
          map_smul' := fun r a => by
            rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (map_smul _ r a.1) }
        (by
          rintro z ⟨w, hw⟩
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk ⟨g1 U hU z.1, _⟩ = (0 : LinearMap.ker d1 ⧸ B_S)
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨g0 U hU w, by rw [hd0, hw]; rfl⟩)
    have hφ_comp : ∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U)
        (q : LinearMap.ker (d (m + 1) U) ⧸
          Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))),
        φU V hV (rH hVU q) = φU U (hVU hV) q := by
      intro U V hV hVU q
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      have hzV : rF (m + 1) hVU z.1 ∈ LinearMap.ker (d (m + 1) V) := by
        rw [LinearMap.mem_ker, ← hd_res, LinearMap.mem_ker.mp z.2, map_zero]
      rw [Submodule.mkQ_apply, hrH hVU z hzV]
      change (Submodule.Quotient.mk ⟨g1 V hV (rF (m + 1) hVU z.1), _⟩ : LinearMap.ker d1 ⧸ B_S) =
        Submodule.Quotient.mk ⟨g1 U (hVU hV) z.1, _⟩
      congr 1; exact Subtype.ext (h1r hV hVU z.1)
    obtain ⟨φ, hφ, _⟩ := stalk_lift x _ rH SH gH hHr hHs hHz _ φU hφ_comp
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨U, hU, q, rfl⟩ := hHs a
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [hφ] at ha
      change Submodule.Quotient.mk ⟨g1 U hU z.1, _⟩ = (0 : LinearMap.ker d1 ⧸ B_S) at ha
      rw [Submodule.Quotient.mk_eq_zero] at ha
      obtain ⟨b0, hb0⟩ := ha
      obtain ⟨V, hV, s0, rfl⟩ := h0s b0
      rw [hd0] at hb0
      change g1 V hV (d m V s0) = g1 U hU z.1 at hb0
      have hUV : x ∈ U ⊓ V := TopologicalSpace.Opens.mem_inf.mpr ⟨hU, hV⟩
      have hsub : g1 (U ⊓ V) hUV (rF (m + 1) inf_le_left z.1 - rF (m + 1) inf_le_right (d m V s0)) = 0 := by
        rw [map_sub, h1r hUV inf_le_left, h1r hUV inf_le_right, hb0, sub_self]
      obtain ⟨W, hW, hWUV, h0⟩ := (h1z _ _ _).mp hsub
      have hmem : rF (m + 1) (hWUV.trans inf_le_left) z.1 ∈ LinearMap.range (d m W) := by
        refine ⟨rF m (hWUV.trans inf_le_right) s0, ?_⟩
        have heq_sub : rF (m + 1) hWUV (rF (m + 1) inf_le_left z.1) =
            rF (m + 1) hWUV (rF (m + 1) inf_le_right (d m V s0)) :=
          sub_eq_zero.mp (by rwa [map_sub] at h0)
        rw [← hd_res, ← hF_comp (m + 1) hWUV inf_le_right (d m V s0), ← heq_sub, hF_comp]
      have hzW : rF (m + 1) (hWUV.trans inf_le_left) z.1 ∈ LinearMap.ker (d (m + 1) W) := by
        rw [LinearMap.mem_ker, ← hd_res, LinearMap.mem_ker.mp z.2, map_zero]
      have hrH0 : rH (hWUV.trans inf_le_left) (Submodule.Quotient.mk z) = 0 := by
        rw [hrH (hWUV.trans inf_le_left) z hzW, Submodule.Quotient.mk_eq_zero]
        exact hmem
      rw [Submodule.mkQ_apply]
      exact (hHz U hU (Submodule.Quotient.mk z)).mpr ⟨W, hW, hWUV.trans inf_le_left, hrH0⟩
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.mkQ_surjective B_S y
      obtain ⟨U, hU, s, rfl⟩ := h1s b
      rw [LinearMap.mem_ker, hd1] at hb
      obtain ⟨V, hV, hVU, h0⟩ := (h2z U hU (d (m + 1) U s)).mp hb
      have hzV : rF (m + 1) hVU s ∈ LinearMap.ker (d (m + 1) V) := by
        rw [LinearMap.mem_ker, ← hd_res, h0]
      refine ⟨gH V hV (Submodule.Quotient.mk ⟨rF (m + 1) hVU s, hzV⟩), ?_⟩
      rw [hφ]
      change (Submodule.Quotient.mk ⟨g1 V hV (rF (m + 1) hVU s), _⟩ : LinearMap.ker d1 ⧸ B_S) =
        Submodule.Quotient.mk ⟨g1 U hU s, _⟩
      congr 1; exact Subtype.ext (h1r hV hVU s)
    exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun U hU z hzS => by
      change φ (gH U hU (Submodule.Quotient.mk z)) = _
      rw [hφ]; rfl⟩

end OMA_mo_352191_proof

theorem OMA.solution : type_of% @OMA.S_mo_352191.main := by
  refine ⟨fun X _ x R _ => OMA_mo_352191_proof.main_proof X x R, ?_, ?_⟩
  · -- Part 2: right-exactness & non-left-exactness of (- ⊗_ℤ ZMod 2)
    intro mul2 q2
    have hrange : LinearMap.range mul2 = LinearMap.ker q2 := by
      ext z
      simp only [LinearMap.mem_range, LinearMap.mem_ker, mul2, q2, LinearMap.smul_apply,
        LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap,
        Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    have hinj : Function.Injective mul2 := fun a b hab => by
      change (2 : ℤ) * a = 2 * b at hab; omega
    have hsurj : Function.Surjective q2 := ZMod.intCast_surjective
    have hker : Subsingleton (LinearMap.ker mul2) :=
      ⟨fun a b => Subtype.ext (hinj (by rw [LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2]))⟩
    refine ⟨hrange, hinj, hsurj, hker, ?_, ?_⟩
    · let t : TensorProduct ℤ ℤ (ZMod 2) := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)
      have ht_ne : t ≠ 0 := by
        intro h0
        have := congrArg (TensorProduct.lid ℤ (ZMod 2)) h0
        simp [t] at this
      have ht_ker : t ∈ LinearMap.ker (mul2.rTensor (ZMod 2)) := by
        rw [LinearMap.mem_ker]
        change ((2 : ℤ) * 1) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
        rw [show (2 : ℤ) * 1 = (2 : ℤ) • (1 : ℤ) by ring, TensorProduct.smul_tmul,
          show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, TensorProduct.tmul_zero]
      exact ⟨⟨⟨t, ht_ker⟩, 0, fun h => ht_ne (congrArg Subtype.val h)⟩⟩
    · intro hinv
      let t : TensorProduct ℤ ℤ (ZMod 2) := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)
      have ht_ker : mul2.rTensor (ZMod 2) t = 0 := by
        change ((2 : ℤ) * 1) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
        rw [show (2 : ℤ) * 1 = (2 : ℤ) • (1 : ℤ) by ring, TensorProduct.smul_tmul,
          show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, TensorProduct.tmul_zero]
      have ht0 : t = 0 := hinv (ht_ker.trans (map_zero (mul2.rTensor (ZMod 2))).symm)
      have := congrArg (TensorProduct.lid ℤ (ZMod 2)) ht0
      simp [t] at this
  · -- Part 3: non-right-exactness of global sections on Fin 3 with opens {∅} ∪ {U | 2 ∈ U}
    intro open3 S
    refine ⟨?_, ?_, Or.inr (Set.mem_univ 2), ?_, ?_, ?_, ?_⟩
    · rintro U V (rfl | hU) (rfl | hV)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr ⟨hU, hV⟩
    · intro ι hι
      by_cases hne : ∃ U ∈ ι, U ≠ ∅
      · obtain ⟨U, hUι, hUne⟩ := hne
        exact Or.inr ⟨U, hUι, (hι U hUι).resolve_left hUne⟩
      · push Not at hne
        exact Or.inl (Set.sUnion_eq_empty.mpr hne)
    · rintro a
      refine ⟨Or.inr (Set.mem_singleton 2), fun U hU ha => ?_⟩
      rcases hU with rfl | h2
      · exact False.elim ha
      · exact Set.singleton_subset_iff.mpr h2
    · intro x hx s
      exact ⟨s ⟨x, Set.mem_univ x, hx⟩, rfl⟩
    · intro c hc
      exact hc 0 (by decide)
    · intro hsurj
      let s : S Set.univ := fun a => if a.1 = 0 then 1 else 0
      obtain ⟨c, hc⟩ := hsurj s
      have h0 := congrFun hc ⟨0, Set.mem_univ 0, by decide⟩
      have h1 := congrFun hc ⟨1, Set.mem_univ 1, by decide⟩
      simp [s] at h0 h1
      omega

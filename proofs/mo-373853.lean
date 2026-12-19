import OMAStatements.S_mo_373853
import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace W373853
open OMA.S_mo_373853

universe u

section helpers

lemma gh_one {G H : Type u} [Group G] [Group H] (f : GrpHom G H) : f.toFun 1 = 1 := by
  have h := f.map_mul 1 1
  rw [one_mul] at h
  calc f.toFun 1 = (f.toFun 1)⁻¹ * (f.toFun 1 * f.toFun 1) := by group
    _ = 1 := by rw [← h]; group

lemma gh_inv {G H : Type u} [Group G] [Group H] (f : GrpHom G H) (a : G) :
    f.toFun a⁻¹ = (f.toFun a)⁻¹ := by
  have h := f.map_mul a⁻¹ a
  rw [inv_mul_cancel, gh_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma linAut_ext {R : Type u} [CommRing R] {L : LieAlg R} {f g : LinAut L}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  have e1 : f1 = g1 := funext h
  subst e1
  have e2 : f2 = g2 := funext fun y => by
    calc f2 y = f2 (f1 (g2 y)) := by rw [g4]
      _ = g2 y := f3 _
  subst e2
  rfl

lemma lae_ext {R : Type u} [CommRing R] {L1 L2 : LieAlg R} {f g : LieAlgEquiv L1 L2}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := f
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  have e1 : f1 = g1 := funext h
  subst e1
  have e2 : f2 = g2 := funext fun y => by
    calc f2 y = f2 (f1 (g2 y)) := by rw [g4]
      _ = g2 y := f3 _
  subst e2
  rfl

lemma forget_inj {R : Type u} [CommRing R] (L : LieAlg R) {a b : LieAlgAut L}
    (h : (forgetBracketHom L).toFun a = (forgetBracketHom L).toFun b) : a = b :=
  lae_ext fun x => congrFun (congrArg LinAut.toFun h) x

lemma lae_inv_add {R : Type u} [CommRing R] {L1 L2 : LieAlg R} (f : LieAlgEquiv L1 L2)
    (x y : L2.Carrier) : f.invFun (L2.add x y) = L1.add (f.invFun x) (f.invFun y) := by
  have h := f.map_add (f.invFun x) (f.invFun y)
  rw [f.right_inv, f.right_inv] at h
  rw [← h, f.left_inv]

lemma lae_inv_smul {R : Type u} [CommRing R] {L1 L2 : LieAlg R} (f : LieAlgEquiv L1 L2)
    (r : R) (x : L2.Carrier) : f.invFun (L2.smul r x) = L1.smul r (f.invFun x) := by
  have h := f.map_smul r (f.invFun x)
  rw [f.right_inv] at h
  rw [← h, f.left_inv]

lemma lae_inv_bracket {R : Type u} [CommRing R] {L1 L2 : LieAlg R} (f : LieAlgEquiv L1 L2)
    (x y : L2.Carrier) : f.invFun (L2.bracket x y) = L1.bracket (f.invFun x) (f.invFun y) := by
  have h := f.map_bracket (f.invFun x) (f.invFun y)
  rw [f.right_inv, f.right_inv] at h
  rw [← h, f.left_inv]

lemma triv_map {G H : CosimpGrp} (f : CosimpGrpHom G H) {x : G.T1} (h : IsTrivialH1 G x) :
    IsTrivialH1 H (f.f1.toFun x) := by
  obtain ⟨α, rfl⟩ := h
  exact ⟨f.f0.toFun α, by
    simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1]⟩

lemma cocycle_act (G : CosimpGrp) (g : G.T1) (α : G.T0) (hg : IsCocycle G g) :
    IsCocycle G ((G.d0.toFun α)⁻¹ * g * G.d1.toFun α) := by
  unfold IsCocycle at *
  simp only [GrpHom.map_mul, gh_inv, G.d01_d0, G.d01_d1, G.d12_d1]
  rw [← hg]
  group

lemma d0A_apply {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (β : LieAlgAut L.g0)
    (v : L.g0.Carrier) : (L.d0A.toFun β).toFun (L.d0L v) = L.d0L (β.toFun v) := by
  have h := congrFun (congrArg LinAut.toFun (L.iota_d0 β)) (L.d0L v)
  rw [L.d0G_comm] at h
  exact h

lemma d1A_apply {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (β : LieAlgAut L.g0)
    (v : L.g0.Carrier) : (L.d1A.toFun β).toFun (L.d1L v) = L.d1L (β.toFun v) := by
  have h := congrFun (congrArg LinAut.toFun (L.iota_d1 β)) (L.d1L v)
  rw [L.d1G_comm] at h
  exact h

lemma mem_iff {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (c : LieAlgAut L.g1)
    (β : LieAlgAut L.g0) (hβ : c = (L.d0A.toFun β)⁻¹ * L.d1A.toFun β) (v : L.g0.Carrier) :
    L.d0L v = c.toFun (L.d1L v) ↔ L.d0L (β.toFun v) = L.d1L (β.toFun v) := by
  subst hβ
  show L.d0L v = (L.d0A.toFun β).invFun ((L.d1A.toFun β).toFun (L.d1L v)) ↔ _
  rw [d1A_apply, ← d0A_apply]
  constructor
  · intro h; rw [h, (L.d0A.toFun β).right_inv]
  · intro h; rw [← h, (L.d0A.toFun β).left_inv]

lemma choose_eL {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (v : L.g0.Carrier)
    (h : ∃ x, L.eL x = v) : L.eL (Classical.choose h) = v := Classical.choose_spec h

noncomputable def trivEquiv {RS : Type u} [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
    (Ad : CosimpGrpHom G L.autLie) (g : G.T1) (β : LieAlgAut L.g0)
    (hβ : Ad.f1.toFun g = (L.d0A.toFun β)⁻¹ * L.d1A.toFun β) :
    LieAlgEquiv L.gS (adjointGlobalLieAlg L G Ad g) where
  toFun x := ⟨β.invFun (L.eL x), (mem_iff L _ β hβ _).mpr (by
      rw [β.right_inv]; exact (L.eL_eq_iff _).mp ⟨x, rfl⟩)⟩
  invFun u := Classical.choose ((L.eL_eq_iff (β.toFun u.1)).mpr ((mem_iff L _ β hβ u.1).mp u.2))
  left_inv x := by
    apply L.eL_inj
    rw [choose_eL]
    exact β.right_inv _
  right_inv u := by
    apply Subtype.ext
    show β.invFun (L.eL (Classical.choose _)) = u.1
    rw [choose_eL, β.left_inv]
  map_add x y := Subtype.ext (by
    show β.invFun (L.eL (L.gS.add x y)) = L.g0.add (β.invFun (L.eL x)) (β.invFun (L.eL y))
    rw [L.eL_add, lae_inv_add])
  map_smul r x := Subtype.ext (by
    show β.invFun (L.eL (L.gS.smul r x)) = L.g0.smul (L.rE r) (β.invFun (L.eL x))
    rw [L.eL_smul, lae_inv_smul])
  map_bracket x y := Subtype.ext (by
    show β.invFun (L.eL (L.gS.bracket x y)) =
      L.g0.bracket (β.invFun (L.eL x)) (β.invFun (L.eL y))
    rw [L.eL_bracket, lae_inv_bracket])

end helpers

lemma part1 : ∀ (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
      (Ad : CosimpGrpHom G L.autLie) (g : G.T1),
      (IsTrivialH1 L.autLie (Ad.f1.toFun g) →
        Nonempty (LieAlgEquiv L.gS (adjointGlobalLieAlg L G Ad g))) ∧
      (Cohomologous L.autLie 1 (Ad.f1.toFun g) ↔ IsTrivialH1 L.autLie (Ad.f1.toFun g)) := by
  intro RS _ L G Ad g
  refine ⟨fun ⟨β, hβ⟩ => ⟨trivEquiv L G Ad g β hβ⟩, ?_⟩
  constructor
  · rintro ⟨α, h⟩; exact ⟨α, by rw [h, mul_one]⟩
  · rintro ⟨α, h⟩; exact ⟨α, by rw [h, mul_one]⟩

lemma part2 : ∀ (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (K G H : CosimpGrp)
      (i : CosimpGrpHom K G) (q : CosimpGrpHom G H)
      (j : CosimpGrpHom H L.autLie) (Ad : CosimpGrpHom G L.autLie)
      (_hFactor : ∀ x : G.T1, Ad.f1.toFun x = j.f1.toFun (q.f1.toFun x))
      (_hExact : ShortExactCosimp K G H i q)
      (g : G.T1) (_hg : IsCocycle G g),
      (IsTrivialH1 H (q.f1.toFun g) ↔
        ∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) ∧
      ((∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) →
        IsTrivialH1 L.autLie (Ad.f1.toFun g)) := by
  intro RS _ L K G H i q j Ad hFactor hE g hg
  have back : (∃ k : K.T1, IsCocycle K k ∧ Cohomologous G (i.f1.toFun k) g) →
      IsTrivialH1 H (q.f1.toFun g) := by
    rintro ⟨k, -, α, hα⟩
    refine ⟨q.f0.toFun α, ?_⟩
    have hk : q.f1.toFun (i.f1.toFun k) = 1 := (hE.exact1 _).mpr ⟨k, rfl⟩
    rw [hα]
    simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1, hk, mul_one]
  refine ⟨⟨?_, back⟩, fun hk => ?_⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨α, hα⟩ := hE.q0_surj β
    have h1 : q.f1.toFun (G.d0.toFun α * g * (G.d1.toFun α)⁻¹) = 1 := by
      simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1, hα, hβ]
      group
    obtain ⟨k, hk⟩ := (hE.exact1 _).mp h1
    refine ⟨k, ?_, α, ?_⟩
    · have hc : IsCocycle G (i.f1.toFun k) := by
        rw [hk]
        have := cocycle_act G g α⁻¹ hg
        simp only [gh_inv, inv_inv] at this
        exact this
      unfold IsCocycle at hc ⊢
      apply hE.i2_inj
      simp only [GrpHom.map_mul, CosimpGrpHom.comm_d01, CosimpGrpHom.comm_d12,
        CosimpGrpHom.comm_d02]
      exact hc
    · rw [hk]; group
  · obtain ⟨β, hβ⟩ := back hk
    refine ⟨j.f0.toFun β, ?_⟩
    rw [hFactor, hβ]
    simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1]

lemma part3 : ∀ (H A Q : CosimpGrp) (j : CosimpGrpHom H A) (pi : CosimpGrpHom A Q)
      (_hExact : ShortExactCosimp H A Q j pi)
      (h : H.T1),
      (IsTrivialH1 A (j.f1.toFun h) ↔ InConnectingImage H A Q j pi h) ∧
      ((∀ qS : Q.S0, ∃ aS : A.S0, pi.fS.toFun aS = qS) →
        (IsTrivialH1 A (j.f1.toFun h) ↔ IsTrivialH1 H h)) := by
  intro H A Q j pi hE h
  have hpi : ∀ a : A.T0, j.f1.toFun h = (A.d0.toFun a)⁻¹ * A.d1.toFun a →
      ∃ qS, Q.e.toFun qS = pi.f0.toFun a := by
    intro a ha
    apply (Q.e_eq_iff _).mpr
    have h1 : pi.f1.toFun (j.f1.toFun h) = 1 := (hE.exact1 _).mpr ⟨h, rfl⟩
    rw [ha] at h1
    simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1] at h1
    exact inv_mul_eq_one.mp h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨qS, hqS⟩ := hpi a ha
    exact ⟨qS, a, h, hqS.symm, ha, ⟨1, by rw [gh_one, gh_one, inv_one, one_mul, mul_one]⟩⟩
  · rintro ⟨qS, a, h0, hqa, hj, β, hβ⟩
    refine ⟨a * j.f0.toFun β, ?_⟩
    rw [hβ]
    simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1, hj]
    group
  · intro hsurj
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨qS, hqS⟩ := hpi a ha
      obtain ⟨aS, haS⟩ := hsurj qS
      have hker : pi.f0.toFun ((A.e.toFun aS)⁻¹ * a) = 1 := by
        simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_e, haS, hqS, inv_mul_cancel]
      obtain ⟨b, hb⟩ := (hE.exact0 _).mp hker
      have hAe : A.d0.toFun (A.e.toFun aS) = A.d1.toFun (A.e.toFun aS) :=
        (A.e_eq_iff _).mp ⟨aS, rfl⟩
      refine ⟨b, hE.i1_inj _ _ ?_⟩
      rw [ha]
      simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1, hb, hAe]
      group
    · rintro ⟨b, hb⟩
      exact ⟨j.f0.toFun b, by
        rw [hb]; simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1]⟩

lemma part4 : ∀ (RS : Type u) [CommRing RS] (L : CosimpLieAlg RS) (G : CosimpGrp)
      (Ad : CosimpGrpHom G L.autLie) (g : G.T1),
      (IsTrivialH1 L.autLie (Ad.f1.toFun g) →
        IsTrivialH1 L.gl (L.iota.f1.toFun (Ad.f1.toFun g))) ∧
      (∀ (φ : LinAut L.g0),
        L.iota.f1.toFun (Ad.f1.toFun g) = (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ →
        (IsTrivialH1 L.autLie (Ad.f1.toFun g) ↔
          ∃ ψ : LinAut L.gS,
            ∀ u v : L.g0.Carrier,
              (L.eG.toFun ψ * φ).toFun (L.g0.bracket u v) =
                L.g0.bracket ((L.eG.toFun ψ * φ).toFun u) ((L.eG.toFun ψ * φ).toFun v))) := by
  intro RS _ L G Ad g
  refine ⟨fun h => triv_map L.iota h, fun φ hφ => ⟨?_, ?_⟩⟩
  · rintro ⟨β, hβ⟩
    have E : (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ =
        (L.d0G.toFun (L.iota.f0.toFun β))⁻¹ * L.d1G.toFun (L.iota.f0.toFun β) := by
      rw [← hφ, hβ]
      simp only [GrpHom.map_mul, gh_inv, CosimpGrpHom.comm_d0, CosimpGrpHom.comm_d1]
      rfl
    set β' : LinAut L.g0 := L.iota.f0.toFun β with hβ'
    have heq : L.d0G.toFun (β' * φ⁻¹) = L.d1G.toFun (β' * φ⁻¹) := by
      simp only [GrpHom.map_mul, gh_inv]
      calc L.d0G.toFun β' * (L.d0G.toFun φ)⁻¹
          = L.d0G.toFun β' * ((L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ) * (L.d1G.toFun φ)⁻¹ := by group
        _ = L.d0G.toFun β' * ((L.d0G.toFun β')⁻¹ * L.d1G.toFun β') * (L.d1G.toFun φ)⁻¹ := by
          rw [E]
        _ = L.d1G.toFun β' * (L.d1G.toFun φ)⁻¹ := by group
    obtain ⟨ψ, hψ⟩ := (L.eG_eq_iff _).mpr heq
    refine ⟨ψ, fun u v => ?_⟩
    have hγ : L.eG.toFun ψ * φ = β' := by rw [hψ]; group
    rw [hγ]
    exact β.map_bracket u v
  · rintro ⟨ψ, hψ⟩
    let γ : LinAut L.g0 := L.eG.toFun ψ * φ
    let β : LieAlgAut L.g0 :=
      { toFun := γ.toFun, invFun := γ.invFun, left_inv := γ.left_inv, right_inv := γ.right_inv,
        map_add := γ.map_add, map_smul := γ.map_smul, map_bracket := hψ }
    refine ⟨β, forget_inj L.g1 ?_⟩
    have hfb : L.iota.f0.toFun β = γ := rfl
    have hE : L.d0G.toFun (L.eG.toFun ψ) = L.d1G.toFun (L.eG.toFun ψ) :=
      (L.eG_eq_iff _).mp ⟨ψ, rfl⟩
    have h2 : L.iota.f1.toFun ((L.autLie.d0.toFun β)⁻¹ * L.autLie.d1.toFun β) =
        (L.gl.d0.toFun γ)⁻¹ * L.gl.d1.toFun γ := by
      rw [← hfb]
      simp only [GrpHom.map_mul, gh_inv]
      exact congrArg₂ (· * ·) (congrArg (·⁻¹) (L.iota.comm_d0 β)) (L.iota.comm_d1 β)
    show L.iota.f1.toFun (Ad.f1.toFun g) =
      L.iota.f1.toFun ((L.autLie.d0.toFun β)⁻¹ * L.autLie.d1.toFun β)
    rw [hφ, h2]
    show (L.d0G.toFun φ)⁻¹ * L.d1G.toFun φ =
      (L.d0G.toFun (L.eG.toFun ψ * φ))⁻¹ * L.d1G.toFun (L.eG.toFun ψ * φ)
    rw [L.d0G.map_mul, L.d1G.map_mul, hE]
    group


section witness

variable {k : Type u} [Field k]

abbrev KK (k : Type u) [Field k] : Type u := QuadraticAlgebra k (-1) 0

abbrev S3 (R : Type u) [CommRing R] : Type u := (sl2LieAlg R).Carrier

def cj (z : KK k) : KK k := ⟨z.re, -z.im⟩
def rEk (r : k) : KK k := ⟨r, 0⟩
def Ik (k : Type u) [Field k] : KK k := ⟨0, 1⟩
def conj3 (v : S3 (KK k)) : S3 (KK k) := (cj v.1, cj v.2.1, cj v.2.2)
def re3 (v : S3 (KK k)) : S3 k := (v.1.re, v.2.1.re, v.2.2.re)
def im3 (v : S3 (KK k)) : S3 k := (v.1.im, v.2.1.im, v.2.2.im)
def mk3 (x y : S3 k) : S3 (KK k) := (⟨x.1, y.1⟩, ⟨x.2.1, y.2.1⟩, ⟨x.2.2, y.2.2⟩)
def eL3 (x : S3 k) : S3 (KK k) := (rEk x.1, rEk x.2.1, rEk x.2.2)
def combo (a : k) (x : S3 k) (b : k) (y : S3 k) : S3 k :=
  (a * x.1 + b * y.1, a * x.2.1 + b * y.2.1, a * x.2.2 + b * y.2.2)

lemma sl2K_ext {v w : S3 (KK k)} (h1 : v.1.re = w.1.re) (h2 : v.1.im = w.1.im)
    (h3 : v.2.1.re = w.2.1.re) (h4 : v.2.1.im = w.2.1.im) (h5 : v.2.2.re = w.2.2.re)
    (h6 : v.2.2.im = w.2.2.im) : v = w :=
  Prod.ext (QuadraticAlgebra.ext h1 h2)
    (Prod.ext (QuadraticAlgebra.ext h3 h4) (QuadraticAlgebra.ext h5 h6))

lemma sl2_ext {x y : S3 k} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) :
    x = y :=
  Prod.ext h1 (Prod.ext h2 h3)

lemma cj_cj (z : KK k) : cj (cj z) = z := by
  apply QuadraticAlgebra.ext <;> simp [cj]

lemma conj3_conj3 (v : S3 (KK k)) : conj3 (conj3 v) = v := by
  apply sl2K_ext <;> simp [conj3, cj]

lemma conj3_add (v w : S3 (KK k)) :
    conj3 ((sl2LieAlg (KK k)).add v w) = (sl2LieAlg (KK k)).add (conj3 v) (conj3 w) := by
  apply sl2K_ext <;> simp [conj3, cj, sl2LieAlg] <;> ring

lemma conj3_smul (r : KK k) (v : S3 (KK k)) :
    conj3 ((sl2LieAlg (KK k)).smul r v) = (sl2LieAlg (KK k)).smul (cj r) (conj3 v) := by
  apply sl2K_ext <;> simp [conj3, cj, sl2LieAlg] <;> ring

lemma conj3_bracket (v w : S3 (KK k)) :
    conj3 ((sl2LieAlg (KK k)).bracket v w) =
      (sl2LieAlg (KK k)).bracket (conj3 v) (conj3 w) := by
  apply sl2K_ext <;> simp [conj3, cj, sl2LieAlg] <;> ring

lemma conj3_neg (v : S3 (KK k)) :
    conj3 ((sl2LieAlg (KK k)).neg v) = (sl2LieAlg (KK k)).neg (conj3 v) := by
  apply sl2K_ext <;> simp [conj3, cj, sl2LieAlg]

lemma conj3_zero : conj3 ((sl2LieAlg (KK k)).zero) = (sl2LieAlg (KK k)).zero := by
  apply sl2K_ext <;> simp [conj3, cj, sl2LieAlg]

lemma conj3_eL3 (x : S3 k) : conj3 (eL3 x) = eL3 x := by
  apply sl2K_ext <;> simp [conj3, cj, eL3, rEk]

lemma lin2 (f : S3 k → S3 k)
    (hadd : ∀ x y, f ((sl2LieAlg k).add x y) = (sl2LieAlg k).add (f x) (f y))
    (hsmul : ∀ r x, f ((sl2LieAlg k).smul r x) = (sl2LieAlg k).smul r (f x))
    (a b : k) (x y : S3 k) : f (combo a x b y) = combo a (f x) b (f y) := by
  have h := hadd ((sl2LieAlg k).smul a x) ((sl2LieAlg k).smul b y)
  rw [hsmul, hsmul] at h
  exact h

lemma lin_neg (f : S3 k → S3 k)
    (hadd : ∀ x y, f ((sl2LieAlg k).add x y) = (sl2LieAlg k).add (f x) (f y))
    (hsmul : ∀ r x, f ((sl2LieAlg k).smul r x) = (sl2LieAlg k).smul r (f x))
    (x : S3 k) : f ((sl2LieAlg k).neg x) = (sl2LieAlg k).neg (f x) := by
  have e : ∀ z : S3 k, (sl2LieAlg k).neg z = combo (-1) z 0 z := by
    intro z; apply sl2_ext <;> simp [combo, sl2LieAlg]
  rw [e, lin2 f hadd hsmul, e]

lemma re3_add (v w : S3 (KK k)) :
    re3 ((sl2LieAlg (KK k)).add v w) = (sl2LieAlg k).add (re3 v) (re3 w) := by
  apply sl2_ext <;> simp [re3, sl2LieAlg]

lemma im3_add (v w : S3 (KK k)) :
    im3 ((sl2LieAlg (KK k)).add v w) = (sl2LieAlg k).add (im3 v) (im3 w) := by
  apply sl2_ext <;> simp [im3, sl2LieAlg]

lemma re3_smul (r : KK k) (v : S3 (KK k)) :
    re3 ((sl2LieAlg (KK k)).smul r v) = combo r.re (re3 v) (-r.im) (im3 v) := by
  apply sl2_ext <;> simp [re3, im3, combo, sl2LieAlg] <;> ring

lemma im3_smul (r : KK k) (v : S3 (KK k)) :
    im3 ((sl2LieAlg (KK k)).smul r v) = combo r.re (im3 v) r.im (re3 v) := by
  apply sl2_ext <;> simp [re3, im3, combo, sl2LieAlg] <;> ring

lemma re3_bracket (v w : S3 (KK k)) :
    re3 ((sl2LieAlg (KK k)).bracket v w) =
      combo 1 ((sl2LieAlg k).bracket (re3 v) (re3 w)) (-1)
        ((sl2LieAlg k).bracket (im3 v) (im3 w)) := by
  apply sl2_ext <;> simp [re3, im3, combo, sl2LieAlg] <;> ring

lemma im3_bracket (v w : S3 (KK k)) :
    im3 ((sl2LieAlg (KK k)).bracket v w) =
      combo 1 ((sl2LieAlg k).bracket (re3 v) (im3 w)) 1
        ((sl2LieAlg k).bracket (im3 v) (re3 w)) := by
  apply sl2_ext <;> simp [re3, im3, combo, sl2LieAlg] <;> ring

lemma mk3_add (a b c d : S3 k) :
    mk3 ((sl2LieAlg k).add a b) ((sl2LieAlg k).add c d) =
      (sl2LieAlg (KK k)).add (mk3 a c) (mk3 b d) := by
  apply sl2K_ext <;> simp [mk3, sl2LieAlg]

lemma mk3_smul (r : KK k) (A B : S3 k) :
    mk3 (combo r.re A (-r.im) B) (combo r.re B r.im A) = (sl2LieAlg (KK k)).smul r (mk3 A B) := by
  apply sl2K_ext <;> simp [mk3, combo, sl2LieAlg] <;> ring

lemma mk3_bracket (A B C D : S3 k) :
    mk3 (combo 1 ((sl2LieAlg k).bracket A C) (-1) ((sl2LieAlg k).bracket B D))
      (combo 1 ((sl2LieAlg k).bracket A D) 1 ((sl2LieAlg k).bracket B C)) =
      (sl2LieAlg (KK k)).bracket (mk3 A B) (mk3 C D) := by
  apply sl2K_ext <;> simp [mk3, combo, sl2LieAlg] <;> ring

lemma re3_mk3 (x y : S3 k) : re3 (mk3 x y) = x := rfl
lemma im3_mk3 (x y : S3 k) : im3 (mk3 x y) = y := rfl
lemma mk3_re3_im3 (v : S3 (KK k)) : mk3 (re3 v) (im3 v) = v := rfl
lemma re3_conj3 (v : S3 (KK k)) : re3 (conj3 v) = re3 v := rfl
lemma im3_conj3 (v : S3 (KK k)) : im3 (conj3 v) = (sl2LieAlg k).neg (im3 v) := rfl

lemma conj3_mk3_neg (A B : S3 k) : conj3 (mk3 A ((sl2LieAlg k).neg B)) = mk3 A B := by
  apply sl2K_ext <;> simp [conj3, cj, mk3, sl2LieAlg]

lemma eL3_add (x y : S3 k) :
    eL3 ((sl2LieAlg k).add x y) = (sl2LieAlg (KK k)).add (eL3 x) (eL3 y) := by
  apply sl2K_ext <;> simp [eL3, rEk, sl2LieAlg]

lemma eL3_smul (r : k) (x : S3 k) :
    eL3 ((sl2LieAlg k).smul r x) = (sl2LieAlg (KK k)).smul (rEk r) (eL3 x) := by
  apply sl2K_ext <;> simp [eL3, rEk, sl2LieAlg]

lemma eL3_bracket (x y : S3 k) :
    eL3 ((sl2LieAlg k).bracket x y) = (sl2LieAlg (KK k)).bracket (eL3 x) (eL3 y) := by
  apply sl2K_ext <;> simp [eL3, rEk, sl2LieAlg]

lemma re3_smul_rE (r : k) (v : S3 (KK k)) :
    re3 ((sl2LieAlg (KK k)).smul (rEk r) v) = (sl2LieAlg k).smul r (re3 v) := by
  apply sl2_ext <;> simp [re3, rEk, sl2LieAlg]

lemma eL3_re3_of_fixed (h2 : (2 : k) ≠ 0) (w : S3 (KK k)) (hw : conj3 w = w) :
    eL3 (re3 w) = w := by
  have e1 := congrArg (fun v : S3 (KK k) => v.1.im) hw
  have e2 := congrArg (fun v : S3 (KK k) => v.2.1.im) hw
  have e3 := congrArg (fun v : S3 (KK k) => v.2.2.im) hw
  simp only [conj3, cj] at e1 e2 e3
  have z : ∀ t : k, -t = t → 0 = t := fun t ht => by
    have : (2 : k) * t = 0 := by linear_combination (-1 : k) * ht
    exact ((mul_eq_zero.mp this).resolve_left h2).symm
  apply sl2K_ext <;> simp [eL3, re3, rEk]
  · exact z _ e1
  · exact z _ e2
  · exact z _ e3

lemma decomp_mk3 (X Y : S3 k) :
    mk3 X Y = (sl2LieAlg (KK k)).add (eL3 X) ((sl2LieAlg (KK k)).smul (Ik k) (eL3 Y)) := by
  apply sl2K_ext <;> simp [mk3, eL3, rEk, Ik, sl2LieAlg]

def bcFun (f : S3 k → S3 k) (v : S3 (KK k)) : S3 (KK k) := mk3 (f (re3 v)) (f (im3 v))

def bcLin (ψ : LinAut (sl2LieAlg k)) : LinAut (sl2LieAlg (KK k)) where
  toFun := bcFun ψ.toFun
  invFun := bcFun ψ.invFun
  left_inv v := by
    simp only [bcFun, re3_mk3, im3_mk3]
    rw [ψ.left_inv, ψ.left_inv]; rfl
  right_inv v := by
    simp only [bcFun, re3_mk3, im3_mk3]
    rw [ψ.right_inv, ψ.right_inv]; rfl
  map_add v w := by
    simp only [bcFun]
    rw [re3_add, im3_add, ψ.map_add, ψ.map_add, mk3_add]
  map_smul r v := by
    simp only [bcFun]
    rw [re3_smul, im3_smul, lin2 ψ.toFun ψ.map_add ψ.map_smul,
      lin2 ψ.toFun ψ.map_add ψ.map_smul, mk3_smul]

def bcLie (ψ : LieAlgAut (sl2LieAlg k)) : LieAlgAut (sl2LieAlg (KK k)) where
  toFun := bcFun ψ.toFun
  invFun := bcFun ψ.invFun
  left_inv := (bcLin ((forgetBracketHom _).toFun ψ)).left_inv
  right_inv := (bcLin ((forgetBracketHom _).toFun ψ)).right_inv
  map_add := (bcLin ((forgetBracketHom _).toFun ψ)).map_add
  map_smul := (bcLin ((forgetBracketHom _).toFun ψ)).map_smul
  map_bracket v w := by
    simp only [bcFun]
    rw [re3_bracket, im3_bracket, lin2 ψ.toFun ψ.map_add ψ.map_smul,
      lin2 ψ.toFun ψ.map_add ψ.map_smul, ψ.map_bracket, ψ.map_bracket, ψ.map_bracket,
      ψ.map_bracket, mk3_bracket]

def conjLin (a : LinAut (sl2LieAlg (KK k))) : LinAut (sl2LieAlg (KK k)) where
  toFun v := conj3 (a.toFun (conj3 v))
  invFun v := conj3 (a.invFun (conj3 v))
  left_inv v := by simp only [conj3_conj3, a.left_inv]
  right_inv v := by simp only [conj3_conj3, a.right_inv]
  map_add v w := by rw [conj3_add, a.map_add, conj3_add]
  map_smul r v := by rw [conj3_smul, a.map_smul, conj3_smul, cj_cj]

def conjLie (a : LieAlgAut (sl2LieAlg (KK k))) : LieAlgAut (sl2LieAlg (KK k)) where
  toFun v := conj3 (a.toFun (conj3 v))
  invFun v := conj3 (a.invFun (conj3 v))
  left_inv v := by simp only [conj3_conj3, a.left_inv]
  right_inv v := by simp only [conj3_conj3, a.right_inv]
  map_add v w := by rw [conj3_add, a.map_add, conj3_add]
  map_smul r v := by rw [conj3_smul, a.map_smul, conj3_smul, cj_cj]
  map_bracket v w := by rw [conj3_bracket, a.map_bracket, conj3_bracket]

def idHom (G : Type u) [Group G] : GrpHom G G := ⟨fun x => x, fun _ _ => rfl⟩
def trivHom (G H : Type u) [Group G] [Group H] : GrpHom G H :=
  ⟨fun _ => 1, fun _ _ => (mul_one 1).symm⟩

def conjLinHom (k : Type u) [Field k] :
    GrpHom (LinAut (sl2LieAlg (KK k))) (LinAut (sl2LieAlg (KK k))) :=
  ⟨conjLin, fun a b => linAut_ext fun v => by
    show conj3 (a.toFun (b.toFun (conj3 v))) =
      conj3 (a.toFun (conj3 (conj3 (b.toFun (conj3 v)))))
    rw [conj3_conj3]⟩

def conjLieHom (k : Type u) [Field k] :
    GrpHom (LieAlgAut (sl2LieAlg (KK k))) (LieAlgAut (sl2LieAlg (KK k))) :=
  ⟨conjLie, fun a b => lae_ext fun v => by
    show conj3 (a.toFun (b.toFun (conj3 v))) =
      conj3 (a.toFun (conj3 (conj3 (b.toFun (conj3 v)))))
    rw [conj3_conj3]⟩

def eGhom (k : Type u) [Field k] : GrpHom (LinAut (sl2LieAlg k)) (LinAut (sl2LieAlg (KK k))) :=
  ⟨bcLin, fun _ _ => linAut_ext fun _ => rfl⟩

def eAhom (k : Type u) [Field k] :
    GrpHom (LieAlgAut (sl2LieAlg k)) (LieAlgAut (sl2LieAlg (KK k))) :=
  ⟨bcLie, fun _ _ => lae_ext fun _ => rfl⟩

lemma fixed_of (a : LinAut (sl2LieAlg (KK k)))
    (ha : ∀ v, a.toFun (conj3 v) = conj3 (a.toFun v)) (x : S3 k) :
    conj3 (a.toFun (eL3 x)) = a.toFun (eL3 x) := by
  rw [← ha, conj3_eL3]

lemma fixed_of' (a : LinAut (sl2LieAlg (KK k)))
    (ha : ∀ v, a.invFun (conj3 v) = conj3 (a.invFun v)) (x : S3 k) :
    conj3 (a.invFun (eL3 x)) = a.invFun (eL3 x) := by
  rw [← ha, conj3_eL3]

def desc (h2 : (2 : k) ≠ 0) (a : LinAut (sl2LieAlg (KK k)))
    (ha : ∀ v, a.toFun (conj3 v) = conj3 (a.toFun v))
    (ha' : ∀ v, a.invFun (conj3 v) = conj3 (a.invFun v)) : LinAut (sl2LieAlg k) where
  toFun x := re3 (a.toFun (eL3 x))
  invFun x := re3 (a.invFun (eL3 x))
  left_inv x := by
    show re3 (a.invFun (eL3 (re3 (a.toFun (eL3 x))))) = x
    rw [eL3_re3_of_fixed h2 _ (fixed_of a ha x), a.left_inv]; rfl
  right_inv x := by
    show re3 (a.toFun (eL3 (re3 (a.invFun (eL3 x))))) = x
    rw [eL3_re3_of_fixed h2 _ (fixed_of' a ha' x), a.right_inv]; rfl
  map_add x y := by
    show re3 (a.toFun (eL3 ((sl2LieAlg k).add x y))) =
      (sl2LieAlg k).add (re3 (a.toFun (eL3 x))) (re3 (a.toFun (eL3 y)))
    rw [eL3_add, a.map_add, re3_add]
  map_smul r x := by
    show re3 (a.toFun (eL3 ((sl2LieAlg k).smul r x))) =
      (sl2LieAlg k).smul r (re3 (a.toFun (eL3 x)))
    rw [eL3_smul, a.map_smul, re3_smul_rE]

lemma bc_desc (h2 : (2 : k) ≠ 0) (a : LinAut (sl2LieAlg (KK k)))
    (ha : ∀ v, a.toFun (conj3 v) = conj3 (a.toFun v))
    (ha' : ∀ v, a.invFun (conj3 v) = conj3 (a.invFun v)) :
    bcLin (desc h2 a ha ha') = a := by
  apply linAut_ext
  intro v
  show mk3 (re3 (a.toFun (eL3 (re3 v)))) (re3 (a.toFun (eL3 (im3 v)))) = a.toFun v
  have hX : a.toFun (eL3 (re3 v)) = eL3 (re3 (a.toFun (eL3 (re3 v)))) :=
    (eL3_re3_of_fixed h2 _ (fixed_of a ha _)).symm
  have hY : a.toFun (eL3 (im3 v)) = eL3 (re3 (a.toFun (eL3 (im3 v)))) :=
    (eL3_re3_of_fixed h2 _ (fixed_of a ha _)).symm
  calc mk3 (re3 (a.toFun (eL3 (re3 v)))) (re3 (a.toFun (eL3 (im3 v))))
      = (sl2LieAlg (KK k)).add (eL3 (re3 (a.toFun (eL3 (re3 v)))))
          ((sl2LieAlg (KK k)).smul (Ik k) (eL3 (re3 (a.toFun (eL3 (im3 v)))))) :=
        decomp_mk3 _ _
    _ = (sl2LieAlg (KK k)).add (a.toFun (eL3 (re3 v)))
          ((sl2LieAlg (KK k)).smul (Ik k) (a.toFun (eL3 (im3 v)))) := by rw [← hX, ← hY]
    _ = a.toFun ((sl2LieAlg (KK k)).add (eL3 (re3 v))
          ((sl2LieAlg (KK k)).smul (Ik k) (eL3 (im3 v)))) := by rw [a.map_add, a.map_smul]
    _ = a.toFun v := by rw [← decomp_mk3, mk3_re3_im3]


lemma eL3_inj (x y : S3 k) (h : eL3 x = eL3 y) : x = y := congrArg re3 h

lemma eL3_eq_iff (h2 : (2 : k) ≠ 0) (v : S3 (KK k)) : (∃ x, eL3 x = v) ↔ v = conj3 v := by
  constructor
  · rintro ⟨x, rfl⟩; exact (conj3_eL3 x).symm
  · intro h; exact ⟨re3 v, eL3_re3_of_fixed h2 v h.symm⟩

lemma bcLin_inj (x y : LinAut (sl2LieAlg k)) (h : bcLin x = bcLin y) : x = y := by
  apply linAut_ext
  intro z
  exact congrArg (fun a : LinAut (sl2LieAlg (KK k)) => re3 (a.toFun (eL3 z))) h

lemma bcLie_inj (x y : LieAlgAut (sl2LieAlg k)) (h : bcLie x = bcLie y) : x = y := by
  apply lae_ext
  intro z
  exact congrArg (fun a : LieAlgAut (sl2LieAlg (KK k)) => re3 (a.toFun (eL3 z))) h

lemma bcLin_conj (x : LinAut (sl2LieAlg k)) : bcLin x = conjLin (bcLin x) := by
  apply linAut_ext
  intro v
  show mk3 (x.toFun (re3 v)) (x.toFun (im3 v)) =
    conj3 (mk3 (x.toFun (re3 (conj3 v))) (x.toFun (im3 (conj3 v))))
  rw [re3_conj3, im3_conj3, lin_neg x.toFun x.map_add x.map_smul, conj3_mk3_neg]

lemma comm_of (a : LinAut (sl2LieAlg (KK k))) (h : a = conjLin a) :
    (∀ v, a.toFun (conj3 v) = conj3 (a.toFun v)) ∧
      (∀ v, a.invFun (conj3 v) = conj3 (a.invFun v)) := by
  constructor
  · intro v
    have e := congrFun (congrArg LinAut.toFun h) (conj3 v)
    rw [e]
    show conj3 (a.toFun (conj3 (conj3 v))) = _
    rw [conj3_conj3]
  · intro v
    have e := congrFun (congrArg LinAut.invFun h) (conj3 v)
    rw [e]
    show conj3 (a.invFun (conj3 (conj3 v))) = _
    rw [conj3_conj3]

lemma eG_eq_iff' (h2 : (2 : k) ≠ 0) (a : LinAut (sl2LieAlg (KK k))) :
    (∃ x, bcLin x = a) ↔ a = conjLin a := by
  constructor
  · rintro ⟨x, rfl⟩; exact bcLin_conj x
  · intro h
    obtain ⟨ha, ha'⟩ := comm_of a h
    exact ⟨desc h2 a ha ha', bc_desc h2 a ha ha'⟩

def descLie (h2 : (2 : k) ≠ 0) (a : LieAlgAut (sl2LieAlg (KK k)))
    (ha : ∀ v, a.toFun (conj3 v) = conj3 (a.toFun v))
    (ha' : ∀ v, a.invFun (conj3 v) = conj3 (a.invFun v)) : LieAlgAut (sl2LieAlg k) where
  toFun x := re3 (a.toFun (eL3 x))
  invFun x := re3 (a.invFun (eL3 x))
  left_inv := (desc h2 ((forgetBracketHom _).toFun a) ha ha').left_inv
  right_inv := (desc h2 ((forgetBracketHom _).toFun a) ha ha').right_inv
  map_add := (desc h2 ((forgetBracketHom _).toFun a) ha ha').map_add
  map_smul := (desc h2 ((forgetBracketHom _).toFun a) ha ha').map_smul
  map_bracket x y := by
    have hX : ∀ z, a.toFun (eL3 z) = eL3 (re3 (a.toFun (eL3 z))) := fun z =>
      (eL3_re3_of_fixed h2 _ (fixed_of ((forgetBracketHom _).toFun a) ha z)).symm
    calc re3 (a.toFun (eL3 ((sl2LieAlg k).bracket x y)))
        = re3 ((sl2LieAlg (KK k)).bracket (a.toFun (eL3 x)) (a.toFun (eL3 y))) := by
          rw [eL3_bracket, a.map_bracket]
      _ = re3 ((sl2LieAlg (KK k)).bracket (eL3 (re3 (a.toFun (eL3 x))))
            (eL3 (re3 (a.toFun (eL3 y))))) := by rw [← hX x, ← hX y]
      _ = (sl2LieAlg k).bracket (re3 (a.toFun (eL3 x))) (re3 (a.toFun (eL3 y))) := by
          rw [← eL3_bracket]; rfl

lemma eA_eq_iff' (h2 : (2 : k) ≠ 0) (a : LieAlgAut (sl2LieAlg (KK k))) :
    (∃ x, bcLie x = a) ↔ a = conjLie a := by
  constructor
  · rintro ⟨x, rfl⟩
    apply forget_inj
    exact bcLin_conj ((forgetBracketHom _).toFun x)
  · intro h
    have hfa : (forgetBracketHom _).toFun a = conjLin ((forgetBracketHom _).toFun a) :=
      congrArg (forgetBracketHom _).toFun h
    obtain ⟨ha, ha'⟩ := comm_of _ hfa
    refine ⟨descLie h2 a ha ha', forget_inj _ ?_⟩
    exact bc_desc h2 ((forgetBracketHom _).toFun a) ha ha'

noncomputable def theL (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) : CosimpLieAlg k where
  RT := KK k
  RT1 := KK k
  RT2 := KK k
  instRT := inferInstance
  instRT1 := inferInstance
  instRT2 := inferInstance
  rE := rEk
  rD0 := fun r => r
  rD1 := cj
  rE_one := by apply QuadraticAlgebra.ext <;> simp [rEk, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rE_add := fun a b => by apply QuadraticAlgebra.ext <;> simp [rEk]
  rE_mul := fun a b => by apply QuadraticAlgebra.ext <;> simp [rEk]
  rD0_rE := fun a => by apply QuadraticAlgebra.ext <;> simp [rEk, cj]
  gS := sl2LieAlg k
  g0 := sl2LieAlg (KK k)
  g1 := sl2LieAlg (KK k)
  g2 := sl2LieAlg (KK k)
  eL := eL3
  d0L := fun v => v
  d1L := conj3
  eL_add := eL3_add
  eL_smul := eL3_smul
  eL_bracket := eL3_bracket
  d0L_zero := rfl
  d1L_zero := conj3_zero
  d0L_add := fun _ _ => rfl
  d1L_add := conj3_add
  d0L_neg := fun _ => rfl
  d1L_neg := conj3_neg
  d0L_smul := fun _ _ => rfl
  d1L_smul := conj3_smul
  d0L_bracket := fun _ _ => rfl
  d1L_bracket := conj3_bracket
  eL_inj := eL3_inj
  eL_eq_iff := eL3_eq_iff h2
  eA := eAhom k
  d0A := idHom _
  d1A := conjLieHom k
  d01A := trivHom _ _
  d12A := trivHom _ _
  d02A := trivHom _ _
  eA_inj := bcLie_inj
  eA_eq_iff := eA_eq_iff' h2
  d01A_d0A := fun _ => rfl
  d01A_d1A := fun _ => rfl
  d12A_d1A := fun _ => rfl
  eG := eGhom k
  d0G := idHom _
  d1G := conjLinHom k
  d01G := trivHom _ _
  d12G := trivHom _ _
  d02G := trivHom _ _
  eG_inj := bcLin_inj
  eG_eq_iff := eG_eq_iff' h2
  d01G_d0G := fun _ => rfl
  d01G_d1G := fun _ => rfl
  d12G_d1G := fun _ => rfl
  iota_e := fun _ => rfl
  iota_d0 := fun _ => rfl
  iota_d1 := fun _ => rfl
  iota_d01 := fun _ => rfl
  iota_d12 := fun _ => rfl
  iota_d02 := fun _ => rfl
  d0G_comm := fun _ _ => rfl
  d1G_comm := fun φ v => by
    show conj3 (φ.toFun (conj3 (conj3 v))) = conj3 (φ.toFun v)
    rw [conj3_conj3]

def negT (k : Type u) [Field k] : LieAlgAut (sl2LieAlg (KK k)) where
  toFun v := (-v.1, -v.2.2, -v.2.1)
  invFun v := (-v.1, -v.2.2, -v.2.1)
  left_inv v := by apply sl2K_ext <;> simp
  right_inv v := by apply sl2K_ext <;> simp
  map_add v w := by apply sl2K_ext <;> simp [sl2LieAlg] <;> ring
  map_smul r v := by apply sl2K_ext <;> simp [sl2LieAlg] <;> ring
  map_bracket v w := by apply sl2K_ext <;> simp [sl2LieAlg] <;> ring


def alphaLin (h2 : (2 : k) ≠ 0) : LinAut (sl2LieAlg (KK k)) where
  toFun v := (-(Ik k) * v.1, rEk 2⁻¹ * (v.2.1 - v.2.2), -(Ik k) * rEk 2⁻¹ * (v.2.1 + v.2.2))
  invFun v := ((Ik k) * v.1, v.2.1 + (Ik k) * v.2.2, -v.2.1 + (Ik k) * v.2.2)
  left_inv v := by
    apply sl2K_ext <;> simp [Ik, rEk] <;> field_simp <;> ring
  right_inv v := by
    apply sl2K_ext <;> simp [Ik, rEk] <;> field_simp <;> ring
  map_add v w := by apply sl2K_ext <;> simp [Ik, rEk, sl2LieAlg] <;> ring
  map_smul r v := by apply sl2K_ext <;> simp [Ik, rEk, sl2LieAlg] <;> ring

lemma triv_vec (h2 : (2 : k) ≠ 0) :
    (forgetBracketHom (sl2LieAlg (KK k))).toFun (negT k) =
      (alphaLin h2)⁻¹ * conjLin (alphaLin h2) := by
  apply linAut_ext
  intro v
  show ((-v.1, -v.2.2, -v.2.1) : S3 (KK k)) =
    (alphaLin h2).invFun (conj3 ((alphaLin h2).toFun (conj3 v)))
  apply sl2K_ext <;> simp [alphaLin, conj3, cj, Ik, rEk] <;> field_simp <;> ring


lemma noniso (k : Type u) [Field k] (h2 : (2 : k) ≠ 0)
    (hsq : ∀ a b c : k, a * a + b * b + c * c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ¬ Nonempty (LieAlgEquiv (theL k h2).gS
      (adjointGlobalLieAlg (theL k h2) (theL k h2).autLie
        (idCosimpGrpHom (theL k h2).autLie) (negT k))) := by
  rintro ⟨F⟩
  let H : S3 k := ((1 : k), (0 : k), (0 : k))
  let E : S3 k := ((0 : k), (1 : k), (0 : k))
  have hHE : (sl2LieAlg k).bracket H E = (sl2LieAlg k).smul 2 E := by
    apply sl2_ext <;> simp [H, E, sl2LieAlg] <;> norm_num
  have hb := F.map_bracket H E
  rw [show (theL k h2).gS.bracket H E = (theL k h2).gS.smul 2 E from hHE] at hb
  have hs := F.map_smul 2 E
  have hval := congrArg Subtype.val (hs.symm.trans hb)
  set y : S3 (KK k) := (F.toFun E).1 with hy_def
  set x : S3 (KK k) := (F.toFun H).1 with hx_def
  have hy : y = (negT k).toFun (conj3 y) := (F.toFun E).2
  change (sl2LieAlg (KK k)).smul (rEk 2) y = (sl2LieAlg (KK k)).bracket x y at hval
  have E1 := congrArg (fun v : S3 (KK k) => v.1) hval
  have E2 := congrArg (fun v : S3 (KK k) => v.2.1) hval
  have E3 := congrArg (fun v : S3 (KK k) => v.2.2) hval
  simp only [sl2LieAlg] at E1 E2 E3
  have hW : rEk 2 * (2 * y.1 * y.1 + 2 * y.2.1 * y.2.2) = 0 := by
    linear_combination (2 * y.1) * E1 + y.2.2 * E2 + y.2.1 * E3
  have ht2 : rEk (2⁻¹ : k) * rEk 2 = 1 := by
    apply QuadraticAlgebra.ext <;>
      simp [rEk, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, h2]
  have ht2' : rEk (2⁻¹ : k) * 2 = 1 := by
    apply QuadraticAlgebra.ext <;>
      simp [rEk, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, h2]
  have hA : y.1 * y.1 + y.2.1 * y.2.2 = 0 := by
    linear_combination (rEk (2⁻¹ : k) * rEk (2⁻¹ : k)) * hW -
      ((y.1 * y.1 + y.2.1 * y.2.2) * (rEk (2⁻¹ : k) * 2)) * ht2 -
      (y.1 * y.1 + y.2.1 * y.2.2) * ht2'
  have hre := congrArg QuadraticAlgebra.re hA
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero] at hre
  have c1 := congrArg (fun v : S3 (KK k) => v.1.re) hy
  have c2 := congrArg (fun v : S3 (KK k) => v.2.2.re) hy
  have c3 := congrArg (fun v : S3 (KK k) => v.2.2.im) hy
  simp [negT, conj3, cj] at c1 c2 c3
  have hr0 : y.1.re = 0 := by
    have : (2 : k) * y.1.re = 0 := by linear_combination c1
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [hr0, c2, c3] at hre
  obtain ⟨ha, hb', hc⟩ := hsq (y.1.im) (y.2.1.re) (y.2.1.im) (by linear_combination (-1 : k) * hre)
  have hy0 : y = (sl2LieAlg (KK k)).smul (rEk 0) y := by
    apply sl2K_ext <;> simp [rEk, sl2LieAlg, hr0, ha, hb', hc, c2, c3]
  have h0 : F.toFun ((theL k h2).gS.smul 0 E) = F.toFun E := by
    apply Subtype.ext
    have hs0 := F.map_smul 0 E
    exact (congrArg Subtype.val hs0).trans hy0.symm
  have h1 : (theL k h2).gS.smul 0 E = E :=
    (F.left_inv _).symm.trans ((congrArg F.invFun h0).trans (F.left_inv _))
  have h3 := congrArg (fun v : S3 k => v.2.1) h1
  change ((sl2LieAlg k).smul 0 ((0 : k), (1 : k), (0 : k))).2.1 = (1 : k) at h3
  simp [sl2LieAlg] at h3

end witness

end W373853

theorem OMA.solution : type_of% @OMA.S_mo_373853.main := by
  refine ⟨W373853.part1, W373853.part2, W373853.part3, W373853.part4, ?_⟩
  intro k _ h2 hsq
  exact ⟨{
    L := W373853.theL k h2
    gS_eq := rfl
    c := W373853.negT k
    c_cocycle := mul_one _
    c_trivial_vec := ⟨W373853.alphaLin h2, W373853.triv_vec h2⟩
    c_nontrivial_lie := fun ⟨β, hβ⟩ => W373853.noniso k h2 hsq
      ⟨W373853.trivEquiv (W373853.theL k h2) _ (OMA.S_mo_373853.idCosimpGrpHom _)
        (W373853.negT k) β hβ⟩
    c_noniso_global := W373853.noniso k h2 hsq }⟩

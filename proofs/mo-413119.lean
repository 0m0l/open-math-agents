import OMAStatements.S_mo_413119
import Mathlib

namespace OMA_mo_413119_proof

section Helpers

-- Given a square-zero ideal I of an S-algebra B, unique lifting of R →ₐ[S] B ⧸ I to R →ₐ[S] B
-- implies bijectivity of the functor-of-points pullback map for any surjective k-algebra hom π
-- with square-zero kernel.
private lemma pullback_bijective_of_sqZero {k S R Btilde B : Type*}
    [CommRing k] [CommRing S] [CommRing R] [CommRing Btilde] [CommRing B]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    [Algebra k Btilde] [Algebra k B]
    [Algebra.FormallyEtale S R]
    (π : Btilde →ₐ[k] B) (hsurj : Function.Surjective π)
    (hsq : (RingHom.ker π.toRingHom) ^ 2 = ⊥) :
    Function.Bijective (fun g : R →ₐ[k] Btilde =>
      (⟨(π.comp g, g.comp (IsScalarTower.toAlgHom k S R)), rfl⟩ :
        { p : (R →ₐ[k] B) × (S →ₐ[k] Btilde) //
          p.1.comp (IsScalarTower.toAlgHom k S R) = π.comp p.2 })) := by
  let f := IsScalarTower.toAlgHom k S R
  let I : Ideal Btilde := RingHom.ker π.toRingHom
  let e : (Btilde ⧸ I) ≃ₐ[k] B := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have he_mk : ∀ b : Btilde, e (Ideal.Quotient.mk I b) = π b := fun _ => rfl
  constructor
  · intro g₁ g₂ hEq
    have hcomp_π : π.comp g₁ = π.comp g₂ := congrArg (fun p => p.1.1) hEq
    have hcomp_f : g₁.comp f = g₂.comp f := congrArg (fun p => p.1.2) hEq
    letI : Algebra S Btilde := (g₁.comp f).toRingHom.toAlgebra
    have hmk : ∀ r : R, Ideal.Quotient.mk I (g₁ r) = Ideal.Quotient.mk I (g₂ r) := fun r => by
      apply e.injective
      rw [he_mk, he_mk]
      exact congrArg (fun φ : R →ₐ[k] B => φ r) hcomp_π
    let g₁' : R →ₐ[S] Btilde :=
      { toRingHom := g₁.toRingHom
        commutes' := fun _ => rfl }
    let g₂' : R →ₐ[S] Btilde :=
      { toRingHom := g₂.toRingHom
        commutes' := fun s => by
          change g₂ (f s) = g₁ (f s)
          exact (congrArg (fun φ : S →ₐ[k] Btilde => φ s) hcomp_f).symm }
    have hq : (Ideal.Quotient.mkₐ S I).comp g₁' = (Ideal.Quotient.mkₐ S I).comp g₂' :=
      AlgHom.ext hmk
    have hbij := Algebra.FormallyEtale.comp_bijective S R (B := Btilde) I hsq
    have h12 : g₁' = g₂' := hbij.1 hq
    exact AlgHom.ext fun r => congrArg (fun φ : R →ₐ[S] Btilde => φ r) h12
  · rintro ⟨⟨hB, hS⟩, hcomm⟩
    letI : Algebra S Btilde := hS.toRingHom.toAlgebra
    letI : IsScalarTower k S Btilde := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap k Btilde c = hS (algebraMap k S c)
      exact (hS.commutes c).symm
    let hQ : R →ₐ[S] (Btilde ⧸ I) :=
      { toRingHom := e.symm.toRingHom.comp hB.toRingHom
        commutes' := fun s => by
          apply e.injective
          change e (e.symm (hB (f s))) = e (Ideal.Quotient.mk I (hS s))
          rw [AlgEquiv.apply_symm_apply, he_mk]
          exact congrArg (fun φ : S →ₐ[k] B => φ s) hcomm }
    have hbij := Algebra.FormallyEtale.comp_bijective S R (B := Btilde) I hsq
    obtain ⟨g', hg'⟩ := hbij.2 hQ
    let g : R →ₐ[k] Btilde := g'.restrictScalars k
    refine ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply AlgHom.ext; intro r
      change π (g' r) = hB r
      rw [← he_mk]
      have h1 := congrArg (fun φ : R →ₐ[S] Btilde ⧸ I => φ r) hg'
      change Ideal.Quotient.mk I (g' r) = e.symm (hB r) at h1
      rw [h1, AlgEquiv.apply_symm_apply]
    · apply AlgHom.ext; intro s
      change g' (f s) = hS s
      exact g'.commutes s

-- Induction on nilpotency index n (I^n = ⊥) upgrades square-zero lifting to nilpotent lifting.
private lemma pullback_bijective_of_pow_eq_bot {k S R : Type*}
    [CommRing k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    [Algebra.FormallyEtale S R] :
    ∀ (n : ℕ) {Btilde B : Type*} [CommRing Btilde] [CommRing B]
      [Algebra k Btilde] [Algebra k B]
      (π : Btilde →ₐ[k] B), Function.Surjective π →
      (RingHom.ker π.toRingHom) ^ n = ⊥ →
      Function.Bijective (fun g : R →ₐ[k] Btilde =>
        (⟨(π.comp g, g.comp (IsScalarTower.toAlgHom k S R)), rfl⟩ :
          { p : (R →ₐ[k] B) × (S →ₐ[k] Btilde) //
            p.1.comp (IsScalarTower.toAlgHom k S R) = π.comp p.2 })) := by
  intro n
  induction n with
  | zero =>
    intro Btilde B _ _ _ _ π hsurj hpow
    rw [pow_zero] at hpow
    haveI : Subsingleton Btilde := subsingleton_of_forall_eq 0 fun x => by
      have hx : x ∈ (⊤ : Ideal Btilde) := Submodule.mem_top
      have htop : (⊤ : Ideal Btilde) = ⊥ := Ideal.one_eq_top.symm.trans hpow
      rw [htop] at hx
      exact hx
    haveI : Subsingleton B := hsurj.subsingleton
    exact ⟨fun _ _ _ => AlgHom.ext fun _ => Subsingleton.elim _ _,
      fun ⟨⟨_, _⟩, _⟩ => ⟨
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ },
        Subtype.ext (Prod.ext (AlgHom.ext fun _ => Subsingleton.elim _ _)
          (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩⟩
  | succ n ih =>
    intro Btilde B _ _ _ _ π hsurj hpow
    by_cases hn : n = 0
    · subst hn
      rw [pow_one] at hpow
      have hinj : Function.Injective π :=
        (RingHom.injective_iff_ker_eq_bot π.toRingHom).mpr hpow
      let e := AlgEquiv.ofBijective π ⟨hinj, hsurj⟩
      refine ⟨fun g₁ g₂ hEq => AlgHom.ext fun r => hinj ?_, ?_⟩
      · exact congrArg (fun φ : R →ₐ[k] B => φ r) (congrArg (fun p => p.1.1) hEq)
      · rintro ⟨⟨hB, hS⟩, hcomm⟩
        refine ⟨e.symm.toAlgHom.comp hB, Subtype.ext (Prod.ext ?_ ?_)⟩
        · apply AlgHom.ext; intro r; exact e.apply_symm_apply (hB r)
        · apply AlgHom.ext; intro s; apply hinj
          change e (e.symm (hB (IsScalarTower.toAlgHom k S R s))) = π (hS s)
          rw [e.apply_symm_apply]
          exact congrArg (fun φ : S →ₐ[k] B => φ s) hcomm
    · let I : Ideal Btilde := RingHom.ker π.toRingHom
      let J : Ideal Btilde := I ^ n
      let q : Btilde →ₐ[k] Btilde ⧸ J := Ideal.Quotient.mkₐ k J
      have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
      have hq_sq : (RingHom.ker q.toRingHom) ^ 2 = ⊥ := by
        have hker : RingHom.ker q.toRingHom = J := Ideal.mk_ker
        rw [hker]
        have hle : J ^ 2 ≤ I ^ (n + 1) := by
          change (I ^ n) ^ 2 ≤ I ^ (n + 1)
          rw [← pow_mul]
          exact Ideal.pow_le_pow_right (by omega)
        exact le_bot_iff.mp (hle.trans hpow.le)
      have hJ_le_I : J ≤ I := by
        change I ^ n ≤ I
        simpa [pow_one] using Ideal.pow_le_pow_right (I := I) (by omega : 1 ≤ n)
      let π' : Btilde ⧸ J →ₐ[k] B :=
        Ideal.Quotient.liftₐ J π fun b hb => RingHom.mem_ker.mp (hJ_le_I hb)
      have hπ'_surj : Function.Surjective π' := fun y =>
        let ⟨x, hx⟩ := hsurj y
        ⟨q x, hx⟩
      have hπ'_pow : (RingHom.ker π'.toRingHom) ^ n = ⊥ := by
        have hmap : RingHom.ker π'.toRingHom = Ideal.map q.toRingHom I := by
          ext z
          obtain ⟨b, rfl⟩ := hq_surj z
          constructor
          · intro hz
            exact Ideal.mem_map_of_mem q.toRingHom (RingHom.mem_ker.mp hz)
          · intro hz
            rw [RingHom.mem_ker]
            obtain ⟨b', hb', hbb'⟩ := (Ideal.mem_map_iff_of_surjective q.toRingHom hq_surj).mp hz
            have hdiff : b' - b ∈ J := by
              rw [← Ideal.Quotient.eq]; exact hbb'
            have hπeq : π b = π b' := by
              have : π (b' - b) = 0 := RingHom.mem_ker.mp (hJ_le_I hdiff)
              exact (sub_eq_zero.mp (by rwa [map_sub] at this)).symm
            change π b = 0
            rw [hπeq]
            exact RingHom.mem_ker.mp hb'
        rw [hmap, ← Ideal.map_pow]
        have hJ_zero : ∀ x ∈ I ^ n, q.toRingHom x = 0 := fun x hx =>
          Ideal.Quotient.eq_zero_iff_mem.mpr hx
        exact le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun x hx => by
          show q.toRingHom x = 0; exact hJ_zero x hx)
      have hbij_q := pullback_bijective_of_sqZero (k := k) (S := S) (R := R) q hq_surj hq_sq
      have hbij_π' := ih π' hπ'_surj hπ'_pow
      have hπ_eq : π = π'.comp q := AlgHom.ext fun _ => rfl
      constructor
      · intro g₁ g₂ hEq
        have hcomp_π : π.comp g₁ = π.comp g₂ := congrArg (fun p => p.1.1) hEq
        have hcomp_f : g₁.comp (IsScalarTower.toAlgHom k S R) =
            g₂.comp (IsScalarTower.toAlgHom k S R) := congrArg (fun p => p.1.2) hEq
        have hq_eq : q.comp g₁ = q.comp g₂ := hbij_π'.1 (Subtype.ext (Prod.ext
          (by change π.comp g₁ = π.comp g₂; exact hcomp_π)
          (by
            change q.comp (g₁.comp (IsScalarTower.toAlgHom k S R)) =
              q.comp (g₂.comp (IsScalarTower.toAlgHom k S R))
            rw [hcomp_f])))
        exact hbij_q.1 (Subtype.ext (Prod.ext hq_eq hcomp_f))
      · rintro ⟨⟨hB, hS⟩, hcomm⟩
        have hcomm' : hB.comp (IsScalarTower.toAlgHom k S R) = π'.comp (q.comp hS) := hcomm
        obtain ⟨gQ, hgQ⟩ := hbij_π'.2 ⟨(hB, q.comp hS), hcomm'⟩
        have h1 : π'.comp gQ = hB := congrArg (fun p => p.1.1) hgQ
        have h2 : gQ.comp (IsScalarTower.toAlgHom k S R) = q.comp hS := congrArg (fun p => p.1.2) hgQ
        obtain ⟨g, hg⟩ := hbij_q.2 ⟨(gQ, hS), h2⟩
        have hq_g : q.comp g = gQ := congrArg (fun p => p.1.1) hg
        have hf_g : g.comp (IsScalarTower.toAlgHom k S R) = hS := congrArg (fun p => p.1.2) hg
        refine ⟨g, Subtype.ext (Prod.ext ?_ hf_g)⟩
        change π.comp g = hB
        rw [hπ_eq, AlgHom.comp_assoc, hq_g, h1]

end Helpers

theorem main_proof (k S R : Type u) [CommRing k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R] :
    let f := IsScalarTower.toAlgHom k S R
    let squareZeroPullback : Prop :=
      ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B] [Algebra k Btilde] [Algebra k B]
        (π : Btilde →ₐ[k] B), Function.Surjective π → (RingHom.ker π.toRingHom) ^ 2 = ⊥ →
        Function.Bijective (fun g : R →ₐ[k] Btilde =>
          (⟨(π.comp g, g.comp f), rfl⟩ :
            { p : (R →ₐ[k] B) × (S →ₐ[k] Btilde) // p.1.comp f = π.comp p.2 }))
    let nilpotentPullback : Prop :=
      ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B] [Algebra k Btilde] [Algebra k B]
        (π : Btilde →ₐ[k] B), Function.Surjective π → IsNilpotent (RingHom.ker π.toRingHom) →
        Function.Bijective (fun g : R →ₐ[k] Btilde =>
          (⟨(π.comp g, g.comp f), rfl⟩ :
            { p : (R →ₐ[k] B) × (S →ₐ[k] Btilde) // p.1.comp f = π.comp p.2 }))
    (Algebra.FormallyEtale S R ↔
      (Algebra.FormallySmooth S R ∧ Subsingleton Ω[R⁄S] ∧ Subsingleton (Algebra.H1Cotangent S R))) ∧
    (Algebra.FormallyEtale S R ↔ squareZeroPullback) ∧
    (Algebra.FormallyEtale S R ↔ nilpotentPullback) ∧
    (Nontrivial k → ¬ ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B] [Algebra k Btilde] [Algebra k B]
      (π : Btilde →ₐ[k] B), Function.Surjective π → (RingHom.ker π.toRingHom) ^ 2 = ⊥ →
      Function.Bijective (fun g : DualNumber k →ₐ[k] Btilde =>
        (⟨(π.comp g, g.comp (Algebra.ofId k (DualNumber k))), rfl⟩ :
          { p : (DualNumber k →ₐ[k] B) × (k →ₐ[k] Btilde) //
            p.1.comp (Algebra.ofId k (DualNumber k)) = π.comp p.2 }))) := by
  intro f squareZeroPullback nilpotentPullback
  have h1 : Algebra.FormallyEtale S R ↔
      (Algebra.FormallySmooth S R ∧ Subsingleton Ω[R⁄S] ∧ Subsingleton (Algebra.H1Cotangent S R)) :=
    ⟨fun h => ⟨inferInstance, h.subsingleton_kaehlerDifferential, h.subsingleton_h1Cotangent⟩,
     fun ⟨_, h0, h1'⟩ => ⟨h0, h1'⟩⟩
  have hsq_to_etale : squareZeroPullback → Algebra.FormallyEtale S R := by
    intro hsq
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro B _ _ I hI
    letI : Algebra k B := ((algebraMap S B).comp (algebraMap k S)).toAlgebra
    letI : IsScalarTower k S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let π : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
    have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hker : (RingHom.ker π.toRingHom) ^ 2 = ⊥ := by
      have : RingHom.ker π.toRingHom = I := Ideal.mk_ker
      rwa [this]
    have hbij := hsq B (B ⧸ I) π hsurj hker
    constructor
    · intro g₁ g₂ hEq
      have h12 : g₁.restrictScalars k = g₂.restrictScalars k :=
        hbij.1 (Subtype.ext (Prod.ext
          (AlgHom.ext fun r => congrArg (fun φ : R →ₐ[S] B ⧸ I => φ r) hEq)
          (AlgHom.ext fun s => by
            change g₁ (algebraMap S R s) = g₂ (algebraMap S R s)
            rw [g₁.commutes, g₂.commutes])))
      exact AlgHom.ext fun r => congrArg (fun φ : R →ₐ[k] B => φ r) h12
    · intro hQ
      obtain ⟨g, hg⟩ := hbij.2 ⟨(hQ.restrictScalars k, IsScalarTower.toAlgHom k S B),
        AlgHom.ext fun s => by
          change hQ (f s) = Ideal.Quotient.mk I (algebraMap S B s)
          exact hQ.commutes s⟩
      have hπg : π.comp g = hQ.restrictScalars k := congrArg (fun p => p.1.1) hg
      have hfg : g.comp f = IsScalarTower.toAlgHom k S B := congrArg (fun p => p.1.2) hg
      let g' : R →ₐ[S] B :=
        { toRingHom := g.toRingHom
          commutes' := fun s => congrArg (fun φ : S →ₐ[k] B => φ s) hfg }
      exact ⟨g', AlgHom.ext fun r => congrArg (fun φ : R →ₐ[k] B ⧸ I => φ r) hπg⟩
  have h2 : Algebra.FormallyEtale S R ↔ squareZeroPullback :=
    ⟨fun _ _ _ _ _ _ _ π hsurj hsq => pullback_bijective_of_sqZero π hsurj hsq, hsq_to_etale⟩
  have h3 : Algebra.FormallyEtale S R ↔ nilpotentPullback :=
    ⟨fun _ _ _ _ _ _ _ π hsurj ⟨n, hn⟩ => pullback_bijective_of_pow_eq_bot n π hsurj hn,
     fun hnil => hsq_to_etale fun Btilde B _ _ _ _ π hsurj hsq =>
       hnil Btilde B π hsurj ⟨2, hsq⟩⟩
  have h4 : Nontrivial k → ¬ ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B]
      [Algebra k Btilde] [Algebra k B]
      (π : Btilde →ₐ[k] B), Function.Surjective π → (RingHom.ker π.toRingHom) ^ 2 = ⊥ →
      Function.Bijective (fun g : DualNumber k →ₐ[k] Btilde =>
        (⟨(π.comp g, g.comp (Algebra.ofId k (DualNumber k))), rfl⟩ :
          { p : (DualNumber k →ₐ[k] B) × (k →ₐ[k] Btilde) //
            p.1.comp (Algebra.ofId k (DualNumber k)) = π.comp p.2 })) := by
    intro hnt hall
    haveI : Nontrivial k := hnt
    let π : DualNumber k →ₐ[k] k :=
      { toRingHom := TrivSqZeroExt.fstHom k k k
        commutes' := fun _ => rfl }
    have hsurj : Function.Surjective π := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
    have hker : (RingHom.ker π.toRingHom) ^ 2 = ⊥ := by
      rw [pow_two]
      refine le_bot_iff.mp (Ideal.mul_le.mpr fun a ha b hb => ?_)
      have ha0 : a.fst = 0 := RingHom.mem_ker.mp ha
      have hb0 : b.fst = 0 := RingHom.mem_ker.mp hb
      exact TrivSqZeroExt.ext (by simp [ha0, hb0]) (by simp [ha0, hb0])
    have hinj := (hall (DualNumber k) k π hsurj hker).1
    let g₁ : DualNumber k →ₐ[k] DualNumber k := AlgHom.id k (DualNumber k)
    let g₂ : DualNumber k →ₐ[k] DualNumber k := (Algebra.ofId k (DualNumber k)).comp π
    have hsame : (⟨(π.comp g₁, g₁.comp (Algebra.ofId k (DualNumber k))), rfl⟩ :
        { p : (DualNumber k →ₐ[k] k) × (k →ₐ[k] DualNumber k) //
          p.1.comp (Algebra.ofId k (DualNumber k)) = π.comp p.2 }) =
        ⟨(π.comp g₂, g₂.comp (Algebra.ofId k (DualNumber k))), rfl⟩ :=
      Subtype.ext (Prod.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl))
    have heq := congrArg (fun φ : DualNumber k →ₐ[k] DualNumber k => (φ DualNumber.eps).snd)
      (hinj hsame)
    have h1 : (g₁ DualNumber.eps).snd = 1 := rfl
    have h2 : (g₂ DualNumber.eps).snd = 0 := by
      change (algebraMap k (DualNumber k) (TrivSqZeroExt.fst DualNumber.eps)).snd = 0
      have heps : TrivSqZeroExt.fst (DualNumber.eps : DualNumber k) = 0 := rfl
      rw [heps, map_zero]; rfl
    exact one_ne_zero (h1.symm.trans (heq.trans h2))
  exact ⟨h1, h2, h3, h4⟩

end OMA_mo_413119_proof

theorem OMA.solution : type_of% @OMA.S_mo_413119.main :=
  fun k S R => OMA_mo_413119_proof.main_proof k S R

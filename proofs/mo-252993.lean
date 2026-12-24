import OMAStatements.S_mo_252993
import Mathlib

open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_252993.main := by
  intro n H C _ _ _ _ hPD hUCT
  let QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  -- Helper: Pontryagin duality for ZMod d (d ≥ 1)
  have hZMod_dual : ∀ (d : ℕ) [NeZero d],
      Nonempty (ZMod d ≃+ (ZMod d →+ QZ)) ∧
      ∀ a : ZMod d, (∀ φ : ZMod d →+ QZ, φ a = 0) → a = 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.out
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd.out
    let gen : QZ := QuotientAddGroup.mk ((1 : ℚ) / (d : ℚ))
    have hgen_ord : d • gen = 0 := by
      change QuotientAddGroup.mk (d • ((1 : ℚ) / (d : ℚ))) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      refine ⟨1, ?_⟩
      simp [nsmul_eq_mul, hd_ne]
    have hzmod_ext : ∀ {A : Type _} [AddCommGroup A] {f g : ZMod d →+ A}, f 1 = g 1 → f = g := by
      intro A _ f g h1
      ext x
      have hx : x = (x.val : ℕ) • (1 : ZMod d) := by simp
      rw [hx, map_nsmul, map_nsmul, h1]
    let innerHom : ℤ → (ZMod d →+ QZ) := fun k =>
      ZMod.lift d ⟨({ toFun := fun m : ℤ => (k * m) • gen
                      map_zero' := by simp
                      map_add' := fun x y => by rw [mul_add, add_zsmul] } : ℤ →+ QZ), by
        change (k * (d : ℤ)) • gen = 0
        rw [mul_comm, mul_zsmul, natCast_zsmul, smul_comm, hgen_ord, zsmul_zero]⟩
    have hinner_coe : ∀ (k m : ℤ), innerHom k (m : ZMod d) = (k * m) • gen := by
      intro k m
      exact ZMod.lift_coe d _ m
    let toHom : ZMod d →+ (ZMod d →+ QZ) :=
      ZMod.lift d ⟨({ toFun := innerHom
                      map_zero' := by
                        apply hzmod_ext
                        rw [show (1 : ZMod d) = ((1 : ℤ) : ZMod d) by simp, hinner_coe,
                          show (0 : ℤ) * 1 = 0 by omega, zero_zsmul]; rfl
                      map_add' := fun x y => by
                        apply hzmod_ext
                        change innerHom (x + y) 1 = innerHom x 1 + innerHom y 1
                        rw [show (1 : ZMod d) = ((1 : ℤ) : ZMod d) by simp,
                          hinner_coe, hinner_coe, hinner_coe, add_mul, add_zsmul] } :
                        ℤ →+ (ZMod d →+ QZ)), by
        apply hzmod_ext
        change innerHom (d : ℤ) 1 = 0
        rw [show (1 : ZMod d) = ((1 : ℤ) : ZMod d) by simp, hinner_coe, mul_one,
          natCast_zsmul, hgen_ord]⟩
    have htoHom_coe : ∀ (a b : ℤ), toHom (a : ZMod d) (b : ZMod d) = (a * b) • gen := by
      intro a b
      have h1 : toHom (a : ZMod d) = innerHom a := ZMod.lift_coe d _ a
      rw [h1, hinner_coe]
    have htoHom_1 : ∀ a : ZMod d, toHom a 1 = (a.val : ℤ) • gen := by
      intro a
      have ha : a = ((a.val : ℤ) : ZMod d) := by simp
      calc toHom a 1 = toHom ((a.val : ℤ) : ZMod d) ((1 : ℤ) : ZMod d) := by
            rw [← ha, Int.cast_one]
        _ = ((a.val : ℤ) * 1) • gen := htoHom_coe (a.val : ℤ) 1
        _ = (a.val : ℤ) • gen := by rw [mul_one]
    have htoHom_inj : Function.Injective toHom := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 : toHom a 1 = 0 := by rw [ha]; rfl
      rw [htoHom_1 a] at h1
      change QuotientAddGroup.mk (((a.val : ℤ) : ℚ) * ((1 : ℚ) / (d : ℚ))) = 0 at h1
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hmul : (m : ℚ) * (d : ℚ) = (a.val : ℚ) := by
        have h' := congrArg (· * (d : ℚ)) hm
        simp only [zsmul_eq_mul, mul_one, mul_assoc, one_div, inv_mul_cancel₀ hd_ne] at h'
        exact_mod_cast h'
      have hm_int : m * (d : ℤ) = (a.val : ℤ) := by exact_mod_cast hmul
      have hlt : a.val < d := ZMod.val_lt a
      have hm0 : m = 0 := by nlinarith
      have ha0 : a.val = 0 := by nlinarith
      exact (ZMod.val_eq_zero a).1 ha0
    have htoHom_surj : Function.Surjective toHom := by
      intro φ
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (φ 1)
      have hdq : d • (φ 1) = 0 := by
        rw [← map_nsmul, show d • (1 : ZMod d) = 0 by simp, map_zero]
      rw [← hq] at hdq
      change QuotientAddGroup.mk (d • q) = 0 at hdq
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hdq
      obtain ⟨m, hm⟩ := hdq
      have hq_eq : q = (m : ℚ) / (d : ℚ) := by
        have : (d : ℚ) * q = (m : ℚ) := by
          simpa [nsmul_eq_mul, zsmul_eq_mul] using hm.symm
        exact eq_div_of_mul_eq hd_ne (by linarith)
      refine ⟨(m : ZMod d), ?_⟩
      apply hzmod_ext
      rw [htoHom_1 (m : ZMod d), ← hq]
      have hval : ((m : ZMod d).val : ℤ) = m % (d : ℤ) := by
        exact_mod_cast ZMod.val_intCast m
      change QuotientAddGroup.mk ((((m : ZMod d).val : ℤ) : ℚ) * ((1 : ℚ) / (d : ℚ))) =
        QuotientAddGroup.mk q
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨m / (d : ℤ), ?_⟩
      rw [hq_eq, hval]
      have hdiv : m = (d : ℤ) * (m / (d : ℤ)) + m % (d : ℤ) := (Int.mul_ediv_add_emod m d).symm
      have hdivQ : (m : ℚ) = (d : ℚ) * ((m / (d : ℤ) : ℤ) : ℚ) + ((m % (d : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hdiv
      simp only [zsmul_eq_mul, mul_one]
      field_simp [hd_ne]
      linarith
    refine ⟨⟨AddEquiv.ofBijective toHom ⟨htoHom_inj, htoHom_surj⟩⟩, ?_⟩
    intro a ha
    have h1 : toHom 1 a = 0 := ha (toHom 1)
    have hcomm : toHom 1 a = toHom a 1 := by
      have ha' : a = ((a.val : ℤ) : ZMod d) := by simp
      rw [ha', show (1 : ZMod d) = ((1 : ℤ) : ZMod d) by simp, htoHom_coe, htoHom_coe, mul_comm]
    rw [hcomm] at h1
    have h2 : toHom a = 0 := hzmod_ext h1
    exact htoHom_inj (by rw [h2, map_zero])
  -- Part 1: Pontryagin duality for arbitrary finite abelian group G
  have hPontryagin : ∀ (G : Type _) [AddCommGroup G] [Finite G],
      Nonempty (G ≃+ (G →+ QZ)) ∧
      ∃ ev : G →+ ((G →+ QZ) →+ QZ), (∀ g φ, ev g φ = φ g) ∧ Function.Bijective ev := by
    intro G _ _
    obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
    classical
    have := hι
    have : ∀ i : ι, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
    let D := ⨁ i : ι, ZMod (n i)
    have hsum_dual : ∀ i : ι, Nonempty (ZMod (n i) ≃+ (ZMod (n i) →+ QZ)) :=
      fun i => (hZMod_dual (n i)).1
    let ed : ∀ i : ι, ZMod (n i) ≃+ (ZMod (n i) →+ QZ) :=
      fun i => Classical.choice (hsum_dual i)
    let ePi : (D →+ QZ) ≃+ (∀ i : ι, (ZMod (n i) →+ QZ)) :=
      { toFun := fun φ i => φ.comp (DirectSum.of (fun i => ZMod (n i)) i)
        invFun := fun ψ => DirectSum.toAddMonoid ψ
        left_inv := fun φ => by
          apply DirectSum.addHom_ext; intro i x
          simp
        right_inv := fun ψ => by
          funext i; ext x; exact DirectSum.toAddMonoid_of ψ i x
        map_add' := fun φ ψ => by funext i; ext x; rfl }
    let eDS : (∀ i : ι, ZMod (n i)) ≃+ D :=
      { toFun := fun f => ∑ i : ι, DirectSum.of (fun i => ZMod (n i)) i (f i)
        invFun := fun x i => x i
        left_inv := fun f => by
          funext j
          change (∑ i : ι, DirectSum.of (fun i => ZMod (n i)) i (f i)) j = f j
          rw [DFinsupp.finsetSum_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
          · intro h; exact absurd (Finset.mem_univ j) h
        right_inv := fun x => by
          have : ∀ x : D, ∑ i : ι, DirectSum.of (fun i => ZMod (n i)) i (x i) = x := by
            intro x; apply DFinsupp.ext; intro j
            rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
            · intro h; exact absurd (Finset.mem_univ j) h
          exact this x
        map_add' := fun f g => by simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib] }
    let eDualD : D ≃+ (D →+ QZ) :=
      eDS.symm.trans ((AddEquiv.piCongrRight ed).trans ePi.symm)
    let eDualG : G ≃+ (G →+ QZ) :=
      e.trans (eDualD.trans
        { toFun := fun φ => φ.comp e.toAddMonoidHom
          invFun := fun ψ => ψ.comp e.symm.toAddMonoidHom
          left_inv := fun φ => by ext x; simp
          right_inv := fun ψ => by ext x; simp
          map_add' := fun φ ψ => by ext x; rfl })
    let ev : G →+ ((G →+ QZ) →+ QZ) :=
      { toFun := fun g =>
          { toFun := fun φ => φ g
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        map_zero' := by ext φ; exact map_zero φ
        map_add' := fun g1 g2 => by ext φ; exact map_add φ g1 g2 }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      have hfg : ∀ φ : G →+ QZ, φ g = 0 := fun φ => congrFun (congrArg DFunLike.coe hg) φ
      have heg : e g = 0 := by
        apply DirectSum.ext; intro i
        apply (hZMod_dual (n i)).2 (e g i)
        intro ψ
        let φ : G →+ QZ := (ψ.comp (DFinsupp.evalAddMonoidHom i)).comp e.toAddMonoidHom
        have := hfg φ
        exact this
      exact e.injective (by rw [heg, map_zero])
    have : Finite (G →+ QZ) := Finite.of_equiv G eDualG.toEquiv
    have : Finite ((G →+ QZ) →+ QZ) :=
      Finite.of_injective (fun ψ : (G →+ QZ) →+ QZ => ψ.comp eDualG.toAddMonoidHom)
        (fun ψ1 ψ2 h => by
          ext φ
          have hx := congrFun (congrArg DFunLike.coe h) (eDualG.symm φ)
          simpa using hx)
    have hcard1 : Nat.card (G →+ QZ) = Nat.card G := Nat.card_congr eDualG.symm.toEquiv
    have hcard2 : Nat.card ((G →+ QZ) →+ QZ) = Nat.card (G →+ QZ) := by
      obtain ⟨ι2, hι2, n2, hn2, ⟨e'⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (G →+ QZ)
      classical
      have := hι2
      have : ∀ i : ι2, NeZero (n2 i) := fun i => ⟨by have := hn2 i; omega⟩
      let ed2 : ∀ i : ι2, ZMod (n2 i) ≃+ (ZMod (n2 i) →+ QZ) :=
        fun i => Classical.choice (hZMod_dual (n2 i)).1
      let ePi2 : ((⨁ i : ι2, ZMod (n2 i)) →+ QZ) ≃+ (∀ i : ι2, (ZMod (n2 i) →+ QZ)) :=
        { toFun := fun φ i => φ.comp (DirectSum.of (fun i => ZMod (n2 i)) i)
          invFun := fun ψ => DirectSum.toAddMonoid ψ
          left_inv := fun φ => by apply DirectSum.addHom_ext; intro i x; simp
          right_inv := fun ψ => by funext i; ext x; exact DirectSum.toAddMonoid_of ψ i x
          map_add' := fun φ ψ => by funext i; ext x; rfl }
      let eDS2 : (∀ i : ι2, ZMod (n2 i)) ≃+ (⨁ i : ι2, ZMod (n2 i)) :=
        { toFun := fun f => ∑ i : ι2, DirectSum.of (fun i => ZMod (n2 i)) i (f i)
          invFun := fun x i => x i
          left_inv := fun f => by
            funext j
            dsimp only
            rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
            · intro h; exact absurd (Finset.mem_univ j) h
          right_inv := fun x => by
            apply DFinsupp.ext; intro j
            dsimp only
            rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hne; exact DirectSum.of_eq_of_ne i j _ hne.symm
            · intro h; exact absurd (Finset.mem_univ j) h
          map_add' := fun f g => by simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib] }
      let eDual2 : (G →+ QZ) ≃+ ((G →+ QZ) →+ QZ) :=
        e'.trans (eDS2.symm.trans
          ((AddEquiv.piCongrRight ed2).trans (ePi2.symm.trans
            { toFun := fun φ => φ.comp e'.toAddMonoidHom
              invFun := fun ψ => ψ.comp e'.symm.toAddMonoidHom
              left_inv := fun φ => by ext x; simp
              right_inv := fun ψ => by ext x; simp
              map_add' := fun φ ψ => by ext x; rfl })))
      exact Nat.card_congr eDual2.symm.toEquiv
    have hev_bij : Function.Bijective ev := by
      have hcard : Nat.card G = Nat.card ((G →+ QZ) →+ QZ) := (hcard2.trans hcard1).symm
      letI : Fintype G := Fintype.ofFinite G
      letI : Fintype ((G →+ QZ) →+ QZ) := Fintype.ofFinite ((G →+ QZ) →+ QZ)
      have hfc : Fintype.card G = Fintype.card ((G →+ QZ) →+ QZ) := by
        simpa [Nat.card_eq_fintype_card] using hcard
      exact (Fintype.bijective_iff_injective_and_card ev).2 ⟨hev_inj, hfc⟩
    exact ⟨⟨eDualG⟩, ev, fun _ _ => rfl, hev_bij⟩
  -- Helper: structure of torsion subgroup and torsion-free quotient of f.g. abelian group
  have hstruct : ∀ (A : Type _) [AddCommGroup A] [Module.Finite ℤ A],
      Finite (AddCommGroup.torsion A) ∧
      (∀ x : A ⧸ AddCommGroup.torsion A, ∀ m : ℤ, m ≠ 0 → m • x = 0 → x = 0) ∧
      (∀ f : A →+ ℤ, ∀ m : ℤ, m ≠ 0 → m • f = 0 → f = 0) ∧
      Nonempty ((A →+ ℤ) ≃+ ((A ⧸ AddCommGroup.torsion A) →+ ℤ)) ∧
      (∃ r : ℕ, Nonempty ((A ⧸ AddCommGroup.torsion A) ≃+ (Fin r → ℤ))) := by
    intro A _ _
    have : AddGroup.FG A := by
      obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℤ A).fg_top
      refine ⟨s, ?_⟩
      ext x
      constructor
      · intro _; exact AddSubgroup.mem_top x
      · intro _
        have hx : x ∈ Submodule.span ℤ (s : Set A) := by rw [hs]; trivial
        have hspan : ∀ y ∈ Submodule.span ℤ (s : Set A), y ∈ AddSubgroup.closure (s : Set A) := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem z hz => exact AddSubgroup.subset_closure hz
          | zero => exact AddSubgroup.zero_mem _
          | add y z _ _ hy hz => exact AddSubgroup.add_mem _ hy hz
          | smul r y _ hy => exact AddSubgroup.zsmul_mem _ hy r
        exact hspan x hx
    obtain ⟨r, ι, hι, p, hp, e, ⟨eqA⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
    haveI := hι
    let Tpart := ⨁ i : ι, ZMod (p i ^ e i)
    have : ∀ i : ι, NeZero (p i ^ e i) := fun i =>
      ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite Tpart := by
      refine Finite.of_injective (fun x : Tpart => fun i : ι => x i) ?_
      intro x y h; apply DFinsupp.ext; intro i; exact congrFun h i
    have hmem_tors : ∀ a : A, a ∈ AddCommGroup.torsion A ↔ (eqA a).1 = 0 := by
      intro a
      constructor
      · intro ha
        rw [AddCommGroup.mem_torsion] at ha
        obtain ⟨m, hm_pos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ha
        have h1 : m • (eqA a).1 = 0 := by
          have := congrArg (fun p => p.1) (show m • eqA a = 0 by rw [← map_nsmul, hm, map_zero])
          exact this
        ext j
        have h2 : (m : ℤ) * (eqA a).1 j = 0 := by
          simpa [nsmul_eq_mul] using congrArg (fun f : Fin r →₀ ℤ => f j) h1
        rcases mul_eq_zero.1 h2 with hm0 | hj0
        · exfalso; exact (by exact_mod_cast (show m ≠ 0 by omega) : (m : ℤ) ≠ 0) hm0
        · exact hj0
      · intro ha1
        rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
        have hcard_pos : 0 < Nat.card Tpart := Nat.card_pos
        refine ⟨Nat.card Tpart, hcard_pos, eqA.injective ?_⟩
        rw [map_nsmul, map_zero]
        apply Prod.ext
        · simp [ha1]
        · exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard (eqA a).2)
    have hT_fin : Finite (AddCommGroup.torsion A) := by
      refine Finite.of_injective (fun t : AddCommGroup.torsion A => (eqA t.1).2) ?_
      intro t1 t2 h
      apply Subtype.ext; apply eqA.injective
      apply Prod.ext
      · rw [(hmem_tors t1.1).1 t1.2, (hmem_tors t2.1).1 t2.2]
      · exact h
    let qFree : A →+ (Fin r → ℤ) :=
      { toFun := fun a j => (eqA a).1 j
        map_zero' := by funext j; simp
        map_add' := fun a b => by funext j; simp }
    have hqFree_ker : qFree.ker = AddCommGroup.torsion A := by
      ext a
      rw [AddMonoidHom.mem_ker, hmem_tors]
      constructor
      · intro h; ext j; exact congrFun h j
      · intro h; funext j; change (eqA a).1 j = 0; rw [h]; rfl
    have hqFree_surj : Function.Surjective qFree := by
      intro v
      refine ⟨eqA.symm ((Finsupp.equivFunOnFinite.symm v), 0), ?_⟩
      funext j
      simp [qFree]
    let eFree : (A ⧸ AddCommGroup.torsion A) ≃+ (Fin r → ℤ) :=
      (QuotientAddGroup.quotientAddEquivOfEq hqFree_ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective qFree hqFree_surj)
    have hF_tf : ∀ x : A ⧸ AddCommGroup.torsion A, ∀ m : ℤ, m ≠ 0 → m • x = 0 → x = 0 := by
      intro x m hm hx
      apply eFree.injective; rw [map_zero]; funext j
      have h1 : m * eFree x j = 0 := by
        simpa [zsmul_eq_mul] using congrFun (show m • eFree x = 0 by rw [← map_zsmul, hx, map_zero]) j
      exact (mul_eq_zero.1 h1).resolve_left hm
    have hHom_tf : ∀ f : A →+ ℤ, ∀ m : ℤ, m ≠ 0 → m • f = 0 → f = 0 := by
      intro f m hm hf
      ext a
      have h1 : m * f a = 0 := by
        simpa [zsmul_eq_mul] using congrArg (fun g : A →+ ℤ => g a) hf
      exact (mul_eq_zero.1 h1).resolve_left hm
    let eHom : (A →+ ℤ) ≃+ ((A ⧸ AddCommGroup.torsion A) →+ ℤ) :=
      { toFun := fun f => QuotientAddGroup.lift (AddCommGroup.torsion A) f (fun a ha => by
          rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at ha
          obtain ⟨m, hm_pos, hm⟩ := ha
          have h1 : (m : ℤ) * f a = 0 := by
            simpa [nsmul_eq_mul] using (show m • f a = 0 by rw [← map_nsmul, hm, map_zero])
          exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (show m ≠ 0 by omega)))
        invFun := fun g => g.comp (QuotientAddGroup.mk' (AddCommGroup.torsion A))
        left_inv := fun f => by ext a; rfl
        right_inv := fun g => by
          apply AddMonoidHom.ext; intro x; refine QuotientAddGroup.induction_on x fun a => rfl
        map_add' := fun f1 f2 => by
          apply AddMonoidHom.ext; intro x; refine QuotientAddGroup.induction_on x fun a => rfl }
    exact ⟨hT_fin, hF_tf, hHom_tf, ⟨eHom⟩, r, ⟨eFree⟩⟩
  -- Helper: evaluation on Fin r → ℤ is bijective
  have hev_free : ∀ {B : Type _} [AddCommGroup B] (r : ℕ) (eB : B ≃+ (Fin r → ℤ))
      (evB : B →+ ((B →+ ℤ) →+ ℤ)), (∀ b φ, evB b φ = φ b) → Function.Bijective evB := by
    intro B _ r eB evB hevB
    constructor
    · rw [injective_iff_map_eq_zero]
      intro b hb
      apply eB.injective; funext j
      let φ : B →+ ℤ := (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) j).comp eB.toAddMonoidHom
      have := congrArg (fun ψ : (B →+ ℤ) →+ ℤ => ψ φ) hb
      rw [hevB] at this; simpa [φ] using this
    · intro ψ
      let c : Fin r → ℤ := fun j =>
        ψ ((Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) j).comp eB.toAddMonoidHom)
      refine ⟨eB.symm c, ?_⟩
      ext φ
      rw [hevB]
      have hdecomp : φ = ∑ j : Fin r, (φ (eB.symm (Pi.single j 1))) •
          ((Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) j).comp eB.toAddMonoidHom) := by
        ext b
        have hb : b = ∑ j : Fin r, (eB b j) • eB.symm (Pi.single j 1) := by
          apply eB.injective; rw [map_sum]; funext k
          simp [map_zsmul, Pi.single_apply]
        conv_lhs => rw [hb]
        simp [map_sum, map_zsmul, mul_comm]
      have hc : eB.symm c = ∑ j : Fin r, (c j) • eB.symm (Pi.single j 1) := by
        apply eB.injective; rw [map_sum]; funext k
        simp [map_zsmul, Pi.single_apply]
      conv_lhs => rw [hc]
      conv_rhs => rw [hdecomp]
      simp [map_sum, map_zsmul, c, mul_comm]
  -- Helper: torsion & torsion-free quotient of X × Y when X torsion-free and Y finite
  have hsplit_tors : ∀ {X Y : Type _} [AddCommGroup X] [AddCommGroup Y]
      (hX : ∀ x : X, ∀ m : ℤ, m ≠ 0 → m • x = 0 → x = 0) (hY : Finite Y),
      Nonempty (AddCommGroup.torsion (X × Y) ≃+ Y) ∧
      Nonempty (((X × Y) ⧸ AddCommGroup.torsion (X × Y)) ≃+ X) := by
    intro X Y _ _ hX hY
    have hmem : ∀ p : X × Y, p ∈ AddCommGroup.torsion (X × Y) ↔ p.1 = 0 := by
      intro p
      constructor
      · intro hp
        rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hp
        obtain ⟨m, hm_pos, hm⟩ := hp
        exact hX p.1 (m : ℤ) (by exact_mod_cast (show m ≠ 0 by omega))
          (by simpa [natCast_zsmul] using congrArg Prod.fst hm)
      · intro h1
        rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
        refine ⟨Nat.card Y, Nat.card_pos, ?_⟩
        ext
        · simp [h1]
        · exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard p.2)
    let eT : AddCommGroup.torsion (X × Y) ≃+ Y :=
      { toFun := fun p => p.1.2
        invFun := fun y => ⟨(0, y), (hmem (0, y)).2 rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hp⟩ => by
          apply Subtype.ext; apply Prod.ext
          · exact ((hmem (x, y)).1 hp).symm
          · rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let fstHom : X × Y →+ X := AddMonoidHom.fst X Y
    have hker : fstHom.ker = AddCommGroup.torsion (X × Y) := by
      ext p; rw [AddMonoidHom.mem_ker, hmem]; rfl
    let eF : ((X × Y) ⧸ AddCommGroup.torsion (X × Y)) ≃+ X :=
      (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective fstHom (fun x => ⟨(x, 0), rfl⟩))
    exact ⟨⟨eT⟩, ⟨eF⟩⟩
  -- Helper: torsion and torsion-free quotient preserve AddEquiv
  have hT_equiv : ∀ {A B : Type _} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B),
      AddCommGroup.torsion A ≃+ AddCommGroup.torsion B := by
    intro A B _ _ e
    refine
      { toFun := fun a => ⟨e a.1, by
          rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
          obtain ⟨m, hm_pos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
            ((AddCommGroup.mem_torsion _).1 a.2)
          exact ⟨m, hm_pos, by rw [← map_nsmul, hm, map_zero]⟩⟩
        invFun := fun b => ⟨e.symm b.1, by
          rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
          obtain ⟨m, hm_pos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
            ((AddCommGroup.mem_torsion _).1 b.2)
          exact ⟨m, hm_pos, by rw [← map_nsmul, hm, map_zero]⟩⟩
        left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
        right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
        map_add' := fun a1 a2 => Subtype.ext (map_add e a1.1 a2.1) }
  have hF_equiv : ∀ {A B : Type _} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B),
      (A ⧸ AddCommGroup.torsion A) ≃+ (B ⧸ AddCommGroup.torsion B) := by
    intro A B _ _ e
    let f : A →+ (B ⧸ AddCommGroup.torsion B) :=
      (QuotientAddGroup.mk' (AddCommGroup.torsion B)).comp e.toAddMonoidHom
    have hker : f.ker = AddCommGroup.torsion A := by
      ext a
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk (e a) = 0 ↔ a ∈ AddCommGroup.torsion A
      rw [QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_torsion, AddCommGroup.mem_torsion,
        isOfFinAddOrder_iff_nsmul_eq_zero, isOfFinAddOrder_iff_nsmul_eq_zero]
      constructor
      · rintro ⟨m, hm, h⟩; exact ⟨m, hm, e.injective (by rw [map_nsmul, h, map_zero])⟩
      · rintro ⟨m, hm, h⟩; exact ⟨m, hm, by rw [← map_nsmul, h, map_zero]⟩
    have hsurj : Function.Surjective f := fun y => by
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨e.symm b, by simp [f]⟩
    exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)
  refine ⟨fun G _ _ => hPontryagin G,
    fun A _ _ => let h := hstruct A; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_, ?_⟩
  · -- Part 3: Perfect intersection pairing
    intro k
    obtain ⟨ePD⟩ := hPD k
    obtain ⟨eUCT⟩ := hUCT (n - k)
    have hA := hstruct (H (n - k))
    have hB := hstruct (H (n - k - 1))
    have : Finite (AddCommGroup.torsion (H (n - k - 1))) := hB.1
    obtain ⟨eDual⟩ := (hPontryagin (AddCommGroup.torsion (H (n - k - 1)))).1
    have hfinD : Finite (AddCommGroup.torsion (H (n - k - 1)) →+ QZ) :=
      Finite.of_equiv _ eDual.toEquiv
    obtain ⟨_, ⟨eFsplit⟩⟩ := hsplit_tors hA.2.2.1 hfinD
    obtain ⟨eHom⟩ := hA.2.2.2.1
    let eI : (H k ⧸ AddCommGroup.torsion (H k)) ≃+
        ((H (n - k) ⧸ AddCommGroup.torsion (H (n - k))) →+ ℤ) :=
      (hF_equiv (ePD.trans eUCT)).trans (eFsplit.trans eHom)
    refine ⟨eI.toAddMonoidHom, eI.bijective, ?_⟩
    obtain ⟨r, ⟨eFree⟩⟩ := hA.2.2.2.2
    let evF : (H (n - k) ⧸ AddCommGroup.torsion (H (n - k))) →+
        (((H (n - k) ⧸ AddCommGroup.torsion (H (n - k))) →+ ℤ) →+ ℤ) :=
      { toFun := fun b =>
          { toFun := fun φ => φ b
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        map_zero' := by ext φ; exact map_zero φ
        map_add' := fun b1 b2 => by ext φ; exact map_add φ b1 b2 }
    have hevF_bij : Function.Bijective evF := hev_free r eFree evF (fun _ _ => rfl)
    let preI : (((H (n - k) ⧸ AddCommGroup.torsion (H (n - k))) →+ ℤ) →+ ℤ) ≃+
        ((H k ⧸ AddCommGroup.torsion (H k)) →+ ℤ) :=
      { toFun := fun ψ => ψ.comp eI.toAddMonoidHom
        invFun := fun χ => χ.comp eI.symm.toAddMonoidHom
        left_inv := fun ψ => by ext x; simp
        right_inv := fun χ => by ext x; simp
        map_add' := fun ψ1 ψ2 => by ext x; rfl }
    have hflip : (eI.toAddMonoidHom).flip = preI.toAddMonoidHom.comp evF := by
      ext b a; rfl
    rw [hflip]
    exact preI.bijective.comp hevF_bij
  · -- Part 4: Perfect linking pairing
    intro k
    obtain ⟨ePD⟩ := hPD k
    obtain ⟨eUCT⟩ := hUCT (n - k)
    have hA := hstruct (H (n - k))
    have hB := hstruct (H (n - k - 1))
    have : Finite (AddCommGroup.torsion (H (n - k - 1))) := hB.1
    obtain ⟨⟨eDual⟩, ev, hev_eq, hev_bij⟩ := hPontryagin (AddCommGroup.torsion (H (n - k - 1)))
    have hfinD : Finite (AddCommGroup.torsion (H (n - k - 1)) →+ QZ) :=
      Finite.of_equiv _ eDual.toEquiv
    obtain ⟨⟨eTsplit⟩, _⟩ := hsplit_tors hA.2.2.1 hfinD
    let eL : AddCommGroup.torsion (H k) ≃+
        (AddCommGroup.torsion (H (n - k - 1)) →+ QZ) :=
      (hT_equiv (ePD.trans eUCT)).trans eTsplit
    refine ⟨eL.toAddMonoidHom, eL.bijective, ?_⟩
    let preL : ((AddCommGroup.torsion (H (n - k - 1)) →+ QZ) →+ QZ) ≃+
        (AddCommGroup.torsion (H k) →+ QZ) :=
      { toFun := fun ψ => ψ.comp eL.toAddMonoidHom
        invFun := fun χ => χ.comp eL.symm.toAddMonoidHom
        left_inv := fun ψ => by ext x; simp
        right_inv := fun χ => by ext x; simp
        map_add' := fun ψ1 ψ2 => by ext x; rfl }
    have hflip : (eL.toAddMonoidHom).flip = preL.toAddMonoidHom.comp ev := by
      ext b a
      exact (hev_eq b (eL a)).symm
    rw [hflip]
    exact preL.bijective.comp hev_bij

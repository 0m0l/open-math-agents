import OMAStatements.S_mo_308117
import Mathlib

/-!
Test each successive obstruction in the free module containing its cohomology.
Its coordinates vanish at every closed point by comparison, hence vanish over A.
-/

set_option maxHeartbeats 2000000 in
open AlgebraicGeometry CategoryTheory OMA.S_mo_308117 in
theorem OMA.solution : type_of% @OMA.S_mo_308117.main := by
  classical
  intro A _ _ _ _ hs X _ N j _ _ f U hp hb hd
  have hj : IsJacobsonRing A := by
    have hl : LocallyOfFiniteType (complexStructureMap A) := inferInstance
    unfold complexStructureMap at hl
    have ht : RingHom.FiniteType ((algebraMap ℂ A).comp ULift.ringEquiv.toRingHom) :=
      HasRingHomProperty.Spec_iff.mp hl
    exact ht.isJacobsonRing
  have separate {M : Type _} [AddCommGroup M] [Module A M]
      (C D : Submodule A M) (n : ℕ) (e : C →ₗ[A] (Fin n → A)) (l : (Fin n → A) →ₗ[A] C)
      (he : D.comap C.subtype ≤ LinearMap.ker e)
      (hl : ∀ z, l (e z) - z ∈ D.comap C.subtype)
      (x : M) (hx : x ∈ C) (hxI : ∀ I : Ideal A, I.IsMaximal → x ∈ D ⊔ I • C) :
      x ∈ D := by
    have ez : e ⟨x, hx⟩ = 0 := by
      funext i
      change e ⟨x, hx⟩ i ∈ (⊥ : Ideal A)
      rw [← isJacobsonRing_iff_prime_eq.mp hj ⊥ Ideal.isPrime_bot]
      apply Ideal.mem_sInf.mpr
      intro I hI
      obtain ⟨b, hb', c, hc, rfl⟩ := Submodule.mem_sup.mp
        (hxI I hI.2)
      have aux : ∃ z : C, z.val = c ∧ e z i ∈ I := by
        refine Submodule.smul_induction_on (p := fun c => ∃ z : C, z.val = c ∧ e z i ∈ I) hc ?_ ?_
        · intro a ha v hv
          refine ⟨a • (⟨v, hv⟩ : C), rfl, ?_⟩
          rw [e.map_smul, Pi.smul_apply, smul_eq_mul]
          exact I.mul_mem_right _ ha
        · intro u v hu hv
          obtain ⟨u', rfl, hu'⟩ := hu
          obtain ⟨v', rfl, hv'⟩ := hv
          refine ⟨u' + v', rfl, ?_⟩
          rw [e.map_add, Pi.add_apply]
          exact I.add_mem hu' hv'
      obtain ⟨z, rfl, hz⟩ := aux
      have hzero : e (⟨b + z.val, hx⟩ - z) = 0 := by
        apply he
        change b + z.val - z.val ∈ D
        rwa [add_sub_cancel_right]
      have heq := sub_eq_zero.mp ((e.map_sub _ _).symm.trans hzero)
      rwa [heq]
    have h := hl ⟨x, hx⟩
    rw [ez, l.map_zero] at h
    have hh := ((D.comap C.subtype)).neg_mem h
    rw [neg_sub, sub_zero] at hh
    exact hh
  have detect (p q : ℕ) (x : Cech f U p q) (hx : x ∈ cechCycles f U p q)
      (hxI : ∀ I : Ideal A, I.IsMaximal →
        x ∈ cechBoundaries f U p q ⊔ modIdeal f U I p q) :
      x ∈ cechBoundaries f U p q := by
    obtain ⟨n, e, l, he, hl⟩ := hp p q
    exact separate _ _ n e l he hl x hx fun I hI => (hb I hI p q).2 x hx (hxI I hI)
  have total (B : Type _) [CommRing B] [Algebra A B] (p : ℕ) (x : Forms A B p) :
      ∃ y, (x, y) ∈ exteriorDifferentialGraph A B p ∧
        (y, 0) ∈ exteriorDifferentialGraph A B (p + 1) := by
    have mem : x ∈ Submodule.span B (exteriorPower.ιMulti B p ''
        {a | Set.range a ⊆ Set.range (KaehlerDifferential.D A B)}) := by
      rw [exteriorPower.ιMulti_span_of_span B p _ (KaehlerDifferential.span_range_derivation A B)]
      trivial
    suffices ∀ b : B, ∃ y, (b • x, y) ∈ exteriorDifferentialGraph A B p ∧
        (y, 0) ∈ exteriorDifferentialGraph A B (p + 1) by
      simpa using this 1
    induction mem using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, rfl⟩ := hu
      choose c hc using fun i => hv (Set.mem_range_self i)
      have eq : v = KaehlerDifferential.D A B ∘ c := funext fun i => (hc i).symm
      rw [eq]
      intro b
      refine ⟨_, Submodule.subset_span (Set.mem_range_self (b, c)), ?_⟩
      have hh := Submodule.subset_span (R := A) (s := Set.range fun w : B × (Fin (p+1) → B) =>
        (w.1 • exteriorPower.ιMulti B (p+1) (KaehlerDifferential.D A B ∘ w.2),
        exteriorPower.ιMulti B (p+2) (KaehlerDifferential.D A B ∘ Fin.cons w.1 w.2)))
        (Set.mem_range_self ((1 : B), Fin.cons b c))
      have hz : exteriorPower.ιMulti B (p+2)
          (KaehlerDifferential.D A B ∘ Fin.cons (1 : B) (Fin.cons b c)) = 0 := by
        apply AlternatingMap.map_coord_zero _ (0 : Fin (p+2))
        simp
      simp only [one_smul, hz] at hh
      exact hh
    | zero =>
      intro b
      rw [smul_zero]
      exact ⟨0, (exteriorDifferentialGraph A B p).zero_mem,
        (exteriorDifferentialGraph A B (p+1)).zero_mem⟩
    | add u v _ _ hu hv =>
      intro b
      obtain ⟨y, hy, hy'⟩ := hu b
      obtain ⟨z, hz, hz'⟩ := hv b
      rw [smul_add]
      refine ⟨y + z, (exteriorDifferentialGraph A B p).add_mem hy hz, ?_⟩
      simpa using (exteriorDifferentialGraph A B (p+1)).add_mem hy' hz'
    | smul a u _ hu =>
      intro b
      rw [← mul_smul]
      exact hu _
  have horizontalTotal (p q : ℕ) (x : Cech f U p q) :
      ∃ y, horizontal f U p q x y ∧ horizontal f U (p+1) q y 0 := by
    have step (J : CechIndex N q) := @total (sections (intersection U J)) _
      (sectionAlgebra f _) p (x J)
    choose y hy hz using step
    exact ⟨y, hy, hz⟩
  have unique (B : Type _) [CommRing B] [Algebra A B] (p : ℕ) (x : Forms A B p)
      (y z : Forms A B (p+1)) (hy : (x,y) ∈ exteriorDifferentialGraph A B p)
      (hz : (x,z) ∈ exteriorDifferentialGraph A B p) : y = z := by
    let M := KaehlerDifferential A B
    let E := ExteriorAlgebra B M
    let D := KaehlerDifferential.D A B
    let i := ExteriorAlgebra.ι B (M := M)
    let d (a : B) : E := i (D a)
    have dadd (a b : B) : d (a + b) = d a + d b := by simp [d]
    have dmul (a b : B) : d (a * b) = a • d b + b • d a := by
      simp [d, Derivation.leibniz]
    have negE (v w : E) : v * -w = -(v * w) := mul_neg v w
    have invE (v : E) : - -v = v := neg_neg v
    have anti (a b : B) (t : E) : d a * (d b * t) + d b * (d a * t) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
    let T := E × E
    let _ : SMul B T := ⟨fun a t => (a • t.1, a • t.2 + d a * t.1)⟩
    have act (a : B) (t : T) : a • t = (a • t.1, a • t.2 + d a * t.1) := rfl
    let modT : Module B T := Module.ofMinimalAxioms
      (by intro a t u
          rw [act, act, act]
          change (a • (t.1 + u.1), a • (t.2 + u.2) + d a * (t.1 + u.1)) = _
          rw [smul_add, smul_add, mul_add]
          exact Prod.ext rfl (add_add_add_comm _ _ _ _))
      (by intro a b t; simp only [act, add_smul, dadd, add_mul]
          exact Prod.ext rfl (add_add_add_comm _ _ _ _))
      (by intro a b t; simp only [act, dmul, mul_smul, add_mul, smul_mul_assoc,
            mul_smul_comm, smul_add, add_assoc])
      (by intro t; rw [act]; simp [d])
    let _ : SMulCommClass B B T := ⟨fun a b t => (modT.mul_smul a b t).symm.trans
      ((congrArg (fun c : B => c • t) (mul_comm a b)).trans (modT.mul_smul b a t))⟩
    let _ : Module B T := modT
    let _ : IsScalarTower B B T := ⟨modT.mul_smul⟩
    let op (a : B) : Module.End B T := {
      toFun := fun t => (d a * t.1, -(d a * t.2))
      map_add' := by
        intro t u
        exact Prod.ext (mul_add _ _ _) (by change -(_ * (_ + _)) = -_ + -_; rw [mul_add, neg_add])
      map_smul' := by
        intro b t
        change (d a * (b • t.1), -(d a * (b • t.2 + d b * t.1))) =
          (b • (d a * t.1), b • (-(d a * t.2)) + d b * (d a * t.1))
        rw [mul_smul_comm, mul_add, mul_smul_comm, neg_add, smul_neg,
          neg_eq_of_add_eq_zero_right (anti a b t.1)] }
    let _ : Module A (Module.End B T) := Module.compHom _ (algebraMap A B)
    let _ : IsScalarTower A B (Module.End B T) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let der : Derivation A B (Module.End B T) := Derivation.mk' {
      toFun := op
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro t
        exact Prod.ext (by change d (a + b) * _ = _; rw [dadd, add_mul]; rfl)
          (by change -(d (a + b) * _) = _; rw [dadd, add_mul, neg_add]; rfl)
      map_smul' := by
        intro a b
        apply LinearMap.ext
        intro t
        change (d (a • b) * t.1, -(d (a • b) * t.2)) =
          (algebraMap A B a) • (op b t)
        rw [act, ← algebraMap_smul B a b, smul_eq_mul, dmul]
        simp [d, op] } (by
          intro a b
          apply LinearMap.ext
          intro t
          change (d (a*b) * t.1, -(d (a*b) * t.2)) =
            (a • (d b * t.1) + b • (d a * t.1),
             (a • (-(d b * t.2)) + d a * (d b * t.1)) +
             (b • (-(d a * t.2)) + d b * (d a * t.1)))
          rw [dmul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
            smul_mul_assoc, smul_mul_assoc, neg_add, smul_neg, smul_neg,
            add_add_add_comm (-(a • (d b * t.2))), anti, add_zero])
    let L := der.liftKaehlerDifferential
    have LD (a : B) : L (D a) = op a := der.liftKaehlerDifferential_comp_D _
    have square (v : M) : L v * L v = 0 := by
      have span (w : M) : w ∈ Submodule.span B (Set.range D) := by
        rw [KaehlerDifferential.span_range_derivation A B]
        trivial
      have swap (w u : M) : L w * L u + L u * L w = 0 := by
        induction span w using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ h k => rw [map_add, add_mul, mul_add, add_add_add_comm, h, k, add_zero]
        | smul _ _ _ h => rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]
        | mem w hw =>
          obtain ⟨a, rfl⟩ := hw
          induction span u using Submodule.span_induction with
          | zero => simp
          | add _ _ _ _ h k => rw [map_add, add_mul, mul_add, add_add_add_comm, h, k, add_zero]
          | smul _ _ _ h => rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]
          | mem u hu =>
            obtain ⟨b, rfl⟩ := hu
            rw [LD, LD]
            apply LinearMap.ext
            intro t
            exact Prod.ext (anti a b t.1) (by
              change -(d a * -(d b * t.2)) + -(d b * -(d a * t.2)) = 0
              simpa only [negE, invE] using anti a b t.2)
      induction span v using Submodule.span_induction with
      | zero => simp
      | add u w _ _ h k =>
        rw [map_add, add_mul, mul_add, mul_add, h, k, zero_add, add_zero, swap]
      | smul _ _ _ h => rw [map_smul, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]
      | mem v hv =>
        obtain ⟨a, rfl⟩ := hv
        rw [LD]
        apply LinearMap.ext
        intro t
        apply Prod.ext
        · change d a * (d a * t.1) = 0
          rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
        · change -(d a * -(d a * t.2)) = 0
          rw [negE, invE, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    let F : ExteriorAlgebra B M →ₐ[B] Module.End B T := ExteriorAlgebra.lift B ⟨L, square⟩
    have eval (n : ℕ) (c : Fin n → B) :
        F (ExteriorAlgebra.ιMulti B n (D ∘ c)) ((1,0) : T) =
          (ExteriorAlgebra.ιMulti B n (D ∘ c), 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply,
          show Matrix.vecTail (D ∘ c) = D ∘ (fun j => c j.succ) from rfl, ih]
        change (ExteriorAlgebra.lift B ⟨L, square⟩ (i (D (c 0)))) _ = _
        rw [ExteriorAlgebra.lift_ι_apply, LD]
        exact Prod.ext rfl (by change -(d (c 0) * (0 : E)) = 0; rw [mul_zero, neg_zero])
    have spec (w : Forms A B p × Forms A B (p+1))
        (hw : w ∈ exteriorDifferentialGraph A B p) :
        F w.1.val ((1,0) : T) = (w.1.val, w.2.val) := by
      induction hw using Submodule.span_induction with
      | zero =>
        change F 0 ((1,0) : T) = (0,0)
        rw [map_zero]
        rfl
      | add u v _ _ h k =>
        change F (u.1.val + v.1.val) ((1,0) : T) =
          (u.1.val + v.1.val, u.2.val + v.2.val)
        rw [map_add, LinearMap.add_apply, h, k]
        rfl
      | smul a u _ h =>
        change F (a • u.1.val) ((1,0) : T) = (a • u.1.val, a • u.2.val)
        rw [← algebraMap_smul B, map_smul]
        change algebraMap A B a • (F u.1.val ((1,0) : T)) = _
        rw [h, act]
        simp [d, algebraMap_smul]
      | mem w hw =>
        obtain ⟨⟨b,c⟩, rfl⟩ := hw
        change F (b • ExteriorAlgebra.ιMulti B p (D ∘ c)) ((1,0) : T) =
          (b • ExteriorAlgebra.ιMulti B p (D ∘ c), ExteriorAlgebra.ιMulti B (p+1) (D ∘ Fin.cons b c))
        rw [map_smul]
        change b • (F (ExteriorAlgebra.ιMulti B p (D ∘ c)) ((1,0) : T)) = _
        rw [eval, ExteriorAlgebra.ιMulti_succ_apply]
        rw [act]
        have tail : Matrix.vecTail (D ∘ Fin.cons b c) = D ∘ c := by
          funext j
          simp [Matrix.vecTail]
        rw [tail]
        simp only [Function.comp_apply, Fin.cons_zero, smul_zero, zero_add]
        rfl
    exact Subtype.ext (congrArg Prod.snd ((spec _ hy).symm.trans (spec (x,z) hz)))
  have hu (p q : ℕ) (x : Cech f U p q) (y z : Cech f U (p+1) q)
      (hy : horizontal f U p q x y) (hz : horizontal f U p q x z) : y = z := by
    funext J
    exact @unique (sections (intersection U J)) _ (sectionAlgebra f _) p
      (x J) (y J) (z J) (hy J) (hz J)
  choose g hg hg0 using horizontalTotal
  let d (p q : ℕ) : Cech f U p q →ₗ[A] Cech f U (p+1) q := {
    toFun := g p q
    map_add' := by
      intro x y
      apply hu _ _ _ _ _ (hg _ _ _)
      intro J
      exact Submodule.add_mem _ (hg p q x J) (hg p q y J)
    map_smul' := by
      intro a x
      apply hu _ _ _ _ _ (hg _ _ _)
      intro J
      exact Submodule.smul_mem _ a (hg p q x J) }
  have sq (p q : ℕ) (x : Cech f U p q) : d (p+1) q (d p q x) = 0 :=
    hu _ _ _ _ _ (hg _ _ _) (hg0 p q x)
  have natural (B C : Type _) [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
      (r : B →+* C) (hr : ∀ a, r (algebraMap A B a) = algebraMap A C a)
      (p : ℕ) (w : Forms A B p × Forms A B (p+1))
      (hw : w ∈ exteriorDifferentialGraph A B p) :
      (formsMap A B p r hr w.1, formsMap A B (p+1) r hr w.2) ∈
        exteriorDifferentialGraph A C p := by
    let _ : Algebra B C := r.toAlgebra
    let _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => (hr a).symm
    have calcMap (n : ℕ) (a : B) (v : Fin n → B) :
        formsMap A B n r hr (a • exteriorPower.ιMulti B n (KaehlerDifferential.D A B ∘ v)) =
          r a • exteriorPower.ιMulti C n (KaehlerDifferential.D A C ∘ (r ∘ v)) := by
      unfold formsMap
      rw [LinearMap.restrictScalars_apply, map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change a • exteriorPower.ιMulti C n (fun j =>
        KaehlerDifferential.map A A B C (KaehlerDifferential.D A B (v j))) = _
      simp only [KaehlerDifferential.map_D]
      rw [← algebraMap_smul C a]
      rfl
    induction hw using Submodule.span_induction with
    | zero =>
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
      exact (exteriorDifferentialGraph A C p).zero_mem
    | add u v _ _ h k =>
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      exact (exteriorDifferentialGraph A C p).add_mem h k
    | smul a u _ h =>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
      exact (exteriorDifferentialGraph A C p).smul_mem a h
    | mem w hw =>
      obtain ⟨⟨a,v⟩, rfl⟩ := hw
      have hh := calcMap (p+1) 1 (Fin.cons a v)
      simp only [map_one, one_smul] at hh
      have eq : r ∘ Fin.cons a v = Fin.cons (r a) (r ∘ v) := by
        funext k
        cases k using Fin.cases <;> simp
      rw [eq] at hh
      dsimp only
      rw [calcMap, hh]
      exact Submodule.subset_span (Set.mem_range_self (r a, r ∘ v))
  have rest (p : ℕ) {V W : X.Opens} (e : W ≤ V) (x : localForms f V p)
      (y : localForms f V (p+1)) (h : (x,y) ∈
        @exteriorDifferentialGraph A (sections V) _ _ (sectionAlgebra f V) p) :
      (restriction f p e x, restriction f (p+1) e y) ∈
        @exteriorDifferentialGraph A (sections W) _ _ (sectionAlgebra f W) p := by
    unfold restriction
    exact @natural (sections V) (sections W) _ _ (sectionAlgebra f V) (sectionAlgebra f W)
      _ _ p (x,y) h
  have comm (p q : ℕ) (x : Cech f U p q) :
      d p (q+1) (cechDifferential f U p q x) = cechDifferential f U (p+1) q (d p q x) := by
    apply hu _ _ _ _ _ (hg _ _ _)
    intro J
    simp only [cechDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [prod_mk_sum]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ ((-1 : A) ^ (i : ℕ))
      (rest p (intersection_face_le U J i) _ _ (hg p q x (face J i)))
  let Tail (I : Ideal A) (p q : ℕ) (x : Cech f U p q) :=
    ∃ z : ∀ a b, Cech f U a b, z p q = x ∧
      (∀ a b, p ≤ a → a + (b+1) = p+q →
        d a (b+1) (z a (b+1)) + (-1 : A) ^ (a+1) •
          cechDifferential f U (a+1) b (z (a+1) b) ∈ modIdeal f U I (a+1) (b+1)) ∧
      d (p+q) 0 (z (p+q) 0) ∈ modIdeal f U I (p+q+1) 0
  have fiber (I : Ideal A) (hi : I.IsMaximal) (p q : ℕ) (x : Cech f U p q)
      (hx : cechDifferential f U p q x ∈ modIdeal f U I p (q+1)) : Tail I p q x := by
    obtain ⟨z,h,hx',_,hh,he,ht⟩ := hd I hi p q x hx
    have eq (a b : ℕ) : d a b (z a b) = h a b := hu _ _ _ _ _ (hg _ _ _) (hh a b)
    refine ⟨z,hx',fun a b _ hab => ?_, ?_⟩
    · rw [eq]
      exact he a b hab
    · rw [eq]
      exact ht
  have plus (I : Ideal A) (p q : ℕ) (x y : Cech f U p q)
      (hx : Tail I p q x) (hy : Tail I p q y) : Tail I p q (x+y) := by
    obtain ⟨z,rfl,he,ht⟩ := hx
    obtain ⟨w,rfl,hg',hk⟩ := hy
    refine ⟨fun a b => z a b + w a b,rfl,fun a b ha hab => ?_, ?_⟩
    · rw [map_add, map_add, smul_add, add_add_add_comm]
      exact Submodule.add_mem _ (he a b ha hab) (hg' a b ha hab)
    · rw [map_add]
      exact Submodule.add_mem _ ht hk
  have sign (a : ℕ) : (-1 : A)^a * (-1 : A)^a = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have liftTail (q p : ℕ) (x : Cech f U p q)
      (hc : cechDifferential f U (p+1) q (d p q x) = 0)
      (ht : ∀ I : Ideal A, I.IsMaximal → Tail I p q x) : Tail ⊥ p q x := by
    induction q generalizing p with
    | zero =>
      have hz := detect (p+1) 0 (d p 0 x) hc (by
        intro I hi
        obtain ⟨z,he,_,hk⟩ := ht I hi
        change d p 0 (z p 0) ∈ modIdeal f U I (p+1) 0 at hk
        rw [he] at hk
        exact Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, _, hk, zero_add _⟩)
      rw [cechBoundaries, Submodule.mem_bot] at hz
      refine ⟨Function.update (fun a b => (0 : Cech f U a b)) p
        (Function.update (fun b => (0 : Cech f U p b)) 0 x), ?_, ?_, ?_⟩
      · simp
      · intro a b ha hab
        omega
      · simp [hz]
    | succ q ih =>
      have hbdy := detect (p+1) (q+1) (d p (q+1) x) hc (by
        intro I hi
        obtain ⟨z,he,hs',_⟩ := ht I hi
        have hn := hs' p q le_rfl rfl
        rw [he] at hn
        apply Submodule.mem_sup.mpr
        refine ⟨-((-1 : A)^(p+1) • cechDifferential f U (p+1) q (z (p+1) q)), ?_,
          _, hn, ?_⟩
        · rw [cechBoundaries]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨_,rfl⟩)
        · abel)
      rw [cechBoundaries] at hbdy
      obtain ⟨v,hv⟩ := hbdy
      let y := -((-1 : A)^(p+1) • v)
      have dy : cechDifferential f U (p+1) q y = -((-1 : A)^(p+1) • d p (q+1) x) := by
        unfold y
        rw [map_neg, map_smul, hv]
      have hy : d p (q+1) x + (-1 : A)^(p+1) • cechDifferential f U (p+1) q y = 0 := by
        rw [dy, smul_neg, ← mul_smul, sign, one_smul, add_neg_cancel]
      have cy : cechDifferential f U (p+2) q (d (p+1) q y) = 0 := by
        rw [← comm, dy, map_neg, map_smul, sq, smul_zero, neg_zero]
      have ty (I : Ideal A) (hi : I.IsMaximal) : Tail I (p+1) q y := by
        obtain ⟨z,he,hs',hk⟩ := ht I hi
        have hn := hs' p q le_rfl rfl
        rw [he] at hn
        have ta : Tail I (p+1) q (z (p+1) q) := by
          refine ⟨z,rfl,fun a b ha hab => hs' a b (by omega) (by omega), ?_⟩
          exact (congrArg (fun n => d n 0 (z n 0) ∈ modIdeal f U I (n+1) 0)
            (show p+(q+1) = p+1+q by omega)).mp hk
        have tb : Tail I (p+1) q (y - z (p+1) q) := by
          apply fiber I hi
          have diff {M L : Type _} [AddCommGroup M] [Module A M]
              [AddCommGroup L] [Module A L] (δ : M →ₗ[A] L) (S : Submodule A L)
              (a : A) (ha : a * a = 1) (u v : M) (t : L)
              (hu' : t + a • δ u = 0) (hv' : t + a • δ v ∈ S) : δ (u - v) ∈ S := by
            have hh := S.sub_mem (show t + a • δ u ∈ S by rw [hu']; exact S.zero_mem) hv'
            rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub] at hh
            have h := S.smul_mem a hh
            rwa [← mul_smul, ha, one_smul] at h
          exact diff (cechDifferential f U (p+1) q) (modIdeal f U I (p+1) (q+1))
            _ (sign (p+1)) y (z (p+1) q) _ hy hn
        simpa only [sub_add_cancel] using plus I _ _ _ _ tb ta
      obtain ⟨z,he,hs',hk⟩ := ih (p+1) y cy ty
      let w : ∀ a b, Cech f U a b :=
        Function.update z p (Function.update (z p) (q+1) x)
      have wp : w p (q+1) = x := by simp [w]
      have wa (a b : ℕ) (ha : p < a) : w a b = z a b := by
        unfold w
        rw [Function.update_of_ne ha.ne']
      refine ⟨w,wp,fun a b ha hab => ?_, ?_⟩
      · rw [wa (a+1) b (by omega)]
        rcases ha.eq_or_lt with rfl | hlt
        · obtain rfl : b = q := by omega
          rw [wp,he,hy]
          exact Submodule.zero_mem _
        · rw [wa _ _ hlt]
          exact hs' a b hlt (by omega)
      · rw [wa _ _ (by omega)]
        exact (congrArg (fun n => d n 0 (z n 0) ∈ modIdeal f U ⊥ (n+1) 0)
          (show p+1+q = p+(q+1) by omega)).mp hk
  intro p q x hx
  simp [modIdeal] at hx
  obtain ⟨z,he,hs',hk⟩ := liftTail q p x (by rw [← comm,hx,map_zero])
    (fun I hi => fiber I hi p q x (by rw [hx]; exact Submodule.zero_mem _))
  let w : ∀ a b, Cech f U a b := fun a b => if p ≤ a then z a b else 0
  refine ⟨w,fun a b => d a b (w a b), by simp [w,he], ?_, fun a b => hg a b _, ?_, ?_⟩
  · intro a b ha
    simp [w,ha.not_ge]
  · intro a b hab
    by_cases ha : p ≤ a
    · simpa only [w, if_pos ha, if_pos (show p ≤ a+1 by omega)] using hs' a b ha hab
    · by_cases ha' : p = a+1
      · subst p
        obtain rfl : b = q := by omega
        simp [w,he,hx]
      · simp [w,ha,show ¬ p ≤ a+1 by omega]
  · simpa only [w, if_pos (Nat.le_add_right p q)] using hk

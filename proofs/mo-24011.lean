import OMAStatements.S_mo_24011

/-!
# Proof of MathOverflow #24011: Splitting Obstruction in Fibered Categories

Complete proof of all three parts of `OMA.S_mo_24011.main`:
1. **Cloven Fibration 2-Cocycle Law**: Using cartesian factorization `K.fact` and
   uniqueness `K.fact_uniq`, the five canonical vertical comparison morphisms satisfy
   `α_{h∘g, f} ∘ pull_f(α_{h, g}) = α_{h, g∘f} ∘ α_{g, f}`.
2. **Exact `H²(Q, A)` Obstruction**: For any abelian group extension `E`, the section
   defect `c(q₁, q₂) ∈ A` satisfies the 2-cocycle identity by associativity in `G`,
   and `HasSplitting E ↔ IsTwoCoboundary E c`.
3. **Concrete Witness (`ℤ/4 → ℤ/2`)**: Explicit `z4Ext : AbelianGrpExt z2Ab z4Grp z2Grp`
   with `¬ HasSplitting z4Ext`.
-/

namespace OMA.P_mo_24011

open OMA.S_mo_24011

/-! ### Part 1: Cloven Fibration 2-Cocycle Associativity Law -/

private lemma comp_heq {C : SmallCat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂} (hg : HEq g₁ g₂)
    {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂} (hf : HEq f₁ f₂) :
    HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
  subst hX; subst hY; subst hZ; cases hg; cases hf; rfl

private lemma eqRec_heq {α : Type} {P : α → Type} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private lemma cloven_cocycle_law (F C : SmallCat) (p : CatFunctor F C)
    (K : ClovenFibration F C p) {W X Y : C.Obj} (z : F.Obj)
    (h : C.Hom Y (p.obj z)) (g : C.Hom X Y) (f : C.Hom W X) :
    let z1 := K.pull z h
    let h1 : C.Hom X (p.obj z1) := (K.pull_proj z h).symm ▸ g
    let z2 := K.pull z1 h1
    let f2 : C.Hom W (p.obj z2) := (K.pull_proj z1 h1).symm ▸ f
    let z3 := K.pull z2 f2
    let gh : C.Hom X (p.obj z) := C.comp h g
    let zgh := K.pull z gh
    let fgh : C.Hom W (p.obj zgh) := (K.pull_proj z gh).symm ▸ f
    let z3' := K.pull zgh fgh
    let gf : C.Hom W Y := C.comp g f
    let gf1 : C.Hom W (p.obj z1) := (K.pull_proj z h).symm ▸ gf
    let z3'' := K.pull z1 gf1
    let hgf : C.Hom W (p.obj z) := C.comp h gf
    let ztot := K.pull z hgf
    ∃ (α_hg : F.Hom z2 zgh) (α_hg_f : F.Hom z3' ztot)
      (α_gf : F.Hom z3 z3'') (α_h_gf : F.Hom z3'' ztot)
      (pull_f_αhg : F.Hom z3 z3'),
      HEq (p.map α_hg) (C.id X) ∧
      HEq (p.map α_hg_f) (C.id W) ∧
      HEq (p.map α_gf) (C.id W) ∧
      HEq (p.map α_h_gf) (C.id W) ∧
      HEq (p.map pull_f_αhg) (C.id W) ∧
      F.comp (K.lift z gh) α_hg = F.comp (K.lift z h) (K.lift z1 h1) ∧
      F.comp (K.lift z hgf) α_hg_f = F.comp (K.lift z gh) (K.lift zgh fgh) ∧
      F.comp (K.lift z1 gf1) α_gf = F.comp (K.lift z1 h1) (K.lift z2 f2) ∧
      F.comp (K.lift z hgf) α_h_gf = F.comp (K.lift z h) (K.lift z1 gf1) ∧
      F.comp (K.lift zgh fgh) pull_f_αhg = F.comp α_hg (K.lift z2 f2) ∧
      F.comp α_hg_f pull_f_αhg = F.comp α_h_gf α_gf := by
  intro z1 h1 z2 f2 z3 gh zgh fgh z3' gf gf1 z3'' hgf ztot
  have hp_hg : HEq (p.map (F.comp (K.lift z h) (K.lift z1 h1))) gh := by
    rw [p.map_comp]
    exact comp_heq (K.pull_proj z1 h1) (K.pull_proj z h) rfl
      (K.lift_proj z h) ((K.lift_proj z1 h1).trans (eqRec_heq _ g))
  let α_hg : F.Hom z2 zgh := K.fact gh (K.pull_proj z1 h1) (F.comp (K.lift z h) (K.lift z1 h1)) hp_hg
  have hα_hg_p := K.fact_proj gh (K.pull_proj z1 h1) _ hp_hg
  have hα_hg_c := K.fact_comm gh (K.pull_proj z1 h1) _ hp_hg

  have hp_hg_f : HEq (p.map (F.comp (K.lift z gh) (K.lift zgh fgh))) hgf := by
    rw [p.map_comp]
    exact (comp_heq (K.pull_proj zgh fgh) (K.pull_proj z gh) rfl
      (K.lift_proj z gh) ((K.lift_proj zgh fgh).trans (eqRec_heq _ f))).trans
      (by rw [C.assoc])
  let α_hg_f : F.Hom z3' ztot :=
    K.fact hgf (K.pull_proj zgh fgh) (F.comp (K.lift z gh) (K.lift zgh fgh)) hp_hg_f
  have hα_hg_f_p := K.fact_proj hgf (K.pull_proj zgh fgh) _ hp_hg_f
  have hα_hg_f_c := K.fact_comm hgf (K.pull_proj zgh fgh) _ hp_hg_f

  have hp_gf : HEq (p.map (F.comp (K.lift z1 h1) (K.lift z2 f2))) gf1 := by
    rw [p.map_comp]
    exact (comp_heq (K.pull_proj z2 f2) (K.pull_proj z1 h1) (K.pull_proj z h)
      ((K.lift_proj z1 h1).trans (eqRec_heq _ g))
      ((K.lift_proj z2 f2).trans (eqRec_heq _ f))).trans (eqRec_heq _ gf).symm
  let α_gf : F.Hom z3 z3'' := K.fact gf1 (K.pull_proj z2 f2) (F.comp (K.lift z1 h1) (K.lift z2 f2)) hp_gf
  have hα_gf_p := K.fact_proj gf1 (K.pull_proj z2 f2) _ hp_gf
  have hα_gf_c := K.fact_comm gf1 (K.pull_proj z2 f2) _ hp_gf

  have hp_h_gf : HEq (p.map (F.comp (K.lift z h) (K.lift z1 gf1))) hgf := by
    rw [p.map_comp]
    exact comp_heq (K.pull_proj z1 gf1) (K.pull_proj z h) rfl
      (K.lift_proj z h) ((K.lift_proj z1 gf1).trans (eqRec_heq _ gf))
  let α_h_gf : F.Hom z3'' ztot :=
    K.fact hgf (K.pull_proj z1 gf1) (F.comp (K.lift z h) (K.lift z1 gf1)) hp_h_gf
  have hα_h_gf_p := K.fact_proj hgf (K.pull_proj z1 gf1) _ hp_h_gf
  have hα_h_gf_c := K.fact_comm hgf (K.pull_proj z1 gf1) _ hp_h_gf

  have hp_pull : HEq (p.map (F.comp α_hg (K.lift z2 f2))) fgh := by
    rw [p.map_comp]
    exact (comp_heq (K.pull_proj z2 f2) (K.pull_proj z1 h1) (K.pull_proj z gh)
      hα_hg_p ((K.lift_proj z2 f2).trans (eqRec_heq _ f))).trans
      (by rw [C.id_comp]; exact (eqRec_heq _ f).symm)
  let pull_f_αhg : F.Hom z3 z3' :=
    K.fact fgh (K.pull_proj z2 f2) (F.comp α_hg (K.lift z2 f2)) hp_pull
  have hpull_p := K.fact_proj fgh (K.pull_proj z2 f2) _ hp_pull
  have hpull_c := K.fact_comm fgh (K.pull_proj z2 f2) _ hp_pull

  refine ⟨α_hg, α_hg_f, α_gf, α_h_gf, pull_f_αhg,
    hα_hg_p, hα_hg_f_p, hα_gf_p, hα_h_gf_p, hpull_p,
    hα_hg_c, hα_hg_f_c, hα_gf_c, hα_h_gf_c, hpull_c, ?_⟩
  let totMap : F.Hom z3 z := F.comp (K.lift z h) (F.comp (K.lift z1 h1) (K.lift z2 f2))
  have htot_p : HEq (p.map totMap) hgf := by
    dsimp [totMap]; rw [p.map_comp, p.map_comp]
    exact comp_heq (K.pull_proj z2 f2) (K.pull_proj z h) rfl (K.lift_proj z h)
      (comp_heq (K.pull_proj z2 f2) (K.pull_proj z1 h1) (K.pull_proj z h)
        ((K.lift_proj z1 h1).trans (eqRec_heq _ g))
        ((K.lift_proj z2 f2).trans (eqRec_heq _ f)))
  have hlhs_p : HEq (p.map (F.comp α_hg_f pull_f_αhg)) (C.id W) := by
    rw [p.map_comp]
    exact (comp_heq (K.pull_proj z2 f2) (K.pull_proj zgh fgh) (K.pull_proj z hgf)
      hα_hg_f_p hpull_p).trans (by rw [C.id_comp])
  have hrhs_p : HEq (p.map (F.comp α_h_gf α_gf)) (C.id W) := by
    rw [p.map_comp]
    exact (comp_heq (K.pull_proj z2 f2) (K.pull_proj z1 gf1) (K.pull_proj z hgf)
      hα_h_gf_p hα_gf_p).trans (by rw [C.id_comp])
  have hlhs_c : F.comp (K.lift z hgf) (F.comp α_hg_f pull_f_αhg) = totMap := by
    rw [← F.assoc, hα_hg_f_c, F.assoc, hpull_c, ← F.assoc, hα_hg_c, F.assoc]
  have hrhs_c : F.comp (K.lift z hgf) (F.comp α_h_gf α_gf) = totMap := by
    rw [← F.assoc, hα_h_gf_c, F.assoc, hα_gf_c]
  exact (K.fact_uniq hgf (K.pull_proj z2 f2) totMap htot_p _ hlhs_p hlhs_c).trans
    (K.fact_uniq hgf (K.pull_proj z2 f2) totMap htot_p _ hrhs_p hrhs_c).symm

/-! ### Part 2: Exact `H²(Q, A)` Splitting Obstruction for Abelian Group Extensions -/

private lemma grp_mul_right_cancel {G : Grp} {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun t => G.mul t (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private lemma grpHom_map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  exact grp_mul_right_cancel (h.symm.trans (H.one_mul _).symm)

private lemma grpHom_map_inv {G H : Grp} (f : GrpHom G H) (x : G.Carrier) :
    f.toFun (G.inv x) = H.inv (f.toFun x) := by
  have h : H.mul (f.toFun (G.inv x)) (f.toFun x) = H.one := by
    rw [← f.map_mul, G.inv_mul, grpHom_map_one]
  exact grp_mul_right_cancel (h.trans (H.inv_mul (f.toFun x)).symm)

private lemma abelian_ext_obstruction (A : AbGrp) (G Q : Grp) (E : AbelianGrpExt A G Q) :
    ∃ c : Q.Carrier → Q.Carrier → A.Carrier,
      (∀ q₁ q₂, G.mul (E.sec q₁) (E.sec q₂) = G.mul (E.incl (c q₁ q₂)) (E.sec (Q.mul q₁ q₂))) ∧
      IsTwoCocycle E c ∧
      (HasSplitting E ↔ IsTwoCoboundary E c) := by
  have hdef : ∀ q₁ q₂, ∃ a : A.Carrier,
      G.mul (E.sec q₁) (E.sec q₂) = G.mul (E.incl a) (E.sec (Q.mul q₁ q₂)) := fun q₁ q₂ => by
    have hp : E.proj.toFun (G.mul (G.mul (E.sec q₁) (E.sec q₂)) (G.inv (E.sec (Q.mul q₁ q₂)))) =
        Q.one := by
      rw [E.proj.map_mul, E.proj.map_mul, grpHom_map_inv, E.proj_sec, E.proj_sec, E.proj_sec,
        Q.mul_inv]
    rcases E.ker_exact _ hp with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [ha, G.mul_assoc, G.inv_mul, G.mul_one]
  let c : Q.Carrier → Q.Carrier → A.Carrier := fun q₁ q₂ => Classical.choose (hdef q₁ q₂)
  have hc : ∀ q₁ q₂, G.mul (E.sec q₁) (E.sec q₂) = G.mul (E.incl (c q₁ q₂)) (E.sec (Q.mul q₁ q₂)) :=
    fun q₁ q₂ => Classical.choose_spec (hdef q₁ q₂)
  refine ⟨c, hc, ?_, ?_⟩
  · -- 2-cocycle identity
    intro q₁ q₂ q₃
    have h1 : G.mul (E.sec q₁) (G.mul (E.sec q₂) (E.sec q₃)) =
        G.mul (E.incl (A.add (E.act q₁ (c q₂ q₃)) (c q₁ (Q.mul q₂ q₃))))
          (E.sec (Q.mul q₁ (Q.mul q₂ q₃))) := by
      rw [hc q₂ q₃, ← G.mul_assoc, E.act_conj, G.mul_assoc, hc q₁ (Q.mul q₂ q₃),
        ← G.mul_assoc, ← E.incl_add]
    have h2 : G.mul (G.mul (E.sec q₁) (E.sec q₂)) (E.sec q₃) =
        G.mul (E.incl (A.add (c q₁ q₂) (c (Q.mul q₁ q₂) q₃)))
          (E.sec (Q.mul (Q.mul q₁ q₂) q₃)) := by
      rw [hc q₁ q₂, G.mul_assoc, hc (Q.mul q₁ q₂) q₃, ← G.mul_assoc, ← E.incl_add]
    rw [G.mul_assoc] at h2
    rw [Q.mul_assoc] at h2
    exact E.incl_inj _ _ (grp_mul_right_cancel (h1.symm.trans h2))
  · -- `HasSplitting E ↔ IsTwoCoboundary E c`
    constructor
    · rintro ⟨s, hs⟩
      have hb_ex : ∀ q, ∃ a : A.Carrier, s.toFun q = G.mul (E.incl a) (E.sec q) := fun q => by
        have hp : E.proj.toFun (G.mul (s.toFun q) (G.inv (E.sec q))) = Q.one := by
          rw [E.proj.map_mul, grpHom_map_inv, hs, E.proj_sec, Q.mul_inv]
        rcases E.ker_exact _ hp with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rw [ha, G.mul_assoc, G.inv_mul, G.mul_one]
      let b : Q.Carrier → A.Carrier := fun q => Classical.choose (hb_ex q)
      have hb : ∀ q, s.toFun q = G.mul (E.incl (b q)) (E.sec q) :=
        fun q => Classical.choose_spec (hb_ex q)
      refine ⟨b, fun q₁ q₂ => ?_⟩
      have hmul : G.mul (s.toFun q₁) (s.toFun q₂) = s.toFun (Q.mul q₁ q₂) := (s.map_mul q₁ q₂).symm
      rw [hb q₁, hb q₂, hb (Q.mul q₁ q₂)] at hmul
      have hstep : G.mul (G.mul (E.incl (b q₁)) (E.sec q₁)) (G.mul (E.incl (b q₂)) (E.sec q₂)) =
          G.mul (E.incl (A.add (c q₁ q₂) (A.add (b q₁) (E.act q₁ (b q₂)))))
            (E.sec (Q.mul q₁ q₂)) := by
        rw [G.mul_assoc, ← G.mul_assoc (E.sec q₁), E.act_conj, G.mul_assoc, hc q₁ q₂,
          ← G.mul_assoc, ← G.mul_assoc, ← E.incl_add, ← E.incl_add, A.add_comm (c q₁ q₂)]
      exact E.incl_inj _ _ (grp_mul_right_cancel (hstep.symm.trans hmul))
    · rintro ⟨b, hb⟩
      refine ⟨{
        toFun := fun q => G.mul (E.incl (b q)) (E.sec q)
        map_mul := fun q₁ q₂ => by
          have hstep : G.mul (G.mul (E.incl (b q₁)) (E.sec q₁)) (G.mul (E.incl (b q₂)) (E.sec q₂)) =
              G.mul (E.incl (A.add (c q₁ q₂) (A.add (b q₁) (E.act q₁ (b q₂)))))
                (E.sec (Q.mul q₁ q₂)) := by
            rw [G.mul_assoc, ← G.mul_assoc (E.sec q₁), E.act_conj, G.mul_assoc, hc q₁ q₂,
              ← G.mul_assoc, ← G.mul_assoc, ← E.incl_add, ← E.incl_add, A.add_comm (c q₁ q₂)]
          rw [← hb q₁ q₂]
          exact hstep.symm
      }, fun q => by rw [E.proj.map_mul, E.proj_incl, E.proj_sec, Q.one_mul]⟩

/-! ### Part 3: Concrete Non-Splitting Central Extension `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` -/

private def z4Ext : AbelianGrpExt z2Ab z4Grp z2Grp where
  incl := fun (b : Bool) => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩
  incl_zero := rfl
  incl_add := fun (a b : Bool) => by cases a <;> cases b <;> rfl
  incl_inj := fun (a b : Bool) h => by
    cases a <;> cases b <;> first | rfl | exact False.elim (by cases h)
  proj :=
    { toFun := fun x => x.val % 2 == 1
      map_mul := fun a b => by
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
        have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
        rcases ha' with rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl <;> (dsimp [z4Grp, z2Grp]; rfl) }
  proj_incl := fun (a : Bool) => by cases a <;> rfl
  ker_exact := fun g hg => by
    rcases g with ⟨g, hg'⟩
    have hcases : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · dsimp [z2Grp] at hg; exact False.elim (Bool.noConfusion hg)
    · exact ⟨true, rfl⟩
    · dsimp [z2Grp] at hg; exact False.elim (Bool.noConfusion hg)
  sec := fun (q : Bool) => if q then ⟨1, by decide⟩ else ⟨0, by decide⟩
  proj_sec := fun (q : Bool) => by cases q <;> rfl
  act _ a := a
  act_conj := fun (q a : Bool) => by cases q <;> cases a <;> rfl
  act_add _ _ _ := rfl
  act_mul _ _ _ := rfl

private lemma z4_no_splitting : ¬ HasSplitting z4Ext := by
  rintro ⟨s, hs⟩
  have h1 : z4Ext.proj.toFun (s.toFun true) = true := hs true
  have h0 : s.toFun false = ⟨0, by decide⟩ := grpHom_map_one s
  have hsq : z4Grp.mul (s.toFun true) (s.toFun true) = ⟨0, by decide⟩ :=
    (s.map_mul (true : z2Grp.Carrier) (true : z2Grp.Carrier)).symm.trans h0
  rcases h : s.toFun true with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [h] at h1; dsimp [z4Ext] at h1; exact Bool.noConfusion h1
  · rw [h] at hsq; have hval := congrArg Fin.val hsq; dsimp [z4Grp] at hval; omega
  · rw [h] at h1; dsimp [z4Ext] at h1; exact Bool.noConfusion h1
  · rw [h] at hsq; have hval := congrArg Fin.val hsq; dsimp [z4Grp] at hval; omega

end OMA.P_mo_24011

open OMA.S_mo_24011 OMA.P_mo_24011 in
theorem OMA.solution : type_of% @OMA.S_mo_24011.main :=
  ⟨cloven_cocycle_law, abelian_ext_obstruction, ⟨z4Ext, z4_no_splitting⟩⟩

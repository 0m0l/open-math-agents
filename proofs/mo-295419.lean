import OMAStatements.S_mo_295419

namespace OMA.S_mo_295419.Helper

open scoped TensorProduct

universe u

section Modules

variable {R : Type u} [Ring R]
variable {I X Y Z : Type u}
variable [AddCommGroup I] [Module R I]
variable [AddCommGroup X] [Module R X]
variable [AddCommGroup Y] [Module R Y]
variable [AddCommGroup Z] [Module R Z]

private theorem zero_on_range (f : Y →ₗ[R] Z) (g : Z →ₗ[R] X)
    (h : f.range = g.ker) (y : Y) : g (f y) = 0 :=
  LinearMap.mem_ker.mp (h ▸ LinearMap.mem_range_self f y)

private theorem section_of_retraction (f : Y →ₗ[R] Z) (g : Z →ₗ[R] X)
    (hg : Function.Surjective g) (hfg : f.range = g.ker)
    (r : Z →ₗ[R] Y) (hr : ∀ y, r (f y) = y) :
    ∃ s : X →ₗ[R] Z, ∀ x, g (s x) = x := by
  let p := g.prod r
  have hp : Function.Bijective p := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      have hgz : g z = 0 := congrArg Prod.fst hz
      have hrz : r z = 0 := congrArg Prod.snd hz
      have hz' : z ∈ f.range := hfg.symm ▸ LinearMap.mem_ker.mpr hgz
      obtain ⟨y, rfl⟩ := hz'
      rw [hr] at hrz
      rw [hrz, map_zero]
    · rintro ⟨x, y⟩
      obtain ⟨z, rfl⟩ := hg x
      refine ⟨z + f (y - r z), Prod.ext ?_ ?_⟩
      · change g (z + f (y - r z)) = g z
        rw [map_add, zero_on_range f g hfg, add_zero]
      · change r (z + f (y - r z)) = y
        rw [map_add, hr, add_sub_cancel]
  let e := LinearEquiv.ofBijective p hp
  refine ⟨e.symm.toLinearMap.comp (LinearMap.inl R X Y), fun x => ?_⟩
  exact congrArg Prod.fst (e.apply_symm_apply (x, 0))

private theorem retraction_of_section (f : Y →ₗ[R] Z) (g : Z →ₗ[R] X)
    (hf : Function.Injective f) (hfg : f.range = g.ker)
    (s : X →ₗ[R] Z) (hs : ∀ x, g (s x) = x) :
    ∃ r : Z →ₗ[R] Y, ∀ y, r (f y) = y := by
  let d : Z →ₗ[R] Z := LinearMap.id - s.comp g
  have hd (z : Z) : d z ∈ f.range := by
    rw [hfg, LinearMap.mem_ker]
    change g (z - s (g z)) = 0
    rw [map_sub, hs, sub_self]
  let e := LinearEquiv.ofInjective f hf
  let r := e.symm.toLinearMap.comp (d.codRestrict f.range hd)
  refine ⟨r, fun y => hf ?_⟩
  calc
    f (r (f y)) = d (f y) := congrArg Subtype.val
      (e.apply_symm_apply (d.codRestrict f.range hd (f y)))
    _ = f y := by
      change f y - s (g (f y)) = f y
      rw [zero_on_range f g hfg, map_zero, sub_zero]

private theorem ext_of_retractions
    (h : ∀ (W : Type u) [AddCommGroup W] [Module R W]
      (j : I →ₗ[R] W) (p : W →ₗ[R] X), Function.Injective j →
      Function.Surjective p → j.range = p.ker →
      ∃ r : W →ₗ[R] I, ∀ x, r (j x) = x) :
    isExtZero R I X := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  let d : Y →ₗ[R] I × Z := α.prod (-f)
  let Q := d.range
  let j : I →ₗ[R] (I × Z) ⧸ Q := Q.mkQ.comp (LinearMap.inl R I Z)
  let t : Z →ₗ[R] (I × Z) ⧸ Q := Q.mkQ.comp (LinearMap.inr R I Z)
  have he (y : Y) : j (α y) = t (f y) := by
    apply sub_eq_zero.mp
    change Q.mkQ (α y, 0) - Q.mkQ (0, f y) = 0
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨y, by simp [d]⟩
  let v : I × Z →ₗ[R] X := g.comp (LinearMap.snd R I Z)
  let p := Q.liftQ v (by
    rintro _ ⟨y, rfl⟩
    change g (-f y) = 0
    rw [map_neg, zero_on_range f g hfg, neg_zero])
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change Q.mkQ (x, 0) = 0 at hx
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hx
    obtain ⟨y, hy⟩ := hx
    have hfy : -f y = 0 := congrArg Prod.snd hy
    have hy0 : y = 0 := hf (by simpa using hfy)
    have hαy : α y = x := congrArg Prod.fst hy
    simpa [hy0] using hαy.symm
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨z, rfl⟩ := hg x
    exact ⟨t z, rfl⟩
  have hjp : j.range = p.ker := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      change g 0 = 0
      exact map_zero g
    · intro hw
      obtain ⟨⟨x, z⟩, rfl⟩ := Q.mkQ_surjective w
      have hz : z ∈ f.range := hfg.symm ▸ (show z ∈ g.ker from hw)
      obtain ⟨y, rfl⟩ := hz
      refine ⟨x + α y, ?_⟩
      rw [map_add, he]
      change Q.mkQ (x, 0) + Q.mkQ (0, f y) = Q.mkQ (x, f y)
      rw [← map_add]
      simp
  obtain ⟨r, hr⟩ := h _ j p hj hp hjp
  refine ⟨r.comp t, LinearMap.ext fun y => ?_⟩
  change r (t (f y)) = α y
  rw [← he, hr]

private theorem ext_directSummand (R I X X' : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    (hds : isDirectSummand R X X') (hx' : isExtZero R I X') : isExtZero R I X := by
  obtain ⟨s, r, hrs⟩ := hds
  intro Y Z _ _ _ _ f g hf hg hfg α
  let P := LinearMap.ker (g.comp (LinearMap.fst R Z X') - r.comp (LinearMap.snd R Z X'))
  have hmem (z : Z) (x : X') : (z, x) ∈ P ↔ g z = r x := by
    change g z - r x = 0 ↔ _
    exact sub_eq_zero
  let f' := ((LinearMap.inl R Z X').comp f).codRestrict P
    (fun y => (hmem (f y) 0).mpr (by rw [zero_on_range f g hfg, map_zero]))
  let g' := (LinearMap.snd R Z X').comp P.subtype
  have hf' : Function.Injective f' := fun _ _ h =>
    hf (congrArg (fun w : P => w.val.1) h)
  have hg' : Function.Surjective g' := by
    intro x
    obtain ⟨z, hz⟩ := hg (r x)
    exact ⟨⟨(z, x), (hmem z x).mpr hz⟩, rfl⟩
  have hfg' : f'.range = g'.ker := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hw
      have hw₂ : w.val.2 = 0 := hw
      have hw₁ : g w.val.1 = 0 := by
        have h := (hmem w.val.1 w.val.2).mp w.property
        rwa [hw₂, map_zero] at h
      have hw' : w.val.1 ∈ f.range := hfg.symm ▸ LinearMap.mem_ker.mpr hw₁
      obtain ⟨y, hy⟩ := hw'
      exact ⟨y, Subtype.ext (Prod.ext hy hw₂.symm)⟩
  obtain ⟨β, hβ⟩ := hx' Y P f' g' hf' hg' hfg' α
  let σ := ((LinearMap.id : Z →ₗ[R] Z).prod (s.comp g)).codRestrict P (fun z =>
    (hmem z (s (g z))).mpr (LinearMap.congr_fun hrs (g z)).symm)
  refine ⟨β.comp σ, LinearMap.ext fun y => ?_⟩
  have hσ : σ (f y) = f' y := by
    apply Subtype.ext
    change (f y, s (g (f y))) = (f y, 0)
    rw [zero_on_range f g hfg, map_zero]
  change β (σ (f y)) = α y
  rw [hσ]
  exact LinearMap.congr_fun hβ y

private theorem ext_extension (R I X₁ X₂ X₃ : Type u) [Ring R]
    [AddCommGroup I] [Module R I] [AddCommGroup X₁] [Module R X₁]
    [AddCommGroup X₂] [Module R X₂] [AddCommGroup X₃] [Module R X₃]
    (i : X₁ →ₗ[R] X₂) (p : X₂ →ₗ[R] X₃)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : i.range = p.ker)
    (hx₁ : isExtZero R I X₁) (hx₃ : isExtZero R I X₃) : isExtZero R I X₂ := by
  intro Y Z _ _ _ _ f g hf hg hfg α
  let K := (p.comp g).ker
  let f₁ := f.codRestrict K (fun y => show p (g (f y)) = 0 by
    rw [zero_on_range f g hfg, map_zero])
  let e := LinearEquiv.ofInjective i hi
  let g₁ := e.symm.toLinearMap.comp ((g.comp K.subtype).codRestrict i.range (fun z =>
    hip.symm ▸ (show g z.val ∈ p.ker from z.property)))
  have he (z : K) : i (g₁ z) = g z.val :=
    congrArg Subtype.val (e.apply_symm_apply ((g.comp K.subtype).codRestrict i.range _ z))
  have hg₁ : Function.Surjective g₁ := by
    intro x
    obtain ⟨z, hz⟩ := hg (i x)
    have hzK : z ∈ K := show p (g z) = 0 by rw [hz, zero_on_range i p hip]
    exact ⟨⟨z, hzK⟩, hi ((he ⟨z, hzK⟩).trans hz)⟩
  have hfg₁ : f₁.range = g₁.ker := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply hi
      rw [he, map_zero]
      exact zero_on_range f g hfg y
    · intro hz
      have hz' : g z.val = 0 := by rw [← he, LinearMap.mem_ker.mp hz, map_zero]
      have hzr : z.val ∈ f.range := hfg.symm ▸ LinearMap.mem_ker.mpr hz'
      obtain ⟨y, hy⟩ := hzr
      exact ⟨y, Subtype.ext hy⟩
  obtain ⟨γ, hγ⟩ := hx₁ Y K f₁ g₁ (fun _ _ h => hf (congrArg Subtype.val h)) hg₁ hfg₁ α
  obtain ⟨β, hβ⟩ := hx₃ K Z K.subtype (p.comp g) Subtype.val_injective
    (hp.comp hg) (Submodule.range_subtype K) γ
  refine ⟨β, LinearMap.ext fun y => ?_⟩
  exact (LinearMap.congr_fun hβ (f₁ y)).trans (LinearMap.congr_fun hγ y)

private theorem ext_subsingleton (R I X : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] [Subsingleton X] : isExtZero R I X := by
  intro Y Z _ _ _ _ f g hf _ hfg α
  have hker : g.ker = ⊤ := by
    ext z
    simp [Subsingleton.elim (g z) 0]
  let e := LinearEquiv.ofBijective f ⟨hf, LinearMap.range_eq_top.mp (hfg.trans hker)⟩
  exact ⟨α.comp e.symm.toLinearMap, LinearMap.ext fun y => congrArg α (e.symm_apply_apply y)⟩

private theorem ext_filtration (R I X : Type u) [Ring R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] (m : ℕ) (F : Fin (m + 1) → Submodule R X)
    (h0 : F 0 = ⊥) (hm : F ⟨m, Nat.lt_succ_self m⟩ = ⊤) (hMono : Monotone F)
    (hQ : ∀ r : Fin m, isExtZero R I (F r.succ ⧸ (F r.castSucc).comap (F r.succ).subtype)) :
    isExtZero R I X := by
  have hrec : ∀ k (hk : k ≤ m), isExtZero R I (F ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change isExtZero R I (F 0)
      rw [h0]
      exact ext_subsingleton R I _
    | succ k ih =>
      intro hk
      let r : Fin m := ⟨k, hk⟩
      have hle : F r.castSucc ≤ F r.succ := hMono (Fin.mk_le_mk.mpr (Nat.le_succ k))
      let Q := (F r.castSucc).comap (F r.succ).subtype
      exact ext_extension R I _ _ _ (Submodule.inclusion hle) Q.mkQ
        (Submodule.inclusion_injective hle) Q.mkQ_surjective
        (by simpa only [Submodule.ker_mkQ] using
          Submodule.range_inclusion (F r.castSucc) (F r.succ) hle)
        (ih (Nat.le_of_succ_le hk)) (hQ r)
  have htop : isExtZero R I (⊤ : Submodule R X) := by
    rw [← hm]
    exact hrec m (le_refl m)
  let e : (⊤ : Submodule R X) ≃ₗ[R] X := Submodule.topEquiv
  exact ext_directSummand R I X _ ⟨e.symm.toLinearMap, e.toLinearMap,
    LinearMap.ext e.apply_symm_apply⟩ htop

end Modules

section Tensor

variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

private theorem tensor_comm {W : Type u} [AddCommGroup W] [Module (A ⊗[k] B) W]
    (a : A) (b : B) (w : W) :
    (a ⊗ₜ[k] (1 : B)) • ((1 : A) ⊗ₜ[k] b) • w =
      ((1 : A) ⊗ₜ[k] b) • (a ⊗ₜ[k] (1 : B)) • w := by
  simp only [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def restrict_map {R S U V : Type u} [Ring R] [Ring S]
    [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
    (r : S →+* R) (f : U →ₗ[R] V) :
    letI : Module S U := Module.compHom U r
    letI : Module S V := Module.compHom V r
    U →ₗ[S] V := by
  letI : Module S U := Module.compHom U r
  letI : Module S V := Module.compHom V r
  exact { toFun := f, map_add' := f.map_add, map_smul' := fun a x => f.map_smul (r a) x }

private def postcomp {N U V : Type u} [AddCommGroup N] [Module B N]
    [AddCommGroup U] [Module B U] [Module A U] [SMulCommClass B A U]
    [AddCommGroup V] [Module B V] [Module A V] [SMulCommClass B A V]
    (f : U →ₗ[B] V) (hf : ∀ (a : A) x, f (a • x) = a • f x) :
    (N →ₗ[B] U) →ₗ[A] (N →ₗ[B] V) where
  toFun h := f.comp h
  map_add' h h' := LinearMap.ext fun n => f.map_add (h n) (h' n)
  map_smul' a h := LinearMap.ext fun n => hf a (h n)

private theorem pure
    (I : Type u) [AddCommGroup I] [Module (A ⊗[k] B) I]
    (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module k M] [IsScalarTower k A M]
    [Module B N] [Module k N] [IsScalarTower k B N]
    [Module (A ⊗[k] B) (M ⊗[k] N)]
    (hmn : ∀ (a : A) (b : B) (m : M) (n : N),
      (a ⊗ₜ[k] b) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n))
    (hB : letI : Module B I :=
        Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
      isInjectiveMod B I)
    (hA : isHomAInjective k A B I N) : isExtZero (A ⊗[k] B) I (M ⊗[k] N) := by
  suffices h : ∀ (T : Type u) [AddCommGroup T] [Module (A ⊗[k] B) T],
      (M ⊗[k] N ≃ₗ[A ⊗[k] B] T) → isExtZero (A ⊗[k] B) I T from
    h _ (LinearEquiv.refl _ _)
  intro T _ _ e
  apply ext_of_retractions
  intro Z _ _ f g hf hg hfg
  let l := Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)
  let r := (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  let _ : Module B I := Module.compHom I r
  let _ : Module B Z := Module.compHom Z r
  let _ : Module B T := Module.compHom T r
  let _ : Module A I := Module.compHom I l
  let _ : Module A Z := Module.compHom Z l
  let _ : Module A T := Module.compHom T l
  let _ : SMulCommClass B A I := ⟨fun b a x => (tensor_comm (k := k) a b x).symm⟩
  let _ : SMulCommClass B A Z := ⟨fun b a x => (tensor_comm (k := k) a b x).symm⟩
  let _ : SMulCommClass B A T := ⟨fun b a x => (tensor_comm (k := k) a b x).symm⟩
  let fB : I →ₗ[B] Z := restrict_map r f
  let gB : Z →ₗ[B] T := restrict_map r g
  have hfgB : fB.range = gB.ker := by
    ext z
    exact SetLike.ext_iff.mp hfg z
  obtain ⟨qB, hqB⟩ := hB I Z fB hf LinearMap.id
  obtain ⟨sB, hsB⟩ := section_of_retraction fB gB hg hfgB qB
    (fun x => LinearMap.congr_fun hqB x)
  let H (W : Type u) [AddCommGroup W] [Module B W] := N →ₗ[B] W
  let fH : H I →ₗ[A] H Z := postcomp fB (fun a x => f.map_smul (l a) x)
  let gH : H Z →ₗ[A] H T := postcomp gB (fun a x => g.map_smul (l a) x)
  have hfH : Function.Injective fH := by
    intro x y he
    exact LinearMap.ext fun n => hf (LinearMap.congr_fun he n)
  have hgH : Function.Surjective gH := fun x =>
    ⟨sB.comp x, LinearMap.ext fun n => hsB (x n)⟩
  have hfgH : fH.range = gH.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.ext fun n => zero_on_range fB gB hfgB (y n)
    · intro hx
      have hx' (n : N) : x n ∈ fB.range :=
        hfgB.symm ▸ LinearMap.mem_ker.mpr (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) n)
      let e := LinearEquiv.ofInjective fB hf
      refine ⟨e.symm.toLinearMap.comp (x.codRestrict fB.range hx'), LinearMap.ext fun n => ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply (x.codRestrict fB.range hx' n))
  obtain ⟨q, hq, hqf⟩ := hA (H I) (H Z) fH hfH (AddMonoidHom.id _) (fun _ _ _ => rfl)
  let qH : H Z →ₗ[A] H I :=
    { toFun := q, map_add' := q.map_add
      map_smul' := fun a x => LinearMap.ext fun n => hq a x n }
  obtain ⟨sH, hsH⟩ := section_of_retraction fH gH hgH hfgH qH hqf
  let t (m : M) : H T :=
    { toFun := fun n => e (m ⊗ₜ[k] n)
      map_add' := fun n n' => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun b n => by
        change e (m ⊗ₜ[k] (b • n)) = ((1 : A) ⊗ₜ[k] b) • e (m ⊗ₜ[k] n)
        rw [← e.map_smul, hmn, one_smul] }
  let tA : M →ₗ[A] H T :=
    { toFun := t
      map_add' := fun m m' => LinearMap.ext fun n => by
        change e ((m + m') ⊗ₜ[k] n) = e (m ⊗ₜ[k] n) + e (m' ⊗ₜ[k] n)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun a m => LinearMap.ext fun n => by
        change e ((a • m) ⊗ₜ[k] n) = (a ⊗ₜ[k] (1 : B)) • e (m ⊗ₜ[k] n)
        rw [← e.map_smul, hmn, one_smul] }
  let L := sH.comp tA
  have hL (a : A) (m : M) (n : N) :
      L (a • m) n = (a ⊗ₜ[k] (1 : B)) • L m n :=
    LinearMap.congr_fun (L.map_smul a m) n
  have hR (b : B) (m : M) (n : N) :
      L m (b • n) = ((1 : A) ⊗ₜ[k] b) • L m n := (L m).map_smul b n
  let tAdd : M →+ N →+ Z := AddMonoidHom.mk' (fun m => (L m).toAddMonoidHom)
    (fun m m' => AddMonoidHom.ext fun n => LinearMap.congr_fun (L.map_add m m') n)
  have hbalance (c : k) (m : M) (n : N) : tAdd (c • m) n = tAdd m (c • n) := by
    change L (c • m) n = L m (c • n)
    rw [← algebraMap_smul A c m, ← algebraMap_smul B c n, hL, hR]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let s := TensorProduct.liftAddHom tAdd hbalance
  have hs (m : M) (n : N) : s (m ⊗ₜ[k] n) = L m n :=
    TensorProduct.liftAddHom_tmul tAdd hbalance m n
  have hsA (a : A) (x : M ⊗[k] N) : s ((a ⊗ₜ[k] (1 : B)) • x) = (a ⊗ₜ[k] (1 : B)) • s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rw [hmn, one_smul, hs, hs, hL]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hsB' (b : B) (x : M ⊗[k] N) : s (((1 : A) ⊗ₜ[k] b) • x) = ((1 : A) ⊗ₜ[k] b) • s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rw [hmn, one_smul, hs, hs, hR]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hsTensor (c : A ⊗[k] B) (x : M ⊗[k] N) : s (c • x) = c • s x := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have he : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [he, mul_smul, mul_smul, hsA, hsB']
    | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  let sT : M ⊗[k] N →ₗ[A ⊗[k] B] Z :=
    { toFun := s, map_add' := s.map_add, map_smul' := hsTensor }
  apply retraction_of_section f g hf hfg (sT.comp e.symm.toLinearMap)
  intro x
  suffices h : ∀ y, g (s y) = e y by
    change g (s (e.symm x)) = x
    rw [h, e.apply_symm_apply]
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    rw [hs]
    exact LinearMap.congr_fun (hsH (tA m)) n
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

end OMA.S_mo_295419.Helper

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_295419.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k A B _ _ _ _ _ I _ _ M N _ _ _ _ _ _ _ _ _ hmn hB hA
    exact OMA.S_mo_295419.Helper.pure I M N hmn hB hA
  · exact OMA.S_mo_295419.Helper.ext_directSummand
  · exact OMA.S_mo_295419.Helper.ext_extension
  · exact OMA.S_mo_295419.Helper.ext_filtration
  · intro k A B _ _ _ _ _ I X _ _ _ _ m F hB hA h0 hm hMono hQ
    apply OMA.S_mo_295419.Helper.ext_filtration (A ⊗[k] B) I X m F h0 hm hMono
    intro r
    obtain ⟨M, N, _, _, _, _, _, _, _, _, _, hmn, hds⟩ := hQ r
    exact OMA.S_mo_295419.Helper.ext_directSummand (A ⊗[k] B) I _ _ hds
      (OMA.S_mo_295419.Helper.pure I M N hmn hB (hA N))

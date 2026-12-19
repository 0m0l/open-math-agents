import OMAStatements.S_mo_34728

open OMA.S_mo_34728

namespace OMA.P_mo_34728

open CategoryTheory

abbrev xA : A := TrivSqZeroExt.inr (fun i => if i = 0 then 1 else 0)
abbrev yA : A := TrivSqZeroExt.inr (fun i => if i = 1 then 1 else 0)

lemma k_eq_zero_or_one (c : k) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma k_add_self (c : k) : c + c = 0 := by
  fin_cases c <;> decide

lemma mem_maximalIdeal_iff {a : A} : a ∈ maximalIdeal ↔ a.fst = 0 := Iff.rfl

lemma mul_eq_zero_of_mem_maximalIdeal {a b : A} (ha : a ∈ maximalIdeal)
    (hb : b ∈ maximalIdeal) : a * b = 0 := by
  ext
  · simp [TrivSqZeroExt.fst_mul, mem_maximalIdeal_iff.mp ha]
  · simp [TrivSqZeroExt.snd_mul, mem_maximalIdeal_iff.mp ha, mem_maximalIdeal_iff.mp hb]

lemma isUnit_of_not_mem_maximalIdeal {a : A} (ha : a ∉ maximalIdeal) : IsUnit a := by
  have hfst : a.fst = 1 := by
    rcases k_eq_zero_or_one a.fst with h0 | h1
    · exact False.elim (ha h0)
    · exact h1
  refine isUnit_iff_exists_inv.mpr ⟨a, ?_⟩
  ext i
  · simp [TrivSqZeroExt.fst_mul, hfst]
  · simp [TrivSqZeroExt.snd_mul, hfst, k_add_self]

lemma ideal_le_maximalIdeal_of_ne_top {I : Ideal A} (hI : I ≠ ⊤) : I ≤ maximalIdeal := by
  intro a ha
  by_contra hnot
  exact hI (Ideal.eq_top_of_isUnit_mem I ha (isUnit_of_not_mem_maximalIdeal hnot))

lemma finite_A : Finite A :=
  Finite.of_equiv (k × (Fin 2 → k))
    { toFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      invFun := fun a => (a.fst, a.snd)
      left_inv := fun p => by ext <;> simp
      right_inv := fun a => by ext <;> simp }

lemma maximalIdeal_isMaximal : maximalIdeal.IsMaximal := by
  have hsurj : Function.Surjective reduction := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  exact RingHom.ker_isMaximal_of_surjective reduction hsurj

lemma maximalIdeal_ne_bot : maximalIdeal ≠ ⊥ := by
  intro hbot
  have hx : xA ∈ maximalIdeal := by simp [mem_maximalIdeal_iff]
  rw [hbot, Ideal.mem_bot] at hx
  have h0 : (xA.snd 0 : k) = 0 := congrArg (fun a : A => a.snd 0) hx
  simp at h0

lemma eq_maximalIdeal_of_isMaximal (m : Ideal A) (hm : m.IsMaximal) : m = maximalIdeal :=
  hm.eq_of_le maximalIdeal_isMaximal.ne_top (ideal_le_maximalIdeal_of_ne_top hm.ne_top)

lemma mem_maximalIdeal_decomp {a : A} (ha : a ∈ maximalIdeal) :
    a = TrivSqZeroExt.inl (a.snd 0) * xA + TrivSqZeroExt.inl (a.snd 1) * yA := by
  ext i
  · simp [mem_maximalIdeal_iff.mp ha]
  · fin_cases i <;> simp

lemma xA_mem : xA ∈ maximalIdeal := by simp [mem_maximalIdeal_iff]
lemma yA_mem : yA ∈ maximalIdeal := by simp [mem_maximalIdeal_iff]
lemma xyA_mem : xA + yA ∈ maximalIdeal := maximalIdeal.add_mem xA_mem yA_mem

lemma mem_maximalIdeal_cases {a : A} (ha : a ∈ maximalIdeal) :
    a = 0 ∨ a = xA ∨ a = yA ∨ a = xA + yA := by
  have h0 := k_eq_zero_or_one (a.snd 0)
  have h1 := k_eq_zero_or_one (a.snd 1)
  have hd := mem_maximalIdeal_decomp ha
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; rw [hd, h0, h1]; simp
  · right; right; left; rw [hd, h0, h1]; simp
  · right; left; rw [hd, h0, h1]; simp
  · right; right; right; rw [hd, h0, h1]; simp

structure Res where
  val : k

namespace Res

lemma ext {u v : Res} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

instance : Zero Res := ⟨⟨0⟩⟩
instance : Add Res := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg Res := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub Res := ⟨fun u v => ⟨u.val - v.val⟩⟩

@[simp] lemma zero_val : (0 : Res).val = 0 := rfl
@[simp] lemma add_val (u v : Res) : (u + v).val = u.val + v.val := rfl
@[simp] lemma neg_val (u : Res) : (-u).val = -u.val := rfl
@[simp] lemma sub_val (u v : Res) : (u - v).val = u.val - v.val := rfl

instance : AddCommGroup Res where
  add_assoc a b c := Res.ext (add_assoc _ _ _)
  zero_add a := Res.ext (zero_add _)
  add_zero a := Res.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := Res.ext (sub_eq_add_neg _ _)
  neg_add_cancel a := Res.ext (neg_add_cancel _)
  add_comm a b := Res.ext (add_comm _ _)

instance : SMul A Res := ⟨fun a u => ⟨a.fst * u.val⟩⟩

@[simp] lemma smul_val (a : A) (u : Res) : (a • u).val = a.fst * u.val := rfl

instance : Module A Res where
  one_smul u := Res.ext (one_mul _)
  mul_smul a b u := Res.ext (mul_assoc _ _ _)
  smul_zero a := Res.ext (mul_zero _)
  smul_add a u v := Res.ext (mul_add _ _ _)
  add_smul a b u := Res.ext (add_mul _ _ _)
  zero_smul u := Res.ext (zero_mul _)

end Res

structure EMod where
  c1 : k
  cx : k
  cy : k

namespace EMod

lemma ext {u v : EMod} (h1 : u.c1 = v.c1) (hx : u.cx = v.cx) (hy : u.cy = v.cy) :
    u = v := by
  cases u; cases v; congr

instance : Zero EMod := ⟨⟨0, 0, 0⟩⟩
instance : Add EMod := ⟨fun u v => ⟨u.c1 + v.c1, u.cx + v.cx, u.cy + v.cy⟩⟩
instance : Neg EMod := ⟨fun u => ⟨-u.c1, -u.cx, -u.cy⟩⟩
instance : Sub EMod := ⟨fun u v => ⟨u.c1 - v.c1, u.cx - v.cx, u.cy - v.cy⟩⟩

@[simp] lemma zero_c1 : (0 : EMod).c1 = 0 := rfl
@[simp] lemma zero_cx : (0 : EMod).cx = 0 := rfl
@[simp] lemma zero_cy : (0 : EMod).cy = 0 := rfl
@[simp] lemma add_c1 (u v : EMod) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] lemma add_cx (u v : EMod) : (u + v).cx = u.cx + v.cx := rfl
@[simp] lemma add_cy (u v : EMod) : (u + v).cy = u.cy + v.cy := rfl
@[simp] lemma neg_c1 (u : EMod) : (-u).c1 = -u.c1 := rfl
@[simp] lemma neg_cx (u : EMod) : (-u).cx = -u.cx := rfl
@[simp] lemma neg_cy (u : EMod) : (-u).cy = -u.cy := rfl

instance : AddCommGroup EMod where
  add_assoc a b c := EMod.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := EMod.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := EMod.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := EMod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := EMod.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := EMod.ext (add_comm _ _ ) (add_comm _ _) (add_comm _ _)

instance : SMul A EMod :=
  ⟨fun a u => ⟨a.fst * u.c1 + a.snd 0 * u.cx + a.snd 1 * u.cy, a.fst * u.cx, a.fst * u.cy⟩⟩

@[simp] lemma smul_c1 (a : A) (u : EMod) :
    (a • u).c1 = a.fst * u.c1 + a.snd 0 * u.cx + a.snd 1 * u.cy := rfl
@[simp] lemma smul_cx (a : A) (u : EMod) : (a • u).cx = a.fst * u.cx := rfl
@[simp] lemma smul_cy (a : A) (u : EMod) : (a • u).cy = a.fst * u.cy := rfl

instance : Module A EMod where
  one_smul u := by apply EMod.ext <;> simp
  mul_smul a b u := by
    apply EMod.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring
  smul_zero a := by apply EMod.ext <;> simp
  smul_add a u v := by apply EMod.ext <;> simp <;> ring
  add_smul a b u := by apply EMod.ext <;> simp <;> ring
  zero_smul u := by apply EMod.ext <;> simp

end EMod

lemma injective_of_maximalIdeal_ext (M : ModuleCat A)
    (hM : ∀ f : ModuleCat.of A maximalIdeal ⟶ M,
      ∃ g : ModuleCat.of A A ⟶ M,
        ModuleCat.ofHom (Submodule.subtype maximalIdeal) ≫ g = f) :
    Injective M := by
  rw [← Module.injective_iff_injective_object]
  apply Module.Baer.injective
  intro I f
  by_cases htop : I = ⊤
  · refine ⟨{
      toFun := fun a => f ⟨a, htop ▸ Submodule.mem_top⟩
      map_add' := fun a b => by
        have : (⟨a + b, htop ▸ Submodule.mem_top⟩ : I) =
            ⟨a, htop ▸ Submodule.mem_top⟩ + ⟨b, htop ▸ Submodule.mem_top⟩ := rfl
        rw [this, map_add]
      map_smul' := fun r a => by
        have : (⟨r • a, htop ▸ Submodule.mem_top⟩ : I) =
            r • ⟨a, htop ▸ Submodule.mem_top⟩ := rfl
        rw [this, map_smul]; rfl
    }, fun a ha => rfl⟩
  · have hle : I ≤ maximalIdeal := ideal_le_maximalIdeal_of_ne_top htop
    have hsmul_f : ∀ (u : I) (a : A), a ∈ maximalIdeal → a • f u = 0 := by
      intro u a ha
      have h0 : a • u = 0 := Subtype.ext (mul_eq_zero_of_mem_maximalIdeal ha (hle u.2))
      rw [← map_smul, h0, map_zero]
    have hex : ∃ (z1 z2 : M),
        (∀ a ∈ maximalIdeal, a • z1 = 0) ∧
        (∀ a ∈ maximalIdeal, a • z2 = 0) ∧
        (∀ (b : A) (hb : b ∈ I),
          (TrivSqZeroExt.inl (b.snd 0) : A) • z1 +
          (TrivSqZeroExt.inl (b.snd 1) : A) • z2 = f ⟨b, hb⟩) := by
      by_cases hx : xA ∈ I
      · by_cases hy : yA ∈ I
        · refine ⟨f ⟨xA, hx⟩, f ⟨yA, hy⟩, hsmul_f ⟨xA, hx⟩, hsmul_f ⟨yA, hy⟩, fun b hb => ?_⟩
          have hd := mem_maximalIdeal_decomp (hle hb)
          have heq : (⟨b, hb⟩ : I) =
              (TrivSqZeroExt.inl (b.snd 0) : A) • ⟨xA, hx⟩ +
              (TrivSqZeroExt.inl (b.snd 1) : A) • ⟨yA, hy⟩ := by
            apply Subtype.ext
            simpa using hd
          rw [heq, map_add, map_smul, map_smul]
        · refine ⟨f ⟨xA, hx⟩, 0, hsmul_f ⟨xA, hx⟩, fun _ _ => smul_zero _, fun b hb => ?_⟩
          rcases mem_maximalIdeal_cases (hle hb) with rfl | rfl | rfl | rfl
          · simp; exact (map_zero f).symm
          · simp
          · exact False.elim (hy hb)
          · exfalso; apply hy
            have : yA = (xA + yA) - xA := by abel
            rw [this]; exact I.sub_mem hb hx
      · by_cases hy : yA ∈ I
        · refine ⟨0, f ⟨yA, hy⟩, fun _ _ => smul_zero _, hsmul_f ⟨yA, hy⟩, fun b hb => ?_⟩
          rcases mem_maximalIdeal_cases (hle hb) with rfl | rfl | rfl | rfl
          · simp; exact (map_zero f).symm
          · exact False.elim (hx hb)
          · simp
          · exfalso; apply hx
            have : xA = (xA + yA) - yA := by abel
            rw [this]; exact I.sub_mem hb hy
        · by_cases hxy : xA + yA ∈ I
          · refine ⟨f ⟨xA + yA, hxy⟩, 0, hsmul_f ⟨xA + yA, hxy⟩,
              fun _ _ => smul_zero _, fun b hb => ?_⟩
            rcases mem_maximalIdeal_cases (hle hb) with rfl | rfl | rfl | rfl
            · simp; exact (map_zero f).symm
            · exact False.elim (hx hb)
            · exact False.elim (hy hb)
            · simp
          · refine ⟨0, 0, fun _ _ => smul_zero _, fun _ _ => smul_zero _, fun b hb => ?_⟩
            rcases mem_maximalIdeal_cases (hle hb) with rfl | rfl | rfl | rfl
            · simp; exact (map_zero f).symm
            · exact False.elim (hx hb)
            · exact False.elim (hy hb)
            · exact False.elim (hxy hb)
    obtain ⟨z1, z2, hz1, hz2, hfg⟩ := hex
    let f' : maximalIdeal →ₗ[A] M :=
      { toFun := fun b =>
          (TrivSqZeroExt.inl (b.1.snd 0) : A) • z1 + (TrivSqZeroExt.inl (b.1.snd 1) : A) • z2
        map_add' := fun a b => by
          simp only [Submodule.coe_add, TrivSqZeroExt.snd_add, Pi.add_apply,
            TrivSqZeroExt.inl_add, add_smul]
          abel
        map_smul' := fun r b => by
          have hr : r - (TrivSqZeroExt.inl r.fst : A) ∈ maximalIdeal := by
            simp [mem_maximalIdeal_iff]
          have h1 : r • z1 = (TrivSqZeroExt.inl r.fst : A) • z1 := by
            have := hz1 _ hr
            rwa [sub_smul, sub_eq_zero] at this
          have h2 : r • z2 = (TrivSqZeroExt.inl r.fst : A) • z2 := by
            have := hz2 _ hr
            rwa [sub_smul, sub_eq_zero] at this
          simp only [SetLike.val_smul, smul_eq_mul, TrivSqZeroExt.snd_mul,
            mem_maximalIdeal_iff.mp b.2, MulOpposite.op_zero, zero_smul, add_zero,
            Pi.smul_apply, smul_add, RingHom.id_apply]
          rw [smul_comm, smul_comm r, h1, h2, ← mul_smul, ← mul_smul,
            ← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul,
            mul_comm (b.1.snd 0), mul_comm (b.1.snd 1)] }
    obtain ⟨g, hg⟩ := hM (ModuleCat.ofHom f')
    refine ⟨g.hom, fun b hb => ?_⟩
    have h1 := ConcreteCategory.congr_hom hg ⟨b, hle hb⟩
    simpa [f', hfg b hb] using h1

lemma EMod_injective : Injective (ModuleCat.of A EMod) := by
  apply injective_of_maximalIdeal_ext
  intro f
  let u1 : EMod := f ⟨xA, xA_mem⟩
  let u2 : EMod := f ⟨yA, yA_mem⟩
  have hu1x : xA • u1 = 0 := by
    change xA • f.hom ⟨xA, xA_mem⟩ = 0
    rw [← map_smul]
    have : xA • (⟨xA, xA_mem⟩ : maximalIdeal) = 0 :=
      Subtype.ext (mul_eq_zero_of_mem_maximalIdeal xA_mem xA_mem)
    rw [this, map_zero]
  have hu1y : yA • u1 = 0 := by
    change yA • f.hom ⟨xA, xA_mem⟩ = 0
    rw [← map_smul]
    have : yA • (⟨xA, xA_mem⟩ : maximalIdeal) = 0 :=
      Subtype.ext (mul_eq_zero_of_mem_maximalIdeal yA_mem xA_mem)
    rw [this, map_zero]
  have hu2x : xA • u2 = 0 := by
    change xA • f.hom ⟨yA, yA_mem⟩ = 0
    rw [← map_smul]
    have : xA • (⟨yA, yA_mem⟩ : maximalIdeal) = 0 :=
      Subtype.ext (mul_eq_zero_of_mem_maximalIdeal xA_mem yA_mem)
    rw [this, map_zero]
  have hu2y : yA • u2 = 0 := by
    change yA • f.hom ⟨yA, yA_mem⟩ = 0
    rw [← map_smul]
    have : yA • (⟨yA, yA_mem⟩ : maximalIdeal) = 0 :=
      Subtype.ext (mul_eq_zero_of_mem_maximalIdeal yA_mem yA_mem)
    rw [this, map_zero]
  have hu1_cx : u1.cx = 0 := by
    have := congrArg EMod.c1 hu1x
    simpa using this
  have hu1_cy : u1.cy = 0 := by
    have := congrArg EMod.c1 hu1y
    simpa using this
  have hu2_cx : u2.cx = 0 := by
    have := congrArg EMod.c1 hu2x
    simpa using this
  have hu2_cy : u2.cy = 0 := by
    have := congrArg EMod.c1 hu2y
    simpa using this
  let w : EMod := ⟨0, u1.c1, u2.c1⟩
  let g : A →ₗ[A] EMod := LinearMap.toSpanSingleton A EMod w
  refine ⟨ModuleCat.ofHom g, ?_⟩
  ext b
  have hd : b = (TrivSqZeroExt.inl (b.1.snd 0) : A) • ⟨xA, xA_mem⟩ +
      (TrivSqZeroExt.inl (b.1.snd 1) : A) • ⟨yA, yA_mem⟩ := by
    apply Subtype.ext
    simpa using mem_maximalIdeal_decomp b.2
  change b.1 • w = f.hom b
  conv_rhs => rw [hd, map_add, map_smul, map_smul]
  apply EMod.ext
  · simp [w, mem_maximalIdeal_iff.mp b.2, hu1_cx, hu1_cy, hu2_cx, hu2_cy, u1, u2]
  · simp [w, mem_maximalIdeal_iff.mp b.2, hu1_cx, hu2_cx, u1, u2]
  · simp [w, mem_maximalIdeal_iff.mp b.2, hu1_cy, hu2_cy, u1, u2]

lemma EModProd_injective : Injective (ModuleCat.of A (EMod × EMod)) := by
  apply injective_of_maximalIdeal_ext
  intro f
  let p1 : ModuleCat.of A (EMod × EMod) ⟶ ModuleCat.of A EMod :=
    ModuleCat.ofHom (LinearMap.fst A EMod EMod)
  let p2 : ModuleCat.of A (EMod × EMod) ⟶ ModuleCat.of A EMod :=
    ModuleCat.ofHom (LinearMap.snd A EMod EMod)
  have : Injective (ModuleCat.of A EMod) := EMod_injective
  have : Mono (ModuleCat.ofHom (Submodule.subtype maximalIdeal)) :=
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  obtain ⟨g1, hg1⟩ := Injective.factors (f ≫ p1) (ModuleCat.ofHom (Submodule.subtype maximalIdeal))
  obtain ⟨g2, hg2⟩ := Injective.factors (f ≫ p2) (ModuleCat.ofHom (Submodule.subtype maximalIdeal))
  refine ⟨ModuleCat.ofHom (g1.hom.prod g2.hom), ?_⟩
  ext b
  · exact ConcreteCategory.congr_hom hg1 b
  · exact ConcreteCategory.congr_hom hg2 b

lemma not_injective_Res : ¬ Injective (ModuleCat.of A Res) := by
  intro hI
  have : Injective (ModuleCat.of A Res) := hI
  have : Mono (ModuleCat.ofHom (Submodule.subtype maximalIdeal)) :=
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  let f : maximalIdeal →ₗ[A] Res :=
    { toFun := fun b => ⟨b.1.snd 0⟩
      map_add' := fun a b => Res.ext (by simp)
      map_smul' := fun r b => Res.ext (by
        simp [TrivSqZeroExt.snd_mul, mem_maximalIdeal_iff.mp b.2]) }
  obtain ⟨g, hg⟩ := Injective.factors (ModuleCat.ofHom f)
    (ModuleCat.ofHom (Submodule.subtype maximalIdeal))
  have h1 : g.hom xA = f ⟨xA, xA_mem⟩ := ConcreteCategory.congr_hom hg ⟨xA, xA_mem⟩
  have h0 : g.hom xA = 0 := by
    have : xA = xA • (1 : A) := by simp
    rw [this, map_smul]
    exact Res.ext (by simp)
  have h2 : (⟨1⟩ : Res) = 0 := by
    have : f ⟨xA, xA_mem⟩ = ⟨1⟩ := Res.ext (by simp [f])
    rw [← this, ← h1]
    exact h0
  have h3 : (1 : k) = 0 := congrArg Res.val h2
  exact one_ne_zero h3

def gMaximal : A →ₗ[A] Res where
  toFun := fun a => ⟨a.fst⟩
  map_add' := fun _ _ => Res.ext rfl
  map_smul' := fun r a => Res.ext (by simp [TrivSqZeroExt.fst_mul])

abbrev sesMaximal : ShortComplex (ModuleCat A) :=
  { X₁ := ModuleCat.of A maximalIdeal
    X₂ := ModuleCat.of A A
    X₃ := ModuleCat.of A Res
    f := ModuleCat.ofHom (Submodule.subtype maximalIdeal)
    g := ModuleCat.ofHom gMaximal
    zero := by
      ext b
      exact Res.ext (mem_maximalIdeal_iff.mp b.2) }

lemma sesMaximal_shortExact : sesMaximal.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro a ha
    have hmem : a ∈ maximalIdeal := by
      simpa [sesMaximal, gMaximal, mem_maximalIdeal_iff] using congrArg Res.val ha
    exact ⟨⟨a, hmem⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun r => ⟨TrivSqZeroExt.inl r.val, Res.ext rfl⟩

def fEModFree : (Fin 3 → Res) →ₗ[A] (Fin 2 → A) where
  toFun := fun c i =>
    if i = 0 then TrivSqZeroExt.inr ![(c 2).val, (c 0).val]
    else TrivSqZeroExt.inr ![(c 1).val, (c 2).val]
  map_add' := fun c d => by
    ext i j
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp
  map_smul' := fun r c => by
    ext i j
    · fin_cases i <;> simp [TrivSqZeroExt.fst_mul]
    · fin_cases i <;> fin_cases j <;> simp [TrivSqZeroExt.snd_mul]

def gEModFree : (Fin 2 → A) →ₗ[A] EMod where
  toFun := fun v => ⟨(v 0).snd 0 + (v 1).snd 1, (v 0).fst, (v 1).fst⟩
  map_add' := fun u v => by
    apply EMod.ext <;> simp <;> ring
  map_smul' := fun r v => by
    apply EMod.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring

abbrev sesEModFree : ShortComplex (ModuleCat A) :=
  { X₁ := ModuleCat.of A (Fin 3 → Res)
    X₂ := ModuleCat.of A (Fin 2 → A)
    X₃ := ModuleCat.of A EMod
    f := ModuleCat.ofHom fEModFree
    g := ModuleCat.ofHom gEModFree
    zero := by
      ext c
      apply EMod.ext
      · simp [fEModFree, gEModFree, k_add_self]
      · simp [fEModFree, gEModFree]
      · simp [fEModFree, gEModFree] }

lemma sesEModFree_shortExact : sesEModFree.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro v hv
    have h1 : (v 0).snd 0 + (v 1).snd 1 = 0 := by
      simpa [sesEModFree, gEModFree] using congrArg EMod.c1 hv
    have h2 : (v 0).fst = 0 := by
      simpa [sesEModFree, gEModFree] using congrArg EMod.cx hv
    have h3 : (v 1).fst = 0 := by
      simpa [sesEModFree, gEModFree] using congrArg EMod.cy hv
    have h1' : (v 0).snd 0 = (v 1).snd 1 := by
      have := congrArg (· + (v 1).snd 1) h1
      simpa [add_assoc, k_add_self] using this
    refine ⟨![⟨(v 0).snd 1⟩, ⟨(v 1).snd 0⟩, ⟨(v 0).snd 0⟩], ?_⟩
    ext i j
    · fin_cases i <;> simp [sesEModFree, fEModFree, h2, h3]
    · fin_cases i <;> fin_cases j <;> simp [sesEModFree, fEModFree, h1']
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun c d hcd => by
    funext j
    apply Res.ext
    fin_cases j
    · have := congrArg (fun v : Fin 2 → A => (v 0).snd 1) hcd
      simpa [sesEModFree, fEModFree] using this
    · have := congrArg (fun v : Fin 2 → A => (v 1).snd 0) hcd
      simpa [sesEModFree, fEModFree] using this
    · have := congrArg (fun v : Fin 2 → A => (v 0).snd 0) hcd
      simpa [sesEModFree, fEModFree] using this
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun u => by
    refine ⟨![TrivSqZeroExt.inl u.cx + TrivSqZeroExt.inr ![u.c1, 0],
      TrivSqZeroExt.inl u.cy], ?_⟩
    apply EMod.ext <;> simp [sesEModFree, gEModFree]

def fResEMod : Res →ₗ[A] EMod where
  toFun := fun r => ⟨r.val, 0, 0⟩
  map_add' := fun u v => by apply EMod.ext <;> simp
  map_smul' := fun r u => by apply EMod.ext <;> simp

def gResEMod : EMod →ₗ[A] (Fin 2 → Res) where
  toFun := fun u => ![⟨u.cx⟩, ⟨u.cy⟩]
  map_add' := fun u v => by
    funext i; apply Res.ext; fin_cases i <;> simp
  map_smul' := fun r u => by
    funext i; apply Res.ext; fin_cases i <;> simp

abbrev sesResEMod : ShortComplex (ModuleCat A) :=
  { X₁ := ModuleCat.of A Res
    X₂ := ModuleCat.of A EMod
    X₃ := ModuleCat.of A (Fin 2 → Res)
    f := ModuleCat.ofHom fResEMod
    g := ModuleCat.ofHom gResEMod
    zero := by
      ext r i
      apply Res.ext
      fin_cases i <;> simp [fResEMod, gResEMod] <;> rfl }

lemma sesResEMod_shortExact : sesResEMod.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro u hu
    have hx : u.cx = 0 := by
      have h := congrArg (fun f : Fin 2 → Res => (f 0).val) hu
      exact Eq.trans (by simp [sesResEMod, gResEMod]) h
    have hy : u.cy = 0 := by
      have h := congrArg (fun f : Fin 2 → Res => (f 1).val) hu
      exact Eq.trans (by simp [sesResEMod, gResEMod]) h
    refine ⟨⟨u.c1⟩, ?_⟩
    apply EMod.ext <;> simp [sesResEMod, fResEMod, hx, hy]
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun u v huv =>
    Res.ext (by simpa [sesResEMod, fResEMod] using congrArg EMod.c1 huv)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun w => by
    refine ⟨⟨0, (w 0).val, (w 1).val⟩, ?_⟩
    funext i
    apply Res.ext
    fin_cases i <;> simp [sesResEMod, gResEMod]

def fAEModProd : A →ₗ[A] (EMod × EMod) where
  toFun := fun a => (⟨a.snd 0, a.fst, 0⟩, ⟨a.snd 1, 0, a.fst⟩)
  map_add' := fun a b => by
    apply Prod.ext <;> apply EMod.ext <;> simp
  map_smul' := fun r a => by
    apply Prod.ext <;> apply EMod.ext <;>
      simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring

def gAEModProd : (EMod × EMod) →ₗ[A] (Fin 3 → Res) where
  toFun := fun p => ![⟨p.1.cy⟩, ⟨p.2.cx⟩, ⟨p.1.cx + p.2.cy⟩]
  map_add' := fun p q => by
    funext i; apply Res.ext; fin_cases i <;> simp <;> ring
  map_smul' := fun r p => by
    funext i; apply Res.ext; fin_cases i <;> simp <;> ring

abbrev sesAEModProd : ShortComplex (ModuleCat A) :=
  { X₁ := ModuleCat.of A A
    X₂ := ModuleCat.of A (EMod × EMod)
    X₃ := ModuleCat.of A (Fin 3 → Res)
    f := ModuleCat.ofHom fAEModProd
    g := ModuleCat.ofHom gAEModProd
    zero := by
      ext i
      apply Res.ext
      fin_cases i <;> simp [fAEModProd, gAEModProd, k_add_self] <;> rfl }

lemma sesAEModProd_shortExact : sesAEModProd.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    have h1 : p.1.cy = 0 := by
      have h := congrArg (fun f : Fin 3 → Res => (f 0).val) hp
      exact Eq.trans (by simp [sesAEModProd, gAEModProd]) h
    have h2 : p.2.cx = 0 := by
      have h := congrArg (fun f : Fin 3 → Res => (f 1).val) hp
      exact Eq.trans (by simp [sesAEModProd, gAEModProd]) h
    have h3 : p.1.cx + p.2.cy = 0 := by
      have h := congrArg (fun f : Fin 3 → Res => (f 2).val) hp
      exact Eq.trans (by simp [sesAEModProd, gAEModProd]) h
    have h3' : p.1.cx = p.2.cy := by
      have := congrArg (· + p.2.cy) h3
      simpa [add_assoc, k_add_self] using this
    refine ⟨TrivSqZeroExt.inl p.1.cx + TrivSqZeroExt.inr ![p.1.c1, p.2.c1], ?_⟩
    apply Prod.ext <;> apply EMod.ext <;> simp [sesAEModProd, fAEModProd, h1, h2, h3']
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun a b hab => by
    ext j
    · simpa [sesAEModProd, fAEModProd] using congrArg (fun p : EMod × EMod => p.1.cx) hab
    · fin_cases j
      · simpa [sesAEModProd, fAEModProd] using congrArg (fun p : EMod × EMod => p.1.c1) hab
      · simpa [sesAEModProd, fAEModProd] using congrArg (fun p : EMod × EMod => p.2.c1) hab
  epi_g := (ModuleCat.epi_iff_surjective sesAEModProd.g).mpr fun w => by
    refine ⟨(⟨0, (w 2).val, (w 0).val⟩, ⟨0, (w 1).val, 0⟩), ?_⟩
    funext i
    apply Res.ext
    fin_cases i <;> simp [sesAEModProd, gAEModProd]

def retractResFin (n : ℕ) [NeZero n] :
    Retract (ModuleCat.of A Res) (ModuleCat.of A (Fin n → Res)) where
  i := ModuleCat.ofHom
    { toFun := fun r _ => r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  r := ModuleCat.ofHom
    { toFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  retract := by ext r; rfl

def retractResMaximal :
    Retract (ModuleCat.of A Res) (ModuleCat.of A maximalIdeal) where
  i := ModuleCat.ofHom
    { toFun := fun r => ⟨TrivSqZeroExt.inr ![r.val, 0], by simp [mem_maximalIdeal_iff]⟩
      map_add' := fun u v => by
        apply Subtype.ext; ext j
        · simp
        · fin_cases j <;> simp
      map_smul' := fun r u => by
        apply Subtype.ext; ext j
        · simp [TrivSqZeroExt.fst_mul]
        · fin_cases j <;> simp [TrivSqZeroExt.snd_mul] }
  r := ModuleCat.ofHom
    { toFun := fun b => ⟨b.1.snd 0⟩
      map_add' := fun _ _ => Res.ext (by simp)
      map_smul' := fun r b => Res.ext (by
        simp [TrivSqZeroExt.snd_mul, mem_maximalIdeal_iff.mp b.2]) }
  retract := by ext r; exact Res.ext (by simp)

lemma injective_of_isGorensteinInjective {M : ModuleCat A} (hM : IsGorensteinInjective M) :
    Injective M := by
  letI := HasExt.standard (ModuleCat A)
  obtain ⟨data, hZ0⟩ := hM
  have : Injective (ModuleCat.of A EMod) := EMod_injective
  have hExt1 : ∀ i : ℤ, ∀ e : Abelian.Ext (ModuleCat.of A EMod) (data.Z i) 1, e = 0 := by
    intro i e
    have : Injective (data.I i) := data.inj i
    obtain ⟨x₃, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ (ModuleCat.of A EMod)
      (data.exact i) e (Abelian.Ext.eq_zero_of_injective _) rfl
    obtain ⟨f, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective x₃
    obtain ⟨g, hg⟩ := data.lift_test i (ModuleCat.of A EMod) EMod_injective f
    have hmk : Abelian.Ext.homEquiv₀.symm f =
        (Abelian.Ext.mk₀ g).comp (Abelian.Ext.mk₀ (data.outgoing i)) (zero_add 0) := by
      rw [Abelian.Ext.mk₀_comp_mk₀, hg]
      rfl
    rw [hmk, Abelian.Ext.comp_assoc_of_second_deg_zero, (data.exact i).comp_extClass,
      Abelian.Ext.comp_zero]
  have hExt2 : ∀ i : ℤ, ∀ e : Abelian.Ext (ModuleCat.of A EMod) (data.Z i) 2, e = 0 := by
    intro i e
    have : Injective (data.I i) := data.inj i
    obtain ⟨x₃, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ (ModuleCat.of A EMod)
      (data.exact i) e (Abelian.Ext.eq_zero_of_injective _) rfl
    rw [hExt1 (i + 1) x₃, Abelian.Ext.zero_comp]
  have hExt2M : ∀ e : Abelian.Ext (ModuleCat.of A EMod) M 2, e = 0 := by
    subst hZ0
    exact hExt2 0
  have hExt1Res3' : ∀ e : Abelian.Ext sesEModFree.X₁ M 1, e = 0 := by
    intro e
    have h0 : sesEModFree_shortExact.extClass.comp e (show 1 + 1 = 2 from rfl) = 0 := by
      have h' : ∀ x : Abelian.Ext sesEModFree.X₃ M 2, x = 0 := by
        dsimp [sesEModFree]; exact hExt2M
      exact h' _
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ sesEModFree_shortExact M e
      (show 1 + 1 = 2 from rfl) h0
    have : Projective sesEModFree.X₂ := by
      dsimp [sesEModFree]; infer_instance
    have hx₂0 : x₂ = 0 := Abelian.Ext.eq_zero_of_projective x₂
    rw [← hx₂, hx₂0, Abelian.Ext.comp_zero]
  have hExt1Res3 : ∀ e : Abelian.Ext (ModuleCat.of A (Fin 3 → Res)) M 1, e = 0 := by
    dsimp [sesEModFree] at hExt1Res3'
    exact hExt1Res3'
  have hExt1Res : ∀ e : Abelian.Ext (ModuleCat.of A Res) M 1, e = 0 := by
    intro e
    let R := retractResFin 3
    have h0 : (Abelian.Ext.mk₀ R.r).comp e (zero_add 1) = 0 := hExt1Res3 _
    calc e = (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A Res))).comp e (zero_add 1) :=
          (Abelian.Ext.mk₀_id_comp e).symm
      _ = (Abelian.Ext.mk₀ (R.i ≫ R.r)).comp e (zero_add 1) := by rw [R.retract]
      _ = (Abelian.Ext.mk₀ R.i).comp ((Abelian.Ext.mk₀ R.r).comp e (zero_add 1)) (zero_add 1) :=
          (Abelian.Ext.mk₀_comp_mk₀_assoc R.i R.r e).symm
      _ = 0 := by rw [h0, Abelian.Ext.comp_zero]
  apply injective_of_maximalIdeal_ext
  intro f
  have h0 : sesMaximal_shortExact.extClass.comp (Abelian.Ext.mk₀ f) (show 1 + 0 = 1 from rfl) = 0 :=
    hExt1Res _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ sesMaximal_shortExact M
    (Abelian.Ext.mk₀ f) (show 1 + 0 = 1 from rfl) h0
  obtain ⟨g, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective x₂
  refine ⟨g, Abelian.Ext.homEquiv₀.symm.injective ?_⟩
  simpa [sesMaximal, Abelian.Ext.homEquiv₀_symm_apply, Abelian.Ext.mk₀_comp_mk₀] using hx₂

lemma hasInjectiveDimensionLE_of_gorensteinInjectiveDimensionLE :
    ∀ (n : ℕ) (X : ModuleCat A),
      GorensteinInjectiveDimensionLE n X → HasInjectiveDimensionLE X n
  | 0, X, hX => by
    have : Injective X := injective_of_isGorensteinInjective hX
    infer_instance
  | n + 1, X, hX => by
    obtain ⟨S, rfl, hS, hGI, hdim⟩ := hX
    have : Injective S.X₂ := injective_of_isGorensteinInjective hGI
    have : HasInjectiveDimensionLT S.X₃ (n + 1) :=
      hasInjectiveDimensionLE_of_gorensteinInjectiveDimensionLE n S.X₃ hdim
    exact (hS.hasInjectiveDimensionLT_X₃_iff n inferInstance).mp inferInstance

lemma not_hasInjectiveDimensionLT_Res :
    ∀ n : ℕ, ¬ HasInjectiveDimensionLT (ModuleCat.of A Res) (n + 1)
  | 0 => fun h => not_injective_Res (injective_iff_hasInjectiveDimensionLT_one.mpr h)
  | n + 1 => fun h => by
    have : HasInjectiveDimensionLT (ModuleCat.of A (Fin 2 → Res)) (n + 1) :=
      (sesResEMod_shortExact.hasInjectiveDimensionLT_X₃_iff n EMod_injective).mpr h
    have hRes : HasInjectiveDimensionLT (ModuleCat.of A Res) (n + 1) :=
      (retractResFin 2).hasInjectiveDimensionLT (n + 1)
    exact not_hasInjectiveDimensionLT_Res n hRes

lemma injectiveDimension_A_eq_top : injectiveDimension (ModuleCat.of A A) = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff (ModuleCat.of A A)).mp hne
  have : HasInjectiveDimensionLT (ModuleCat.of A A) (n + 1) := hn
  have hA2 : HasInjectiveDimensionLT (ModuleCat.of A A) (n + 2) :=
    hasInjectiveDimensionLT_of_ge (ModuleCat.of A A) (n + 1) (n + 2) (by omega)
  have : HasInjectiveDimensionLT (ModuleCat.of A (Fin 3 → Res)) (n + 1) :=
    (sesAEModProd_shortExact.hasInjectiveDimensionLT_X₃_iff n EModProd_injective).mpr hA2
  have hRes : HasInjectiveDimensionLT (ModuleCat.of A Res) (n + 1) :=
    (retractResFin 3).hasInjectiveDimensionLT (n + 1)
  exact not_hasInjectiveDimensionLT_Res n hRes

lemma not_exists_gorensteinInjectiveDimensionLE_maximalIdeal :
    ¬ ∃ n, GorensteinInjectiveDimensionLE n (ModuleCat.of A maximalIdeal) := by
  rintro ⟨n, hn⟩
  have : HasInjectiveDimensionLT (ModuleCat.of A maximalIdeal) (n + 1) :=
    hasInjectiveDimensionLE_of_gorensteinInjectiveDimensionLE n _ hn
  have hRes : HasInjectiveDimensionLT (ModuleCat.of A Res) (n + 1) :=
    retractResMaximal.hasInjectiveDimensionLT (n + 1)
  exact not_hasInjectiveDimensionLT_Res n hRes

end OMA.P_mo_34728

theorem OMA.solution : type_of% @OMA.S_mo_34728.main :=
  ⟨OMA.P_mo_34728.finite_A,
   OMA.P_mo_34728.maximalIdeal_isMaximal,
   OMA.P_mo_34728.maximalIdeal_ne_bot,
   OMA.P_mo_34728.eq_maximalIdeal_of_isMaximal,
   OMA.P_mo_34728.injectiveDimension_A_eq_top,
   OMA.P_mo_34728.not_exists_gorensteinInjectiveDimensionLE_maximalIdeal⟩

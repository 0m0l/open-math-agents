import OMAStatements.S_mo_371653
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup

open OMA.S_mo_371653

namespace OMA.P_mo_371653

lemma smul_zero' {K M : Type} [Group K] [AddCommGroup M] (act : GAction K M) (k : K) :
    act.smul k 0 = 0 := by
  have h := act.smul_add k 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma mem_fixed {K M : Type} [Group K] [AddCommGroup M] {act : GAction K M} {m : M} :
    m ∈ fixedSubgroup act ↔ ∀ k : K, act.smul k m = m := Iff.rfl

lemma mem_ind {G M : Type} [Group G] [AddCommGroup M] {H : Subgroup G} {act : GAction H M}
    {f : G → M} : f ∈ indSubgroup H act ↔ ∀ (g : G) (h : H), f (g * h.val) = act.smul h⁻¹ (f g) :=
  Iff.rfl

lemma smul_mk_eq_iff {G : Type} [Group G] (H : Subgroup G) (k g : G) :
    k • (g : G ⧸ H) = (g : G ⧸ H) ↔ g⁻¹ * k * g ∈ H := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  have e : ((k * g)⁻¹ * g)⁻¹ = g⁻¹ * k * g := by group
  constructor
  · intro h; rw [← e]; exact H.inv_mem h
  · intro h; rw [← inv_inv ((k * g)⁻¹ * g), e]; exact H.inv_mem h

theorem part1 : ∀ (G : Type) [Group G] [Fintype G] (H K : Subgroup G) (g : G),
      ((∀ k : K, k.val • (g : G ⧸ H) = (g : G ⧸ H)) ↔ ∀ k : K, g⁻¹ * k.val * g ∈ H) ∧
      ((∀ h : H, h.val • (g : G ⧸ H) = (g : G ⧸ H)) ↔
        g ∈ Subgroup.normalizer (H : Set G)) := by
  intro G _ _ H K g
  refine ⟨forall_congr' fun k => smul_mk_eq_iff H k.val g, ?_⟩
  simp only [smul_mk_eq_iff]
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro h n
    constructor
    · intro hn; exact h ⟨n, hn⟩
    · intro hn
      have hinj : Function.Injective (fun x : H => (⟨g⁻¹ * x.val * g, h x⟩ : H)) := by
        intro a b hab
        have := congrArg Subtype.val hab
        simp only [mul_left_inj, mul_right_inj] at this
        exact Subtype.ext this
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨g⁻¹ * n * g, hn⟩
      have := congrArg Subtype.val hx
      simp only [mul_left_inj, mul_right_inj] at this
      rw [← this]; exact x.prop
  · intro h k
    exact (h k.val).mp k.prop

/-! ### transport of transfers along an equivariant map -/

section Transport
variable {K₁ K₂ M₁ M₂ : Type} [Group K₁] [Group K₂] [AddCommGroup M₁] [AddCommGroup M₂]

lemma transfer_map [Fintype K₁] [Fintype K₂] (act₁ : GAction K₁ M₁) (act₂ : GAction K₂ M₂)
    (σ : K₁ ≃* K₂) (e : M₁ →+ M₂)
    (he : ∀ k m, e (act₁.smul k m) = act₂.smul (σ k) (e m))
    (L : Subgroup K₁) (m : M₁) (hm : ∀ l : L, act₁.smul l.val m = m) :
    ∃ hm₂ : ∀ l : L.map σ.toMonoidHom, act₂.smul l.val (e m) = e m,
      e (transfer act₁ L m hm) = transfer act₂ (L.map σ.toMonoidHom) (e m) hm₂ := by
  refine ⟨fun l => ?_, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp l.prop
    rw [← hxe]
    change act₂.smul (σ x) (e m) = e m
    rw [← he, hm ⟨x, hx⟩]
  · unfold transfer
    rw [map_sum]
    let E : K₁ ⧸ L ≃ K₂ ⧸ L.map σ.toMonoidHom := Quotient.congr σ.toEquiv (by
      intro a b
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change a⁻¹ * b ∈ L ↔ (σ a)⁻¹ * σ b ∈ L.map σ.toMonoidHom
      rw [Subgroup.mem_map_equiv]
      simp)
    letI : Fintype (K₁ ⧸ L) := Fintype.ofFinite _
    letI : Fintype (K₂ ⧸ L.map σ.toMonoidHom) := Fintype.ofFinite _
    refine Fintype.sum_equiv E _ _ ?_
    intro q
    refine Quotient.inductionOn' q fun a => ?_
    exact he a m

def fixMap (act₁ : GAction K₁ M₁) (act₂ : GAction K₂ M₂) (σ : K₁ ≃* K₂) (e : M₁ →+ M₂)
    (he : ∀ k m, e (act₁.smul k m) = act₂.smul (σ k) (e m)) :
    fixedSubgroup act₁ →+ fixedSubgroup act₂ where
  toFun x := ⟨e x.val, by
    rw [mem_fixed]; intro k
    have h1 := he (σ.symm k) x.val
    rw [σ.apply_symm_apply, (mem_fixed.mp x.prop) (σ.symm k)] at h1
    exact h1.symm⟩
  map_zero' := Subtype.ext (map_zero e)
  map_add' a b := Subtype.ext (map_add e a.val b.val)

lemma fixMap_val (act₁ : GAction K₁ M₁) (act₂ : GAction K₂ M₂) (σ : K₁ ≃* K₂) (e : M₁ →+ M₂)
    (he : ∀ k m, e (act₁.smul k m) = act₂.smul (σ k) (e m)) (x : fixedSubgroup act₁) :
    (fixMap act₁ act₂ σ e he x).val = e x.val := rfl

lemma pt_le [Fintype K₁] [Fintype K₂] (act₁ : GAction K₁ M₁) (act₂ : GAction K₂ M₂)
    (σ : K₁ ≃* K₂) (e : M₁ →+ M₂)
    (he : ∀ k m, e (act₁.smul k m) = act₂.smul (σ k) (e m)) :
    properTransfers act₁ ≤ (properTransfers act₂).comap (fixMap act₁ act₂ σ e he) := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro x ⟨L, hL, m, hm, hx⟩
  obtain ⟨hm₂, heq⟩ := transfer_map act₁ act₂ σ e he L m hm
  show fixMap act₁ act₂ σ e he x ∈ properTransfers act₂
  apply AddSubgroup.subset_closure
  refine ⟨L.map σ.toMonoidHom, ?_, e m, hm₂, ?_⟩
  · intro htop
    apply hL
    rw [← Subgroup.comap_map_eq_self_of_injective (f := σ.toMonoidHom) σ.injective L, htop,
      Subgroup.comap_top]
  · rw [fixMap_val, hx, heq]

end Transport

/-! ### the induced module -/

section Ind
variable {G M : Type} [Group G] [AddCommGroup M] {H : Subgroup G}

open Classical in
noncomputable def rho (act : GAction H M) (y : G) (m : M) : M :=
  if h : y ∈ H then act.smul ⟨y, h⟩ m else 0

lemma rho_pos (act : GAction H M) {y : G} (h : y ∈ H) (m : M) :
    rho act y m = act.smul ⟨y, h⟩ m := by
  unfold rho; rw [dif_pos h]

lemma rho_neg (act : GAction H M) {y : G} (h : y ∉ H) (m : M) : rho act y m = 0 := by
  unfold rho; rw [dif_neg h]

lemma rho_one (act : GAction H M) (m : M) : rho act 1 m = m := by
  rw [rho_pos act H.one_mem]; exact act.one_smul m

lemma rho_mul_right (act : GAction H M) (y : G) (h : H) (m : M) :
    rho act (y * h.val) m = rho act y (act.smul h m) := by
  by_cases hy : y ∈ H
  · rw [rho_pos act (H.mul_mem hy h.prop), rho_pos act hy, ← act.mul_smul]; rfl
  · have : y * h.val ∉ H := fun h' => hy (by simpa using H.mul_mem h' (H.inv_mem h.prop))
    rw [rho_neg act this, rho_neg act hy]

lemma rho_mul_left (act : GAction H M) (h : H) (y : G) (m : M) :
    rho act (h.val * y) m = act.smul h (rho act y m) := by
  by_cases hy : y ∈ H
  · rw [rho_pos act (H.mul_mem h.prop hy), rho_pos act hy, ← act.mul_smul]; rfl
  · have : h.val * y ∉ H := fun h' => hy (by simpa using H.mul_mem (H.inv_mem h.prop) h')
    rw [rho_neg act this, rho_neg act hy, smul_zero']

lemma rho_add (act : GAction H M) (y : G) (m₁ m₂ : M) :
    rho act y (m₁ + m₂) = rho act y m₁ + rho act y m₂ := by
  by_cases hy : y ∈ H
  · rw [rho_pos act hy, rho_pos act hy, rho_pos act hy, act.smul_add]
  · rw [rho_neg act hy, rho_neg act hy, rho_neg act hy, add_zero]

lemma rho_zero (act : GAction H M) (y : G) : rho act y (0 : M) = 0 := by
  by_cases hy : y ∈ H
  · rw [rho_pos act hy, smul_zero']
  · rw [rho_neg act hy]

noncomputable def theta (act : GAction H M) (g : G) : M →+ indSubgroup H act where
  toFun m := ⟨fun x => rho act (x⁻¹ * g) m, by
    rw [mem_ind]
    intro x h
    show rho act ((x * h.val)⁻¹ * g) m = act.smul h⁻¹ (rho act (x⁻¹ * g) m)
    rw [show (x * h.val)⁻¹ * g = (h⁻¹ : H).val * (x⁻¹ * g) by simp [mul_assoc], rho_mul_left]⟩
  map_zero' := Subtype.ext (funext fun x => rho_zero act _)
  map_add' m₁ m₂ := Subtype.ext (funext fun x => rho_add act _ m₁ m₂)

lemma theta_apply (act : GAction H M) (g : G) (m : M) (x : G) :
    (theta act g m).val x = rho act (x⁻¹ * g) m := rfl

def ev (act : GAction H M) (g : G) : indSubgroup H act →+ M where
  toFun f := f.val g
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ev_apply (act : GAction H M) (g : G) (f : indSubgroup H act) : ev act g f = f.val g := rfl

lemma fixed_apply (act : GAction H M) (K : Subgroup G)
    (F : fixedSubgroup (resAction K (indAction H act))) (k : K) (x : G) :
    F.val.val (k.val⁻¹ * x) = F.val.val x :=
  congrArg (fun z : indSubgroup H act => z.val x) ((mem_fixed.mp F.prop) k)

lemma hq {K : Subgroup G} (q : FixedCosets G H K) (k : K) :
    (Quotient.out q.val)⁻¹ * k.val * Quotient.out q.val ∈ H := by
  have h1 : ((Quotient.out q.val : G) : G ⧸ H) = q.val := QuotientGroup.out_eq' q.val
  have h2 := q.prop k
  rw [← h1] at h2
  exact (smul_mk_eq_iff H _ _).mp h2

noncomputable def sig (K : Subgroup G) (q : FixedCosets G H K) : K ≃* conjSubgroupInH q where
  toFun k := ⟨⟨(Quotient.out q.val)⁻¹ * k.val * Quotient.out q.val, hq q k⟩, by
    show Quotient.out q.val * ((Quotient.out q.val)⁻¹ * k.val * Quotient.out q.val) *
      (Quotient.out q.val)⁻¹ ∈ K
    simpa [mul_assoc] using k.prop⟩
  invFun h := ⟨Quotient.out q.val * h.val.val * (Quotient.out q.val)⁻¹, h.prop⟩
  left_inv k := Subtype.ext (by simp [mul_assoc])
  right_inv h := Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  map_mul' a b := Subtype.ext (Subtype.ext (by simp [mul_assoc]))

lemma ev_equiv (act : GAction H M) (K : Subgroup G) (q : FixedCosets G H K) (k : K)
    (f : indSubgroup H act) :
    ev act (Quotient.out q.val) ((resAction K (indAction H act)).smul k f) =
      (conjAction act q).smul (sig K q k) (ev act (Quotient.out q.val) f) := by
  have hk := hq q k
  set g := Quotient.out q.val with hg
  have hm : g⁻¹ * k.val⁻¹ * g ∈ H := by
    have := H.inv_mem hk
    rwa [show (g⁻¹ * k.val * g)⁻¹ = g⁻¹ * k.val⁻¹ * g by group] at this
  let h' : H := ⟨g⁻¹ * k.val⁻¹ * g, hm⟩
  have h1 := (mem_ind.mp f.prop) g h'
  have e1 : g * h'.val = k.val⁻¹ * g := by show g * (g⁻¹ * k.val⁻¹ * g) = _; group
  have e2 : h'⁻¹ = (sig K q k).val :=
    Subtype.ext (by show (g⁻¹ * k.val⁻¹ * g)⁻¹ = g⁻¹ * k.val * g; group)
  rw [e1, e2] at h1
  exact h1

lemma theta_equiv (act : GAction H M) (K : Subgroup G) (q : FixedCosets G H K)
    (h : conjSubgroupInH q) (m : M) :
    theta act (Quotient.out q.val) ((conjAction act q).smul h m) =
      (resAction K (indAction H act)).smul ((sig K q).symm h) (theta act (Quotient.out q.val) m) := by
  apply Subtype.ext; funext x
  show rho act (x⁻¹ * Quotient.out q.val) (act.smul h.val m) =
    rho act (((Quotient.out q.val * h.val.val * (Quotient.out q.val)⁻¹)⁻¹ * x)⁻¹ *
      Quotient.out q.val) m
  rw [← rho_mul_right]
  congr 1; group

open Classical in
noncomputable def cut (act : GAction H M) (P : G ⧸ H → Prop) (f : indSubgroup H act) :
    indSubgroup H act :=
  ⟨fun x => if P (x : G ⧸ H) then f.val x else 0, by
    rw [mem_ind]; intro x h
    show (if P ((x * h.val : G) : G ⧸ H) then f.val (x * h.val) else 0) =
      act.smul h⁻¹ (if P (x : G ⧸ H) then f.val x else 0)
    rw [QuotientGroup.mk_mul_of_mem x h.prop]
    split_ifs
    · exact (mem_ind.mp f.prop) x h
    · exact (smul_zero' act _).symm⟩

open Classical in
lemma cut_apply (act : GAction H M) (P : G ⧸ H → Prop) (f : indSubgroup H act) (x : G) :
    (cut act P f).val x = if P (x : G ⧸ H) then f.val x else 0 := rfl

lemma cut_smul (act : GAction H M) (K : Subgroup G) (P : G ⧸ H → Prop)
    (F : fixedSubgroup (resAction K (indAction H act))) (k : K)
    (hP : ∀ y : G ⧸ H, P (k.val⁻¹ • y) ↔ P y) :
    (resAction K (indAction H act)).smul k (cut act P F.val) = cut act P F.val := by
  apply Subtype.ext; funext x
  show (cut act P F.val).val (k.val⁻¹ * x) = (cut act P F.val).val x
  rw [cut_apply, cut_apply, fixed_apply act K F k x]
  rw [show ((k.val⁻¹ * x : G) : G ⧸ H) = k.val⁻¹ • (x : G ⧸ H) from
    rfl]
  by_cases h : P (x : G ⧸ H)
  · rw [if_pos ((hP _).mpr h), if_pos h]
  · rw [if_neg (mt (hP _).mp h), if_neg h]

lemma transfer_spec {K X : Type} [Group K] [Fintype K] [AddCommGroup X] (act : GAction K X)
    (L : Subgroup K) (m : X) (hm : ∀ l : L, act.smul l.val m = m) (t : K ⧸ L → X)
    (ht : ∀ k : K, t (k : K ⧸ L) = act.smul k m) :
    transfer act L m hm = (letI : Fintype (K ⧸ L) := Fintype.ofFinite _; ∑ q, t q) := by
  unfold transfer
  apply Finset.sum_congr rfl
  intro q _
  refine QuotientGroup.induction_on q fun k => ?_
  exact (ht k).symm

def evF (act : GAction H M) (K : Subgroup G) (x : G) :
    fixedSubgroup (resAction K (indAction H act)) →+ M :=
  (ev act x).comp (AddSubgroup.subtype _)

lemma evF_apply (act : GAction H M) (K : Subgroup G) (x : G)
    (F : fixedSubgroup (resAction K (indAction H act))) : evF act K x F = F.val.val x := rfl

theorem nonfixed_mem [Finite G] (act : GAction H M) (K : Subgroup G) [Fintype K]
    (F : fixedSubgroup (resAction K (indAction H act)))
    (hF : ∀ x : G, (∀ k : K, k.val • (x : G ⧸ H) = (x : G ⧸ H)) → F.val.val x = 0) :
    F ∈ properTransfers (resAction K (indAction H act)) := by
  classical
  haveI : Fintype (MulAction.orbitRel.Quotient K (G ⧸ H)) := Fintype.ofFinite _
  have orbit_inv : ∀ (ω : MulAction.orbitRel.Quotient K (G ⧸ H)) (k : K) (y : G ⧸ H),
      (k • y ∈ ω.orbit ↔ y ∈ ω.orbit) := by
    intro ω k y
    rw [MulAction.orbitRel.Quotient.mem_orbit, MulAction.orbitRel.Quotient.mem_orbit]
    have : (Quotient.mk'' (k • y) : MulAction.orbitRel.Quotient K (G ⧸ H)) = Quotient.mk'' y :=
      Quotient.sound' (MulAction.mem_orbit y k)
    rw [this]
  have orb_of : ∀ (ω : MulAction.orbitRel.Quotient K (G ⧸ H)) (y : G ⧸ H), y ∈ ω.orbit →
      y ∈ MulAction.orbit K (Quotient.out ω) := by
    intro ω y hy
    have h1 : (Quotient.mk'' y : MulAction.orbitRel.Quotient K (G ⧸ H)) =
        Quotient.mk'' (Quotient.out ω) :=
      (MulAction.orbitRel.Quotient.mem_orbit.mp hy).trans (Quotient.out_eq' ω).symm
    exact Quotient.exact' h1
  let y : MulAction.orbitRel.Quotient K (G ⧸ H) →
      fixedSubgroup (resAction K (indAction H act)) :=
    fun ω => ⟨cut act (· ∈ ω.orbit) F.val, by
      rw [mem_fixed]; intro k
      apply cut_smul
      intro z
      exact orbit_inv ω k⁻¹ z⟩
  have hsum : F = ∑ ω, y ω := by
    apply Subtype.ext; apply Subtype.ext; funext x
    show evF act K x F = evF act K x (∑ ω, y ω)
    rw [map_sum, evF_apply]
    show F.val.val x = ∑ ω : MulAction.orbitRel.Quotient K (G ⧸ H),
      (cut act (· ∈ ω.orbit) F.val).val x
    simp only [cut_apply]
    rw [Finset.sum_eq_single (Quotient.mk'' (x : G ⧸ H))]
    · rw [if_pos (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)]
    · intro ω _ hω
      rw [if_neg]
      intro hmem; exact hω (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm
    · intro h; simp at h
  have hmem : ∀ ω, y ω ∈ properTransfers (resAction K (indAction H act)) := by
    intro ω
    set c : G ⧸ H := Quotient.out ω with hc
    have hcω : c ∈ ω.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' ω)
    by_cases hS : MulAction.stabilizer K c = ⊤
    · have hstab : ∀ k' : K, k' • c = c := fun k' =>
        MulAction.mem_stabilizer_iff.mp (by rw [hS]; exact Subgroup.mem_top k')
      have : y ω = 0 := by
        apply Subtype.ext; apply Subtype.ext; funext x
        show (cut act (· ∈ ω.orbit) F.val).val x = 0
        rw [cut_apply]
        split_ifs with hx
        · apply hF
          obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (orb_of ω _ hx)
          intro k'
          rw [← hk, hstab k]
          exact hstab k'
        · rfl
      rw [this]; exact zero_mem _
    · apply AddSubgroup.subset_closure
      have hfix : ∀ l : MulAction.stabilizer K c,
          (resAction K (indAction H act)).smul l.val (cut act (· = c) F.val) =
            cut act (· = c) F.val := by
        intro l
        apply cut_smul
        intro z
        have hl : l.val.val • c = c := MulAction.mem_stabilizer_iff.mp l.prop
        show l.val.val⁻¹ • z = c ↔ z = c
        rw [inv_smul_eq_iff, hl]
      refine ⟨MulAction.stabilizer K c, hS, cut act (· = c) F.val, hfix, ?_⟩
      rw [transfer_spec _ _ _ hfix
        (fun q => cut act (· = MulAction.ofQuotientStabilizer K c q) F.val)]
      · apply Subtype.ext; funext x
        show (cut act (· ∈ ω.orbit) F.val).val x = ev act x _
        rw [map_sum, cut_apply]
        simp only [ev_apply, cut_apply]
        by_cases hx : (x : G ⧸ H) ∈ ω.orbit
        · rw [if_pos hx]
          obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (orb_of ω _ hx)
          rw [Finset.sum_eq_single (k : K ⧸ MulAction.stabilizer K c)]
          · rw [MulAction.ofQuotientStabilizer_mk, if_pos hk.symm]
          · intro b _ hb
            rw [if_neg]
            intro h
            apply hb
            apply MulAction.injective_ofQuotientStabilizer
            rw [← h, MulAction.ofQuotientStabilizer_mk, hk]
          · intro h; simp at h
        · rw [if_neg hx]
          refine (Finset.sum_eq_zero ?_).symm
          intro q _
          rw [if_neg]
          intro h
          apply hx
          obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
          rw [MulAction.ofQuotientStabilizer_mk] at h
          rw [h]
          exact (orbit_inv ω k c).mpr hcω
      · intro k
        apply Subtype.ext; funext x
        show (cut act (· = MulAction.ofQuotientStabilizer K c (k : K ⧸ _)) F.val).val x =
          (cut act (· = c) F.val).val (k.val⁻¹ * x)
        rw [cut_apply, cut_apply, MulAction.ofQuotientStabilizer_mk, fixed_apply act K F k x]
        rw [show ((k.val⁻¹ * x : G) : G ⧸ H) = k.val⁻¹ • (x : G ⧸ H) from
          rfl]
        have : ((x : G ⧸ H) = k • c) ↔ (k.val⁻¹ • (x : G ⧸ H) = c) := by
          rw [inv_smul_eq_iff]; rfl
        by_cases h : (x : G ⧸ H) = k • c
        · rw [if_pos h, if_pos (this.mp h)]
        · rw [if_neg h, if_neg (mt this.mpr h)]
  rw [hsum]
  exact AddSubgroup.sum_mem _ fun ω _ => hmem ω

end Ind

/-! ### the splitting isomorphism -/

section Split
variable {G M : Type} [Group G] [AddCommGroup M] {H : Subgroup G}

noncomputable def alphaQ (act : GAction H M) (K : Subgroup G) [Fintype K]
    (q : FixedCosets G H K) [Fintype (conjSubgroupInH q)] :
    GeomFixed (resAction K (indAction H act)) →+ GeomFixed (conjAction act q) :=
  QuotientAddGroup.map _ _
    (fixMap _ _ (sig K q) (ev act (Quotient.out q.val)) (ev_equiv act K q))
    (pt_le _ _ _ _ _)

noncomputable def betaQ (act : GAction H M) (K : Subgroup G) [Fintype K]
    (q : FixedCosets G H K) [Fintype (conjSubgroupInH q)] :
    GeomFixed (conjAction act q) →+ GeomFixed (resAction K (indAction H act)) :=
  QuotientAddGroup.map _ _
    (fixMap _ _ (sig K q).symm (theta act (Quotient.out q.val)) (theta_equiv act K q))
    (pt_le _ _ _ _ _)

lemma gf_surj {K N : Type} [Group K] [Fintype K] [AddCommGroup N] (a : GAction K N)
    (z : GeomFixed a) : ∃ m : fixedSubgroup a, (QuotientAddGroup.mk m : GeomFixed a) = z :=
  QuotientAddGroup.mk_surjective z

lemma out_ne {K : Subgroup G} {q q' : FixedCosets G H K} (h : q ≠ q') :
    (Quotient.out q'.val)⁻¹ * Quotient.out q.val ∉ H := by
  intro hm
  apply h
  apply Subtype.ext
  have := (QuotientGroup.eq (s := H)).mpr hm
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  exact this.symm

lemma ab_same (act : GAction H M) (K : Subgroup G) [Fintype K]
    (q : FixedCosets G H K) [Fintype (conjSubgroupInH q)] (z : GeomFixed (conjAction act q)) :
    alphaQ act K q (betaQ act K q z) = z := by
  obtain ⟨m, rfl⟩ := gf_surj _ z
  have h : fixMap _ _ (sig K q) (ev act (Quotient.out q.val)) (ev_equiv act K q)
      (fixMap _ _ (sig K q).symm (theta act (Quotient.out q.val)) (theta_equiv act K q) m) = m :=
    Subtype.ext (by
      show rho act ((Quotient.out q.val)⁻¹ * Quotient.out q.val) m.val = m.val
      rw [inv_mul_cancel, rho_one])
  exact congrArg (QuotientAddGroup.mk (s := properTransfers (conjAction act q))) h

lemma ab_diff (act : GAction H M) (K : Subgroup G) [Fintype K]
    [∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q)]
    (q q' : FixedCosets G H K) (hne : q ≠ q') (z : GeomFixed (conjAction act q)) :
    alphaQ act K q' (betaQ act K q z) = 0 := by
  obtain ⟨m, rfl⟩ := gf_surj _ z
  have : fixMap _ _ (sig K q') (ev act (Quotient.out q'.val)) (ev_equiv act K q')
      (fixMap _ _ (sig K q).symm (theta act (Quotient.out q.val)) (theta_equiv act K q) m) = 0 :=
    Subtype.ext (by
      show rho act ((Quotient.out q'.val)⁻¹ * Quotient.out q.val) m.val = 0
      exact rho_neg act (out_ne hne) _)
  exact (congrArg (QuotientAddGroup.mk (s := properTransfers (conjAction act q'))) this).trans
    (QuotientAddGroup.mk_zero _)

theorem split [Fintype G] (H K : Subgroup G) (act : GAction H M) [Fintype K]
    [∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q)] :
    Nonempty (GeomFixed (resAction K (indAction H act)) ≃+
      ∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) := by
  classical
  haveI : Fintype (FixedCosets G H K) := Fintype.ofFinite _
  let α : GeomFixed (resAction K (indAction H act)) →+
      ∀ q : FixedCosets G H K, GeomFixed (conjAction act q) :=
    Pi.addMonoidHom fun q => alphaQ act K q
  let β : (∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) →+
      GeomFixed (resAction K (indAction H act)) :=
    ∑ q, (betaQ act K q).comp (Pi.evalAddMonoidHom (fun q => GeomFixed (conjAction act q)) q)
  have hβ : ∀ y, β y = ∑ q, betaQ act K q (y q) := by
    intro y
    simp only [β, AddMonoidHom.finset_sum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
  have hα : ∀ z q, α z q = alphaQ act K q z := fun _ _ => rfl
  have hright : ∀ y, α (β y) = y := by
    intro y; funext q'
    rw [hα, hβ, map_sum]
    rw [Finset.sum_eq_single q']
    · exact ab_same act K q' (y q')
    · intro b _ hb; exact ab_diff act K b q' hb (y b)
    · intro h; simp at h
  have hleft : ∀ z, β (α z) = z := by
    intro z
    obtain ⟨f, rfl⟩ := gf_surj _ z
    rw [hβ]
    let xs : FixedCosets G H K → fixedSubgroup (resAction K (indAction H act)) := fun q =>
      fixMap _ _ (sig K q).symm (theta act (Quotient.out q.val)) (theta_equiv act K q)
        (fixMap _ _ (sig K q) (ev act (Quotient.out q.val)) (ev_equiv act K q) f)
    have hba : ∀ q, betaQ act K q (α (QuotientAddGroup.mk f) q) =
        QuotientAddGroup.mk' (properTransfers (resAction K (indAction H act))) (xs q) :=
      fun q => rfl
    rw [Finset.sum_congr rfl (fun q _ => hba q)]
    refine (map_sum (QuotientAddGroup.mk' (properTransfers (resAction K (indAction H act))))
      xs Finset.univ).symm.trans ?_
    apply (QuotientAddGroup.eq).mpr
    apply nonfixed_mem
    intro x hx
    let q₀ : FixedCosets G H K := ⟨(x : G ⧸ H), hx⟩
    rw [← evF_apply, map_add, map_neg, map_sum]
    simp only [xs, evF_apply, fixMap_val, ev_apply, theta_apply]
    rw [Finset.sum_eq_single q₀]
    · have hx0 : x⁻¹ * Quotient.out q₀.val ∈ H := by
        have : (x : G ⧸ H) = ((Quotient.out q₀.val : G) : G ⧸ H) :=
          (QuotientGroup.out_eq' q₀.val).symm
        exact (QuotientGroup.eq (s := H)).mp this
      rw [rho_pos act hx0]
      set g := Quotient.out q₀.val with hg
      have hm : g⁻¹ * x ∈ H := by
        have := H.inv_mem hx0
        rwa [show (x⁻¹ * g)⁻¹ = g⁻¹ * x by group] at this
      have h1 := (mem_ind.mp f.val.prop) g ⟨g⁻¹ * x, hm⟩
      have e1 : g * (g⁻¹ * x) = x := by group
      have e2 : (⟨g⁻¹ * x, hm⟩ : H)⁻¹ = ⟨x⁻¹ * g, hx0⟩ :=
        Subtype.ext (by show (g⁻¹ * x)⁻¹ = x⁻¹ * g; group)
      rw [e2] at h1
      change f.val.val (g * (g⁻¹ * x)) = _ at h1
      rw [e1] at h1
      rw [← h1, neg_add_cancel]
    · intro b _ hb
      apply rho_neg act
      intro hm
      apply hb
      apply Subtype.ext
      have := (QuotientGroup.eq (s := H)).mpr hm
      rw [QuotientGroup.out_eq'] at this
      exact this.symm
    · intro h; simp at h
  exact ⟨AddEquiv.mk ⟨α, β, hleft, hright⟩ (map_add α)⟩

end Split

theorem part2 : ∀ (G M : Type) [Group G] [Fintype G] [AddCommGroup M]
      (H K : Subgroup G) (act : GAction H M),
      letI : Fintype K := Fintype.ofFinite K
      letI : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) :=
        fun _ => Fintype.ofFinite _
      Nonempty (GeomFixed (resAction K (indAction H act)) ≃+
        ∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) := by
  intro G M _ _ _ H K act
  exact @split G M _ _ _ H K act (Fintype.ofFinite K) (fun _ => Fintype.ofFinite _)

theorem part3 : ∀ (G M : Type) [Group G] [Fintype G] [AddCommGroup M]
      (H K : Subgroup G) (act : GAction H M),
      letI : Fintype K := Fintype.ofFinite K
      (∀ g : G, ∃ k : K, g⁻¹ * k.val * g ∉ H) →
      Subsingleton (GeomFixed (resAction K (indAction H act))) := by
  intro G M _ _ _ H K act
  letI : Fintype K := Fintype.ofFinite K
  intro hyp
  letI : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) := fun _ => Fintype.ofFinite _
  obtain ⟨e⟩ := split H K act
  have hE : IsEmpty (FixedCosets G H K) := by
    constructor
    intro q
    obtain ⟨k, hk⟩ := hyp (Quotient.out q.val)
    exact hk (hq q k)
  haveI : Subsingleton (∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) :=
    ⟨fun a b => funext fun q => (hE.false q).elim⟩
  exact e.injective.subsingleton

/-! ### the concrete `S₃` computations -/

lemma mem_H2 (g : Equiv.Perm (Fin 3)) : g ∈ s3Order2 ↔ g = 1 ∨ g = Equiv.swap 0 1 := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h2 : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by rw [zpow_two]; decide
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · left; rw [zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

lemma mem_H3 (g : Equiv.Perm (Fin 3)) : g ∈ s3Order3 ↔
    g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      g = (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2) := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (3 : ℤ) = 1 := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]; decide
    obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 :=
      ⟨k / 3, by omega⟩
    · left; rw [zpow_mul, h3, one_zpow]
    · right; left; rw [zpow_add, zpow_mul, h3, one_zpow, one_mul, zpow_one]
    · right; right; rw [zpow_add, zpow_mul, h3, one_zpow, one_mul, zpow_two]
  · rintro (rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)

lemma conj_H2 : ∀ g : Equiv.Perm (Fin 3),
    (g⁻¹ * Equiv.swap 0 1 * g = 1 ∨ g⁻¹ * Equiv.swap 0 1 * g = Equiv.swap 0 1) →
      (g = 1 ∨ g = Equiv.swap 0 1) := by decide

lemma conj_H3_H2 : ∀ g : Equiv.Perm (Fin 3),
    ¬ (g⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * g = 1 ∨
      g⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * g = Equiv.swap 0 1) := by decide

lemma H3_normal (g k : Equiv.Perm (Fin 3)) (hk : k ∈ s3Order3) : g⁻¹ * k * g ∈ s3Order3 := by
  have key : ∀ g k : Equiv.Perm (Fin 3),
      (k = 1 ∨ k = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        k = (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2)) →
      (g⁻¹ * k * g = 1 ∨ g⁻¹ * k * g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        g⁻¹ * k * g = (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2)) := by
    decide
  exact (mem_H3 _).mpr (key g k ((mem_H3 k).mp hk))

lemma H3_cosets : ∀ g : Equiv.Perm (Fin 3),
    (g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        g = (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2)) ∨
    ((Equiv.swap 0 1)⁻¹ * g = 1 ∨ (Equiv.swap 0 1)⁻¹ * g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        (Equiv.swap 0 1)⁻¹ * g =
          (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2)) := by
  decide

lemma out_mem_H2 (q : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) :
    Quotient.out q.val ∈ s3Order2 := by
  have h := hq q ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩
  exact (mem_H2 _).mpr (conj_H2 _ ((mem_H2 _).mp h))

lemma nontriv_two {P : Type} [Group P] [Fintype P] (hP : Nat.card P = 2) (act : GAction P ℤ)
    (htriv : ∀ p m, act.smul p m = m) : Nontrivial (GeomFixed act) := by
  have hle : properTransfers act ≤
      (AddSubgroup.zmultiples (2 : ℤ)).comap (fixedSubgroup act).subtype := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ⟨L, hL, m, hm, hx⟩
    show x.val ∈ AddSubgroup.zmultiples (2 : ℤ)
    rw [hx]
    have hidx : L.index = 2 := by
      have h1 := Subgroup.index_mul_card L
      rw [hP] at h1
      have h2 : L.index ≠ 1 := mt Subgroup.index_eq_one.mp hL
      have h3 : L.index ∣ 2 := ⟨_, h1.symm⟩
      have h4 := Nat.le_of_dvd (by norm_num) h3
      have h5 : L.index ≠ 0 := by
        intro h; rw [h, zero_mul] at h1; omega
      omega
    rw [transfer_spec act L m hm (fun _ => m) (fun k => (htriv k m).symm)]
    simp only [Finset.sum_const, Finset.card_univ]
    rw [← @Nat.card_eq_fintype_card (P ⧸ L) (Fintype.ofFinite _)]
    change L.index • m ∈ _
    rw [hidx]
    exact ⟨m, by show m • (2 : ℤ) = 2 • m; rw [smul_eq_mul, two_nsmul]; ring⟩
  refine ⟨⟨QuotientAddGroup.mk ⟨1, fun _ => htriv _ _⟩, 0, ?_⟩⟩
  intro h
  have h1 := (QuotientAddGroup.eq_zero_iff _).mp h
  have h2 := AddSubgroup.mem_comap.mp (hle h1)
  have h3 := Int.mem_zmultiples_iff.mp h2
  change (2 : ℤ) ∣ 1 at h3
  omega

theorem part4 :
    (letI : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) := Fintype.ofFinite _
     letI : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) := Fintype.ofFinite _
     letI : Fintype s3Order2 := Fintype.ofFinite _
     letI : Fintype s3Order3 := Fintype.ofFinite _
     Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) = 1 ∧
     Nontrivial (GeomFixed (resAction s3Order2 (indAction s3Order2 (trivAction s3Order2 ℤ)))) ∧
     Subsingleton (GeomFixed (resAction s3Order3 (indAction s3Order2 (trivAction s3Order2 ℤ)))) ∧
     Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) = 2) := by
  letI : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) := Fintype.ofFinite _
  letI : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) := Fintype.ofFinite _
  letI : Fintype s3Order2 := Fintype.ofFinite _
  letI : Fintype s3Order3 := Fintype.ofFinite _
  -- the fixed coset `1 · H₂`
  let q₀ : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2 :=
    ⟨((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order2), fun k => by
      rw [smul_mk_eq_iff]; simpa using k.prop⟩
  have huniq : ∀ q : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2, q = q₀ := by
    intro q
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' q.val]
    show ((Quotient.out q.val : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order2) =
      ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order2)
    rw [QuotientGroup.eq]
    simpa using s3Order2.inv_mem (out_mem_H2 q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Fintype.card_eq_one_iff.mpr ⟨q₀, huniq⟩
  · haveI : ∀ q : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2,
        Fintype (conjSubgroupInH q) := fun _ => Fintype.ofFinite _
    obtain ⟨e⟩ := split s3Order2 s3Order2 (trivAction s3Order2 ℤ)
    have hcard2 : Nat.card s3Order2 = 2 := by
      rw [s3Order2, Nat.card_zpowers]
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by decide) (by decide)
    haveI : Nontrivial (GeomFixed (conjAction (trivAction s3Order2 ℤ) q₀)) := by
      apply nontriv_two _ _ (fun _ _ => rfl)
      have htop : conjSubgroupInH q₀ = ⊤ := by
        rw [eq_top_iff]
        intro h _
        show Quotient.out q₀.val * h.val * (Quotient.out q₀.val)⁻¹ ∈ s3Order2
        have := out_mem_H2 q₀
        exact mul_mem (mul_mem this h.prop) (inv_mem this)
      rw [htop, Subgroup.card_top, hcard2]
    haveI := Pi.nontrivial_at (f := fun q => GeomFixed (conjAction (trivAction s3Order2 ℤ) q)) q₀
    exact e.symm.injective.nontrivial
  · apply part3
    intro g
    refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, Subgroup.mem_zpowers _⟩, ?_⟩
    rw [mem_H2]
    exact conj_H3_H2 g
  · have hall : ∀ q : Equiv.Perm (Fin 3) ⧸ s3Order3, ∀ k : s3Order3, k.val • q = q := by
      intro q k
      rw [← QuotientGroup.out_eq' q, smul_mk_eq_iff]
      exact H3_normal _ _ k.prop
    rw [Fintype.card_eq_nat_card, Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    have h1 := Subgroup.index_mul_card s3Order3
    have hc3 : Nat.card s3Order3 = 3 := by
      rw [s3Order3, Nat.card_zpowers]
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)
    rw [hc3, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1
    change Subgroup.index s3Order3 = 2
    have : (3 : ℕ).factorial = 6 := rfl
    omega

theorem final : type_of% @OMA.S_mo_371653.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P_mo_371653

theorem OMA.solution : type_of% @OMA.S_mo_371653.main :=
  OMA.P_mo_371653.final

import OMAStatements.S_mo_145183
import Mathlib
namespace OMA.S_mo_145183

theorem F_mk {A B : Type*} (p : Cycles A →+ Cycles B) (R : AddSubgroup (Cycles A))
    (S : AddSubgroup (Cycles B)) (h : R.map p ≤ S) (x : Cycles A) :
    chowPush p R S h (QuotientAddGroup.mk' R x) = QuotientAddGroup.mk' S (p x) := rfl

theorem F_zero {A B : Type*} (p : Cycles A →+ Cycles B) (R : AddSubgroup (Cycles A))
    (S : AddSubgroup (Cycles B)) (h : R.map p ≤ S) (x : Cycles A) :
    chowPush p R S h (QuotientAddGroup.mk' R x) = 0 ↔ p x ∈ S := by
  rw [F_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem part1 {A B : Type*} (p : Cycles A →+ Cycles B) (R : AddSubgroup (Cycles A))
    (S : AddSubgroup (Cycles B)) (h : R.map p ≤ S) :
    (chowPush p R S h).ker = (S.comap p).map (QuotientAddGroup.mk' R) := by
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [AddMonoidHom.mem_ker]
    change chowPush p R S h (QuotientAddGroup.mk' R x) = 0 ↔ _
    rw [F_zero]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have : QuotientAddGroup.mk' R x = QuotientAddGroup.mk' R y := hyx.symm
      rw [← F_zero p R S h, this]
      exact (F_zero p R S h y).2 hy

theorem part2 {A B : Type*} (p : Cycles A →+ Cycles B) (R : AddSubgroup (Cycles A))
    (S : AddSubgroup (Cycles B)) (h : R.map p ≤ S) :
    (chowPush p R S h).ker = p.ker.map (QuotientAddGroup.mk' R) ↔ S ⊓ p.range = R.map p := by
  rw [part1]
  constructor
  · intro H
    apply le_antisymm
    · rintro y ⟨hyS, x, rfl⟩
      have : QuotientAddGroup.mk' R x ∈ (S.comap p).map (QuotientAddGroup.mk' R) := ⟨x, hyS, rfl⟩
      rw [H] at this
      obtain ⟨k, hk, hkx⟩ := this
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hkx
      refine ⟨-k + x, hkx, ?_⟩
      rw [map_add, map_neg, AddMonoidHom.mem_ker.1 hk, neg_zero, zero_add]
    · exact le_inf h (AddSubgroup.map_le_range p R)
  · intro H
    apply le_antisymm
    · rintro z ⟨x, hx, rfl⟩
      have hx' : p x ∈ S ⊓ p.range := ⟨hx, x, rfl⟩
      rw [H] at hx'
      obtain ⟨r, hr, hrx⟩ := hx'
      refine ⟨x - r, ?_, ?_⟩
      · show x - r ∈ p.ker
        rw [AddMonoidHom.mem_ker, map_sub, hrx, sub_self]
      · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
        have : -(x - r) + x = r := by abel
        rw [this]; exact hr
    · rintro z ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      show p x ∈ S
      rw [AddMonoidHom.mem_ker.1 hx]
      exact S.zero_mem


theorem push_none {A B : Type*} (image : A → Option B) (degree : A → ℕ) (a : A) (n : ℤ)
    (h : image a = none) : push image degree (Finsupp.single a n) = 0 := by
  unfold push
  rw [Finsupp.liftAddHom_apply_single, h]
  rfl

theorem push_some {A B : Type*} (image : A → Option B) (degree : A → ℕ) (a : A) (b : B) (n : ℤ)
    (h : image a = some b) : push image degree (Finsupp.single a n) = Finsupp.single b (degree a * n) := by
  unfold push
  rw [Finsupp.liftAddHom_apply_single, h]
  rfl

theorem geom_le_ker {A B : Type*} (image : A → Option B) (degree : A → ℕ)
    (hdeg : ∀ a b, image a = some b → degree a = 1) :
    geometric image ≤ (push image degree).ker := by
  unfold geometric
  rw [AddSubgroup.closure_le]
  rintro x (⟨a, ha, rfl⟩ | ⟨a, a', b, ha, ha', rfl⟩)
  · exact push_none image degree a 1 ha
  · show push image degree (basis a - basis a') = 0
    unfold basis
    rw [map_sub, push_some image degree a b 1 ha, push_some image degree a' b 1 ha',
      hdeg a b ha, hdeg a' b ha', sub_self]

theorem ker_le_geom {A B : Type*} (image : A → Option B) (degree : A → ℕ)
    (hdeg : ∀ a b, image a = some b → degree a = 1) :
    (push image degree).ker ≤ geometric image := by
  classical
  intro x hx
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a0⟩⟩
  · rw [Subsingleton.elim x 0]; exact AddSubgroup.zero_mem _
  let s' : B → A := fun b => if h : ∃ a, image a = some b then h.choose else a0
  have hs' : ∀ a b, image a = some b → image (s' b) = some b := by
    intro a b hab
    have h : ∃ a, image a = some b := ⟨a, hab⟩
    simp only [s', dif_pos h]
    exact h.choose_spec
  let T : Cycles A →+ Cycles A := (Finsupp.mapDomain.addMonoidHom s').comp (push image degree)
  have key : ∀ y, y - T y ∈ geometric image := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have : f + g - T (f + g) = (f - T f) + (g - T g) := by rw [map_add]; abel
      rw [this]; exact AddSubgroup.add_mem _ hf hg
    | single a n =>
      rcases hia : image a with _ | b
      · have : T (Finsupp.single a n) = 0 := by
          show Finsupp.mapDomain.addMonoidHom s' (push image degree (Finsupp.single a n)) = 0
          rw [push_none image degree a n hia, map_zero]
        rw [this, sub_zero]
        have : Finsupp.single a n = n • basis a := by
          unfold basis; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [this]
        exact (geometric image).zsmul_mem (by
          unfold geometric; exact AddSubgroup.subset_closure (Or.inl ⟨a, hia, rfl⟩)) n
      · have : T (Finsupp.single a n) = Finsupp.single (s' b) n := by
          show Finsupp.mapDomain.addMonoidHom s' (push image degree (Finsupp.single a n)) = _
          rw [push_some image degree a b n hia, hdeg a b hia, Nat.cast_one, one_mul]
          exact Finsupp.mapDomain_single
        rw [this]
        have : Finsupp.single a n - Finsupp.single (s' b) n = n • (basis a - basis (s' b)) := by
          unfold basis; rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [this]
        exact (geometric image).zsmul_mem (by
          unfold geometric; exact AddSubgroup.subset_closure
            (Or.inr ⟨a, s' b, b, hia, hs' a b hia, rfl⟩)) n
  have hT : T x = 0 := by
    show Finsupp.mapDomain.addMonoidHom s' (push image degree x) = 0
    rw [AddMonoidHom.mem_ker.1 hx, map_zero]
  have := key x
  rwa [hT, sub_zero] at this

theorem part3 {A B U V : Type*} (image : A → Option B) (degree : A → ℕ)
    (divUp : U → Cycles A) (divDown : V → Cycles B)
    (compat : (relations divUp).map (push image degree) ≤ relations divDown)
    (hdeg : ∀ a b, image a = some b → degree a = 1)
    (hlift : ∀ v, ∃ u, push image degree (divUp u) = divDown v) :
    (chowPush (push image degree) (relations divUp) (relations divDown) compat).ker =
      (geometric image).map (QuotientAddGroup.mk' (relations divUp)) := by
  rw [part1]
  have hS : relations divDown ≤ (relations divUp).map (push image degree) := by
    unfold relations
    rw [AddSubgroup.closure_le]
    rintro y ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hlift v
    exact ⟨divUp u, AddSubgroup.subset_closure ⟨u, rfl⟩, hu⟩
  apply le_antisymm
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hrx⟩ := hS hx
    refine ⟨x - r, ker_le_geom image degree hdeg ?_, ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hrx, sub_self]
    · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have : -(x - r) + x = r := by abel
      rw [this]; exact hr
  · rintro z ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    show push image degree x ∈ relations divDown
    rw [AddMonoidHom.mem_ker.1 (geom_le_ker image degree hdeg hx)]
    exact AddSubgroup.zero_mem _

end OMA.S_mo_145183

open OMA.S_mo_145183 in
theorem OMA.solution : type_of% @OMA.S_mo_145183.main := by
  intro A B U V image degree divUp divDown compat p R S q F
  refine ⟨part1 _ _ _ compat, part2 _ _ _ compat, fun hdeg hlift => part3 image degree divUp divDown compat
    hdeg hlift, ?_⟩
  rintro ⟨e, he⟩ hlift
  have hdeg : ∀ a b, image a = some b → degree a = 1 := fun a b _ => (he a).2
  have hg : geometric image = ⊥ := by
    apply le_antisymm _ bot_le
    unfold geometric
    rw [AddSubgroup.closure_le]
    rintro x (⟨a, ha, rfl⟩ | ⟨a, a', b, ha, ha', rfl⟩)
    · rw [(he a).1] at ha; cases ha
    · have h1 := (he a).1
      have h2 := (he a').1
      rw [ha, Option.some.injEq] at h1
      rw [ha', Option.some.injEq] at h2
      have : a = a' := e.injective (h1.symm.trans h2)
      subst this
      simp
  have hk := part3 image degree divUp divDown compat hdeg hlift
  rw [hg, AddSubgroup.map_bot] at hk
  exact (injective_iff_map_eq_zero F).2 fun z hz => by
    have : z ∈ F.ker := hz
    rw [show F.ker = ⊥ from hk] at this
    exact this

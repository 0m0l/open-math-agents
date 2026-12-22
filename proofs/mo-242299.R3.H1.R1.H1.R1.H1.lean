import OMAReductions.R_mo_242299_R3_H1_R1_H1_R1

namespace LeftToSolve.MO242299CentralLayer

open scoped commutatorElement

private def cosetEmbedding {G : Type*} [Group G] (H K : Subgroup G) :
    (K ⧸ H.subgroupOf K) ↪ G ⧸ H where
  toFun := Quotient.map' (fun k : K => (k : G)) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv
    have hr : QuotientGroup.leftRel H (u : G) (v : G) := Quotient.exact huv
    apply Quotient.sound
    change QuotientGroup.leftRel (H.subgroupOf K) u v
    rw [QuotientGroup.leftRel_apply] at hr ⊢
    exact hr

/-- The transitive subgroup has the same coset index as the original interval. -/
theorem restrict_index {G : Type*} [Group G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    (H.subgroupOf P).index = H.index := by
  let f := cosetEmbedding H P
  have hf : Function.Surjective f := by
    intro a
    refine Quotient.inductionOn a ?_
    intro g
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    refine ⟨QuotientGroup.mk (⟨p, hp⟩ : P), Quotient.sound ?_⟩
    have hx : QuotientGroup.leftRel H p (p * h) := by
      simpa [QuotientGroup.leftRel_apply] using hh
    exact hx
  exact Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hf⟩)


private theorem relIndex_sup_normal {G : Type*} [Group G] (K N : Subgroup G) [N.Normal] :
    K.relIndex (K ⊔ N) = K.relIndex N := by
  rw [← Subgroup.relIndex_subgroupOf (H := K) (show N ≤ K ⊔ N from le_sup_right)]
  symm
  exact restrict_index (K.subgroupOf (K ⊔ N)) (N.subgroupOf (K ⊔ N)) (by
    intro g
    obtain ⟨n, hn, k, hk, he⟩ :=
      Subgroup.mem_sup_of_normal_left.mp (show (g : G) ∈ N ⊔ K from sup_comm K N ▸ g.property)
    exact ⟨⟨n, (show N ≤ K ⊔ N from le_sup_right) hn⟩, hn, ⟨k, (show K ≤ K ⊔ N from le_sup_left) hk⟩, hk, Subtype.ext he⟩)

/-- Relative index in a quotient, with the two factors from the kernel made explicit. -/
theorem quotient_relIndex_mul {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {H K : Subgroup G} (hHK : H ≤ K) :
    (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) * H.relIndex N =
      H.relIndex K * K.relIndex N := by
  rw [Subgroup.relIndex_map_map, QuotientGroup.ker_mk',
    ← relIndex_sup_normal H N, ← relIndex_sup_normal K N]
  calc
    _ = H.relIndex (K ⊔ N) := by
      rw [mul_comm]
      exact Subgroup.relIndex_mul_relIndex H (H ⊔ N) (K ⊔ N) le_sup_left
        (sup_le_sup_right hHK N)
    _ = _ := (Subgroup.relIndex_mul_relIndex H K (K ⊔ N) hHK le_sup_left).symm

open Classical in
/-- A prime-order layer contributes either one or \(p\) to the kernel index. -/
theorem prime_kernel_factor {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (N K : Subgroup G) (hN : Nat.card N = p) :
    K.relIndex N = if N ≤ K then 1 else p := by
  classical
  by_cases h : N ≤ K
  · rw [if_pos h]
    exact Subgroup.relIndex_eq_one.mpr h
  · rw [if_neg h]
    have hd := Subgroup.relIndex_dvd_card K N
    rw [hN] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun h1 => h (Subgroup.relIndex_eq_one.mp h1))


/-- For maps to an abelian group, two relative homomorphisms agreeing on the
kernel differ by a relative homomorphism on the quotient. -/
theorem relative_hom_card_le_quotient_mul_kernel {G Q A : Type*}
    [Group G] [Finite G] [Group Q] [Finite Q] [CommGroup A] [Finite A]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) :
    Nat.card {g : G →* A // ∀ x ∈ H, g x = 1} ≤
      Nat.card (f.ker →* A) * Nat.card {g : Q →* A // ∀ x ∈ H.map f, g x = 1} := by
  classical
  let S := {g : G →* A // ∀ x ∈ H, g x = 1}
  let T := {g : Q →* A // ∀ x ∈ H.map f, g x = 1}
  let R := f.ker →* A
  let : Finite T := Finite.of_injective (fun φ => (φ.val : Q → A))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let : Finite S := Finite.of_injective (fun φ => (φ.val : G → A))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let : Finite R := Finite.of_injective (fun φ : R => (φ : f.ker → A)) DFunLike.coe_injective
  let : Fintype R := Fintype.ofFinite _
  let r (g : S) : R := g.val.comp f.ker.subtype
  have hb (a : R) : Nat.card {g // r g = a} ≤ Nat.card T := by
    let U := {g // r g = a}
    change Nat.card U ≤ Nat.card T
    rcases isEmpty_or_nonempty U with h | h
    · rw [Finite.card_eq_zero_iff.mpr h]
      exact Nat.zero_le _
    obtain ⟨g₀⟩ := h
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    let d (g : U) : G →* A := g.val.val / g₀.val.val
    have hd (g : U) : f.ker ≤ (d g).ker := by
      intro x hx
      change g.val.val x / g₀.val.val x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun (g.property.trans g₀.property.symm) ⟨x, hx⟩)
    let k (g : U) : Q →* A := (QuotientGroup.lift f.ker (d g) (hd g)).comp e.symm.toMonoidHom
    have hk (g : U) (x : G) : k g (f x) = d g x := by
      change (QuotientGroup.lift f.ker (d g) (hd g)) (e.symm (e (QuotientGroup.mk' f.ker x))) = d g x
      rw [MulEquiv.symm_apply_apply]
      rfl
    let j (g : U) : T := ⟨k g, by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hk]
      change g.val.val x / g₀.val.val x = 1
      rw [g.val.property x hx, g₀.val.property x hx, div_one]⟩
    have hj : Function.Injective j := by
      intro g g' h
      apply Subtype.ext
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      have hh := DFunLike.congr_fun (congrArg (fun z : T => z.val) h) (f x)
      change k g (f x) = k g' (f x) at hh
      rw [hk, hk] at hh
      change g.val.val x / g₀.val.val x = g'.val.val x / g₀.val.val x at hh
      exact mul_right_cancel (by simpa only [div_eq_mul_inv] using hh)
    exact Finite.card_le_of_embedding ⟨j, hj⟩
  change Nat.card S ≤ Nat.card R * Nat.card T
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : R, Nat.card T := Finset.sum_le_sum (fun a _ => hb a)
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- Once a lift avoiding the central kernel exists, every other avoiding
lift is obtained by a unique relative homomorphism on the projection. -/
theorem central_avoiding_fiber_card_eq_relative_homs {G : Type*}
    [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (J : Subgroup (G ⧸ N))
    (hC : Nonempty {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} =
      Nat.card {f : J →* N // ∀ g ∈ (H.map (QuotientGroup.mk' N)).subgroupOf J, f g = 1} := by
  classical
  let q := QuotientGroup.mk' N
  let S := {K : Subgroup G // H ≤ K ∧ K.map q = J ∧ Disjoint K N}
  let B := (H.map q).subgroupOf J
  let T := {f : J →* N // ∀ g ∈ B, f g = 1}
  change Nat.card S = Nat.card T
  obtain ⟨C⟩ := hC
  let π (K : S) : K.val →* J :=
    (MulEquiv.subgroupCongr K.property.2.1).toMonoidHom.comp (q.subgroupMap K.val)
  have hπ (K : S) (x : K.val) : (π K x).val = q x.val := rfl
  have hπb (K : S) : Function.Bijective (π K) := by
    refine ⟨?_, (MulEquiv.subgroupCongr K.property.2.1).surjective.comp
      (q.subgroupMap_surjective K.val)⟩
    intro x y he
    have hh : q (x.val * y.val⁻¹) = 1 := by
      rw [map_mul, map_inv, show q x.val = q y.val from congrArg Subtype.val he, mul_inv_cancel]
    have hn : x.val * y.val⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp hh
    exact Subtype.ext (mul_inv_eq_one.mp
      (Subgroup.disjoint_def.mp K.property.2.2 (K.val.mul_mem x.property (K.val.inv_mem y.property)) hn))
  let e (K : S) : K.val ≃* J := MulEquiv.ofBijective (π K) (hπb K)
  let s (K : S) : J →* G := K.val.subtype.comp (e K).symm.toMonoidHom
  have hsπ (K : S) (x : J) : q (s K x) = x.val :=
    (hπ K ((e K).symm x)).symm.trans (congrArg Subtype.val ((e K).apply_symm_apply x))
  have hsH (K : S) (h : H) (x : J) (he : q h.val = x.val) : s K x = h.val := by
    have hh : e K ⟨h.val, K.property.1 h.property⟩ = x := Subtype.ext he
    exact congrArg Subtype.val ((e K).symm_apply_eq.mpr hh.symm)
  let δ (K : S) (x : J) : N :=
    ⟨s K x * (s C x)⁻¹, (QuotientGroup.eq_one_iff _).mp (by
      change q (s K x * (s C x)⁻¹) = 1
      rw [map_mul, map_inv, hsπ K x, hsπ C x, mul_inv_cancel])⟩
  have hδ (K : S) (x : J) : (δ K x).val * s C x = s K x :=
    inv_mul_cancel_right (s K x) (s C x)
  let φ (K : S) : J →* N :=
    { toFun := δ K
      map_one' := by
        apply Subtype.ext
        change s K 1 * (s C 1)⁻¹ = 1
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        apply mul_right_cancel (b := s C (x * y))
        change (δ K (x * y)).val * s C (x * y) = ((δ K x).val * (δ K y).val) * s C (x * y)
        rw [hδ, map_mul, map_mul, ← hδ K x, ← hδ K y]
        have hc := Subgroup.mem_center_iff.mp (hN (δ K y).property) (s C x)
        calc
          _ = (δ K x).val * (s C x * (δ K y).val) * s C y := by group
          _ = ((δ K x).val * (δ K y).val) * (s C x * s C y) := by rw [hc]; group }
  let g (K : S) : T := ⟨φ K, fun x hx => by
    obtain ⟨h, hh, he⟩ := (show x.val ∈ H.map q from hx)
    apply Subtype.ext
    change s K x * (s C x)⁻¹ = 1
    rw [hsH K ⟨h, hh⟩ x he, hsH C ⟨h, hh⟩ x he, mul_inv_cancel]⟩
  have hrange (K : S) : (s K).range = K.val := by
    rw [MonoidHom.range_comp, (e K).symm.toMonoidHom.range_eq_top_of_surjective (e K).symm.surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hg : Function.Injective g := by
    intro K L he
    have hs : s K = s L := by
      apply MonoidHom.ext
      intro x
      rw [← hδ K x, ← hδ L x]
      exact congrArg (fun n : N => n.val * s C x)
        (DFunLike.congr_fun (congrArg (fun z : T => z.val) he) x)
    exact Subtype.ext ((hrange K).symm.trans ((congrArg MonoidHom.range hs).trans (hrange L)))
  have hsurj : Function.Surjective g := by
    intro ψ
    let w : J →* G :=
      { toFun := fun x => (ψ.val x).val * s C x
        map_one' := by simp
        map_mul' := fun x y => by
          change (ψ.val (x * y)).val * s C (x * y) =
            ((ψ.val x).val * s C x) * ((ψ.val y).val * s C y)
          rw [map_mul, map_mul, Subgroup.coe_mul]
          have hc := Subgroup.mem_center_iff.mp (hN (ψ.val y).property) (s C x)
          calc
            _ = (ψ.val x).val * ((ψ.val y).val * s C x) * s C y := by group
            _ = _ := by rw [← hc]; group }
    have hw (x : J) : q (w x) = x.val := by
      change q ((ψ.val x).val * s C x) = x.val
      have hq : q (ψ.val x).val = 1 := (QuotientGroup.eq_one_iff _).mpr (ψ.val x).property
      rw [map_mul, hq, one_mul, hsπ]
    have hW : w.range.map q = J := by
      ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        rw [hw]
        exact z.property
      · intro hx
        exact ⟨w ⟨x, hx⟩, (show w ⟨x, hx⟩ ∈ w.range from ⟨⟨x, hx⟩, rfl⟩), hw ⟨x, hx⟩⟩
    have hH : H ≤ w.range := by
      intro x hx
      let y : J := ⟨q x, C.property.2.1 ▸ (show q x ∈ C.val.map q from ⟨x, C.property.1 hx, rfl⟩)⟩
      have hy : y ∈ B := ⟨x, hx, rfl⟩
      refine ⟨y, ?_⟩
      change (ψ.val y).val * s C y = x
      rw [ψ.property y hy, Subgroup.coe_one, one_mul, hsH C ⟨x, hx⟩ y rfl]
    have hdis : Disjoint w.range N := by
      apply Subgroup.disjoint_def.mpr
      rintro _ ⟨x, rfl⟩ hx
      have he : x = 1 := Subtype.ext ((hw x).symm.trans ((QuotientGroup.eq_one_iff _).mpr hx))
      rw [he, map_one]
    let K : S := ⟨w.range, hH, hW, hdis⟩
    have hsK (x : J) : s K x = w x := by
      have he : e K ⟨w x, (show w x ∈ w.range from ⟨x, rfl⟩)⟩ = x := Subtype.ext (hw x)
      exact congrArg Subtype.val ((e K).symm_apply_eq.mpr he.symm)
    refine ⟨K, Subtype.ext (MonoidHom.ext fun x => Subtype.ext ?_)⟩
    change s K x * (s C x)⁻¹ = (ψ.val x).val
    rw [hsK]
    exact mul_inv_cancel_right (ψ.val x).val (s C x)
  exact Nat.card_congr (Equiv.ofBijective g ⟨hg, hsurj⟩)

/-- A central avoiding fiber is bounded by the relative homomorphism count
whether or not an avoiding lift exists. -/
theorem central_avoiding_fiber_card_le_relative_homs {G : Type*}
    [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (J : Subgroup (G ⧸ N)) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤
      Nat.card {f : J →* N // ∀ g ∈ (H.map (QuotientGroup.mk' N)).subgroupOf J, f g = 1} := by
  classical
  by_cases h : Nonempty {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}
  · exact (central_avoiding_fiber_card_eq_relative_homs H N hN J h).le
  · rw [Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]
    exact Nat.zero_le _


/-- Each graph has the order of its projection. The full lift also
includes the central factor. -/
theorem prod_projection_model_embedding {G C : Type*}
    [Group G] [Finite G] [Group C] [Finite C] [Nontrivial C] (J : Subgroup G) :
    ∃ f : Option (J →* C) ↪ {K : Subgroup (G × C) // K.map (MonoidHom.fst G C) = J},
      (∀ o, Nat.card ((f o).val : Subgroup (G × C)) =
        Nat.card J * (if o.isSome then 1 else Nat.card C)) ∧
      (∀ (A : Type) [CommGroup A], ∀ o,
        Nat.card ((f o).val →* A) =
          Nat.card (J →* A) * (if o.isSome then 1 else Nat.card (C →* A))) := by
  let F := {K : Subgroup (G × C) // K.map (MonoidHom.fst G C) = J}
  let graph (f : J →* C) : Subgroup (G × C) := (J.subtype.prod f).range
  have hgraph (f : J →* C) : (graph f).map (MonoidHom.fst G C) = J := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact y.property
    · intro hx
      exact ⟨(x, f ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hfull : (J.prod (⊤ : Subgroup C)).map (MonoidHom.fst G C) = J := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.1
    · intro hx
      exact ⟨(x, 1), ⟨hx, Subgroup.one_mem _⟩, rfl⟩
  have hne (f : J →* C) : graph f ≠ J.prod ⊤ := by
    intro he
    obtain ⟨c, hc⟩ := exists_ne (1 : C)
    have hm : (1, c) ∈ graph f := he.symm ▸ (show (1, c) ∈ J.prod ⊤ from
      ⟨J.one_mem, Subgroup.mem_top c⟩)
    obtain ⟨y, hy⟩ := hm
    have hy₀ : y = 1 := Subtype.ext (congrArg Prod.fst hy)
    exact hc ((congrArg Prod.snd hy).symm.trans (hy₀ ▸ map_one f))
  let lift : Option (J →* C) → F :=
    fun f => f.elim ⟨J.prod ⊤, hfull⟩ (fun φ => ⟨graph φ, hgraph φ⟩)
  have hlift : Function.Injective lift := by
    intro f g h
    cases f with
    | none =>
      cases g with
      | none => rfl
      | some g => exact (hne g (congrArg Subtype.val h).symm).elim
    | some f =>
      cases g with
      | none => exact (hne f (congrArg Subtype.val h)).elim
      | some g =>
        congr 1
        apply MonoidHom.ext
        intro x
        have he : graph f = graph g := congrArg Subtype.val h
        have hg : (x.val, f x) ∈ graph g := he ▸
          (show (x.val, f x) ∈ graph f from ⟨x, rfl⟩)
        obtain ⟨y, hy⟩ := hg
        have hy' : y = x := Subtype.ext (congrArg Prod.fst hy)
        exact (congrArg Prod.snd hy).symm.trans (congrArg g hy')
  have hgraphEquiv (f : J →* C) : Nonempty (J ≃* graph f) :=
    ⟨MonoidHom.ofInjective
      (show Function.Injective (J.subtype.prod f) from fun x y h => Subtype.ext (congrArg Prod.fst h))⟩
  let efull : J.prod (⊤ : Subgroup C) ≃* J × C :=
    (J.prodEquiv (⊤ : Subgroup C)).trans (MulEquiv.prodCongr (MulEquiv.refl J) Subgroup.topEquiv)
  refine ⟨⟨lift, hlift⟩, ?_, ?_⟩
  · intro o
    cases o with
    | none =>
      change Nat.card (J.prod (⊤ : Subgroup C)) = Nat.card J * Nat.card C
      rw [Nat.card_congr efull.toEquiv, Nat.card_prod]
    | some f =>
      change Nat.card (graph f) = Nat.card J * 1
      rw [mul_one]
      exact (Nat.card_congr (hgraphEquiv f).some.toEquiv).symm
  · intro A _ o
    cases o with
    | none =>
      change Nat.card (J.prod (⊤ : Subgroup C) →* A) = Nat.card (J →* A) * Nat.card (C →* A)
      let E : (J × C →* A) ≃ (J →* A) × (C →* A) :=
        { toFun := fun f => (f.comp (MonoidHom.inl J C), f.comp (MonoidHom.inr J C))
          invFun := fun f => f.1.coprod f.2
          left_inv := MonoidHom.coprod_unique
          right_inv := fun f => Prod.ext (MonoidHom.coprod_comp_inl _ _) (MonoidHom.coprod_comp_inr _ _) }
      rw [Nat.card_congr efull.monoidHomCongrLeftEquiv, Nat.card_congr E, Nat.card_prod]
    | some f =>
      change Nat.card (graph f →* A) = Nat.card (J →* A) * 1
      rw [mul_one]
      exact (Nat.card_congr (hgraphEquiv f).some.monoidHomCongrLeftEquiv).symm


open Classical in
/-- Match lifts containing the central prime to full product lifts and
lifts avoiding it to graphs. This keeps the kernel contribution to order. -/
theorem lift_central_prime_embedding_of_avoiding_fiber_bounds
    {G T C : Type*} [Group G] [Finite G] [Group T] [Finite T] [Group C] [Finite C]
    (H N : Subgroup G) [N.Normal] (hdisj : Disjoint H N)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (hC : Nat.card C = p)
    (hi : Nat.card T = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup T)
    (hmodel : ∀ J, Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ Disjoint K N} ≤ Nat.card (e J →* C)) :
    Nat.card (T × C) = H.index ∧
      ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup (T × C),
        (∀ K, let J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
          ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
          Nat.card (i K) * (H.map (QuotientGroup.mk' N)).relIndex J.val =
            Nat.card (e J) * H.relIndex K.val) ∧
        ∀ (A : Type) [CommGroup A], ∀ K,
          let J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
            ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
          Nat.card (i K →* A) = Nat.card (e J →* A) *
            (if N ≤ K.val then Nat.card (C →* A) else 1) := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  let I := {J : Subgroup (G ⧸ N) // B ≤ J}
  let S := {K : Subgroup G // H ≤ K}
  let f (K : S) : I := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  let g (K : Subgroup (T × C)) := K.map (MonoidHom.fst T C)
  let A (J : I) := {K : Subgroup G // H ≤ K ∧ K.map q = J.val ∧ Disjoint K N}
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (hC.symm ▸ hp.one_lt)
  have hrel : H.relIndex N = p := by
    rw [← Subgroup.inf_relIndex_right, disjoint_iff.mp hdisj, Subgroup.relIndex_bot_left, hcard]
  have hidx := quotient_relIndex_mul N (show H ≤ ⊤ from le_top)
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.relIndex_top_right,
    Subgroup.relIndex_top_right, Subgroup.relIndex_top_left, mul_one, hrel] at hidx
  refine ⟨by rw [Nat.card_prod, hi, hC, hidx], ?_⟩
  let j (J : I) : A J ↪ (e J →* C) := by
    let : Finite (e J →* C) :=
      Finite.of_injective (fun φ : e J →* C => (φ : e J → C)) DFunLike.coe_injective
    let : Fintype (A J) := Fintype.ofFinite _
    let : Fintype (e J →* C) := Fintype.ofFinite _
    exact (Function.Embedding.nonempty_of_card_le
      ((Nat.card_eq_fintype_card.symm.trans_le (hmodel J)).trans_eq Nat.card_eq_fintype_card)).some
  have hdis (K : Subgroup G) (h : ¬ N ≤ K) : Disjoint K N := by
    have hh := Subgroup.card_dvd_of_le (show K ⊓ N ≤ N from inf_le_right)
    rw [hcard] at hh
    rcases (Nat.dvd_prime hp).mp hh with h₁ | hp'
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp h₁)
    · have hEq : K ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans hp'.symm).le
      exact (h (hEq ▸ inf_le_left)).elim
  have hmap (J : I) (K : {K : S // f K = J}) : K.val.val.map q = J.val :=
    congrArg Subtype.val K.property
  let o (J : I) (K : {K : S // f K = J}) : Option (e J →* C) :=
    if h : N ≤ K.val.val then none
    else some (j J ⟨K.val.val, K.val.property, hmap J K, hdis K.val.val h⟩)
  have ho (J : I) : Function.Injective (o J) := by
    intro K L h
    by_cases hK : N ≤ K.val.val <;> by_cases hL : N ≤ L.val.val
    · apply Subtype.ext
      apply Subtype.ext
      have hh := congrArg (Subgroup.comap q) ((hmap J K).trans (hmap J L).symm)
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr hK, sup_eq_right.mpr hL] using hh
    · simp [o, hK, hL] at h
    · simp [o, hK, hL] at h
    · apply Subtype.ext
      apply Subtype.ext
      simp only [o, dif_neg hK, dif_neg hL, Option.some.injEq] at h
      exact congrArg (fun z : A J => z.val) ((j J).injective h)
  let m (J : I) := (prod_projection_model_embedding (C := C) (e J)).choose
  let k (J : I) : {K : S // f K = J} ↪ {K // g K = e J} := ⟨m J ∘ o J, (m J).injective.comp (ho J)⟩
  let i := (Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    ((e.sigmaMap k).trans (Equiv.sigmaFiberEquiv g).toEmbedding)
  refine ⟨i, ?_, ?_⟩
  · intro K
    change Nat.card ((m (f K) (o (f K) ⟨K, rfl⟩)).val : Subgroup (T × C)) * B.relIndex (f K).val =
      Nat.card (e (f K)) * H.relIndex K.val
    rw [(prod_projection_model_embedding (C := C) (e (f K))).choose_spec.1, hC]
    have hsrc := quotient_relIndex_mul N K.property
    rw [hrel, prime_kernel_factor hp N K.val hcard] at hsrc
    change B.relIndex (f K).val * p = H.relIndex K.val * (if N ≤ K.val then 1 else p) at hsrc
    by_cases hk : N ≤ K.val
    · rw [if_pos hk, mul_one] at hsrc
      simp only [o, dif_pos hk, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [← hsrc]
      ac_rfl
    · rw [if_neg hk] at hsrc
      have he := Nat.eq_of_mul_eq_mul_right hp.pos hsrc
      simp only [o, dif_neg hk, Option.isSome_some, if_true, mul_one, he]
  · intro A _ K
    change Nat.card ((m (f K) (o (f K) ⟨K, rfl⟩)).val →* A) =
      Nat.card (e (f K) →* A) * (if N ≤ K.val then Nat.card (C →* A) else 1)
    rw [(prod_projection_model_embedding (C := C) (e (f K))).choose_spec.2 A]
    by_cases h : N ≤ K.val <;> simp [o, h]


/-- Iterate a central prime lift through a finite central kernel. -/
private theorem lift_model_through_central
    (allowed : ℕ → Prop)
    (P : (E : Type) → [Group E] → [Finite E] → Subgroup E → Prop)
    (pull : ∀ {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
      (B : Subgroup E) (f : E →* Q), Function.Surjective f → f.ker ≤ B →
      P Q (B.map f) → P E B)
    (step : ∀ {E : Type} [Group E] [Finite E] (B N : Subgroup E) [N.Normal],
      N ≤ Subgroup.center E → ∀ {p : ℕ}, p.Prime → allowed p → Nat.card N = p →
      P (E ⧸ N) (B.map (QuotientGroup.mk' N)) → P E B)
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G)
    (hallowed : ∀ p : ℕ, p.Prime → p ∣ Nat.card N → allowed p)
    (h : P (G ⧸ N) (H.map (QuotientGroup.mk' N))) : P G H := by
  suffices hall : ∀ (n : ℕ) (E : Type) [Group E] [Finite E] (B N : Subgroup E) [N.Normal],
      Nat.card N = n → N ≤ Subgroup.center E →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card N → allowed p) →
      P (E ⧸ N) (B.map (QuotientGroup.mk' N)) → P E B from
    hall (Nat.card N) G H N rfl hN hallowed h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ B N _ hn hN hallowed h
    by_cases hbot : N = ⊥
    · exact pull B _ (QuotientGroup.mk'_surjective N)
        (by rw [QuotientGroup.ker_mk', hbot]; exact bot_le) h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun h => hbot (Subgroup.card_eq_one.mp h))
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    let A := Subgroup.zpowers z.val
    have hAN : A ≤ N := Subgroup.zpowers_le.mpr z.property
    have hAc : A ≤ Subgroup.center E := hAN.trans hN
    let : A.Normal := by
      constructor
      intro x hx g
      rw [Subgroup.mem_center_iff.mp (hAc hx) g, mul_inv_cancel_right]
      exact hx
    have hA : Nat.card A = p :=
      (Nat.card_zpowers z.val).trans ((orderOf_injective N.subtype N.subtype_injective z).trans hz)
    let q := QuotientGroup.mk' A
    let N₀ := N.map q
    let : N₀.Normal := Subgroup.Normal.map ‹N.Normal› q (QuotientGroup.mk'_surjective A)
    have hN₀ : N₀ ≤ Subgroup.center (E ⧸ A) := by
      rintro _ ⟨x, hx, rfl⟩
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hN hx) y]
    have hmul : p * Nat.card N₀ = Nat.card N := by
      let f := q.comp N.subtype
      have hker : f.ker = A.subgroupOf N := by
        change (QuotientGroup.mk' A).ker.comap N.subtype = _
        rw [QuotientGroup.ker_mk']
        rfl
      have hrange : f.range = N₀ := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
      have hcard : Nat.card (A.subgroupOf N) = p :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAN).toEquiv).trans hA
      rw [← hcard, ← hker, ← hrange, ← Subgroup.index_ker, Subgroup.card_mul_index]
    have hlt : Nat.card N₀ < n :=
      hn ▸ hmul ▸ lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
    let e := QuotientGroup.quotientQuotientEquivQuotient A N hAN
    let r := QuotientGroup.mk' N₀
    have he : ((B.map q).map r).map e.toMonoidHom = B.map (QuotientGroup.mk' N) := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    have hrec : P ((E ⧸ A) ⧸ N₀) ((B.map q).map r) := by
      apply pull _ e.toMonoidHom e.surjective
        (by rw [e.toMonoidHom.ker_eq_bot_iff.mpr e.injective]; exact bot_le)
      exact he.symm ▸ h
    apply step B A hAc hp (hallowed p hp hd) hA
    exact ih _ hlt (E ⧸ A) (B.map q) N₀ rfl hN₀
      (fun r hr hd => hallowed r hr (hd.trans (hmul.symm ▸ dvd_mul_left _ _))) hrec


/-- A model that preserves relative indices and has enough homomorphisms
from the image of each subgroup for another central layer. -/
def HasExactRelativeHomModel {G : Type} [Group G] [Finite G] (H : Subgroup G) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Finite T), Nat.card T = H.index ∧
    ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup T,
      (∀ K, Nat.card (e K) = H.relIndex K.val) ∧
      ∀ (A : Type) [CommGroup A] [Finite A], ∀ K : {K : Subgroup G // H ≤ K},
        Nat.card {f : K.val →* A // ∀ g ∈ H.subgroupOf K.val, f g = 1} ≤ Nat.card (e K →* A)

/-- A split model can retain the relative homomorphism bounds through a
central prime layer even when its projected action is nontrivial. -/
theorem exact_relative_hom_model_lift_avoided_central_prime
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hdisj : Disjoint H N)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p)
    (h : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N))) :
    HasExactRelativeHomModel H := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic N := isCyclic_of_prime_card hcard
  let : CommGroup N := IsCyclic.commGroup
  obtain ⟨T, _, _, hT, e, he, hhom⟩ := h
  let q := QuotientGroup.mk' N
  let B := H.map q
  obtain ⟨hcard', i, hi, hih⟩ := lift_central_prime_embedding_of_avoiding_fiber_bounds
    H N hdisj hp hcard hcard hT e
      (fun J => (central_avoiding_fiber_card_le_relative_homs H N hN J.val).trans (hhom N J))
  refine ⟨T × N, inferInstance, inferInstance, hcard', i, ?_, ?_⟩
  · intro K
    let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
    have hh := hi K
    change Nat.card (i K) * B.relIndex J.val = Nat.card (e J) * H.relIndex K.val at hh
    rw [he J, mul_comm (B.relIndex J.val)] at hh
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (B.subgroupOf J.val).index_ne_zero_of_finite) hh
  · intro A _ _ K
    let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
    let f : K.val →* J.val := q.subgroupMap K.val
    have hf : Function.Surjective f := q.subgroupMap_surjective K.val
    have hB : (H.subgroupOf K.val).map f = B.subgroupOf J.val := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, heq⟩
        exact ⟨⟨x, K.property hx⟩, hx, Subtype.ext heq⟩
    have hker : f.ker = N.subgroupOf K.val := by
      ext x
      exact ⟨fun (hx : f x = 1) => (QuotientGroup.eq_one_iff x.val).mp
          (show q x.val = 1 from congrArg Subtype.val hx),
        fun hx => Subtype.ext (show q x.val = 1 from (QuotientGroup.eq_one_iff x.val).mpr hx)⟩
    have hk : Nat.card (f.ker →* A) = if N ≤ K.val then Nat.card (N →* A) else 1 := by
      rw [hker]
      by_cases hNK : N ≤ K.val
      · rw [if_pos hNK]
        exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).monoidHomCongrLeftEquiv
      · rw [if_neg hNK]
        have hd := Subgroup.card_dvd_of_le (show K.val ⊓ N ≤ N from inf_le_right)
        rw [hcard] at hd
        have h₁ : Nat.card (K.val ⊓ N : Subgroup G) = 1 := ((Nat.dvd_prime hp).mp hd).resolve_right (fun he =>
          hNK ((Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le) ▸ inf_le_left))
        have hdis : Disjoint K.val N := disjoint_iff.mpr (Subgroup.card_eq_one.mp h₁)
        have hbot : N.subgroupOf K.val = ⊥ := by
          apply le_antisymm _ bot_le
          intro x hx
          exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hdis x.property hx))
        rw [hbot]
        let : Unique ((⊥ : Subgroup K.val) →* A) := uniqueOfSubsingleton 1
        exact Nat.card_unique
    have hb := relative_hom_card_le_quotient_mul_kernel (A := A) (H.subgroupOf K.val) f hf
    rw [hB, hk] at hb
    exact hb.trans ((Nat.mul_le_mul_left _ (hhom A J)).trans
      ((mul_comm _ _).trans_le (hih A K).symm.le))


/-- If the kernel is in the bottom, every relative homomorphism
descends to the quotient. -/
theorem relative_hom_card_le_of_kernel_le {G Q A : Type*}
    [Group G] [Finite G] [Group Q] [Finite Q] [Group A] [Finite A]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (hker : f.ker ≤ H) :
    Nat.card {g : G →* A // ∀ x ∈ H, g x = 1} ≤
      Nat.card {g : Q →* A // ∀ x ∈ H.map f, g x = 1} := by
  let S := {g : G →* A // ∀ x ∈ H, g x = 1}
  let T := {g : Q →* A // ∀ x ∈ H.map f, g x = 1}
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hg (g : S) : f.ker ≤ g.val.ker := fun x hx => g.property x (hker hx)
  let j (g : S) : Q →* A :=
    (QuotientGroup.lift f.ker g.val (hg g)).comp e.symm.toMonoidHom
  have hj (g : S) (x : G) : j g (f x) = g.val x := by
    change (QuotientGroup.lift f.ker g.val (hg g)) (e.symm (e (QuotientGroup.mk' f.ker x))) = g.val x
    rw [MulEquiv.symm_apply_apply]
    rfl
  let k (g : S) : T := ⟨j g, by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hj]
    exact g.property y hy⟩
  have hk : Function.Injective k := by
    intro g g' h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have hh := DFunLike.congr_fun (congrArg (fun z : T => z.val) h) (f x)
    change j g (f x) = j g' (f x) at hh
    rwa [hj, hj] at hh
  let : Finite T := Finite.of_injective (fun φ => (φ.val : Q → A))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  exact Finite.card_le_of_embedding ⟨k, hk⟩

/-- Relative homomorphism models pull back when the kernel is in the bottom. -/
theorem exact_relative_hom_model_of_surjective_map
    {G Q : Type} [Group G] [Finite G] [Group Q] [Finite Q]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (hker : f.ker ≤ H)
    (h : HasExactRelativeHomModel (H.map f)) : HasExactRelativeHomModel H := by
  obtain ⟨T, _, _, hT, e, he, hh⟩ := h
  let i : {K : Subgroup G // H ≤ K} ↪ {J : Subgroup Q // H.map f ≤ J} :=
    { toFun := fun K => ⟨K.val.map f, Subgroup.map_mono K.property⟩
      inj' := by
        intro K L h
        have hKL := congrArg (Subgroup.comap f) (congrArg Subtype.val h)
        apply Subtype.ext
        simpa only [Subgroup.comap_map_eq, sup_eq_left.mpr (hker.trans K.property),
          sup_eq_left.mpr (hker.trans L.property)] using hKL }
  refine ⟨T, inferInstance, inferInstance, hT.trans (H.index_map_eq hf hker), i.trans e, ?_, ?_⟩
  · intro K
    change Nat.card (e (i K)) = H.relIndex K.val
    rw [he]
    change (H.map f).relIndex (K.val.map f) = _
    rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hker, sup_eq_left.mpr (hker.trans K.property)]
  · intro A _ _ K
    let π := f.subgroupMap K.val
    have hb : (H.subgroupOf K.val).map π = (H.map f).subgroupOf (K.val.map f) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, heq⟩
        exact ⟨⟨x, K.property hx⟩, hx, Subtype.ext heq⟩
    have hπker : π.ker ≤ H.subgroupOf K.val := fun x hx =>
      hker (show f x.val = 1 from congrArg Subtype.val (show π x = 1 from hx))
    have hπ := relative_hom_card_le_of_kernel_le (A := A) (H.subgroupOf K.val) π
      (f.subgroupMap_surjective K.val) hπker
    rw [hb] at hπ
    exact hπ.trans (hh A (i K))

/-- Central prime extensions preserve exact relative homomorphism models. -/
theorem exact_relative_hom_model_lift_central_prime
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p)
    (h : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N))) : HasExactRelativeHomModel H := by
  by_cases hNH : N ≤ H
  · exact exact_relative_hom_model_of_surjective_map H _ (QuotientGroup.mk'_surjective N)
      ((QuotientGroup.ker_mk' N).symm ▸ hNH) h
  have hdis : Disjoint H N := by
    have hd := Subgroup.card_dvd_of_le (show H ⊓ N ≤ N from inf_le_right)
    rw [hcard] at hd
    rcases (Nat.dvd_prime hp).mp hd with hz | he
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp hz)
    · have hEq : H ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
      exact (hNH (hEq ▸ inf_le_left)).elim
  exact exact_relative_hom_model_lift_avoided_central_prime H N hN hdis hp hcard h

/-- The order and relative homomorphism bounds survive any finite central kernel. -/
theorem exact_relative_hom_model_lift_central
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G)
    (h : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N))) :
    HasExactRelativeHomModel H := by
  exact lift_model_through_central (fun _ => True) (fun _ _ _ B => HasExactRelativeHomModel B)
    (fun B f hf hk => exact_relative_hom_model_of_surjective_map B f hf hk)
    (fun B N _ hN _ hp _ hcard => exact_relative_hom_model_lift_central_prime B N hN hp hcard)
    H N hN (fun _ _ _ => trivial) h

/-- A normal bottom supplies an exact relative homomorphism model by quotienting. -/
theorem exact_relative_hom_model_of_normal {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] : HasExactRelativeHomModel H := by
  let q := QuotientGroup.mk' H
  let e : {K : Subgroup G // H ≤ K} ↪ Subgroup (G ⧸ H) :=
    { toFun := fun K => K.val.map q
      inj' := by
        intro K L h
        have hh := congrArg (Subgroup.comap q) h
        apply Subtype.ext
        simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr K.property,
          sup_eq_right.mpr L.property] using hh }
  refine ⟨G ⧸ H, inferInstance, inferInstance, rfl, e, ?_, ?_⟩
  · intro K
    change Nat.card (K.val.map q) = H.relIndex K.val
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  · intro A _ _ K
    let f := q.subgroupMap K.val
    have hker : f.ker ≤ H.subgroupOf K.val := fun x hx =>
      (QuotientGroup.eq_one_iff x.val).mp
        (show q x.val = 1 from congrArg Subtype.val (show f x = 1 from hx))
    have hh := relative_hom_card_le_of_kernel_le (A := A) (H.subgroupOf K.val) f
      (q.subgroupMap_surjective K.val) hker
    let : Finite (e K →* A) := Finite.of_injective (fun φ : e K →* A => (φ : e K → A)) DFunLike.coe_injective
    exact hh.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)


/-- Exact relative homomorphism models lift through the upper central series. -/
theorem exact_relative_hom_model_lift_upper_central_series
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (n : ℕ)
    (h : HasExactRelativeHomModel (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n)))) :
    HasExactRelativeHomModel H := by
  induction n with
  | zero =>
    exact exact_relative_hom_model_of_surjective_map H _ (QuotientGroup.mk'_surjective _) (by
      rw [QuotientGroup.ker_mk', Subgroup.upperCentralSeries_zero]
      exact bot_le) h
  | succ n ih =>
    let U := Subgroup.upperCentralSeries G n
    let V := Subgroup.upperCentralSeries G (n + 1)
    have hUV : U ≤ V := Subgroup.upperCentralSeries_mono G (Nat.le_succ n)
    let q := QuotientGroup.mk' U
    let W := V.map q
    let : W.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective U)
    have hW : W ≤ Subgroup.center (G ⧸ U) := by
      rintro _ ⟨x, hx, rfl⟩
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective U g
      have hh := Subgroup.mem_upperCentralSeries_succ_iff.mp hx y
      have hc : q ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hh
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hc
      exact hc.symm
    let e := QuotientGroup.quotientQuotientEquivQuotient U V hUV
    let r := QuotientGroup.mk' W
    have he : ((H.map q).map r).map e.toMonoidHom = H.map (QuotientGroup.mk' V) := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    have hrec : HasExactRelativeHomModel ((H.map q).map r) := by
      apply exact_relative_hom_model_of_surjective_map _ e.toMonoidHom e.surjective
        (by rw [e.toMonoidHom.ker_eq_bot_iff.mpr e.injective]; exact bot_le)
      exact he.symm ▸ h
    exact ih (exact_relative_hom_model_lift_central (H.map q) W hW hrec)


/-- A bottom whose image is normal after quotienting a term of the upper
central series has an exact relative-index comparison. -/
theorem upper_central_comparison_of_normal_projected_bottom
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (n : ℕ)
    [(H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))).Normal] :
    ∃ (T : Type) (_ : Group T), Nat.card T = H.index ∧
      ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup T, ∀ K, Nat.card (e K) = H.relIndex K.val := by
  obtain ⟨T, _, _, hT, e, he, _⟩ := exact_relative_hom_model_lift_upper_central_series H n
    (exact_relative_hom_model_of_normal (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))))
  exact ⟨T, inferInstance, hT, e, he⟩

end LeftToSolve.MO242299CentralLayer

theorem OMA.solution : OMA.R_mo_242299_R3_H1_R1_H1_R1.H1 := by
  intro G _ _ H _ _ _ _ hn
  obtain ⟨n, hnormal⟩ := hn
  let : (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))).Normal := hnormal
  obtain ⟨T, _, hT, e, _⟩ :=
    LeftToSolve.MO242299CentralLayer.upper_central_comparison_of_normal_projected_bottom H n
  let : Finite T := Nat.finite_of_card_ne_zero (hT.symm ▸ H.index_ne_zero_of_finite)
  exact ⟨T, inferInstance, hT, Finite.card_le_of_embedding e⟩

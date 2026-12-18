import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1

/-!
Choose C maximal normal with A ∩ C = B. The image of A in G/C is
a nonabelian simple normal subgroup contained in every nontrivial normal
subgroup. If a maximal supplement M of A misses C, it also supplements C.
The two equal-index overgroups obtained by adjoining A and C to
H(M ∩ C) must then coincide. This leaves just one bad supplement.
Otherwise lifting in G/C suffices. In the quotient, the cyclic-extension
case of 3/2-generation handles cyclic outer quotients, H meeting the socle,
and H projecting onto the outer quotient. We use surjectivity on units
to prescribe the exact outer coset without changing a cyclic subgroup.
The remaining H embeds as a nontrivial proper subgroup of the noncyclic outer quotient.

Background for H1: Burness, Guralnick and Harper, The spread of a finite
group (2021), https://annals.math.princeton.edu/2021/193-2/p05 .
H1 is an explicit hypothesis, not a formal invocation of that theorem.
-/

namespace OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1

open Subgroup
open scoped Classical commutatorElement

section

variable {G : Type} [Group G] [Finite G] {H A B C M : Subgroup G}

private lemma sameIndex (u : ∀ K L : Subgroup G, H ≤ K → H ≤ L →
    Nat.card K = Nat.card L → K = L) {X Y : Subgroup G}
    (hx : H ≤ X) (hy : H ≤ Y) (e : X.index = Y.index) : X = Y := by
  apply u X Y hx hy
  apply Nat.eq_of_mul_eq_mul_left (show 0 < X.index by rw [index_eq_card]; exact Nat.card_pos)
  rw [index_mul_card, e, index_mul_card]

private lemma crossIndex {X : Subgroup G} [A.Normal] (xm : X ≤ M)
    (ma : M ⊔ A = ⊤) (small : M ⊓ A ≤ X) :
    (X ⊔ A).index = X.relIndex M := by
  have eq : X ⊓ A = M ⊓ A :=
    le_antisymm (inf_le_inf_right _ xm) (le_inf small inf_le_right)
  have h := relIndex_mul_index (show A ≤ X ⊔ A from le_sup_right)
  rw [relIndex_sup_right, ← inf_relIndex_left, eq] at h
  have m := relIndex_mul_index (show A ≤ M ⊔ A from le_sup_right)
  rw [relIndex_sup_right, ma, index_top, mul_one, ← inf_relIndex_left] at m
  rw [← m, ← relIndex_mul_relIndex _ _ _ small xm] at h
  exact Nat.eq_of_mul_eq_mul_left (show 0 < (M ⊓ A).relIndex X by
    rw [relIndex, index_eq_card]; exact Nat.card_pos) h

omit [Finite G] in
private lemma transverse [A.Normal] [C.Normal] (ac : A ⊓ C = B)
    (simple : ¬ (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D))
    (bm : B ≤ M) (am : ¬ A ≤ M) (mc : M ⊔ C = ⊤) : M ⊓ A = B := by
  have ba : B ≤ A := ac ▸ (inf_le_left : A ⊓ C ≤ A)
  have le : B ≤ M ⊓ A := le_inf bm ba
  by_contra ne
  refine simple ⟨_,lt_of_le_of_ne le (Ne.symm ne),
    lt_of_le_not_ge inf_le_right (fun h => am (h.trans inf_le_left)),?_⟩
  have mn : M ≤ normalizer (M ⊓ A : Subgroup G) :=
    (le_inf le_normalizer (show M ≤ normalizer A by rw [normalizer_eq_top]; exact le_top)).trans
      inf_normalizer_le_normalizer_inf
  have cn : C ≤ normalizer (M ⊓ A : Subgroup G) := by
    apply le_normalizer_iff_commutator_le_right.mpr
    have sub : ⁅C,M ⊓ A⁆ ≤ ⁅C,A⁆ := commutator_mono le_rfl inf_le_right
    have small : ⁅C,A⁆ ≤ A ⊓ C := le_inf
      (le_normalizer_iff_commutator_le_right.mp (by rw [normalizer_eq_top]; exact le_top))
      (le_normalizer_iff_commutator_le_left.mp (by rw [normalizer_eq_top]; exact le_top))
    exact sub.trans (small.trans (ac.le.trans le))
  exact le_normalizer_iff.mp ((show A ≤ M ⊔ C by rw [mc]; exact le_top).trans (sup_le mn cn))

private lemma uniqueBad [A.Normal] [C.Normal] (ac : A ⊓ C = B)
    (simple : ¬ (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D))
    (u : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (hm : H ≤ M) (bm : B ≤ M) (am : ¬ A ≤ M) (ma : M ⊔ A = ⊤) (mc : M ⊔ C = ⊤)
    (L : Subgroup G) (co : IsCoatom L) (hl : H ≤ L) (bl : B ≤ L) (al : ¬ A ≤ L) :
    M = L := by
  have em := transverse ac simple bm am mc
  have cl : ¬ C ≤ L := by
    intro cl
    let X := H ⊔ (M ⊓ C)
    have xm : X ≤ M := sup_le hm inf_le_left
    have hx : H ≤ X := le_sup_left
    have ax : M ⊓ A ≤ X := em.le.trans ((le_inf bm (ac.ge.trans inf_le_right)).trans le_sup_right)
    have e := sameIndex u (hx.trans (le_sup_left : X ≤ X ⊔ A))
      (hx.trans (le_sup_left : X ≤ X ⊔ C))
      ((crossIndex xm ma ax).trans (crossIndex xm mc le_sup_right).symm)
    exact al (le_sup_right.trans (e.le.trans (sup_le (sup_le hl (inf_le_right.trans cl)) cl)))
  have lc := co.2 (L ⊔ C) (lt_of_le_not_ge le_sup_left (fun h => cl (le_sup_right.trans h)))
  have la := co.2 (L ⊔ A) (lt_of_le_not_ge le_sup_left (fun h => al (le_sup_right.trans h)))
  have el := transverse ac simple bl al lc
  have h := crossIndex (X := B) bm ma em.le
  have i := crossIndex (X := B) bl la el.le
  have same := h.symm.trans i
  apply sameIndex u hm hl
  have t := relIndex_mul_index bm
  rw [same, ← relIndex_mul_index bl] at t
  exact Nat.eq_of_mul_eq_mul_left (show 0 < B.relIndex L by
    rw [relIndex,index_eq_card]; exact Nat.card_pos) t

omit [Finite G] in
private lemma goodLift {g : G} (gen : H ⊔ A ⊔ zpowers g = ⊤)
    (a : G) (ha : a ∈ A) {L : Subgroup G}
    (hl : H ≤ L) (xl : g*a ∈ L) (co : IsCoatom L) : ¬ A ≤ L := by
  intro al
  have gl : g ∈ L := by simpa using L.mul_mem xl (L.inv_mem (al ha))
  exact co.ne_top (top_le_iff.mp (gen ▸ sup_le (sup_le hl al) (zpowers_le.mpr gl)))

private lemma avoid [A.Normal] [C.Normal] (ac : A ⊓ C = B)
    (simple : ¬ (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D))
    (u : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (hm : H ≤ M) (bm : B ≤ M) (am : ¬ A ≤ M) (ma : M ⊔ A = ⊤) (mc : M ⊔ C = ⊤)
    (g : G) (gen : H ⊔ A ⊔ zpowers g = ⊤) :
    ∃ x : G, H ⊔ B ⊔ zpowers x = ⊤ := by
  have miss : ∃ a ∈ A, g*a ∉ M := by
    by_contra! h
    have gm : g ∈ M := by simpa using h 1 A.one_mem
    exact am fun a ha => by simpa using M.mul_mem (M.inv_mem gm) (h a ha)
  obtain ⟨a,ha,miss⟩ := miss
  refine ⟨g*a,?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ B ⊔ zpowers (g*a)) with e|⟨L,co,le⟩
  · exact e
  obtain ⟨hb,x⟩ := sup_le_iff.mp le
  obtain ⟨hl,bl⟩ := sup_le_iff.mp hb
  have xl := zpowers_le.mp x
  have e := uniqueBad ac simple u hm bm am ma mc L co hl bl (goodLift gen a ha hl xl co)
  exact (miss (e.ge xl)).elim

private lemma maximalKernel [B.Normal] (ba : B ≤ A) :
    ∃ C : Subgroup G, C.Normal ∧ A ⊓ C = B ∧
      ∀ D : Subgroup G, D.Normal → C ≤ D → A ⊓ D = B → D = C := by
  let S := {C : Subgroup G | C.Normal ∧ A ⊓ C = B}
  obtain ⟨C,⟨n,e⟩,max⟩ := (Set.toFinite S).exists_maximal
    ⟨B, inferInstance, inf_eq_right.mpr ba⟩
  exact ⟨C,n,e,fun D dn cd ad => le_antisymm (max ⟨dn,ad⟩ cd) cd⟩

private lemma descendUnique {Q : Type} [Group Q] [Finite Q] (f : G →* Q)
    (hf : Function.Surjective f)
    (u : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∀ K L : Subgroup Q, H.map f ≤ K → H.map f ≤ L → Nat.card K = Nat.card L → K = L := by
  intro K L hk hl e
  apply comap_injective hf
  apply sameIndex u (map_le_iff_le_comap.mp hk) (map_le_iff_le_comap.mp hl)
  rw [index_comap_of_surjective _ hf, index_comap_of_surjective _ hf]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card K from Nat.card_pos)
  rw [index_mul_card, e, index_mul_card]

omit [Finite G] in
private lemma descendSimple {Q : Type} [Group Q] (f : G →* Q) (ker : f.ker = C)
    (ac : A ⊓ C = B)
    (simple : ¬ (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D)) :
    ∀ D : Subgroup Q, D ≤ A.map f → A.map f ≤ normalizer D → D = ⊥ ∨ D = A.map f := by
  intro D da dn
  let E := A ⊓ D.comap f
  have bc : B ≤ C := ac.ge.trans inf_le_right
  have be : B ≤ E := le_inf (ac.ge.trans inf_le_left) (fun x hx =>
    mem_comap.mpr (by rw [MonoidHom.mem_ker.mp (ker.ge (bc hx))]; exact D.one_mem))
  rcases be.eq_or_lt with h|h
  · left
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (da hy)
    exact mem_bot.mpr (MonoidHom.mem_ker.mp (ker.ge (bc (h.ge ⟨hx,hy⟩))))
  rcases (show E ≤ A from inf_le_left).eq_or_lt with e|e
  · exact Or.inr (le_antisymm da (map_le_iff_le_comap.mpr (e.ge.trans inf_le_right)))
  exfalso
  refine simple ⟨E,h,e,?_⟩
  intro x hx y hy
  refine ⟨A.mul_mem (A.mul_mem hx hy.1) (A.inv_mem hx), mem_comap.mpr ?_⟩
  rw [map_mul,map_mul,map_inv]
  exact le_normalizer_iff.mp dn _ (mem_map.mpr ⟨_,hx,rfl⟩) _ hy.2

omit [Finite G] in
private lemma monolith {Q : Type} [Group Q] [A.Normal] (f : G →* Q)
    (hf : Function.Surjective f) (ker : f.ker = C) (ac : A ⊓ C = B)
    (max : ∀ D : Subgroup G, D.Normal → C ≤ D → A ⊓ D = B → D = C)
    (simpA : ∀ D : Subgroup Q, D ≤ A.map f → A.map f ≤ normalizer D → D = ⊥ ∨ D = A.map f) :
    ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → A.map f ≤ N := by
  intro N nn ne
  let _ := Normal.map (inferInstance : A.Normal) f hf
  let _ : N.Normal := nn
  have n : (A.map f ⊓ N : Subgroup Q).Normal := inferInstance
  rcases simpA (A.map f ⊓ N) inf_le_left (by rw [normalizer_eq_top]; exact le_top) with h|h
  · have cn : C ≤ N.comap f := fun x hx =>
      mem_comap.mpr (by rw [MonoidHom.mem_ker.mp (ker.ge hx)]; exact N.one_mem)
    have an : A ⊓ N.comap f = B := by
      rw [← ac]
      refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ cn)
      intro x hx
      exact ker.le (MonoidHom.mem_ker.mpr (mem_bot.mp (h.le ⟨mem_map.mpr ⟨_,hx.1,rfl⟩,hx.2⟩)))
    have eq := max (N.comap f) (normal_comap f) cn an
    exact (ne (comap_injective hf (eq.trans ker.symm))).elim
  · exact h.ge.trans inf_le_right

omit [Finite G] in
private lemma adjust [A.Normal] (full : H ⊔ A = ⊤)
    (x : G) (hx : H ⊔ zpowers x = ⊤) (g : G) :
    ∃ a ∈ A, H ⊔ zpowers (g*a) = ⊤ := by
  obtain ⟨h,hh,a,ha,e⟩ := mem_sup_of_normal_right.mp (show x*g⁻¹ ∈ H ⊔ A by rw [full]; trivial)
  refine ⟨g⁻¹*a*(g⁻¹)⁻¹,Normal.conj_mem inferInstance a ha g⁻¹,?_⟩
  let L := H ⊔ zpowers (g*(g⁻¹*a*(g⁻¹)⁻¹))
  have xl : x ∈ L := by
    have eq : h * (g*(g⁻¹*a*(g⁻¹)⁻¹)) = x := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_inv, mul_inv_cancel_right, e,
        inv_mul_cancel_right]
    rw [← eq]
    exact mul_mem_sup hh (mem_zpowers _)
  exact top_le_iff.mp (hx ▸ sup_le le_sup_left (zpowers_le.mpr xl))

private lemma recover [A.Normal] [C.Normal] (ac : A ⊓ C = B)
    (simple : ¬ (∃ D : Subgroup G, B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D))
    (u : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (g : G) (gen : H ⊔ A ⊔ zpowers g = ⊤) (a : G) (ha : a ∈ A)
    (modC : H ⊔ zpowers (g*a) ⊔ C = ⊤) : ∃ x : G, H ⊔ B ⊔ zpowers x = ⊤ := by
  rcases eq_top_or_exists_le_coatom (H ⊔ B ⊔ zpowers (g*a)) with e|⟨M,co,le⟩
  · exact ⟨_,e⟩
  obtain ⟨hb,x⟩ := sup_le_iff.mp le
  obtain ⟨hm,bm⟩ := sup_le_iff.mp hb
  have am := goodLift gen a ha hm (zpowers_le.mp x) co
  have ma := co.2 (M ⊔ A) (lt_of_le_not_ge le_sup_left (fun h => am (le_sup_right.trans h)))
  have mc : M ⊔ C = ⊤ :=
    top_le_iff.mp (modC.ge.trans (sup_le_sup_right (sup_le hm x) C))
  exact avoid ac simple u hm bm am ma mc g gen

private lemma generatorPower {Q : Type} [Group Q] [Finite Q] (f : G →* Q) (x : G)
    (y : Q) (e : zpowers (f x) = zpowers y) :
    ∃ k : ℕ, (k.Coprime (orderOf x)) ∧ f (x^k) = y := by
  obtain ⟨i,hi⟩ := (isOfFinOrder_of_finite (f x)).mem_powers_iff_mem_zpowers.mpr
    (e.ge (mem_zpowers y))
  obtain ⟨j,hj⟩ := (isOfFinOrder_of_finite y).mem_powers_iff_mem_zpowers.mpr
    (e.le (mem_zpowers (f x)))
  change f x ^ i = y at hi
  change y ^ j = f x at hj
  have cop : Nat.Coprime i (orderOf (f x)) := by
    apply Nat.coprime_of_mul_modEq_one j
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_mul,hi,hj,pow_one]
  let _ : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
  have dvd : orderOf (f x) ∣ orderOf x := orderOf_dvd_of_pow_eq_one (by
    rw [← map_pow,pow_orderOf_eq_one,map_one])
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective dvd (ZMod.unitOfCoprime i cop)
  refine ⟨_, ZMod.val_coe_unit_coprime v, ?_⟩
  rw [map_pow,← hi,pow_eq_pow_iff_modEq,← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_val, ← ZMod.unitsMap_val dvd, hv, ZMod.coe_unitOfCoprime]

private lemma prescribed [A.Normal] (H : Subgroup G) {g x h : G} (ha : h ∈ A)
    (hh : h ∈ H) (pair : zpowers h ⊔ zpowers x = A ⊔ zpowers g)
    (gen : H ⊔ A ⊔ zpowers g = ⊤) :
    ∃ a ∈ A, H ⊔ zpowers (g*a) = ⊤ := by
  let f := QuotientGroup.mk' A
  have ker : f.ker = A := QuotientGroup.ker_mk' A
  have e := congrArg (Subgroup.map f) pair
  have ea : A.map f = ⊥ := (Subgroup.map_eq_bot_iff _).mpr ker.ge
  have eh : (zpowers h).map f = ⊥ := (Subgroup.map_eq_bot_iff _).mpr ((zpowers_le.mpr ha).trans ker.ge)
  rw [Subgroup.map_sup,Subgroup.map_sup,ea,eh,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
    sup_eq_right.mpr bot_le, sup_eq_right.mpr bot_le] at e
  obtain ⟨k,cop,eq⟩ := generatorPower f x _ e
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime cop
  refine ⟨g⁻¹*x^k,ker.le (MonoidHom.mem_ker.mpr ?_),?_⟩
  · rw [map_mul,map_inv,eq,inv_mul_cancel]
  rw [mul_inv_cancel_left]
  let L := H ⊔ zpowers (x^k)
  have xl : x ∈ L := by
    rw [← hm]
    exact L.pow_mem ((show zpowers (x^k) ≤ L from le_sup_right) (mem_zpowers _)) _
  have sub : A ⊔ zpowers g ≤ L :=
    pair.ge.trans (sup_le ((zpowers_le.mpr hh).trans le_sup_left) (zpowers_le.mpr xl))
  rw [sup_assoc] at gen
  exact top_le_iff.mp (gen.ge.trans (sup_le le_sup_left sub))

omit [Finite G] in
private lemma cyclicNormal [A.Normal] (y : G) (cyc : A ⊔ zpowers y = ⊤)
    (U : Subgroup G) (au : A ≤ U) : U.Normal := by
  let f := QuotientGroup.mk' A
  have rep (x : G) : ∃ n : ℤ, f x = f y ^ n := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp (show x ∈ A ⊔ zpowers y by rw [cyc]; trivial)
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hb
    have eq : f a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    exact ⟨n,by rw [map_mul,eq,one_mul,map_zpow]⟩
  have ker : f.ker ≤ U := (QuotientGroup.ker_mk' A).le.trans au
  constructor
  intro x hx g
  obtain ⟨i,hi⟩ := rep x
  obtain ⟨j,hj⟩ := rep g
  have h : f (g*x*g⁻¹) = f x := by
    rw [map_mul,map_mul,map_inv,hi,hj,← zpow_add,add_comm,zpow_add,mul_inv_cancel_right]
  rw [← comap_map_eq_self ker]
  exact mem_comap.mpr (mem_map.mpr ⟨x,hx,h.symm⟩)

private lemma outerCyclic [A.Normal] {h y x g : G} (hh : h ∈ H)
    (cyc : A ⊔ zpowers y = ⊤) (pair : zpowers h ⊔ zpowers x = A ⊔ zpowers y)
    (gen : H ⊔ A ⊔ zpowers g = ⊤) :
    ∃ a ∈ A, H ⊔ zpowers (g*a) = ⊤ := by
  let U := H ⊔ A
  let _ : U.Normal := cyclicNormal y cyc U le_sup_right
  have hu : H ≤ U := le_sup_left
  have e : zpowers h ⊔ zpowers x = U ⊔ zpowers g := pair.trans (cyc.trans gen.symm)
  obtain ⟨u,hU,good⟩ := prescribed H (hu hh) hh e (by
    rw [sup_eq_right.mpr hu]; exact gen)
  have ua : u ∈ A ⊔ H := by rw [sup_comm]; exact hU
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp ua
  refine ⟨a,ha,top_le_iff.mp (good.ge.trans (sup_le le_sup_left (zpowers_le.mpr ?_)))⟩
  rw [← mul_assoc]
  let L := H ⊔ zpowers (g*a)
  exact L.mul_mem ((show zpowers (g*a) ≤ L from le_sup_right) (mem_zpowers _))
    ((show H ≤ L from le_sup_left) hb)

omit [Finite G] in
open scoped Pointwise in
private lemma nontrivialH (u : ∀ K L : Subgroup G, H ≤ K → H ≤ L →
    Nat.card K = Nat.card L → K = L)
    (na : ¬ (∀ x ∈ A, ∀ y ∈ A, x*y = y*x))
    (least : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) : H ≠ ⊥ := by
  intro e
  apply na
  intro x hx y hy
  by_cases z : x = 1
  · simp [z]
  have n : (zpowers x).Normal := by
    apply Normal.of_conjugate_fixed
    intro g
    apply u _ _ (by rw [e]; exact bot_le) (by rw [e]; exact bot_le)
    exact (Nat.card_congr ((zpowers x).equivMapOfInjective
      (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp (least _ n (mt zpowers_eq_bot.mp z) hy)
  exact (Commute.refl x).zpow_right i

omit [Finite G] in
private lemma witness (nt : H ≠ ⊥) : ∃ h ∈ H, h ≠ 1 := by
  by_contra! h
  exact nt (eq_bot_iff.mpr fun x hx => mem_bot.mpr (h x hx))

end

/-- 3/2-generation for the cyclic extensions of the nonabelian simple socle. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G),
    A.Normal →
    (∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) →
    ∀ g h : G, h ∈ A ⊔ zpowers g → h ≠ 1 →
    ∃ x : G, zpowers h ⊔ zpowers x = A ⊔ zpowers g

/-- Only subgroups injecting properly and nontrivially into a noncyclic outer quotient. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H A : Subgroup G),
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    A.Normal →
    (∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N) →
    H ≠ ⊥ → H ⊓ A = ⊥ → H ⊔ A ≠ ⊤ → (∀ y : G, A ⊔ zpowers y ≠ ⊤) → ∀ g : G, H ⊔ A ⊔ zpowers g = ⊤ →
    ∃ a ∈ A, H ⊔ zpowers (g*a) = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R2_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ G _ _ H B A u bn an ba simple nonab gen
  obtain ⟨g,hg⟩ := gen
  obtain ⟨C,cn,ac,max⟩ := maximalKernel ba.le
  let f := QuotientGroup.mk' C
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective C
  have ker : f.ker = C := QuotientGroup.ker_mk' C
  have simpA := descendSimple f ker ac simple
  have minA := monolith f hf ker ac max simpA
  have uq := descendUnique f hf u
  have na : ¬ (∀ x ∈ A.map f, ∀ y ∈ A.map f, x*y = y*x) := by
    intro ab
    apply nonab
    intro x hx y hy
    rw [← ac]
    refine ⟨A.mul_mem (A.mul_mem (A.mul_mem hx hy) (A.inv_mem hx)) (A.inv_mem hy),?_⟩
    apply ker.le
    apply MonoidHom.mem_ker.mpr
    rw [← commutatorElement_def, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact ab _ (mem_map.mpr ⟨_,hx,rfl⟩) _ (mem_map.mpr ⟨_,hy,rfl⟩)
  let _ := Normal.map an f hf
  have lift : ∃ y ∈ A.map f, H.map f ⊔ zpowers (f g*y) = ⊤ := by

    have nt := nontrivialH uq na minA
    have pair := h₁ _ _ (Normal.map an f hf) simpA na minA
    by_cases full : H.map f ⊔ A.map f = ⊤
    · obtain ⟨h,hh,ne⟩ := witness nt
      obtain ⟨x,hx⟩ := pair h h ((show zpowers h ≤ A.map f ⊔ zpowers h from le_sup_right) (mem_zpowers h)) ne
      have sub : A.map f ≤ H.map f ⊔ zpowers x :=
        le_sup_left.trans (hx.ge.trans (sup_le_sup_right (zpowers_le.mpr hh) _))
      exact adjust full x (top_le_iff.mp (full.ge.trans (sup_le le_sup_left sub))) _
    have genQ : H.map f ⊔ A.map f ⊔ zpowers (f g) = ⊤ := by
      rw [← MonoidHom.map_zpowers, ← Subgroup.map_sup, ← Subgroup.map_sup, hg,
          map_top_of_surjective f hf]
    by_cases cyc : ∃ y, A.map f ⊔ zpowers y = ⊤
    · obtain ⟨y,cy⟩ := cyc
      obtain ⟨h,hh,ne⟩ := witness nt
      obtain ⟨x,hx⟩ := pair y h (by rw [cy]; trivial) ne
      exact outerCyclic hh cy hx genQ
    by_cases dis : H.map f ⊓ A.map f = ⊥
    · exact h₂ _ _ _ uq (Normal.map an f hf) simpA na minA nt dis full (not_exists.mp cyc) _ genQ
    obtain ⟨h,hh,ne⟩ := witness dis
    have sub : A.map f ≤ A.map f ⊔ zpowers (f g) := le_sup_left
    obtain ⟨x,hx⟩ := pair (f g) h (sub hh.2) ne
    exact prescribed _ hh.2 hh.1 hx genQ
  obtain ⟨y,hy,lift⟩ := lift
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
  apply recover ac simple u g hg a ha
  rw [← map_mul, ← MonoidHom.map_zpowers, ← Subgroup.map_sup] at lift
  rw [← ker, ← comap_map_eq, lift, comap_top]

end OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1

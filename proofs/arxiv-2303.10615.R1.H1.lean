import OMAReductions.R_arxiv_2303_10615_R1

namespace OMA.P_arxiv_2303_10615_R1_H1

open OMA.S_arxiv_2303_10615

private abbrev V4 := ZMod 2 × ZMod 2

private def colShift : Fin 3 → V4
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)

private def shiftVal (g : V4) (k : Fin 3) : ZMod 2 :=
  if g = 0 ∨ g = colShift k then 0 else 1

private lemma shiftVal_zero (k : Fin 3) : shiftVal 0 k = 0 := by decide +revert

private lemma shiftVal_sum_fin3 (g : V4) : ∑ k : Fin 3, shiftVal g k = 0 := by decide +revert

private lemma shiftVal_count (b : ZMod 2) (k : Fin 3) :
    (Finset.univ.filter (fun g : V4 => b + shiftVal g k = 1)).card = 2 := by decide +revert

private lemma shiftVal_unique_pair (g₁ g₂ : V4) (k₁ k₂ : Fin 3) :
    g₁ ≠ g₂ → shiftVal g₁ k₁ = shiftVal g₂ k₁ → shiftVal g₁ k₂ = shiftVal g₂ k₂ → k₁ = k₂ := by
  decide +revert

private lemma shiftVal_sum_eq_colShift (b : ZMod 2) (k : Fin 3) (g₁ g₂ : V4) :
    g₁ ≠ g₂ → b + shiftVal g₁ k = 1 → b + shiftVal g₂ k = 1 → g₁ + g₂ = colShift k := by
  decide +revert

private lemma shiftVal_exists_both (b₁ b₂ : ZMod 2) (k₁ k₂ : Fin 3) :
    k₁ ≠ k₂ → ∃ g : V4, b₁ + shiftVal g k₁ = 1 ∧ b₂ + shiftVal g k₂ = 1 := by
  decide +revert

private lemma shiftVal_exists_one (b : ZMod 2) (k : Fin 3) :
    ∃ g : V4, b + shiftVal g k = 1 := by
  decide +revert

private lemma v4_add_eq_iff (a₁ a₂ b₁ b₂ : V4) :
    a₁ + a₂ = b₁ + b₂ → a₁ + b₁ = a₂ + b₂ := by decide +revert

private lemma v4_eq_add_of_add_eq (a b h : V4) :
    a + b = h → b = a + h := by decide +revert

private lemma v4_eq_of_add_eq_zero (a h : V4) :
    a + h = 0 → a = h := by decide +revert

private lemma v4_add_self (a : V4) : a + a = 0 := by decide +revert

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma zmod2_eq_of_eq_one_iff (x y : ZMod 2) (h : x = 1 ↔ y = 1) : x = y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp_all

private lemma sym2_card_filter_eq_two {V : Type} [Fintype V] [DecidableEq V]
    {z : Sym2 V} (hz : ¬ z.IsDiag) :
    (Finset.univ.filter (fun v : V => v ∈ z)).card = 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      intro h; subst h; exact hz rfl
    have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]

private lemma sym2_exists_mem {V : Type} (z : Sym2 V) : ∃ v : V, v ∈ z := by
  induction z using Sym2.ind with
  | _ a b => exact ⟨a, by simp⟩

private lemma cubic_handshaking {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : Loopless ends) (hcub : Cubic ends) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have h1 : ∑ v : V, deg ends Finset.univ v = 3 * Fintype.card V := by
    calc ∑ v : V, deg ends Finset.univ v
        = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hcub v)
      _ = 3 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ v : V, deg ends Finset.univ v =
      ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
  have h3 : ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card = 2 * Fintype.card E := by
    calc ∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card
        = ∑ _e : E, 2 := Finset.sum_congr rfl (fun e _ => sym2_card_filter_eq_two (hloop e))
      _ = 2 * Fintype.card E := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

private lemma isCDC_finite {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) : {C : Multiset (Finset E) | IsCDC ends C}.Finite := by
  let U : Multiset (Finset E) := (Finset.univ : Finset (Finset E)).val +
    (Finset.univ : Finset (Finset E)).val
  refine (U.powerset.toFinset.finite_toSet).subset ?_
  intro C hC
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro S
  by_cases hS : S ∈ C
  · obtain ⟨e, he⟩ := (hC.1 S hS).1
    have hcnt : C.count S ≤ (C.filter fun T => e ∈ T).card := by
      have h1 : C.count S ≤ (C.filter fun T => e ∈ T).count S := by
        rw [Multiset.count_filter]; simp [he]
      exact h1.trans (Multiset.count_le_card _ _)
    have h2 : (C.filter fun T => e ∈ T).card = 2 := hC.2 e
    have hU1 : (Finset.univ : Finset (Finset E)).val.count S = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ S)
    have hU : U.count S = 2 := by
      simp [U, Multiset.count_add, hU1]
    omega
  · simp [Multiset.count_eq_zero.mpr hS]

private def boundaryMap {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun f v := ∑ e : E, if v ∈ ends e then f e else 0
  map_add' f g := by
    ext v
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  map_smul' a f := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp

private def sumMap {V : Type} [Fintype V] : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun g := ∑ v : V, g v
  map_add' g h := by simp [Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.mul_sum]

private lemma range_boundary_le_ker_sum {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hloop : Loopless ends) :
    LinearMap.range (boundaryMap ends) ≤ LinearMap.ker (sumMap (V := V)) := by
  rintro _ ⟨f, rfl⟩
  rw [LinearMap.mem_ker]
  simp only [sumMap, boundaryMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sym2_card_filter_eq_two (hloop e)]
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

private lemma card_ker_boundary_ge {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hV4 : 4 ≤ Fintype.card V)
    (hloop : Loopless ends) (hcub : Cubic ends) :
    ∃ (_ : Fintype (LinearMap.ker (boundaryMap ends))),
      2 ^ (Fintype.card V / 2 + 1) ≤ Fintype.card (LinearMap.ker (boundaryMap ends)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, ?_⟩
  have hVpos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
  have hsum_top : LinearMap.range (sumMap (V := V)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨fun v => if v = v₀ then a else 0, ?_⟩
    simp [sumMap]
  have hker_sum : Module.finrank (ZMod 2) (LinearMap.ker (sumMap (V := V))) + 1 =
      Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker (sumMap (V := V))
    rw [hsum_top, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
    omega
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range (boundaryMap ends)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (sumMap (V := V))) :=
    Submodule.finrank_mono (range_boundary_le_ker_sum hloop)
  have hbd := LinearMap.finrank_range_add_finrank_ker (boundaryMap ends)
  rw [Module.finrank_fintype_fun_eq_card] at hbd
  have hhs := cubic_handshaking hloop hcub
  have hfin_ge : Fintype.card V / 2 + 1 ≤
      Module.finrank (ZMod 2) (LinearMap.ker (boundaryMap ends)) := by omega
  have hcard : Fintype.card (LinearMap.ker (boundaryMap ends)) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (boundaryMap ends)) := by
    let b := Module.finBasis (ZMod 2) (LinearMap.ker (boundaryMap ends))
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard]
  exact Nat.pow_le_pow_right (by omega) hfin_ge

private def supp {E : Type} [Fintype E] (f : E → ZMod 2) : Finset E :=
  Finset.univ.filter (fun e => f e = 1)

private lemma mem_supp_iff {E : Type} [Fintype E] (f : E → ZMod 2) (e : E) :
    e ∈ supp f ↔ f e = 1 := by
  simp [supp]

private lemma boundary_apply_eq_deg {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (f : E → ZMod 2) (v : V) :
    boundaryMap ends f v = (deg ends (supp f) v : ZMod 2) := by
  have hterm : ∀ e : E, (if v ∈ ends e then f e else 0) =
      if (f e = 1 ∧ v ∈ ends e) then (1 : ZMod 2) else 0 := by
    intro e
    rcases zmod2_eq_zero_or_one (f e) with h | h <;>
      by_cases hv : v ∈ ends e <;> simp [h, hv]
  simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, deg, supp, Finset.filter_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_congr rfl fun e _ => hterm e

private lemma deg_supp_of_mem_ker {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hcub : Cubic ends)
    {f : E → ZMod 2} (hf : f ∈ LinearMap.ker (boundaryMap ends)) (v : V) :
    deg ends (supp f) v = 0 ∨ deg ends (supp f) v = 2 := by
  have hle : deg ends (supp f) v ≤ 3 := by
    calc deg ends (supp f) v
        ≤ deg ends Finset.univ v :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 3 := hcub v
  have h0 : (deg ends (supp f) v : ZMod 2) = 0 := by
    rw [← boundary_apply_eq_deg]
    exact congrFun (LinearMap.mem_ker.mp hf) v
  have hdvd : 2 ∣ deg ends (supp f) v := (ZMod.natCast_eq_zero_iff _ _).mp h0
  omega

private def edgeAdj {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (S : Finset E)
    (e f : E) : Prop :=
  e ∈ S ∧ f ∈ S ∧ ∃ v : V, v ∈ ends e ∧ v ∈ ends f

private def edgeReach {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) :
    E → E → Prop :=
  Relation.ReflTransGen (edgeAdj ends S)

private lemma edgeAdj_symm {V E : Type} [DecidableEq V] {ends : E → Sym2 V} {S : Finset E}
    {e f : E} (h : edgeAdj ends S e f) : edgeAdj ends S f e :=
  ⟨h.2.1, h.1, let ⟨v, hve, hvf⟩ := h.2.2; ⟨v, hvf, hve⟩⟩

private lemma edgeReach_symm {V E : Type} [DecidableEq V] {ends : E → Sym2 V} {S : Finset E}
    {e f : E} (h : edgeReach ends S e f) : edgeReach ends S f e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (edgeAdj_symm hstep) ih

private noncomputable def edgeComp {V E : Type} [DecidableEq V]
    (ends : E → Sym2 V) (S : Finset E) (e : E) : Finset E := by
  classical
  exact S.filter (fun f => edgeReach ends S e f)

private lemma mem_edgeComp_iff {V E : Type} [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset E} {e f : E} :
    f ∈ edgeComp ends S e ↔ f ∈ S ∧ edgeReach ends S e f := by
  classical
  simp [edgeComp]

private lemma self_mem_edgeComp {V E : Type} [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset E} {e : E} (he : e ∈ S) :
    e ∈ edgeComp ends S e :=
  mem_edgeComp_iff.mpr ⟨he, Relation.ReflTransGen.refl⟩

private lemma edgeComp_subset {V E : Type} [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset E} {e : E} :
    edgeComp ends S e ⊆ S := fun _ hf => (mem_edgeComp_iff.mp hf).1

private lemma edgeComp_eq_of_mem {V E : Type} [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset E} {e f : E} (hf : f ∈ edgeComp ends S e) :
    edgeComp ends S f = edgeComp ends S e := by
  have hef : edgeReach ends S e f := (mem_edgeComp_iff.mp hf).2
  ext x
  simp only [mem_edgeComp_iff]
  exact ⟨fun ⟨hxS, hfx⟩ => ⟨hxS, hef.trans hfx⟩,
    fun ⟨hxS, hex⟩ => ⟨hxS, (edgeReach_symm hef).trans hex⟩⟩

private noncomputable def comps {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) : Finset (Finset E) :=
  S.image (edgeComp ends S)

private lemma mem_comps_subset {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {S C : Finset E} (hC : C ∈ comps ends S) : C ⊆ S := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hC
  exact edgeComp_subset

private lemma edgeComp_eq_of_mem_comps {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {S C : Finset E} {e : E}
    (hC : C ∈ comps ends S) (he : e ∈ C) : C = edgeComp ends S e := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
  exact (edgeComp_eq_of_mem he).symm

private lemma edgeReach_restrict {V E : Type} [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset E} {e x y : E}
    (hx : x ∈ edgeComp ends S e) (hxy : edgeReach ends S x y) :
    edgeReach ends (edgeComp ends S e) x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxz hzy ih =>
    have hex : edgeReach ends S e x := (mem_edgeComp_iff.mp hx).2
    have hzC : _ ∈ edgeComp ends S e := mem_edgeComp_iff.mpr ⟨hzy.1, hex.trans hxz⟩
    have hyC : _ ∈ edgeComp ends S e :=
      mem_edgeComp_iff.mpr ⟨hzy.2.1, hex.trans (hxz.tail hzy)⟩
    exact ih.tail ⟨hzC, hyC, hzy.2.2⟩

private lemma isCircuit_of_mem_comps {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} {S C : Finset E}
    (heven : ∀ v : V, deg ends S v = 0 ∨ deg ends S v = 2)
    (hC : C ∈ comps ends S) : IsCircuit ends C := by
  obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hC
  refine ⟨⟨e, self_mem_edgeComp heS⟩, ?_, ?_⟩
  · intro v
    by_cases hv : ∃ x ∈ edgeComp ends S e, v ∈ ends x
    · obtain ⟨x, hxC, hxv⟩ := hv
      have hfilt : (edgeComp ends S e).filter (fun y => v ∈ ends y) =
          S.filter (fun y => v ∈ ends y) := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hyC, hyv⟩; exact ⟨edgeComp_subset hyC, hyv⟩
        · intro ⟨hyS, hyv⟩
          have hxS := edgeComp_subset hxC
          have hex := (mem_edgeComp_iff.mp hxC).2
          have hxy : edgeAdj ends S x y := ⟨hxS, hyS, v, hxv, hyv⟩
          exact ⟨mem_edgeComp_iff.mpr ⟨hyS, hex.tail hxy⟩, hyv⟩
      have hdeg : deg ends (edgeComp ends S e) v = deg ends S v := by
        unfold deg; rw [hfilt]
      have hpos : 0 < deg ends (edgeComp ends S e) v := by
        unfold deg
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxC, hxv⟩⟩
      rcases heven v with h0 | h2
      · omega
      · right; omega
    · left
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxC hxv
      exact hv ⟨x, hxC, hxv⟩
  · intro x hx y hy
    have hex := (mem_edgeComp_iff.mp hx).2
    have hey := (mem_edgeComp_iff.mp hy).2
    exact edgeReach_restrict hx ((edgeReach_symm hex).trans hey)

private lemma comps_filter_mem_card {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (S : Finset E) (e : E) :
    ((comps ends S).val.filter (fun C => e ∈ C)).card = if e ∈ S then 1 else 0 := by
  have hval : ((comps ends S).val.filter (fun C => e ∈ C)).card =
      ((comps ends S).filter (fun C => e ∈ C)).card := by
    rw [← Finset.filter_val]; rfl
  rw [hval]
  by_cases he : e ∈ S
  · rw [if_pos he]
    have hset : (comps ends S).filter (fun C => e ∈ C) = {edgeComp ends S e} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hC, heC⟩; exact edgeComp_eq_of_mem_comps hC heC
      · rintro rfl
        exact ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, self_mem_edgeComp he⟩
    rw [hset, Finset.card_singleton]
  · rw [if_neg he, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC heC
    exact he (mem_comps_subset hC heC)

private lemma mem_finset_sum_multiset {α β : Type*} [DecidableEq β]
    (s : Finset β) (F : β → Multiset α) (x : α) :
    x ∈ ∑ g ∈ s, F g ↔ ∃ g ∈ s, x ∈ F g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    simp [or_and_right, exists_or]

private lemma filter_finset_sum_multiset {α β : Type*} [DecidableEq β]
    (s : Finset β) (F : β → Multiset α) (p : α → Prop) [DecidablePred p] :
    (∑ g ∈ s, F g).filter p = ∑ g ∈ s, (F g).filter p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma card_finset_sum_multiset {α β : Type*} [DecidableEq β]
    (s : Finset β) (F : β → Multiset α) :
    (∑ g ∈ s, F g).card = ∑ g ∈ s, (F g).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]

private def shiftVec {E : Type} (c : E → Fin 3) (g : V4) : E → ZMod 2 :=
  fun e => shiftVal g (c e)

private lemma shiftVec_mem_ker {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hcub : Cubic ends)
    {c : E → Fin 3}
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (g : V4) :
    shiftVec c g ∈ LinearMap.ker (boundaryMap ends) := by
  rw [LinearMap.mem_ker]
  ext v
  simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, shiftVec]
  rw [← Finset.sum_filter]
  let Iv : Finset E := Finset.univ.filter (fun e => v ∈ ends e)
  have hinj : Set.InjOn c Iv := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    exact hc e₁ e₂ hne ⟨v, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩ heq
  have himg : Iv.image c = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj]
    exact hcub v
  have hsum : ∑ e ∈ Iv, shiftVal g (c e) = ∑ k ∈ Iv.image c, shiftVal g k :=
    (Finset.sum_image fun e₁ he₁ e₂ he₂ heq => hinj he₁ he₂ heq).symm
  change ∑ e ∈ Iv, shiftVal g (c e) = 0
  rw [hsum, himg, shiftVal_sum_fin3]

private def slice {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (c : E → Fin 3)
    (X : LinearMap.ker (boundaryMap ends)) (g : V4) : Finset E :=
  supp (X.1 + shiftVec c g)

private noncomputable def cdcOf {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (c : E → Fin 3)
    (X : LinearMap.ker (boundaryMap ends)) : Multiset (Finset E) :=
  ∑ g : V4, (comps ends (slice ends c X g)).val

private lemma mem_cdcOf_iff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (c : E → Fin 3)
    (X : LinearMap.ker (boundaryMap ends)) (C : Finset E) :
    C ∈ cdcOf ends c X ↔ ∃ g : V4, C ∈ comps ends (slice ends c X g) := by
  simp only [cdcOf, mem_finset_sum_multiset, Finset.mem_univ, true_and, Finset.mem_val]

private lemma slice_mem_ker {V E : Type} [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} (hcub : Cubic ends)
    {c : E → Fin 3}
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (X : LinearMap.ker (boundaryMap ends)) (g : V4) :
    X.1 + shiftVec c g ∈ LinearMap.ker (boundaryMap ends) :=
  Submodule.add_mem _ X.2 (shiftVec_mem_ker hcub hc g)

private lemma cdcOf_isCDC {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends)
    {c : E → Fin 3}
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (X : LinearMap.ker (boundaryMap ends)) :
    IsCDC ends (cdcOf ends c X) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨g, hg⟩ := (mem_cdcOf_iff ends c X C).mp hC
    exact isCircuit_of_mem_comps (deg_supp_of_mem_ker hcub (slice_mem_ker hcub hc X g)) hg
  · intro e
    unfold cdcOf
    rw [filter_finset_sum_multiset, card_finset_sum_multiset]
    calc ∑ g : V4, ((comps ends (slice ends c X g)).val.filter (fun C => e ∈ C)).card
        = ∑ g : V4, (if e ∈ slice ends c X g then 1 else 0) :=
          Finset.sum_congr rfl fun g _ => comps_filter_mem_card ends (slice ends c X g) e
      _ = (Finset.univ.filter (fun g : V4 => X.1 e + shiftVal g (c e) = 1)).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp [slice, mem_supp_iff, shiftVec]
      _ = 2 := shiftVal_count (X.1 e) (c e)

private lemma slice_label_unique {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hcub : Cubic ends)
    {c : E → Fin 3}
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    (X : LinearMap.ker (boundaryMap ends)) {C : Finset E} {g₁ g₂ : V4}
    (h1 : C ∈ comps ends (slice ends c X g₁))
    (h2 : C ∈ comps ends (slice ends c X g₂)) : g₁ = g₂ := by
  by_contra hne
  have hcirc : IsCircuit ends C :=
    isCircuit_of_mem_comps (deg_supp_of_mem_ker hcub (slice_mem_ker hcub hc X g₁)) h1
  obtain ⟨e, heC⟩ := hcirc.1
  obtain ⟨v, hve⟩ := sym2_exists_mem (ends e)
  have hdeg2 : deg ends C v = 2 := by
    have hpos : 0 < deg ends C v := by
      unfold deg
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hve⟩⟩
    rcases hcirc.2.1 v with h0 | h2'
    · omega
    · exact h2'
  have h1lt : 1 < (C.filter (fun x => v ∈ ends x)).card := by
    change 1 < deg ends C v; omega
  obtain ⟨f, hf_filt, hfe⟩ := Finset.exists_mem_ne h1lt e
  have ⟨hfC, hvf⟩ := Finset.mem_filter.mp hf_filt
  have hce_ne_cf : c e ≠ c f := hc e f hfe.symm ⟨v, hve, hvf⟩
  have he1 : X.1 e + shiftVal g₁ (c e) = 1 :=
    (mem_supp_iff _ e).mp (mem_comps_subset h1 heC)
  have he2 : X.1 e + shiftVal g₂ (c e) = 1 :=
    (mem_supp_iff _ e).mp (mem_comps_subset h2 heC)
  have hf1 : X.1 f + shiftVal g₁ (c f) = 1 :=
    (mem_supp_iff _ f).mp (mem_comps_subset h1 hfC)
  have hf2 : X.1 f + shiftVal g₂ (c f) = 1 :=
    (mem_supp_iff _ f).mp (mem_comps_subset h2 hfC)
  have hse : shiftVal g₁ (c e) = shiftVal g₂ (c e) :=
    add_left_cancel (he1.trans he2.symm)
  have hsf : shiftVal g₁ (c f) = shiftVal g₂ (c f) :=
    add_left_cancel (hf1.trans hf2.symm)
  exact hce_ne_cf (shiftVal_unique_pair g₁ g₂ (c e) (c f) hne hse hsf)

private lemma cdcOf_fiber_exists_shift {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {ends : E → Sym2 V} (hV4 : 4 ≤ Fintype.card V)
    (hloop : Loopless ends) (hcub : Cubic ends) (hconn : ConnectedWithout ends ∅)
    {c : E → Fin 3}
    (hc : ∀ e f : E, e ≠ f → (∃ v : V, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)
    {X Y : LinearMap.ker (boundaryMap ends)}
    (hXY : cdcOf ends c X = cdcOf ends c Y) :
    ∃ h : V4, Y.1 = X.1 + shiftVec c h := by
  classical
  let lbl (Z : LinearMap.ker (boundaryMap ends)) (C : Finset E) : V4 :=
    if hC : C ∈ cdcOf ends c Z then
      Classical.choose ((mem_cdcOf_iff ends c Z C).mp hC)
    else 0
  have hlbl_mem : ∀ Z C, C ∈ cdcOf ends c Z → C ∈ comps ends (slice ends c Z (lbl Z C)) := by
    intro Z C hC
    simp only [lbl, dif_pos hC]
    exact Classical.choose_spec ((mem_cdcOf_iff ends c Z C).mp hC)
  have hlbl_eq : ∀ Z C g, C ∈ comps ends (slice ends c Z g) → lbl Z C = g := by
    intro Z C g hg
    have hC : C ∈ cdcOf ends c Z := (mem_cdcOf_iff ends c Z C).mpr ⟨g, hg⟩
    exact slice_label_unique hcub hc Z (hlbl_mem Z C hC) hg
  let δ (C : Finset E) : V4 := lbl X C + lbl Y C
  have hδ_same_edge : ∀ e C₁ C₂, C₁ ∈ cdcOf ends c X → C₂ ∈ cdcOf ends c X →
      e ∈ C₁ → e ∈ C₂ → δ C₁ = δ C₂ := by
    intro e C₁ C₂ hC₁ hC₂ he₁ he₂
    by_cases heq : C₁ = C₂
    · subst heq; rfl
    · have hX₁ := hlbl_mem X C₁ hC₁
      have hX₂ := hlbl_mem X C₂ hC₂
      have hY₁ := hlbl_mem Y C₁ (hXY ▸ hC₁)
      have hY₂ := hlbl_mem Y C₂ (hXY ▸ hC₂)
      have hgX_ne : lbl X C₁ ≠ lbl X C₂ := by
        intro hg
        rw [hg] at hX₁
        exact heq ((edgeComp_eq_of_mem_comps hX₁ he₁).trans
          (edgeComp_eq_of_mem_comps hX₂ he₂).symm)
      have hgY_ne : lbl Y C₁ ≠ lbl Y C₂ := by
        intro hg
        rw [hg] at hY₁
        exact heq ((edgeComp_eq_of_mem_comps hY₁ he₁).trans
          (edgeComp_eq_of_mem_comps hY₂ he₂).symm)
      have hX_sum : lbl X C₁ + lbl X C₂ = colShift (c e) :=
        shiftVal_sum_eq_colShift (X.1 e) (c e) (lbl X C₁) (lbl X C₂) hgX_ne
          ((mem_supp_iff _ e).mp (mem_comps_subset hX₁ he₁))
          ((mem_supp_iff _ e).mp (mem_comps_subset hX₂ he₂))
      have hY_sum : lbl Y C₁ + lbl Y C₂ = colShift (c e) :=
        shiftVal_sum_eq_colShift (Y.1 e) (c e) (lbl Y C₁) (lbl Y C₂) hgY_ne
          ((mem_supp_iff _ e).mp (mem_comps_subset hY₁ he₁))
          ((mem_supp_iff _ e).mp (mem_comps_subset hY₂ he₂))
      exact v4_add_eq_iff _ _ _ _ (hX_sum.trans hY_sum.symm)
  have hδ_inc : ∀ v e f C_e C_f, v ∈ ends e → v ∈ ends f →
      C_e ∈ cdcOf ends c X → e ∈ C_e → C_f ∈ cdcOf ends c X → f ∈ C_f →
      δ C_e = δ C_f := by
    intro v e f C_e C_f hve hvf hCe heC hCf hfC
    by_cases hef : e = f
    · subst hef; exact hδ_same_edge e C_e C_f hCe hCf heC hfC
    · have hcne : c e ≠ c f := hc e f hef ⟨v, hve, hvf⟩
      obtain ⟨g, hge, hgf⟩ := shiftVal_exists_both (X.1 e) (X.1 f) (c e) (c f) hcne
      have heS : e ∈ slice ends c X g := (mem_supp_iff _ e).mpr hge
      have hfS : f ∈ slice ends c X g := (mem_supp_iff _ f).mpr hgf
      let C_ef := edgeComp ends (slice ends c X g) e
      have hCef_mem : C_ef ∈ cdcOf ends c X :=
        (mem_cdcOf_iff ends c X C_ef).mpr ⟨g, Finset.mem_image.mpr ⟨e, heS, rfl⟩⟩
      have he_Cef : e ∈ C_ef := self_mem_edgeComp heS
      have hf_Cef : f ∈ C_ef :=
        mem_edgeComp_iff.mpr ⟨hfS, Relation.ReflTransGen.single ⟨heS, hfS, v, hve, hvf⟩⟩
      exact (hδ_same_edge e C_e C_ef hCe hCef_mem heC he_Cef).trans
        (hδ_same_edge f C_ef C_f hCef_mem hCf hf_Cef hfC)
  have hex_circ : ∀ e : E, ∃ C ∈ cdcOf ends c X, e ∈ C := by
    intro e
    obtain ⟨g, hg⟩ := shiftVal_exists_one (X.1 e) (c e)
    have heS : e ∈ slice ends c X g := (mem_supp_iff _ e).mpr hg
    exact ⟨edgeComp ends (slice ends c X g) e,
      (mem_cdcOf_iff ends c X _).mpr ⟨g, Finset.mem_image.mpr ⟨e, heS, rfl⟩⟩,
      self_mem_edgeComp heS⟩
  have hδ_path : ∀ u v : V,
      Relation.ReflTransGen (fun x y => ∃ e : E, e ∉ (∅ : Set E) ∧ ends e = s(x, y)) u v →
      ∀ e_u e_v C_u C_v, u ∈ ends e_u → v ∈ ends e_v →
      C_u ∈ cdcOf ends c X → e_u ∈ C_u → C_v ∈ cdcOf ends c X → e_v ∈ C_v →
      δ C_u = δ C_v := by
    intro u v hpath
    induction hpath with
    | refl =>
      intro e_u e_v C_u C_v hu hv hCu heu hCv hev
      exact hδ_inc u e_u e_v C_u C_v hu hv hCu heu hCv hev
    | @tail w z _ hstep ih =>
      intro e_u e_z C_u C_z hu hz hCu heu hCz hez
      obtain ⟨e_step, _, hstep_eq⟩ := hstep
      obtain ⟨C_step, hCstep, hestep⟩ := hex_circ e_step
      have hw_step : w ∈ ends e_step := by rw [hstep_eq]; simp
      have hz_step : z ∈ ends e_step := by rw [hstep_eq]; simp
      have h1 : δ C_u = δ C_step := ih e_u e_step C_u C_step hu hw_step hCu heu hCstep hestep
      have h2 : δ C_step = δ C_z := hδ_inc z e_step e_z C_step C_z hz_step hz hCstep hestep hCz hez
      exact h1.trans h2
  have hδ_const : ∀ C₁ C₂, C₁ ∈ cdcOf ends c X → C₂ ∈ cdcOf ends c X → δ C₁ = δ C₂ := by
    intro C₁ C₂ hC₁ hC₂
    have hcirc₁ := (cdcOf_isCDC hcub hc X).1 C₁ hC₁
    have hcirc₂ := (cdcOf_isCDC hcub hc X).1 C₂ hC₂
    obtain ⟨e₁, he₁⟩ := hcirc₁.1
    obtain ⟨e₂, he₂⟩ := hcirc₂.1
    obtain ⟨v₁, hv₁⟩ := sym2_exists_mem (ends e₁)
    obtain ⟨v₂, hv₂⟩ := sym2_exists_mem (ends e₂)
    exact hδ_path v₁ v₂ (hconn v₁ v₂) e₁ e₂ C₁ C₂ hv₁ hv₂ hC₁ he₁ hC₂ he₂
  have hEpos : 0 < Fintype.card E := by
    have := cubic_handshaking hloop hcub
    omega
  obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hEpos
  obtain ⟨C₀, hC₀, _⟩ := hex_circ e₀
  refine ⟨δ C₀, ?_⟩
  ext e
  refine zmod2_eq_of_eq_one_iff _ _ ?_
  constructor
  · intro hYe
    have heS0 : e ∈ slice ends c Y 0 := by
      rw [slice, mem_supp_iff]
      simp [shiftVec, shiftVal_zero, hYe]
    let C := edgeComp ends (slice ends c Y 0) e
    have hC_compY : C ∈ comps ends (slice ends c Y 0) := Finset.mem_image.mpr ⟨e, heS0, rfl⟩
    have hC_cdcY : C ∈ cdcOf ends c Y := (mem_cdcOf_iff ends c Y C).mpr ⟨0, hC_compY⟩
    have hC_cdcX : C ∈ cdcOf ends c X := hXY.symm ▸ hC_cdcY
    have hlblY : lbl Y C = 0 := hlbl_eq Y C 0 hC_compY
    have hδC : lbl X C + lbl Y C = δ C₀ := hδ_const C C₀ hC_cdcX hC₀
    rw [hlblY, add_zero] at hδC
    have hC_compX : C ∈ comps ends (slice ends c X (δ C₀)) := by
      rw [← hδC]
      exact hlbl_mem X C hC_cdcX
    exact (mem_supp_iff _ e).mp (mem_comps_subset hC_compX (self_mem_edgeComp heS0))
  · intro hXe
    have heSh : e ∈ slice ends c X (δ C₀) := (mem_supp_iff _ e).mpr hXe
    let C := edgeComp ends (slice ends c X (δ C₀)) e
    have hC_compX : C ∈ comps ends (slice ends c X (δ C₀)) := Finset.mem_image.mpr ⟨e, heSh, rfl⟩
    have hC_cdcX : C ∈ cdcOf ends c X := (mem_cdcOf_iff ends c X C).mpr ⟨δ C₀, hC_compX⟩
    have hC_cdcY : C ∈ cdcOf ends c Y := hXY ▸ hC_cdcX
    have hlblX : lbl X C = δ C₀ := hlbl_eq X C (δ C₀) hC_compX
    have hδC : lbl X C + lbl Y C = δ C₀ := hδ_const C C₀ hC_cdcX hC₀
    rw [hlblX] at hδC
    have hlblY : lbl Y C = 0 := by
      have h1 := v4_eq_add_of_add_eq (δ C₀) (lbl Y C) (δ C₀) hδC
      rw [v4_add_self] at h1
      exact h1
    have hC_compY : C ∈ comps ends (slice ends c Y 0) := by
      rw [← hlblY]
      exact hlbl_mem Y C hC_cdcY
    have heS0 : e ∈ slice ends c Y 0 := mem_comps_subset hC_compY (self_mem_edgeComp heSh)
    have hY0 : (Y.1 + shiftVec c 0) e = 1 := (mem_supp_iff _ e).mp heS0
    simpa [shiftVec, shiftVal_zero] using hY0

private theorem h1_proof : OMA.R_arxiv_2303_10615_R1.H1 := by
  intro V E _ _ _ _ ends hV4 hloop hcub hconn _ hc_ex
  obtain ⟨c, hc⟩ := hc_ex
  obtain ⟨hfinK, hker_card⟩ := card_ker_boundary_ge hV4 hloop hcub
  let : Fintype (LinearMap.ker (boundaryMap ends)) := hfinK
  let K := LinearMap.ker (boundaryMap ends)
  let F : K → Multiset (Finset E) := cdcOf ends c
  have hfiber : ∀ M ∈ (Finset.univ : Finset K).image F,
      ((Finset.univ : Finset K).filter (fun Y => F Y = M)).card ≤ 4 := by
    intro M hM
    obtain ⟨X₀, _, rfl⟩ := Finset.mem_image.mp hM
    let shiftK : V4 → K := fun h => ⟨X₀.1 + shiftVec c h, slice_mem_ker hcub hc X₀ h⟩
    have hsub : (Finset.univ : Finset K).filter (fun Y => F Y = F X₀) ⊆
        (Finset.univ : Finset V4).image shiftK := by
      intro Y hY
      have hEq : F X₀ = F Y := (Finset.mem_filter.mp hY).2.symm
      obtain ⟨h, hh⟩ := cdcOf_fiber_exists_shift hV4 hloop hcub hconn hc hEq
      exact Finset.mem_image.mpr ⟨h, Finset.mem_univ h, Subtype.ext hh.symm⟩
    calc ((Finset.univ : Finset K).filter (fun Y => F Y = F X₀)).card
        ≤ ((Finset.univ : Finset V4).image shiftK).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset V4).card := Finset.card_image_le
      _ = 4 := by decide
  have hK_le : Fintype.card K ≤ 4 * ((Finset.univ : Finset K).image F).card := by
    calc Fintype.card K
        = (Finset.univ : Finset K).card := rfl
      _ = ∑ M ∈ (Finset.univ : Finset K).image F,
            ((Finset.univ : Finset K).filter (fun Y => F Y = M)).card := by
              rw [← Finset.card_biUnion]
              · congr 1
                ext Y
                simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image,
                  Finset.mem_filter, true_and, true_iff]
                exact ⟨F Y, ⟨Y, rfl⟩, rfl⟩
              · intro M₁ _ M₂ _ hne
                simp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro Y h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact hne (h1.symm.trans h2)
      _ ≤ ∑ _M ∈ (Finset.univ : Finset K).image F, 4 := Finset.sum_le_sum hfiber
      _ = 4 * ((Finset.univ : Finset K).image F).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have himg_le : ((Finset.univ : Finset K).image F).card ≤ nu ends := by
    unfold nu
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (isCDC_finite ends)
    intro M hM
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hM
    obtain ⟨X, rfl⟩ := hM
    exact cdcOf_isCDC hcub hc X
  have hpow_eq : 2 ^ (Fintype.card V / 2 + 1) = 4 * 2 ^ (Fintype.card V / 2 - 1) := by
    have hexp : Fintype.card V / 2 + 1 = Fintype.card V / 2 - 1 + 2 := by omega
    rw [hexp, pow_add]
    ring
  have hcomb : 4 * 2 ^ (Fintype.card V / 2 - 1) ≤ 4 * nu ends := by
    calc 4 * 2 ^ (Fintype.card V / 2 - 1)
        = 2 ^ (Fintype.card V / 2 + 1) := hpow_eq.symm
      _ ≤ Fintype.card K := hker_card
      _ ≤ 4 * ((Finset.univ : Finset K).image F).card := hK_le
      _ ≤ 4 * nu ends := Nat.mul_le_mul_left 4 himg_le
  omega

end OMA.P_arxiv_2303_10615_R1_H1

theorem OMA.solution : OMA.R_arxiv_2303_10615_R1.H1 :=
  OMA.P_arxiv_2303_10615_R1_H1.h1_proof

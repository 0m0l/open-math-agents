import OMAStatements.S_mo_322351
import Mathlib

-- Problem: mo-322351
-- Upstream: https://mathoverflow.net/questions/322351
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_322351
namespace OMA.Aux_mo_322351

lemma collect {X Y Z : Type} (l : List X) (P : Y → Prop) (R : X → Z → Prop)
    (T : Y → Z → Prop)
    (h : ∀ x ∈ l, ∃ s : List Y, (∀ y ∈ s, P y) ∧
      ∀ z, R x z → ∃ y ∈ s, T y z) :
    ∃ s : List Y, (∀ y ∈ s, P y) ∧ ∀ x ∈ l, ∀ z, R x z → ∃ y ∈ s, T y z := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨s, hs, ha⟩ := h a (by simp)
    obtain ⟨t, ht, hl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨s ++ t, ?_, ?_⟩
    · intro y hy
      exact (List.mem_append.mp hy).elim (hs y) (ht y)
    · intro x hx z hz
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y, hy, e⟩ := ha z hz
        exact ⟨y, List.mem_append.mpr (.inl hy), e⟩
      · obtain ⟨y, hy, e⟩ := hl x hx z hz
        exact ⟨y, List.mem_append.mpr (.inr hy), e⟩

variable {G H : Grp} {A B D : Subgrp G}

def Cover (A B : Subgrp G) :=
  ∃ l : List G.Carrier, ∀ a, A.mem a → ∃ r ∈ l, ∃ b, B.mem b ∧ G.mul r b = a

lemma cancel (r a : G.Carrier) : G.mul r (G.mul (G.inv r) a) = a := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

lemma extractCover (h : FiniteIndex A (subgrpInter A B)) : Cover A B := by
  obtain ⟨l, _, hl⟩ := h
  refine ⟨l, fun a ha => ?_⟩
  obtain ⟨r, hr, hb⟩ := hl a ha
  exact ⟨r, hr, _, hb.2, cancel r a⟩

lemma indexOfCover (h : Cover A B) : FiniteIndex A (subgrpInter A B) := by
  classical
  obtain ⟨l, hl⟩ := h
  let R := fun r a => A.mem a ∧ ∃ b, B.mem b ∧ G.mul r b = a
  let T := fun r a => (subgrpInter A B).mem (G.mul (G.inv r) a)
  suffices hh : ∀ r ∈ l, ∃ s : List G.Carrier, (∀ y ∈ s, A.mem y) ∧
      ∀ a, R r a → ∃ y ∈ s, T y a by
    obtain ⟨s, hs, hc⟩ := collect l A.mem R T hh
    refine ⟨s, hs, fun a ha => ?_⟩
    obtain ⟨r, hr, hb⟩ := hl a ha
    exact hc r hr a ⟨ha, hb⟩
  intro r _
  by_cases e : ∃ a, R r a
  · obtain ⟨x, hx, b, hb, rfl⟩ := e
    refine ⟨[G.mul r b], by simpa, ?_⟩
    rintro _ ⟨ha, c, hc, rfl⟩
    refine ⟨_, List.mem_singleton_self _, A.mul_mem (A.inv_mem hx) ha, ?_⟩
    have eq : G.mul (G.mul r b) (G.mul (G.inv b) c) = G.mul r c := by
      rw [G.mul_assoc, cancel]
    rw [← eq, ← G.mul_assoc, G.inv_mul, G.one_mul]
    exact B.mul_mem (B.inv_mem hb) hc
  · exact ⟨[], by simp, fun a ha => (e ⟨a, ha⟩).elim⟩

lemma both : Commensurable A B ↔ Cover A B ∧ Cover B A := by
  have swap (X Y : Subgrp G) : subgrpInter X Y = subgrpInter Y X := by
    unfold subgrpInter
    congr 1
    funext x
    exact propext and_comm
  constructor
  · rintro ⟨h, k⟩
    rw [swap] at k
    exact ⟨extractCover h, extractCover k⟩
  · rintro ⟨h, k⟩
    exact ⟨indexOfCover h, by rw [swap]; exact indexOfCover k⟩

lemma chain (h : Cover A B) (k : Cover B D) : Cover A D := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  refine ⟨s.flatMap (fun x => t.map (G.mul x)), fun a ha => ?_⟩
  obtain ⟨r, hr, b, hb, rfl⟩ := hs a ha
  obtain ⟨u, hu, d, hd, rfl⟩ := ht b hb
  exact ⟨_, List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨u, hu, rfl⟩⟩,
    d, hd, G.mul_assoc r u d⟩

lemma forward (f : GrpHom G H) (h : Cover A B) :
    Cover (subgrpImage f A) (subgrpImage f B) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.map f.toFun, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr, b, hb, rfl⟩ := hs a ha
  exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, _, ⟨b, hb, rfl⟩, (f.map_mul r b).symm⟩

lemma back (f : GrpHom G H) (hf : IsFiniteSubgrp (kerHom f))
    (h : Cover (subgrpImage f A) (subgrpImage f B)) : Cover A B := by
  obtain ⟨s, hs, hc⟩ := indexOfCover h
  obtain ⟨t, ht⟩ := hf
  let : Nonempty G.Carrier := ⟨G.one⟩
  let g := Function.invFun f.toFun
  apply chain (B := subgrpPreimage f (subgrpImage f B))
  · refine ⟨s.map g, fun a ha => ?_⟩
    obtain ⟨r, hr, hb⟩ := hc _ ⟨a, ha, rfl⟩
    obtain ⟨x, _, hx⟩ := hs r hr
    have e : f.toFun (g r) = r := Function.invFun_eq ⟨x, hx⟩
    refine ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, _, ?_, cancel (g r) a⟩
    change (subgrpImage f B).mem (f.toFun _)
    rw [f.map_mul, f.map_inv, e]
    exact hb.2
  · refine ⟨t, ?_⟩
    rintro a ⟨b, hb, he⟩
    refine ⟨G.mul a (G.inv b), (ht _).mp ?_, b, hb, ?_⟩
    · change f.toFun _ = H.one
      rw [f.map_mul, f.map_inv, he, H.mul_inv]
    · rw [G.mul_assoc, G.inv_mul, G.mul_one]

section
variable {F L Q : TopGrp}

lemma transfer {K : Subgrp F.grp} (hk : IsCompactSubgrp F K)
    (C : (L.grp.Carrier → Prop) → Prop) (R : F.grp.Carrier → L.grp.Carrier → Prop)
    (h : ∀ x, K.mem x → ∃ U, F.isOpen U ∧ U x ∧
      ∃ V, C V ∧ ∀ z, U z → ∀ y, R z y → V y) :
    ∃ s : List (L.grp.Carrier → Prop), (∀ V ∈ s, C V) ∧
      ∀ x, K.mem x → ∀ y, R x y → ∃ V ∈ s, V y := by
  let D := fun U => F.isOpen U ∧ ∃ V, C V ∧ ∀ z, U z → ∀ y, R z y → V y
  obtain ⟨l, hl, hc⟩ := hk D (fun _ hu => hu.1) (by
    intro x hx
    obtain ⟨U, hu, ux, hv⟩ := h x hx
    exact ⟨U, ⟨hu, hv⟩, ux⟩)
  obtain ⟨s, hs, hd⟩ := collect l C
    (fun U y => ∃ x, U x ∧ R x y) (fun V y => V y) (by
      intro U hu
      obtain ⟨V, hv, e⟩ := (hl U hu).2
      refine ⟨[V], by simpa, ?_⟩
      rintro y ⟨x, ux, r⟩
      exact ⟨V, by simp, e x ux y r⟩)
  refine ⟨s, hs, fun x hx y r => ?_⟩
  obtain ⟨U, hu, ux⟩ := hc x hx
  exact hd U hu y ⟨x, ux, r⟩

lemma composite (f : ContGrpHom F L) (g : ContGrpHom L Q)
    (sur : Function.Surjective f.hom.toFun) (hk : IsCompactSubgrp F (kerHom f.hom))
    (hg : IsFiniteSubgrp (kerHom g.hom)) :
    IsCompactSubgrp F (kerHom (compContHom g f).hom) := by
  obtain ⟨l, hl⟩ := hg
  intro C op cov
  obtain ⟨s, hs, e⟩ := collect l C (fun r y => f.hom.toFun y = r) (fun V y => V y) (by
    intro r hr
    obtain ⟨a, rfl⟩ := sur r
    obtain ⟨t, ht, et⟩ := transfer (L := F) hk C (fun x y => F.grp.mul a x = y) (by
      intro x hx
      change f.hom.toFun x = L.grp.one at hx
      obtain ⟨V, hv, ev⟩ := cov (F.grp.mul a x) (by
        change g.hom.toFun (f.hom.toFun _) = Q.grp.one
        rw [f.hom.map_mul, hx, L.grp.mul_one]
        exact (hl _).mpr hr)
      exact ⟨_, F.isOpen_leftMul a V (op V hv), ev, V, hv, fun _ hz _ eq => eq ▸ hz⟩)
    refine ⟨t, ht, fun y hy => et (F.grp.mul (F.grp.inv a) y) ?_ y (cancel a y)⟩
    change f.hom.toFun _ = L.grp.one
    rw [f.hom.map_mul, f.hom.map_inv, hy, L.grp.inv_mul])
  exact ⟨s, hs, fun y hy => e _ ((hl _).mp hy) y rfl⟩

lemma fiber (f : ContGrpHom F Q) (g : ContGrpHom L Q)
    (hk : IsCompactSubgrp F (kerHom f.hom)) (hg : IsFiniteSubgrp (kerHom g.hom)) :
    IsFiniteSubgrp (kerHom (fiberProdProj1 f g).hom) ∧
    IsCompactSubgrp (fiberProdTopGrp f g) (kerHom (fiberProdProj2 f g).hom) ∧
    (Function.Surjective f.hom.toFun → Function.Surjective (fiberProdProj2 f g).hom.toFun) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hg
    let j : {y // y ∈ l} → FiberElem f.hom g.hom :=
      fun y => ⟨F.grp.one, y.val, f.hom.map_one.trans ((hl _).mpr y.property).symm⟩
    refine ⟨l.attach.map j, ?_⟩
    rintro ⟨x, y, he⟩
    constructor
    · intro hx
      change x = F.grp.one at hx
      subst x
      have hy : y ∈ l := (hl _).mp (he.symm.trans f.hom.map_one)
      exact List.mem_map.mpr ⟨⟨y, hy⟩, by simp, rfl⟩
    · intro h
      obtain ⟨z, _, hz⟩ := List.mem_map.mp h
      exact congrArg FiberElem.fst hz.symm
  · intro C op cov
    let R := fun x (y : FiberElem f.hom g.hom) => y.fst = x ∧ y.snd = L.grp.one
    obtain ⟨s, hs, e⟩ := transfer (L := fiberProdTopGrp f g) hk C R (by
      intro x hx
      let p : FiberElem f.hom g.hom := ⟨x, L.grp.one, Eq.trans hx g.hom.map_one.symm⟩
      obtain ⟨W, hw, ew⟩ := cov p rfl
      obtain ⟨U, V, hu, _, ux, vy, sub⟩ := op W hw p ew
      refine ⟨U, hu, ux, W, hw, ?_⟩
      intro z hz y hy
      exact sub y (hy.1.symm ▸ hz) (hy.2.symm ▸ (show V L.grp.one from vy)))
    refine ⟨s, hs, ?_⟩
    rintro ⟨x, y, he⟩ hy
    change y = L.grp.one at hy
    subst y
    exact e x (he.trans g.hom.map_one) _ ⟨rfl, rfl⟩
  · intro sur y
    obtain ⟨x, hx⟩ := sur (g.hom.toFun y)
    exact ⟨⟨x, y, hx⟩, rfl⟩
end

lemma same (h : ∀ x, A.mem x ↔ B.mem x) : A = B := by
  cases A
  cases B
  congr 1
  exact funext fun x => propext (h x)

lemma preserve (f : GrpHom G H) (h : Commensurable A B) :
    Commensurable (subgrpImage f A) (subgrpImage f B) :=
  both.mpr ⟨forward f (both.mp h).1, forward f (both.mp h).2⟩

lemma reflectComm (f : GrpHom G H) (hf : IsFiniteSubgrp (kerHom f))
    (h : Commensurable (subgrpImage f A) (subgrpImage f B)) : Commensurable A B :=
  both.mpr ⟨back f hf (both.mp h).1, back f hf (both.mp h).2⟩

lemma arithmetic (C : QModel → Prop) (L Q : TopGrp) (g : ContGrpHom L Q)
    (Γ : Subgrp L.grp) (cl : ClosedUnderFiniteFiberLifts C)
    (sur : Function.Surjective g.hom.toFun) (fin : IsFiniteSubgrp (kerHom g.hom)) :
    IsArithmeticDef1 C L Γ ↔ IsArithmeticDef2 C g Γ := by
  constructor
  · rintro ⟨M, f, hm, hf, hk, hc⟩
    refine ⟨M, compContHom g f, hm, sur.comp hf, composite f g hf hk fin, ?_⟩
    have eq : subgrpImage (compContHom g f).hom M.arith =
        subgrpImage g.hom (subgrpImage f.hom M.arith) := by
      apply same
      intro y
      constructor
      · rintro ⟨x, hx, e⟩
        exact ⟨_, ⟨x, hx, rfl⟩, e⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
        exact ⟨x, hx, e⟩
    rw [eq]
    exact preserve g.hom hc
  · rintro ⟨M, f, hm, hf, hk, hc⟩
    obtain ⟨_, hcompact, hsur⟩ := fiber f g hk fin
    let N : QModel := ⟨fiberProdTopGrp f g, subgrpPreimage (fiberProdProj1 f g).hom M.arith⟩
    refine ⟨N, fiberProdProj2 f g, cl M L Q f g hm hf sur fin, hsur hf, hcompact, ?_⟩
    apply reflectComm g.hom fin
    have eq : subgrpImage g.hom (subgrpImage (fiberProdProj2 f g).hom N.arith) =
        subgrpImage f.hom M.arith := by
      apply same
      intro y
      constructor
      · rintro ⟨_, ⟨⟨x, z, he⟩, hx, rfl⟩, e⟩
        exact ⟨x, hx, he.trans e⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz⟩ := sur (f.hom.toFun x)
        exact ⟨z, ⟨⟨x, z, hz.symm⟩, hx, rfl⟩, hz⟩
    rw [eq]
    exact hc

lemma missing (l : List (intProdGrp G).Carrier) :
    ∃ n : ℤ, ∀ x ∈ l, (x : ℤ × G.Carrier).1 ≠ n := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (l.map (fun x => x.1)).toFinset
  exact ⟨n, fun x hx e => hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, e⟩))⟩

end OMA.Aux_mo_322351

open OMA.Aux_mo_322351

theorem OMA.solution : type_of% @OMA.S_mo_322351.main := by
  refine ⟨?_, ?_, fun _ _ _ => composite, fun _ _ _ => fiber, arithmetic, ?_⟩
  · intro G
    refine ⟨?_, ?_, ?_⟩
    · intro A
      have h : Cover A A :=
        ⟨[G.one], fun a ha => ⟨G.one, by simp, a, ha, G.one_mul a⟩⟩
      exact both.mpr ⟨h, h⟩
    · intro A B h
      exact both.mpr (both.mp h).symm
    · intro A B D h k
      obtain ⟨ab, ba⟩ := both.mp h
      obtain ⟨bd, db⟩ := both.mp k
      exact both.mpr ⟨chain ab bd, chain db ba⟩
  · intro G H f A B
    exact ⟨preserve f, fun hf => ⟨preserve f, reflectComm f hf⟩⟩
  · intro G A
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨l, hl⟩
      obtain ⟨n, hn⟩ := missing (G := G) l
      exact hn (n, G.one) ((hl _).mp rfl) rfl
    · apply same
      intro y
      constructor
      · rintro ⟨⟨_, z⟩, hz, e⟩
        exact ⟨(0, z), ⟨rfl, hz⟩, e⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨x, hx.2, e⟩
    · intro h
      obtain ⟨l, hl⟩ := (both.mp h).1
      obtain ⟨n, hn⟩ := missing (G := G) l
      obtain ⟨⟨m, x⟩, hm, ⟨k, y⟩, hk, e⟩ := hl (n, G.one) A.one_mem
      have eq : m + k = n := congrArg Prod.fst e
      have zero : k = 0 := hk.1
      exact hn (m, x) hm (by change m = n; omega)

import OMAStatements.S_mo_322351
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_322351

instance grpInst (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

theorem mulE (G : Grp) (a b : G.Carrier) : G.mul a b = a * b := rfl
theorem invE (G : Grp) (a : G.Carrier) : G.inv a = a⁻¹ := rfl
theorem oneE (G : Grp) : G.one = (1 : G.Carrier) := rfl

theorem hom_mul {G H : Grp} (φ : GrpHom G H) (a b : G.Carrier) :
    φ.toFun (a * b) = φ.toFun a * φ.toFun b := φ.map_mul a b
theorem hom_inv {G H : Grp} (φ : GrpHom G H) (a : G.Carrier) :
    φ.toFun a⁻¹ = (φ.toFun a)⁻¹ := φ.map_inv a
theorem hom_one {G H : Grp} (φ : GrpHom G H) : φ.toFun 1 = 1 := φ.map_one

theorem list_choose {α β : Type} (L : List α) (P : α → β → Prop) :
    ∃ L' : List β, (∀ y ∈ L', ∃ x ∈ L, P x y) ∧ (∀ x ∈ L, (∃ y, P x y) → ∃ y ∈ L', P x y) := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨L', h1, h2⟩ := ih
    by_cases h : ∃ y, P a y
    · obtain ⟨y0, hy0⟩ := h
      refine ⟨y0 :: L', ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, hy0⟩
        · obtain ⟨x, hx, hP⟩ := h1 y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hP⟩
      · intro x hx hex
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y0, List.mem_cons_self, hy0⟩
        · obtain ⟨y, hy, hP⟩ := h2 x hx hex
          exact ⟨y, List.mem_cons_of_mem _ hy, hP⟩
    · refine ⟨L', ?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, hP⟩ := h1 y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hP⟩
      · intro x hx hex
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hex h
        · exact h2 x hx hex

theorem subgrp_ext {G : Grp} (A B : Subgrp G) (h : ∀ x, A.mem x ↔ B.mem x) : A = B := by
  cases A; cases B
  simp only [Subgrp.mk.injEq]
  funext x
  exact propext (h x)

section fi

variable {G : Grp}

theorem mem_mul (A : Subgrp G) {a b : G.Carrier} (ha : A.mem a) (hb : A.mem b) : A.mem (a * b) :=
  A.mul_mem ha hb
theorem mem_inv (A : Subgrp G) {a : G.Carrier} (ha : A.mem a) : A.mem a⁻¹ := A.inv_mem ha
theorem mem_one (A : Subgrp G) : A.mem 1 := A.one_mem

theorem fi_def (A B : Subgrp G) : FiniteIndex A B ↔ ∃ reps : List G.Carrier,
    (∀ r, r ∈ reps → A.mem r) ∧ (∀ a, A.mem a → ∃ r, r ∈ reps ∧ B.mem (r⁻¹ * a)) := Iff.rfl

theorem fi_congr {A A' B B' : Subgrp G} (hA : ∀ x, A.mem x ↔ A'.mem x)
    (hB : ∀ x, B.mem x → B'.mem x) (h : FiniteIndex A B) : FiniteIndex A' B' := by
  rw [fi_def] at h ⊢
  obtain ⟨R, h1, h2⟩ := h
  refine ⟨R, fun r hr => (hA r).mp (h1 r hr), fun a ha => ?_⟩
  obtain ⟨r, hr, hb⟩ := h2 a ((hA a).mpr ha)
  exact ⟨r, hr, hB _ hb⟩

theorem fi_swap {X A B : Subgrp G} (h : FiniteIndex X (subgrpInter A B)) :
    FiniteIndex X (subgrpInter B A) :=
  fi_congr (B := subgrpInter A B) (fun _ => Iff.rfl) (fun _ h => ⟨h.2, h.1⟩) h

theorem fi_trans {A B C : Subgrp G} (hBA : ∀ x, B.mem x → A.mem x)
    (h1 : FiniteIndex A B) (h2 : FiniteIndex B C) : FiniteIndex A C := by
  rw [fi_def] at h1 h2 ⊢
  obtain ⟨R, hR1, hR2⟩ := h1
  obtain ⟨S, hS1, hS2⟩ := h2
  refine ⟨R.flatMap (fun r => S.map (fun s => r * s)), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨r, hr, s, hs, rfl⟩ := hx
    exact mem_mul A (hR1 r hr) (hBA s (hS1 s hs))
  · intro a ha
    obtain ⟨r, hr, hb⟩ := hR2 a ha
    obtain ⟨s, hs, hc⟩ := hS2 _ hb
    refine ⟨r * s, ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, s, hs, rfl⟩
    · rw [mul_inv_rev, mul_assoc]; exact hc

theorem fi_inter (A B C : Subgrp G) (h : FiniteIndex B C) :
    FiniteIndex (subgrpInter A B) (subgrpInter A C) := by
  rw [fi_def] at h ⊢
  obtain ⟨S, hS1, hS2⟩ := h
  obtain ⟨L, hL1, hL2⟩ := list_choose S (fun s x => A.mem x ∧ B.mem x ∧ C.mem (s⁻¹ * x))
  refine ⟨L, ?_, ?_⟩
  · intro y hy
    obtain ⟨s, -, h1, h2, -⟩ := hL1 y hy
    exact ⟨h1, h2⟩
  · intro x hx
    obtain ⟨s, hs, hc⟩ := hS2 x hx.2
    obtain ⟨y, hy, hyA, -, hyC⟩ := hL2 s hs ⟨x, hx.1, hx.2, hc⟩
    refine ⟨y, hy, mem_mul A (mem_inv A hyA) hx.1, ?_⟩
    have := mem_mul C (mem_inv C hyC) hc
    simpa [mul_assoc] using this

theorem comm_refl (A : Subgrp G) : Commensurable A A := by
  have : FiniteIndex A (subgrpInter A A) := by
    rw [fi_def]
    refine ⟨[1], ?_, ?_⟩
    · intro r hr
      rw [List.mem_singleton.mp hr]; exact mem_one A
    · intro a ha
      exact ⟨1, List.mem_singleton_self _, by simp only [inv_one, one_mul]; exact ⟨ha, ha⟩⟩
  exact ⟨this, this⟩

theorem comm_symm (A B : Subgrp G) (h : Commensurable A B) : Commensurable B A :=
  ⟨fi_swap h.2, fi_swap h.1⟩

theorem comm_trans (A B C : Subgrp G) (h1 : Commensurable A B) (h2 : Commensurable B C) :
    Commensurable A C := by
  constructor
  · have k1 := fi_inter A B (subgrpInter B C) h2.1
    have k2 := fi_trans (B := subgrpInter A B) (fun _ h => h.1) h1.1 k1
    exact fi_congr (B := subgrpInter A (subgrpInter B C)) (B' := subgrpInter A C)
      (fun _ => Iff.rfl) (fun x (h : (subgrpInter A (subgrpInter B C)).mem x) => ⟨h.1, h.2.2⟩) k2
  · have k0 : FiniteIndex C (subgrpInter C B) :=
      fi_swap h2.2
    have k1 := fi_inter C B (subgrpInter A B) h1.2
    have k2 := fi_trans (B := subgrpInter C B) (fun _ h => h.1) k0 k1
    exact fi_congr (B := subgrpInter C (subgrpInter A B)) (B' := subgrpInter A C)
      (fun _ => Iff.rfl) (fun x (h : (subgrpInter C (subgrpInter A B)).mem x) => ⟨h.2.1, h.1⟩) k2

end fi

section img

variable {G Q : Grp} (π : GrpHom G Q)

theorem fi_img (A B : Subgrp G) (h : FiniteIndex A (subgrpInter A B)) :
    FiniteIndex (subgrpImage π A) (subgrpInter (subgrpImage π A) (subgrpImage π B)) := by
  rw [fi_def] at h ⊢
  obtain ⟨R, h1, h2⟩ := h
  refine ⟨R.map π.toFun, ?_, ?_⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨x, h1 x hx, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr, hab⟩ := h2 a ha
    refine ⟨π.toFun r, List.mem_map_of_mem hr, ?_, ?_⟩
    · exact ⟨r⁻¹ * a, hab.1, by rw [hom_mul, hom_inv]⟩
    · exact ⟨r⁻¹ * a, hab.2, by rw [hom_mul, hom_inv]⟩

theorem comm_img (A B : Subgrp G) (h : Commensurable A B) :
    Commensurable (subgrpImage π A) (subgrpImage π B) := by
  refine ⟨fi_img π A B h.1, ?_⟩
  exact fi_swap (fi_img π B A (fi_swap h.2))

theorem fi_reflect (hK : IsFiniteSubgrp (kerHom π)) (A B : Subgrp G)
    (h : FiniteIndex (subgrpImage π A) (subgrpInter (subgrpImage π A) (subgrpImage π B))) :
    FiniteIndex A (subgrpInter A B) := by
  obtain ⟨K, hK⟩ := hK
  rw [fi_def] at h ⊢
  obtain ⟨R, h1, h2⟩ := h
  obtain ⟨U, hU1, hU2⟩ := list_choose R (fun r u => A.mem u ∧ π.toFun u = r)
  obtain ⟨W, hW1, hW2⟩ := list_choose (U.flatMap (fun u => K.map (fun k => (u, k))))
    (fun p w => A.mem w ∧ B.mem (p.2⁻¹ * (p.1⁻¹ * w)))
  refine ⟨W, ?_, ?_⟩
  · intro w hw
    obtain ⟨_, _, hw, _⟩ := hW1 w hw
    exact hw
  · intro a ha
    obtain ⟨r, hr, -, ⟨b, hb, hbr⟩⟩ := h2 _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu, huA, hur⟩ := hU2 r hr (h1 r hr)
    have hk : (kerHom π).mem (u⁻¹ * a * b⁻¹) := by
      show π.toFun (u⁻¹ * a * b⁻¹) = 1
      rw [hom_mul, hom_mul, hom_inv, hom_inv, hur, hbr]
      group
    have hkK := (hK _).mp hk
    have hpair : (u, u⁻¹ * a * b⁻¹) ∈ U.flatMap (fun u => K.map (fun k => (u, k))) := by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, _, hkK, rfl⟩
    have hPa : A.mem a ∧ B.mem ((u⁻¹ * a * b⁻¹)⁻¹ * (u⁻¹ * a)) := by
      refine ⟨ha, ?_⟩
      have : (u⁻¹ * a * b⁻¹)⁻¹ * (u⁻¹ * a) = b := by group
      rw [this]; exact hb
    obtain ⟨w, hw, hwA, hwB⟩ := hW2 _ hpair ⟨a, hPa⟩
    refine ⟨w, hw, mem_mul A (mem_inv A hwA) ha, ?_⟩
    have := mem_mul B (mem_inv B hwB) hPa.2
    have e : (((u, u⁻¹ * a * b⁻¹) : G.Carrier × G.Carrier).2⁻¹ *
        (((u, u⁻¹ * a * b⁻¹) : G.Carrier × G.Carrier).1⁻¹ * w))⁻¹ *
        ((u⁻¹ * a * b⁻¹)⁻¹ * (u⁻¹ * a)) = w⁻¹ * a := by
      simp only
      group
    rw [e] at this
    exact this

theorem comm_reflect (hK : IsFiniteSubgrp (kerHom π)) (A B : Subgrp G)
    (h : Commensurable (subgrpImage π A) (subgrpImage π B)) : Commensurable A B := by
  refine ⟨fi_reflect π hK A B h.1, ?_⟩
  exact fi_swap (fi_reflect π hK B A (fi_swap h.2))

end img

/-! ## Compactness -/

/-- compact subsets -/
def CptSet (G : TopGrp) (S : G.grp.Carrier → Prop) : Prop :=
  ∀ (C : (G.grp.Carrier → Prop) → Prop),
    (∀ U, C U → G.isOpen U) →
    (∀ x, S x → ∃ U, C U ∧ U x) →
    ∃ sub : List (G.grp.Carrier → Prop),
      (∀ U, U ∈ sub → C U) ∧
      (∀ x, S x → ∃ U, U ∈ sub ∧ U x)

theorem cpt_congr {G : TopGrp} {S T : G.grp.Carrier → Prop} (h : ∀ x, S x ↔ T x)
    (hS : CptSet G S) : CptSet G T := by
  intro C hC hcov
  obtain ⟨sub, h1, h2⟩ := hS C hC (fun x hx => hcov x ((h x).mp hx))
  exact ⟨sub, h1, fun x hx => h2 x ((h x).mpr hx)⟩

theorem cpt_translate {G : TopGrp} {S : G.grp.Carrier → Prop} (f : G.grp.Carrier)
    (hS : CptSet G S) : CptSet G (fun x => ∃ y, S y ∧ x = f * y) := by
  intro C hC hcov
  obtain ⟨sub, h1, h2⟩ := hS (fun V => ∃ U, C U ∧ V = fun x => U (f * x))
    (by
      rintro V ⟨U, hU, rfl⟩
      exact G.isOpen_leftMul f U (hC U hU))
    (by
      intro y hy
      obtain ⟨U, hU, hUx⟩ := hcov (f * y) ⟨y, hy, rfl⟩
      exact ⟨_, ⟨U, hU, rfl⟩, hUx⟩)
  obtain ⟨L, hL1, hL2⟩ := list_choose sub (fun V U => C U ∧ V = fun x => U (f * x))
  refine ⟨L, ?_, ?_⟩
  · intro U hU
    obtain ⟨_, _, hCU, _⟩ := hL1 U hU
    exact hCU
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨V, hV, hVy⟩ := h2 y hy
    obtain ⟨U, hU, hCU, rfl⟩ := hL2 V hV (h1 V hV)
    exact ⟨U, hU, hVy⟩

theorem cpt_union {G : TopGrp} {α : Type} (T : α → G.grp.Carrier → Prop) (Fs : List α)
    (h : ∀ f ∈ Fs, CptSet G (T f)) : CptSet G (fun x => ∃ f ∈ Fs, T f x) := by
  induction Fs with
  | nil =>
    intro C _ _
    exact ⟨[], by simp, by simp⟩
  | cons a Fs ih =>
    intro C hC hcov
    obtain ⟨s1, h11, h12⟩ := h a List.mem_cons_self C hC
      (fun x hx => hcov x ⟨a, List.mem_cons_self, hx⟩)
    obtain ⟨s2, h21, h22⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) C hC
      (by
        rintro x ⟨f, hf, hx⟩
        exact hcov x ⟨f, List.mem_cons_of_mem _ hf, hx⟩)
    refine ⟨s1 ++ s2, ?_, ?_⟩
    · intro U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact h11 U hU
      · exact h21 U hU
    · rintro x ⟨f, hf, hx⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · obtain ⟨U, hU, hUx⟩ := h12 x hx
        exact ⟨U, List.mem_append_left _ hU, hUx⟩
      · obtain ⟨U, hU, hUx⟩ := h22 x ⟨f, hf, hx⟩
        exact ⟨U, List.mem_append_right _ hU, hUx⟩

theorem part3 (F G Q : TopGrp) (τ : ContGrpHom F G) (α : ContGrpHom G Q)
    (hsurj : Function.Surjective τ.hom.toFun)
    (hcpt : IsCompactSubgrp F (kerHom τ.hom))
    (hfin : IsFiniteSubgrp (kerHom α.hom)) :
    IsCompactSubgrp F (kerHom (compContHom α τ).hom) := by
  obtain ⟨K, hK⟩ := hfin
  obtain ⟨Fs, hF1, hF2⟩ := list_choose K (fun k f => τ.hom.toFun f = k)
  have hc : CptSet F (fun x => ∃ f ∈ Fs, (fun f x => ∃ y, (kerHom τ.hom).mem y ∧ x = f * y) f x) :=
    cpt_union _ Fs (fun f _ => cpt_translate f hcpt)
  apply cpt_congr _ hc
  intro x
  show (∃ f ∈ Fs, ∃ y, τ.hom.toFun y = 1 ∧ x = f * y) ↔ α.hom.toFun (τ.hom.toFun x) = 1
  constructor
  · rintro ⟨f, hf, y, hy, rfl⟩
    obtain ⟨k, hk, hfk⟩ := hF1 f hf
    rw [hom_mul, hy, mul_one, hfk]
    exact (hK k).mpr hk
  · intro hx
    have hk := (hK _).mp hx
    obtain ⟨f0, hf0⟩ := hsurj (τ.hom.toFun x)
    obtain ⟨f, hf, hfx⟩ := hF2 _ hk ⟨f0, hf0⟩
    refine ⟨f, hf, f⁻¹ * x, ?_, by group⟩
    rw [hom_mul, hom_inv, hfx, inv_mul_cancel]

theorem fib_ext {F G Q : Grp} {ψ : GrpHom F Q} {α : GrpHom G Q} (x y : FiberElem ψ α)
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem part4 (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q)
    (hcpt : IsCompactSubgrp F (kerHom ψ.hom))
    (hfin : IsFiniteSubgrp (kerHom α.hom)) :
    IsFiniteSubgrp (kerHom (fiberProdProj1 ψ α).hom) ∧
      IsCompactSubgrp (fiberProdTopGrp ψ α) (kerHom (fiberProdProj2 ψ α).hom) ∧
      (Function.Surjective ψ.hom.toFun → Function.Surjective (fiberProdProj2 ψ α).hom.toFun) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := hfin
    obtain ⟨L, hL1, hL2⟩ := list_choose K
      (fun g (x : FiberElem ψ.hom α.hom) => x.fst = (1 : F.grp.Carrier) ∧ x.snd = g)
    refine ⟨L, ?_⟩
    intro x
    show x.fst = F.grp.one ↔ x ∈ L
    constructor
    · intro hx
      have hxK : x.snd ∈ K := by
        apply (hK _).mp
        show α.hom.toFun x.snd = 1
        rw [← x.compat, hx]
        exact ψ.hom.map_one
      obtain ⟨y, hy, hy1, hy2⟩ := hL2 _ hxK ⟨x, hx, rfl⟩
      have : y = x := fib_ext _ _ (by rw [hy1, hx]; rfl) hy2
      rw [← this]; exact hy
    · intro hx
      obtain ⟨g, _, h1, _⟩ := hL1 x hx
      exact h1
  · intro C hC hcov
    let CF : (F.grp.Carrier → Prop) → Prop := fun U => F.isOpen U ∧ ∃ W V, C W ∧ G.isOpen V ∧
      V G.grp.one ∧ ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → W y
    obtain ⟨subF, hs1, hs2⟩ := hcpt CF (fun U hU => hU.1) (by
      intro f hf
      have hcompat : ψ.hom.toFun f = α.hom.toFun G.grp.one := by
        rw [α.hom.map_one]; exact hf
      let x : FiberElem ψ.hom α.hom := ⟨f, G.grp.one, hcompat⟩
      obtain ⟨W, hCW, hWx⟩ := hcov x rfl
      obtain ⟨U, V, hU, hV, hUf, hV1, hsub⟩ := hC W hCW x hWx
      exact ⟨U, ⟨hU, W, V, hCW, hV, hV1, hsub⟩, hUf⟩)
    obtain ⟨subW, hw1, hw2⟩ := list_choose subF (fun U W => C W ∧
      ∃ V : G.grp.Carrier → Prop, V G.grp.one ∧
      ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → W y)
    refine ⟨subW, ?_, ?_⟩
    · intro W hW
      obtain ⟨_, _, hCW, _⟩ := hw1 W hW
      exact hCW
    · intro x hx
      have hx' : x.snd = G.grp.one := hx
      have hfx : (kerHom ψ.hom).mem x.fst := by
        show ψ.hom.toFun x.fst = Q.grp.one
        rw [x.compat, hx']; exact α.hom.map_one
      obtain ⟨U, hU, hUx⟩ := hs2 x.fst hfx
      obtain ⟨_, W, V, hCW, _, hV1, hsub⟩ := hs1 U hU
      obtain ⟨W', hW', _, V', hV'1, hsub'⟩ := hw2 U hU ⟨W, hCW, V, hV1, hsub⟩
      refine ⟨W', hW', hsub' x hUx ?_⟩
      rw [hx']; exact hV'1
  · intro hψ g
    obtain ⟨f, hf⟩ := hψ (α.hom.toFun g)
    exact ⟨⟨f, g, hf⟩, rfl⟩

theorem part5 (C : QModel → Prop) (G Q : TopGrp) (α : ContGrpHom G Q) (Γ : Subgrp G.grp)
    (hC : ClosedUnderFiniteFiberLifts C)
    (hαs : Function.Surjective α.hom.toFun)
    (hαf : IsFiniteSubgrp (kerHom α.hom)) :
    IsArithmeticDef1 C G Γ ↔ IsArithmeticDef2 C α Γ := by
  constructor
  · rintro ⟨M, τ, hCM, hτs, hτc, hcomm⟩
    refine ⟨M, compContHom α τ, hCM, ?_, part3 _ _ _ τ α hτs hτc hαf, ?_⟩
    · intro q
      obtain ⟨g, rfl⟩ := hαs q
      obtain ⟨m, rfl⟩ := hτs g
      exact ⟨m, rfl⟩
    · have := comm_img α.hom _ _ hcomm
      have e : subgrpImage α.hom (subgrpImage τ.hom M.arith) =
          subgrpImage (compContHom α τ).hom M.arith := by
        apply subgrp_ext
        intro y
        constructor
        · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
          exact ⟨m, hm, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      rw [e] at this
      exact this
  · rintro ⟨M, τ, hCM, hτs, hτc, hcomm⟩
    have h4 := part4 _ _ _ τ α hτc hαf
    refine ⟨⟨fiberProdTopGrp τ α, subgrpPreimage (fiberProdProj1 τ α).hom M.arith⟩,
      fiberProdProj2 τ α, hC M G Q τ α hCM hτs hαs hαf, h4.2.2 hτs, h4.2.1, ?_⟩
    apply comm_reflect α.hom hαf
    have e : subgrpImage α.hom (subgrpImage (fiberProdProj2 τ α).hom
        (subgrpPreimage (fiberProdProj1 τ α).hom M.arith)) = subgrpImage τ.hom M.arith := by
      apply subgrp_ext
      intro y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x.fst, hx, x.compat⟩
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨g, hg⟩ := hαs (τ.hom.toFun m)
        exact ⟨g, ⟨⟨m, g, hg.symm⟩, hm, rfl⟩, hg⟩
    rw [e]
    exact hcomm

theorem part6 (G0 : Grp) (Γ0 : Subgrp G0) :
    ¬ IsFiniteSubgrp (kerHom (intProdProj G0)) ∧
      subgrpImage (intProdProj G0) (fullLiftSubgrp Γ0) =
        subgrpImage (intProdProj G0) (zeroLiftSubgrp Γ0) ∧
      ¬ Commensurable (fullLiftSubgrp Γ0) (zeroLiftSubgrp Γ0) := by
  have noList : ∀ L : List ℤ, ¬ ∀ n : ℤ, n ∈ L := by
    intro L hL
    have hfin : Set.Finite {x : ℤ | x ∈ L} := L.finite_toSet
    have : (Set.univ : Set ℤ) ⊆ {x : ℤ | x ∈ L} := fun x _ => hL x
    exact Set.infinite_univ (hfin.subset this)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    apply noList (L.map Prod.fst)
    intro n
    have : (n, G0.one) ∈ L := (hL (n, G0.one)).mp rfl
    exact List.mem_map.mpr ⟨_, this, rfl⟩
  · apply subgrp_ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(0, x.2), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.2, rfl⟩
  · rintro ⟨⟨R, -, hR⟩, -⟩
    apply noList (R.map Prod.fst)
    intro n
    obtain ⟨r, hr, hmem⟩ := hR (n, G0.one) Γ0.one_mem
    have h1 : -r.1 + n = 0 := hmem.2.1
    refine List.mem_map.mpr ⟨r, hr, ?_⟩
    omega

end OMA.S_mo_322351

theorem OMA.solution : type_of% @OMA.S_mo_322351.main :=
  ⟨fun _ => ⟨OMA.S_mo_322351.comm_refl, OMA.S_mo_322351.comm_symm,
      OMA.S_mo_322351.comm_trans⟩,
    fun _ _ π A B => ⟨OMA.S_mo_322351.comm_img π A B,
      fun hK => ⟨OMA.S_mo_322351.comm_img π A B, OMA.S_mo_322351.comm_reflect π hK A B⟩⟩,
    OMA.S_mo_322351.part3, OMA.S_mo_322351.part4, OMA.S_mo_322351.part5,
    OMA.S_mo_322351.part6⟩

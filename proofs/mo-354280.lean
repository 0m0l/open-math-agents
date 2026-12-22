import OMAStatements.S_mo_354280
import Mathlib

-- Problem: mo-354280
-- Upstream: https://mathoverflow.net/questions/354280
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_354280
open OMA.S_mo_354280

lemma finiteLevi (J : Fin 2 → Bool) :
    IsFiniteTypeSubset affineSl2Datum J ↔ ¬ (J 0 = true ∧ J 1 = true) := by
  constructor
  · intro h p
    have q := h (fun _ => 1) (by intro i; fin_cases i <;> simp [p.1, p.2])
      ⟨0, by decide⟩
    exact (by decide : ¬ 0 < rank2QuadForm affineSl2Datum (fun _ => 1)) q
  · rintro h v hv ⟨i, hi⟩
    have ne : v 0 ≠ v 1 := by
      intro eq
      have z : v 0 = 0 := by
        by_cases a : J 0 = true
        · exact eq.trans (hv 1 (by cases b : J 1 <;> simp_all))
        · exact hv 0 (by simpa using a)
      fin_cases i <;> simp_all
    change 0 < v 0 * 1 * 2 * v 0 + v 0 * 1 * (-2) * v 1 +
      v 1 * 1 * (-2) * v 0 + v 1 * 1 * 2 * v 1
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

lemma exactSteps {A : Type} (op : A → Option A) (d : A → Int)
    (pos : ∀ b, 0 ≤ d b) (stop : ∀ b, op b = none ↔ d b = 0)
    (dec : ∀ b c, op b = some c → d c = d b - 1) (b : A) :
    (iterOp op (d b).toNat b).isSome = true ∧
    iterOp op ((d b).toNat + 1) b = none := by
  generalize he : (d b).toNat = k
  induction k generalizing b with
  | zero =>
    have h := (stop b).2 (by have := pos b; omega)
    simp [iterOp, h]
  | succ k ih =>
    cases h : op b with
    | none => have := (stop b).1 h; omega
    | some c =>
      have := dec b c h
      simpa only [iterOp, h] using ih c (by omega)

variable (B : AbstractCrystal affineSl2Datum) (i : Fin 2)

lemma normalSemi (hn : IsKashiwaraNormal B) : IsSeminormalCrystal B := by
  intro j b
  obtain ⟨C, l, t, _, _, _, E, F, ep, ph⟩ :=
    hn (fun a => decide (a = j)) ((finiteLevi _).2 (by fin_cases j <;> decide)) j (by simp)
  have pe : ∀ x, 0 ≤ B.eps j x := by intro x; rw [ep]; exact Int.natCast_nonneg _
  have pf : ∀ x, 0 ≤ B.phi j x := by intro x; rw [ph]; exact Int.natCast_nonneg _
  refine ⟨pe b, pf b, ?_⟩
  have se : ∀ x, B.e j x = none ↔ B.eps j x = 0 := by
    intro x
    rw [← Option.map_eq_none_iff (f := t), ← E, ep]
    obtain ⟨c, k, hk⟩ := t x
    cases k <;> simp [sl2DirectSumE]; omega
  have sf : ∀ x, B.f j x = none ↔ B.phi j x = 0 := by
    intro x
    rw [← Option.map_eq_none_iff (f := t), ← F, ph]
    obtain ⟨c, k, hk⟩ := t x
    simp [sl2DirectSumF]; omega
  exact ⟨(exactSteps _ _ pe se (B.e_eps j) b).1,
    (exactSteps _ _ pe se (B.e_eps j) b).2, exactSteps _ _ pf sf (B.f_phi j) b⟩


lemma semiAt (hs : IsSeminormalCrystal B) : IsIntegrableSl2At B i := by
  let C := {x : B.Carrier // B.eps i x = 0}
  let l : C → Nat := fun c => (B.phi i c.val).toNat
  let d := fun x => (B.eps i x).toNat
  have pe (x) := (hs i x).1
  have pf (x) := (hs i x).2.1
  have climb (x y) (h : B.e i x = some y) : d x = d y + 1 := by
    have := B.e_eps i x y h
    have := pe y
    unfold d
    omega
  have down (x y) (h : B.f i x = some y) : d y = d x + 1 :=
    climb y x ((B.f_iff_e i x y).mp h)
  have stopE (x) : B.e i x = none ↔ d x = 0 := by
    have a : (iterOp (B.e i) (d x) x).isSome = true := (hs i x).2.2.1
    cases h : B.e i x with
    | none => cases k : d x <;> simp [k, iterOp, h] at a ⊢
    | some y => simp [climb x y h]
  have stopF (x) : B.f i x = none ↔ B.phi i x = 0 := by
    have a := (hs i x).2.2.2.2.1
    have := pf x
    cases h : B.f i x with
    | none =>
      cases k : (B.phi i x).toNat with
      | zero => simp [show B.phi i x = 0 by omega]
      | succ m => simp [k, iterOp, h] at a
    | some y =>
      have := B.f_phi i x y h
      have := pf y
      simp only [reduceCtorEq, false_iff]
      omega
  have existsTop (x) : ∃ c : C, iterOp (B.e i) (d x) x = some c.val ∧
      l c = d x + (B.phi i x).toNat := by
    generalize hx : d x = k
    induction k generalizing x with
    | zero =>
      have z : B.eps i x = 0 := by have := pe x; unfold d at hx; omega
      exact ⟨⟨x, z⟩, rfl, (Nat.zero_add _).symm⟩
    | succ k ih =>
      cases h : B.e i x with
      | none => have := (stopE x).mp h; omega
      | some y =>
        have := climb x y h
        obtain ⟨c, hc, hl⟩ := ih y (by omega)
        have := B.e_phi i x y h
        have := pf x
        exact ⟨c, by simpa only [iterOp, h] using hc, by omega⟩
  choose top ht hl using existsTop
  have same (x y) (h : B.e i x = some y) : top x = top y := by
    have a := ht x
    rw [climb x y h, iterOp, h] at a
    exact Subtype.ext (Option.some.inj (a.symm.trans (ht y)))
  let t : B.Carrier → (c : C) × Fin (l c + 1) :=
    fun x => ⟨top x, d x, by rw [hl]; omega⟩


  have inj : Function.Injective t := by
    intro x y he
    have a : top x = top y := congrArg Sigma.fst he
    have b : d x = d y := congrArg (fun z : (c : C) × Fin (l c + 1) => z.2.val) he
    have u := ht x
    have v := ht y
    rw [a, b] at u
    clear he a b
    generalize d y = k at u v
    generalize (top y).val = z at u v
    induction k generalizing x y with
    | zero => exact Option.some.inj (u.trans v.symm)
    | succ k ih =>
      cases hx : B.e i x with
      | none => simp [iterOp, hx] at u
      | some r =>
        cases hy : B.e i y with
        | none => simp [iterOp, hy] at v
        | some s =>
          simp only [iterOp, hx, hy] at u v
          obtain rfl := ih u v
          exact Option.some.inj (((B.f_iff_e i r x).mpr hx).symm.trans
            ((B.f_iff_e i r y).mpr hy))
  have sur : Function.Surjective t := by
    rintro ⟨c, k, hk⟩
    suffices ∃ x, top x = c ∧ d x = k by
      obtain ⟨x, a, b⟩ := this
      subst c k
      exact ⟨x, rfl⟩
    induction k with
    | zero =>
      have z : d c.val = 0 := by simp [d, c.property]
      have a := ht c.val
      rw [z, iterOp] at a
      exact ⟨c.val, Subtype.ext (Option.some.inj a.symm), z⟩
    | succ k ih =>
      obtain ⟨x, a, b⟩ := ih (by omega)
      subst c
      rw [hl, b] at hk
      cases h : B.f i x with
      | none => have := (stopF x).mp h; omega
      | some y => exact ⟨y, same y x ((B.f_iff_e i x y).mp h), by rw [down x y h, b]⟩


  let eqv := Equiv.ofBijective t ⟨inj, sur⟩
  refine ⟨C, l, t, eqv.symm, eqv.symm_apply_apply, eqv.apply_symm_apply, ?_, ?_, ?_, ?_⟩
  · intro x
    cases h : B.e i x with
    | none =>
      suffices ∀ z : (c : C) × Fin (l c + 1), z.2.val = 0 → sl2DirectSumE z = none from
        this (t x) ((stopE x).mp h)
      rintro ⟨c, k, hk⟩ a
      change k = 0 at a
      subst k
      rfl
    | some y =>
      suffices ∀ z w : (c : C) × Fin (l c + 1), z.1 = w.1 → z.2.val = w.2.val + 1 →
          sl2DirectSumE z = some w from this (t x) (t y) (same x y h) (climb x y h)
      rintro ⟨c, k, hk⟩ ⟨e, m, hm⟩ a b
      change c = e at a
      change k = m + 1 at b
      subst c k
      rfl
  · intro x
    cases h : B.f i x with
    | none =>
      have a : ¬ d x + 1 < l (top x) + 1 := by rw [hl, (stopF x).mp h]; simp
      simp [t, sl2DirectSumF, a]
    | some y =>
      suffices ∀ z w : (c : C) × Fin (l c + 1), w.1 = z.1 → w.2.val = z.2.val + 1 →
          sl2DirectSumF z = some w from
        this (t x) (t y) (same y x ((B.f_iff_e i x y).mp h)) (down x y h)
      rintro ⟨c, k, hk⟩ ⟨e, m, hm⟩ a b
      change e = c at a
      change m = k + 1 at b
      subst e m
      simp [sl2DirectSumF, hm]
  · intro x
    exact (Int.toNat_of_nonneg (pe x)).symm
  · intro x
    change B.phi i x = Int.ofNat (l (top x) - d x)
    rw [hl, Nat.add_sub_cancel_left]
    exact (Int.toNat_of_nonneg (pf x)).symm


lemma normalIff (A : AbstractCrystal affineSl2Datum) :
    IsKashiwaraNormal A ↔ IsSeminormalCrystal A :=
  ⟨normalSemi A, fun hs _ _ j _ => semiAt A j hs⟩

def up (j : Fin 2) (x : Int × Bool) : Option (Int × Bool) :=
  if j = 0 then (if x.2 then none else some (x.1 + 1, true))
  else (if x.2 then some (x.1, false) else none)

def dn (j : Fin 2) (x : Int × Bool) : Option (Int × Bool) :=
  if j = 0 then (if x.2 then some (x.1 - 1, false) else none)
  else (if x.2 then none else some (x.1, true))

def chain : AbstractCrystal affineSl2Datum where
  Carrier := Int × Bool
  wt x := if x.2 then (1, -1, x.1) else (-1, 1, x.1)
  e := up
  f := dn
  eps j x := if (up j x).isSome then 1 else 0
  phi j x := if (dn j x).isSome then 1 else 0
  phi_sub_eps := by
    rintro j ⟨z, b⟩
    fin_cases j <;> cases b <;> rfl

  e_wt := by
    rintro j ⟨z, b⟩ y h
    fin_cases j <;> cases b <;> simp [up] at h <;> subst y <;> first | rfl | exact Prod.ext rfl (Prod.ext rfl (Int.add_zero z).symm)
  e_eps := by
    rintro j ⟨z, b⟩ y h
    fin_cases j <;> cases b <;> simp [up] at h <;> subst y <;> rfl
  e_phi := by
    rintro j ⟨z, b⟩ y h
    fin_cases j <;> cases b <;> simp [up] at h <;> subst y <;> rfl
  f_wt := by
    rintro j ⟨z, b⟩ y h
    fin_cases j <;> cases b <;> simp [dn] at h <;> subst y <;> first | rfl | exact Prod.ext rfl (Prod.ext rfl (Int.sub_zero z).symm)
  f_eps := by
    rintro j ⟨z, b⟩ y h
    fin_cases j <;> cases b <;> simp [dn] at h <;> subst y <;> rfl
  f_phi := by
    rintro j ⟨z, b⟩ y h
    fin_cases j <;> cases b <;> simp [dn] at h <;> subst y <;> rfl
  f_iff_e := by
    rintro j ⟨z, b⟩ ⟨w, a⟩
    fin_cases j <;> cases b <;> cases a <;> simp [up, dn] <;> omega

lemma semiChain : IsSeminormalCrystal chain := by
  rintro j ⟨z, b⟩
  fin_cases j <;> cases b <;> exact ⟨by first | exact le_refl (0 : Int) | exact (show (0 : Int) ≤ 1 by decide), by first | exact le_refl (0 : Int) | exact (show (0 : Int) ≤ 1 by decide), rfl, rfl, rfl, rfl⟩


lemma connected : IsConnectedCrystal chain := by
  rintro ⟨z, b⟩ ⟨w, a⟩
  suffices CrystalReach chain (z, false) (w, a) by
    cases b
    · exact this
    · exact .step ⟨1, Or.inl rfl⟩ this
  generalize he : (z - w).natAbs = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    rcases lt_trichotomy z w with h | h | h
    · have r := ih (z + 1 - w).natAbs (by omega) (z + 1) rfl
      exact .step (b₂ := (z + 1, true)) ⟨0, Or.inl rfl⟩ (.step ⟨1, Or.inl rfl⟩ r)
    · subst z
      cases a
      · exact .refl _
      · exact .step ⟨1, Or.inr rfl⟩ (.refl _)
    · have r := ih (z - 1 - w).natAbs (by omega) (z - 1) rfl
      exact .step (b₂ := (z, true)) ⟨1, Or.inr rfl⟩ (.step ⟨0, Or.inr rfl⟩ r)

lemma noTop : ∀ x, ¬ IsHighestWeight chain x := by
  rintro ⟨z, b⟩ h
  cases b
  · exact Option.some_ne_none _ (show some (z + 1, true) = none from h 0)
  · exact Option.some_ne_none _ (show some (z, false) = none from h 1)

end OMA.Aux_mo_354280

open OMA.Aux_mo_354280

theorem OMA.solution : type_of% @OMA.S_mo_354280.main := by
  refine ⟨finiteLevi, normalIff, chain, ⟨(0, false)⟩, connected,
    (normalIff chain).mpr semiChain, noTop, ?_⟩
  rintro A ⟨y, hy⟩ ⟨e⟩
  apply noTop (e.invFun y)
  intro j
  have h := e.map_e j (e.invFun y)
  rw [e.right_inv, hy j] at h
  exact Option.map_eq_none_iff.mp h.symm


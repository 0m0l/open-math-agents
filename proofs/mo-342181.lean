import OMAStatements.S_mo_342181
import Mathlib

open OMA.S_mo_342181
open Function

namespace OMA_Helpers

private theorem mk_cons {α : Type} (a : α × Bool) (w : List (α × Bool)) :
    FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := by
  rw [FreeGroup.mul_mk]
  rfl

private theorem lift_letter {α G : Type} [Group G] (g : α → G) (a : α × Bool) :
    FreeGroup.lift g (FreeGroup.mk [a]) = if a.2 then g a.1 else (g a.1)⁻¹ := by
  cases a with
  | mk i b => cases b <;> simp [FreeGroup.lift_mk]

private theorem letter_eq {α : Type} (a : α × Bool) :
    FreeGroup.mk [a] = if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹ := by
  simpa [FreeGroup.lift_of_eq_id] using lift_letter FreeGroup.of a

private def walk {α X : Type} [MulAction (FreeGroup α) X]
    (x : X) : List (α × Bool) → Set X
  | [] => {x}
  | a :: w => insert (FreeGroup.mk (a :: w) • x) (walk x w)

private theorem walk_finite {α X : Type} [MulAction (FreeGroup α) X]
    (x : X) (w : List (α × Bool)) : (walk x w).Finite := by
  induction w with
  | nil => exact Set.finite_singleton _
  | cons a w ih => exact ih.insert _

private theorem start_mem_walk {α X : Type} [MulAction (FreeGroup α) X]
    (x : X) (w : List (α × Bool)) : x ∈ walk x w := by
  induction w with
  | nil => exact Set.mem_singleton _
  | cons a w ih => exact Set.mem_insert_of_mem _ ih

private theorem end_mem_walk {α X : Type} [MulAction (FreeGroup α) X]
    (x : X) (w : List (α × Bool)) : FreeGroup.mk w • x ∈ walk x w := by
  cases w with
  | nil => simp [walk, ← FreeGroup.one_eq_mk]
  | cons a w => exact Set.mem_insert _ _

private noncomputable def localEquiv {X : Type} (U : Set X) (e : Equiv.Perm X) :
    {x : U // e x ∈ U} ≃ {x : U // e.symm x ∈ U} where
  toFun x := ⟨⟨e x.1, x.2⟩, by simp [x.1.2]⟩
  invFun x := ⟨⟨e.symm x.1, x.2⟩, by simp [x.1.2]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

private theorem finite_action {α X : Type} [MulAction (FreeGroup α) X]
    (x : X) (w : List (α × Bool)) (h : FreeGroup.mk w • x ≠ x) :
    ∃ (Y : Type) (_ : Fintype Y) (g : FreeGroup α →* Equiv.Perm Y),
      g (FreeGroup.mk w) ≠ 1 := by
  classical
  let U := walk x w
  let : Finite U := (walk_finite x w).to_subtype
  let : Fintype U := Fintype.ofFinite U
  let e (i : α) : Equiv.Perm X :=
    { toFun := fun y => FreeGroup.of i • y
      invFun := fun y => (FreeGroup.of i)⁻¹ • y
      left_inv := fun y => inv_smul_smul _ _
      right_inv := fun y => smul_inv_smul _ _ }
  let p (i : α) : Equiv.Perm U := (localEquiv U (e i)).extendSubtype
  have hp (i : α) (y : U) (hy : e i y ∈ U) :
      p i y = ⟨e i y, hy⟩ := by
    exact Equiv.extendSubtype_apply_of_mem (localEquiv U (e i)) y hy
  have hn (i : α) (y : U) (hy : (e i).symm y ∈ U) :
      (p i)⁻¹ y = ⟨(e i).symm y, hy⟩ := by
    apply (p i).injective
    change (p i) ((p i).symm y) = _
    rw [Equiv.apply_symm_apply, hp i _ (by simp [y.2])]
    ext
    simp
  have run (v : List (α × Bool)) (hv : walk x v ⊆ U) :
      FreeGroup.lift p (FreeGroup.mk v) ⟨x, hv (start_mem_walk x v)⟩ =
        ⟨FreeGroup.mk v • x, hv (end_mem_walk x v)⟩ := by
    induction v with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons a v ih =>
      have hv' : walk x v ⊆ U := fun _ hz => hv (Set.mem_insert_of_mem _ hz)
      apply Subtype.ext
      change (FreeGroup.lift p (FreeGroup.mk (a :: v)) ⟨x, _⟩).val = FreeGroup.mk (a :: v) • x
      rw [mk_cons, map_mul, Equiv.Perm.mul_apply, lift_letter]
      rw [show (⟨x, hv (start_mem_walk x (a :: v))⟩ : U) = ⟨x, hv' (start_mem_walk x v)⟩ from rfl, ih hv']
      rcases a with ⟨i, b⟩
      cases b
      · simp only [Bool.false_eq_true, if_false]
        rw [hn i _ (by
          change (FreeGroup.of i)⁻¹ • (FreeGroup.mk v • x) ∈ U
          simpa only [mk_cons, mul_smul, letter_eq (i, false), Bool.false_eq_true, if_false]
            using hv (end_mem_walk x ((i, false) :: v)))]
        simp [e, letter_eq, mul_smul]
      · simp only [if_true]
        rw [hp i _ (by
          change FreeGroup.of i • (FreeGroup.mk v • x) ∈ U
          simpa only [mk_cons, mul_smul, letter_eq (i, true), if_true]
            using hv (end_mem_walk x ((i, true) :: v)))]
        simp [e, letter_eq, mul_smul]
  refine ⟨U, inferInstance, FreeGroup.lift p, fun he => h ?_⟩
  have hh := congrArg Subtype.val (run w (fun _ hz => hz))
  rw [he] at hh
  exact hh.symm

private theorem finite_separates (g : F) (hg : g ≠ 1) :
    ∃ (Y : Type) (_ : Fintype Y) (φ : F →* Equiv.Perm Y), φ g ≠ 1 := by
  have he (a b : F) : a • b = a * b := rfl
  have h : FreeGroup.mk g.toWord • (1 : F) ≠ 1 := by
    simpa [he, FreeGroup.mk_toWord] using hg
  simpa only [FreeGroup.mk_toWord] using finite_action (1 : F) g.toWord h

private theorem free_hopfian (g : F →* F) (hg : Surjective g) : Injective g := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro x hx
  change g x = 1 at hx
  change x = 1
  by_contra hn
  obtain ⟨Y, hY, φ, hφ⟩ := finite_separates x hn
  let := hY
  let p : (F →* Equiv.Perm Y) → (F →* Equiv.Perm Y) := fun ψ => ψ.comp g
  have hp : Injective p := fun ψ χ he => MonoidHom.ext fun y => by
    obtain ⟨z, rfl⟩ := hg y
    exact DFunLike.congr_fun he z
  let : Finite (F →* Equiv.Perm Y) :=
    Finite.of_injective _ (FreeGroup.lift (α := Fin 2) (β := Equiv.Perm Y)).symm.injective
  obtain ⟨ψ, hψ⟩ := Finite.surjective_of_injective hp φ
  exact hφ (by rw [← hψ]; change ψ (g x) = 1; rw [hx, map_one])

private theorem range_nonempty_equiv {G N : Type} [Group G] [Group N]
    (f : G →* N) (hf : Injective f) : Nonempty (f.range ≃* G) :=
  ⟨(MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).symm⟩

private theorem letters_noncommute :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  intro h
  have hh := congrArg FreeGroup.toWord h
  change (FreeGroup.mk [(0, true), (1, true)]).toWord =
    (FreeGroup.mk [(1, true), (0, true)]).toWord at hh
  exact (by decide : FreeGroup.reduce [((0 : Fin 2), true), (1, true)] ≠
    FreeGroup.reduce [((1 : Fin 2), true), (0, true)]) hh

private theorem free_of_surjective {G : Type} [Group G] [IsFreeGroup G]
    (p : F →* G) (hp : Surjective p) (hG : ∃ a b : G, a * b ≠ b * a) :
    Nonempty (G ≃* F) := by
  classical
  let A := IsFreeGroup.Generators G
  let e : G ≃* FreeGroup A := IsFreeGroup.toFreeGroup G
  let B := Multiplicative (ZMod 2)
  let t : (A → B) → (Fin 2 → B) := fun f =>
    (FreeGroup.lift (α := Fin 2) (β := B)).symm
      ((FreeGroup.lift f).comp (e.toMonoidHom.comp p))
  have ht : Injective t := by
    intro f g h
    apply (FreeGroup.lift (α := A) (β := B)).injective
    have hh := (FreeGroup.lift (α := Fin 2) (β := B)).symm.injective h
    apply MonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := e.surjective x
    obtain ⟨z, rfl⟩ := hp y
    rw [← hy]
    exact DFunLike.congr_fun hh z
  have hB : (0 : ZMod 2) ≠ 1 := by decide
  let j : A → (A → B) := fun a b => Multiplicative.ofAdd (if a = b then 0 else 1)
  have hj : Injective j := by
    intro a b h
    by_contra hn
    have hh := congrFun h b
    exact hB (by simpa [j, hn] using (congrArg Multiplicative.toAdd hh).symm)
  let : Finite A := Finite.of_injective _ (ht.comp hj)
  let : Fintype A := Fintype.ofFinite A
  have hc := Fintype.card_le_of_injective t ht
  have hcard : Fintype.card B = 2 := by change Fintype.card (ZMod 2) = 2; simp
  simp only [Fintype.card_fun, Fintype.card_fin, hcard] at hc
  have hle : Fintype.card A ≤ 2 := by
    by_contra hn
    have hh : 2 ^ 2 < 2 ^ Fintype.card A := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hge : 2 ≤ Fintype.card A := by
    by_contra hn
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨a, b, hab⟩ := hG
    by_cases hA : Nonempty A
    swap
    · have he : Set.range (FreeGroup.of : A → FreeGroup A) = ∅ := by
        ext x
        exact ⟨fun ⟨i, _⟩ => (hA ⟨i⟩).elim, False.elim⟩
      have hz := FreeGroup.closure_range_of (α := A)
      rw [he, Subgroup.closure_empty] at hz
      have h₁ (x : FreeGroup A) : x = 1 :=
        show x ∈ (⊥ : Subgroup (FreeGroup A)) from hz ▸ Subgroup.mem_top x
      exact hab (e.injective ((h₁ _).trans (h₁ _).symm))
    let i := Classical.choice hA
    let J := Subgroup.zpowers (FreeGroup.of i)
    have hJ : J = ⊤ := by
      apply top_unique
      rw [← FreeGroup.closure_range_of]
      apply (Subgroup.closure_le J).mpr
      rintro _ ⟨k, rfl⟩
      exact ⟨1, by simpa using congrArg FreeGroup.of (Subsingleton.elim i k)⟩
    have ha : e a ∈ J := hJ ▸ Subgroup.mem_top _
    have hb : e b ∈ J := hJ ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    apply hab
    apply e.injective
    rw [map_mul, map_mul, ← hk, ← hl, ← zpow_add, ← zpow_add, add_comm]
  exact ⟨e.trans (FreeGroup.freeGroupCongr (Fintype.equivOfCardEq (by simpa using hle.antisymm hge)))⟩

private theorem walk_suffix (w : List (Fin 2 × Bool)) {g : F}
    (h : g ∈ walk (1 : F) w) :
    ∃ v, FreeGroup.mk v = g ∧ walk (1 : F) v ⊆ walk (1 : F) w := by
  induction w with
  | nil =>
    refine ⟨[], ?_, fun _ hz => hz⟩
    simpa [walk, ← FreeGroup.one_eq_mk] using h.symm
  | cons a w ih =>
    rcases (show g = FreeGroup.mk (a :: w) • (1 : F) ∨ g ∈ walk (1 : F) w from h) with h | h
    · exact ⟨a :: w, by simpa using h.symm, fun _ hz => hz⟩
    · obtain ⟨v, hv, hs⟩ := ih h
      exact ⟨v, hv, fun _ hz => Set.mem_insert_of_mem _ (hs hz)⟩

private theorem walk_cosets (K : Subgroup F) (w : List (Fin 2 × Bool)) :
    walk ((1 : F) : F ⧸ K) w =
      (fun z : F => (z : F ⧸ K)) '' walk (1 : F) w := by
  induction w with
  | nil => simp [walk]
  | cons a w ih =>
    rw [walk, walk, Set.image_insert_eq, ih]
    rfl

private def twisted {X B : Type} [MulAction F X] [Group B]
    (i : Fin 2) (l : X → B) : Equiv.Perm (X × B) where
  toFun z := (FreeGroup.of i • z.1, l z.1 * z.2)
  invFun z := ((FreeGroup.of i)⁻¹ • z.1, (l ((FreeGroup.of i)⁻¹ • z.1))⁻¹ * z.2)
  left_inv := by rintro ⟨x, y⟩; simp
  right_inv := by rintro ⟨x, y⟩; simp

private theorem twisted_fst {X B : Type} [MulAction F X] [Group B]
    (l : Fin 2 → X → B) (g : F) (z : X × B) :
    (FreeGroup.lift (fun i => twisted i (l i)) g z).1 = g • z.1 := by
  have he : g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
  rw [he]
  generalize g.toWord = w
  induction w generalizing z with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [mk_cons, map_mul, Equiv.Perm.mul_apply, lift_letter, mul_smul]
    rcases a with ⟨i, b⟩
    cases b
    · simpa [twisted, letter_eq, Equiv.Perm.inv_def] using
        congrArg (fun x : X => (FreeGroup.of i)⁻¹ • x) (ih z)
    · simpa [twisted, letter_eq] using congrArg (fun x : X => FreeGroup.of i • x) (ih z)

private theorem twisted_right {X B : Type} [MulAction F X] [Group B]
    (l : Fin 2 → X → B) (g : F) (z : X × B) (b : B) :
    FreeGroup.lift (fun i => twisted i (l i)) g (z.1, z.2 * b) =
      let u := FreeGroup.lift (fun i => twisted i (l i)) g z
      (u.1, u.2 * b) := by
  have he : g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
  rw [he]
  generalize g.toWord = w
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk, Equiv.Perm.one_apply]
  | cons a w ih =>
    rw [mk_cons, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, lift_letter]
    rcases a with ⟨i, k⟩
    cases k <;> simp [twisted, Equiv.Perm.inv_def, mul_assoc]

private def readLoop {X B : Type} [MulAction F X] [Group B]
    (K : Subgroup F) (x : X) (hK : ∀ k : K, (k : F) • x = x)
    (l : Fin 2 → X → B) : K →* B where
  toFun k := (FreeGroup.lift (fun i => twisted i (l i)) (k : F) (x, 1)).2
  map_one' := by simp
  map_mul' a b := by
    let A := FreeGroup.lift (fun i => twisted i (l i))
    change (A ((a : F) * b) (x, 1)).2 = (A (a : F) (x, 1)).2 * (A (b : F) (x, 1)).2
    have he : A (b : F) (x, 1) = (x, (A (b : F) (x, 1)).2) :=
      Prod.ext ((twisted_fst l _ _).trans (hK b)) rfl
    rw [map_mul, Equiv.Perm.mul_apply, he]
    simpa [A] using congrArg Prod.snd
      (twisted_right l (a : F) (x, (1 : B)) (A (b : F) (x, 1)).2)


private theorem finite_generating_bound (u v : List (Fin 2 × Bool)) :
    ∃ T : Set F, T.Finite ∧
      ∀ K : Subgroup F, Nonempty (K ≃* F) →
        FreeGroup.mk u ∈ K → FreeGroup.mk v ∈ K →
        FreeGroup.mk u * FreeGroup.mk v ≠ FreeGroup.mk v * FreeGroup.mk u →
        ∃ S : Set F, S ⊆ T ∧ Subgroup.closure S = K := by
  classical
  let V := walk (1 : F) u ∪ walk (1 : F) v
  have hV : V.Finite := (walk_finite _ _).union (walk_finite _ _)
  have h1 : (1 : F) ∈ V := Or.inl (start_mem_walk _ _)
  let T := (fun z : F × Fin 2 × F => z.1⁻¹ * FreeGroup.of z.2.1 * z.2.2) ''
    (V ×ˢ (Set.univ ×ˢ V))
  refine ⟨T, (hV.prod (Set.finite_univ.prod hV)).image _, ?_⟩
  intro K ⟨e⟩ hu hv hnv
  let Q := F ⧸ K
  let q (g : F) : Q := g
  let x₀ := q 1
  let C := q '' V
  have hq (a b : F) : q (a * b) = a • q b := rfl
  have hq₁ (a : F) : q a = a • x₀ := by rw [← hq, mul_one]
  let R (x : Q) : F :=
    if x = x₀ then 1 else if h : x ∈ C then h.choose else x.out
  have hR₁ : R x₀ = 1 := by simp [R]
  have hR (x : Q) : q (R x) = x := by
    by_cases h : x = x₀
    · simp [R, h, x₀]
    · by_cases hc : x ∈ C
      · simpa [R, h, hc] using hc.choose_spec.2
      · rw [show R x = x.out by simp [R, h, hc]]
        exact QuotientGroup.out_eq' x
  have hRV (x : Q) (hx : x ∈ C) : R x ∈ V := by
    by_cases h : x = x₀
    · simpa [R, h] using h1
    · simpa [R, h, hx] using hx.choose_spec.1
  have hpath (w : List (Fin 2 × Bool)) (hw : walk (1 : F) w ⊆ V) :
      walk x₀ w ⊆ C := by
    rw [show walk x₀ w = q '' walk (1 : F) w from walk_cosets K w]
    exact Set.image_mono hw
  have hrep (x : Q) (hx : x ∈ C) :
      ∃ w, FreeGroup.mk w = R x ∧ walk x₀ w ⊆ C := by
    rcases hRV x hx with hx | hx
    · obtain ⟨w, hw, hs⟩ := walk_suffix u hx
      exact ⟨w, hw, hpath w (fun _ hz => Or.inl (hs hz))⟩
    · obtain ⟨w, hw, hs⟩ := walk_suffix v hx
      exact ⟨w, hw, hpath w (fun _ hz => Or.inr (hs hz))⟩
  let E (i : Fin 2) (x : Q) : K :=
    ⟨(R (FreeGroup.of i • x))⁻¹ * FreeGroup.of i * R x, by
      rw [mul_assoc]
      apply QuotientGroup.eq.mp
      change q (R (FreeGroup.of i • x)) = q (FreeGroup.of i * R x)
      rw [hR, hq, hR]⟩
  let S : Set K := {k | ∃ (i : Fin 2) (x : Q), x ∈ C ∧ FreeGroup.of i • x ∈ C ∧ E i x = k}
  let J := Subgroup.closure S
  let L (i : Fin 2) (x : Q) : J :=
    if h : x ∈ C ∧ FreeGroup.of i • x ∈ C then
      ⟨E i x, Subgroup.subset_closure ⟨i, x, h.1, h.2, rfl⟩⟩
    else 1
  let A := FreeGroup.lift (fun i => twisted i (L i))
  have hfix (k : K) : (k : F) • x₀ = x₀ := by
    rw [← hq₁]
    exact QuotientGroup.eq.mpr (by simp [K.inv_mem k.2])
  let r : K →* J := readLoop K x₀ hfix L
  let rK : K →* K := J.subtype.comp r
  let val (j : J) : F := ((j : K) : F)
  have hL (i : Fin 2) (x : Q) (hx : x ∈ C) (hy : FreeGroup.of i • x ∈ C) :
      val (L i x) = (R (FreeGroup.of i • x))⁻¹ * FreeGroup.of i * R x := by
    simp [L, E, val, hx, hy]
  have hrun (w : List (Fin 2 × Bool)) (hw : walk x₀ w ⊆ C) :
      val (A (FreeGroup.mk w) (x₀, 1)).2 =
        (R (FreeGroup.mk w • x₀))⁻¹ * FreeGroup.mk w := by
    induction w with
    | nil => simp [← FreeGroup.one_eq_mk, A, val, hR₁]
    | cons a w ih =>
      have hw' : walk x₀ w ⊆ C := fun _ hz => hw (Set.mem_insert_of_mem _ hz)
      let x : Q := FreeGroup.mk w • x₀
      let z : J := (A (FreeGroup.mk w) (x₀, 1)).2
      have hz : A (FreeGroup.mk w) (x₀, 1) = (x, z) :=
        Prod.ext (twisted_fst L _ _) rfl
      have hzx : val z = (R x)⁻¹ * FreeGroup.mk w := ih hw'
      have hx : x ∈ C := hw' (end_mem_walk _ _)
      have hy : FreeGroup.mk [a] • x ∈ C := by
        change FreeGroup.mk [a] • (FreeGroup.mk w • x₀) ∈ C
        rw [← mul_smul, ← mk_cons]
        exact hw (end_mem_walk x₀ (a :: w))
      have hA (a : Fin 2 × Bool) :
          A (FreeGroup.mk [a]) = if a.2 then twisted a.1 (L a.1) else (twisted a.1 (L a.1))⁻¹ :=
        lift_letter _ a
      rw [mk_cons, map_mul, Equiv.Perm.mul_apply, hz, hA, mul_smul]
      rcases a with ⟨i, b⟩
      cases b
      · have hy' : (FreeGroup.of i)⁻¹ • x ∈ C := by simpa [letter_eq] using hy
        have hxy : FreeGroup.of i • ((FreeGroup.of i)⁻¹ • x) ∈ C := by simpa using hx
        have hraw := hL i ((FreeGroup.of i)⁻¹ • x) hy' hxy
        rw [smul_inv_smul] at hraw
        simp only [Bool.false_eq_true, if_false, Equiv.Perm.inv_def, twisted, letter_eq]
        change (val (L i ((FreeGroup.of i)⁻¹ • x)))⁻¹ * val z =
          (R ((FreeGroup.of i)⁻¹ • x))⁻¹ * ((FreeGroup.of i)⁻¹ * FreeGroup.mk w)
        rw [hraw, hzx]
        group
      · have hy' : FreeGroup.of i • x ∈ C := by simpa [letter_eq] using hy
        simp only [if_true, twisted, letter_eq]
        change val (L i x) * val z =
          (R (FreeGroup.of i • x))⁻¹ * (FreeGroup.of i * FreeGroup.mk w)
        rw [hL i x hx hy', hzx]
        group
  have hgen (x : Q) (hx : x ∈ C) : A (R x) (x₀, 1) = (x, 1) := by
    obtain ⟨w, hw, hsub⟩ := hrep x hx
    have hqx : R x • x₀ = x := (hq₁ (R x)).symm.trans (hR x)
    refine Prod.ext ((twisted_fst L _ _).trans hqx) ?_
    have he := hrun w hsub
    rw [hw, hqx, inv_mul_cancel] at he
    apply Subtype.ext
    apply Subtype.ext
    exact he
  have hE (i : Fin 2) (x : Q) (hx : x ∈ C) (hy : FreeGroup.of i • x ∈ C) :
      rK (E i x) = E i x := by
    let y := FreeGroup.of i • x
    have hback : A (R y)⁻¹ (y, L i x) = (x₀, L i x) := by
      apply (A (R y)).injective
      rw [map_inv]
      change (A (R y)) ((A (R y)).symm (y, L i x)) = _
      rw [Equiv.apply_symm_apply]
      have he := twisted_right L (R y) (x₀, (1 : J)) (L i x)
      change A (R y) (x₀, 1 * L i x) =
        ((A (R y) (x₀, 1)).1, (A (R y) (x₀, 1)).2 * L i x) at he
      simpa [hgen y hy] using he.symm
    have he : A (E i x : F) (x₀, 1) = (x₀, L i x) := by
      change A ((R y)⁻¹ * FreeGroup.of i * R x) (x₀, 1) = _
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgen x hx]
      have hAi : A (FreeGroup.of i) = twisted i (L i) := FreeGroup.lift_apply_of
      rw [hAi]
      simpa [twisted, y] using hback
    change ((A (E i x : F) (x₀, 1)).2 : K) = E i x
    rw [he]
    simp [L, hx, hy]
  have hrJ : J ≤ rK.eqLocus (MonoidHom.id K) :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨i, x, hx, hy, rfl⟩; exact hE i x hx hy)
  have hr : Surjective r := by
    intro j
    refine ⟨(j : K), Subtype.ext ?_⟩
    exact hrJ j.2
  have hf (w : List (Fin 2 × Bool)) (hw : FreeGroup.mk w ∈ K) (hsub : walk x₀ w ⊆ C) :
      rK ⟨FreeGroup.mk w, hw⟩ = ⟨FreeGroup.mk w, hw⟩ := by
    apply Subtype.ext
    have he := hrun w hsub
    rw [hfix ⟨FreeGroup.mk w, hw⟩, hR₁, inv_one, one_mul] at he
    exact he
  let a : J := r ⟨FreeGroup.mk u, hu⟩
  let b : J := r ⟨FreeGroup.mk v, hv⟩
  have ha : val a = FreeGroup.mk u := congrArg Subtype.val
    (hf u hu (hpath u (fun _ hz => Or.inl hz)))
  have hb : val b = FreeGroup.mk v := congrArg Subtype.val
    (hf v hv (hpath v (fun _ hz => Or.inr hz)))
  obtain ⟨eJ⟩ := free_of_surjective (r.comp e.symm.toMonoidHom)
      (hr.comp e.symm.surjective) ⟨a, b, fun h => by
        apply hnv
        have he := congrArg val h
        change val a * val b = val b * val a at he
        rwa [ha, hb] at he⟩
  have hinj : Injective r := by
    have hs := free_hopfian (eJ.toMonoidHom.comp (r.comp e.symm.toMonoidHom))
      (eJ.surjective.comp (hr.comp e.symm.surjective))
    intro a b hab
    have he : e a = e b := hs (by simpa using congrArg eJ hab)
    exact e.injective he
  have hJ : J = ⊤ := by
    apply top_unique
    intro k _
    have hk : rK k = k := hinj (by
      apply Subtype.ext
      exact hrJ (r k).2)
    exact hk ▸ (r k).2
  refine ⟨K.subtype '' S, ?_, ?_⟩
  · rintro _ ⟨k, ⟨i, x, hx, hy, rfl⟩, rfl⟩
    exact ⟨(R (FreeGroup.of i • x), i, R x), ⟨hRV _ hy, Set.mem_univ _, hRV _ hx⟩, rfl⟩
  · rw [← MonoidHom.map_closure, show Subgroup.closure S = J from rfl, hJ]
    rw [← MonoidHom.range_eq_map, K.range_subtype]

private theorem finite_overgroups (f : Monoid.End F) (hf : Injective f) :
    (overgroups f.range).Finite := by
  let u := (f (FreeGroup.of 0)).toWord
  let v := (f (FreeGroup.of 1)).toWord
  have hu : FreeGroup.mk u = f (FreeGroup.of 0) := FreeGroup.mk_toWord
  have hv : FreeGroup.mk v = f (FreeGroup.of 1) := FreeGroup.mk_toWord
  obtain ⟨T, hT, hs⟩ := finite_generating_bound u v
  refine (hT.finite_subsets.image Subgroup.closure).subset ?_
  intro K hK
  obtain ⟨S, hST, hSK⟩ := hs K hK.2
    (hK.1 ⟨FreeGroup.of 0, hu.symm⟩) (hK.1 ⟨FreeGroup.of 1, hv.symm⟩) (by
      rw [hu, hv, ← map_mul, ← map_mul]
      exact fun he => letters_noncommute (hf he))
  exact ⟨S, hST, hSK⟩

private theorem map_equiv (g : F →* F) (hg : Injective g) (K : Subgroup F) :
    Nonempty (K.map g ≃* K) := by
  let f := g.comp K.subtype
  obtain ⟨e⟩ := range_nonempty_equiv f (hg.comp K.subtype_injective)
  have he : f.range = K.map g := by rw [MonoidHom.range_comp, K.range_subtype]
  exact ⟨he ▸ e⟩

private theorem factor (f : Monoid.End F) (hf : Injective f) :
    f ∈ Submonoid.closure generators := by
  classical
  let m (g : Monoid.End F) := (overgroups g.range).ncard
  suffices hh : ∀ n (g : Monoid.End F), m g = n → Injective g →
      g ∈ Submonoid.closure generators from hh (m f) f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hn hf
    by_cases h : Surjective f ∨ primeImage f
    · exact Submonoid.subset_closure ⟨hf, h⟩
    have htop : f.range ≠ ⊤ := fun he => h (Or.inl (MonoidHom.range_eq_top.mp he))
    have hfail : ¬ ∀ K ∈ overgroups f.range, K = f.range ∨ K = ⊤ :=
      fun hh => h (Or.inr ⟨htop, hh⟩)
    push Not at hfail
    obtain ⟨K, hK, hne, hKtop⟩ := hfail
    obtain ⟨e⟩ := hK.2
    let g : Monoid.End F := K.subtype.comp e.symm.toMonoidHom
    let k : Monoid.End F := e.toMonoidHom.comp (f.codRestrict K (fun x => hK.1 ⟨x, rfl⟩))
    have hg : Injective g := K.subtype_injective.comp e.symm.injective
    have hk : Injective k := fun x y hxy =>
      hf (congrArg Subtype.val (e.injective hxy))
    have hprod : g * k = f := MonoidHom.ext fun x => by
      change ((e.symm (e ⟨f x, _⟩) : K) : F) = f x
      rw [e.symm_apply_apply]
    have hgr : g.range = K := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact (e.symm x).2
      · intro x hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        change ((e.symm (e ⟨x, hx⟩) : K) : F) = x
        rw [e.symm_apply_apply]
    have hkr : k.range.map g = f.range := by
      rw [← MonoidHom.range_comp]
      exact congrArg MonoidHom.range hprod
    have hfF := finite_overgroups f hf
    have hmg : m g < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard _ hfF
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨fun P hP => ⟨hK.1.trans (hgr ▸ hP.1), hP.2⟩, ?_⟩
      intro he
      have hh : f.range ∈ overgroups f.range := ⟨le_rfl, range_nonempty_equiv f hf⟩
      rw [← he] at hh
      exact hne (le_antisymm (hgr ▸ hh.1) hK.1)
    have hmk : m k < n := by
      rw [← hn]
      change (overgroups k.range).ncard < (overgroups f.range).ncard
      rw [← Set.ncard_image_of_injective (overgroups k.range)
        (show Injective (Subgroup.map g) from fun A B he =>
          le_antisymm ((Subgroup.map_le_map_iff_of_injective hg).mp he.le)
            ((Subgroup.map_le_map_iff_of_injective hg).mp he.ge))]
      apply Set.ncard_lt_ncard _ hfF
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · rintro P ⟨Q, hQ, rfl⟩
        refine ⟨hkr ▸ Subgroup.map_mono hQ.1, ?_⟩
        obtain ⟨eQ⟩ := hQ.2
        obtain ⟨eqv⟩ := map_equiv g hg Q
        exact ⟨eqv.trans eQ⟩
      · intro he
        have htf : (⊤ : Subgroup F) ∈ overgroups f.range := by
          refine ⟨le_top, ?_⟩
          rw [← ((MonoidHom.range_eq_top (f := MonoidHom.id F)).mpr surjective_id)]
          exact range_nonempty_equiv (MonoidHom.id F) injective_id
        rw [← he] at htf
        obtain ⟨Q, _, hQ⟩ := htf
        have hle : Q.map g ≤ K := hgr ▸ Q.map_le_range g
        rw [hQ] at hle
        exact hKtop (top_unique hle)
    rw [← hprod]
    exact (Submonoid.closure generators).mul_mem
      (ih (m g) hmg g rfl hg) (ih (m k) hmk k rfl hk)

private theorem closure_injective (f : Monoid.End F) (hf : f ∈ Submonoid.closure generators) :
    Injective f := by
  induction hf using Submonoid.closure_induction with
  | mem g hg => exact hg.1
  | one => exact injective_id
  | mul g h _ _ hg hh => exact hg.comp hh

private def extra (n : ℕ) (i : Fin 2) : ℕ := if i = 0 then n else 0

private def stretch (n : ℕ) : F →* F :=
  FreeGroup.lift fun i => FreeGroup.of i ^ (extra n i + 1)

private def expand (n : ℕ) : List (Fin 2 × Bool) → List (Fin 2 × Bool)
  | [] => []
  | a :: w => a :: (List.replicate (extra n a.1) a ++ expand n w)

private theorem repeat_reduced (a : Fin 2 × Bool) (w : List (Fin 2 × Bool))
    (h : FreeGroup.IsReduced (a :: w)) (n : ℕ) :
    FreeGroup.IsReduced (a :: (List.replicate n a ++ w)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, ih⟩

private theorem expand_tail_reduced (n : ℕ) (w : List (Fin 2 × Bool))
    (a : Fin 2 × Bool) (h : FreeGroup.IsReduced (a :: w)) :
    FreeGroup.IsReduced (a :: expand n w) := by
  induction w generalizing a with
  | nil => exact h
  | cons b w ih =>
    obtain ⟨hab, hw⟩ := FreeGroup.isReduced_cons_cons.mp h
    exact FreeGroup.isReduced_cons_cons.mpr
      ⟨hab, repeat_reduced b _ (ih b hw) _⟩

private theorem expand_reduced (n : ℕ) (w : List (Fin 2 × Bool))
    (h : FreeGroup.IsReduced w) : FreeGroup.IsReduced (expand n w) := by
  cases w with
  | nil => exact h
  | cons a w => exact repeat_reduced a _ (expand_tail_reduced n w a h) _

private theorem stretch_mk (n : ℕ) (w : List (Fin 2 × Bool)) :
    stretch n (FreeGroup.mk w) = FreeGroup.mk (expand n w) := by
  induction w with
  | nil => simp [expand, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    have he : stretch n (FreeGroup.mk [a]) = FreeGroup.mk [a] ^ (extra n a.1 + 1) := by
      unfold stretch
      rw [lift_letter, letter_eq]
      rcases a with ⟨i, b⟩
      cases b <;> simp [inv_pow]
    rw [mk_cons, map_mul, he, ih, FreeGroup.pow_mk, List.flatten_replicate_singleton,
      FreeGroup.mul_mk]
    rfl

private theorem stretch_injective (n : ℕ) : Injective (stretch n) := by
  rw [← MonoidHom.ker_eq_bot_iff (stretch n)]
  apply le_antisymm _ bot_le
  intro g hg
  change stretch n g = 1 at hg
  change g = 1
  have he := stretch_mk n g.toWord
  rw [FreeGroup.mk_toWord, hg] at he
  have hs : expand n g.toWord = [] := by
    rw [← (expand_reduced n _ FreeGroup.isReduced_toWord).reduce_eq,
      ← FreeGroup.toWord_mk, ← he]
    rfl
  have hh : g.toWord = [] := by
    cases hw : g.toWord with
    | nil => rfl
    | cons a w => simp [hw, expand] at hs
  rw [← FreeGroup.mk_toWord (x := g), hh]
  rfl

private def exponentHom (i : Fin 2) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if i = j then 1 else 0)

private def exponent (i : Fin 2) (w : F) : ℤ := (exponentHom i w).toAdd

private theorem exponent_of (i j : Fin 2) :
    exponent i (FreeGroup.of j) = if i = j then 1 else 0 := by
  simp [exponent, exponentHom]

private theorem exponent_mul (i : Fin 2) (x y : F) :
    exponent i (x * y) = exponent i x + exponent i y := by
  rw [exponent, map_mul]
  rfl

private theorem exponent_inv (i : Fin 2) (x : F) :
    exponent i x⁻¹ = - exponent i x := by
  rw [exponent, map_inv]
  rfl

private theorem exponent_pow (i : Fin 2) (x : F) (n : ℕ) :
    exponent i (x ^ n) = exponent i x * n := by
  simp [exponent, mul_comm]

private theorem exponent_comp (f : Monoid.End F) (i : Fin 2) (x : F) :
    exponent i (f x) =
      exponent i (f (FreeGroup.of 0)) * exponent 0 x +
      exponent i (f (FreeGroup.of 1)) * exponent 1 x := by
  have hx : x = FreeGroup.mk x.toWord := FreeGroup.mk_toWord.symm
  rw [hx]
  generalize x.toWord = w
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk, exponent]
  | cons a w ih =>
    have hletter : exponent i (f (FreeGroup.mk [a])) =
        exponent i (f (FreeGroup.of 0)) * exponent 0 (FreeGroup.mk [a]) +
        exponent i (f (FreeGroup.of 1)) * exponent 1 (FreeGroup.mk [a]) := by
      rcases a with ⟨j, b⟩
      fin_cases j <;> cases b <;>
        simp [letter_eq, exponent_inv, exponent_of]
    rw [mk_cons, map_mul, exponent_mul, ih, hletter, exponent_mul, exponent_mul]
    ring

private def abMatrix (f : F →* F) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => exponent i (f (FreeGroup.of j))

private theorem abMatrix_mul (f g : Monoid.End F) :
    abMatrix (f * g) = abMatrix f * abMatrix g := by
  ext i j
  change exponent i (f (g (FreeGroup.of j))) = (abMatrix f * abMatrix g) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, exponent_comp]
  rfl

private def magnitude (f : Monoid.End F) : ℕ := (abMatrix f).det.natAbs

private theorem magnitude_mul (f g : Monoid.End F) :
    magnitude (f * g) = magnitude f * magnitude g := by
  simp only [magnitude, abMatrix_mul, Matrix.det_mul, Int.natAbs_mul]

private theorem magnitude_one : magnitude 1 = 1 := by
  change magnitude (MonoidHom.id F) = 1
  norm_num [magnitude, abMatrix, Matrix.det_fin_two, exponent_of]

private theorem magnitude_stretch (n : ℕ) : magnitude (stretch n) = n + 1 := by
  simp [magnitude, abMatrix, Matrix.det_fin_two, stretch, exponent_pow, exponent_of,
    extra, FreeGroup.lift_apply_of]
  exact Int.natAbs_natCast (n + 1)

private theorem not_finitely_generated (s : Finset (Monoid.End F)) :
    ¬ (∀ f : Monoid.End F, f ∈ Submonoid.closure (s : Set (Monoid.End F)) ↔ Injective f) := by
  intro hs
  obtain ⟨p, hp, hpP⟩ := Nat.exists_infinite_primes (s.sup magnitude + 1)
  have hc : ∀ f ∈ Submonoid.closure (s : Set (Monoid.End F)),
      magnitude f = 0 ∨ ¬ p ∣ magnitude f := by
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem g hg =>
      by_cases hg₀ : magnitude g = 0
      · exact Or.inl hg₀
      · refine Or.inr fun hd => ?_
        have hle : magnitude g ≤ s.sup magnitude := Finset.le_sup hg
        have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hg₀) hd
        omega
    | one => exact Or.inr (magnitude_one ▸ hpP.not_dvd_one)
    | mul f g _ _ hf hg =>
      rw [magnitude_mul]
      rcases hf with hf | hf
      · exact Or.inl (by simp [hf])
      rcases hg with hg | hg
      · exact Or.inl (by simp [hg])
      exact Or.inr (hpP.not_dvd_mul hf hg)
  have h := hc (stretch (p - 1)) ((hs _).mpr (stretch_injective _))
  have he : p - 1 + 1 = p := by have := hpP.two_le; omega
  rw [magnitude_stretch, he] at h
  exact h.elim hpP.ne_zero (fun hn => hn dvd_rfl)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_342181.main := by
  refine ⟨OMA_Helpers.finite_overgroups, ?_, OMA_Helpers.not_finitely_generated⟩
  intro f
  exact ⟨OMA_Helpers.closure_injective f, OMA_Helpers.factor f⟩

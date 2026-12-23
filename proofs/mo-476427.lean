import OMAStatements.S_mo_476427

namespace OMA.P_mo_476427

open OMA.S_mo_476427

/-! ### Part 1: Abelian group lemmas, Čech differential `δ² = 0`, and `Ȟ⁰(𝒰, ℱ) ≅ ℱ(V)` -/

private theorem ab_add_zero (A : AbGroup) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h : A.add (A.neg (A.neg a)) (A.neg a) = A.zero := A.add_left_neg (A.neg a)
  have h1 := congrArg (fun z => A.add z a) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem ab_neg_add (A : AbGroup) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
        A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
  rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
      A.add_left_neg, ab_add_zero, ab_add_zero] at h1
  exact h1.symm

private theorem ab_eq_of_sub_eq_zero (A : AbGroup) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem ab_eq_of_neg_eq (A : AbGroup) {a b : A.carrier} (h : A.neg a = A.neg b) : a = b := by
  have h1 := congrArg A.neg h
  rw [ab_neg_neg, ab_neg_neg] at h1
  exact h1

private theorem abHom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h1 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1

private theorem abHom_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, abHom_zero]
  have h1 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h1
  exact h1

private def abIso_symm {A B : AbGroup} (e : AbIso A B) : AbIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def abIso_trans {A B C : AbGroup} (e₁ : AbIso A B) (e₂ : AbIso B C) : AbIso A C where
  toHom :=
    { toFun := fun a => e₂.toHom.toFun (e₁.toHom.toFun a)
      map_add := fun x y => by rw [e₁.toHom.map_add, e₂.toHom.map_add] }
  invHom :=
    { toFun := fun c => e₁.invHom.toFun (e₂.invHom.toFun c)
      map_add := fun x y => by rw [e₂.invHom.map_add, e₁.invHom.map_add] }
  left_inv := fun a => by dsimp only; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by dsimp only; rw [e₁.right_inv, e₂.right_inv]

private noncomputable def abIso_of_bijective {A B : AbGroup} (f : AbHom A B)
    (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) : AbIso A B where
  toHom := f
  invHom :=
    { toFun := fun b => Classical.choose (hsurj b)
      map_add := fun b₁ b₂ => by
        apply hinj
        rw [f.map_add, Classical.choose_spec (hsurj (B.add b₁ b₂)),
            Classical.choose_spec (hsurj b₁), Classical.choose_spec (hsurj b₂)] }
  left_inv := fun a => hinj _ _ (Classical.choose_spec (hsurj (f.toFun a)))
  right_inv := fun b => Classical.choose_spec (hsurj b)

private noncomputable def abIso_of_surj_same_ker {A B C : AbGroup}
    (f : AbHom A B) (g : AbHom A C)
    (hf_surj : ∀ b, ∃ a, f.toFun a = b)
    (hg_surj : ∀ c, ∃ a, g.toFun a = c)
    (hker : ∀ a, f.toFun a = B.zero ↔ g.toFun a = C.zero) : AbIso B C := by
  have hfg : ∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → g.toFun a₁ = g.toFun a₂ := fun a₁ a₂ h => by
    have h0 : f.toFun (A.add a₁ (A.neg a₂)) = B.zero := by
      rw [f.map_add, abHom_neg, h, ab_add_right_neg]
    have h1 : g.toFun (A.add a₁ (A.neg a₂)) = C.zero := (hker _).mp h0
    rw [g.map_add, abHom_neg] at h1
    exact ab_eq_of_sub_eq_zero C h1
  have hgf : ∀ a₁ a₂, g.toFun a₁ = g.toFun a₂ → f.toFun a₁ = f.toFun a₂ := fun a₁ a₂ h => by
    have h0 : g.toFun (A.add a₁ (A.neg a₂)) = C.zero := by
      rw [g.map_add, abHom_neg, h, ab_add_right_neg]
    have h1 : f.toFun (A.add a₁ (A.neg a₂)) = B.zero := (hker _).mpr h0
    rw [f.map_add, abHom_neg] at h1
    exact ab_eq_of_sub_eq_zero B h1
  refine
    { toHom :=
        { toFun := fun b => g.toFun (Classical.choose (hf_surj b))
          map_add := fun b₁ b₂ => by
            rw [← g.map_add]
            apply hfg
            rw [f.map_add, Classical.choose_spec (hf_surj (B.add b₁ b₂)),
                Classical.choose_spec (hf_surj b₁), Classical.choose_spec (hf_surj b₂)] }
      invHom :=
        { toFun := fun c => f.toFun (Classical.choose (hg_surj c))
          map_add := fun c₁ c₂ => by
            rw [← f.map_add]
            apply hgf
            rw [g.map_add, Classical.choose_spec (hg_surj (C.add c₁ c₂)),
                Classical.choose_spec (hg_surj c₁), Classical.choose_spec (hg_surj c₂)] }
      left_inv := fun b => by
        dsimp only
        have h1 : g.toFun (Classical.choose (hg_surj (g.toFun (Classical.choose (hf_surj b))))) =
            g.toFun (Classical.choose (hf_surj b)) :=
          Classical.choose_spec (hg_surj (g.toFun (Classical.choose (hf_surj b))))
        rw [hgf _ _ h1, Classical.choose_spec (hf_surj b)]
      right_inv := fun c => by
        dsimp only
        have h1 : f.toFun (Classical.choose (hf_surj (f.toFun (Classical.choose (hg_surj c))))) =
            f.toFun (Classical.choose (hg_surj c)) :=
          Classical.choose_spec (hf_surj (f.toFun (Classical.choose (hg_surj c))))
        rw [hfg _ _ h1, Classical.choose_spec (hg_surj c)] }

private theorem altSign_zero (A : AbGroup) (k : Nat) : altSign A k A.zero = A.zero := by
  dsimp only [altSign]
  split
  · rfl
  · exact ab_neg_zero A

private theorem altSign_add (A : AbGroup) (k : Nat) (a b : A.carrier) :
    altSign A k (A.add a b) = A.add (altSign A k a) (altSign A k b) := by
  dsimp only [altSign]
  split
  · rfl
  · exact ab_neg_add A a b

private theorem altSign_neg (A : AbGroup) (k : Nat) (a : A.carrier) :
    altSign A k (A.neg a) = A.neg (altSign A k a) := by
  dsimp only [altSign]
  split
  · rfl
  · rfl

private theorem altSign_cancel_succ (A : AbGroup) (k : Nat) (a : A.carrier) :
    A.add (altSign A k a) (altSign A (k + 1) a) = A.zero := by
  dsimp only [altSign]
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1]
    exact ab_add_right_neg A a
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    exact A.add_left_neg a

private theorem altSum_zero (A : AbGroup) (m : Nat) : altSum A m (fun _ => A.zero) = A.zero := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show A.add (altSum A k (fun _ => A.zero)) (altSign A k A.zero) = A.zero
    rw [ih, altSign_zero, A.zero_add]

private theorem altSum_add (A : AbGroup) (m : Nat) (f g : Fin m → A.carrier) :
    altSum A m (fun i => A.add (f i) (g i)) = A.add (altSum A m f) (altSum A m g) := by
  induction m with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
    show A.add (altSum A k (fun j => A.add (f ⟨j.val, by omega⟩) (g ⟨j.val, by omega⟩)))
               (altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩))) =
         A.add (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
               (A.add (altSum A k (fun j => g ⟨j.val, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)))
    rw [ih, altSign_add, A.add_assoc, ← A.add_assoc (altSum A k (fun j => g ⟨j.val, by omega⟩)),
        A.add_comm (altSum A k (fun j => g ⟨j.val, by omega⟩)), A.add_assoc (altSign A k _),
        ← A.add_assoc]

private theorem altSum_neg (A : AbGroup) (m : Nat) (f : Fin m → A.carrier) :
    altSum A m (fun i => A.neg (f i)) = A.neg (altSum A m f) := by
  induction m with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
    show A.add (altSum A k (fun j => A.neg (f ⟨j.val, by omega⟩)))
               (altSign A k (A.neg (f ⟨k, by omega⟩))) =
         A.neg (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
    rw [ih, altSign_neg, ab_neg_add]

private theorem altSum_altSign (A : AbGroup) (k m : Nat) (f : Fin m → A.carrier) :
    altSum A m (fun i => altSign A k (f i)) = altSign A k (altSum A m f) := by
  dsimp only [altSign]
  split
  · rfl
  · exact altSum_neg A m f

private theorem abHom_altSum {A B : AbGroup} (φ : AbHom A B) (m : Nat) (f : Fin m → A.carrier) :
    φ.toFun (altSum A m f) = altSum B m (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => exact abHom_zero φ
  | succ k ih =>
    show φ.toFun (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩))) =
         B.add (altSum B k (fun j => φ.toFun (f ⟨j.val, by omega⟩))) (altSign B k (φ.toFun (f ⟨k, by omega⟩)))
    rw [φ.map_add, ih]
    congr 1
    dsimp only [altSign]
    split
    · rfl
    · exact abHom_neg φ _

private theorem double_altSum_cancel (A : AbGroup) :
    ∀ (m : Nat) (t : Fin m → Fin (m + 1) → A.carrier),
      (∀ (a b : Nat) (ha : a < m) (hb : b < m), a ≤ b →
        t ⟨a, ha⟩ ⟨b + 1, by omega⟩ = t ⟨b, hb⟩ ⟨a, by omega⟩) →
      altSum A (m + 1) (fun j => altSum A m (fun i => t i j)) = A.zero
  | 0, _, _ => by
    show A.add A.zero (altSign A 0 A.zero) = A.zero
    rw [altSign_zero, A.zero_add]
  | k + 1, t, hsym => by
    show A.add
      (altSum A (k + 1) (fun j =>
        A.add (altSum A k (fun i => t ⟨i.val, by omega⟩ ⟨j.val, by omega⟩))
              (altSign A k (t ⟨k, by omega⟩ ⟨j.val, by omega⟩))))
      (altSign A (k + 1) (altSum A (k + 1) (fun i => t i ⟨k + 1, by omega⟩))) = A.zero
    rw [altSum_add]
    have hih : altSum A (k + 1) (fun j => altSum A k (fun i => t ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)) = A.zero :=
      double_altSum_cancel A k (fun i j => t ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
        (fun a b ha hb hab => hsym a b (by omega) (by omega) hab)
    rw [hih, A.zero_add, altSum_altSign]
    have hfun : (fun i : Fin (k + 1) => t i ⟨k + 1, by omega⟩) =
        (fun j : Fin (k + 1) => t ⟨k, by omega⟩ ⟨j.val, by omega⟩) := by
      funext i
      exact hsym i.val k i.isLt (by omega) (by omega)
    rw [hfun]
    exact altSign_cancel_succ A k _

private theorem cechDiff_comp_zero {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c : (cechCochain F p).carrier) :
    cechDiff F (p + 1) (cechDiff F p c) = (cechCochain F (p + 2)).zero := by
  funext τ
  show altSum (F.sec τ) (p + 3)
    (fun j => (F.resFace j τ).toFun
      (altSum (F.sec (faceSimplex j τ)) (p + 2)
        (fun i => (F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ)))))) =
    (F.sec τ).zero
  have hcomm :
      (fun j : Fin (p + 3) => (F.resFace j τ).toFun
        (altSum (F.sec (faceSimplex j τ)) (p + 2)
          (fun i => (F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ)))))) =
      (fun j : Fin (p + 3) => altSum (F.sec τ) (p + 2)
        (fun i => (F.resFace j τ).toFun
          ((F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ)))))) :=
    funext fun j => abHom_altSum (F.resFace j τ) (p + 2) _
  rw [hcomm]
  apply double_altSum_cancel (F.sec τ) (p + 2)
    (fun i j => (F.resFace j τ).toFun
      ((F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ)))))
  intro a b ha hb hab
  have hrf := F.res_face_face τ a b ha hb hab
    (c (faceSimplex ⟨a, ha⟩ (faceSimplex ⟨b + 1, by omega⟩ τ)))
  have hEq : faceSimplex ⟨a, ha⟩ (faceSimplex ⟨b + 1, by omega⟩ τ) =
      faceSimplex ⟨b, hb⟩ (faceSimplex ⟨a, by omega⟩ τ) := by
    apply Subtype.ext
    funext i
    dsimp only [faceSimplex]
    by_cases hia : i.val < a
    · have hib : i.val < b := by omega
      have hib1 : i.val < b + 1 := by omega
      simp only [dif_pos hia, dif_pos hib, dif_pos hib1]
    · by_cases hib : i.val < b
      · have h1 : i.val + 1 < b + 1 := by omega
        simp only [dif_neg hia, dif_pos hib, dif_pos h1]
      · have h1 : ¬ (i.val + 1 < b + 1) := by omega
        have h2 : ¬ (i.val + 1 < a) := by omega
        simp only [dif_neg hia, dif_neg hib, dif_neg h1, dif_neg h2]
  have hcast_gen : ∀ {s₁ s₂ : StrictMonoFin n p} (h : s₁ = s₂),
      (h ▸ c s₁ : (F.sec s₂).carrier) = c s₂ := by
    intro s₁ s₂ h
    subst h
    rfl
  have hcast := hcast_gen hEq
  rw [hrf, hcast]

private theorem cechDiff_zero {n : Nat} (F : CoverSheaf n) (p : Nat) :
    cechDiff F p (cechCochain F p).zero = (cechCochain F (p + 1)).zero := by
  funext σ
  show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (F.sec (faceSimplex k σ)).zero) =
    (F.sec σ).zero
  have hf : (fun k => (F.resFace k σ).toFun (F.sec (faceSimplex k σ)).zero) = fun _ => (F.sec σ).zero :=
    funext fun k => abHom_zero (F.resFace k σ)
  rw [hf, altSum_zero]

private theorem cechDiff_add {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c₁ c₂ : (cechCochain F p).carrier) :
    cechDiff F p ((cechCochain F p).add c₁ c₂) =
      (cechCochain F (p + 1)).add (cechDiff F p c₁) (cechDiff F p c₂) := by
  funext σ
  show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).add (c₁ _) (c₂ _))) = _
  have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).add (c₁ _) (c₂ _))) =
      fun k => (F.sec σ).add ((F.resFace k σ).toFun (c₁ _)) ((F.resFace k σ).toFun (c₂ _)) :=
    funext fun k => (F.resFace k σ).map_add _ _
  rw [hf, altSum_add]
  rfl

private theorem cechDiff_neg {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c : (cechCochain F p).carrier) :
    cechDiff F p ((cechCochain F p).neg c) = (cechCochain F (p + 1)).neg (cechDiff F p c) := by
  funext σ
  show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).neg (c _))) = _
  have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).neg (c _))) =
      fun k => (F.sec σ).neg ((F.resFace k σ).toFun (c _)) :=
    funext fun k => abHom_neg (F.resFace k σ) _
  rw [hf, altSum_neg]
  rfl

private def globalToCech0Hom {n : Nat} (F : CoverSheaf n) : AbHom F.secGlobal (cechH F 0) where
  toFun := fun x => Quotient.mk (cechSetoid F 0) ⟨fun σ => (F.resGlobal σ).toFun x, by
    funext σ
    show (F.sec σ).add
      ((F.sec σ).add (F.sec σ).zero ((F.resFace ⟨0, by decide⟩ σ).toFun ((F.resGlobal (faceSimplex ⟨0, by decide⟩ σ)).toFun x)))
      ((F.sec σ).neg ((F.resFace ⟨1, by decide⟩ σ).toFun ((F.resGlobal (faceSimplex ⟨1, by decide⟩ σ)).toFun x))) =
      (F.sec σ).zero
    rw [(F.sec σ).zero_add, F.res_global_compat σ x, ab_add_right_neg]⟩
  map_add := fun x y => by
    apply congrArg (Quotient.mk (cechSetoid F 0))
    apply Subtype.ext
    funext σ
    exact (F.resGlobal σ).map_add x y

private noncomputable def cechH0_iso_secGlobal {n : Nat} (F : CoverSheaf n) :
    AbIso (cechH F 0) F.secGlobal := by
  apply abIso_symm
  refine abIso_of_bijective (globalToCech0Hom F) ?_ ?_
  · intro x y h
    have hrel : (cechSetoid F 0).r _ _ := Quotient.exact h
    apply F.sheaf_sep
    intro σ
    have hσ := congrFun hrel σ
    exact ab_eq_of_sub_eq_zero (F.sec σ) hσ
  · intro q
    refine Quotient.inductionOn q fun c => ?_
    have hcompat : ∀ σ : StrictMonoFin n 1,
        (F.resFace ⟨0, by decide⟩ σ).toFun (c.1 (faceSimplex ⟨0, by decide⟩ σ)) =
        (F.resFace ⟨1, by decide⟩ σ).toFun (c.1 (faceSimplex ⟨1, by decide⟩ σ)) := fun σ => by
      have h0 : (F.sec σ).add
          ((F.sec σ).add (F.sec σ).zero ((F.resFace ⟨0, by decide⟩ σ).toFun (c.1 (faceSimplex ⟨0, by decide⟩ σ))))
          ((F.sec σ).neg ((F.resFace ⟨1, by decide⟩ σ).toFun (c.1 (faceSimplex ⟨1, by decide⟩ σ)))) =
          (F.sec σ).zero := congrFun c.2 σ
      rw [(F.sec σ).zero_add] at h0
      exact ab_eq_of_sub_eq_zero (F.sec σ) h0
    rcases F.sheaf_glue c.1 hcompat with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply congrArg (Quotient.mk (cechSetoid F 0))
    apply Subtype.ext
    funext σ
    exact hx σ

/-! ### Part 2: Čech connecting homomorphism, Leray's Theorem, and vanishing above `n` -/

private def cochainMap {n : Nat} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : Nat) :
    AbHom (cechCochain F p) (cechCochain G p) where
  toFun := fun c σ => (φ.mapSec σ).toFun (c σ)
  map_add := fun c₁ c₂ => funext fun σ => (φ.mapSec σ).map_add (c₁ σ) (c₂ σ)

private theorem cechDiff_cochainMap {n : Nat} {F G : CoverSheaf n} (φ : CoverSheafHom F G)
    (p : Nat) (c : (cechCochain F p).carrier) :
    cechDiff G p ((cochainMap φ p).toFun c) = (cochainMap φ (p + 1)).toFun (cechDiff F p c) := by
  funext σ
  show altSum (G.sec σ) (p + 2) (fun k => (G.resFace k σ).toFun ((φ.mapSec _).toFun (c _))) =
       (φ.mapSec σ).toFun (altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c _)))
  rw [abHom_altSum]
  congr 1
  funext k
  exact φ.commFace k σ (c (faceSimplex k σ))

private theorem cechH_eq_zero_iff {n : Nat} (F : CoverSheaf n) (p : Nat) (c : CechCocycle F p) :
    Quotient.mk (cechSetoid F p) c = (cechH F p).zero ↔ IsCechCoboundary F p c.1 := by
  constructor
  · intro h
    have hrel : IsCechCoboundary F p ((cechCochain F p).add c.1 ((cechCochain F p).neg (cechCochain F p).zero)) :=
      Quotient.exact h
    rw [ab_neg_zero, ab_add_zero] at hrel
    exact hrel
  · intro h
    apply Quotient.sound
    show IsCechCoboundary F p ((cechCochain F p).add c.1 ((cechCochain F p).neg (cechCochain F p).zero))
    rw [ab_neg_zero, ab_add_zero]
    exact h

private theorem ses_cochain_exact {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (q : Nat) :
    (∀ x y, (cochainMap ι q).toFun x = (cochainMap ι q).toFun y → x = y) ∧
    (∀ y, (cochainMap π q).toFun y = (cechCochain Q q).zero ↔ ∃ x, (cochainMap ι q).toFun x = y) ∧
    (∀ z, ∃ y, (cochainMap π q).toFun y = z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    funext σ
    exact (hses σ).1 _ _ (congrFun h σ)
  · intro y
    constructor
    · intro h
      have hx : ∀ σ, ∃ x, (ι.mapSec σ).toFun x = y σ := fun σ =>
        ((hses σ).2.1 (y σ)).mp (congrFun h σ)
      exact ⟨fun σ => Classical.choose (hx σ), funext fun σ => Classical.choose_spec (hx σ)⟩
    · rintro ⟨x, rfl⟩
      funext σ
      exact ((hses σ).2.1 ((ι.mapSec σ).toFun (x σ))).mpr ⟨x σ, rfl⟩
  · intro z
    have hy : ∀ σ, ∃ y, (π.mapSec σ).toFun y = z σ := fun σ => (hses σ).2.2 (z σ)
    exact ⟨fun σ => Classical.choose (hy σ), funext fun σ => Classical.choose_spec (hy σ)⟩

private theorem connecting_well_defined {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (p : Nat) (z₁ z₂ : CechCocycle Q p) (hz : (cechSetoid Q p).r z₁ z₂)
    (y₁ y₂ : (cechCochain I p).carrier)
    (hy₁ : (cochainMap π p).toFun y₁ = z₁.1)
    (hy₂ : (cochainMap π p).toFun y₂ = z₂.1)
    (x₁ x₂ : CechCocycle F (p + 1))
    (hx₁ : (cochainMap ι (p + 1)).toFun x₁.1 = cechDiff I p y₁)
    (hx₂ : (cochainMap ι (p + 1)).toFun x₂.1 = cechDiff I p y₂) :
    (cechSetoid F (p + 1)).r x₁ x₂ := by
  have h1 := ses_cochain_exact ι π hses p
  have h2 := ses_cochain_exact ι π hses (p + 1)
  cases p with
  | zero =>
    have hdiff_z : (cechCochain Q 0).add z₁.1 ((cechCochain Q 0).neg z₂.1) = (cechCochain Q 0).zero := hz
    have hπ0 : (cochainMap π 0).toFun ((cechCochain I 0).add y₁ ((cechCochain I 0).neg y₂)) =
        (cechCochain Q 0).zero := by
      rw [(cochainMap π 0).map_add, abHom_neg, hy₁, hy₂, hdiff_z]
    rcases (h1.2.1 _).mp hπ0 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply h2.1
    rw [← cechDiff_cochainMap ι 0 u, hu, cechDiff_add, cechDiff_neg, ← hx₁, ← hx₂,
        (cochainMap ι 1).map_add, abHom_neg]
  | succ q =>
    rcases hz with ⟨w, hw⟩
    have h0 := ses_cochain_exact ι π hses q
    rcases h0.2.2 w with ⟨v, hv⟩
    let d := (cechCochain I (q + 1)).add
      ((cechCochain I (q + 1)).add y₁ ((cechCochain I (q + 1)).neg y₂))
      ((cechCochain I (q + 1)).neg (cechDiff I q v))
    have hπd : (cochainMap π (q + 1)).toFun d = (cechCochain Q (q + 1)).zero := by
      dsimp only [d]
      rw [(cochainMap π (q + 1)).map_add, (cochainMap π (q + 1)).map_add, abHom_neg, abHom_neg,
          hy₁, hy₂, ← cechDiff_cochainMap π q v, hv, hw, ab_add_right_neg]
    rcases (h1.2.1 d).mp hπd with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply h2.1
    rw [← cechDiff_cochainMap ι (q + 1) u, hu]
    dsimp only [d]
    rw [cechDiff_add, cechDiff_add, cechDiff_neg, cechDiff_neg, cechDiff_comp_zero I q v,
        ab_neg_zero, ab_add_zero, ← hx₁, ← hx₂, (cochainMap ι (q + 2)).map_add, abHom_neg]

private noncomputable def cechConnecting {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (p : Nat) : AbHom (cechH Q p) (cechH F (p + 1)) := by
  have liftCocycle : ∀ z : CechCocycle Q p,
      ∃ (y : (cechCochain I p).carrier) (x : CechCocycle F (p + 1)),
        (cochainMap π p).toFun y = z.1 ∧ (cochainMap ι (p + 1)).toFun x.1 = cechDiff I p y := fun z => by
    have h1 := ses_cochain_exact ι π hses p
    have h2 := ses_cochain_exact ι π hses (p + 1)
    have h3 := ses_cochain_exact ι π hses (p + 2)
    rcases h1.2.2 z.1 with ⟨y, hy⟩
    have hπδ : (cochainMap π (p + 1)).toFun (cechDiff I p y) = (cechCochain Q (p + 1)).zero := by
      rw [← cechDiff_cochainMap π p y, hy, z.2]
    rcases (h2.2.1 _).mp hπδ with ⟨x, hx⟩
    have hxcoc : cechDiff F (p + 1) x = (cechCochain F (p + 2)).zero := by
      apply h3.1
      rw [← cechDiff_cochainMap ι (p + 1) x, hx, cechDiff_comp_zero I p y, abHom_zero]
    exact ⟨y, ⟨x, hxcoc⟩, hy, hx⟩
  let rawMap : CechCocycle Q p → CechCocycle F (p + 1) :=
    fun z => Classical.choose (Classical.choose_spec (liftCocycle z))
  have rawSpec : ∀ z : CechCocycle Q p,
      ∃ y, (cochainMap π p).toFun y = z.1 ∧ (cochainMap ι (p + 1)).toFun (rawMap z).1 = cechDiff I p y :=
    fun z => ⟨Classical.choose (liftCocycle z), Classical.choose_spec (Classical.choose_spec (liftCocycle z))⟩
  refine
    { toFun := Quotient.lift (s := cechSetoid Q p)
        (fun z => Quotient.mk (cechSetoid F (p + 1)) (rawMap z))
        (fun z₁ z₂ hz => by
          rcases rawSpec z₁ with ⟨y₁, hy₁, hx₁⟩
          rcases rawSpec z₂ with ⟨y₂, hy₂, hx₂⟩
          exact Quotient.sound (connecting_well_defined ι π hses p z₁ z₂ hz y₁ y₂ hy₁ hy₂ _ _ hx₁ hx₂))
      map_add := fun a b => Quotient.inductionOn₂ a b fun z₁ z₂ => by
        rcases rawSpec z₁ with ⟨y₁, hy₁, hx₁⟩
        rcases rawSpec z₂ with ⟨y₂, hy₂, hx₂⟩
        let z12 : CechCocycle Q p := ⟨(cechCochain Q p).add z₁.1 z₂.1, by
          rw [cechDiff_add, z₁.2, z₂.2, (cechCochain Q (p + 1)).zero_add]⟩
        rcases rawSpec z12 with ⟨y12, hy12, hx12⟩
        let xsum : CechCocycle F (p + 1) := ⟨(cechCochain F (p + 1)).add (rawMap z₁).1 (rawMap z₂).1, by
          rw [cechDiff_add, (rawMap z₁).2, (rawMap z₂).2, (cechCochain F (p + 2)).zero_add]⟩
        apply Quotient.sound
        refine connecting_well_defined ι π hses p z12 z12 ((cechSetoid Q p).refl z12)
          y12 ((cechCochain I p).add y₁ y₂) hy12 ?_ (rawMap z12) xsum hx12 ?_
        · rw [(cochainMap π p).map_add, hy₁, hy₂]
        · rw [(cochainMap ι (p + 1)).map_add, hx₁, hx₂, cechDiff_add] }

private theorem cechConnecting_eval {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (p : Nat) (z : CechCocycle Q p) (y : (cechCochain I p).carrier) (x : CechCocycle F (p + 1))
    (hy : (cochainMap π p).toFun y = z.1)
    (hx : (cochainMap ι (p + 1)).toFun x.1 = cechDiff I p y) :
    (cechConnecting ι π hses p).toFun (Quotient.mk (cechSetoid Q p) z) =
      Quotient.mk (cechSetoid F (p + 1)) x := by
  dsimp only [cechConnecting]
  apply Quotient.sound
  have hspec := Classical.choose_spec (Classical.choose_spec
    (show ∃ (y0 : (cechCochain I p).carrier) (x0 : CechCocycle F (p + 1)),
        (cochainMap π p).toFun y0 = z.1 ∧ (cochainMap ι (p + 1)).toFun x0.1 = cechDiff I p y0 from
      ⟨y, x, hy, hx⟩))
  exact connecting_well_defined ι π hses p z z ((cechSetoid Q p).refl z)
    _ y hspec.1 hy _ x hspec.2 hx

private theorem cechConnecting_surj {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (p : Nat)
    (hI : ∀ x : (cechH I (p + 1)).carrier, x = (cechH I (p + 1)).zero) :
    ∀ xq : (cechH F (p + 1)).carrier, ∃ zq, (cechConnecting ι π hses p).toFun zq = xq := by
  intro xq
  refine Quotient.inductionOn xq fun x => ?_
  have h2 := ses_cochain_exact ι π hses (p + 1)
  let ix : CechCocycle I (p + 1) := ⟨(cochainMap ι (p + 1)).toFun x.1, by
    rw [cechDiff_cochainMap ι (p + 1) x.1, x.2, abHom_zero]⟩
  have hcb : IsCechCoboundary I (p + 1) ix.1 :=
    (cechH_eq_zero_iff I (p + 1) ix).mp (hI (Quotient.mk (cechSetoid I (p + 1)) ix))
  rcases hcb with ⟨y, hy⟩
  let z : CechCocycle Q p := ⟨(cochainMap π p).toFun y, by
    rw [cechDiff_cochainMap π p y, hy]
    exact (h2.2.1 _).mpr ⟨x.1, rfl⟩⟩
  refine ⟨Quotient.mk (cechSetoid Q p) z, ?_⟩
  exact cechConnecting_eval ι π hses p z y x rfl hy.symm

private theorem cechConnecting_ker_iff {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (p : Nat) (z : CechCocycle Q p) :
    (cechConnecting ι π hses p).toFun (Quotient.mk (cechSetoid Q p) z) = (cechH F (p + 1)).zero ↔
      ∃ y : CechCocycle I p, (cochainMap π p).toFun y.1 = z.1 := by
  have h1 := ses_cochain_exact ι π hses p
  have h2 := ses_cochain_exact ι π hses (p + 1)
  have h3 := ses_cochain_exact ι π hses (p + 2)
  constructor
  · intro h0
    rcases h1.2.2 z.1 with ⟨y, hy⟩
    have hπδ : (cochainMap π (p + 1)).toFun (cechDiff I p y) = (cechCochain Q (p + 1)).zero := by
      rw [← cechDiff_cochainMap π p y, hy, z.2]
    rcases (h2.2.1 _).mp hπδ with ⟨x, hx⟩
    have hxcoc : cechDiff F (p + 1) x = (cechCochain F (p + 2)).zero := by
      apply h3.1
      rw [← cechDiff_cochainMap ι (p + 1) x, hx, cechDiff_comp_zero I p y, abHom_zero]
    let xc : CechCocycle F (p + 1) := ⟨x, hxcoc⟩
    rw [cechConnecting_eval ι π hses p z y xc hy hx] at h0
    rcases (cechH_eq_zero_iff F (p + 1) xc).mp h0 with ⟨u, hu⟩
    let y' := (cechCochain I p).add y ((cechCochain I p).neg ((cochainMap ι p).toFun u))
    have hy'coc : cechDiff I p y' = (cechCochain I (p + 1)).zero := by
      dsimp only [y']
      rw [cechDiff_add, cechDiff_neg, cechDiff_cochainMap ι p u, hu, hx, ab_add_right_neg]
    have hy'π : (cochainMap π p).toFun y' = z.1 := by
      dsimp only [y']
      have hπu : (cochainMap π p).toFun ((cochainMap ι p).toFun u) = (cechCochain Q p).zero :=
        (h1.2.1 _).mpr ⟨u, rfl⟩
      rw [(cochainMap π p).map_add, abHom_neg, hy, hπu, ab_neg_zero, ab_add_zero]
    exact ⟨⟨y', hy'coc⟩, hy'π⟩
  · rintro ⟨y, hy⟩
    let x0 : CechCocycle F (p + 1) := ⟨(cechCochain F (p + 1)).zero, cechDiff_zero F (p + 1)⟩
    have hx0 : (cochainMap ι (p + 1)).toFun x0.1 = cechDiff I p y.1 := by
      rw [abHom_zero, y.2]
    rw [cechConnecting_eval ι π hses p z y.1 x0 hy hx0]
    rfl

private theorem leray_theorem {n : Nat} (T : CohomTheory n) :
    ∀ (p : Nat) (F : T.Obj), T.IsAcyclic F →
      Nonempty (AbIso (cechH (T.toSheaf F) p) (T.H p F))
  | 0, F, _ =>
    ⟨abIso_trans (cechH0_iso_secGlobal (T.toSheaf F)) (abIso_symm (T.H0_iso F))⟩
  | 1, F, hF => by
    rcases T.efface F hF with ⟨I, Q, ι, π, _, hI_cech, hses, ⟨δ₀, hδ₀_ker, hδ₀_surj⟩, _⟩
    let δ_cech : AbHom (T.toSheaf Q).secGlobal (cechH (T.toSheaf F) 1) :=
      { toFun := fun q => (cechConnecting ι π hses 0).toFun ((globalToCech0Hom (T.toSheaf Q)).toFun q)
        map_add := fun q₁ q₂ => by
          rw [(globalToCech0Hom (T.toSheaf Q)).map_add, (cechConnecting ι π hses 0).map_add] }
    have hsurj : ∀ x, ∃ q, δ_cech.toFun q = x := fun x => by
      rcases cechConnecting_surj ι π hses 0 (hI_cech 0) x with ⟨zq, hzq⟩
      let eQ := cechH0_iso_secGlobal (T.toSheaf Q)
      refine ⟨eQ.toHom.toFun zq, ?_⟩
      dsimp only [δ_cech]
      have hback : (globalToCech0Hom (T.toSheaf Q)).toFun (eQ.toHom.toFun zq) = zq :=
        eQ.left_inv zq
      rw [hback, hzq]
    have hker : ∀ q, δ_cech.toFun q = (cechH (T.toSheaf F) 1).zero ↔ δ₀.toFun q = (T.H 1 F).zero := by
      intro q
      rw [hδ₀_ker q]
      dsimp only [δ_cech, globalToCech0Hom]
      refine (cechConnecting_ker_iff ι π hses 0 _).trans ?_
      constructor
      · rintro ⟨y, hy⟩
        have hcompat : ∀ σ : StrictMonoFin n 1,
            ((T.toSheaf I).resFace ⟨0, by decide⟩ σ).toFun (y.1 (faceSimplex ⟨0, by decide⟩ σ)) =
            ((T.toSheaf I).resFace ⟨1, by decide⟩ σ).toFun (y.1 (faceSimplex ⟨1, by decide⟩ σ)) := fun σ => by
          have h0 : ((T.toSheaf I).sec σ).add
              (((T.toSheaf I).sec σ).add ((T.toSheaf I).sec σ).zero
                (((T.toSheaf I).resFace ⟨0, by decide⟩ σ).toFun (y.1 (faceSimplex ⟨0, by decide⟩ σ))))
              (((T.toSheaf I).sec σ).neg
                (((T.toSheaf I).resFace ⟨1, by decide⟩ σ).toFun (y.1 (faceSimplex ⟨1, by decide⟩ σ)))) =
              ((T.toSheaf I).sec σ).zero := congrFun y.2 σ
          rw [((T.toSheaf I).sec σ).zero_add] at h0
          exact ab_eq_of_sub_eq_zero ((T.toSheaf I).sec σ) h0
        rcases (T.toSheaf I).sheaf_glue y.1 hcompat with ⟨s, hs⟩
        refine ⟨s, (T.toSheaf Q).sheaf_sep _ _ fun σ => ?_⟩
        rw [π.commGlobal σ s, hs σ]
        exact congrFun hy σ
      · rintro ⟨s, hs⟩
        let y : CechCocycle (T.toSheaf I) 0 := ⟨fun σ => ((T.toSheaf I).resGlobal σ).toFun s, by
          funext σ
          show ((T.toSheaf I).sec σ).add
            (((T.toSheaf I).sec σ).add ((T.toSheaf I).sec σ).zero
              (((T.toSheaf I).resFace ⟨0, by decide⟩ σ).toFun
                (((T.toSheaf I).resGlobal (faceSimplex ⟨0, by decide⟩ σ)).toFun s)))
            (((T.toSheaf I).sec σ).neg
              (((T.toSheaf I).resFace ⟨1, by decide⟩ σ).toFun
                (((T.toSheaf I).resGlobal (faceSimplex ⟨1, by decide⟩ σ)).toFun s))) =
            ((T.toSheaf I).sec σ).zero
          rw [((T.toSheaf I).sec σ).zero_add, (T.toSheaf I).res_global_compat σ s, ab_add_right_neg]⟩
        refine ⟨y, funext fun σ => ?_⟩
        show (π.mapSec σ).toFun (((T.toSheaf I).resGlobal σ).toFun s) = ((T.toSheaf Q).resGlobal σ).toFun q
        rw [← π.commGlobal σ s, hs]
    exact ⟨abIso_of_surj_same_ker δ_cech δ₀ hsurj hδ₀_surj hker⟩
  | p + 2, F, hF => by
    rcases T.efface F hF with ⟨I, Q, ι, π, hQ, hI_cech, hses, _, hH_shift⟩
    have hsurj := cechConnecting_surj ι π hses (p + 1) (hI_cech (p + 1))
    have hinj : ∀ a b, (cechConnecting ι π hses (p + 1)).toFun a =
        (cechConnecting ι π hses (p + 1)).toFun b → a = b := fun a b h => by
      have h0 : (cechConnecting ι π hses (p + 1)).toFun
          ((cechH (T.toSheaf Q) (p + 1)).add a ((cechH (T.toSheaf Q) (p + 1)).neg b)) =
          (cechH (T.toSheaf F) (p + 2)).zero := by
        rw [(cechConnecting ι π hses (p + 1)).map_add, abHom_neg, h, ab_add_right_neg]
      have hzero : (cechH (T.toSheaf Q) (p + 1)).add a ((cechH (T.toSheaf Q) (p + 1)).neg b) =
          (cechH (T.toSheaf Q) (p + 1)).zero := by
        revert h0
        refine Quotient.inductionOn ((cechH (T.toSheaf Q) (p + 1)).add a ((cechH (T.toSheaf Q) (p + 1)).neg b))
          fun z hz => ?_
        rcases (cechConnecting_ker_iff ι π hses (p + 1) z).mp hz with ⟨y, hy⟩
        have hycb : IsCechCoboundary (T.toSheaf I) (p + 1) y.1 :=
          (cechH_eq_zero_iff (T.toSheaf I) (p + 1) y).mp
            (hI_cech p (Quotient.mk (cechSetoid (T.toSheaf I) (p + 1)) y))
        rcases hycb with ⟨w, hw⟩
        refine (cechH_eq_zero_iff (T.toSheaf Q) (p + 1) z).mpr ⟨(cochainMap π p).toFun w, ?_⟩
        rw [cechDiff_cochainMap π p w, hw, hy]
      exact ab_eq_of_sub_eq_zero (cechH (T.toSheaf Q) (p + 1)) hzero
    let eConn : AbIso (cechH (T.toSheaf Q) (p + 1)) (cechH (T.toSheaf F) (p + 2)) :=
      abIso_of_bijective (cechConnecting ι π hses (p + 1)) hinj hsurj
    rcases leray_theorem T (p + 1) Q hQ with ⟨eIH⟩
    rcases hH_shift p with ⟨eShift⟩
    exact ⟨abIso_trans (abIso_symm eConn) (abIso_trans eIH eShift)⟩

private theorem strictMonoFin_le {n p : Nat} (σ : StrictMonoFin n p) : p ≤ n := by
  have hge : ∀ (k : Nat) (hk : k < p + 1), k ≤ (σ.1 ⟨k, hk⟩).val := fun k => by
    induction k with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := σ.2 ⟨j, by omega⟩ ⟨j + 1, hj⟩ (show j < j + 1 by omega)
      omega
  have hp := hge p (by omega)
  have hlt := (σ.1 ⟨p, by omega⟩).isLt
  omega

private theorem cechH_vanish_above {n p : Nat} (F : CoverSheaf n) (hp : p > n)
    (x : (cechH F p).carrier) : x = (cechH F p).zero := by
  refine Quotient.inductionOn x fun c => ?_
  apply congrArg (Quotient.mk (cechSetoid F p))
  apply Subtype.ext
  funext σ
  exact False.elim (by have := strictMonoFin_le σ; omega)

/-! ### Part 4: Explicit Čech cohomology of `pr₁* 𝒪_{ℙ¹}(d)` on `ℙ¹ × 𝔸ᵐ` -/

private def ringAbGroup (A : CommRing) : AbGroup where
  carrier := A.carrier
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  add_left_neg := A.add_left_neg

private theorem ring_add_zero (A : CommRing) (a : A.carrier) : A.add a A.zero = a :=
  ab_add_zero (ringAbGroup A) a

private theorem ring_neg_zero (A : CommRing) : A.neg A.zero = A.zero :=
  ab_neg_zero (ringAbGroup A)

private theorem ring_neg_neg (A : CommRing) (a : A.carrier) : A.neg (A.neg a) = a :=
  ab_neg_neg (ringAbGroup A) a

private theorem cechDiffP1_neg1_inj (A : CommRing) (f₁ : PolyNonneg A) (g₁ : PolyNonpos A)
    (f₂ : PolyNonneg A) (g₂ : PolyNonpos A)
    (h : cechDiffP1 A (-1) f₁ g₁ = cechDiffP1 A (-1) f₂ g₂) : f₁ = f₂ ∧ g₁ = g₂ := by
  let G := ringAbGroup A
  have hk : ∀ k : Int,
      A.add (g₁.1.1 (k - (-1))) (A.neg (f₁.1.1 k)) = A.add (g₂.1.1 (k - (-1))) (A.neg (f₂.1.1 k)) :=
    fun k => congrFun (congrArg Subtype.val h) k
  constructor
  · apply Subtype.ext; apply Subtype.ext; funext k
    by_cases hkn : k < 0
    · rw [f₁.2 k hkn, f₂.2 k hkn]
    · have hg1 : g₁.1.1 (k - (-1)) = A.zero := g₁.2 (k - (-1)) (by omega)
      have hg2 : g₂.1.1 (k - (-1)) = A.zero := g₂.2 (k - (-1)) (by omega)
      have h1 := hk k
      rw [hg1, hg2, A.zero_add, A.zero_add] at h1
      exact ab_eq_of_neg_eq G h1
  · apply Subtype.ext; apply Subtype.ext; funext j
    by_cases hjp : 0 < j
    · rw [g₁.2 j hjp, g₂.2 j hjp]
    · have h1 := hk (j - 1)
      have hsub : j - 1 - (-1) = j := by omega
      have hf1 : f₁.1.1 (j - 1) = A.zero := f₁.2 (j - 1) (by omega)
      have hf2 : f₂.1.1 (j - 1) = A.zero := f₂.2 (j - 1) (by omega)
      rw [hsub, hf1, hf2, ring_neg_zero A, ring_add_zero A, ring_add_zero A] at h1
      exact h1

private theorem cechDiffP1_neg1_surj (A : CommRing) (h : FinSuppInt A) :
    ∃ f g, cechDiffP1 A (-1) f g = h := by
  let G := ringAbGroup A
  rcases h.2 with ⟨N, hN⟩
  let f : PolyNonneg A :=
    ⟨⟨fun k => if k < 0 then A.zero else A.neg (h.1 k),
      ⟨N, fun k hk => by
        dsimp only
        split
        · rfl
        · rw [hN k hk]; exact ring_neg_zero A⟩⟩,
     fun k hk => by dsimp only; rw [if_pos hk]⟩
  let g : PolyNonpos A :=
    ⟨⟨fun k => if 0 < k then A.zero else h.1 (k - 1),
      ⟨N + 1, fun k hk => by
        dsimp only
        split
        · rfl
        · exact hN (k - 1) (by omega)⟩⟩,
     fun k hk => by dsimp only; rw [if_pos hk]⟩
  refine ⟨f, g, Subtype.ext (funext fun k => ?_)⟩
  dsimp only [cechDiffP1, f, g]
  by_cases hkn : k < 0
  · have h1 : ¬ (0 < k - (-1)) := by omega
    have h2 : k - (-1) - 1 = k := by omega
    rw [if_neg h1, if_pos hkn, h2, ring_neg_zero A, ring_add_zero A]
  · have h1 : 0 < k - (-1) := by omega
    rw [if_pos h1, if_neg hkn, A.zero_add, ring_neg_neg A]

private theorem cechDiffP1_zero_surj (A : CommRing) (h : FinSuppInt A) :
    ∃ f g, cechDiffP1 A 0 f g = h := by
  let G := ringAbGroup A
  rcases h.2 with ⟨N, hN⟩
  let f : PolyNonneg A :=
    ⟨⟨fun k => if k < 0 then A.zero else A.neg (h.1 k),
      ⟨N, fun k hk => by
        dsimp only
        split
        · rfl
        · rw [hN k hk]; exact ring_neg_zero A⟩⟩,
     fun k hk => by dsimp only; rw [if_pos hk]⟩
  let g : PolyNonpos A :=
    ⟨⟨fun k => if 0 ≤ k then A.zero else h.1 k,
      ⟨N, fun k hk => by
        dsimp only
        split
        · rfl
        · exact hN k hk⟩⟩,
     fun k hk => by dsimp only; rw [if_pos (by omega : 0 ≤ k)]⟩
  refine ⟨f, g, Subtype.ext (funext fun k => ?_)⟩
  dsimp only [cechDiffP1, f, g]
  have hk0 : k - 0 = k := by omega
  rw [hk0]
  by_cases hkn : k < 0
  · have h1 : ¬ (0 ≤ k) := by omega
    rw [if_neg h1, if_pos hkn, ring_neg_zero A, ring_add_zero A]
  · have h1 : 0 ≤ k := by omega
    rw [if_pos h1, if_neg hkn, A.zero_add, ring_neg_neg A]

private theorem cechDiffP1_zero_ker (A : CommRing) :
    ∃ (φ : A.carrier → { p : PolyNonneg A × PolyNonpos A //
         cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ })
      (ψ : { p : PolyNonneg A × PolyNonpos A //
         cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } → A.carrier),
      (∀ a, ψ (φ a) = a) ∧ (∀ x, φ (ψ x) = x) := by
  let G := ringAbGroup A
  let constF : A.carrier → PolyNonneg A := fun a =>
    ⟨⟨fun k => if k = 0 then a else A.zero,
      ⟨0, fun k hk => by dsimp only; rw [if_neg (by omega)]⟩⟩,
     fun k hk => by dsimp only; rw [if_neg (by omega)]⟩
  let constG : A.carrier → PolyNonpos A := fun a =>
    ⟨⟨fun k => if k = 0 then a else A.zero,
      ⟨0, fun k hk => by dsimp only; rw [if_neg (by omega)]⟩⟩,
     fun k hk => by dsimp only; rw [if_neg (by omega)]⟩
  let φ : A.carrier → { p : PolyNonneg A × PolyNonpos A //
      cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } := fun a =>
    ⟨(constF a, constG a), Subtype.ext (funext fun k => by
      dsimp only [cechDiffP1, constF, constG]
      have hk0 : k - 0 = k := by omega
      rw [hk0]
      split
      · exact ab_add_right_neg G a
      · rw [ring_neg_zero A, A.zero_add])⟩
  let ψ : { p : PolyNonneg A × PolyNonpos A //
      cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } → A.carrier :=
    fun x => x.1.1.1.1 0
  refine ⟨φ, ψ, fun a => rfl, fun x => ?_⟩
  rcases x with ⟨⟨f, g⟩, hfg⟩
  have hk : ∀ k : Int, A.add (g.1.1 k) (A.neg (f.1.1 k)) = A.zero := fun k => by
    have h1 := congrFun (congrArg Subtype.val hfg) k
    have hk0 : k - 0 = k := by omega
    dsimp only [cechDiffP1] at h1
    rw [hk0] at h1
    exact h1
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext; apply Subtype.ext; funext k
    dsimp only [φ, ψ, constF]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, hk0]
    · rw [if_neg hk0]
      by_cases hkn : k < 0
      · exact (f.2 k hkn).symm
      · have hkp : 0 < k := by omega
        have h1 := hk k
        rw [g.2 k hkp, A.zero_add] at h1
        have h2 : A.neg (f.1.1 k) = A.neg A.zero := by rw [h1, ring_neg_zero A]
        exact (ab_eq_of_neg_eq G h2).symm
  · apply Subtype.ext; apply Subtype.ext; funext k
    dsimp only [φ, ψ, constG]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, hk0]
      exact (ab_eq_of_sub_eq_zero G (hk 0)).symm
    · rw [if_neg hk0]
      by_cases hkp : 0 < k
      · exact (g.2 k hkp).symm
      · have hkn : k < 0 := by omega
        have h1 := hk k
        rw [f.2 k hkn, ring_neg_zero A, ring_add_zero A] at h1
        exact h1.symm

private theorem cechDiffP1_neg2_inj (A : CommRing) (f₁ : PolyNonneg A) (g₁ : PolyNonpos A)
    (f₂ : PolyNonneg A) (g₂ : PolyNonpos A)
    (h : cechDiffP1 A (-2) f₁ g₁ = cechDiffP1 A (-2) f₂ g₂) : f₁ = f₂ ∧ g₁ = g₂ := by
  let G := ringAbGroup A
  have hk : ∀ k : Int,
      A.add (g₁.1.1 (k - (-2))) (A.neg (f₁.1.1 k)) = A.add (g₂.1.1 (k - (-2))) (A.neg (f₂.1.1 k)) :=
    fun k => congrFun (congrArg Subtype.val h) k
  constructor
  · apply Subtype.ext; apply Subtype.ext; funext k
    by_cases hkn : k < 0
    · rw [f₁.2 k hkn, f₂.2 k hkn]
    · have hg1 : g₁.1.1 (k - (-2)) = A.zero := g₁.2 (k - (-2)) (by omega)
      have hg2 : g₂.1.1 (k - (-2)) = A.zero := g₂.2 (k - (-2)) (by omega)
      have h1 := hk k
      rw [hg1, hg2, A.zero_add, A.zero_add] at h1
      exact ab_eq_of_neg_eq G h1
  · apply Subtype.ext; apply Subtype.ext; funext j
    by_cases hjp : 0 < j
    · rw [g₁.2 j hjp, g₂.2 j hjp]
    · have h1 := hk (j - 2)
      have hsub : j - 2 - (-2) = j := by omega
      have hf1 : f₁.1.1 (j - 2) = A.zero := f₁.2 (j - 2) (by omega)
      have hf2 : f₂.1.1 (j - 2) = A.zero := f₂.2 (j - 2) (by omega)
      rw [hsub, hf1, hf2, ring_neg_zero A, ring_add_zero A, ring_add_zero A] at h1
      exact h1

private theorem cechDiffP1_neg2_im (A : CommRing) (h : FinSuppInt A) :
    (∃ f g, cechDiffP1 A (-2) f g = h) ↔ h.1 (-1) = A.zero := by
  let G := ringAbGroup A
  constructor
  · rintro ⟨f, g, rfl⟩
    dsimp only [cechDiffP1]
    have hf : f.1.1 (-1) = A.zero := f.2 (-1) (by omega)
    have hg : g.1.1 (-1 - (-2)) = A.zero := g.2 (-1 - (-2)) (by omega)
    rw [hf, hg, ring_neg_zero A, A.zero_add]
  · intro hm1
    rcases h.2 with ⟨N, hN⟩
    let f : PolyNonneg A :=
      ⟨⟨fun k => if k < 0 then A.zero else A.neg (h.1 k),
        ⟨N, fun k hk => by
          dsimp only
          split
          · rfl
          · rw [hN k hk]; exact ring_neg_zero A⟩⟩,
       fun k hk => by dsimp only; rw [if_pos hk]⟩
    let g : PolyNonpos A :=
      ⟨⟨fun k => if 0 < k then A.zero else h.1 (k - 2),
        ⟨N + 2, fun k hk => by
          dsimp only
          split
          · rfl
          · exact hN (k - 2) (by omega)⟩⟩,
       fun k hk => by dsimp only; rw [if_pos hk]⟩
    refine ⟨f, g, Subtype.ext (funext fun k => ?_)⟩
    dsimp only [cechDiffP1, f, g]
    by_cases hkn : k < 0
    · by_cases hkm1 : k = -1
      · subst hkm1
        have h1 : 0 < (-1 : Int) - (-2) := by omega
        rw [if_pos h1, if_pos hkn, ring_neg_zero A, A.zero_add, hm1]
      · have h1 : ¬ (0 < k - (-2)) := by omega
        have h2 : k - (-2) - 2 = k := by omega
        rw [if_neg h1, if_pos hkn, h2, ring_neg_zero A, ring_add_zero A]
    · have h1 : 0 < k - (-2) := by omega
      rw [if_pos h1, if_neg hkn, A.zero_add, ring_neg_neg A]

end OMA.P_mo_476427

theorem OMA.solution : type_of% @OMA.S_mo_476427.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n F
    exact ⟨OMA.P_mo_476427.cechDiff_comp_zero F, ⟨OMA.P_mo_476427.cechH0_iso_secGlobal F⟩⟩
  · intro n T F hF
    refine ⟨fun p => OMA.P_mo_476427.leray_theorem T p F hF, fun p hp x => ?_⟩
    rcases OMA.P_mo_476427.leray_theorem T p F hF with ⟨e⟩
    have h0 : e.invHom.toFun x = (OMA.S_mo_476427.cechH (T.toSheaf F) p).zero :=
      OMA.P_mo_476427.cechH_vanish_above (T.toSheaf F) hp (e.invHom.toFun x)
    have h1 := congrArg e.toHom.toFun h0
    rw [e.right_inv, OMA.P_mo_476427.abHom_zero] at h1
    exact h1
  · intro k n m V p hp
    rcases p.proj_nonzero with ⟨i, hi⟩
    exact ⟨i, hp, hi⟩
  · intro A
    exact ⟨⟨OMA.P_mo_476427.cechDiffP1_neg1_inj A, OMA.P_mo_476427.cechDiffP1_neg1_surj A⟩,
           ⟨OMA.P_mo_476427.cechDiffP1_zero_surj A, OMA.P_mo_476427.cechDiffP1_zero_ker A⟩,
           ⟨OMA.P_mo_476427.cechDiffP1_neg2_inj A, OMA.P_mo_476427.cechDiffP1_neg2_im A⟩⟩

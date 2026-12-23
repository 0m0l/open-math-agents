import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R1

/-!
Three-element congruence fibers satisfy Equation255.
New finite-block argument and formalization for this submission.
Uses the merged structural lemmas of R1 and R1.H2.R1.
Source: lefttosolve2/open-math-agents main, Apache-2.0.
-/

/- Finite three-point block obstruction for Equation 677. -/

namespace E677FiberThree

def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def points3 : List (Fin 3) := [0,1,2]

def rows3 : List ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
    (Fin 3 × Fin 3 × Fin 3)) :=
  perms3.flatMap fun p => perms3.flatMap fun q => perms3.map fun r => (p,q,r)

def app3 (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

def row3
    (t : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3 × Fin 3)) (i : Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  match i.val with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

def tab3
    (t : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3 × Fin 3)) (i j : Fin 3) : Fin 3 := app3 (row3 t i) j

def pack3 (F : Fin 3 → Fin 3 → Fin 3) :=
  ((F 0 0,F 0 1,F 0 2),(F 1 0,F 1 1,F 1 2),(F 2 0,F 2 1,F 2 2))

def admissible3
    (F : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3 × Fin 3)) : Bool :=
  (F.1 != F.2.1) && (F.1 != F.2.2) && (F.2.1 != F.2.2) &&
  points3.all (fun x => points3.all (fun y => points3.all (fun z =>
    (y == z) || !(tab3 F y x == x && tab3 F z x == x)))) &&
  !(points3.all (fun x => points3.any (fun y => tab3 F y x == x)))

def rowOk3
    (F G : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3 × Fin 3)) (x : Fin 3) (p : Fin 3 × Fin 3 × Fin 3) : Bool :=
  points3.all (fun y =>
    tab3 F y (app3 p (tab3 G (tab3 F y x) y)) == x)

def compatible3
    (F G : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3 × Fin 3)) : Bool :=
  points3.all (fun x => perms3.any (fun p => rowOk3 F G x p))

def rigid3
    (F G : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3 × Fin 3)) : Bool :=
  points3.any (fun a => points3.all (fun y => perms3.all (fun p =>
    !rowOk3 F G y p || points3.all (fun x => app3 p (tab3 G x a) == x))))

def chunk3 (p : Fin 3 × Fin 3 × Fin 3) : Bool :=
  perms3.all (fun q => perms3.all (fun r =>
    !admissible3 (p,q,r) || rows3.all (fun G =>
      !compatible3 (p,q,r) G || rigid3 (p,q,r) G)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1500 in
theorem chunk_certificate_0 : chunk3 (0,1,2) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1500 in
theorem chunk_certificate_1 : chunk3 (0,2,1) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1500 in
theorem chunk_certificate_2 : chunk3 (1,0,2) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1500 in
theorem chunk_certificate_3 : chunk3 (1,2,0) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1500 in
theorem chunk_certificate_4 : chunk3 (2,0,1) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1500 in
theorem chunk_certificate_5 : chunk3 (2,1,0) = true := by
  decide +kernel

theorem block_certificate
    (p q r : Fin 3 × Fin 3 × Fin 3)
    (hp : p ∈ perms3) (hq : q ∈ perms3) (hr : r ∈ perms3) :
    (!admissible3 (p,q,r) || rows3.all (fun G =>
      !compatible3 (p,q,r) G || rigid3 (p,q,r) G)) = true := by
  have hh : perms3.all chunk3 = true := by
    simp only [perms3, List.all_cons, List.all_nil, chunk_certificate_0,
      chunk_certificate_1, chunk_certificate_2, chunk_certificate_3,
      chunk_certificate_4, chunk_certificate_5, Bool.true_and]
  exact (List.all_eq_true.mp ((List.all_eq_true.mp
    ((List.all_eq_true.mp hh) p hp)) q hq)) r hr

lemma mem_points3 (x : Fin 3) : x ∈ points3 := by
  fin_cases x <;> decide

lemma app_pack_row3 (f : Fin 3 → Fin 3) (x : Fin 3) :
    app3 (f 0,f 1,f 2) x = f x := by
  fin_cases x <;> rfl

lemma tab_pack3 (F : Fin 3 → Fin 3 → Fin 3) (x y : Fin 3) :
    tab3 (pack3 F) x y = F x y := by
  fin_cases x <;> fin_cases y <;> rfl

lemma perm_mem3 (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    (f 0,f 1,f 2) ∈ perms3 := by
  have h01 : f 0 ≠ f 1 := fun h => by have := hf h; omega
  have h02 : f 0 ≠ f 2 := fun h => by have := hf h; omega
  have h12 : f 1 ≠ f 2 := fun h => by have := hf h; omega
  generalize h0 : f 0 = a at h01 h02 ⊢
  generalize h1 : f 1 = b at h01 h12 ⊢
  generalize h2 : f 2 = c at h02 h12 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [perms3]

lemma pack_mem3 (F : Fin 3 → Fin 3 → Fin 3)
    (hF : ∀ x, Function.Injective (F x)) : pack3 F ∈ rows3 := by
  simp only [rows3, List.mem_flatMap, List.mem_map]
  exact ⟨_, perm_mem3 _ (hF 0), _, perm_mem3 _ (hF 1),
    _, perm_mem3 _ (hF 2), rfl⟩

lemma local_rigidity
    (F G H : Fin 3 → Fin 3 → Fin 3)
    (hF : ∀ x, Function.Injective (F x))
    (hG : ∀ x, Function.Injective (G x))
    (hH : ∀ x, Function.Injective (H x))
    (hfaith : Function.Injective F)
    (hfix : ∀ x y z, F y x = x → F z x = x → y = z)
    (hlocal : ∀ x y, F y (H x (G (F y x) y)) = x)
    (hbad : ¬ ∀ x, ∃ y, F y x = x) :
    ∃ a, ∀ x y, H y (G x a) = x := by
  have htuple : ∀ i j, i ≠ j →
      (F i 0,F i 1,F i 2) ≠ (F j 0,F j 1,F j 2) := by
    intro i j hij he
    apply hij
    apply hfaith
    funext z
    have hh := congrArg (fun p => app3 p z) he
    simpa only [app_pack_row3] using hh
  have ha : admissible3 (pack3 F) = true := by
    simp only [admissible3, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    refine ⟨⟨⟨⟨htuple 0 1 (by decide), htuple 0 2 (by decide)⟩,
      htuple 1 2 (by decide)⟩, ?_⟩, ?_⟩
    · apply List.all_eq_true.mpr
      intro x hx
      apply List.all_eq_true.mpr
      intro y hy
      apply List.all_eq_true.mpr
      intro z hz
      rw [Bool.or_eq_true]
      by_cases he : y = z
      · exact Or.inl (beq_iff_eq.mpr he)
      · right
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro hh
        simp only [Bool.and_eq_true, beq_iff_eq, tab_pack3] at hh
        exact he (hfix x y z hh.1 hh.2)
    · apply Bool.eq_false_iff.mpr
      intro hh
      apply hbad
      intro x
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hh) x (mem_points3 x))
      refine ⟨y, ?_⟩
      simpa only [beq_iff_eq, tab_pack3] using hxy
  have hr : ∀ y, rowOk3 (pack3 F) (pack3 G) y (H y 0,H y 1,H y 2) = true := by
    intro y
    apply List.all_eq_true.mpr
    intro z hz
    simp only [tab_pack3, app_pack_row3, beq_iff_eq]
    exact hlocal y z
  have hc : compatible3 (pack3 F) (pack3 G) = true := by
    apply List.all_eq_true.mpr
    intro y hy
    exact List.any_eq_true.mpr ⟨_, perm_mem3 _ (hH y), hr y⟩
  have hcert := block_certificate (F 0 0,F 0 1,F 0 2)
    (F 1 0,F 1 1,F 1 2) (F 2 0,F 2 1,F 2 2)
    (perm_mem3 _ (hF 0)) (perm_mem3 _ (hF 1)) (perm_mem3 _ (hF 2))
  change (!admissible3 (pack3 F) || rows3.all (fun G =>
    !compatible3 (pack3 F) G || rigid3 (pack3 F) G)) = true at hcert
  simp only [ha, Bool.not_true, Bool.false_or] at hcert
  have hgcert := (List.all_eq_true.mp hcert) (pack3 G) (pack_mem3 G hG)
  simp only [hc, Bool.not_true, Bool.false_or] at hgcert
  obtain ⟨a, ha', hall⟩ := List.any_eq_true.mp hgcert
  refine ⟨a, ?_⟩
  intro x y
  have hh := (List.all_eq_true.mp ((List.all_eq_true.mp hall) y (mem_points3 y)))
    (H y 0,H y 1,H y 2) (perm_mem3 _ (hH y))
  simp only [hr y, Bool.not_true, Bool.false_or] at hh
  have hxy := (List.all_eq_true.mp hh) x (mem_points3 x)
  simpa only [beq_iff_eq, app_pack_row3, tab_pack3] using hxy

lemma local_fixed
    (F G H P R : Fin 3 → Fin 3 → Fin 3)
    (hF : ∀ x, Function.Injective (F x))
    (hG : ∀ x, Function.Injective (G x))
    (hH : ∀ x, Function.Injective (H x))
    (hP : ∀ x, Function.Injective (P x))
    (hR : ∀ x, Function.Injective (R x))
    (hfaith : Function.Injective F)
    (hfix : ∀ x y z, F y x = x → F z x = x → y = z)
    (hlocal : ∀ x y, F y (H x (G (F y x) y)) = x)
    (hdiag : ∀ x y, H y (G x (R (P y x) y)) = x) :
    ∀ x, ∃ y, F y x = x := by
  by_contra hb
  obtain ⟨a, ha⟩ := local_rigidity F G H hF hG hH hfaith hfix hlocal hb
  have heq : ∀ x y, R (P y x) y = a := by
    intro x y
    exact hG x (hH y ((hdiag x y).trans (ha x y).symm))
  have hconst : ∀ z y, R z y = a := by
    intro z y
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp (hP y)) z
    rw [← hx]
    exact heq x y
  have h01 : (0 : Fin 3) = 1 := hR 0 ((hconst 0 0).trans (hconst 0 1).symm)
  omega

end E677FiberThree

/-
Transport of the three-element fiber obstruction to the required extension statement.
The imported structural lemmas are from the merged main reduction by steph4n-gh.
License: Apache-2.0.
-/

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

private theorem threeFiberLift
    (localGood : ∀ F G H P R : Fin 3 → Fin 3 → Fin 3,
      (∀ y, Function.Injective (F y)) →
      (∀ y, Function.Injective (G y)) →
      (∀ y, Function.Injective (H y)) →
      (∀ y, Function.Injective (P y)) →
      (∀ y, Function.Injective (R y)) →
      Function.Injective F →
      (∀ x y z, F y x = x → F z x = x → y = z) →
      (∀ x y, F y (H x (G (F y x) y)) = x) →
      (∀ x y, H y (G x (R (P y x) y)) = x) →
      ∀ x, ∃ y, F y x = x) :
    OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R1.H1 := by
  intro M _ _ h677 r hc _ _ hq _ hcard _ _ hfaith a
  classical
  let C := {v : M // r.r v a}
  let A := {v : M // r.r v ((a ◇ a) ◇ a)}
  let B := {v : M // r.r v (a ◇ ((a ◇ a) ◇ a))}
  let S := {v : M // r.r v (a ◇ a)}
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype S := Fintype.ofFinite S
  let eC : C ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hcard a)
  let eA : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hcard ((a ◇ a) ◇ a))
  let eB : B ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hcard (a ◇ ((a ◇ a) ◇ a)))
  let eS : S ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hcard (a ◇ a))
  have hab : r.r (a ◇ (a ◇ ((a ◇ a) ◇ a))) a := by
    simpa only [← h677 a a] using r.refl a
  let fOp : A → C → C := fun u v =>
    ⟨u.val ◇ v.val, r.trans (hc _ _ _ _ u.property v.property) (r.symm (hq a))⟩
  let gOp : C → A → B := fun u v =>
    ⟨u.val ◇ v.val, hc _ _ _ _ u.property v.property⟩
  let hOp : C → B → C := fun u v =>
    ⟨u.val ◇ v.val, r.trans (hc _ _ _ _ u.property v.property) hab⟩
  let pOp : C → C → S := fun u v =>
    ⟨u.val ◇ v.val, hc _ _ _ _ u.property v.property⟩
  let rOp : S → C → A := fun u v =>
    ⟨u.val ◇ v.val, hc _ _ _ _ u.property v.property⟩
  let F : Fin 3 → Fin 3 → Fin 3 := fun i j => eC (fOp (eA.symm i) (eC.symm j))
  let G : Fin 3 → Fin 3 → Fin 3 := fun i j => eB (gOp (eC.symm i) (eA.symm j))
  let H : Fin 3 → Fin 3 → Fin 3 := fun i j => eC (hOp (eC.symm i) (eB.symm j))
  let P : Fin 3 → Fin 3 → Fin 3 := fun i j => eS (pOp (eC.symm i) (eC.symm j))
  let R : Fin 3 → Fin 3 → Fin 3 := fun i j => eA (rOp (eS.symm i) (eC.symm j))
  have hF : ∀ y, Function.Injective (F y) := by
    intro y i j hij
    apply eC.symm.injective
    apply Subtype.ext
    apply left_injective h677 (eA.symm y).val
    have hh := congrArg (fun k => (eC.symm k).val) hij
    simpa only [F, fOp, Equiv.symm_apply_apply] using hh
  have hG : ∀ y, Function.Injective (G y) := by
    intro y i j hij
    apply eA.symm.injective
    apply Subtype.ext
    apply left_injective h677 (eC.symm y).val
    have hh := congrArg (fun k => (eB.symm k).val) hij
    simpa only [G, gOp, Equiv.symm_apply_apply] using hh
  have hH : ∀ y, Function.Injective (H y) := by
    intro y i j hij
    apply eB.symm.injective
    apply Subtype.ext
    apply left_injective h677 (eC.symm y).val
    have hh := congrArg (fun k => (eC.symm k).val) hij
    simpa only [H, hOp, Equiv.symm_apply_apply] using hh
  have hP : ∀ y, Function.Injective (P y) := by
    intro y i j hij
    apply eC.symm.injective
    apply Subtype.ext
    apply left_injective h677 (eC.symm y).val
    have hh := congrArg (fun k => (eS.symm k).val) hij
    simpa only [P, pOp, Equiv.symm_apply_apply] using hh
  have hR : ∀ y, Function.Injective (R y) := by
    intro y i j hij
    apply eC.symm.injective
    apply Subtype.ext
    apply left_injective h677 (eS.symm y).val
    have hh := congrArg (fun k => (eA.symm k).val) hij
    simpa only [R, rOp, Equiv.symm_apply_apply] using hh
  have hFaith : Function.Injective F := by
    intro i j hij
    apply eA.symm.injective
    apply Subtype.ext
    apply hfaith a _ _ (eA.symm i).property (eA.symm j).property
    intro v hv
    have hh := congrArg (fun k => (eC.symm k).val) (congrFun hij (eC ⟨v, hv⟩))
    simpa only [F, fOp, Equiv.symm_apply_apply] using hh
  have hUnique : ∀ x i j, F i x = x → F j x = x → i = j := by
    intro x i j hi hj
    apply eA.symm.injective
    apply Subtype.ext
    have hi' : (eA.symm i).val ◇ (eC.symm x).val = (eC.symm x).val := by
      have hh := congrArg (fun k => (eC.symm k).val) hi
      simpa only [F, fOp, Equiv.symm_apply_apply] using hh
    have hj' : (eA.symm j).val ◇ (eC.symm x).val = (eC.symm x).val := by
      have hh := congrArg (fun k => (eC.symm k).val) hj
      simpa only [F, fOp, Equiv.symm_apply_apply] using hh
    exact (diagonal_preimage h677 hi').trans (diagonal_preimage h677 hj').symm
  have hFirst : ∀ x y, F y (H x (G (F y x) y)) = x := by
    intro x y
    apply eC.symm.injective
    apply Subtype.ext
    simpa only [F, G, H, fOp, gOp, hOp, Equiv.symm_apply_apply]
      using (h677 (eC.symm x).val (eA.symm y).val).symm
  have hSecond : ∀ x y, H y (G x (R (P y x) y)) = x := by
    intro x y
    apply eC.symm.injective
    apply Subtype.ext
    simpa only [P, R, G, H, pOp, rOp, gOp, hOp, Equiv.symm_apply_apply]
      using (h677 (eC.symm x).val (eC.symm y).val).symm
  obtain ⟨y, hy⟩ := localGood F G H P R hF hG hH hP hR hFaith hUnique hFirst hSecond
    (eC ⟨a, r.refl a⟩)
  have hfix : (eA.symm y).val ◇ a = a := by
    have hh := congrArg (fun k => (eC.symm k).val) hy
    simpa only [F, fOp, Equiv.symm_apply_apply] using hh
  rw [diagonal_preimage h677 hfix] at hfix
  exact hfix.symm

theorem OMA.solution : OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R1.H1 := by
  exact threeFiberLift E677FiberThree.local_fixed

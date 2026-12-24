import OMAStatements.S_mo_42293
import Mathlib

namespace OMA.P_mo_42293

open OMA.S_mo_42293

private def stateMask (s : Fin 6 → Bool) : Fin 64 :=
  ⟨(if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) +
   (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0),
   by split_ifs <;> omega⟩

private def maskState (m : Fin 64) (i : Fin 6) : Bool :=
  (m.1 / 2 ^ i.1) % 2 == 1

private lemma maskState_stateMask (s : Fin 6 → Bool) : maskState (stateMask s) = s := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) / 2 ^ i.1) % 2 == 1) =
    match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 := by decide
  funext i
  have h := hbit (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) i
  fin_cases i <;> simpa [maskState, stateMask] using h

private lemma stateMask_maskState (m : Fin 64) : stateMask (maskState m) = m := by
  apply Fin.ext
  have hm := m.2
  simp only [stateMask, maskState]
  have h0 := (show ∀ n : Nat, n < 64 →
    (if (n / 1) % 2 == 1 then 1 else 0) + (if (n / 2) % 2 == 1 then 2 else 0) +
    (if (n / 4) % 2 == 1 then 4 else 0) + (if (n / 8) % 2 == 1 then 8 else 0) +
    (if (n / 16) % 2 == 1 then 16 else 0) + (if (n / 32) % 2 == 1 then 32 else 0) = n by decide) m.1 hm
  simpa using h0

private def loopTable : Fin 64 → Nat :=
  ![4, 3, 3, 2, 3, 2, 2, 1, 3, 2, 2, 1, 2, 1, 1, 2, 3, 2, 2, 1, 2, 3, 1, 2, 2, 1, 3, 2, 1, 2, 2, 3, 3, 2, 2, 1, 2, 1, 3, 2, 2, 3, 1, 2, 1, 2, 2, 3, 2, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]

private def lblTable : Fin 64 → List (Fin 12) :=
  ![[0,1,2,3,1,2,0,3,3,2,0,1],
    [0,1,1,3,1,1,0,3,3,1,0,1],
    [0,1,2,0,1,2,0,0,0,2,0,1],
    [0,1,1,0,1,1,0,0,0,1,0,1],
    [0,1,0,3,1,0,0,3,3,0,0,1],
    [0,0,0,3,0,0,0,3,3,0,0,0],
    [0,1,0,0,1,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,2,1,1,2,0,1,1,2,0,1],
    [0,1,1,1,1,1,0,1,1,1,0,1],
    [0,0,2,0,0,2,0,0,0,2,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,1,1,0,0,1,1,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,2,2,2,0,2,0,2,2,0,0],
    [0,0,2,3,0,2,0,3,3,2,0,0],
    [0,0,0,3,0,0,0,3,3,0,0,0],
    [0,0,2,0,0,2,0,0,0,2,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,3,0,0,0,3,3,0,0,0],
    [0,1,0,3,0,1,0,3,3,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,1,0],
    [0,0,2,0,0,2,0,0,0,2,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,2,1,1,2,1,0,1,2,1,0],
    [0,1,1,1,1,1,1,0,1,1,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,1,0],
    [0,1,1,1,1,1,1,0,1,1,1,0],
    [0,1,2,2,2,1,2,0,2,2,1,0],
    [0,1,2,2,1,2,0,2,2,2,0,1],
    [0,1,1,1,1,1,0,1,1,1,0,1],
    [0,1,0,0,1,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,1,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,3,1,0,3,0,0,3,0,1],
    [0,0,0,3,0,0,3,0,0,3,0,0],
    [0,1,1,1,1,1,0,1,1,1,0,1],
    [0,1,2,1,2,1,0,1,2,1,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,2,0,2,0,0,0,2,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,2,0,2,0,0,0,2,0,0,0],
    [0,0,0,3,0,0,3,0,0,3,0,0],
    [0,0,2,3,2,0,3,0,2,3,0,0],
    [0,0,2,2,0,2,0,2,2,2,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,1,0,1,1,0,0,1,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,1,0],
    [0,0,0,3,0,0,3,0,0,3,0,0],
    [0,1,0,3,0,1,3,0,0,3,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,2,0,2,0,0,0,2,0,0,0],
    [0,1,1,1,1,1,1,0,1,1,1,0],
    [0,1,2,1,2,1,1,0,2,1,1,0],
    [0,1,1,0,1,1,0,0,1,0,1,0],
    [0,1,2,0,2,1,0,0,2,0,1,0],
    [0,1,1,3,1,1,3,0,1,3,1,0],
    [0,1,2,3,2,1,3,0,2,3,1,0]]

private def parTable : Fin 64 → List (Fin 12) :=
  ![[0,1,2,3,1,2,0,3,3,2,0,1],
    [0,1,9,3,11,1,0,3,3,5,0,1],
    [0,1,2,8,1,2,10,0,7,2,0,1],
    [0,1,9,8,11,1,10,0,7,5,0,1],
    [0,1,9,3,1,10,0,3,3,6,0,1],
    [0,5,9,3,2,10,0,3,3,6,0,1],
    [0,1,5,8,1,10,3,0,7,2,0,1],
    [0,5,9,8,11,10,3,0,7,6,0,1],
    [0,1,2,8,1,2,0,11,4,2,0,1],
    [0,1,9,7,2,1,0,11,3,5,0,1],
    [0,11,2,6,1,2,10,0,3,2,0,7],
    [0,11,9,6,8,1,10,0,3,5,0,7],
    [0,1,9,8,1,10,0,11,4,6,0,1],
    [0,5,9,8,2,10,0,11,4,6,0,1],
    [0,11,5,8,1,10,9,0,4,2,0,7],
    [0,11,2,8,2,10,9,0,4,2,0,7],
    [0,10,2,3,11,2,0,3,3,2,6,0],
    [0,10,4,3,11,1,0,3,3,2,6,0],
    [0,4,2,8,11,2,3,0,7,2,1,0],
    [0,10,4,8,11,9,3,0,7,2,6,0],
    [0,4,9,3,11,2,0,3,3,6,1,0],
    [0,1,9,3,11,1,0,3,3,6,1,0],
    [0,4,9,8,11,10,3,0,7,6,1,0],
    [0,1,4,8,11,1,3,0,7,2,1,0],
    [0,10,2,7,1,2,0,11,3,2,6,0],
    [0,10,9,7,8,1,0,11,3,5,6,0],
    [0,1,2,8,1,2,10,0,4,2,1,0],
    [0,1,9,6,2,1,10,0,3,5,1,0],
    [0,10,9,7,8,2,0,11,3,6,5,0],
    [0,1,9,7,2,1,0,11,3,6,1,0],
    [0,1,5,8,1,10,3,0,4,2,1,0],
    [0,1,2,8,2,1,9,0,4,2,1,0],
    [0,1,2,9,1,2,0,8,2,5,0,1],
    [0,1,4,9,11,1,0,3,2,5,0,1],
    [0,1,8,6,1,2,10,0,7,3,0,1],
    [0,11,8,6,2,9,10,0,7,3,0,4],
    [0,1,5,9,1,10,0,3,2,6,0,1],
    [0,5,8,9,11,10,0,3,7,6,0,1],
    [0,1,8,3,1,10,3,0,7,3,0,1],
    [0,5,8,3,2,10,3,0,7,3,0,1],
    [0,1,8,7,1,2,0,11,4,3,0,1],
    [0,1,2,9,2,1,0,11,2,5,0,1],
    [0,11,8,6,1,9,10,0,4,3,0,7],
    [0,11,2,6,2,1,10,0,2,3,0,7],
    [0,11,5,9,8,10,0,3,2,6,0,7],
    [0,5,2,9,2,10,0,3,2,6,0,1],
    [0,11,5,3,1,10,3,0,2,3,0,7],
    [0,11,2,3,2,10,3,0,2,3,0,7],
    [0,10,2,9,11,2,0,8,2,5,6,0],
    [0,10,4,9,11,1,0,8,2,5,6,0],
    [0,4,8,9,11,2,10,0,7,5,1,0],
    [0,1,8,9,11,1,10,0,7,5,1,0],
    [0,4,8,9,11,10,0,3,7,6,1,0],
    [0,1,4,9,11,1,0,3,2,6,1,0],
    [0,4,8,3,11,2,3,0,7,3,1,0],
    [0,1,8,3,11,1,3,0,7,3,1,0],
    [0,10,8,7,1,9,0,11,4,3,6,0],
    [0,10,2,7,2,1,0,11,2,3,6,0],
    [0,1,8,6,1,2,10,0,4,3,1,0],
    [0,1,2,9,2,1,10,0,2,5,1,0],
    [0,1,8,9,1,10,0,11,4,6,1,0],
    [0,1,2,9,2,1,0,11,2,6,1,0],
    [0,1,8,3,1,10,3,0,4,3,1,0],
    [0,1,2,3,2,1,3,0,2,3,1,0]]

private def rnkTable : Fin 64 → List Nat :=
  ![[0,0,0,0,1,1,1,1,1,1,1,1],
    [0,0,3,0,2,1,1,1,1,2,1,1],
    [0,0,0,3,1,1,2,1,2,1,1,1],
    [0,0,3,3,2,1,2,1,2,2,1,1],
    [0,0,3,0,1,2,1,1,1,2,1,1],
    [0,3,3,0,4,2,1,1,1,2,1,4],
    [0,0,3,3,1,2,4,1,2,4,1,1],
    [0,3,6,3,5,2,4,1,2,5,1,4],
    [0,0,0,3,1,1,1,2,2,1,1,1],
    [0,0,3,3,4,1,1,2,4,2,1,1],
    [0,3,0,3,4,1,2,1,4,1,1,2],
    [0,3,6,3,5,4,2,1,4,5,1,2],
    [0,0,3,3,1,2,1,2,2,2,1,1],
    [0,3,3,6,4,2,1,5,5,2,1,4],
    [0,3,3,6,4,2,5,1,5,4,1,2],
    [0,3,0,3,1,2,2,1,2,1,1,2],
    [0,3,0,0,2,1,1,1,1,1,2,1],
    [0,3,3,0,2,4,1,1,1,4,2,1],
    [0,3,0,3,2,1,4,1,2,1,4,1],
    [0,6,3,3,2,5,4,1,2,4,5,1],
    [0,3,3,0,2,4,1,1,1,2,4,1],
    [0,0,3,0,2,1,1,1,1,2,1,1],
    [0,3,6,3,2,5,4,1,2,5,4,1],
    [0,0,3,3,2,1,4,1,2,4,1,1],
    [0,3,0,3,4,1,1,2,4,1,2,1],
    [0,3,6,3,5,4,1,2,4,5,2,1],
    [0,0,0,3,1,1,2,1,2,1,1,1],
    [0,0,3,3,4,1,2,1,4,2,1,1],
    [0,6,3,3,5,4,1,2,4,2,5,1],
    [0,0,3,3,4,1,1,2,4,2,1,1],
    [0,0,3,3,1,2,4,1,2,4,1,1],
    [0,0,0,3,1,1,2,1,2,1,1,1],
    [0,0,0,3,1,1,1,2,1,2,1,1],
    [0,0,3,3,2,1,1,4,4,2,1,1],
    [0,0,3,3,1,4,2,1,2,4,1,1],
    [0,6,3,3,4,5,2,1,2,4,1,5],
    [0,0,3,3,1,2,1,4,4,2,1,1],
    [0,3,6,3,5,2,1,4,5,2,1,4],
    [0,0,3,0,1,2,1,1,2,1,1,1],
    [0,3,3,0,4,2,1,1,2,1,1,4],
    [0,0,3,3,1,4,1,2,2,4,1,1],
    [0,0,0,3,1,1,1,2,1,2,1,1],
    [0,3,6,3,4,5,2,1,5,4,1,2],
    [0,3,0,3,1,4,2,1,1,4,1,2],
    [0,6,3,3,5,2,1,4,4,2,1,5],
    [0,3,0,3,1,2,1,4,1,2,1,4],
    [0,3,3,0,4,2,1,1,4,1,1,2],
    [0,3,0,0,1,2,1,1,1,1,1,2],
    [0,3,0,3,2,1,1,2,1,2,2,1],
    [0,3,3,6,2,4,1,5,4,5,2,1],
    [0,3,3,6,2,4,5,1,2,5,4,1],
    [0,0,3,3,2,1,2,1,2,2,1,1],
    [0,3,6,3,2,5,1,4,5,2,4,1],
    [0,0,3,3,2,1,1,4,4,2,1,1],
    [0,3,3,0,2,4,1,1,2,1,4,1],
    [0,0,3,0,2,1,1,1,2,1,1,1],
    [0,3,6,3,4,5,1,2,5,4,2,1],
    [0,3,0,3,1,4,1,2,1,4,2,1],
    [0,0,3,3,1,4,2,1,2,4,1,1],
    [0,0,0,3,1,1,2,1,1,2,1,1],
    [0,0,3,3,1,2,1,2,2,2,1,1],
    [0,0,0,3,1,1,1,2,1,2,1,1],
    [0,0,3,0,1,2,1,1,2,1,1,1],
    [0,0,0,0,1,1,1,1,1,1,1,1]]

private def lblFn (m : Fin 64) (x : Fin 12) : Fin 12 := (lblTable m).getD x.1 0
private def parFn (m : Fin 64) (x : Fin 12) : Fin 12 := (parTable m).getD x.1 0
private def rnkFn (m : Fin 64) (x : Fin 12) : Nat := (rnkTable m).getD x.1 0

private def adjBool (m : Fin 64) (x y : Fin 12) : Bool :=
  (List.finRange 6).any fun i =>
    let p := if maskState m i then (borrCross i).bSmooth else (borrCross i).aSmooth
    (x == p.1.1 && y == p.1.2) || (x == p.1.2 && y == p.1.1) ||
    (x == p.2.1 && y == p.2.2) || (x == p.2.2 && y == p.2.1)

private lemma adjBool_iff (s : Fin 6 → Bool) (x y : Fin 12) :
    adjBool (stateMask s) x y = true ↔ smoothAdj s x y := by
  simp only [adjBool, smoothAdj, maskState_stateMask, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

private lemma cert_edge : ∀ m : Fin 64, ∀ i : Fin 6,
    let p := if maskState m i then (borrCross i).bSmooth else (borrCross i).aSmooth
    lblFn m p.1.1 = lblFn m p.1.2 ∧ lblFn m p.2.1 = lblFn m p.2.2 := by
  decide

private lemma cert_par : ∀ m : Fin 64, ∀ x : Fin 12,
    x = lblFn m x ∨ (adjBool m x (parFn m x) = true ∧ rnkFn m (parFn m x) < rnkFn m x) := by
  decide

private lemma cert_card : ∀ m : Fin 64,
    (Finset.univ.image (lblFn m)).card = loopTable m := by
  decide

private lemma stateLoops_eq (s : Fin 6 → Bool) : stateLoops s = loopTable (stateMask s) := by
  set m := stateMask s
  have hfwd : ∀ x y : Fin 12, Relation.ReflTransGen (smoothAdj s) x y → lblFn m x = lblFn m y := by
    intro x y h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨i, hi⟩
      have he := cert_edge m i
      simp only [m, maskState_stateMask] at he
      have hbc_eq : lblFn m b = lblFn m c := by
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he.1
        · exact he.1.symm
        · exact he.2
        · exact he.2.symm
      exact ih.trans hbc_eq
  have hreach_lbl : ∀ x : Fin 12, Relation.ReflTransGen (smoothAdj s) x (lblFn m x) := by
    intro x
    have hstrong : ∀ k : Nat, ∀ x : Fin 12, rnkFn m x = k →
        Relation.ReflTransGen (smoothAdj s) x (lblFn m x) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hx
        rcases cert_par m x with heq | ⟨hadj, hlt⟩
        · rw [← heq]
        · have hadj' : smoothAdj s x (parFn m x) := (adjBool_iff s x (parFn m x)).mp hadj
          have hpl : lblFn m x = lblFn m (parFn m x) := hfwd x (parFn m x) (Relation.ReflTransGen.single hadj')
          rw [hpl]
          exact Relation.ReflTransGen.head hadj' (ih (rnkFn m (parFn m x)) (hx ▸ hlt) (parFn m x) rfl)
    exact hstrong (rnkFn m x) x rfl
  have hsym : ∀ a b, smoothAdj s a b → smoothAdj s b a := by
    rintro a b ⟨i, hi⟩; exact ⟨i, by tauto⟩
  have hrev : ∀ a b : Fin 12, Relation.ReflTransGen (smoothAdj s) a b →
      Relation.ReflTransGen (smoothAdj s) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact Relation.ReflTransGen.head (hsym _ _ hab) ih
  have hiff : ∀ x y : Fin 12, Relation.ReflTransGen (smoothAdj s) x y ↔ lblFn m x = lblFn m y := by
    intro x y
    constructor
    · exact hfwd x y
    · intro heq
      have h1 := hreach_lbl x
      have h2 := hreach_lbl y
      rw [← heq] at h2
      exact Relation.ReflTransGen.trans h1 (hrev _ _ h2)
  unfold stateLoops
  dsimp only
  have hcard_eq : ∀ (r : Setoid (Fin 12)) (d : DecidableRel r.r),
      (∀ x y, r.r x y ↔ lblFn m x = lblFn m y) →
      @Fintype.card (Quotient r) (@Quotient.fintype _ _ r d) = (Finset.univ.image (lblFn m)).card := by
    intro r d hr
    letI : DecidableRel r.r := d
    let e : Quotient r ≃ Finset.univ.image (lblFn m) :=
      { toFun := Quotient.lift (fun x => ⟨lblFn m x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
          (fun x y hxy => Subtype.ext ((hr x y).mp hxy))
        invFun := fun y => Quotient.mk r y.1
        left_inv := Quotient.ind fun x => Quotient.sound ((hr (lblFn m x) x).mpr
          (hfwd x (lblFn m x) (hreach_lbl x)).symm)
        right_inv := fun ⟨y, hy⟩ => by
          rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
          apply Subtype.ext
          exact (hfwd x (lblFn m x) (hreach_lbl x)).symm }
    rw [Fintype.card_congr e, Fintype.card_coe]
  let r0 : Setoid (Fin 12) :=
    ⟨Relation.ReflTransGen (smoothAdj s),
     ⟨fun _ => Relation.ReflTransGen.refl, fun h => hrev _ _ h, fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩⟩
  exact (hcard_eq r0 (Classical.decRel r0.r) hiff).trans (cert_card m)

private def aCount (m : Fin 64) : Int :=
  (Finset.univ.filter (fun i : Fin 6 => maskState m i = false)).card

private def aCountFast (m : Fin 64) : Int :=
  (if m.1 % 2 == 0 then 1 else 0) + (if (m.1 / 2) % 2 == 0 then 1 else 0) +
  (if (m.1 / 4) % 2 == 0 then 1 else 0) + (if (m.1 / 8) % 2 == 0 then 1 else 0) +
  (if (m.1 / 16) % 2 == 0 then 1 else 0) + (if (m.1 / 32) % 2 == 0 then 1 else 0)

private lemma aCount_eq_fast (m : Fin 64) : aCount m = aCountFast m := by
  have hcard : ∀ S : Finset (Fin 6), (S.card : Int) = ∑ i : Fin 6, if i ∈ S then (1 : Int) else 0 := by
    intro S; simp
  rw [aCount, hcard, Fin.sum_univ_six]
  have hbit : ∀ k : Nat, ((k % 2 == 1) = false) ↔ (k % 2 == 0) := fun k => by
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, aCountFast, maskState,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl,
    pow_zero, pow_one, Nat.reducePow, Nat.div_one, hbit]

private def termCoeff (m : Fin 64) (exp : Int) : Int :=
  let sh : Int := aCountFast m - (6 - aCountFast m)
  match loopTable m with
  | 1 => if exp = sh then 1 else 0
  | 2 => (if exp = sh + 2 then -1 else 0) + (if exp = sh - 2 then -1 else 0)
  | 3 => (if exp = sh + 4 then 1 else 0) + (if exp = sh then 2 else 0) + (if exp = sh - 4 then 1 else 0)
  | 4 => (if exp = sh + 6 then -1 else 0) + (if exp = sh + 2 then -3 else 0) +
         (if exp = sh - 2 then -3 else 0) + (if exp = sh - 6 then -1 else 0)
  | _ => 0

private def sumChunk (q : Fin 8) (exp : Int) : Int :=
  ∑ r : Fin 8, termCoeff ⟨8 * q.1 + r.1, by omega⟩ exp

private def totalCoeff (exp : Int) : Int := ∑ q : Fin 8, sumChunk q exp

private lemma totalCoeff_eq_sum (exp : Int) :
    ∑ m : Fin 64, termCoeff m exp = totalCoeff exp := by
  unfold totalCoeff sumChunk
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv
    { toFun := fun m : Fin 64 => (⟨m.1 / 8, by have := m.2; omega⟩, ⟨m.1 % 8, by omega⟩)
      invFun := fun qr : Fin 8 × Fin 8 => ⟨8 * qr.1.1 + qr.2.1, by have := qr.1.2; have := qr.2.2; omega⟩
      left_inv := fun m => Fin.ext (by dsimp; omega)
      right_inv := fun ⟨q, r⟩ => Prod.ext (Fin.ext (by have := r.2; dsimp; omega))
                                          (Fin.ext (by have := r.2; dsimp; omega)) }
  intro m; simp only [Equiv.coe_fn_mk]; congr 1; apply Fin.ext; dsimp; omega

private lemma totalCoeff_check :
    totalCoeff (-12) = -1 ∧ totalCoeff (-8) = 3 ∧ totalCoeff (-4) = -2 ∧
    totalCoeff 0 = 4 ∧ totalCoeff 4 = -2 ∧ totalCoeff 8 = 3 ∧ totalCoeff 12 = -1 := by
  have hc : ∀ exp : Int, ∀ q : Fin 8, sumChunk q exp =
      termCoeff ⟨8 * q.1, by omega⟩ exp + termCoeff ⟨8 * q.1 + 1, by omega⟩ exp +
      termCoeff ⟨8 * q.1 + 2, by omega⟩ exp + termCoeff ⟨8 * q.1 + 3, by omega⟩ exp +
      termCoeff ⟨8 * q.1 + 4, by omega⟩ exp + termCoeff ⟨8 * q.1 + 5, by omega⟩ exp +
      termCoeff ⟨8 * q.1 + 6, by omega⟩ exp + termCoeff ⟨8 * q.1 + 7, by omega⟩ exp := by
    intro exp q; unfold sumChunk; rw [Fin.sum_univ_eight]; rfl
  have h12m : ∀ q : Fin 8, sumChunk q (-12) = ![0,0,0,0,0,0,0,-1] q := by intro q; rw [hc]; fin_cases q <;> decide
  have h8m : ∀ q : Fin 8, sumChunk q (-8) = ![0,0,0,1,0,1,1,0] q := by intro q; rw [hc]; fin_cases q <;> decide
  have h4m : ∀ q : Fin 8, sumChunk q (-4) = ![0,-1,0,0,0,0,-1,0] q := by intro q; rw [hc]; fin_cases q <;> decide
  have h0m : ∀ q : Fin 8, sumChunk q 0 = ![0,0,1,1,1,1,0,0] q := by intro q; rw [hc]; fin_cases q <;> decide
  have h4p : ∀ q : Fin 8, sumChunk q 4 = ![0,-1,0,0,0,0,-1,0] q := by intro q; rw [hc]; fin_cases q <;> decide
  have h8p : ∀ q : Fin 8, sumChunk q 8 = ![0,1,1,0,1,0,0,0] q := by intro q; rw [hc]; fin_cases q <;> decide
  have h12p : ∀ q : Fin 8, sumChunk q 12 = ![-1,0,0,0,0,0,0,0] q := by intro q; rw [hc]; fin_cases q <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold totalCoeff; simp only [h12m, h8m, h4m, h0m, h4p, h8p, h12p, Fin.sum_univ_eight]; decide)

private lemma term_eq_sum (m : Fin 64) :
    let d : LaurentPolynomial ℤ := -(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)
    LaurentPolynomial.T (aCount m - (6 - aCount m)) * d ^ (loopTable m - 1) =
      ∑ exp ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int),
        (termCoeff m exp : LaurentPolynomial ℤ) * LaurentPolynomial.T exp := by
  intro d
  have hl : loopTable m = 1 ∨ loopTable m = 2 ∨ loopTable m = 3 ∨ loopTable m = 4 := by
    have := (show ∀ k : Fin 64, loopTable k = 1 ∨ loopTable k = 2 ∨ loopTable k = 3 ∨ loopTable k = 4 by decide) m
    exact this
  have hparity : ∀ k : Fin 64,
      (loopTable k = 1 ∨ loopTable k = 3) → (aCount k - (6 - aCount k)) ∈ ({-4, 0, 4} : Finset Int) := by
    decide
  have hparity2 : ∀ k : Fin 64,
      (loopTable k = 2 ∨ loopTable k = 4) → (aCount k - (6 - aCount k)) ∈ ({-6, -2, 2, 6} : Finset Int) := by
    decide
  have hTmul : ∀ a b : Int,
      (LaurentPolynomial.T a : LaurentPolynomial ℤ) * LaurentPolynomial.T b = LaurentPolynomial.T (a + b) :=
    fun a b => (LaurentPolynomial.T_add a b).symm
  have hT0 : (LaurentPolynomial.T 0 : LaurentPolynomial ℤ) = 1 := LaurentPolynomial.T_zero
  have hd1 : d ^ 1 = -(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2) := pow_one d
  have hd2 : d ^ 2 = LaurentPolynomial.T 4 + 2 + LaurentPolynomial.T (-4) := by
    dsimp [d]
    rw [sq, sub_mul, mul_sub, mul_sub]
    simp only [neg_mul, mul_neg, neg_neg, hTmul]
    norm_num [hT0]; ring
  have hd3 : d ^ 3 = -(LaurentPolynomial.T 6) - 3 * LaurentPolynomial.T 2 -
      3 * LaurentPolynomial.T (-2) - LaurentPolynomial.T (-6) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hd2]
    dsimp [d]
    simp only [add_mul, mul_sub, mul_neg, neg_mul, hTmul]
    norm_num [hT0]; ring
  have hsum_ite : ∀ (a : Int) (c : Int), a ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) →
      ∑ exp ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int),
        (((if exp = a then c else 0) : Int) : LaurentPolynomial ℤ) * LaurentPolynomial.T exp =
        (c : LaurentPolynomial ℤ) * LaurentPolynomial.T a := by
    intro a c ha
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd ha h
  simp_rw [aCount_eq_fast]
  have hpar : (loopTable m = 1 ∨ loopTable m = 3) →
      (aCountFast m - (6 - aCountFast m)) ∈ ({-4, 0, 4} : Finset Int) := by
    simpa only [aCount_eq_fast] using hparity m
  have hpar2 : (loopTable m = 2 ∨ loopTable m = 4) →
      (aCountFast m - (6 - aCountFast m)) ∈ ({-6, -2, 2, 6} : Finset Int) := by
    simpa only [aCount_eq_fast] using hparity2 m
  rcases hl with hl | hl | hl | hl
  · have hs : aCountFast m - (6 - aCountFast m) ∈ ({-4, 0, 4} : Finset Int) := hpar (Or.inl hl)
    have hmem : aCountFast m - (6 - aCountFast m) ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h <;> simp [h]
    simp only [termCoeff, hl, Nat.sub_self, pow_zero, mul_one]
    rw [hsum_ite _ 1 hmem]; simp
  · have hs : aCountFast m - (6 - aCountFast m) ∈ ({-6, -2, 2, 6} : Finset Int) := hpar2 (Or.inl hl)
    have hm1 : (aCountFast m - (6 - aCountFast m)) + 2 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h | h <;> simp [h]
    have hm2 : (aCountFast m - (6 - aCountFast m)) - 2 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h | h <;> simp [h]
    simp only [termCoeff, hl, Nat.reduceSub, hd1, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hsum_ite _ (-1) hm1, hsum_ite _ (-1) hm2]
    simp only [mul_sub, mul_neg, hTmul, Int.cast_neg, Int.cast_one, neg_one_mul]
    congr 1 <;> (congr 1; try congr 1) <;> ring
  · have hs : aCountFast m - (6 - aCountFast m) ∈ ({-4, 0, 4} : Finset Int) := hpar (Or.inr hl)
    have hm1 : (aCountFast m - (6 - aCountFast m)) + 4 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h <;> simp [h]
    have hm2 : (aCountFast m - (6 - aCountFast m)) ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h <;> simp [h]
    have hm3 : (aCountFast m - (6 - aCountFast m)) - 4 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h <;> simp [h]
    simp only [termCoeff, hl, Nat.reduceSub, hd2, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hsum_ite _ 1 hm1, hsum_ite _ 2 hm2, hsum_ite _ 1 hm3]
    simp only [mul_add, mul_left_comm _ (2 : LaurentPolynomial ℤ), hTmul, sub_eq_add_neg,
      Int.cast_one, one_mul, Int.cast_ofNat]; ring
  · have hs : aCountFast m - (6 - aCountFast m) ∈ ({-6, -2, 2, 6} : Finset Int) := hpar2 (Or.inr hl)
    have hm1 : (aCountFast m - (6 - aCountFast m)) + 6 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h | h <;> simp [h]
    have hm2 : (aCountFast m - (6 - aCountFast m)) + 2 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h | h <;> simp [h]
    have hm3 : (aCountFast m - (6 - aCountFast m)) - 2 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h | h <;> simp [h]
    have hm4 : (aCountFast m - (6 - aCountFast m)) - 6 ∈ ({-12, -8, -4, 0, 4, 8, 12} : Finset Int) := by
      simp at hs ⊢; rcases hs with h | h | h | h <;> simp [h]
    simp only [termCoeff, hl, Nat.reduceSub, hd3, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hsum_ite _ (-1) hm1, hsum_ite _ (-3) hm2, hsum_ite _ (-3) hm3, hsum_ite _ (-1) hm4]
    simp only [mul_sub, mul_neg, mul_left_comm _ (3 : LaurentPolynomial ℤ), hTmul,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_one_mul]
    rw [show aCountFast m - (6 - aCountFast m) + 6 = aCountFast m * 2 by ring,
        show aCountFast m - (6 - aCountFast m) + 2 = -4 + aCountFast m * 2 by ring,
        show aCountFast m - (6 - aCountFast m) - 2 = -8 + aCountFast m * 2 by ring,
        show aCountFast m - (6 - aCountFast m) - 6 = -12 + aCountFast m * 2 by ring]
    ring

private lemma raw_eq : borrRawBracket = borrJones := by
  unfold borrRawBracket
  have hre : ∑ s : Fin 6 → Bool,
      LaurentPolynomial.T (((Finset.univ.filter (fun i : Fin 6 => s i = false)).card : Int) -
        (6 - ((Finset.univ.filter (fun i : Fin 6 => s i = false)).card : Int))) *
        (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) ^ (stateLoops s - 1) =
      ∑ m : Fin 64,
        LaurentPolynomial.T (aCount m - (6 - aCount m)) *
          (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) ^ (loopTable m - 1) := by
    apply Fintype.sum_equiv
      ({ toFun := stateMask, invFun := maskState,
         left_inv := maskState_stateMask, right_inv := stateMask_maskState } : (Fin 6 → Bool) ≃ Fin 64)
    intro s
    have ha : (Finset.univ.filter (fun i : Fin 6 => s i = false)).card =
        (Finset.univ.filter (fun i : Fin 6 => maskState (stateMask s) i = false)).card := by
      simp [maskState_stateMask]
    rw [stateLoops_eq s, aCount]
    dsimp only [Equiv.coe_fn_mk]
    rw [ha]
  rw [hre]
  simp_rw [term_eq_sum]
  rw [Finset.sum_comm]
  have hpull : ∀ exp : Int,
      ∑ m : Fin 64, (termCoeff m exp : LaurentPolynomial ℤ) * LaurentPolynomial.T exp =
        (totalCoeff exp : LaurentPolynomial ℤ) * LaurentPolynomial.T exp := by
    intro exp; rw [← Finset.sum_mul, ← Int.cast_sum, totalCoeff_eq_sum]
  simp_rw [hpull]
  have tc := totalCoeff_check
  simp only [Finset.sum_insert (by decide : (-12 : Int) ∉ ({-8, -4, 0, 4, 8, 12} : Finset Int)),
    Finset.sum_insert (by decide : (-8 : Int) ∉ ({-4, 0, 4, 8, 12} : Finset Int)),
    Finset.sum_insert (by decide : (-4 : Int) ∉ ({0, 4, 8, 12} : Finset Int)),
    Finset.sum_insert (by decide : (0 : Int) ∉ ({4, 8, 12} : Finset Int)),
    Finset.sum_insert (by decide : (4 : Int) ∉ ({8, 12} : Finset Int)),
    Finset.sum_insert (by decide : (8 : Int) ∉ ({12} : Finset Int)),
    Finset.sum_singleton,
    tc.1, tc.2.1, tc.2.2.1, tc.2.2.2.1, tc.2.2.2.2.1, tc.2.2.2.2.2.1, tc.2.2.2.2.2.2]
  unfold borrJones
  rw [LaurentPolynomial.T_zero]
  simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  ring

private lemma jones_not_div_d :
    ¬ ∃ q : LaurentPolynomial ℤ, borrJones = (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) * q := by
  let u17 : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩
  let f : Multiplicative ℤ →* ZMod 17 :=
    { toFun := fun n => ((u17 ^ (Multiplicative.toAdd n) : (ZMod 17)ˣ) : ZMod 17)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add] }
  let ev : LaurentPolynomial ℤ →+* ZMod 17 := (AddMonoidAlgebra.lift ℤ (ZMod 17) ℤ f).toRingHom
  have hT : ∀ k : Int, ev (LaurentPolynomial.T k) = ((u17 ^ k : (ZMod 17)ˣ) : ZMod 17) := by
    intro k
    change AddMonoidAlgebra.lift ℤ (ZMod 17) ℤ f
      (AddMonoidAlgebra.single k (1 : ℤ)) = _
    rw [AddMonoidAlgebra.lift_single]; simp [f]
  rintro ⟨q, hq⟩
  have hev := congrArg ev hq
  rw [map_mul] at hev
  have hd : ev (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) = 0 := by
    simp only [map_sub, map_neg, hT]; decide
  have hb : ev borrJones = 16 := by
    simp only [borrJones, map_add, map_sub, map_neg, map_mul, map_ofNat, hT]; decide
  rw [hd, zero_mul, hb] at hev
  exact (by decide : (16 : ZMod 17) ≠ 0) hev

private lemma jones_not_div : ¬ ∃ q : LaurentPolynomial ℤ, borrJones = unlink3Jones * q := by
  rintro ⟨q, hq⟩
  apply jones_not_div_d
  refine ⟨(-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) * q, ?_⟩
  rw [hq, unlink3Jones, sq, mul_assoc]

end OMA.P_mo_42293

open OMA.P_mo_42293 OMA.S_mo_42293 in
theorem OMA.solution : type_of% @OMA.S_mo_42293.main := by
  refine ⟨by decide, by decide, by decide, ?_, raw_eq, jones_not_div, ?_⟩
  · let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    refine ⟨?_, ?_⟩
    · let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
        FreeGroup.lift (fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)
      intro h
      have hφ := congrArg φ h
      simp only [map_mul, map_inv, map_one, φ, FreeGroup.lift_apply_of] at hφ
      have hv := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hφ
      exact (by decide : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 *
        (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 0) ≠ 0) hv
    · simp only [map_mul, map_inv]
      rw [mul_comm (Abelianization.of (FreeGroup.of 0)) (Abelianization.of (FreeGroup.of 1)),
          mul_inv_cancel_right, mul_inv_cancel]
  · rw [raw_eq]; exact jones_not_div_d

import OMAStatements.S_mo_354677

namespace OMA.S_mo_354677

private lemma zero_smul {R : GradedRing} (M : GradedModule R) {m n : Int} (x : M.carrier n) :
    M.smul (R.zero m) x = M.zero (m + n) := by
  have h1 : M.smul (R.zero m) x = M.add (M.smul (R.zero m) x) (M.smul (R.zero m) x) := by
    rw [← M.add_smul (R.zero m) (R.zero m) x, R.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul (R.zero m) x))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma part1 (F : StableHomotopyFramework) (H : GradedModule F.hzRing)
    (n : Int) (x : H.carrier n) :
    (restrictModule F.unitMap H).smul F.eta x = H.zero (1 + n) := by
  dsimp only [restrictModule]
  rw [F.hz_concentrated 1 (by decide) (F.unitMap.toFun 1 F.eta)]
  exact zero_smul H x

private lemma part2 (F : StableHomotopyFramework) (M : GradedModule F.sphereRing)
    (h : StablyEquivToAbelianGroupSpectrum F M)
    (n : Int) (x : M.carrier n) : M.smul F.eta x = M.zero (1 + n) := by
  obtain ⟨H, ⟨e⟩⟩ := h
  have h1 : e.toFun (1 + n) (M.smul F.eta x) = e.toFun (1 + n) (M.zero (1 + n)) := by
    rw [e.map_smul, part1 F H n (e.toFun n x), e.map_zero]; rfl
  have h2 := congrArg (e.invFun (1 + n)) h1
  rw [e.left_inv, e.left_inv] at h2
  exact h2

private lemma part3 (F : StableHomotopyFramework) :
    ¬ StablyEquivToAbelianGroupSpectrum F (sphereModule F) := by
  intro h
  have h1 := part2 F (sphereModule F) h 0 F.sphereRing.one
  dsimp only [sphereModule] at h1
  rw [F.sphereRing.mul_one F.eta] at h1
  exact F.eta_ne_zero h1

private lemma eq_mp_mpr {α β : Type} (h : α = β) (b : β) : h.mp (h.mpr b) = b := by
  cases h; rfl

private lemma eq_mpr_mp {α β : Type} (h : α = β) (a : α) : h.mpr (h.mp a) = a := by
  cases h; rfl

private lemma slice_cast_eq {A : Type} {d a b : Int} (h : a = b) (ha : a = d) (hb : b = d)
    (u v : A) (huv : u = v) :
    h ▸ (show sliceCarrier A d a from (if_pos ha).mpr u) =
      (show sliceCarrier A d b from (if_pos hb).mpr v) := by
  subst h; subst huv; rfl

private lemma slice_cast_unit {A : Type} {d a b : Int} (h : a = b) (ha : a ≠ d) (hb : b ≠ d) :
    h ▸ (show sliceCarrier A d a from (if_neg ha).mpr ()) =
      (show sliceCarrier A d b from (if_neg hb).mpr ()) := by
  subst h; rfl

private def sliceZero (A : AbGroup) (d n : Int) : sliceCarrier A.carrier d n :=
  if h : n = d then (if_pos h).mpr A.zero else (if_neg h).mpr ()

private def sliceAdd (A : AbGroup) (d : Int) {n : Int}
    (x y : sliceCarrier A.carrier d n) : sliceCarrier A.carrier d n :=
  if h : n = d then (if_pos h).mpr (A.add ((if_pos h).mp x) ((if_pos h).mp y)) else (if_neg h).mpr ()

private def sliceNeg (A : AbGroup) (d : Int) {n : Int}
    (x : sliceCarrier A.carrier d n) : sliceCarrier A.carrier d n :=
  if h : n = d then (if_pos h).mpr (A.neg ((if_pos h).mp x)) else (if_neg h).mpr ()

private def sliceSmul (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    {m n : Int} (r : F.hzRing.carrier m) (x : sliceCarrier A.carrier d n) :
    sliceCarrier A.carrier d (m + n) :=
  if hmn : m + n = d then
    if hm : m = 0 then
      (if_pos hmn).mpr (act0 (hm ▸ r) ((if_pos (by omega : n = d)).mp x))
    else
      (if_pos hmn).mpr A.zero
  else
    (if_neg hmn).mpr ()

private def sliceModule (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (h1 : ∀ a : A.carrier, act0 F.hzRing.one a = a)
    (hmul : ∀ r s : F.hzRing.carrier 0, ∀ a : A.carrier,
      act0 (F.hzRing.mul r s) a = act0 r (act0 s a))
    (hadd_a : ∀ (r : F.hzRing.carrier 0) (a b : A.carrier),
      act0 r (A.add a b) = A.add (act0 r a) (act0 r b))
    (hadd_r : ∀ (r s : F.hzRing.carrier 0) (a : A.carrier),
      act0 (F.hzRing.add r s) a = A.add (act0 r a) (act0 s a)) :
    GradedModule F.hzRing where
  carrier := sliceCarrier A.carrier d
  zero := sliceZero A d
  add := sliceAdd A d
  neg := sliceNeg A d
  add_assoc := fun {n} a b c => by
    unfold sliceAdd
    by_cases h : n = d
    · simp only [h, ↓reduceDIte, eq_mp_mpr]; exact congrArg (if_pos h).mpr (A.add_assoc _ _ _)
    · simp only [h, ↓reduceDIte]; rfl
  zero_add := fun {n} a => by
    unfold sliceZero sliceAdd
    by_cases h : n = d
    · simp only [h, ↓reduceDIte, eq_mp_mpr, A.zero_add]; exact eq_mpr_mp _ a
    · simp only [h, ↓reduceDIte]; cases (if_neg h).mp a; exact eq_mpr_mp _ a
  add_zero := fun {n} a => by
    unfold sliceZero sliceAdd
    by_cases h : n = d
    · simp only [h, ↓reduceDIte, eq_mp_mpr, A.add_zero]; exact eq_mpr_mp _ a
    · simp only [h, ↓reduceDIte]; cases (if_neg h).mp a; exact eq_mpr_mp _ a
  add_left_neg := fun {n} a => by
    unfold sliceZero sliceAdd sliceNeg
    by_cases h : n = d
    · simp only [h, ↓reduceDIte, eq_mp_mpr, A.add_left_neg]; rfl
    · simp only [h, ↓reduceDIte]; rfl
  add_comm := fun {n} a b => by
    unfold sliceAdd
    by_cases h : n = d
    · simp only [h, ↓reduceDIte]; exact congrArg (if_pos h).mpr (A.add_comm _ _)
    · simp only [h, ↓reduceDIte]; rfl
  smul := sliceSmul F A d act0
  one_smul := fun {n} x => by
    unfold sliceSmul
    by_cases hn : n = d
    · have h0n : 0 + n = d := by omega
      simp only [h0n, ↓reduceDIte]
      symm
      have hx : x = (if_pos hn).mpr ((if_pos hn).mp x) := (eq_mpr_mp _ x).symm
      exact (congrArg (fun z => (Int.zero_add n).symm ▸ z) hx).trans
        (slice_cast_eq (Int.zero_add n).symm hn h0n ((if_pos hn).mp x) _ (h1 _).symm)
    · have h0n : 0 + n ≠ d := by omega
      simp only [h0n, ↓reduceDIte]
      symm
      have hx : x = (if_neg hn).mpr () := by cases (if_neg hn).mp x; exact (eq_mpr_mp _ x).symm
      rw [hx]
      exact slice_cast_unit (Int.zero_add n).symm hn h0n
  mul_smul := fun {m n k} r s x => by
    have hact0_zero : ∀ a : A.carrier, act0 (F.hzRing.zero 0) a = A.zero := fun a => by
      have hz : act0 (F.hzRing.zero 0) a = A.add (act0 (F.hzRing.zero 0) a) (act0 (F.hzRing.zero 0) a) := by
        rw [← hadd_r (F.hzRing.zero 0) (F.hzRing.zero 0) a, F.hzRing.zero_add]
      have h2 := congrArg (A.add (A.neg (act0 (F.hzRing.zero 0) a))) hz
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm
    have hact0_zero_a : ∀ t : F.hzRing.carrier 0, act0 t A.zero = A.zero := fun t => by
      have hz : act0 t A.zero = A.add (act0 t A.zero) (act0 t A.zero) := by
        rw [← hadd_a t A.zero A.zero, A.zero_add]
      have h2 := congrArg (A.add (A.neg (act0 t A.zero))) hz
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm
    unfold sliceSmul
    by_cases hmnk : m + n + k = d
    · have hmnk' : m + (n + k) = d := by omega
      by_cases hm : m = 0
      · subst hm
        by_cases hn : n = 0
        · subst hn
          have hk : k = d := by omega
          simp only [hk, Int.zero_add, ↓reduceDIte, eq_mp_mpr]
          symm
          exact slice_cast_eq (Int.add_assoc 0 0 k).symm hmnk' hmnk _ _ (hmul r s _).symm
        · have h0n : (0 : Int) + n ≠ 0 := by omega
          have hnk : n + k = d := by omega
          simp only [hmnk, h0n, hnk, hn, ↓reduceDIte, eq_mp_mpr]
          erw [dif_pos hmnk']
          symm
          exact slice_cast_eq (Int.add_assoc 0 n k).symm hmnk' hmnk _ _ (hact0_zero_a r)
      · by_cases hmn0 : m + n = 0
        · have hmul0 : hmn0 ▸ F.hzRing.mul r s = F.hzRing.zero 0 := by
            have hr0 := F.hz_concentrated m hm r
            rw [hr0]
            have hz : F.hzRing.mul (F.hzRing.zero m) s = F.hzRing.zero (m + n) := by
              have h1' : F.hzRing.mul (F.hzRing.zero m) s =
                  F.hzRing.add (F.hzRing.mul (F.hzRing.zero m) s) (F.hzRing.mul (F.hzRing.zero m) s) := by
                rw [← F.hzRing.add_mul (F.hzRing.zero m) (F.hzRing.zero m) s, F.hzRing.zero_add]
              have h2' := congrArg (F.hzRing.add (F.hzRing.neg (F.hzRing.mul (F.hzRing.zero m) s))) h1'
              rw [F.hzRing.add_left_neg, ← F.hzRing.add_assoc, F.hzRing.add_left_neg, F.hzRing.zero_add] at h2'
              exact h2'.symm
            have hzc : ∀ {z : Int} (h : z = 0), h ▸ F.hzRing.zero z = F.hzRing.zero 0 := fun h => by
              subst h; rfl
            rw [hz, hzc hmn0]
          simp only [hmnk', hmn0, hm, ↓reduceDIte]
          erw [dif_pos hmnk]
          symm
          exact slice_cast_eq (Int.add_assoc m n k).symm hmnk' hmnk A.zero
            (act0 (hmn0 ▸ F.hzRing.mul r s) ((if_pos (by omega : k = d)).mp x)) (by rw [hmul0, hact0_zero])
        · simp only [hmnk, hmnk', hmn0, hm, ↓reduceDIte]
          symm
          exact slice_cast_eq (Int.add_assoc m n k).symm hmnk' hmnk A.zero A.zero rfl
    · have hmnk' : m + (n + k) ≠ d := by omega
      simp only [hmnk, hmnk', ↓reduceDIte]
      symm
      exact slice_cast_unit (Int.add_assoc m n k).symm hmnk' hmnk
  smul_add := fun {m n} r x y => by
    unfold sliceSmul sliceAdd
    by_cases hmn : m + n = d
    · by_cases hm : m = 0
      · subst hm
        have hn : n = d := by omega
        simp only [Int.zero_add, hn, ↓reduceDIte, eq_mp_mpr, hadd_a]; rfl
      · simp only [hmn, hm, ↓reduceDIte, eq_mp_mpr, A.zero_add]; rfl
    · simp only [hmn, ↓reduceDIte]; rfl
  add_smul := fun {m n} r s x => by
    unfold sliceSmul sliceAdd
    by_cases hmn : m + n = d
    · by_cases hm : m = 0
      · subst hm
        have hn : n = d := by omega
        simp only [Int.zero_add, hn, ↓reduceDIte, eq_mp_mpr, hadd_r]; rfl
      · simp only [hmn, hm, ↓reduceDIte, eq_mp_mpr, A.zero_add]; rfl
    · simp only [hmn, ↓reduceDIte]; rfl

private lemma part4 (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
    (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (h1 : ∀ a : A.carrier, act0 F.hzRing.one a = a)
    (hmul : ∀ r s : F.hzRing.carrier 0, ∀ a : A.carrier,
      act0 (F.hzRing.mul r s) a = act0 r (act0 s a))
    (hadd_a : ∀ (r : F.hzRing.carrier 0) (a b : A.carrier),
      act0 r (A.add a b) = A.add (act0 r a) (act0 r b))
    (hadd_r : ∀ (r s : F.hzRing.carrier 0) (a : A.carrier),
      act0 (F.hzRing.add r s) a = A.add (act0 r a) (act0 s a)) :
    ∃ M : GradedModule F.sphereRing,
      (∀ n : Int, M.carrier n = sliceCarrier A.carrier d n) ∧
      StablyEquivToAbelianGroupSpectrum F M := by
  let H := sliceModule F A d act0 h1 hmul hadd_a hadd_r
  refine ⟨restrictModule F.unitMap H, fun _ => rfl, H, ⟨?_⟩⟩
  exact
    { toFun := fun _ x => x
      invFun := fun _ x => x
      left_inv := fun _ _ => rfl
      right_inv := fun _ _ => rfl
      map_zero := fun _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }

/-! ### Part 5: Concrete `StableHomotopyFramework` -/

private def sphRing : GradedRing where
  carrier := fun _ => Bool
  zero := fun _ => false
  add := fun a b => xor a b
  neg := fun a => a
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  one := true
  mul := fun a b => a && b
  mul_one := fun {m} a => by
    have hc : ∀ {u v : Int} (h : u = v) (x : Bool), Eq.rec (motive := fun _ _ => Bool) x h = x := fun h _ => by cases h; rfl
    rw [hc]; cases a <;> rfl
  one_mul := fun {n} a => by
    have hc : ∀ {u v : Int} (h : u = v) (x : Bool), Eq.rec (motive := fun _ _ => Bool) x h = x := fun h _ => by cases h; rfl
    rw [hc]; cases a <;> rfl
  mul_assoc := fun {m n k} a b c => by
    have hc : ∀ {u v : Int} (h : u = v) (x : Bool), Eq.rec (motive := fun _ _ => Bool) x h = x := fun h _ => by cases h; rfl
    rw [hc]; cases a <;> cases b <;> cases c <;> rfl
  mul_add := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

private def hzRingObj : GradedRing where
  carrier := fun _ => Unit
  zero := fun _ => ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  one := ()
  mul := fun _ _ => ()
  mul_one := fun _ => rfl
  one_mul := fun _ => rfl
  mul_assoc := fun _ _ _ => rfl
  mul_add := fun _ _ _ => rfl
  add_mul := fun _ _ _ => rfl

private def concreteFramework : StableHomotopyFramework where
  sphereRing := sphRing
  hzRing := hzRingObj
  unitMap :=
    { toFun := fun _ _ => ()
      map_zero := fun _ => rfl
      map_add := fun _ _ => rfl
      map_one := rfl
      map_mul := fun _ _ => rfl }
  hz_concentrated := fun _ _ _ => rfl
  eta := true
  eta_ne_zero := fun h => Bool.noConfusion h

end OMA.S_mo_354677

theorem OMA.solution : type_of% @OMA.S_mo_354677.main :=
  ⟨OMA.S_mo_354677.part1, OMA.S_mo_354677.part2, OMA.S_mo_354677.part3,
   OMA.S_mo_354677.part4, ⟨OMA.S_mo_354677.concreteFramework⟩⟩

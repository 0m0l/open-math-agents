import OMAStatements.S_mo_307270
import Mathlib

open OMA.S_mo_307270
namespace Helper

abbrev moduleOf (A : Type) [AddCommGroup A] : OMA.S_mo_307270.ZMod where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ

abbrev vec (n : ℕ) := moduleOf (IntVec n)

set_option maxHeartbeats 4000000 in
def four : Nambu3Alg (vec 4) where
  br := nambuA4
  br_add_1 := by
    simp only [vec, moduleOf]
    intro x y z w
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  br_smul_1 := by
    simp only [vec, moduleOf]
    intro t x y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  br_skew_12 := by
    simp only [vec, moduleOf]
    intro x y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  br_skew_23 := by
    simp only [vec, moduleOf]
    intro x y z
    funext i
    fin_cases i <;> simp [nambuA4, det3, drop4] <;> ring
  fi := by
    intro x y a b c
    funext i
    fin_cases i <;> simp [fiDefect, ZMod.sub, vec, moduleOf, nambuA4, det3, drop4] <;> ring

def three : StrongHomotopyLie2Alg (vec 3) (moduleOf ℤ) where
  d := ⟨fun _ => (0 : IntVec 3), by simp [vec, moduleOf], by simp [vec, moduleOf]⟩
  l2 := cross3
  l3 := det3
  l2_add_1 := by
    simp only [vec, moduleOf]
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  l2_smul_1 := by
    simp only [vec, moduleOf]
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  l2_skew := by
    intros
    funext i
    fin_cases i <;> simp [vec, moduleOf, cross3] <;> ring
  l3_add_1 := by simp [vec, moduleOf, det3]; intros; ring
  l3_smul_1 := by simp [vec, moduleOf, det3]; intros; ring
  l3_skew_12 := by simp [vec, moduleOf, det3]; intros; ring
  l3_skew_23 := by simp [vec, moduleOf, det3]; intros; ring
  hjac := by
    intros
    funext i
    fin_cases i <;> simp [vec, moduleOf, cross3] <;> ring
  l_infty_4 := by simp [vec, moduleOf, det3, cross3]; intros; ring

abbrev ModZ := OMA.S_mo_307270.ZMod

abbrev groupOf (M : ModZ) : AddCommGroup M.carrier :=
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  {
  add := M.add
  neg := M.neg
  zero := M.zero
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm _ _).trans (M.zero_add x)
  neg_add_cancel x := (M.add_comm _ _).trans (M.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec }

variable {M V : ModZ}

lemma mapNeg (d : ZLinMap V M) (x : V.carrier) :
    d.toFun (V.neg x) = M.neg (d.toFun x) := by
  let _ := groupOf M
  have h := d.map_add V.zero V.zero
  rw [V.zero_add] at h
  have hz : d.toFun V.zero = 0 := by
    exact (add_left_cancel ((add_zero (d.toFun V.zero)).trans h)).symm
  symm
  apply neg_eq_of_add_eq_zero_right
  change M.add (d.toFun x) (d.toFun (V.neg x)) = 0
  rw [← d.map_add, V.add_neg, hz]

lemma identityFI (N : Nambu3Alg M) (x y a b c : M.carrier) :
    N.br x y (N.br a b c) = M.add (N.br (N.br x y a) b c)
      (M.add (N.br a (N.br x y b) c) (N.br a b (N.br x y c))) := by
  let _ := groupOf M
  exact sub_eq_zero.mp (N.fi x y a b c)

lemma perturb (N : Nambu3Alg M) (d : ZLinMap V M)
    (η : M.carrier → M.carrier → M.carrier → V.carrier)
    (hc : ∀ x y u, N.br x y (d.toFun u) = M.zero)
    (ha : ∀ x w y z, η (M.add x w) y z = V.add (η x y z) (η w y z))
    (hs : ∀ c x y z, η (M.smul c x) y z = V.smul c (η x y z))
    (h₁ : ∀ x y z, η y x z = V.neg (η x y z))
    (h₂ : ∀ x y z, η x z y = V.neg (η x y z)) :
    ∃ H : HomotopyNambu3Alg M V, H.d = d ∧
      ∀ x y z, H.l3 x y z = M.add (N.br x y z) (d.toFun (η x y z)) := by
  let _ := groupOf M
  let f := fun x y z => M.add (N.br x y z) (d.toFun (η x y z))
  have first (x y z a b : M.carrier) : N.br (f x y z) a b = N.br (N.br x y z) a b := by
    unfold f
    rw [N.br_add_1, N.br_skew_12 a (d.toFun _), N.br_skew_23 a b (d.toFun _), hc]
    exact (show ∀ t : M.carrier, t + - -(0 : M.carrier) = t by simp) _
  have second (x y z a b : M.carrier) : N.br a (f x y z) b = N.br a (N.br x y z) b := by
    rw [N.br_skew_12 (f x y z), first, ← N.br_skew_12]
  have third (x y z a b : M.carrier) : N.br a b (f x y z) = N.br a b (N.br x y z) := by
    rw [N.br_skew_23 a (f x y z), second, ← N.br_skew_23]
  refine ⟨{ d := d, l3 := f
            l5 := fun x y a b c => V.sub (η x y (f a b c))
              (V.add (η (f x y a) b c) (V.add (η a (f x y b) c) (η a b (f x y c))))
            l3_add_1 := ?_, l3_smul_1 := ?_, l3_skew_12 := ?_, l3_skew_23 := ?_
            hfi := ?_ }, rfl, fun _ _ _ => rfl⟩
  · intros
    unfold f
    rw [N.br_add_1, ha, d.map_add]
    exact add_add_add_comm _ _ _ _
  · intros
    unfold f
    rw [N.br_smul_1, hs, d.map_smul, M.smul_add]
  · intro x y z
    unfold f
    rw [N.br_skew_12 x y, h₁ x y, mapNeg]
    exact (neg_add _ _).symm
  · intro x y z
    unfold f
    rw [N.br_skew_23 x y z, h₂ x y z, mapNeg]
    exact (neg_add _ _).symm
  · intro x y a b c
    unfold fiDefect ZMod.sub
    simp only [mapNeg, d.map_add]
    have hf (u v w : M.carrier) : f u v w = M.add (N.br u v w) (d.toFun (η u v w)) := rfl
    rw [hf x y (f a b c), hf (f x y a) b c, hf a (f x y b) c, hf a b (f x y c),
      first, second, third, third x y c a b, identityFI N x y a b c]
    have plus : M.add = (· + ·) := rfl
    have minus : M.neg = Neg.neg := rfl
    simp only [plus, minus]
    abel

def trivialFive : Nambu3Alg (vec 5) where
  br := fun _ _ _ => (0 : IntVec 5)
  br_add_1 := by simp [vec, moduleOf]
  br_smul_1 := by simp [vec, moduleOf]
  br_skew_12 := by simp [vec, moduleOf]
  br_skew_23 := by simp [vec, moduleOf]
  fi := by simp [fiDefect, ZMod.sub, vec, moduleOf]

def diag : ZLinMap (moduleOf ℤ) (vec 5) where
  toFun := fun t _ => t
  map_add := by intros; rfl
  map_smul := by intros; rfl

def form (x y z : IntVec 5) : ℤ :=
  x 0 * (y 1 * z 2 - y 2 * z 1 + y 3 * z 4 - y 4 * z 3) +
  y 0 * (z 1 * x 2 - z 2 * x 1 + z 3 * x 4 - z 4 * x 3) +
  z 0 * (x 1 * y 2 - x 2 * y 1 + x 3 * y 4 - x 4 * y 3)

lemma witness : ∃ H : HomotopyNambu3Alg (vec 5) (moduleOf ℤ),
    (∀ u v, H.d.toFun u = H.d.toFun v → u = v) ∧
    (∃ v, ∀ u, H.d.toFun u ≠ v) ∧
    (∃ x y a b c, fiDefect (vec 5) H.l3 x y a b c ≠ (vec 5).zero) := by
  obtain ⟨H, hd, he⟩ := perturb trivialFive diag form (by intros; rfl)
    (by simp [vec, moduleOf, form]; intros; ring)
    (by simp [vec, moduleOf, form]; intros; ring)
    (by simp [vec, moduleOf, form]; intros; ring)
    (by simp [vec, moduleOf, form]; intros; ring)
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [hd]
    intro u v h
    exact congrFun h 0
  · rw [hd]
    refine ⟨stdBasis (0 : Fin 5), ?_⟩
    intro u h
    have h₀ : u = (1 : ℤ) := congrFun h 0
    have h₁ : u = (0 : ℤ) := congrFun h 1
    exact one_ne_zero (h₀.symm.trans h₁)
  · refine ⟨stdBasis (0 : Fin 5), stdBasis (1 : Fin 5), stdBasis (2 : Fin 5),
      stdBasis (3 : Fin 5), stdBasis (4 : Fin 5), ?_⟩
    unfold fiDefect
    simp only [he]
    intro h
    have bad : (-1 : ℤ) = 0 := congrFun h 0
    exact (by decide : (-1 : ℤ) ≠ 0) bad

end Helper

open Helper

theorem OMA.solution : type_of% @OMA.S_mo_307270.main := by
  refine ⟨?_, ?_, fun _ N _ d η => perturb N d η, ⟨_, _, witness⟩, ?_⟩
  · intro M N x y a b z
    unfold fundOp ZMod.sub
    rw [identityFI N x y a b z, M.add_assoc, M.add_assoc, M.add_neg,
      M.add_comm _ M.zero, M.zero_add]
  · refine ⟨vec 4, four, fun x => x, fun _ _ h => h, fun v => ⟨v, rfl⟩,
      fun _ _ _ => rfl, ?_⟩
    intro h
    have bad : (-1 : ℤ) = 0 := congrFun h 3
    exact (by decide : (-1 : ℤ) ≠ 0) bad
  · exact ⟨vec 3, moduleOf ℤ, three, fun x => x, fun x => x, fun _ _ h => h,
      fun v => ⟨v, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩

import OMAStatements.S_mo_335577
import Mathlib

/-!
We use the groups of orders 32 and 63 from the existing proof. To enumerate
their normal subgroups, membership only has to be tested on representatives
up to conjugation and taking powers which generate the same cyclic subgroup.
-/
namespace Amicable

open OMA.S_mo_335577

private abbrev Good {G : Type} [Group G] {k : ℕ} (c : G → Fin k) (s : Finset (Fin k)) :=
  c 1 ∈ s ∧ (∀ x : G, c x ∈ s → c x⁻¹ ∈ s) ∧
  (∀ x y : G, c x ∈ s → c y ∈ s → c (x*y) ∈ s) ∧
  (∀ x g : G, c x ∈ s → c (g*x*g⁻¹) ∈ s)

private def total {G : Type} [Group G] [Fintype G] {k : ℕ} (c : G → Fin k) :=
  ∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).filter (Good c),
    (Finset.univ.filter (fun x => c x ∈ s)).card

private theorem count {G : Type} [Group G] [Fintype G] {k : ℕ}
    (c : G → Fin k) (r : Fin k → G) (hr : ∀ i, c (r i) = i)
    (hc : ∀ (N : Subgroup G) [N.Normal] (x : G), x ∈ N ↔ r (c x) ∈ N) :
    σ G = total c := by
  classical
  let D := {s : Finset (Fin k) // Good c s}
  let subgroup (s : D) : Subgroup G :=
    { carrier := {x | c x ∈ s.1}
      one_mem' := s.2.1
      mul_mem' := s.2.2.2.1 _ _
      inv_mem' := s.2.2.1 _ }
  let e : {N : Subgroup G // N.Normal} ≃ D := {
    toFun N := by
      let _ : N.1.Normal := N.2
      refine ⟨Finset.univ.filter (fun i => r i ∈ N.1), ?_⟩
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, ← hc N.1]
      exact ⟨N.1.one_mem, fun _ => N.1.inv_mem, fun _ _ => N.1.mul_mem,
        fun _ _ h => N.2.conj_mem _ h _⟩
    invFun s := ⟨subgroup s, ⟨fun x hx g => s.2.2.2.2 x g hx⟩⟩
    left_inv N := by
      let _ : N.1.Normal := N.2
      apply Subtype.ext
      ext x
      change c x ∈ Finset.univ.filter (fun i => r i ∈ N.1) ↔ _
      simp [← hc N.1]
    right_inv s := by
      apply Subtype.ext
      ext i
      change i ∈ Finset.univ.filter (fun j => r j ∈ subgroup s) ↔ i ∈ s.1
      rw [Finset.mem_filter]
      change (_ ∧ c (r i) ∈ s.1) ↔ _
      simp [hr] }
  rw [σ, finsum_eq_sum_of_fintype, ← e.symm.sum_comp]
  change (∑ s : D, Nat.card (subgroup s)) = _
  have hcard (s : D) : Nat.card (subgroup s) = (Finset.univ.filter (fun x => c x ∈ s.1)).card := by
    change Nat.card {x : G // c x ∈ s.1} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcard]
  exact (Finset.sum_subtype (p := Good c) (Finset.univ.filter (Good c)) (by simp) (fun s => (Finset.univ.filter (fun x => c x ∈ s)).card)).symm

private def isPowerConj {G : Type} [Group G] (m : ℕ) (x y : G) :=
  ∃ g : G, ∃ i : Fin m, g * x ^ (i : ℕ) * g⁻¹ = y

private theorem power_mem {G : Type} [Group G] (N : Subgroup G) [h : N.Normal]
    {m : ℕ} {x y : G} (a : isPowerConj m x y) (b : x ∈ N) : y ∈ N := by
  obtain ⟨g,i,rfl⟩ := a
  exact h.conj_mem _ (N.pow_mem b _) _

private abbrev H := DihedralGroup 16

private def cH : H → Fin 7
  | .r i => if i=0 then 0 else if i.val%2=1 then 1 else if i.val%4=2 then 2
    else if i.val%8=4 then 3 else 4
  | .sr i => if i.val%2=0 then 5 else 6

private def rH : Fin 7 → H := ![.r 0,.r 1,.r 2,.r 4,.r 8,.sr 0,.sr 1]

private structure K where
  a : ZMod 7
  b : ZMod 9
deriving DecidableEq, Fintype

private theorem eqK {x y : K} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

private instance : Group K where
  mul x y := ⟨x.a + (2 : ZMod 7) ^ x.b.val * y.a,x.b+y.b⟩
  one := ⟨0,0⟩
  inv x := ⟨-((2 : ZMod 7) ^ (-x.b).val * x.a),-x.b⟩
  mul_assoc x y z := by
    have hh : ∀ u v : ZMod 9, (2:ZMod 7)^(u+v).val = 2^u.val*2^v.val := by decide
    apply eqK
    · change (x.a + 2 ^ x.b.val * y.a) + 2 ^ (x.b+y.b).val*z.a =
        x.a + 2 ^ x.b.val*(y.a + 2 ^ y.b.val*z.a)
      rw [hh]; ring
    · exact add_assoc _ _ _
  one_mul x := by
    apply eqK
    · change 0 + (2 : ZMod 7) ^ (0 : ZMod 9).val * x.a = _
      simp
    · exact zero_add _
  mul_one x := by
    apply eqK
    · change x.a + 2 ^ x.b.val * 0 = _
      simp
    · exact add_zero _
  inv_mul_cancel x := by
    apply eqK
    · exact neg_add_cancel _
    · exact neg_add_cancel _

private def cK (x : K) : Fin 5 :=
  if x.b.val%3≠0 then 4 else if x.a=0 then (if x.b=0 then 0 else 1)
  else if x.b=0 then 2 else 3

private def rK : Fin 5 → K := ![⟨0,0⟩,⟨0,3⟩,⟨1,0⟩,⟨1,3⟩,⟨0,1⟩]

end Amicable

open Amicable OMA.S_mo_335577 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_335577.main := by
  have hh : ∀ x : H, isPowerConj 16 x (rH (cH x)) ∧ isPowerConj 16 (rH (cH x)) x := by
    unfold isPowerConj; decide +kernel
  have hk : ∀ x : K, isPowerConj 21 x (rK (cK x)) ∧ isPowerConj 21 (rK (cK x)) x := by
    unfold isPowerConj; decide +kernel
  have hH := count cH rH (by decide) (fun N _ x => ⟨power_mem N (hh x).1,power_mem N (hh x).2⟩)
  have hK := count cK rK (by decide) (fun N _ x => ⟨power_mem N (hk x).1,power_mem N (hk x).2⟩)
  have a : total cH = 95 := by decide +kernel
  have b : total cK = 95 := by decide +kernel
  have p : Nat.card H = 32 := by rw [Nat.card_eq_fintype_card]; decide
  have q : Nat.card K = 63 := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨H,K,inferInstance,inferInstance,inferInstance,inferInstance,by rw [p]; decide,
    by rw [q]; decide,by omega,by omega⟩

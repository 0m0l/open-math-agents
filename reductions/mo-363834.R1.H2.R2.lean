import OMAReductions.R_mo_363834_R1

/-!
A minimal obstruction gives an anchored integer matrix. H1 is a rigidity
question about its projected labels. H2 is a finite modular certificate
question, with no ambient group quantified and a modulus computed solely
from the collisions. The modulus need not be squarefree.
-/
namespace OMA.R_mo_363834_R1_H2_R2

open scoped Matrix
open Classical

-- Rigidity for a minimal hitting family with cancellation and no crossed pairs.
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
  ∀ D : Finset ((Fin n × Fin n) × (Fin n × Fin n)),
    (∀ i j k l, (((i,j),(k,l)) ∈ D ↔ ((j,i),(k,l)) ∈ D)) →
    (∀ i j k l, (((i,j),(k,l)) ∈ D ↔ ((k,l),(i,j)) ∈ D)) →
    (∀ i j k l, ((i,j),(k,l)) ∈ D → ((i,l),(k,j)) ∈ D → i = k) →
    (∀ π : Equiv.Perm (Fin n), ∃ i j, i ≠ j ∧
      ((π i,π (finRotate _ i)),(π j,π (finRotate _ j))) ∈ D) →
    (∀ m : ℕ, 5 ≤ m → m < n → ∀ g : Fin m → Fin n, Function.Injective g →
      ∃ π : Equiv.Perm (Fin m), ∀ i j,
        ((g (π i),g (π (finRotate _ i))),(g (π j),g (π (finRotate _ j)))) ∈ D → i = j) →
    ∀ y : Fin n → ℤ,
      (∀ e ∈ D, y e.1.1 + y e.1.2 = y e.2.1 + y e.2.2) →
      ∀ i j, y i = y j

-- One test at the Gram determinant, removing precisely its two-primary part.
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
  ∀ D : Finset ((Fin n × Fin n) × (Fin n × Fin n)),
    (∀ π : Equiv.Perm (Fin n), ∃ i j, i ≠ j ∧
      ((π i,π (finRotate _ i)),(π j,π (finRotate _ j))) ∈ D) →
    ∀ o : Fin n,
    let u : Fin n → Fin n → ℤ := fun i a => if i = a then 1 else 0
    let B : Matrix (Option D) (Fin n) ℤ := Matrix.of fun r a =>
      match r with
      | none => u o a
      | some e => u e.val.1.1 a + u e.val.1.2 a - (u e.val.2.1 a + u e.val.2.2 a)
    let d := (Bᴴ * B).det
    d ≠ 0 →
    ∃ (i j : Fin n) (w : Option D → Fin d.natAbs), i ≠ j ∧
      ∀ a, d ∣ (2:ℤ)^(d.natAbs.factorization 2) * (u i a - u j a) - ∑ r, (w r).val * B r a

lemma odd_cancel {G : Type} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G)) (x : G) (k : ℕ) (h : (2:ℤ)^k • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_smul] at h
    apply ih
    let y := (2:ℤ)^k • x
    have h2 : (2:ℕ) • y = 0 := by
      change ((2:ℕ):ℤ) • y = 0 at h
      rw [natCast_zsmul] at h
      exact h
    obtain ⟨t, ht⟩ := hG
    have he : Fintype.card G • y = 0 := card_nsmul_eq_zero
    rw [ht, add_smul, mul_comm 2 t, mul_smul, h2, smul_zero, zero_add, one_smul] at he
    exact he

-- Matrix multiplication acting on a tuple in an arbitrary additive abelian group.
private lemma compose_zero {I J K G : Type} [Fintype I] [Fintype J] [AddCommGroup G]
    (A : Matrix K I ℤ) (B : Matrix I J ℤ) (x : J → G)
    (h : ∀ r, ∑ a, B r a • x a = 0) (s : K) :
    ∑ a, (A * B) s a • x a = 0 := by
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, h, smul_zero, Finset.sum_const_zero]

private lemma det_kills {I J G : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [AddCommGroup G] (B : Matrix I J ℤ) (x : J → G)
    (h : ∀ r, ∑ a, B r a • x a = 0) (i : J) :
    (Bᴴ * B).det • x i = 0 := by
  have h' := compose_zero (Bᴴ * B).adjugate (Bᴴ * B) x (compose_zero Bᴴ B x h) i
  rw [Matrix.adjugate_mul] at h'
  simpa [Matrix.smul_apply, Matrix.one_apply, ite_smul] using h'

private lemma rigid_det {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (B : Matrix I J ℤ) (rigid : ∀ y : J → ℤ, (∀ r, ∑ a, B r a * y a = 0) → y = 0) :
    (Bᴴ * B).det ≠ 0 := by
  intro h
  obtain ⟨y, hy, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have he := (Matrix.conjTranspose_mul_self_mulVec_eq_zero B y).mp hz
  exact hy (rigid y (fun r => congrFun he r))

private lemma eval_unit {J G : Type} [Fintype J] [DecidableEq J] [AddCommGroup G]
    (x : J → G) (i : J) :
    ∑ a, (if i = a then (1:ℤ) else 0) • x a = x i := by
  simp [ite_smul]

private lemma eval_unit_int {J : Type} [Fintype J] [DecidableEq J]
    (x : J → ℤ) (i : J) :
    ∑ a, (if i = a then (1:ℤ) else 0) * x a = x i := by
  simp [ite_mul]

private lemma modular_exclude {I J G : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [AddCommGroup G] [Fintype G] (hG : Odd (Fintype.card G))
    (B : Matrix I J ℤ) (x : J → G) (inj : Function.Injective x)
    (h : ∀ r, ∑ a, B r a • x a = 0) (i j : J) (k : ℕ) (w : I → ℤ)
    (cong : ∀ a, (Bᴴ * B).det ∣ (2:ℤ)^k *
      ((if i = a then (1:ℤ) else 0) - (if j = a then (1:ℤ) else 0)) - ∑ r, w r * B r a) :
    i = j := by
  apply inj
  apply sub_eq_zero.mp
  apply odd_cancel hG _ k
  have local_eq (a : J) :
      ((2:ℤ)^k * ((if i = a then (1:ℤ) else 0) -
        (if j = a then (1:ℤ) else 0))) • x a = (∑ r, w r * B r a) • x a := by
    rw [← sub_eq_zero, ← sub_smul]
    obtain ⟨t, ht⟩ := cong a
    rw [ht, mul_comm, mul_smul, det_kills B x h, smul_zero]
  calc
    _ = ∑ a, ((2:ℤ)^k * ((if i = a then (1:ℤ) else 0) -
           (if j = a then (1:ℤ) else 0))) • x a := by
      simp only [mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, eval_unit]
    _ = ∑ a, (∑ r, w r * B r a) • x a := Finset.sum_congr rfl fun a _ => local_eq a
    _ = ∑ r, w r • ∑ a, B r a • x a := by
      simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun r _ => by rw [h r, smul_zero]

private lemma orderings {G : Type} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G)) (rigidity : H1) (test : H2) (n : ℕ) :
    5 ≤ n → ∀ x : Fin n → G, Function.Injective x →
      ∃ π : Equiv.Perm (Fin n), Function.Injective (fun i =>
        x (π i) + x (π (finRotate _ i))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x hx
    let o : Fin n := ⟨0, by omega⟩
    let D := Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
      x e.1.1 + x e.1.2 = x e.2.1 + x e.2.2)
    have mem (e : (Fin n × Fin n) × (Fin n × Fin n)) :
        e ∈ D ↔ x e.1.1 + x e.1.2 = x e.2.1 + x e.2.2 := by simp [D]
    have swap (i j k l : Fin n) : ((i,j),(k,l)) ∈ D ↔ ((j,i),(k,l)) ∈ D := by
      rw [mem, mem]
      dsimp only
      rw [add_comm (x i)]
    have flip (i j k l : Fin n) : ((i,j),(k,l)) ∈ D ↔ ((k,l),(i,j)) ∈ D := by
      rw [mem,mem]
      exact eq_comm
    have cross (i j k l : Fin n) (h : ((i,j),(k,l)) ∈ D)
        (h' : ((i,l),(k,j)) ∈ D) : i = k := by
      rw [mem] at h h'
      dsimp only at h h'
      apply hx
      apply sub_eq_zero.mp
      apply odd_cancel hG _ 1
      rw [pow_one, show (2:ℤ) = 1 + 1 by decide, add_smul, one_smul]
      calc
        _ = (x i + x j) + (x i + x l) - ((x k + x l) + (x k + x j)) := by abel
        _ = 0 := by rw [h, h', sub_self]
    by_contra fail
    have hit (π : Equiv.Perm (Fin n)) : ∃ i j, i ≠ j ∧
        ((π i,π (finRotate _ i)),(π j,π (finRotate _ j))) ∈ D := by
      by_contra none
      apply fail
      refine ⟨π, ?_⟩
      intro i j he
      by_contra ne
      exact none ⟨i,j,ne,(mem _).mpr he⟩
    have small (m : ℕ) (hm : 5 ≤ m) (lt : m < n)
        (g : Fin m → Fin n) (hg : Function.Injective g) :
        ∃ π : Equiv.Perm (Fin m), ∀ i j,
          ((g (π i),g (π (finRotate _ i))),(g (π j),g (π (finRotate _ j)))) ∈ D → i = j := by
      obtain ⟨π,hπ⟩ := ih m lt hm (x ∘ g) (hx.comp hg)
      exact ⟨π,fun i j he => hπ ((mem _).mp he)⟩
    let u : Fin n → Fin n → ℤ := fun i a => if i = a then 1 else 0
    let B : Matrix (Option D) (Fin n) ℤ := Matrix.of fun r a =>
      match r with
      | none => u o a
      | some e => u e.val.1.1 a + u e.val.1.2 a - (u e.val.2.1 a + u e.val.2.2 a)
    have det : (Bᴴ * B).det ≠ 0 := by
      apply rigid_det B
      intro y hy
      have anchor : y o = 0 := by
        have h := hy none
        simp only [B, Matrix.of_apply, u, eval_unit_int] at h
        exact h
      have consistent : ∀ e ∈ D, y e.1.1 + y e.1.2 = y e.2.1 + y e.2.2 := by
        intro e he
        have h := hy (some ⟨e, he⟩)
        simp only [B, Matrix.of_apply, u, sub_mul, add_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, eval_unit_int] at h
        exact sub_eq_zero.mp h
      funext i
      exact (rigidity n hn D swap flip cross hit small y consistent i o).trans anchor
    obtain ⟨i,j,w,ne,cong⟩ := test n hn D hit o det
    let z : Fin n → G := fun t => x t - x o
    have hz : Function.Injective z := fun _ _ he => hx (sub_left_inj.mp he)
    have holds (r : Option D) : ∑ a, B r a • z a = 0 := by
      cases r with
      | none => simp only [B, Matrix.of_apply, u, eval_unit, z, sub_self]
      | some e =>
        simp only [B, Matrix.of_apply, u, sub_smul, add_smul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, eval_unit]
        have h := (mem _).mp e.property
        dsimp only [z]
        rw [sub_add_sub_comm, sub_add_sub_comm (x e.val.2.1), h, sub_self]
    exact ne (modular_exclude hG B z hz holds i j ((Bᴴ * B).det.natAbs.factorization 2)
      (fun r => (w r).val) cong)

theorem main : H1 → H2 → OMA.R_mo_363834_R1.H2 := by
  intro rigidity test G _ _ hG _ A hn
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (show Fintype.card A = A.card by simp)).symm
  let x : Fin A.card → G := fun i => e i
  have hx : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨π, hπ⟩ := orderings hG rigidity test A.card hn x hx
  exact ⟨π.trans e, hπ⟩

end OMA.R_mo_363834_R1_H2_R2

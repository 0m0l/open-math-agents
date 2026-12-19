import OMAStatements.S_mo_44799
import Mathlib

-- Problem: standard polynomials applied to matrices (MathOverflow 44799)
-- For even r, S_r vanishes as soon as one argument is 1: pairing positions 2m and 2m+1,
-- moving the 1 to the partner position is a sign-reversing involution on permutations that
-- keeps the product. S_r is multilinear, so shifting each argument by a scalar multiple of 1
-- adds only terms with some argument equal to (a scalar times) 1, which vanish.

namespace OMA.P44799

open Equiv OMA.S_mo_44799

theorem adj {M : Type*} [Monoid M] : ∀ (p n : ℕ) (g : Fin n → M) (hp : p + 1 < n),
    Commute (g ⟨p, by omega⟩) (g ⟨p + 1, hp⟩) →
    (List.ofFn (fun i => g (swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩ i))).prod =
      (List.ofFn g).prod := by
  intro p
  induction p with
  | zero =>
    intro n g hp hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [List.ofFn_succ, List.prod_cons]
    have e0 : swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, hp⟩ 0 = 1 := swap_apply_left _ _
    have e1 : swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, hp⟩ (Fin.succ 0) = 0 :=
      swap_apply_right _ _
    have e2 : ∀ i : Fin m,
        swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, hp⟩ i.succ.succ = i.succ.succ := by
      intro i
      apply swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; simp at this
      · intro h; have := congrArg Fin.val h; simp at this
    rw [e0, e1]
    simp only [e2]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    exact hc.eq.symm
  | succ p ih =>
    intro n g hp hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.ofFn_succ, List.prod_cons]
    have e0 : swap (⟨p + 1, by omega⟩ : Fin (m + 1)) ⟨p + 1 + 1, hp⟩ 0 = 0 := by
      apply swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; simp at this
      · intro h; have := congrArg Fin.val h; simp at this
    have e1 : ∀ i : Fin m, swap (⟨p + 1, by omega⟩ : Fin (m + 1)) ⟨p + 1 + 1, hp⟩ i.succ =
        (swap (⟨p, by omega⟩ : Fin m) ⟨p + 1, by omega⟩ i).succ := by
      intro i
      have h1 : (⟨p + 1, by omega⟩ : Fin (m + 1)) = (⟨p, by omega⟩ : Fin m).succ := rfl
      have h2 : (⟨p + 1 + 1, hp⟩ : Fin (m + 1)) = (⟨p + 1, by omega⟩ : Fin m).succ := rfl
      rw [h1, h2]
      exact (Fin.succ_injective m).swap_apply _ _ _
    rw [e0]
    simp only [e1]
    congr 1
    exact ih m (fun i => g i.succ) (by omega) hc

theorem key {R : Type*} [Ring R] {r : ℕ} (hr : Even r) (x : Fin r → R) (j : Fin r)
    (hj : x j = 1) : stdPoly x = 0 := by
  obtain ⟨t, ht⟩ := hr
  let pt : Fin r → Fin r := fun p =>
    if h : p.val % 2 = 0 then ⟨p.val + 1, by have := p.2; omega⟩ else ⟨p.val - 1, by have := p.2; omega⟩
  have pt_val : ∀ p : Fin r, (pt p).val = if p.val % 2 = 0 then p.val + 1 else p.val - 1 := by
    intro p; simp only [pt]; split_ifs <;> rfl
  have pt_pt : ∀ p, pt (pt p) = p := by
    intro p; apply Fin.ext; rw [pt_val, pt_val]; split_ifs <;> omega
  have pt_ne : ∀ p, pt p ≠ p := by
    intro p h; have := congrArg Fin.val h; rw [pt_val] at this; split_ifs at this <;> omega
  have prod_eq : ∀ (σ : Perm (Fin r)),
      (List.ofFn fun i => x ((σ * swap (σ⁻¹ j) (pt (σ⁻¹ j))) i)).prod =
        (List.ofFn fun i => x (σ i)).prod := by
    intro σ
    set a := σ⁻¹ j
    have ha : x (σ a) = 1 := by simp [a, hj]
    simp only [Perm.mul_apply]
    by_cases hev : a.val % 2 = 0
    · have hb : pt a = ⟨a.val + 1, by have := a.2; omega⟩ := by
        apply Fin.ext; rw [pt_val]; simp [hev]
      rw [hb]
      have := adj a.val r (fun i => x (σ i)) (by have := a.2; omega)
        (by simp only [Fin.eta, ha]; exact Commute.one_left _)
      simpa using this
    · have hb : pt a = ⟨a.val - 1, by omega⟩ := by
        apply Fin.ext; rw [pt_val]; simp [hev]
      rw [hb, swap_comm]
      have := adj (a.val - 1) r (fun i => x (σ i)) (by omega)
        (by
          have e : (⟨a.val - 1 + 1, by omega⟩ : Fin r) = a := by apply Fin.ext; simp; omega
          simp only [e, ha]; exact Commute.one_right _)
      have e : (⟨a.val - 1 + 1, by omega⟩ : Fin r) = a := by apply Fin.ext; simp; omega
      simp only [e] at this
      exact this
  unfold stdPoly
  refine Finset.sum_involution (fun σ _ => σ * swap (σ⁻¹ j) (pt (σ⁻¹ j))) ?_ ?_ ?_ ?_
  · intro σ _
    rw [prod_eq σ, Perm.sign_mul, Perm.sign_swap (pt_ne _).symm]
    simp
  · intro σ _ _ h
    have h2 : swap (σ⁻¹ j) (pt (σ⁻¹ j)) = 1 := by
      have := congrArg (fun τ => σ⁻¹ * τ) h
      simpa [← mul_assoc] using this
    have h3 := congrArg (fun τ : Perm (Fin r) => τ (σ⁻¹ j)) h2
    simp only [swap_apply_left, Perm.one_apply] at h3
    exact pt_ne _ h3
  · intro σ _; exact Finset.mem_univ _
  · intro σ _
    have hinv : (σ * swap (σ⁻¹ j) (pt (σ⁻¹ j)))⁻¹ j = pt (σ⁻¹ j) := by
      simp [mul_inv_rev, swap_inv, Perm.mul_apply]
    rw [hinv, pt_pt, swap_comm, mul_assoc, swap_mul_self, mul_one]

theorem main' (k : Type) [Field k] (n r : ℕ) (hr : Even r)
    (A : Fin r → Matrix (Fin n) (Fin n) k) (α : Fin r → k) :
    stdPoly (fun i => A i + α i • (1 : Matrix (Fin n) (Fin n) k)) = stdPoly A := by
  classical
  let F : MultilinearMap k (fun _ : Fin r => Matrix (Fin n) (Fin n) k)
      (Matrix (Fin n) (Fin n) k) :=
    ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤˣ) : ℤ) •
      (MultilinearMap.mkPiAlgebraFin k r (Matrix (Fin n) (Fin n) k)).domDomCongr σ
  have hF : ∀ v, F v = stdPoly v := by
    intro v
    simp [F, stdPoly, MultilinearMap.mkPiAlgebraFin_apply]
  rw [← hF, ← hF]
  have e : (fun i => A i + α i • (1 : Matrix (Fin n) (Fin n) k)) =
      A + (fun i => α i • (1 : Matrix (Fin n) (Fin n) k)) := rfl
  rw [e, MultilinearMap.map_add_univ, Finset.sum_eq_single Finset.univ]
  · simp
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra h
      push Not at h
      exact hs (Finset.eq_univ_of_forall h)
    set v := s.piecewise A (fun i => α i • (1 : Matrix (Fin n) (Fin n) k))
    have hvi : v i = α i • (1 : Matrix (Fin n) (Fin n) k) := Finset.piecewise_eq_of_notMem _ _ _ hi
    have hv : v = Function.update v i (α i • (1 : Matrix (Fin n) (Fin n) k)) := by
      rw [← hvi, Function.update_eq_self]
    rw [hv, F.map_update_smul, hF, key hr _ i (by simp), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end OMA.P44799

theorem OMA.solution : type_of% @OMA.S_mo_44799.main := by
  intro k _ n r hr A α
  exact OMA.P44799.main' k n r hr A α

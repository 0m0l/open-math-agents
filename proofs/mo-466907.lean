import OMAStatements.S_mo_466907
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Basic

namespace OMA.S_mo_466907.Sol

variable {P M : Type} [Preorder P] [AddCommGroup M] {n : ℕ}

private lemma face_face (i j : Fin (n + 2)) (σ : Simplex P (n + 2)) (hij : i ≤ j) :
    face j (face i.castSucc σ) = face i (face j.succ σ) := by
  apply Subtype.ext
  funext k
  apply congrArg σ.val
  simp only [Fin.succAbove]
  split_ifs <;> apply Fin.ext <;>
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma cancel_pairs {m : ℕ} (a : Fin (m + 1) → Fin m → M)
    (h : ∀ i j : Fin m, i ≤ j → a i.castSucc j + a j.succ i = 0) :
    ∑ i, ∑ j, a i j = 0 := by
  let u := fun (i : Fin (m + 1)) (j : Fin m) => if i.val ≤ j.val then a i j else 0
  let v := fun (i : Fin (m + 1)) (j : Fin m) => if i.val ≤ j.val then 0 else a i j
  have ha (i : Fin (m + 1)) (j : Fin m) : a i j = u i j + v i j := by
    unfold u v
    split <;> simp
  simp only [ha, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i => ∑ j, u i j), Fin.sum_univ_succ (fun i => ∑ j, v i j)]
  have hu : ∑ j, u (Fin.last m) j = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (Nat.not_le_of_lt j.isLt)
  have hv : ∑ j, v 0 j = 0 :=
    Finset.sum_eq_zero fun j _ => if_pos (Nat.zero_le _)
  rw [hu, hv, add_zero, zero_add]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold u v
  rw [Fin.val_castSucc, Fin.val_succ]
  by_cases hij : i.val ≤ j.val
  · rw [if_pos hij, if_neg (show ¬ j.val + 1 ≤ i.val by omega)]
    exact h i j hij
  · rw [if_neg hij, if_pos (show j.val + 1 ≤ i.val by omega), add_zero]

private lemma square_zero (n : ℕ) (f : Simplex P n → M) (σ : Simplex P (n + 2)) :
    coboundary (n + 1) (coboundary n f) σ = 0 := by
  simp only [coboundary, Finset.smul_sum, smul_smul, ← pow_add]
  apply cancel_pairs
  intro i j hij
  rw [face_face i j σ hij, Fin.val_castSucc, Fin.val_succ,
    show j.val + 1 + i.val = i.val + j.val + 1 by omega,
    pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

private def cone (t : P) (ht : ∀ p : P, p ≤ t) (σ : Simplex P n) : Simplex P (n + 1) :=
  ⟨Fin.snoc σ.1 t, by
    intro a b hab
    cases b using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact ht _
    | cast j =>
      cases a using Fin.lastCases with
      | last => exact False.elim (not_le_of_gt (Fin.castSucc_lt_last j) hab)
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact σ.2 (Fin.castSucc_le_castSucc_iff.mp hab)⟩

private lemma face_last_cone (t : P) (ht : ∀ p : P, p ≤ t) (σ : Simplex P n) :
    face (Fin.last (n + 1)) (cone t ht σ) = σ := by
  ext k
  simp [face, cone]

private lemma face_castSucc_cone (t : P) (ht : ∀ p : P, p ≤ t)
    (j : Fin (n + 2)) (σ : Simplex P (n + 1)) :
    face j.castSucc (cone t ht σ) = cone t ht (face j σ) := by
  ext k
  cases k using Fin.lastCases with
  | last =>
    simp only [face, cone, Function.comp_apply,
      Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j), Fin.snoc_last]
  | cast m =>
    simp only [face, cone, Function.comp_apply, Fin.castSucc_succAbove_castSucc,
      Fin.snoc_castSucc]

private lemma cone_contract (t : P) (ht : ∀ p : P, p ≤ t) (n : ℕ)
    (f : Simplex P (n + 1) → M)
    (hf : ∀ σ : Simplex P (n + 2), coboundary (n + 1) f σ = 0)
    (σ : Simplex P (n + 1)) :
    coboundary n (fun τ => (-1 : ℤ) ^ (n + 1) • f (cone t ht τ)) σ = f σ := by
  have h := hf (cone t ht σ)
  rw [coboundary, Fin.sum_univ_castSucc] at h
  simp only [face_castSucc_cone, face_last_cone, Fin.val_castSucc, Fin.val_last] at h
  rw [pow_succ (-1 : ℤ) (n + 1), mul_neg_one, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  calc
    _ = (-1 : ℤ) ^ (n + 1) •
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • f (cone t ht (face j σ)) := by
      rw [coboundary, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    _ = f σ := by
      rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul]
      simp

private lemma cone_h0 (t : P) (ht : ∀ p : P, p ≤ t) (f : Simplex P 0 → M)
    (hf : ∀ σ : Simplex P 1, coboundary 0 f σ = 0) (σ : Simplex P 0) :
    f σ = f ⟨fun _ => t, fun _ _ _ => le_refl t⟩ := by
  have h := hf (cone t ht σ)
  have hface0 : face 0 (cone t ht σ) = ⟨fun _ => t, fun _ _ _ => le_refl t⟩ := by
    ext k
    rw [show k = 0 by omega]
    rfl
  have hface1 : face 1 (cone t ht σ) = σ := face_last_cone t ht σ
  rw [coboundary, Fin.sum_univ_two, hface0, hface1] at h
  simp [← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm

variable {G : Type} [Group G] {ℱ : Set (Subgroup G)}

private lemma leftTranslate_univ (g : G) :
    leftTranslate g (Set.univ : Set G) = Set.univ := by
  ext x
  simp only [leftTranslate, Set.mem_image, Set.mem_univ, true_and, iff_true]
  exact ⟨g⁻¹ * x, mul_inv_cancel_left g x⟩

private lemma act_cone (htop : (Set.univ : Set G) ∈ CosetPoset G ℱ)
    (ht : ∀ p : { S : Set G // S ∈ CosetPoset G ℱ }, p ≤ ⟨Set.univ, htop⟩)
    (g : G) (σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n) :
    actSimplex g (cone ⟨Set.univ, htop⟩ ht σ) =
      cone ⟨Set.univ, htop⟩ ht (actSimplex g σ) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  cases k using Fin.lastCases with
  | last => simp [actSimplex, cone, leftTranslate_univ]
  | cast j => simp [actSimplex, cone]

end OMA.S_mo_466907.Sol

open OMA.S_mo_466907 OMA.S_mo_466907.Sol

theorem OMA.solution : type_of% @OMA.S_mo_466907.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ M _ n
    exact ⟨face_face, square_zero n⟩
  · intro G _ ℱ M _ n f hf g σ
    unfold coboundary
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun x : M => (-1 : ℤ) ^ i.val • x) (hf g (face i σ))
  · intro P _ M _ t ht
    exact ⟨fun n f hf => ⟨fun τ => (-1 : ℤ) ^ (n + 1) • f (cone t ht τ),
      cone_contract t ht n f hf⟩, cone_h0 t ht⟩
  · intro G _ ℱ M _ h n f hi hf
    obtain ⟨H, hH, hu⟩ := h
    have htop : (Set.univ : Set G) ∈ CosetPoset G ℱ := by
      refine ⟨1, H, hH, ?_⟩
      rw [hu]
      exact (leftTranslate_univ 1).symm
    let t : { S : Set G // S ∈ CosetPoset G ℱ } := ⟨Set.univ, htop⟩
    have ht : ∀ p : { S : Set G // S ∈ CosetPoset G ℱ }, p ≤ t :=
      fun _ x _ => Set.mem_univ x
    refine ⟨fun τ => (-1 : ℤ) ^ (n + 1) • f (cone t ht τ), ?_, cone_contract t ht n f hf⟩
    intro g τ
    dsimp only
    rw [← act_cone htop ht g τ, hi g]

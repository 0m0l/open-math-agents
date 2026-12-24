import OMAStatements.S_mo_358036
import Mathlib


namespace OMA.S_mo_358036

variable {k A M : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
noncomputable def TT (f : Cochains k A M) (a : A) (n : ℕ) : M :=
  ∑ j : Fin n, f n (Function.update (fun _ => a) j (a * a))

theorem sign_zero : sign k 0 = 1 := by simp [sign]

theorem sign_one : sign k 1 = -1 := by simp [sign]

theorem before_one {n : ℕ} (j : Fin n) : before (fun _ => (1 : ℤ)) j = 0 := by
  simp [before]

theorem internal_eq (D : Data k A M) (a : A) (ha : D.dA a + a * a = 0) (f : Cochains k A M)
    (n : ℕ) : internal D f n (fun _ => 1) (fun _ => a) = TT f a n := by
  unfold internal TT
  have h : -D.dA a = a * a := by rw [eq_neg_of_add_eq_zero_left ha, neg_neg]
  simp [before_one, sign_zero, h]

theorem adjacent_eq (a : A) (f : Cochains k A M) (n : ℕ) :
    adjacent f n (fun _ => 1) (fun _ => a) = - TT f a n := by
  unfold adjacent TT
  simp [before_one, sign_one, ← Finset.sum_neg_distrib]

theorem cob_zero (D : Data k A M) (a : A) (ha : D.dA a + a * a = 0) (q : ℤ) (f : Cochains k A M) :
    coboundary D q f 0 (fun _ => 1) (fun _ => a) = D.dM (f 0 (fun _ => a)) - sign k q • TT f a 0 := by
  simp only [coboundary]
  rw [internal_eq D a ha]

theorem cob_succ (D : Data k A M) (a : A) (ha : D.dA a + a * a = 0) (q : ℤ) (f : Cochains k A M)
    (n : ℕ) :
    coboundary D q f (n + 1) (fun _ => 1) (fun _ => a) =
      D.dM (f (n + 1) (fun _ => a)) - sign k q • TT f a (n + 1) + sign k q • TT f a n
        + D.l a (f n (fun _ => a)) - sign k q • D.r (f n (fun _ => a)) a := by
  simp only [coboundary]
  rw [internal_eq D a ha, adjacent_eq]
  simp [sign_zero]

theorem telescope (D : Data k A M) (a : A) (ha : D.dA a + a * a = 0) (q : ℤ) (f : Cochains k A M)
    (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), coboundary D q f n (fun _ => 1) (fun _ => a)) =
      D.dM (∑ n ∈ Finset.range (N + 1), f n (fun _ => a)) - sign k q • TT f a N
        + D.l a (∑ n ∈ Finset.range N, f n (fun _ => a))
        - sign k q • D.r (∑ n ∈ Finset.range N, f n (fun _ => a)) a := by
  induction N with
  | zero => simp [cob_zero D a ha]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, cob_succ D a ha]
    simp only [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ N, map_add,
      LinearMap.add_apply, smul_add]
    abel


end OMA.S_mo_358036

open OMA.S_mo_358036

theorem OMA.solution : type_of% @OMA.S_mo_358036.main := by
  intro _ _ _ _ _ _ _ _ D a ha1 hMC q f hf N hN
  have hfa : ∀ n, f n (fun _ => a) ∈ D.GM q := by
    intro n
    have := hf n (fun _ => 1) (fun _ => a) (fun _ => ha1)
    simpa using this
  have part2 : (∑ n ∈ Finset.range (N+1), coboundary D q f n (fun _ => 1) (fun _ => a)) =
      twisted D a q (∑ n ∈ Finset.range N, f n (fun _ => a)) := by
    rw [telescope D a hMC, Finset.sum_range_succ, hN N le_rfl]
    have : TT f a N = 0 := by simp [TT, hN N le_rfl]
    simp [this, twisted]
  refine ⟨Submodule.sum_mem _ (fun n _ => hfa n), part2, ?_⟩
  intro hcoc
  rw [← part2]
  exact Finset.sum_eq_zero (fun n _ => hcoc n _ _ (fun _ => ha1))

import OMAStatements.S_mo_403519
import Mathlib

-- Problem: mo-403519
-- Upstream: https://mathoverflow.net/questions/403519
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_403519
open OMA.S_mo_403519

abbrev D := ℤ × ℤ
abbrev M := ModuleCat.of ℤ D
abbrev W := ModuleCat.of ℤ (ℤ → D)

def times : D →ₗ[ℤ] D →ₗ[ℤ] D where
  toFun a :=
    { toFun := fun b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp

def pr (d i : ℤ) : D →ₗ[ℤ] D where
  toFun a := (if i = 0 then a.1 else 0, if i = d then a.2 else 0)
  map_add' := by intros; ext <;> split_ifs <;> simp
  map_smul' := by intros; ext <;> split_ifs <;> simp

def dual (d : ℤ) (hd : d ≠ 0) : KoszulAlgebra M where
  mul := times
  unit := (1, 0)
  assoc := by intros; ext <;> simp [times] <;> ring
  unit_mul := by intros; simp [times]
  mul_unit := by intros; simp [times]
  proj := pr d
  proj_proj := by
    intro i j a
    simp only [pr, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> first | rfl | grind
  finite_sum := by
    intro a
    refine ⟨{d, 0}, ?_, ?_⟩
    · simp [pr]; grind
    · simp [hd, Ne.symm hd, pr]
  unit_degree := by simp [pr]
  mul_degree := by
    intro i j a b ha hb
    change pr d (i+j) (times a b) = times a b
    rw [← ha, ← hb]
    ext <;> simp [pr, times] <;> grind
  koszul := by
    intro i j a b ha hb
    change times a b = if Even (i*j) then times b a else -times b a
    rw [← ha, ← hb]
    by_cases h : Even (i*j)
    · rw [if_pos h]
      ext <;> simp [times] <;> ring
    · have hi : i ≠ 0 := by rintro rfl; simp at h
      have hj : j ≠ 0 := by rintro rfl; simp at h
      simp [times, pr, hi, hj, h]

def coord (i : ℤ) : W →ₗ[ℤ] M := LinearMap.proj i

variable {P : Presentation ℤ} (A : ℤ → Model P M)

def act (k : ℕ) (g : P.Gen k) : MultilinearMap ℤ (fun _ : Fin k => W) W :=
  MultilinearMap.pi (M' := fun _ : ℤ => D)
    (fun i => ((A i).action k g).compLinearMap (fun _ => coord i))

lemma eval_coord {n : ℕ} (x : Fin n → W) (i : ℤ) (t : Tree P.Gen n) :
    coord i (t.eval (M := W) (act A) x) =
      t.eval (M := M) (A i).action (fun j => coord i (x j)) := by
  induction t with
  | input => rfl
  | node g c ih =>
    rw [Tree.eval, Tree.eval]
    exact congrArg ((A i).action _ g) (funext ih)

lemma sum_coord {n : ℕ} (x : Fin n → W) (i : ℤ) (s : OperadicTree P.Gen n →₀ ℤ) :
    coord i (s.sum (fun t a => a • t.1.eval (M := W) (act A) x)) =
      s.sum (fun t a => a • t.1.eval (M := M) (A i).action (fun j => coord i (x j))) := by
  simp only [Finsupp.sum, map_sum, map_smul]
  exact Finset.sum_congr rfl fun t _ => congrArg (fun z : M => s t • z) (eval_coord A x i t.1)

def productModel : Model P W where
  action := act A
  respects := by
    intro n r x
    funext i
    exact (sum_coord A x i _).trans (((A i).respects n r _).trans (sum_coord A x i _).symm)

end OMA.Aux_mo_403519

open OMA.Aux_mo_403519 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403519.main) := by
  intro h
  obtain ⟨E⟩ := h ℤ
  let B := fun i : ℤ => dual (if i = 0 then 1 else i) (by split <;> simp_all)
  let A := fun i => (E.identify M).symm (B i)
  let T := productModel A
  let x : W := fun _ => (0, 1)
  obtain ⟨s, hs, _⟩ := (E.identify W T).finite_sum x
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (insert 0 s)
  simp only [Finset.mem_insert, not_or] at hi
  have hp := ((E.preserves T (A i) (coord i)).mp (by intro n g y; rfl)).2.2 i x
  rw [hs i hi.2, map_zero, show E.identify M (A i) = B i from
    (E.identify M).apply_symm_apply _] at hp
  have he := congrArg Prod.snd hp
  change (0 : ℤ) = (if i = (if i = 0 then 1 else i) then 1 else 0) at he
  simp [hi.1] at he

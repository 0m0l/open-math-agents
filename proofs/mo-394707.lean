import OMAStatements.S_mo_394707
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_394707
open scoped BigOperators

namespace OMA.P_mo_394707

lemma sum_eq (m : Nat) (f : Fin m → Rat) : finSum m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma nsum_eq (m : Nat) (f : Fin m → Nat) : finSumNat m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSumNat]
  | succ m ih => rw [finSumNat, ih, Fin.sum_univ_castSucc]; rfl

lemma affine (D : BratteliDiagram) (n : Nat) (u v : Fin (D.rank (n+1)) → Rat)
    (t : Rat) (j : Fin (D.rank n)) :
    pullbackWeight D n (fun i => t * u i + (1-t) * v i) j =
      t * pullbackWeight D n u j + (1-t) * pullbackWeight D n v j := by
  simp only [pullbackWeight, sum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma normalized_pull (D : BratteliDiagram) (n : Nat) (s : TracialState D (n+1)) :
    finSum (D.rank n) (fun j => (blockDim D n j : Rat) * pullbackWeight D n s.weight j) = 1 := by
  have h := s.normalized
  simp only [sum_eq, blockDim, nsum_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul] at h
  simp only [sum_eq, pullbackWeight, Finset.mul_sum]
  rw [Finset.sum_comm, ← h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma state_eq {D : BratteliDiagram} {s t : AFTracialState D}
    (h : ∀ n, s.level n = t.level n) : s = t := by
  cases s
  cases t
  congr
  exact funext h

lemma level_eq {D : BratteliDiagram} {n : Nat} {s t : TracialState D n}
    (h : ∀ j, s.weight j = t.weight j) : s = t := by
  cases s
  cases t
  congr
  exact funext h

lemma sum_two (f : Fin 2 → Rat) : finSum 2 f = f 0 + f 1 := by
  change 0 + f 0 + f 1 = _
  rw [zero_add]

lemma sum_four (f : Fin 4 → Rat) : finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  change 0 + f 0 + f 1 + f 2 + f 3 = _
  rw [zero_add]

lemma one_dim (n : Nat) : blockDim uhf2Diagram n (0 : Fin 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change 0 + 2 * blockDim uhf2Diagram n (0 : Fin 1) = _
      rw [zero_add, ih, pow_succ, Nat.mul_comm]

lemma two_dim (n : Nat) (j : Fin 2) : blockDim twoBranchDiagram n j = 2 ^ n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      change 0 + (if j = 0 then 2 else 0) * blockDim twoBranchDiagram n (0 : Fin 2) +
        (if j = 1 then 2 else 0) * blockDim twoBranchDiagram n (1 : Fin 2) = _
      fin_cases j <;> norm_num [ih (0 : Fin 2), ih (1 : Fin 2), pow_succ] <;> omega

lemma one_pull (n : Nat) (w : Fin 1 → Rat) : pullbackWeight uhf2Diagram n w (0 : Fin 1) = 2 * w 0 := by
  change 0 + (2 : Rat) * w 0 = _
  rw [zero_add]

lemma two_pull (n : Nat) (w : Fin 2 → Rat) (j : Fin 2) :
    pullbackWeight twoBranchDiagram n w j = 2 * w j := by
  change finSum 2 (fun i => ((if i = j then 2 else 0 : Nat) : Rat) * w i) = _
  rw [sum_two]
  fin_cases j <;> norm_num

lemma scaled (a : Rat) (n : Nat) : 2 * (a / (2 : Rat)^(n+1)) = a / (2 : Rat)^n := by
  rw [pow_succ]
  field_simp

lemma one_state : ∃ s : AFTracialState uhf2Diagram,
    (∀ n, (s.level n).weight (0 : Fin 1) = (1 : Rat) / ((2 ^ n : Nat) : Rat)) ∧
    ∀ t : AFTracialState uhf2Diagram, t = s := by
  let s : AFTracialState uhf2Diagram :=
    ⟨fun n => ⟨fun _ => 1 / (2 : Rat)^n, fun _ => by positivity, by
       change 0 + (blockDim uhf2Diagram n (0 : Fin 1) : Rat) * (1 / (2 : Rat)^n) = 1
       rw [zero_add, one_dim, Nat.cast_pow, Nat.cast_ofNat]
       field_simp⟩, fun n j => by
       change Fin 1 at j
       have hj : j = 0 := Subsingleton.elim _ _
       subst j
       exact (one_pull n _).trans (scaled 1 n)⟩
  refine ⟨s, fun n => by simp [s], fun t => state_eq fun n => level_eq fun j => ?_⟩
  change Fin 1 at j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have h := (t.level n).normalized
  change 0 + (blockDim uhf2Diagram n (0 : Fin 1) : Rat) * (t.level n).weight (0 : Fin 1) = 1 at h
  rw [zero_add, one_dim, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (eq_div_iff (by positivity)).mpr (by simpa only [mul_comm] using h)

lemma two_state (p : Rat) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ s : AFTracialState twoBranchDiagram,
      (∀ n, (s.level n).weight (0 : Fin 2) = p / ((2 ^ n : Nat) : Rat) ∧
        (s.level n).weight (1 : Fin 2) = (1-p) / ((2 ^ n : Nat) : Rat)) ∧
      ∀ t : AFTracialState twoBranchDiagram, (t.level 0).weight (0 : Fin 2) = p → t = s := by
  let a : Fin 2 → Rat := fun j => if j = 0 then p else 1-p
  let s : AFTracialState twoBranchDiagram :=
    ⟨fun n => ⟨fun j => a j / (2 : Rat)^n, fun j => by
       have h : 0 ≤ a j := by dsimp [a]; split <;> linarith
       positivity, by
       change finSum 2 (fun j => (blockDim twoBranchDiagram n j : Rat) * (a j / (2 : Rat)^n)) = 1
       rw [sum_two]
       simp only [two_dim, Nat.cast_pow, Nat.cast_ofNat]
       norm_num [a]
       field_simp
       <;> ring⟩, fun n j => (two_pull n _ j).trans (scaled (a j) n)⟩
  refine ⟨s, fun n => by norm_num [s, a], fun t ht => state_eq fun n => ?_⟩
  induction n with
  | zero =>
      have h := (t.level 0).normalized
      change finSum 2 (fun j => (blockDim twoBranchDiagram 0 j : Rat) * (t.level 0).weight j) = 1 at h
      rw [sum_two] at h
      norm_num [two_dim, ht] at h
      apply level_eq
      intro j
      change Fin 2 at j
      fin_cases j <;> norm_num [s, a, ht] <;> linarith
  | succ n ih =>
      apply level_eq
      intro j
      have h := (two_pull n (t.level (n+1)).weight j).symm.trans (t.compat n j)
      have h' := (two_pull n (s.level (n+1)).weight j).symm.trans (s.compat n j)
      rw [ih] at h
      linarith

lemma mat_state (B : Mat4) (h : IsState4 B) : IsState2 (pullbackMat B) := by
  rcases h with ⟨hs, hp, ht⟩
  refine ⟨fun i j => by unfold pullbackMat; rw [hs ⟨i.val, _⟩, hs ⟨i.val+2, _⟩], ?_, ?_⟩
  · intro v
    let lo : Fin 4 → Rat := ![v 0, v 1, 0, 0]
    let hi : Fin 4 → Rat := ![0, 0, v 0, v 1]
    have h₀ := hp lo
    have h₁ := hp hi
    simp only [sum_four] at h₀ h₁
    simp [lo, hi] at h₀ h₁
    simp only [sum_two, pullbackMat]
    change 0 ≤ v 0 * (B 0 0 + B 2 2) * v 0 + v 0 * (B 0 1 + B 2 3) * v 1 +
      (v 1 * (B 1 0 + B 3 2) * v 0 + v 1 * (B 1 1 + B 3 3) * v 1)
    linarith only [h₀, h₁]
  · simp only [tr4, sum_four] at ht
    simp only [tr2, sum_two, pullbackMat]
    change B 0 0 + B 2 2 + (B 1 1 + B 3 3) = 1
    linarith

def axis : Fin 4 → Rat := ![1, 0, 0, 1]
def rho : Mat4 := fun i j => axis i * axis j / 2
def proj (k : Fin 2) : Mat2 := fun i j => if i = k ∧ j = k then 1 else 0

lemma pure_proj (k : Fin 2) : IsPureState2 (proj k) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp [proj, and_comm]
  · intro v
    simp only [sum_two]
    fin_cases k <;> norm_num [proj] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · fin_cases k <;> decide +kernel
  · funext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

lemma pure_rho : IsPureState4 rho := by
  refine ⟨⟨?_, ?_, by decide +kernel⟩, ?_⟩
  · intro i j
    unfold rho
    ring
  · intro v
    simp only [sum_four]
    have h₀ : axis 0 = 1 := rfl
    have h₁ : axis 1 = 0 := rfl
    have h₂ : axis 2 = 0 := rfl
    have h₃ : axis 3 = 1 := rfl
    norm_num [rho, h₀, h₁, h₂, h₃]
    nlinarith [sq_nonneg (v 0 + v 3)]
  · funext i j
    fin_cases i <;> fin_cases j <;> decide +kernel

end OMA.P_mo_394707

open OMA.P_mo_394707

theorem OMA.solution : type_of% @OMA.S_mo_394707.main := by
  refine ⟨⟨?_, affine, ?_, ?_⟩, ⟨one_dim, one_state, two_state⟩, ⟨mat_state, ?_, ?_⟩⟩
  · intro D n s
    refine ⟨fun j => ?_, normalized_pull D n s⟩
    rw [pullbackWeight, sum_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (s.nonneg i)
  · intro D s t a ha ha'
    have hb : 0 ≤ 1-a := sub_nonneg.mpr ha'
    let l (n : Nat) : TracialState D n :=
      ⟨fun j => a * (s.level n).weight j + (1-a) * (t.level n).weight j,
       fun j => add_nonneg (mul_nonneg ha ((s.level n).nonneg j))
         (mul_nonneg hb ((t.level n).nonneg j)), by
       simp only [sum_eq] at *
       simp_rw [mul_add, fun j => show
         (blockDim D n j : Rat) * (a * (s.level n).weight j) =
           a * ((blockDim D n j : Rat) * (s.level n).weight j) by ring,
         fun j => show
         (blockDim D n j : Rat) * ((1-a) * (t.level n).weight j) =
           (1-a) * ((blockDim D n j : Rat) * (t.level n).weight j) by ring,
         Finset.sum_add_distrib, ← Finset.mul_sum]
       rw [← sum_eq, ← sum_eq, (s.level n).normalized, (t.level n).normalized]
       ring⟩
    exact ⟨⟨l, fun n j => by
      change pullbackWeight D n _ j = a * (s.level n).weight j + (1-a) * (t.level n).weight j
      rw [affine, s.compat, t.compat]⟩, fun _ _ => rfl⟩
  · intro D X f h
    exact ⟨fun x => ⟨fun n => f n x, fun n => h n x⟩, fun _ _ => rfl,
      fun u hu => funext fun x => state_eq (hu x)⟩
  · intros
    unfold pullbackMat
    ring
  · refine ⟨rho, proj 0, proj 1, pure_rho, ?_, pure_proj 0, pure_proj 1, ?_, ?_⟩
    · intro h
      have h' := congrFun (congrFun h.2 0) 0
      exact (by decide +kernel : mul2 (pullbackMat rho) (pullbackMat rho) 0 0 ≠ pullbackMat rho 0 0) h'
    · intro h
      exact (by decide +kernel : proj 0 0 0 ≠ proj 1 0 0) (congrFun (congrFun h 0) 0)
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel

import OMAStatements.S_mo_156193
import Mathlib

-- Reduction mo-156193.R3 of the conditional extension probability problem.
-- Credit: @dysfunctionalsapien

namespace OMA.R_mo_156193_R3
open OMA.S_mo_156193 MeasureTheory Set

-- Monotonicity of the first coordinate separates the interiors, including
-- the two open segments incident to a shared vertex.
private lemma sorted_path {n : ℕ} (x : Fin (n+1) → Plane)
    (hx : StrictMono fun i => x i 0) : Noncrossing x := by
  have span (i : Fin n) (z : Plane)
      (hz : z ∈ openSegment ℝ (x i.castSucc) (x i.succ)) :
      x i.castSucc 0 < z 0 ∧ z 0 < x i.succ 0 := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    have he : x i.castSucc 0 < x i.succ 0 := hx Fin.castSucc_lt_succ
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · nlinarith [mul_pos hb (sub_pos.mpr he),congrArg (fun r : ℝ => r*x i.castSucc 0) hab]
    · nlinarith [mul_pos ha (sub_pos.mpr he),congrArg (fun r : ℝ => r*x i.succ 0) hab]
  have between (i j : Fin n) (h : i < j) : x i.succ 0 ≤ x j.castSucc 0 :=
    hx.monotone (show i.succ ≤ j.castSucc from h)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact (not_lt_of_ge (between i j h)) ((span j z hj).1.trans (span i z hi).2)
  · exact (not_lt_of_ge (between j i h)) ((span i z hi).1.trans (span j z hj).2)

-- Assign vertex i its own vertical strip. This gives a uniform lower bound
-- without needing a measurability assertion about the noncrossing event.
private lemma lower (n : ℕ) :
    1 ≤ ((n:ℝ)+1)^(n+1) * simpleProbability n := by
  let N : ℝ := n+1
  have hN : 0 < N := by unfold N; positivity
  let strip (i : Fin (n+1)) (j : Fin 2) : Set ℝ :=
    if j = 0 then Ico ((i.val:ℝ)/N) ((i.val+1:ℝ)/N) else Icc 0 1
  let box (i : Fin (n+1)) := Set.pi univ (strip i)
  let μ := Measure.pi fun _ : Fin (n+1) => uniformSquare
  have sub : Set.pi univ box ⊆ {x | Noncrossing (n:=n) x} := by
    intro x hx
    apply sorted_path
    intro i j hij
    have hi := hx i (mem_univ i) 0 (mem_univ _)
    have hj := hx j (mem_univ j) 0 (mem_univ _)
    simp only [strip,if_true,mem_Ico] at hi hj
    exact hi.2.trans_le (le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (show i.val+1 ≤ j.val from hij)) hN.le) hj.1)
  have vol (i : Fin (n+1)) : (uniformSquare (box i)).toReal = N⁻¹ := by
    have htop : (i.val+1:ℝ)/N ≤ 1 := by
      rw [div_le_iff₀ hN,one_mul]
      unfold N
      exact_mod_cast (show i.val+1 ≤ n+1 from i.isLt)
    have hi : Ico ((i.val:ℝ)/N) ((i.val+1:ℝ)/N) ⊆ Icc (0:ℝ) 1 :=
      fun y hy => ⟨le_trans (by positivity) hy.1,hy.2.le.trans htop⟩
    unfold uniformSquare box
    rw [Measure.pi_pi,Fin.prod_univ_two]
    simp only [strip,if_true,show (1:Fin 2) ≠ 0 by decide,if_false]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hi,
      Measure.restrict_apply measurableSet_Icc,inter_self,Real.volume_Ico,Real.volume_Icc]
    rw [show (i.val+1:ℝ)/N - i.val/N = N⁻¹ by rw [← sub_div];ring]
    simp [ENNReal.toReal_ofReal hN.le,ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]
  have : IsFiniteMeasure uniformSquare := by unfold uniformSquare;infer_instance
  have hbox : μ.real (Set.pi univ box) = (N⁻¹)^(n+1) := by
    unfold Measure.real μ
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    simp only [vol,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

  have hle : μ.real (Set.pi univ box) ≤ simpleProbability n :=
    measureReal_mono sub
  rw [hbox,inv_pow] at hle
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (pow_pos hN _)).mp hle

private lemma pos (n : ℕ) : 0 < simpleProbability n := by
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ((n:ℝ)+1)^(n+1)) h
  linarith [lower n]

-- A global estimate forces at least one inexpensive extension in every
-- dyadic window. It does not by itself control the last extension.
private lemma cheap {A : ℝ} (hA : 1 ≤ A)
    (upper : ∀ n : ℕ, ((n:ℝ)+1)^(n+1) * simpleProbability n ≤ A^(n+1))
    (k : ℕ) (hk : 0 < k) :
    ∃ j : ℕ, k < 2*j ∧ j ≤ k ∧ ((k:ℝ)+1)*extendProbability j ≤ (A+1)^3 := by
  by_contra! bad
  let m := k/2
  have hm : m < k := by unfold m; omega
  let K := (k:ℝ)+1
  have hK : 0 < K := by unfold K; positivity
  have grow (j : ℕ) (hl : m ≤ j) (hu : j ≤ k) :
      (A+1)^(3*(j-m)) ≤ K^(j+1)*simpleProbability j := by
    induction j,hl using Nat.le_induction with
    | base =>
      rw [Nat.sub_self,mul_zero,pow_zero]
      exact (lower m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by unfold K;gcongr) _) (pos m).le)
    | succ j hj ih =>
      have h := bad (j+1) (by unfold m at hj;omega) hu
      unfold extendProbability at h
      rw [Nat.add_sub_cancel, ← mul_div_assoc, lt_div_iff₀ (pos j)] at h
      rw [show 3*(j+1-m) = 3*(j-m)+3 by omega,pow_add,pow_succ K (j+1)]
      calc
        _ ≤ (K^(j+1)*simpleProbability j)*(A+1)^3 :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
        _ = K^(j+1)*((A+1)^3*simpleProbability j) := by ring
        _ ≤ K^(j+1)*(K*simpleProbability (j+1)) :=
          mul_le_mul_of_nonneg_left h.le (by positivity)
        _ = _ := by ring
  have e : k+1 ≤ 3*(k-m) := by unfold m;omega
  have hp := pow_le_pow_right₀ (show 1 ≤ A+1 by linarith) e
  have hlt : A^(k+1) < (A+1)^(k+1) :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  exact (not_le_of_gt hlt) (hp.trans ((grow k hm.le le_rfl).trans (upper k)))

/-- The exponential bound after removing the natural scale of the ordered sample. -/
def H1 : Prop := ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ,
    ((n:ℝ)+1)^(n+1) * simpleProbability n ≤ A^(n+1)

/-- Local regularity: in the last half of a prefix, the extension probability
can grow by a bounded factor plus a term of order 1/k. -/
def H2 : Prop := ∃ B : ℝ, 0 < B ∧ ∀ k j : ℕ, k < 2*j → j ≤ k →
    (k:ℝ)*extendProbability k ≤ B*(1+((k:ℝ)+1)*extendProbability j)

theorem main : H1 → H2 → type_of% @OMA.S_mo_156193.main := by
  rintro ⟨A,hA,up⟩ ⟨B,hB,h⟩
  refine ⟨B*(1+(A+1)^3),by positivity,?_⟩
  intro k hk
  obtain ⟨j,hj,hjk,hc⟩ := cheap hA up k hk
  rw [le_div_iff₀ (by positivity : (0:ℝ) < k),mul_comm]
  exact (h k j hj hjk).trans (mul_le_mul_of_nonneg_left (add_le_add_right hc _) hB.le)

end OMA.R_mo_156193_R3


import OMAStatements.S_mo_277691
import Mathlib

namespace OMA_H_S

lemma coer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (h : OMA.S_mo_277691.IsPosDefInt H) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → ℝ, c * ‖v‖^2 ≤ ∑ i, ∑ j, v i * (H i j : ℝ) * v j := by
  set q : (Fin n → ℝ) → ℝ := fun v => ∑ i, ∑ j, v i * (H i j : ℝ) * v j with hq
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hc : Continuous q := by
    rw [hq]; fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne hc.continuousOn
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; simp at hx
  refine ⟨q x, h.2 x hx0, fun v => ?_⟩
  change q x * ‖v‖^2 ≤ q v
  by_cases hv : v = 0
  · subst hv; simp [hq]
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hm : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    simp [norm_smul, hnv]
  have h1 : q x ≤ q (‖v‖⁻¹ • v) := hmin hm
  have h2 : q (‖v‖⁻¹ • v) = q v / ‖v‖^2 := by
    simp only [hq, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [h2, le_div_iff₀ (by positivity)] at h1
  exact h1

lemma fin {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (h : OMA.S_mo_277691.IsPosDefInt H) :
    Finite {A : Matrix.GeneralLinearGroup (Fin n) ℤ // A.val.transpose * H * A.val = H} := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) ℤ) :=
      ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    infer_instance
  obtain ⟨c, hc, hco⟩ := coer H h hn
  have key : ∀ i j, ∃ M : ℤ, ∀ A : Matrix (Fin n) (Fin n) ℤ, A.transpose * H * A = H → A i j ∈ Set.Icc (-M) M := by
    intro i j
    refine ⟨⌈(H j j : ℝ) / c⌉, fun A hA => ?_⟩
    have h1 := hco (fun k => (A k j : ℝ))
    have h2 : (∑ k, ∑ l, (A k j : ℝ) * (H k l : ℝ) * (A l j : ℝ)) = (H j j : ℝ) := by
      have := congrFun (congrFun hA j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at this
      rw [Finset.sum_comm] at this
      exact_mod_cast this
    rw [h2] at h1
    have h3 : ‖(A i j : ℝ)‖ ≤ ‖(fun k => (A k j : ℝ))‖ := norm_le_pi_norm (fun k => (A k j : ℝ)) i
    have h4 : ((A i j : ℝ))^2 ≤ (H j j : ℝ) / c := by
      rw [le_div_iff₀ hc, ← sq_abs, ← Real.norm_eq_abs, mul_comm]
      refine le_trans ?_ h1
      gcongr
    have h5 : (A i j)^2 ≤ ⌈(H j j : ℝ) / c⌉ := by
      have := le_trans h4 (Int.le_ceil _)
      exact_mod_cast this
    have h6 := Int.natAbs_le_self_sq (A i j)
    have h7 := Int.natAbs_le_self_sq (-(A i j))
    rw [Int.natAbs_neg, neg_sq] at h7
    constructor <;> omega
  choose M hM using key
  have : Set.Finite {A : Matrix (Fin n) (Fin n) ℤ | A.transpose * H * A = H} := by
    refine Set.Finite.subset (s := Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.Icc (-(M i j)) (M i j))
      (Set.Finite.pi fun i => Set.Finite.pi fun j => Set.finite_Icc _ _) ?_
    intro A hA i _ j _
    exact hM i j A hA
  have := this.to_subtype
  refine Finite.of_injective (β := {A : Matrix (Fin n) (Fin n) ℤ | A.transpose * H * A = H})
    (fun A => ⟨A.1.val, A.2⟩) ?_
  intro a b hab
  exact Subtype.ext (Units.ext (Subtype.ext_iff.mp hab))

lemma inf : Infinite (Matrix.GeneralLinearGroup (Fin 2) ℤ) := by
  refine Infinite.of_injective (fun n : ℤ => (⟨!![1,n;0,1], !![1,-n;0,1], ?_, ?_⟩ : Matrix.GeneralLinearGroup (Fin 2) ℤ)) ?_
  · simp [Matrix.one_fin_two]
  · simp [Matrix.one_fin_two]
  · intro a b h
    have := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) ℤ => A.val 0 1) h
    simpa using this

lemma eight : Nat.card {A : Matrix.GeneralLinearGroup (Fin 2) ℤ // A.val.transpose * (1 : Matrix (Fin 2) (Fin 2) ℤ) * A.val = 1} = 8 := by
  let s : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
    {!![1,0;0,1], !![1,0;0,-1], !![-1,0;0,1], !![-1,0;0,-1], !![0,1;1,0], !![0,1;-1,0], !![0,-1;1,0], !![0,-1;-1,0]}
  have hs : ∀ A : Matrix (Fin 2) (Fin 2) ℤ, A.transpose * 1 * A = 1 ↔ A ∈ s := by
    intro A
    constructor
    · intro h
      rw [Matrix.mul_one] at h
      have h00 := congrFun (congrFun h 0) 0
      have h11 := congrFun (congrFun h 1) 1
      have h01 := congrFun (congrFun h 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
      rw [Matrix.eta_fin_two A]
      generalize A 0 0 = a at *
      generalize A 0 1 = b at *
      generalize A 1 0 = c at *
      generalize A 1 1 = d at *
      have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg c]
      have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a]
      have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg d]
      have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg b]
      obtain ⟨a1, a2⟩ := ha
      obtain ⟨b1, b2⟩ := hb
      obtain ⟨c1, c2⟩ := hc
      obtain ⟨d1, d2⟩ := hd
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> first | (exfalso; omega) | decide
    · intro h
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have e : {A : Matrix.GeneralLinearGroup (Fin 2) ℤ // A.val.transpose * (1 : Matrix (Fin 2) (Fin 2) ℤ) * A.val = 1} ≃ s := by
    refine Equiv.ofBijective (fun A => ⟨A.1.val, (hs _).1 A.2⟩) ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (Units.ext (Subtype.ext_iff.mp hab))
    · rintro ⟨B, hB⟩
      have h := (hs B).2 hB
      have h' : B.transpose * B = 1 := by rwa [Matrix.mul_one] at h
      exact ⟨⟨⟨B, B.transpose, mul_eq_one_comm.mp h', h'⟩, h⟩, rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_277691.main := by
  refine ⟨OMA_H_S.inf, fun n H h => OMA_H_S.fin H h, OMA_H_S.eight, ?_, ?_, ?_⟩
  · intro e1 e2 h1 h2 d1 d2 D
    ext i j
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
  · intro n H
    simp
  · intro S H0 U
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro v hv
      have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hv; funext i; fin_cases i
        · exact hc.1
        · exact hc.2
      simp [H0, Fin.sum_univ_two]
      rcases this with h | h
      · nlinarith [mul_self_pos.mpr h, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · nlinarith [mul_self_pos.mpr h, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
    · simp only [S]; decide
    · intro h
      have := congrFun (congrFun h 0) 1
      revert this
      simp only [S, H0]
      decide
    · intro h
      have := congrFun (congrFun h 0) 1
      revert this
      simp only [U]
      decide

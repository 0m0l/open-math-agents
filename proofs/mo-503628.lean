import OMAStatements.S_mo_503628

open OMA.S_mo_503628

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_503628.main := by
  intro X inst k p hd
  classical
  let D : Matrix (Bool × Fin (k+1)) (Bool × Fin (k+1)) ℝ :=
    fun i j => dist (p i) (p j) ^ 2
  let S (v : Bool × Fin (k+1) → ℝ) (b : Bool) := ∑ j, v (b,j)
  have row (v) (b : Bool) (i : Fin (k+1)) :
      (D *ᵥ v) (b,i) = S v b + 4 * S v (!b) - v (b,i) := by
    have within (j : Fin (k+1)) :
        D (b,i) (b,j) * v (b,j) = v (b,j) - if j = i then v (b,j) else 0 := by
      by_cases h : i = j
      · subst j; simp [D, hd]
      · simp [D, hd, h, Ne.symm h]
    have across (j : Fin (k+1)) : D (b,i) (!b,j) * v (!b,j) = 4 * v (!b,j) := by
      cases b <;> norm_num [D, hd]
    change (∑ j, D (b,i) j * v j) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have sw : (∑ j, D (b,i) (b,j) * v (b,j)) = S v b - v (b,i) := by
      simp only [within, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, S]
    have sa : (∑ j, D (b,i) (!b,j) * v (!b,j)) = 4 * S v (!b) := by
      simp only [across, Finset.mul_sum, S]
    cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> rw [sw, sa] <;> ring
  have key (a : ℝ) (v) : D *ᵥ v = a • v ↔ ∀ b i, (a+1) * v (b,i) = S v b + 4 * S v (!b) := by
    simp only [funext_iff, Prod.forall, row, Pi.smul_apply, smul_eq_mul]
    exact forall₂_congr fun b i => by constructor <;> intro h <;> linarith
  have hk : (0:ℝ) ≤ k := k.cast_nonneg
  have vg : 5 * (k+1 : ℝ) - 1 ∈ eigenvalues p :=
    ⟨fun _ => 1, fun h => by simpa using congrFun h (true,0), (key _ _).2 fun b i => by simp [S]; ring⟩
  have vl : -3 * (k+1 : ℝ) - 1 ∈ eigenvalues p :=
    ⟨fun i => if i.1 then 1 else -1, fun h => by simpa using congrFun h (true,0),
      (key _ _).2 fun b i => by cases b <;> simp [S] <;> ring⟩
  have bounds (a : ℝ) (ha : a ∈ eigenvalues p) :
      -3*(k+1 : ℝ)-1 ≤ a ∧ a ≤ 5*(k+1 : ℝ)-1 := by
    obtain ⟨v, hv, he⟩ := ha
    have eqn := (key a v).1 he
    have sums (b : Bool) : (a+1)*S v b = (k+1 : ℝ)*(S v b + 4*S v (!b)) := by
      simp [S, Finset.mul_sum, eqn, mul_add]
    have h₁ := sums true
    have h₂ := sums false
    simp only [Bool.not_true, Bool.not_false] at h₁ h₂
    have hp : (a+1-5*(k+1))*(S v true + S v false) = 0 := by linarith
    have hm : (a+1+3*(k+1))*(S v true - S v false) = 0 := by linarith
    by_cases h : a+1-5*(k+1) = 0
    · constructor <;> linarith
    by_cases h' : a+1+3*(k+1) = 0
    · constructor <;> linarith
    have h0 (b) : S v b = 0 := by
      have := (mul_eq_zero.1 hp).resolve_left h
      have := (mul_eq_zero.1 hm).resolve_left h'
      cases b <;> linarith
    obtain ⟨⟨b, i⟩, hi⟩ := Function.ne_iff.1 hv
    have := eqn b i
    simp [h0] at this
    exact this.elim (fun _ => by constructor <;> linarith) (hi · |>.elim)
  exact ⟨⟨vg, fun _ h => (bounds _ h).2⟩, ⟨vl, fun _ h => (bounds _ h).1⟩⟩

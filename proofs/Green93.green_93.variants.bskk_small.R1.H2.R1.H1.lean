import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1
import Mathlib

/-! The Fourier averages decay away from the unique possible trivial character. -/

open Filter Finset
open scoped Topology

private noncomputable def root : ℂ := Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))

private lemma root_primitive : IsPrimitiveRoot root 210 := by
  convert Complex.isPrimitiveRoot_exp 210 (by decide) using 1 <;>
    push_cast [root] <;> congr 1 <;> ring

private lemma root_norm : ‖root‖ = 1 := by
  simp [root, Complex.norm_exp]

private noncomputable def avg (M : ℕ) (z : ℂ) : ℝ :=
  ‖(∑ j ∈ range (M+1), z^j) / ((M+1 : ℕ) : ℂ)‖

private lemma avg_one (M : ℕ) : avg M 1 = 1 := by
  simp [avg, Nat.cast_add_one_ne_zero]

private lemma avg_lt (M : ℕ) (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    avg M z < 1 := by
  have hpos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hpara := parallelogram_law_with_norm ℝ (1 : ℂ) z
  rw [norm_one, hz] at hpara
  have htwo : ‖1 + z‖ < 2 := by nlinarith [sq_pos_of_pos hpos, norm_nonneg (1+z)]
  have hb (n : ℕ) : ‖∑ j ∈ range (n+2), z^j‖ < (n+2 : ℕ) := by
    induction n with
    | zero => simpa [sum_range_succ] using htwo
    | succ n ih =>
      rw [sum_range_succ]
      have ht := norm_add_le (∑ j ∈ range (n+2), z^j) (z^(n+2))
      rw [norm_pow, hz, one_pow] at ht
      push_cast at ih ⊢
      linarith
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  unfold avg
  rw [norm_div, Complex.norm_natCast, div_lt_one (by positivity)]
  exact hb n

private lemma fixed (M Q R l : ℕ) (hM : 1 ≤ M) (hQR : Q*R=210) (hQ : 1<Q) :
    ∀ᶠ s : ℕ in atTop,
      ∑ k ∈ range Q, (avg M (root^(k*R+l*Q)))^s < (Q : ℝ) ^ (1-(1/2 : ℝ)) := by
  classical
  let z (k : ℕ) := root^(k*R+l*Q)
  have hroot : root ≠ 0 := fun h => by simpa [h] using root_norm
  have hR : 0 < R := Nat.pos_of_ne_zero fun e => by simp [e] at hQR
  have inj {j k : ℕ} (hj : j<Q) (hk : k<Q) (e : z j = z k) : j=k := by
    have h : root^(j*R) = root^(k*R) := by
      apply mul_right_cancel₀ (pow_ne_zero (l*Q) hroot)
      simpa [z, pow_add] using e
    have b (t : ℕ) (ht : t<Q) : t*R<210 := hQR ▸ Nat.mul_lt_mul_of_pos_right ht hR
    exact Nat.eq_of_mul_eq_mul_right hR (root_primitive.pow_inj (b j hj) (b k hk) h)
  let S := (range Q).filter fun k => z k = 1
  have sc : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',e⟩ := mem_filter.mp ha
    obtain ⟨hb',f⟩ := mem_filter.mp hb
    exact inj (mem_range.mp ha') (mem_range.mp hb') (e.trans f.symm)
  have lim : Tendsto (fun s : ℕ => ∑ k ∈ range Q, (avg M (z k))^s) atTop
      (𝓝 (∑ k ∈ range Q, if z k = 1 then (1:ℝ) else 0)) := by
    apply tendsto_finsetSum
    intro k _
    by_cases e : z k = 1
    · have hf : (HPow.hPow (avg M (z k)) : ℕ → ℝ) = fun _ => (1 : ℝ) := by
        funext s
        simp [e, avg_one]
      rw [hf, if_pos e]
      exact tendsto_const_nhds
    · simp only [if_neg e]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (avg_lt M hM (by simp [z, root_norm, norm_pow]) e)
  apply lim.eventually_lt_const
  calc
    _ = (S.card : ℝ) := by simp [S, sum_boole]
    _ ≤ 1 := by exact_mod_cast sc
    _ < _ := Real.one_lt_rpow (by exact_mod_cast hQ) (by norm_num)

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H1 := by
  intro M hM _
  classical
  let P (t : Fin 211 × Fin 211 × Fin 211) (s : ℕ) : Prop :=
    let Q := t.1.val
    let R := t.2.1.val
    let l := t.2.2.val
    Q*R=210 → 1<Q → ∑ k ∈ range Q, (avg M (root^(k*R+l*Q)))^s < (Q:ℝ)^(1-(1/2:ℝ))
  have hp : ∀ᶠ s : ℕ in atTop, ∀ t, P t s := by
    apply Filter.eventually_all.mpr
    rintro ⟨Q,R,l⟩
    by_cases e : Q.val*R.val=210 ∧ 1<Q.val
    · filter_upwards [fixed M Q R l hM e.1 e.2] with s hs
      exact fun _ _ => hs
    · exact Eventually.of_forall fun _ a b => False.elim (e ⟨a,b⟩)
  obtain ⟨s,hs,h⟩ := (hp.and (eventually_ge_atTop 2)).exists
  refine ⟨s, by omega, 1/2, le_rfl, ?_, ?_⟩
  · have : (2:ℝ) ≤ s := by exact_mod_cast h
    linarith
  · intro Q R l eqn q lR
    have qR : R ≤ 210 := eqn ▸ Nat.le_mul_of_pos_left R (by omega)
    have qQ : Q ≤ 210 := eqn ▸ Nat.le_mul_of_pos_right Q (by by_contra! h; simp_all)
    exact hs (⟨Q,by omega⟩,⟨R,by omega⟩,⟨l,by omega⟩) eqn q
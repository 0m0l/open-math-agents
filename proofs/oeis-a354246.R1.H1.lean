import OMAReductions.R_oeis_a354246_R1

namespace RacerSecant
open OMA.S_oeis_a354246 Filter Topology Real

private noncomputable def g (x : ℝ) := cos x ^ 2
private noncomputable def D (n : ℕ) := iteratedDeriv n f 0

private theorem smooth (n : ℕ) : ContDiffAt ℝ n f 0 := by
  unfold f
  exact (((contDiffAt_id.mul (contDiffAt_tan.mpr (by simp))).neg).exp).div
    contDiff_cos.contDiffAt (by simp)

private theorem ode : g * deriv f =ᶠ[𝓝 0] -(id * f) := by
  filter_upwards [continuous_cos.continuousAt.eventually_ne (by simp : cos 0 ≠ 0)] with x hx
  have h := (((hasDerivAt_id x).mul (hasDerivAt_tan hx)).neg).exp.div (hasDerivAt_cos x) hx
  change cos x ^ 2 * deriv f x = -(x * f x)
  rw [show deriv f x = _ from h.deriv]
  simp only [Pi.neg_apply, Pi.mul_apply,id_eq, f, Real.tan_eq_sin_div_cos]
  field_simp [hx]
  ring

private theorem cos_int (n : ℕ) : ∃ a : ℤ, iteratedDeriv n cos 0 = (a : ℝ) := by
  rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · rw [show n=2*k by omega,Real.iteratedDeriv_even_cos]
    exact ⟨(-1)^k,by simp⟩
  · rw [show n=2*k+1 by omega,Real.iteratedDeriv_odd_cos]
    exact ⟨0,by simp⟩

private theorem g_even (i : ℕ) (hi : 0 < i) :
    ∃ a : ℤ, iteratedDeriv i g 0 = 2*(a : ℝ) := by
  have eqg : g = fun x : ℝ => (1/2 : ℝ)*(1+cos (2*x)) := by
    funext x
    simp only [g,cos_two_mul]
    ring
  rw [eqg,iteratedDeriv_const_mul_field,iteratedDeriv_const_add hi,
    iteratedDeriv_comp_const_mul contDiff_cos]
  simp only [mul_zero]
  by_cases ei : i=1
  · subst i
    exact ⟨0,by simp⟩
  obtain ⟨a,ha⟩ := cos_int i
  rw [ha,show i=(i-2)+2 by omega,pow_add]
  refine ⟨2^(i-2)*a,?_⟩
  push_cast
  ring

private theorem mul_x (n : ℕ) :
    iteratedDeriv n (id * f) 0 = (n:ℝ)*D (n-1) := by
  rw [iteratedDeriv_mul contDiffAt_id (smooth n)]
  by_cases hn : n=0
  · subst n
    simp
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id,D]
  · intro j _ hj
    simp [iteratedDeriv_id,hj]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem recurrence (n : ℕ)
    (prev : ∀ j, j ≤ n → ∃ a : ℤ, D j = (a : ℝ)) :
    ∃ k : ℤ, D (n+1) + 2*(k : ℝ) = -(n:ℝ)*D (n-1) := by
  have hs : ContDiffAt ℝ n (deriv f) 0 := (smooth (n+1)).derivWithin (by simp)
  have hg : ContDiffAt ℝ n g 0 := contDiff_cos.contDiffAt.pow 2
  have h := ode.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hg hs, iteratedDeriv_neg, mul_x,
    Finset.sum_range_succ'] at h
  have b : ∃ k : ℤ, (∑ j ∈ Finset.range n, (n.choose (j+1):ℝ) *
      iteratedDeriv (j+1) g 0 * iteratedDeriv (n-(j+1)) (deriv f) 0) = 2*(k:ℝ) := by
    apply Finset.sum_induction _ (fun v : ℝ => ∃ k : ℤ, v = 2*(k:ℝ))
    · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [ha,hb]; push_cast; ring⟩
    · exact ⟨0,by simp⟩
    · intro j hj
      obtain ⟨a,ha⟩ := g_even (j+1) (by omega)
      have hj' := Finset.mem_range.mp hj
      obtain ⟨b,hb⟩ := prev ((n-(j+1))+1) (by omega)
      have eq := congrFun (iteratedDeriv_succ' (n := n-(j+1)) (f := f)) 0
      refine ⟨(n.choose (j+1):ℤ)*a*b,?_⟩
      unfold D at hb
      rw [ha,← eq,hb]
      push_cast
      ring
  obtain ⟨k,hk⟩ := b
  rw [hk] at h
  have eq := congrFun (iteratedDeriv_succ' (n := n) (f := f)) 0
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,iteratedDeriv_zero,
    g,cos_zero,one_pow,←eq] at h
  exact ⟨k,by change iteratedDeriv (n+1) f 0 + _ = _; linarith⟩

private theorem integral (m : ℕ) : ∃ a : ℤ, D m=(a:ℝ) ∧ a%2=((m:ℤ)+1)%2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact ⟨1,by simp [D,f],by decide⟩
    | succ n =>
      obtain ⟨k,hk⟩ := recurrence n fun j hj => by
        obtain ⟨a,ha,_⟩ := ih j (by omega)
        exact ⟨a,ha⟩
      obtain ⟨a,ha,hp⟩ := ih (n-1) (by omega)
      refine ⟨-(n:ℤ)*a-2*k,?_,?_⟩
      · rw [ha] at hk
        push_cast
        linarith
      · cases n with
        | zero => simp
        | succ n =>
          simp only [Nat.succ_sub_one] at hp
          push_cast
          rw [Int.sub_emod,Int.mul_emod (2:ℤ),Int.mul_emod (-(↑n+1):ℤ),hp]
          rcases Int.emod_two_eq_zero_or_one (↑n+1) with hz|hz <;> rw [hz] <;> simp <;> omega

end RacerSecant

theorem OMA.solution : OMA.R_oeis_a354246_R1.H1 := by
  intro n
  obtain ⟨a,ha,hp⟩ := RacerSecant.integral (2*n-2)
  change RacerSecant.D (2*n-2) ≠ 0
  rw [ha]
  exact_mod_cast (show a≠0 by
    intro h
    subst a
    cases n <;> simp_all <;> omega)

import OMAStatements.S_mo_118977
open OMA.S_mo_118977 MeasureTheory Matrix
noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc73e42dabf8cba661cbd40a28b141e14c078953/proofs/mo-196362.lean#L606-L620 (via LTS Wiki)
private lemma exp_I_eq_one_iff (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) = 1 ↔ ∃ n : ℤ, t = n * (2 * Real.pi) := by
  have h : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (t : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hi
      simpa [mul_assoc] using hn
    exact Complex.ofReal_injective h1
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118977.main) := by
  classical
  intro h
  let f : M → ℂ := fun a => if a = 1 then 1 else 0
  have hf : ClassFn f := by
    intro a _ b _
    simp only [f, mul_eq_one_comm (a := a) (b := b)]
  have hlog : logFn f = fun x => if x = 0 then 1 else 0 := by
    funext x
    by_cases hx : x = 0
    · subst x
      have hm : (!![(1:ℂ), 0; 0, 1] : M) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
      simp [logFn, f, Real.pi_pos, Real.pi_pos.le, hm]
    · simp only [if_neg hx]
      unfold logFn
      split_ifs with hi
      · apply if_neg
        intro he
        have hh := congrArg (fun m : M => m 0 0) he
        change Complex.exp ((x : ℂ) * Complex.I) = 1 at hh
        rw [mul_comm, exp_I_eq_one_iff] at hh
        obtain ⟨n, hn⟩ := hh
        rcases hi with ⟨hl,hu⟩
        rcases lt_trichotomy n 0 with hneg|hz|hpos
        · have hle : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (n:ℝ)+1 ≤ 0 by linarith) Real.pi_pos.le, Real.pi_pos]
        · simp_all
        · have hle : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) Real.pi_pos.le, Real.pi_pos]
      · rfl
  have hg : logFn (fun _ => 0) = 0 := by funext x; simp [logFn]
  have hs : tsupport (logFn f) = {0} := by
    rw [hlog, tsupport]
    have : Function.support (fun x : ℝ => if x = 0 then (1:ℂ) else 0) = {0} := by
      ext x; by_cases hx : x = 0 <;> simp [Function.mem_support, hx]
    simp [this]
  have heq : ft (logFn f) = ft (logFn (fun _ => 0)) := by
    funext ξ
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    simp [hg, hlog, hx]
  have hbad := h f (fun _ => 0) hf (by intro a ha b hb; rfl)
    (by rw [hs]; exact convex_singleton _) (by simpa [hg] using (convex_empty : Convex ℝ (∅ : Set ℝ))) heq
  simp [hs, hg] at hbad


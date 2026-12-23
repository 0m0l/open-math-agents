import OMAStatements.S_mo_223452

open OMA.S_mo_223452

private noncomputable def decode (r : ℝ) : ℕ := (Int.floor r).natAbs

private theorem decode_nat (n : ℕ) : decode (n : ℝ) = n := by
  simp [decode]

private theorem decode_sin (r : ℝ) (h : Real.sin (Real.pi * r) = 0) :
    (decode r : ℝ) = |r| := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hr : r = (k : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [mul_comm Real.pi (k : ℝ)]
    exact hk.symm
  rw [hr, decode, Int.floor_intCast, Nat.cast_natAbs, Int.cast_abs]

private theorem encode {ι : Type} {f : (ι → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ a c : Expr ι,
      (∀ w, 0 ≤ c.eval w) ∧
      (∀ n : ι → ℕ, c.eval (fun i => (n i : ℝ)) = 0) ∧
      (∀ w, c.eval w = 0 → a.eval w = (f (fun i => decode (w i)) : ℝ)) := by
  induction hf with
  | proj i =>
    refine ⟨.abs (.var i), .abs (.sin (.mul .pi (.var i))), ?_, ?_, ?_⟩
    · intro w
      exact abs_nonneg _
    · intro n
      simp only [Expr.eval, abs_eq_zero]
      exact Real.sin_eq_zero_iff.mpr ⟨n i, by simp [mul_comm]⟩
    · intro w h
      simp only [Expr.eval, abs_eq_zero] at h
      simpa only [Expr.eval, Int.cast_natCast] using (decode_sin (w i) h).symm
  | const k =>
    exact ⟨.int k, .int 0, by intro; simp [Expr.eval],
      by intro; simp [Expr.eval], by intros; rfl⟩
  | sub hf hg ihf ihg =>
    obtain ⟨a, c, hc, hz, ha⟩ := ihf
    obtain ⟨b, d, hd, hw, hb⟩ := ihg
    refine ⟨.add a (.mul (.int (-1)) b), .add c d, ?_, ?_, ?_⟩
    · intro w
      exact add_nonneg (hc w) (hd w)
    · intro n
      simp [Expr.eval, hz n, hw n]
    · intro w h
      have hh := (add_eq_zero_iff_of_nonneg (hc w) (hd w)).mp h
      simp [Expr.eval, ha w hh.1, hb w hh.2, sub_eq_add_neg]
  | mul hf hg ihf ihg =>
    obtain ⟨a, c, hc, hz, ha⟩ := ihf
    obtain ⟨b, d, hd, hw, hb⟩ := ihg
    refine ⟨.mul a b, .add c d, ?_, ?_, ?_⟩
    · intro w
      exact add_nonneg (hc w) (hd w)
    · intro n
      simp [Expr.eval, hz n, hw n]
    · intro w h
      have hh := (add_eq_zero_iff_of_nonneg (hc w) (hd w)).mp h
      simp [Expr.eval, ha w hh.1, hb w hh.2]

theorem OMA.solution : type_of% @OMA.S_mo_223452.main := by
  intro α S hS
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨a, c, hc, hz, ha⟩ := encode p.isPoly
  refine ⟨β, .add (.abs a) c, ?_⟩
  intro v
  rw [hp v]
  constructor
  · rintro ⟨t, ht⟩
    let w : α ⊕ β → ℝ := Sum.elim (fun i => (v i : ℝ)) (fun i => (t i : ℝ))
    have hcast : w = fun i => ((Sum.elim v t i : ℕ) : ℝ) := by
      funext i
      cases i <;> rfl
    have hd : (fun i => decode (w i)) = Sum.elim v t := by
      rw [hcast]
      funext i
      exact decode_nat _
    have hcw : c.eval w = 0 := by rw [hcast]; exact hz _
    have haw : a.eval w = 0 := by rw [ha w hcw, hd, ht]; simp
    exact ⟨fun i => (t i : ℝ), by change |a.eval w| + c.eval w = 0
                                  simp [haw, hcw]⟩
  · rintro ⟨x, hx⟩
    let w : α ⊕ β → ℝ := Sum.elim (fun i => (v i : ℝ)) x
    have hh : |a.eval w| = 0 ∧ c.eval w = 0 :=
      (add_eq_zero_iff_of_nonneg (abs_nonneg _) (hc w)).mp hx
    have hd : (fun i => decode (w i)) = Sum.elim v (fun i => decode (x i)) := by
      funext i
      cases i with
      | inl i => exact decode_nat _
      | inr i => rfl
    have he := ha w hh.2
    rw [hd, abs_eq_zero.mp hh.1] at he
    exact ⟨fun i => decode (x i), by exact_mod_cast he.symm⟩

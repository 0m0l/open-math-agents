import OMAStatements.S_mo_187429

open OMA.S_mo_187429
open scoped InnerProductSpace

namespace OMA.P_mo_187429

theorem oscillator {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A B : V →ₗ[ℂ] V)
    (adj : ∀ u v, ⟪B u, v⟫_ℂ = ⟪u, A v⟫_ℂ)
    (comm : ∀ v, A (B v) = B (A v) + v)
    (irr : ∀ W : Submodule ℂ V, (∀ w ∈ W, A w ∈ W) →
        (∀ w ∈ W, B w ∈ W) → W = ⊥ ∨ W = ⊤)
    (v : V) (hv : v ≠ 0) (l : ℂ) (eig : B (A v) = l • v) :
    ∃ e : ℕ → V, Orthonormal ℂ e ∧ Submodule.span ℂ (Set.range e) = ⊤ ∧
      A (e 0) = 0 ∧
      (∀ n : ℕ, A (e (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e n) ∧
      (∀ n : ℕ, B (e n) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e (n + 1)) := by
  have pos : ∀ (x : V) (k : ℂ), x ≠ 0 → B (A x) = k • x → 0 ≤ k.re := by
    intro x k hx he
    have hh := adj (A x) x
    rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh
    have hh' := congrArg Complex.re hh
    simp [Complex.mul_re, ← Complex.ofReal_pow] at hh'
    have hp : 0 < ‖x‖ ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_left (by rw [hh']; positivity) hp
  have vac : ∃ x : V, x ≠ 0 ∧ A x = 0 := by
    by_contra h
    push_neg at h
    let f : ℕ → V := fun n => Nat.rec v (fun _ x => A x) n
    have fn : ∀ n, f n ≠ 0 := by
      intro n
      induction n with
      | zero => exact hv
      | succ n ih => exact h (f n) ih
    have fe : ∀ n : ℕ, B (A (f n)) = (l - (n : ℂ)) • f n := by
      intro n
      induction n with
      | zero => simpa [f] using eig
      | succ n ih =>
        change B (A (A (f n))) = (l - ((n+1 : ℕ) : ℂ)) • A (f n)
        have ha := congrArg A ih
        rw [comm, map_smul] at ha
        calc
          _ = (B (A (A (f n))) + A (f n)) - A (f n) := by abel
          _ = _ := by rw [ha]; push_cast; module
    obtain ⟨n, hn⟩ := exists_nat_gt l.re
    have hp := pos (f n) (l - (n : ℂ)) (fn n) (fe n)
    simp at hp
    linarith
  obtain ⟨x, hx, hAx⟩ := vac
  let r (n : ℕ) : ℂ := Real.sqrt ((n : ℝ) + 1)
  have rne (n : ℕ) : r n ≠ 0 := by
    change (↑(Real.sqrt ((n : ℝ) + 1)) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 (show 0 < (n : ℝ) + 1 by positivity)).ne'
  have rsq (n : ℕ) : r n ^ 2 = (n : ℂ) + 1 := by
    dsimp [r]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have rconj (n : ℕ) : (starRingEnd ℂ) (r n) = r n := Complex.conj_ofReal _
  let e : ℕ → V := fun n => Nat.rec ((↑‖x‖ : ℂ)⁻¹ • x)
    (fun i y => (r i)⁻¹ • B y) n
  have e0 : A (e 0) = 0 := by simp [e, hAx]
  have es (n : ℕ) : e (n+1) = (r n)⁻¹ • B (e n) := rfl
  have be (n : ℕ) : B (e n) = r n • e (n+1) := by
    rw [es, smul_smul, mul_inv_cancel₀ (rne n), one_smul]
  have num (n : ℕ) : B (A (e n)) = (n : ℂ) • e n := by
    induction n with
    | zero => simp [e0]
    | succ n ih =>
      rw [es n]
      simp only [map_smul, comm, ih, map_add]
      push_cast
      module
  have ae (n : ℕ) : A (e (n+1)) = r n • e n := by
    rw [es n, map_smul, comm, num n]
    calc
      _ = (r n)⁻¹ • (((n : ℂ) + 1) • e n) := by module
      _ = _ := by rw [← rsq n, smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ (rne n), one_mul]
  have unit (n : ℕ) : ⟪e n, e n⟫_ℂ = 1 := by
    induction n with
    | zero =>
      change ⟪(↑‖x‖ : ℂ)⁻¹ • x, (↑‖x‖ : ℂ)⁻¹ • x⟫_ℂ = 1
      rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K]
      have hn : (↑‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hx)
      field_simp <;> rfl
    | succ n ih =>
      have hh : ⟪r n • e (n+1), e (n+1)⟫_ℂ = ⟪e n, r n • e n⟫_ℂ := by
        simpa only [be n, ae n] using adj (e n) (e (n+1))
      simp only [inner_smul_left, inner_smul_right, rconj, ih] at hh
      exact mul_left_cancel₀ (rne n) hh
  have sym (u w : V) : ⟪B (A u), w⟫_ℂ = ⟪u, B (A w)⟫_ℂ := by
    rw [adj]
    have hh := congrArg (starRingEnd ℂ) (adj (A w) u)
    simpa using hh.symm
  have ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with h
    · subst j; exact unit i
    · have hh := sym (e i) (e j)
      rw [num, num, inner_smul_left, inner_smul_right] at hh
      simpa [h] using hh
  let W := Submodule.span ℂ (Set.range e)
  have mem (n : ℕ) : e n ∈ W := Submodule.subset_span (Set.mem_range_self n)
  have ca : ∀ w ∈ W, A w ∈ W := by
    have hh : W ≤ W.comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      change A (e n) ∈ W
      cases n with
      | zero => rw [e0]; exact W.zero_mem
      | succ n => rw [ae]; exact W.smul_mem _ (mem n)
    exact fun w hw => hh hw
  have cb : ∀ w ∈ W, B w ∈ W := by
    have hh : W ≤ W.comap B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      change B (e n) ∈ W
      rw [be]
      exact W.smul_mem _ (mem (n+1))
    exact fun w hw => hh hw
  have top : W = ⊤ := by
    rcases irr W ca cb with h | h
    · have hh := mem 0
      rw [h, Submodule.mem_bot] at hh
      have hu := unit 0
      simp [hh] at hu
    · exact h
  exact ⟨e, ortho, top, e0, ae, be⟩

end OMA.P_mo_187429

theorem OMA.solution : type_of% @OMA.S_mo_187429.main := by
  intro V _ _ a b adj comm irr c d hd ⟨v, hv, l, eig⟩
  let r : ℂ := Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2)
  have hp : 0 < ‖c‖ ^ 2 - ‖d‖ ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg d]
  have rn : r ≠ 0 := by
    change (↑(Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2)) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  have rc : (starRingEnd ℂ) r = r := Complex.conj_ofReal _
  have det : c * (starRingEnd ℂ) c - d * (starRingEnd ℂ) d = r ^ 2 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    have hh : r ^ 2 = ((‖c‖ ^ 2 - ‖d‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [r]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le]
    rw [hh, Complex.ofReal_sub]
    simp only [Complex.ofReal_pow]
  let A := rotA a b c d
  let B := rotB a b c d
  have ha (w : V) : A w = r⁻¹ • (c • a w + d • b w) := by simp [A, rotA, r]
  have hb (w : V) : B w = r⁻¹ • ((starRingEnd ℂ) c • b w + (starRingEnd ℂ) d • a w) := by
    simp [B, rotB, r]
  have rev (u w : V) : ⟪a u, w⟫_ℂ = ⟪u, b w⟫_ℂ := by
    have hh := congrArg (starRingEnd ℂ) (adj w u)
    simpa using hh.symm
  have adj' (u w : V) : ⟪B u, w⟫_ℂ = ⟪u, A w⟫_ℂ := by
    rw [ha, hb]
    simp [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, rc, adj, rev]
    ring
  have hcomm (w : V) : a (b w) = b (a w) + w := by
    calc
      _ = (a (b w) - b (a w)) + b (a w) := by abel
      _ = _ := by rw [comm]; abel
  have comm' (w : V) : A (B w) = B (A w) + w := by
    rw [ha, hb, hb, ha]
    simp only [map_smul, map_add, hcomm]
    have hdet : r⁻¹ * r⁻¹ * (c * (starRingEnd ℂ) c - d * (starRingEnd ℂ) d) = 1 := by
      rw [det]; field_simp
    calc
      _ = r⁻¹ • ((starRingEnd ℂ) c • (r⁻¹ • (c • b (a w) + d • b (b w))) +
          (starRingEnd ℂ) d • (r⁻¹ • (c • a (a w) + d • (b (a w) + w)))) +
          (r⁻¹ * r⁻¹ * (c * (starRingEnd ℂ) c - d * (starRingEnd ℂ) d)) • w := by module
      _ = _ := by rw [hdet, one_smul]
  have inva (w : V) : a w = r⁻¹ • ((starRingEnd ℂ) c • A w - d • B w) := by
    rw [ha, hb]
    calc
      _ = (r⁻¹ * r⁻¹ * (c * (starRingEnd ℂ) c - d * (starRingEnd ℂ) d)) • a w := by
        rw [det]; field_simp; simp
      _ = _ := by module
  have invb (w : V) : b w = r⁻¹ • (c • B w - (starRingEnd ℂ) d • A w) := by
    rw [ha, hb]
    calc
      _ = (r⁻¹ * r⁻¹ * (c * (starRingEnd ℂ) c - d * (starRingEnd ℂ) d)) • b w := by
        rw [det]; field_simp; simp
      _ = _ := by module
  apply OMA.P_mo_187429.oscillator A B adj' comm' _ v hv l eig
  intro W hA hB
  apply irr W
  · intro w hw
    rw [inva]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (hA w hw)) (W.smul_mem _ (hB w hw)))
  · intro w hw
    rw [invb]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (hB w hw)) (W.smul_mem _ (hA w hw)))

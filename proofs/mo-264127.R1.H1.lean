import OMAReductions.R_mo_264127_R1

/-!
Compact symbolic positive scalar-ODE chain verifier for `OMA.R_mo_264127_R1.H1` (degrees 6 and 7).
Instead of hardcoding dense 22x22 / 29x29 matrices and 105 explicit row vectors, the ODE transition
operator is defined directly on sparse symbolic linear combinations and each chain is generated and
checked in the kernel by `decide +kernel`.
-/

namespace OMA.MO264127R1H1

private inductive Var
  | f (m : ℕ)
  | ψ (m : ℕ)
  | u (m w : ℕ)
  deriving DecidableEq

private def mkU (d a b : ℕ) : Var :=
  if d - 1 ≤ a + b ∨ a = d then .ψ a else .u a b

private def validVar (d : ℕ) : Var → Bool
  | .f m => decide (m ≤ d)
  | .ψ m => decide (m ≤ d)
  | .u m w => decide (1 ≤ m ∧ m + w ≤ d - 2)

private def stepVar (d : ℕ) : Var → List (ℤ × Var)
  | .f m =>
    if m < d then [(-((m + m * (d - m) : ℕ) : ℤ), .f m), (((m * (d - m) : ℕ) : ℤ), .f (m + 1))]
    else [(-(d : ℤ), .f d)]
  | .ψ m =>
    if m < d then [(-((m + (d - 1) * (d - m) : ℕ) : ℤ), .ψ m), ((((d - 1) * (d - m) : ℕ) : ℤ), .ψ (m + 1))]
    else [(-(d : ℤ), .ψ d)]
  | .u m w =>
    let k := m + w
    let rTot := k * (d - 2) + 2 - m
    let r1 := min (k * (d - m)) rTot
    let r0 := rTot - r1
    [(-((m + r1 + r0 : ℕ) : ℤ), .u m w), ((r1 : ℤ), mkU d (m + 1) w), ((r0 : ℤ), mkU d m (w + 1))]

private def insertTerm (c : ℤ) (v : Var) : List (ℤ × Var) → List (ℤ × Var)
  | [] => if c = 0 then [] else [(c, v)]
  | (a, w) :: r =>
    if w = v then if a + c = 0 then r else (a + c, w) :: r
    else (a, w) :: insertTerm c v r

private def addAll (xs acc : List (ℤ × Var)) : List (ℤ × Var) :=
  xs.foldl (fun a p => insertTerm p.1 p.2 a) acc

private def stepL (d : ℕ) (lam : ℤ) (l : List (ℤ × Var)) : List (ℤ × Var) :=
  l.foldl (fun acc p => addAll ((lam * p.1, p.2) :: (stepVar d p.2).map (fun q => (p.1 * q.1, q.2))) acc) []

private def initVec (d m : ℕ) : List (ℤ × Var) :=
  [(-(m : ℤ), .f (m + 1)), (((m - 1 : ℕ) : ℤ), mkU d (m + 1) 0), (1, mkU d m 1)]

private def chainOk (d : ℕ) : List ℤ → List (ℤ × Var) → Bool
  | [], l => l.isEmpty
  | lam :: rs, l => l.all (fun p => validVar d p.2) && decide (0 ≤ (l.map Prod.fst).sum) && chainOk d rs (stepL d lam l)

private def rates6 : List ℤ := [18, 18, 14, 14, 12, 12, 10, 10, 6]
private def rates7 : List ℤ := [27, 27, 22, 22, 17, 17, 16, 15, 15, 12, 12, 7]

private theorem chains_ok :
    ([1, 2, 3, 4].all fun m => chainOk 6 rates6 (initVec 6 m)) = true ∧
    ([1, 2, 3, 4, 5].all fun m => chainOk 7 rates7 (initVec 7 m)) = true := by
  decide +kernel

private noncomputable def evalV (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ) : Var → ℝ → ℝ
  | .f m, t => f m t
  | .ψ m, t => Ψ m t
  | .u m w, t => U m w t

private noncomputable def evalL (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ) (l : List (ℤ × Var)) (t : ℝ) : ℝ :=
  (l.map fun p => (p.1 : ℝ) * evalV f Ψ U p.2 t).sum

private lemma evalL_insert (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ) (c : ℤ) (v : Var)
    (l : List (ℤ × Var)) (t : ℝ) :
    evalL f Ψ U (insertTerm c v l) t = (c : ℝ) * evalV f Ψ U v t + evalL f Ψ U l t := by
  induction l with
  | nil =>
    by_cases h : c = 0 <;> simp [insertTerm, evalL, h]
  | cons p r ih =>
    rcases p with ⟨a, w⟩
    by_cases hw : w = v
    · subst hw
      by_cases ha : a + c = 0
      · have hcast : (a : ℝ) + (c : ℝ) = 0 := by exact_mod_cast ha
        simp only [insertTerm, ↓reduceIte, ha, evalL, List.map_cons, List.sum_cons]
        linear_combination -hcast * evalV f Ψ U w t
      · simp only [insertTerm, ↓reduceIte, ha, evalL, List.map_cons, List.sum_cons, Int.cast_add]; ring
    · simp only [insertTerm, hw, ↓reduceIte, evalL, List.map_cons, List.sum_cons] at ih ⊢; linarith

private lemma evalL_addAll (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ) (xs acc : List (ℤ × Var)) (t : ℝ) :
    evalL f Ψ U (addAll xs acc) t = evalL f Ψ U xs t + evalL f Ψ U acc t := by
  induction xs generalizing acc with
  | nil => simp [addAll, evalL]
  | cons p r ih =>
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih, evalL_insert]; simp only [evalL, List.map_cons, List.sum_cons]; ring

private lemma evalL_stepL (d : ℕ) (lam : ℤ) (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (l : List (ℤ × Var)) (t : ℝ) :
    evalL f Ψ U (stepL d lam l) t =
      (lam : ℝ) * evalL f Ψ U l t + (l.map fun p => (p.1 : ℝ) * evalL f Ψ U (stepVar d p.2) t).sum := by
  suffices ∀ acc, evalL f Ψ U (l.foldl (fun a p =>
      addAll ((lam * p.1, p.2) :: (stepVar d p.2).map (fun q => (p.1 * q.1, q.2))) a) acc) t =
      evalL f Ψ U acc t + (lam : ℝ) * evalL f Ψ U l t +
        (l.map fun p => (p.1 : ℝ) * evalL f Ψ U (stepVar d p.2) t).sum by
    simpa [stepL, evalL] using this []
  induction l with
  | nil => intro acc; simp [evalL]
  | cons p r ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, evalL_addAll]
    have hmap : ∀ qs : List (ℤ × Var),
        evalL f Ψ U (qs.map fun q => (p.1 * q.1, q.2)) t = (p.1 : ℝ) * evalL f Ψ U qs t := by
      intro qs; induction qs with
      | nil => simp [evalL]
      | cons q rest ihr =>
        simp only [List.map_cons, evalL, List.sum_cons, Int.cast_mul] at ihr ⊢; linarith
    simp only [evalL, List.map_cons, List.sum_cons, Int.cast_mul] at hmap ⊢
    rw [hmap]
    ring

private lemma scalar_nonneg {lam : ℝ} {g r : ℝ → ℝ} (h0 : 0 ≤ g 0)
    (hg : ∀ t, HasDerivAt g (-lam * g t + r t) t) (hr : ∀ t, 0 ≤ t → 0 ≤ r t) :
    ∀ t, 0 ≤ t → 0 ≤ g t := by
  let h : ℝ → ℝ := fun t => Real.exp (lam * t) * g t
  have hd (t : ℝ) : HasDerivAt h (Real.exp (lam * t) * r t) t := by
    have he : HasDerivAt (fun s => Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
    exact (he.mul (hg t)).congr_deriv (by ring)
  have hdiff : Differentiable ℝ h := fun t => (hd t).differentiableAt
  have hm : MonotoneOn h (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hdiff.continuous.continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    fun t ht => by rw [(hd t).deriv]; exact mul_nonneg (Real.exp_nonneg _) (hr t (le_of_lt (by simpa using ht)))
  intro t ht
  exact nonneg_of_mul_nonneg_right (le_trans (by simpa [h] using h0) (hm (Set.mem_Ici.mpr le_rfl) ht ht)) (Real.exp_pos _)

private lemma chainOk_sound (d : ℕ) (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (hv0 : ∀ v, validVar d v = true → evalV f Ψ U v 0 = 1)
    (hvd : ∀ v, validVar d v = true → ∀ t, HasDerivAt (evalV f Ψ U v) (evalL f Ψ U (stepVar d v) t) t)
    (rs : List ℤ) (l : List (ℤ × Var)) (hok : chainOk d rs l = true) :
    ∀ t, 0 ≤ t → 0 ≤ evalL f Ψ U l t := by
  induction rs generalizing l with
  | nil =>
    intro t _; simp only [chainOk, List.isEmpty_iff] at hok; simp [hok, evalL]
  | cons lam rest ih =>
    simp only [chainOk, Bool.and_eq_true, List.all_eq_true] at hok
    have h0 : 0 ≤ evalL f Ψ U l 0 := by
      have hs : evalL f Ψ U l 0 = ((l.map Prod.fst).sum : ℝ) := by
        have hv : ∀ p ∈ l, evalV f Ψ U p.2 0 = 1 := fun p hp => hv0 p.2 (hok.1.1 p hp)
        clear hok ih; induction l with
        | nil => simp [evalL]
        | cons p r ihr =>
          have h1 := ihr fun q hq => hv q (List.mem_cons_of_mem _ hq)
          simp only [evalL, List.map_cons, List.sum_cons, hv p (by simp), mul_one, Int.cast_add] at h1 ⊢
          rw [h1]
      rw [hs]; exact_mod_cast of_decide_eq_true hok.1.2
    have hder (t : ℝ) : HasDerivAt (evalL f Ψ U l) (-(lam : ℝ) * evalL f Ψ U l t + evalL f Ψ U (stepL d lam l) t) t := by
      have hl : HasDerivAt (evalL f Ψ U l) ((l.map fun p => (p.1 : ℝ) * evalL f Ψ U (stepVar d p.2) t).sum) t := by
        have hv : ∀ p ∈ l, HasDerivAt (evalV f Ψ U p.2) (evalL f Ψ U (stepVar d p.2) t) t :=
          fun p hp => hvd p.2 (hok.1.1 p hp) t
        clear hok h0 ih; induction l with
        | nil =>
          change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
          exact hasDerivAt_const t 0
        | cons p r ihr =>
          have h1 := ((hv p (by simp)).const_mul (p.1 : ℝ)).add (ihr fun q hq => hv q (List.mem_cons_of_mem _ hq))
          have hfn : evalL f Ψ U (p :: r) = (fun s => (p.1 : ℝ) * evalV f Ψ U p.2 s) + evalL f Ψ U r := by
            funext s; simp [evalL]
          rw [hfn]; simpa only [List.map_cons, List.sum_cons] using h1
      exact hl.congr_deriv (by rw [evalL_stepL]; ring)
    exact scalar_nonneg h0 hder (ih _ hok.2)

end OMA.MO264127R1H1

open OMA.MO264127R1H1 in
theorem OMA.solution : OMA.R_mo_264127_R1.H1 := by
  intro d hd f Ψ U hf0 hfd hf hΨ0 hΨd hΨ hUb hU0 hU m hm hmd t ht
  have hevMkU (a b : ℕ) (s : ℝ) : evalV f Ψ U (mkU d a b) s = U a b s := by
    unfold mkU; split_ifs with h
    · exact (hUb a b s h).symm
    · rfl
  have hv0 : ∀ v, validVar d v = true → evalV f Ψ U v 0 = 1 := by
    intro v hv; cases v with
    | f k => exact hf0 k
    | ψ k => exact hΨ0 k
    | u a b => simp only [validVar, decide_eq_true_eq] at hv; exact hU0 a b hv.2
  have hvd : ∀ v, validVar d v = true → ∀ s, HasDerivAt (evalV f Ψ U v) (evalL f Ψ U (stepVar d v) s) s := by
    intro v hv s; cases v with
    | f k =>
      simp only [validVar, decide_eq_true_eq] at hv
      by_cases hk : k < d
      · refine (hf k hk s).congr_deriv ?_
        simp only [stepVar, hk, ↓reduceIte, evalL, evalV, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        push_cast [Nat.cast_sub hv]; ring
      · obtain rfl : k = d := by omega
        refine (hfd s).congr_deriv ?_
        simp [stepVar, evalL, evalV]
    | ψ k =>
      simp only [validVar, decide_eq_true_eq] at hv
      by_cases hk : k < d
      · refine (hΨ k hk s).congr_deriv ?_
        have hd1 : 1 ≤ d := by omega
        simp only [stepVar, hk, ↓reduceIte, evalL, evalV, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        push_cast [Nat.cast_sub hv, Nat.cast_sub hd1]; ring
      · obtain rfl : k = d := by omega
        refine (hΨd s).congr_deriv ?_
        simp [stepVar, evalL, evalV]
    | u a b =>
      simp only [validVar, decide_eq_true_eq] at hv
      refine (hU a b hv.1 hv.2 s).congr_deriv ?_
      simp only [stepVar, evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hevMkU]
      simp only [evalV]; push_cast; ring
  have hchain : 0 ≤ evalL f Ψ U (initVec d m) t := by
    rcases hd with rfl | rfl
    · have hmem : m ∈ ([1, 2, 3, 4] : List ℕ) := by interval_cases m <;> simp
      exact chainOk_sound 6 f Ψ U hv0 hvd rates6 _ (List.all_eq_true.mp chains_ok.1 m hmem) t ht
    · have hmem : m ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases m <;> simp
      exact chainOk_sound 7 f Ψ U hv0 hvd rates7 _ (List.all_eq_true.mp chains_ok.2 m hmem) t ht
  simp only [initVec, evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hevMkU, Int.cast_neg, Int.cast_natCast, Int.cast_one, one_mul] at hchain
  simp only [evalV] at hchain
  linarith

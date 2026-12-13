import OMAStatements.S_mo_374425

open Finset

namespace MO374425

/-!
## Proof of MathOverflow 374425 (`OMA.S_mo_374425.main`)

We show `∃ c > 0, ∀ k : ℕ, c ^ k ≤ beta k` with `c = 3 / 80`.

Key structural observation:
1. Notice `lapAdj u = -lap u`. Under the unitary diagonal gauge
   `phase y = if Even y then 1 else I`, `lap` conjugates to the purely real operator
   `(L v)(x, y) = (v(x+1, y) - v(x-1, y)) + (-1)^(y+1) (v(x, y+1) - v(x, y-1))`,
   whose horizontal and vertical parts satisfy `Bx^T = -Bx`, `By^T = By`, and `Bx By = By Bx`,
   so `Bx v ⊥ By v` and `‖L v‖₂ ≤ √8 ‖v‖₂`.
2. Setting `wgt n = √(n.1² + n.2²) + 1`, `S v n = v n / √(wgt n)`, `T v n = v n / wgt n`,
   and `B v = -(S ∘ L ∘ T ∘ L ∘ S) v`, we have `stepC^[k] delta0 = gauge (S (B^[k] d0))` and
   `B² = S ∘ L ∘ T ∘ L ∘ T ∘ L ∘ T ∘ L ∘ S` satisfies `Q-symmetry` `⟨u, B² v⟩ = ⟨Q B² Q u, v⟩`
   where `Q v (x, y) = (-1)^y v(x, y)`.
3. Every even iterate `v_{2m} = (B²)^[m] d0` is finitely supported and lies in the signed `D₄`
   symmetry subspace `IsSym`. We decompose `v = α ŵ + r` (`r ⊥ w`) around the 3-orbit rational
   vector `w = 42 E₀ - 7 E₁ + 3 E₂` (`‖w‖² = 1996`, supported on `y`-even points so `Q w = w`).
4. Splitting `r = r_core + r_tail` at `x² + y² < 25` (just 6 `D₄` orbits):
   - On `r_tail` (`x² + y² ≥ 25`), five steps of `‖L‖ ≤ √8` and radial shift `|n ± eᵢ| ≥ |n| - 1`
     give `‖B² r_tail‖₂ ≤ (31/100) ‖r_tail‖₂`.
   - On `r_core`, approximating `S` and `T` on `x² + y² ≤ 68` to accuracy `1/8192` via `D = 4096`
     integer tables gives telescoping error `≤ 160/4096`, and exact integer arithmetic on a `17×17`
     grid certifies `|μ| ≥ 1.71`, `e₁ = e₂ ≤ 0.53`, and `‖P B² P‖_sym ≤ 0.38`.
5. Thus the cone `‖r‖₂ ≤ 0.55 |α|` is invariant under `B²` with `|α_{m+1}| ≥ 1.4 |α_m|`, yielding
   `beta (2m) ≥ |v_{2m}(0,0)| ≥ 3/10` and `beta (2m+1) ≥ beta (2m+2) / 8 ≥ 3/80`.
-/

/-! ### 1. Real gauge reduction -/

private noncomputable def wgt (n : ℤ × ℤ) : ℝ :=
  Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + 1

private lemma wgt_ge_one (n : ℤ × ℤ) : 1 ≤ wgt n := by
  unfold wgt
  linarith [Real.sqrt_nonneg ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)]

private lemma wgt_pos (n : ℤ × ℤ) : 0 < wgt n := by
  linarith [wgt_ge_one n]

private lemma wgt_zero : wgt (0, 0) = 1 := by
  simp [wgt]

private lemma wgt_rot (x y : ℤ) : wgt (-y, x) = wgt (x, y) := by
  unfold wgt
  congr 2
  push_cast
  ring

private lemma wgt_neg_x (x y : ℤ) : wgt (-x, y) = wgt (x, y) := by
  unfold wgt
  congr 2
  push_cast
  ring

private lemma wgt_neg_y (x y : ℤ) : wgt (x, -y) = wgt (x, y) := by
  unfold wgt
  congr 2
  push_cast
  ring

private noncomputable def phase (y : ℤ) : ℂ :=
  if Even y then 1 else Complex.I

private lemma norm_phase (y : ℤ) : ‖phase y‖ = 1 := by
  unfold phase
  split_ifs <;> simp

private lemma even_add_one_iff (y : ℤ) : Even (y + 1) ↔ ¬ Even y := by
  rw [Int.even_add_one]

private lemma even_sub_one_iff (y : ℤ) : Even (y - 1) ↔ ¬ Even y := by
  have h : y - 1 = y + (-1) := sub_eq_add_neg y 1
  rw [h, Int.even_add]
  have h1 : ¬ Even (-1 : ℤ) := by decide
  simp [h1]

private def Bx (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  v (n.1 + 1, n.2) - v (n.1 - 1, n.2)

private def By (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  (if Even n.2 then (-1 : ℝ) else 1) * (v (n.1, n.2 + 1) - v (n.1, n.2 - 1))

private def L (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  Bx v n + By v n

private noncomputable def S (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  v n / Real.sqrt (wgt n)

private noncomputable def T (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  v n / wgt n

private def Q (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  (if Even n.2 then (1 : ℝ) else -1) * v n

private noncomputable def B (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  -(S (L (T (L (S v)))) n)

private noncomputable def B2 (v : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  B (B v)

private noncomputable def gauge (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℂ :=
  phase n.2 * (v n : ℂ)

private def d0 (n : ℤ × ℤ) : ℝ :=
  if n = (0, 0) then 1 else 0

private lemma S_S (v : ℤ × ℤ → ℝ) : S (S v) = T v := by
  ext n
  simp only [S, T, div_div, Real.mul_self_sqrt (le_of_lt (wgt_pos n))]

private lemma L_neg (v : ℤ × ℤ → ℝ) : L (fun n => -v n) = fun n => -(L v n) := by
  ext n
  simp only [L, Bx, By]
  ring

private lemma L_add (u v : ℤ × ℤ → ℝ) : L (fun n => u n + v n) = fun n => L u n + L v n := by
  ext n
  simp only [L, Bx, By]
  ring

private lemma L_sub (u v : ℤ × ℤ → ℝ) : L (fun n => u n - v n) = fun n => L u n - L v n := by
  ext n
  simp only [L, Bx, By]
  ring

private lemma L_smul (c : ℝ) (v : ℤ × ℤ → ℝ) : L (fun n => c * v n) = fun n => c * L v n := by
  ext n
  simp only [L, Bx, By]
  ring

private lemma S_neg (v : ℤ × ℤ → ℝ) : S (fun n => -v n) = fun n => -(S v n) := by
  ext n; simp [S, neg_div]

private lemma S_add (u v : ℤ × ℤ → ℝ) : S (fun n => u n + v n) = fun n => S u n + S v n := by
  ext n; simp [S, add_div]

private lemma S_sub (u v : ℤ × ℤ → ℝ) : S (fun n => u n - v n) = fun n => S u n - S v n := by
  ext n; simp [S, sub_div]

private lemma S_smul (c : ℝ) (v : ℤ × ℤ → ℝ) : S (fun n => c * v n) = fun n => c * S v n := by
  ext n; simp [S, mul_div_assoc]

private lemma T_neg (v : ℤ × ℤ → ℝ) : T (fun n => -v n) = fun n => -(T v n) := by
  ext n; simp [T, neg_div]

private lemma T_add (u v : ℤ × ℤ → ℝ) : T (fun n => u n + v n) = fun n => T u n + T v n := by
  ext n; simp [T, add_div]

private lemma T_sub (u v : ℤ × ℤ → ℝ) : T (fun n => u n - v n) = fun n => T u n - T v n := by
  ext n; simp [T, sub_div]

private lemma T_smul (c : ℝ) (v : ℤ × ℤ → ℝ) : T (fun n => c * v n) = fun n => c * T v n := by
  ext n; simp [T, mul_div_assoc]

private lemma B2_eq (v : ℤ × ℤ → ℝ) :
    B2 v = S (L (T (L (T (L (T (L (S v)))))))) := by
  have hB : ∀ w : ℤ × ℤ → ℝ, B w = fun n => -(S (L (T (L (S w)))) n) := fun _ => rfl
  rw [B2, hB (B v), hB v, S_neg, L_neg, T_neg, L_neg, S_neg, S_S]
  ext n; simp only [neg_neg]

private lemma B2_add (u v : ℤ × ℤ → ℝ) :
    B2 (fun n => u n + v n) = fun n => B2 u n + B2 v n := by
  rw [B2_eq, B2_eq, B2_eq, S_add, L_add, T_add, L_add, T_add, L_add, T_add, L_add, S_add]

private lemma B2_sub (u v : ℤ × ℤ → ℝ) :
    B2 (fun n => u n - v n) = fun n => B2 u n - B2 v n := by
  rw [B2_eq, B2_eq, B2_eq, S_sub, L_sub, T_sub, L_sub, T_sub, L_sub, T_sub, L_sub, S_sub]

private lemma B2_smul (c : ℝ) (v : ℤ × ℤ → ℝ) :
    B2 (fun n => c * v n) = fun n => c * B2 v n := by
  rw [B2_eq, B2_eq, S_smul, L_smul, T_smul, L_smul, T_smul, L_smul, T_smul, L_smul, S_smul]

private lemma lapAdj_eq_neg_lap (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    OMA.S_mo_374425.lapAdj u n = -(OMA.S_mo_374425.lap u n) := by
  unfold OMA.S_mo_374425.lapAdj OMA.S_mo_374425.lap
  ring

private lemma lap_gauge (v : ℤ × ℤ → ℝ) :
    OMA.S_mo_374425.lap (gauge v) = gauge (L v) := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_374425.lap, gauge, L, Bx, By, phase]
  by_cases hy : Even y
  · have h1 : ¬ Even (y + 1) := by rwa [even_add_one_iff, not_not]
    have h2 : ¬ Even (y - 1) := by rwa [even_sub_one_iff, not_not]
    simp only [hy, h1, h2, ↓reduceIte, one_mul, neg_one_mul]
    push_cast
    calc
      (v (x + 1, y) : ℂ) - v (x - 1, y) +
          Complex.I * (Complex.I * v (x, y + 1) - Complex.I * v (x, y - 1))
          = v (x + 1, y) - v (x - 1, y) + Complex.I ^ 2 * (v (x, y + 1) - v (x, y - 1)) := by ring
      _ = v (x + 1, y) - v (x - 1, y) + (-(v (x, y + 1) - v (x, y - 1))) := by
          rw [Complex.I_sq]; ring
  · have h1 : Even (y + 1) := (even_add_one_iff y).mpr hy
    have h2 : Even (y - 1) := (even_sub_one_iff y).mpr hy
    simp only [hy, h1, h2, ↓reduceIte, one_mul]
    push_cast
    ring

private lemma reg_gauge (v : ℤ × ℤ → ℝ) :
    OMA.S_mo_374425.reg (gauge v) = gauge (T v) := by
  ext n
  simp only [OMA.S_mo_374425.reg, gauge, T, wgt]
  push_cast
  ring

private lemma reg_neg (u : ℤ × ℤ → ℂ) :
    OMA.S_mo_374425.reg (fun n => -u n) = fun n => -(OMA.S_mo_374425.reg u n) := by
  ext n
  simp [OMA.S_mo_374425.reg, neg_div]

private lemma gauge_neg (v : ℤ × ℤ → ℝ) :
    gauge (fun n => -v n) = fun n => -(gauge v n) := by
  ext n
  simp [gauge]

private noncomputable def stepC (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  OMA.S_mo_374425.reg (OMA.S_mo_374425.lapAdj (OMA.S_mo_374425.reg (OMA.S_mo_374425.lap u)))

private lemma stepC_gauge_S (v : ℤ × ℤ → ℝ) :
    stepC (gauge (S v)) = gauge (S (B v)) := by
  unfold stepC
  rw [lap_gauge, reg_gauge]
  have h1 : OMA.S_mo_374425.lapAdj (gauge (T (L (S v)))) =
      fun n => -(gauge (L (T (L (S v)))) n) := by
    ext n
    rw [lapAdj_eq_neg_lap, lap_gauge]
  rw [h1, reg_neg, reg_gauge, ← gauge_neg]
  congr 1
  have hB : B v = fun n => -(S (L (T (L (S v)))) n) := rfl
  rw [hB, S_neg, S_S]

private lemma gauge_S_d0 : gauge (S d0) = OMA.S_mo_374425.delta0 := by
  ext n
  unfold gauge S d0 OMA.S_mo_374425.delta0
  by_cases hn : n = (0, 0)
  · subst hn
    simp [phase, wgt_zero]
  · simp [hn]

private lemma iter_stepC_eq (k : ℕ) :
    stepC^[k] OMA.S_mo_374425.delta0 = gauge (S (B^[k] d0)) := by
  induction k with
  | zero =>
    simp [gauge_S_d0]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, stepC_gauge_S]

private lemma iter_B_two_mul (m : ℕ) : B^[2 * m] d0 = B2^[m] d0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    rfl

/-! ### 2. Finite support, inner product, `‖L‖ ≤ √8`, and `Q`-adjointness -/

private noncomputable def box (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)

private lemma mem_box_iff (N : ℕ) (p : ℤ × ℤ) :
    p ∈ box N ↔ (-(N : ℤ) ≤ p.1 ∧ p.1 ≤ N) ∧ (-(N : ℤ) ≤ p.2 ∧ p.2 ≤ N) := by
  simp [box]

private def SuppIn (N : ℕ) (v : ℤ × ℤ → ℝ) : Prop :=
  ∀ p : ℤ × ℤ, p ∉ box N → v p = 0

private def FinSupp (v : ℤ × ℤ → ℝ) : Prop :=
  ∃ N : ℕ, SuppIn N v

private lemma SuppIn.mono {N M : ℕ} (hNM : N ≤ M) {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn M v := by
  intro p hp
  apply hv p
  intro hpN
  apply hp
  rw [mem_box_iff] at hpN ⊢
  omega

private lemma SuppIn.L {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn (N + 1) (MO374425.L v) := by
  intro p hp
  rw [mem_box_iff] at hp
  have h1 : v (p.1 + 1, p.2) = 0 := hv _ (by rw [mem_box_iff]; omega)
  have h2 : v (p.1 - 1, p.2) = 0 := hv _ (by rw [mem_box_iff]; omega)
  have h3 : v (p.1, p.2 + 1) = 0 := hv _ (by rw [mem_box_iff]; omega)
  have h4 : v (p.1, p.2 - 1) = 0 := hv _ (by rw [mem_box_iff]; omega)
  simp [MO374425.L, MO374425.Bx, MO374425.By, h1, h2, h3, h4]

private lemma SuppIn.Bx {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn (N + 1) (MO374425.Bx v) := by
  intro p hp
  rw [mem_box_iff] at hp
  have h1 : v (p.1 + 1, p.2) = 0 := hv _ (by rw [mem_box_iff]; omega)
  have h2 : v (p.1 - 1, p.2) = 0 := hv _ (by rw [mem_box_iff]; omega)
  simp [MO374425.Bx, h1, h2]

private lemma SuppIn.By {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn (N + 1) (MO374425.By v) := by
  intro p hp
  rw [mem_box_iff] at hp
  have h3 : v (p.1, p.2 + 1) = 0 := hv _ (by rw [mem_box_iff]; omega)
  have h4 : v (p.1, p.2 - 1) = 0 := hv _ (by rw [mem_box_iff]; omega)
  simp [MO374425.By, h3, h4]

private lemma SuppIn.mul_left {N : ℕ} (f : ℤ × ℤ → ℝ) {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn N (fun p => f p * v p) := by
  intro p hp
  simp [hv p hp]

private lemma SuppIn.S {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) : SuppIn N (MO374425.S v) := by
  intro p hp; simp [MO374425.S, hv p hp]

private lemma SuppIn.T {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) : SuppIn N (MO374425.T v) := by
  intro p hp; simp [MO374425.T, hv p hp]

private lemma SuppIn.Q {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) : SuppIn N (MO374425.Q v) := by
  intro p hp; simp [MO374425.Q, hv p hp]

private lemma SuppIn.neg {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn N (fun p => -v p) := by
  intro p hp; simp [hv p hp]

private lemma SuppIn.smul {N : ℕ} (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn N (fun p => c * v p) :=
  hv.mul_left _

private lemma SuppIn.add {N : ℕ} {u v : ℤ × ℤ → ℝ} (hu : SuppIn N u) (hv : SuppIn N v) :
    SuppIn N (fun p => u p + v p) := by
  intro p hp; simp [hu p hp, hv p hp]

private lemma SuppIn.sub {N : ℕ} {u v : ℤ × ℤ → ℝ} (hu : SuppIn N u) (hv : SuppIn N v) :
    SuppIn N (fun p => u p - v p) := by
  intro p hp; simp [hu p hp, hv p hp]

private lemma SuppIn.B {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn (N + 2) (B v) :=
  hv.S.L.T.L.S.neg

private lemma SuppIn.B2 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn (N + 4) (B2 v) :=
  hv.B.B

private lemma suppIn_d0 : SuppIn 0 d0 := by
  intro p hp
  rw [mem_box_iff] at hp
  unfold d0
  rw [if_neg]
  intro heq
  apply hp
  rw [heq]
  omega

private lemma suppIn_iter_B (k : ℕ) : SuppIn (2 * k) (B^[k] d0) := by
  induction k with
  | zero => exact suppIn_d0
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = 2 * k + 2 by omega]
    exact ih.B

private lemma FinSupp.L {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (L v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 1, hN.L⟩

private lemma FinSupp.Bx {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (Bx v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 1, hN.Bx⟩

private lemma FinSupp.By {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (By v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 1, hN.By⟩

private lemma FinSupp.S {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (S v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.S⟩

private lemma FinSupp.T {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (T v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.T⟩

private lemma FinSupp.Q {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (Q v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.Q⟩

private lemma FinSupp.B {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (B v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 2, hN.B⟩

private lemma FinSupp.B2 {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (B2 v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 4, hN.B2⟩

private lemma FinSupp.smul (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    FinSupp (fun p => c * v p) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.smul c⟩

private lemma FinSupp.add {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    FinSupp (fun p => u p + v p) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  exact ⟨max N M, (hN.mono (le_max_left N M)).add (hM.mono (le_max_right N M))⟩

private lemma FinSupp.sub {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    FinSupp (fun p => u p - v p) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  exact ⟨max N M, (hN.mono (le_max_left N M)).sub (hM.mono (le_max_right N M))⟩

private noncomputable def ip (u v : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, u p * v p

private noncomputable def nsq (v : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (v p) ^ 2

private noncomputable def nrm (v : ℤ × ℤ → ℝ) : ℝ :=
  Real.sqrt (nsq v)

private lemma ip_eq_sum_left {N : ℕ} {u v : ℤ × ℤ → ℝ} (hu : SuppIn N u) :
    ip u v = ∑ p ∈ box N, u p * v p :=
  tsum_eq_sum fun p hp => by simp [hu p hp]

private lemma ip_eq_sum_right {N : ℕ} {u v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    ip u v = ∑ p ∈ box N, u p * v p :=
  tsum_eq_sum fun p hp => by simp [hv p hp]

private lemma nsq_eq_sum {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    nsq v = ∑ p ∈ box N, (v p) ^ 2 :=
  tsum_eq_sum fun p hp => by simp [hv p hp]

private lemma ip_self (v : ℤ × ℤ → ℝ) : ip v v = nsq v := by
  unfold ip nsq
  congr 1; ext p; ring

private lemma ip_symm (u v : ℤ × ℤ → ℝ) : ip u v = ip v u := by
  unfold ip
  congr 1; ext p; ring

private lemma nsq_nonneg {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : 0 ≤ nsq v := by
  rcases hv with ⟨N, hN⟩
  rw [nsq_eq_sum hN]
  exact Finset.sum_nonneg fun p _ => sq_nonneg _

private lemma nrm_nonneg (v : ℤ × ℤ → ℝ) : 0 ≤ nrm v :=
  Real.sqrt_nonneg _

private lemma nrm_sq {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : (nrm v) ^ 2 = nsq v :=
  Real.sq_sqrt (nsq_nonneg hv)

private lemma ip_add_left {u₁ u₂ v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    ip (fun p => u₁ p + u₂ p) v = ip u₁ v + ip u₂ v := by
  rcases hv with ⟨N, hN⟩
  rw [ip_eq_sum_right hN, ip_eq_sum_right hN, ip_eq_sum_right hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma ip_add_right {u v₁ v₂ : ℤ × ℤ → ℝ} (hu : FinSupp u) :
    ip u (fun p => v₁ p + v₂ p) = ip u v₁ + ip u v₂ := by
  rw [ip_symm, ip_add_left hu, ip_symm, ip_symm v₂ u]

private lemma ip_sub_left {u₁ u₂ v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    ip (fun p => u₁ p - u₂ p) v = ip u₁ v - ip u₂ v := by
  rcases hv with ⟨N, hN⟩
  rw [ip_eq_sum_right hN, ip_eq_sum_right hN, ip_eq_sum_right hN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma ip_sub_right {u v₁ v₂ : ℤ × ℤ → ℝ} (hu : FinSupp u) :
    ip u (fun p => v₁ p - v₂ p) = ip u v₁ - ip u v₂ := by
  rw [ip_symm, ip_sub_left hu, ip_symm, ip_symm v₂ u]

private lemma ip_smul_left (c : ℝ) {u v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    ip (fun p => c * u p) v = c * ip u v := by
  rcases hv with ⟨N, hN⟩
  rw [ip_eq_sum_right hN, ip_eq_sum_right hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma ip_smul_right (c : ℝ) {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) :
    ip u (fun p => c * v p) = c * ip u v := by
  rw [ip_symm, ip_smul_left c hu, ip_symm]

private lemma nsq_add {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    nsq (fun p => u p + v p) = nsq u + 2 * ip u v + nsq v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  set K := max N M
  have hNK : SuppIn K u := hN.mono (le_max_left N M)
  have hMK : SuppIn K v := hM.mono (le_max_right N M)
  rw [nsq_eq_sum (hNK.add hMK), nsq_eq_sum hNK, nsq_eq_sum hMK, ip_eq_sum_left hNK]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma nsq_sub {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    nsq (fun p => u p - v p) = nsq u - 2 * ip u v + nsq v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  set K := max N M
  have hNK : SuppIn K u := hN.mono (le_max_left N M)
  have hMK : SuppIn K v := hM.mono (le_max_right N M)
  rw [nsq_eq_sum (hNK.sub hMK), nsq_eq_sum hNK, nsq_eq_sum hMK, ip_eq_sum_left hNK]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma nsq_smul (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nsq (fun p => c * v p) = c ^ 2 * nsq v := by
  rcases hv with ⟨N, hN⟩
  rw [nsq_eq_sum (hN.smul c), nsq_eq_sum hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma nrm_smul (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nrm (fun p => c * v p) = |c| * nrm v := by
  unfold nrm
  rw [nsq_smul c hv, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma ip_abs_le {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    |ip u v| ≤ nrm u * nrm v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  set K := max N M
  have hNK : SuppIn K u := hN.mono (le_max_left N M)
  have hMK : SuppIn K v := hM.mono (le_max_right N M)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (box K) u v
  rw [← ip_eq_sum_left hNK, ← nsq_eq_sum hNK, ← nsq_eq_sum hMK] at hcs
  have hsq : |ip u v| ^ 2 ≤ (nrm u * nrm v) ^ 2 := by
    rw [sq_abs, mul_pow, nrm_sq ⟨N, hN⟩, nrm_sq ⟨M, hM⟩]
    exact hcs
  nlinarith [abs_nonneg (ip u v), mul_nonneg (nrm_nonneg u) (nrm_nonneg v)]

private lemma nrm_add_le {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    nrm (fun p => u p + v p) ≤ nrm u + nrm v := by
  have hsq : (nrm (fun p => u p + v p)) ^ 2 ≤ (nrm u + nrm v) ^ 2 := by
    rw [nrm_sq (hu.add hv), nsq_add hu hv]
    have hcs := ip_abs_le hu hv
    have hle : ip u v ≤ nrm u * nrm v := le_trans (le_abs_self _) hcs
    have h1 := nrm_sq hu
    have h2 := nrm_sq hv
    nlinarith
  nlinarith [nrm_nonneg (fun p => u p + v p), nrm_nonneg u, nrm_nonneg v]

private lemma nrm_sub_le {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    nrm (fun p => u p - v p) ≤ nrm u + nrm v := by
  have hsq : (nrm (fun p => u p - v p)) ^ 2 ≤ (nrm u + nrm v) ^ 2 := by
    rw [nrm_sq (hu.sub hv), nsq_sub hu hv]
    have hcs := ip_abs_le hu hv
    have hle : -ip u v ≤ nrm u * nrm v := le_trans (neg_le_abs _) hcs
    have h1 := nrm_sq hu
    have h2 := nrm_sq hv
    nlinarith
  nlinarith [nrm_nonneg (fun p => u p - v p), nrm_nonneg u, nrm_nonneg v]

private lemma nrm_diag_le {c : ℝ} (hc : 0 ≤ c) (f : ℤ × ℤ → ℝ) {v : ℤ × ℤ → ℝ}
    (hv : FinSupp v) (hf : ∀ p, v p ≠ 0 → |f p| ≤ c) :
    nrm (fun p => f p * v p) ≤ c * nrm v := by
  rcases hv with ⟨N, hN⟩
  have hnsq : nsq (fun p => f p * v p) ≤ c ^ 2 * nsq v := by
    rw [nsq_eq_sum (hN.mul_left f), nsq_eq_sum hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hvp : v p = 0
    · simp [hvp]
    · have hfp : (f p) ^ 2 ≤ c ^ 2 := by
        have h := hf p hvp
        nlinarith [abs_nonneg (f p), sq_abs (f p)]
      calc
        (f p * v p) ^ 2 = (f p) ^ 2 * (v p) ^ 2 := by ring
        _ ≤ c ^ 2 * (v p) ^ 2 := mul_le_mul_of_nonneg_right hfp (sq_nonneg _)
  have hsq : (nrm (fun p => f p * v p)) ^ 2 ≤ (c * nrm v) ^ 2 := by
    rw [nrm_sq ⟨N, hN.mul_left f⟩, mul_pow, nrm_sq ⟨N, hN⟩]
    exact hnsq
  nlinarith [nrm_nonneg (fun p => f p * v p), mul_nonneg hc (nrm_nonneg v)]

private lemma abs_le_nrm {v : ℤ × ℤ → ℝ} (hv : FinSupp v) (p : ℤ × ℤ) :
    |v p| ≤ nrm v := by
  rcases hv with ⟨N, hN⟩
  by_cases hp : p ∈ box N
  · have hle : (v p) ^ 2 ≤ nsq v := by
      rw [nsq_eq_sum hN]
      exact Finset.single_le_sum (f := fun q => (v q) ^ 2) (fun q _ => sq_nonneg _) hp
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  · rw [hN p hp, abs_zero]
    exact nrm_nonneg v

private lemma tsum_shift_x (f : ℤ × ℤ → ℝ) (dx : ℤ) :
    (∑' p : ℤ × ℤ, f (p.1 + dx, p.2)) = ∑' p : ℤ × ℤ, f p := by
  exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.addRight dx) (Equiv.refl ℤ)) f

private lemma tsum_shift_y (f : ℤ × ℤ → ℝ) (dy : ℤ) :
    (∑' p : ℤ × ℤ, f (p.1, p.2 + dy)) = ∑' p : ℤ × ℤ, f p := by
  exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight dy)) f

private lemma summable_of_suppIn {N : ℕ} {f : ℤ × ℤ → ℝ} (hf : SuppIn N f) :
    Summable f := by
  apply summable_of_ne_finset_zero (s := box N)
  intro p hp
  exact hf p hp

private lemma ip_Bx_symm {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    ip (Bx u) v = -ip u (Bx v) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  have h1 : Summable (fun p : ℤ × ℤ => u (p.1 + 1, p.2) * v p) :=
    summable_of_suppIn (hM.mul_left _)
  have h2 : Summable (fun p : ℤ × ℤ => u (p.1 - 1, p.2) * v p) :=
    summable_of_suppIn (hM.mul_left _)
  have h3 : Summable (fun p : ℤ × ℤ => u p * v (p.1 + 1, p.2)) :=
    summable_of_suppIn (N := N) (fun p hp => by simp [hN p hp])
  have h4 : Summable (fun p : ℤ × ℤ => u p * v (p.1 - 1, p.2)) :=
    summable_of_suppIn (N := N) (fun p hp => by simp [hN p hp])
  have hs1 : (∑' p : ℤ × ℤ, u (p.1 + 1, p.2) * v p) = ∑' p : ℤ × ℤ, u p * v (p.1 - 1, p.2) := by
    have h := tsum_shift_x (fun p => u p * v (p.1 - 1, p.2)) 1
    simpa [add_sub_cancel_right] using h
  have hs2 : (∑' p : ℤ × ℤ, u (p.1 - 1, p.2) * v p) = ∑' p : ℤ × ℤ, u p * v (p.1 + 1, p.2) := by
    have h := tsum_shift_x (fun p => u p * v (p.1 + 1, p.2)) (-1)
    simpa [sub_eq_add_neg] using h
  unfold ip Bx
  have hlhs : (∑' p, (u (p.1 + 1, p.2) - u (p.1 - 1, p.2)) * v p) =
      (∑' p, u (p.1 + 1, p.2) * v p) - ∑' p, u (p.1 - 1, p.2) * v p := by
    rw [← h1.tsum_sub h2]
    congr 1; ext p; ring
  have hrhs : (∑' p, u p * (v (p.1 + 1, p.2) - v (p.1 - 1, p.2))) =
      (∑' p, u p * v (p.1 + 1, p.2)) - ∑' p, u p * v (p.1 - 1, p.2) := by
    rw [← h3.tsum_sub h4]
    congr 1; ext p; ring
  rw [hlhs, hrhs, hs1, hs2]
  ring

private lemma ip_By_symm {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    ip (By u) v = ip u (By v) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  let sg : ℤ → ℝ := fun y => if Even y then -1 else 1
  have hsg_add : ∀ y : ℤ, sg (y + 1) = -sg y := by
    intro y
    simp only [sg, even_add_one_iff]
    split_ifs <;> norm_num
  have hsg_sub : ∀ y : ℤ, sg (y - 1) = -sg y := by
    intro y
    simp only [sg, even_sub_one_iff]
    split_ifs <;> norm_num
  have h1 : Summable (fun p : ℤ × ℤ => sg p.2 * u (p.1, p.2 + 1) * v p) :=
    summable_of_suppIn (hM.mul_left _)
  have h2 : Summable (fun p : ℤ × ℤ => sg p.2 * u (p.1, p.2 - 1) * v p) :=
    summable_of_suppIn (hM.mul_left _)
  have h3 : Summable (fun p : ℤ × ℤ => u p * (sg p.2 * v (p.1, p.2 + 1))) :=
    summable_of_suppIn (N := N) (fun p hp => by simp [hN p hp])
  have h4 : Summable (fun p : ℤ × ℤ => u p * (sg p.2 * v (p.1, p.2 - 1))) :=
    summable_of_suppIn (N := N) (fun p hp => by simp [hN p hp])
  have hs1 : (∑' p : ℤ × ℤ, sg p.2 * u (p.1, p.2 + 1) * v p) =
      -(∑' p : ℤ × ℤ, u p * (sg p.2 * v (p.1, p.2 - 1))) := by
    rw [← tsum_neg, ← tsum_shift_y (fun p => -(u p * (sg p.2 * v (p.1, p.2 - 1)))) 1]
    refine tsum_congr fun ⟨x, y⟩ => ?_
    dsimp only
    simp only [add_sub_cancel_right, hsg_add]
    ring
  have hs2 : (∑' p : ℤ × ℤ, sg p.2 * u (p.1, p.2 - 1) * v p) =
      -(∑' p : ℤ × ℤ, u p * (sg p.2 * v (p.1, p.2 + 1))) := by
    rw [← tsum_neg, ← tsum_shift_y (fun p => -(u p * (sg p.2 * v (p.1, p.2 + 1)))) (-1)]
    refine tsum_congr fun ⟨x, y⟩ => ?_
    dsimp only
    have hsub : y + (-1) = y - 1 := (sub_eq_add_neg y 1).symm
    have hback : y + (-1) + 1 = y := by ring
    rw [hback, hsub, hsg_sub]
    ring
  unfold ip By
  have hlhs : (∑' p : ℤ × ℤ, sg p.2 * (u (p.1, p.2 + 1) - u (p.1, p.2 - 1)) * v p) =
      (∑' p, sg p.2 * u (p.1, p.2 + 1) * v p) - ∑' p, sg p.2 * u (p.1, p.2 - 1) * v p := by
    rw [← h1.tsum_sub h2]
    congr 1; ext p; ring
  have hrhs : (∑' p : ℤ × ℤ, u p * (sg p.2 * (v (p.1, p.2 + 1) - v (p.1, p.2 - 1)))) =
      (∑' p, u p * (sg p.2 * v (p.1, p.2 + 1))) - ∑' p, u p * (sg p.2 * v (p.1, p.2 - 1)) := by
    rw [← h3.tsum_sub h4]
    congr 1; ext p; ring
  change (∑' p : ℤ × ℤ, sg p.2 * (u (p.1, p.2 + 1) - u (p.1, p.2 - 1)) * v p) =
      ∑' p : ℤ × ℤ, u p * (sg p.2 * (v (p.1, p.2 + 1) - v (p.1, p.2 - 1)))
  rw [hlhs, hrhs, hs1, hs2]
  ring

private lemma Bx_By_comm (v : ℤ × ℤ → ℝ) : Bx (By v) = By (Bx v) := by
  ext ⟨x, y⟩
  simp only [Bx, By]
  ring

private lemma ip_Bx_By_zero {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    ip (Bx v) (By v) = 0 := by
  have h1 : ip (Bx v) (By v) = -ip v (Bx (By v)) := ip_Bx_symm hv hv.By
  have h2 : ip v (By (Bx v)) = ip (By v) (Bx v) := (ip_By_symm hv hv.Bx).symm
  rw [Bx_By_comm, h2, ip_symm (By v) (Bx v)] at h1
  linarith

private lemma nsq_Bx_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nsq (Bx v) ≤ 4 * nsq v := by
  rcases hv with ⟨N, hN⟩
  have h1 : Summable (fun p : ℤ × ℤ => (v (p.1 + 1, p.2)) ^ 2) :=
    summable_of_suppIn (N := N + 1) fun p hp => by
      rw [mem_box_iff] at hp
      have := hN (p.1 + 1, p.2) (by rw [mem_box_iff]; omega)
      simp [this]
  have h2 : Summable (fun p : ℤ × ℤ => (v (p.1 - 1, p.2)) ^ 2) :=
    summable_of_suppIn (N := N + 1) fun p hp => by
      rw [mem_box_iff] at hp
      have := hN (p.1 - 1, p.2) (by rw [mem_box_iff]; omega)
      simp [this]
  have hle : nsq (Bx v) ≤ ∑' p : ℤ × ℤ, (2 * (v (p.1 + 1, p.2)) ^ 2 + 2 * (v (p.1 - 1, p.2)) ^ 2) := by
    apply Summable.tsum_le_tsum _ (summable_of_suppIn (N := N + 1) fun p hp => by simp [hN.Bx p hp])
      ((h1.mul_left 2).add (h2.mul_left 2))
    intro p
    unfold Bx
    nlinarith [sq_nonneg (v (p.1 + 1, p.2) + v (p.1 - 1, p.2))]
  rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left,
    tsum_shift_x (fun p => (v p) ^ 2) 1,
    show (∑' p : ℤ × ℤ, (v (p.1 - 1, p.2)) ^ 2) = ∑' p : ℤ × ℤ, (v (p.1 + (-1), p.2)) ^ 2 by
      exact tsum_congr fun p => by rw [sub_eq_add_neg],
    tsum_shift_x (fun p => (v p) ^ 2) (-1)] at hle
  unfold nsq at hle ⊢
  linarith

private lemma nsq_By_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nsq (By v) ≤ 4 * nsq v := by
  rcases hv with ⟨N, hN⟩
  have h1 : Summable (fun p : ℤ × ℤ => (v (p.1, p.2 + 1)) ^ 2) :=
    summable_of_suppIn (N := N + 1) fun p hp => by
      rw [mem_box_iff] at hp
      have := hN (p.1, p.2 + 1) (by rw [mem_box_iff]; omega)
      simp [this]
  have h2 : Summable (fun p : ℤ × ℤ => (v (p.1, p.2 - 1)) ^ 2) :=
    summable_of_suppIn (N := N + 1) fun p hp => by
      rw [mem_box_iff] at hp
      have := hN (p.1, p.2 - 1) (by rw [mem_box_iff]; omega)
      simp [this]
  have hle : nsq (By v) ≤ ∑' p : ℤ × ℤ, (2 * (v (p.1, p.2 + 1)) ^ 2 + 2 * (v (p.1, p.2 - 1)) ^ 2) := by
    apply Summable.tsum_le_tsum _ (summable_of_suppIn (N := N + 1) fun p hp => by simp [hN.By p hp])
      ((h1.mul_left 2).add (h2.mul_left 2))
    intro p
    unfold By
    have hsg : (if Even p.2 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
    nlinarith [sq_nonneg (v (p.1, p.2 + 1) + v (p.1, p.2 - 1)), hsg]
  rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left,
    tsum_shift_y (fun p => (v p) ^ 2) 1,
    show (∑' p : ℤ × ℤ, (v (p.1, p.2 - 1)) ^ 2) = ∑' p : ℤ × ℤ, (v (p.1, p.2 + (-1))) ^ 2 by
      exact tsum_congr fun p => by rw [sub_eq_add_neg],
    tsum_shift_y (fun p => (v p) ^ 2) (-1)] at hle
  unfold nsq at hle ⊢
  linarith

private lemma nrm_L_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nrm (L v) ≤ Real.sqrt 8 * nrm v := by
  have hnsq : nsq (L v) ≤ 8 * nsq v := by
    change nsq (fun p => Bx v p + By v p) ≤ 8 * nsq v
    rw [nsq_add hv.Bx hv.By, ip_Bx_By_zero hv]
    linarith [nsq_Bx_le hv, nsq_By_le hv]
  have hsq : (nrm (L v)) ^ 2 ≤ (Real.sqrt 8 * nrm v) ^ 2 := by
    rw [nrm_sq hv.L, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), nrm_sq hv]
    exact hnsq
  nlinarith [nrm_nonneg (L v), mul_nonneg (Real.sqrt_nonneg 8) (nrm_nonneg v)]

private lemma Q_Q (v : ℤ × ℤ → ℝ) : Q (Q v) = v := by
  ext n; unfold Q; split_ifs <;> ring

private lemma Q_S (v : ℤ × ℤ → ℝ) : Q (S v) = S (Q v) := by
  ext n; unfold Q S; ring

private lemma Q_T (v : ℤ × ℤ → ℝ) : Q (T v) = T (Q v) := by
  ext n; unfold Q T; ring

private lemma Q_L_Q (v : ℤ × ℤ → ℝ) : Q (L (Q v)) = fun n => Bx v n - By v n := by
  ext ⟨x, y⟩
  unfold Q L Bx By
  by_cases hy : Even y
  · have h1 : ¬ Even (y + 1) := by rwa [even_add_one_iff, not_not]
    have h2 : ¬ Even (y - 1) := by rwa [even_sub_one_iff, not_not]
    simp only [hy, h1, h2, ↓reduceIte]
    ring
  · have h1 : Even (y + 1) := (even_add_one_iff y).mpr hy
    have h2 : Even (y - 1) := (even_sub_one_iff y).mpr hy
    simp only [hy, h1, h2, ↓reduceIte]
    ring

private lemma ip_S_symm (u v : ℤ × ℤ → ℝ) : ip u (S v) = ip (S u) v := by
  unfold ip S; congr 1; ext p; ring

private lemma ip_T_symm (u v : ℤ × ℤ → ℝ) : ip u (T v) = ip (T u) v := by
  unfold ip T; congr 1; ext p; ring

private lemma ip_Q_symm (u v : ℤ × ℤ → ℝ) : ip u (Q v) = ip (Q u) v := by
  unfold ip Q; congr 1; ext p; ring

private lemma ip_L_adj {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    ip u (L v) = -ip (Q (L (Q u))) v := by
  change ip u (fun p => Bx v p + By v p) = -ip (Q (L (Q u))) v
  rw [ip_add_right hu, Q_L_Q, ip_sub_left hv]
  have hx := ip_Bx_symm hu hv
  have hy := ip_By_symm hu hv
  linarith

private lemma ip_B2_adj {u v : ℤ × ℤ → ℝ} (hu : FinSupp u) (hv : FinSupp v) :
    ip u (B2 v) = ip (Q (B2 (Q u))) v := by
  rw [B2_eq, B2_eq]
  rw [ip_S_symm, ip_L_adj hu.S hv.S.L.T.L.T.L.T]
  rw [ip_T_symm, ip_L_adj hu.S.Q.L.Q.T hv.S.L.T.L.T]
  rw [ip_T_symm, ip_L_adj hu.S.Q.L.Q.T.Q.L.Q.T hv.S.L.T]
  rw [ip_T_symm, ip_L_adj hu.S.Q.L.Q.T.Q.L.Q.T.Q.L.Q.T hv.S]
  rw [ip_S_symm]
  simp only [neg_neg, Q_T, Q_S, Q_Q]

private lemma nsq_Q (v : ℤ × ℤ → ℝ) : nsq (Q v) = nsq v := by
  unfold nsq Q
  congr 1; ext p
  split_ifs <;> ring

private lemma nrm_Q (v : ℤ × ℤ → ℝ) : nrm (Q v) = nrm v := by
  unfold nrm; rw [nsq_Q]

private lemma nrm_T_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : nrm (T v) ≤ nrm v := by
  have h : T v = fun p => (1 / wgt p) * v p := by ext p; simp [T, div_eq_mul_inv, mul_comm]
  rw [h]
  simpa using nrm_diag_le zero_le_one (fun p => 1 / wgt p) hv fun p _ => by
    rw [abs_of_pos (div_pos one_pos (wgt_pos p))]
    exact (div_le_one (wgt_pos p)).mpr (wgt_ge_one p)

private lemma nrm_S_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : nrm (S v) ≤ nrm v := by
  have h : S v = fun p => (1 / Real.sqrt (wgt p)) * v p := by
    ext p; simp [S, div_eq_mul_inv, mul_comm]
  rw [h]
  simpa using nrm_diag_le zero_le_one (fun p => 1 / Real.sqrt (wgt p)) hv fun p _ => by
    have hs : 1 ≤ Real.sqrt (wgt p) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (wgt_ge_one p)
    have hsp : 0 < Real.sqrt (wgt p) := by linarith
    rw [abs_of_pos (div_pos one_pos hsp)]
    exact (div_le_one hsp).mpr hs

private lemma beta_eq_nrm (k : ℕ) :
    OMA.S_mo_374425.beta k = nrm (S (B^[k] d0)) := by
  unfold OMA.S_mo_374425.beta OMA.S_mo_374425.l2norm nrm nsq
  rw [show (fun u => OMA.S_mo_374425.reg (OMA.S_mo_374425.lapAdj (OMA.S_mo_374425.reg
    (OMA.S_mo_374425.lap u)))) = stepC from rfl]
  rw [iter_stepC_eq]
  congr 1; congr 1; ext n
  simp only [gauge, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma beta_succ_le (k : ℕ) :
    OMA.S_mo_374425.beta (k + 1) ≤ 8 * OMA.S_mo_374425.beta k := by
  rw [beta_eq_nrm, beta_eq_nrm, Function.iterate_succ_apply']
  set v := B^[k] d0
  have hv : FinSupp v := ⟨2 * k, suppIn_iter_B k⟩
  have hSB : S (B v) = fun n => -(T (L (T (L (S v)))) n) := by
    have hB : B v = fun n => -(S (L (T (L (S v)))) n) := rfl
    rw [hB, S_neg, S_S]
  rw [hSB]
  have hneg : nrm (fun n => -(T (L (T (L (S v)))) n)) = nrm (T (L (T (L (S v))))) := by
    unfold nrm nsq; congr 1; congr 1; ext p; ring
  rw [hneg]
  calc
    nrm (T (L (T (L (S v))))) ≤ nrm (L (T (L (S v)))) := nrm_T_le hv.S.L.T.L
    _ ≤ Real.sqrt 8 * nrm (T (L (S v))) := nrm_L_le hv.S.L.T
    _ ≤ Real.sqrt 8 * nrm (L (S v)) :=
        mul_le_mul_of_nonneg_left (nrm_T_le hv.S.L) (Real.sqrt_nonneg 8)
    _ ≤ Real.sqrt 8 * (Real.sqrt 8 * nrm (S v)) :=
        mul_le_mul_of_nonneg_left (nrm_L_le hv.S) (Real.sqrt_nonneg 8)
    _ = 8 * nrm (S v) := by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]

private lemma abs_origin_le_beta (k : ℕ) :
    |(B^[k] d0) (0, 0)| ≤ OMA.S_mo_374425.beta k := by
  rw [beta_eq_nrm]
  have hv : FinSupp (S (B^[k] d0)) := ⟨2 * k, (suppIn_iter_B k).S⟩
  have h := abs_le_nrm hv (0, 0)
  simpa [S, wgt_zero] using h

/-! ### 3. `D₄` symmetry invariance and tail bound (`x² + y² ≥ 25`) -/

private def IsSym (v : ℤ × ℤ → ℝ) : Prop :=
  (∀ x y, ¬ Even (x + y) → v (x, y) = 0) ∧
  (∀ x y, v (-y, x) = v (x, y)) ∧
  (∀ x y, v (-x, y) = (if Even y then 1 else -1) * v (x, y)) ∧
  (∀ x y, v (x, -y) = (if Even y then 1 else -1) * v (x, y))

private def IsAnti (v : ℤ × ℤ → ℝ) : Prop :=
  (∀ x y, ¬ Even (x + y) → v (x, y) = 0) ∧
  (∀ x y, v (-y, x) = -v (x, y)) ∧
  (∀ x y, v (-x, y) = (if Even y then 1 else -1) * v (x, y)) ∧
  (∀ x y, v (x, -y) = (if Even y then 1 else -1) * v (x, y))

private lemma isSym_d0 : IsSym d0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hodd
    unfold d0
    rw [if_neg]
    intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hodd (by decide)
  · intro x y; unfold d0
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (-y, x) ≠ (0, 0) := fun h1 => h (by rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩; ext <;> omega)
      simp [h, h']
  · intro x y; unfold d0
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (-x, y) ≠ (0, 0) := fun h1 => h (by rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩; ext <;> omega)
      simp [h, h']
  · intro x y; unfold d0
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (x, -y) ≠ (0, 0) := fun h1 => h (by rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩; ext <;> omega)
      simp [h, h']

private lemma parity_shift_even {v : ℤ × ℤ → ℝ} (hv : ∀ x y, ¬ Even (x + y) → v (x, y) = 0) :
    ∀ x y, Even (x + y) → L v (x, y) = 0 := by
  intro x y hev
  have h1 : ¬ Even (x + 1 + y) := by
    rw [show x + 1 + y = (x + y) + 1 by ring, even_add_one_iff]; exact not_not.mpr hev
  have h2 : ¬ Even (x - 1 + y) := by
    rw [show x - 1 + y = (x + y) - 1 by ring, even_sub_one_iff]; exact not_not.mpr hev
  have h3 : ¬ Even (x + (y + 1)) := by
    rw [show x + (y + 1) = (x + y) + 1 by ring, even_add_one_iff]; exact not_not.mpr hev
  have h4 : ¬ Even (x + (y - 1)) := by
    rw [show x + (y - 1) = (x + y) - 1 by ring, even_sub_one_iff]; exact not_not.mpr hev
  simp [L, Bx, By, hv _ _ h1, hv _ _ h2, hv _ _ h3, hv _ _ h4]

private lemma parity_shift_odd {v : ℤ × ℤ → ℝ} (hv : ∀ x y, Even (x + y) → v (x, y) = 0) :
    ∀ x y, ¬ Even (x + y) → L v (x, y) = 0 := by
  intro x y hodd
  have h1 : Even (x + 1 + y) := by
    rw [show x + 1 + y = (x + y) + 1 by ring, even_add_one_iff]; exact hodd
  have h2 : Even (x - 1 + y) := by
    rw [show x - 1 + y = (x + y) - 1 by ring, even_sub_one_iff]; exact hodd
  have h3 : Even (x + (y + 1)) := by
    rw [show x + (y + 1) = (x + y) + 1 by ring, even_add_one_iff]; exact hodd
  have h4 : Even (x + (y - 1)) := by
    rw [show x + (y - 1) = (x + y) - 1 by ring, even_sub_one_iff]; exact hodd
  simp [L, Bx, By, hv _ _ h1, hv _ _ h2, hv _ _ h3, hv _ _ h4]

private lemma L_K {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hv : ∀ x y, v (-x, y) = c * (if Even y then 1 else -1) * v (x, y)) :
    ∀ x y, L v (-x, y) = (-c) * (if Even y then 1 else -1) * L v (x, y) := by
  intro x y
  unfold L Bx By
  have h1 : v (-x + 1, y) = c * (if Even y then 1 else -1) * v (x - 1, y) := by
    have := hv (x - 1) y; rwa [show -(x - 1) = -x + 1 by ring] at this
  have h2 : v (-x - 1, y) = c * (if Even y then 1 else -1) * v (x + 1, y) := by
    have := hv (x + 1) y; rwa [show -(x + 1) = -x - 1 by ring] at this
  have h3 := hv x (y + 1)
  have h4 := hv x (y - 1)
  rw [h1, h2, h3, h4]
  simp only [even_add_one_iff, even_sub_one_iff]
  split_ifs <;> ring

private lemma L_J {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hv : ∀ x y, v (x, -y) = c * (if Even y then 1 else -1) * v (x, y)) :
    ∀ x y, L v (x, -y) = c * (if Even y then 1 else -1) * L v (x, y) := by
  intro x y
  unfold L Bx By
  have h1 := hv (x + 1) y
  have h2 := hv (x - 1) y
  have h3 : v (x, -y + 1) = c * (if Even (y - 1) then 1 else -1) * v (x, y - 1) := by
    have := hv x (y - 1); rwa [show -(y - 1) = -y + 1 by ring] at this
  have h4 : v (x, -y - 1) = c * (if Even (y + 1) then 1 else -1) * v (x, y + 1) := by
    have := hv x (y + 1); rwa [show -(y + 1) = -y - 1 by ring] at this
  rw [h1, h2, h3, h4]
  simp only [even_neg, even_add_one_iff, even_sub_one_iff]
  split_ifs <;> ring

private lemma L_R_even {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hpar : ∀ x y, ¬ Even (x + y) → v (x, y) = 0)
    (hrot : ∀ x y, v (-y, x) = c * v (x, y)) :
    ∀ x y, L v (-y, x) = c * (if Even x then -1 else 1) * L v (x, y) := by
  intro x y
  by_cases hev : Even (x + y)
  · have h0 := parity_shift_even hpar x y hev
    have h0' := parity_shift_even hpar (-y) x (by
      rw [Int.even_add] at hev ⊢; rw [even_neg]; tauto)
    rw [h0, h0', mul_zero]
  · have hxy : Even x ↔ ¬ Even y := by
      rw [Int.even_add] at hev
      tauto
    unfold L Bx By
    have h1 : v (-y + 1, x) = c * v (x, y - 1) := by
      have := hrot x (y - 1); rwa [show -(y - 1) = -y + 1 by ring] at this
    have h2 : v (-y - 1, x) = c * v (x, y + 1) := by
      have := hrot x (y + 1); rwa [show -(y + 1) = -y - 1 by ring] at this
    have h3 : v (-y, x + 1) = c * v (x + 1, y) := hrot (x + 1) y
    have h4 : v (-y, x - 1) = c * v (x - 1, y) := hrot (x - 1) y
    rw [h1, h2, h3, h4]
    by_cases hx : Even x
    · have hy : ¬ Even y := hxy.mp hx
      simp only [hx, hy, ↓reduceIte]; ring
    · have hy : Even y := not_not.mp (mt hxy.mpr hx)
      simp only [hx, hy, ↓reduceIte]; ring

private lemma L_R_odd {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hpar : ∀ x y, Even (x + y) → v (x, y) = 0)
    (hrot : ∀ x y, v (-y, x) = c * (if Even x then -1 else 1) * v (x, y)) :
    ∀ x y, L v (-y, x) = (-c) * L v (x, y) := by
  intro x y
  by_cases hodd : ¬ Even (x + y)
  · have h0 := parity_shift_odd hpar x y hodd
    have h0' := parity_shift_odd hpar (-y) x (by
      rw [Int.even_add] at hodd ⊢; rw [even_neg]; tauto)
    rw [h0, h0', mul_zero]
  · have hev : Even (x + y) := not_not.mp hodd
    have hxy : Even x ↔ Even y := by
      rw [Int.even_add] at hev; exact hev
    unfold L Bx By
    have h1 : v (-y + 1, x) = c * (if Even x then -1 else 1) * v (x, y - 1) := by
      have := hrot x (y - 1); rwa [show -(y - 1) = -y + 1 by ring] at this
    have h2 : v (-y - 1, x) = c * (if Even x then -1 else 1) * v (x, y + 1) := by
      have := hrot x (y + 1); rwa [show -(y + 1) = -y - 1 by ring] at this
    have h3 : v (-y, x + 1) = c * (if Even (x + 1) then -1 else 1) * v (x + 1, y) :=
      hrot (x + 1) y
    have h4 : v (-y, x - 1) = c * (if Even (x - 1) then -1 else 1) * v (x - 1, y) :=
      hrot (x - 1) y
    rw [h1, h2, h3, h4]
    simp only [even_add_one_iff, even_sub_one_iff]
    by_cases hx : Even x
    · have hy : Even y := hxy.mp hx
      simp only [hx, hy, not_true_eq_false, ↓reduceIte]; ring
    · have hy : ¬ Even y := mt hxy.mpr hx
      simp only [hx, hy, not_false_eq_true, ↓reduceIte]; ring

private lemma B_sym_anti_aux {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hpar : ∀ x y, ¬ Even (x + y) → v (x, y) = 0)
    (hrot : ∀ x y, v (-y, x) = c * v (x, y))
    (hK : ∀ x y, v (-x, y) = (if Even y then 1 else -1) * v (x, y))
    (hJ : ∀ x y, v (x, -y) = (if Even y then 1 else -1) * v (x, y)) :
    (∀ x y, ¬ Even (x + y) → B v (x, y) = 0) ∧
    (∀ x y, B v (-y, x) = (-c) * B v (x, y)) ∧
    (∀ x y, B v (-x, y) = (if Even y then 1 else -1) * B v (x, y)) ∧
    (∀ x y, B v (x, -y) = (if Even y then 1 else -1) * B v (x, y)) := by
  have hSv_par : ∀ x y, ¬ Even (x + y) → S v (x, y) = 0 := fun x y h => by simp [S, hpar x y h]
  have hSv_rot : ∀ x y, S v (-y, x) = c * S v (x, y) := fun x y => by
    simp only [S, wgt_rot, hrot x y, mul_div_assoc]
  have hSv_K : ∀ x y, S v (-x, y) = 1 * (if Even y then 1 else -1) * S v (x, y) := fun x y => by
    simp only [S, wgt_neg_x, hK x y, one_mul, mul_div_assoc]
  have hSv_J : ∀ x y, S v (x, -y) = 1 * (if Even y then 1 else -1) * S v (x, y) := fun x y => by
    simp only [S, wgt_neg_y, hJ x y, one_mul, mul_div_assoc]
  have h1_par := parity_shift_even hSv_par
  have h1_rot := L_R_even hSv_par hSv_rot
  have h1_K := L_K hSv_K
  have h1_J := L_J hSv_J
  have hT_par : ∀ x y, Even (x + y) → T (L (S v)) (x, y) = 0 := fun x y h => by
    simp [T, h1_par x y h]
  have hT_rot : ∀ x y, T (L (S v)) (-y, x) = c * (if Even x then -1 else 1) * T (L (S v)) (x, y) :=
    fun x y => by simp only [T, wgt_rot, h1_rot x y, mul_div_assoc]
  have hT_K : ∀ x y, T (L (S v)) (-x, y) = (-1) * (if Even y then 1 else -1) * T (L (S v)) (x, y) :=
    fun x y => by simp only [T, wgt_neg_x, h1_K x y, mul_div_assoc]
  have hT_J : ∀ x y, T (L (S v)) (x, -y) = 1 * (if Even y then 1 else -1) * T (L (S v)) (x, y) :=
    fun x y => by simp only [T, wgt_neg_y, h1_J x y, mul_div_assoc]
  have h2_par := parity_shift_odd hT_par
  have h2_rot := L_R_odd hT_par hT_rot
  have h2_K := L_K hT_K
  have h2_J := L_J hT_J
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h; simp [B, S, h2_par x y h]
  · intro x y; simp only [B, S, wgt_rot, h2_rot x y]; ring
  · intro x y; simp only [B, S, wgt_neg_x, h2_K x y]; ring
  · intro x y; simp only [B, S, wgt_neg_y, h2_J x y]; ring

private lemma IsSym.B {v : ℤ × ℤ → ℝ} (hv : IsSym v) : IsAnti (MO374425.B v) := by
  have h := B_sym_anti_aux (c := 1) hv.1 (fun x y => by rw [one_mul]; exact hv.2.1 x y) hv.2.2.1 hv.2.2.2
  exact ⟨h.1, fun x y => by simpa using h.2.1 x y, h.2.2.1, h.2.2.2⟩

private lemma IsAnti.B {v : ℤ × ℤ → ℝ} (hv : IsAnti v) : IsSym (MO374425.B v) := by
  have h := B_sym_anti_aux (c := -1) hv.1 (fun x y => by rw [neg_one_mul]; exact hv.2.1 x y) hv.2.2.1 hv.2.2.2
  exact ⟨h.1, fun x y => by simpa using h.2.1 x y, h.2.2.1, h.2.2.2⟩

private lemma IsSym.B2 {v : ℤ × ℤ → ℝ} (hv : IsSym v) : IsSym (B2 v) :=
  hv.B.B

private lemma isSym_iter_B2 (m : ℕ) : IsSym (B2^[m] d0) := by
  induction m with
  | zero => exact isSym_d0
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.B2

private lemma rad_shift_x (x y dx : ℤ) (hdx : dx = 1 ∨ dx = -1) :
    Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤
      Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1 := by
  have h0 : 0 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by positivity
  have h1 : 0 ≤ ((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2 := by positivity
  have hdx2 : (dx : ℝ) ^ 2 = 1 := by rcases hdx with rfl | rfl <;> norm_num
  have habs : -((x + dx : ℤ) : ℝ) * (dx : ℝ) ≤ Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
    have hsq : (-((x + dx : ℤ) : ℝ) * (dx : ℝ)) ^ 2 ≤ ((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
      rw [mul_pow, neg_sq, hdx2, mul_one]; nlinarith [sq_nonneg (y : ℝ)]
    nlinarith [Real.sq_sqrt h1, Real.sqrt_nonneg (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2)]
  have hsq : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤
      (Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) ^ 2 := by
    have hx : (x : ℝ) = ((x + dx : ℤ) : ℝ) - (dx : ℝ) := by push_cast; ring
    rw [hx]
    nlinarith [Real.sq_sqrt h1, hdx2, habs]
  have hr : 0 ≤ Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1 := by
    linarith [Real.sqrt_nonneg (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2)]
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg ((x : ℝ) ^ 2 + (y : ℝ) ^ 2), hr, hsq]

private lemma rad_shift_y (x y dy : ℤ) (hdy : dy = 1 ∨ dy = -1) :
    Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤
      Real.sqrt ((x : ℝ) ^ 2 + ((y + dy : ℤ) : ℝ) ^ 2) + 1 := by
  have h := rad_shift_x y x dy hdy
  simpa [add_comm] using h

private lemma L_vanish_rad {R : ℝ} {v : ℤ × ℤ → ℝ}
    (hv : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R → v p = 0) :
    ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R - 1 → L v p = 0 := by
  intro ⟨x, y⟩ hp
  have h1 : v (x + 1, y) = 0 := by
    apply hv; have := rad_shift_x (x + 1) y (-1) (Or.inr rfl)
    simp only [show x + 1 + -1 = x by ring] at this; linarith
  have h2 : v (x - 1, y) = 0 := by
    apply hv; have := rad_shift_x (x - 1) y 1 (Or.inl rfl)
    simp only [show x - 1 + 1 = x by ring] at this; linarith
  have h3 : v (x, y + 1) = 0 := by
    apply hv; have := rad_shift_y x (y + 1) (-1) (Or.inr rfl)
    simp only [show y + 1 + -1 = y by ring] at this; linarith
  have h4 : v (x, y - 1) = 0 := by
    apply hv; have := rad_shift_y x (y - 1) 1 (Or.inl rfl)
    simp only [show y - 1 + 1 = y by ring] at this; linarith
  simp [L, Bx, By, h1, h2, h3, h4]

private lemma nrm_S_rad {R : ℝ} (hR : 0 ≤ R) {v : ℤ × ℤ → ℝ} (hv : FinSupp v)
    (hrad : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R → v p = 0) :
    nrm (S v) ≤ (1 / Real.sqrt (R + 1)) * nrm v := by
  have h : S v = fun p => (1 / Real.sqrt (wgt p)) * v p := by
    ext p; simp [S, div_eq_mul_inv, mul_comm]
  rw [h]
  refine nrm_diag_le (by positivity) _ hv fun p hp => ?_
  have hrp : R ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    by_contra hlt; exact hp (hrad p (lt_of_not_ge hlt))
  have hw : R + 1 ≤ wgt p := by unfold wgt; linarith
  have hs : Real.sqrt (R + 1) ≤ Real.sqrt (wgt p) := Real.sqrt_le_sqrt hw
  have hpos : 0 < Real.sqrt (R + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [abs_of_pos (div_pos one_pos (lt_of_lt_of_le hpos hs))]
  exact one_div_le_one_div_of_le hpos hs

private lemma nrm_T_rad {R : ℝ} (hR : 0 ≤ R) {v : ℤ × ℤ → ℝ} (hv : FinSupp v)
    (hrad : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R → v p = 0) :
    nrm (T v) ≤ (1 / (R + 1)) * nrm v := by
  have h : T v = fun p => (1 / wgt p) * v p := by
    ext p; simp [T, div_eq_mul_inv, mul_comm]
  rw [h]
  refine nrm_diag_le (by positivity) _ hv fun p hp => ?_
  have hrp : R ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    by_contra hlt; exact hp (hrad p (lt_of_not_ge hlt))
  have hw : R + 1 ≤ wgt p := by unfold wgt; linarith
  have hpos : (0 : ℝ) < R + 1 := by linarith
  rw [abs_of_pos (div_pos one_pos (lt_of_lt_of_le hpos hw))]
  exact one_div_le_one_div_of_le hpos hw

private lemma nrm_B2_tail {v : ℤ × ℤ → ℝ} (hv : FinSupp v)
    (htail : ∀ p : ℤ × ℤ, p.1 ^ 2 + p.2 ^ 2 < 25 → v p = 0) :
    nrm (B2 v) ≤ (31 / 100 : ℝ) * nrm v := by
  have hrad5 : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 5 → v p = 0 := by
    intro p hp
    apply htail p
    have hsq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 < 25 := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2),
        Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)]
    exact_mod_cast hsq
  have h0 : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 5 → S v p = 0 :=
    fun p hp => by simp [S, hrad5 p hp]
  have h1 := L_vanish_rad h0
  have h1' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 4 → T (L (S v)) p = 0 :=
    fun p hp => by simp [T, h1 p (by linarith)]
  have h2 := L_vanish_rad h1'
  have h2' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 3 → T (L (T (L (S v)))) p = 0 :=
    fun p hp => by simp [T, h2 p (by linarith)]
  have h3 := L_vanish_rad h2'
  have h3' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 2 →
      T (L (T (L (T (L (S v)))))) p = 0 :=
    fun p hp => by simp [T, h3 p (by linarith)]
  have h4 := L_vanish_rad h3'
  have h4' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 1 →
      L (T (L (T (L (T (L (S v))))))) p = 0 :=
    fun p hp => h4 p (by linarith)
  have hb1 : nrm (S v) ≤ (1 / Real.sqrt 6) * nrm v := by
    simpa [show (5 : ℝ) + 1 = 6 by norm_num] using nrm_S_rad (by norm_num : (0 : ℝ) ≤ 5) hv hrad5
  have hb2 : nrm (L (S v)) ≤ Real.sqrt 8 * nrm (S v) := nrm_L_le hv.S
  have hb3 : nrm (T (L (S v))) ≤ (1 / 5) * nrm (L (S v)) := by
    simpa [show (4 : ℝ) + 1 = 5 by norm_num] using
      nrm_T_rad (by norm_num : (0 : ℝ) ≤ 4) hv.S.L (fun p hp => h1 p (by linarith))
  have hb4 : nrm (L (T (L (S v)))) ≤ Real.sqrt 8 * nrm (T (L (S v))) := nrm_L_le hv.S.L.T
  have hb5 : nrm (T (L (T (L (S v))))) ≤ (1 / 4) * nrm (L (T (L (S v)))) := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
      nrm_T_rad (by norm_num : (0 : ℝ) ≤ 3) hv.S.L.T.L (fun p hp => h2 p (by linarith))
  have hb6 : nrm (L (T (L (T (L (S v)))))) ≤ Real.sqrt 8 * nrm (T (L (T (L (S v))))) :=
    nrm_L_le hv.S.L.T.L.T
  have hb7 : nrm (T (L (T (L (T (L (S v))))))) ≤ (1 / 3) * nrm (L (T (L (T (L (S v)))))) := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
      nrm_T_rad (by norm_num : (0 : ℝ) ≤ 2) hv.S.L.T.L.T.L (fun p hp => h3 p (by linarith))
  have hb8 : nrm (L (T (L (T (L (T (L (S v)))))))) ≤
      Real.sqrt 8 * nrm (T (L (T (L (T (L (S v))))))) :=
    nrm_L_le hv.S.L.T.L.T.L.T
  have hb9 : nrm (S (L (T (L (T (L (T (L (S v))))))))) ≤
      (1 / Real.sqrt 2) * nrm (L (T (L (T (L (T (L (S v)))))))) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      nrm_S_rad (by norm_num : (0 : ℝ) ≤ 1) hv.S.L.T.L.T.L.T.L h4'
  have hconst : (1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) *
      Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6) ≤ 31 / 100 := by
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have hprod : (1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) *
        Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6) =
        64 / (60 * (Real.sqrt 2 * Real.sqrt 6)) := by
      have : Real.sqrt 8 * Real.sqrt 8 * (Real.sqrt 8 * Real.sqrt 8) = 64 := by
        rw [h8]; norm_num
      field_simp
      linarith
    rw [hprod]
    have hpos : 0 < 60 * (Real.sqrt 2 * Real.sqrt 6) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 100)]
    have hsq : (64 * 100 : ℝ) ^ 2 ≤ (31 * (60 * (Real.sqrt 2 * Real.sqrt 6))) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      calc
        (64 * 100 : ℝ) ^ 2 = 40960000 := by norm_num
        _ ≤ 41515200 := by norm_num
        _ = 31 ^ 2 * 60 ^ 2 * 2 * 6 := by norm_num
        _ = 31 ^ 2 * 60 ^ 2 * (Real.sqrt 2) ^ 2 * (Real.sqrt 6) ^ 2 := by rw [h2, h6]
        _ = (31 * (60 * (Real.sqrt 2 * Real.sqrt 6))) ^ 2 := by ring
    nlinarith [hpos, hsq]
  rw [B2_eq]
  have hchain : nrm (S (L (T (L (T (L (T (L (S v))))))))) ≤
      ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) *
        Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6)) * nrm v := by
    calc nrm (S (L (T (L (T (L (T (L (S v)))))))))
        ≤ (1 / Real.sqrt 2) * nrm (L (T (L (T (L (T (L (S v)))))))) := hb9
      _ ≤ (1 / Real.sqrt 2) * (Real.sqrt 8 * nrm (T (L (T (L (T (L (S v)))))))) :=
          mul_le_mul_of_nonneg_left hb8 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8) * nrm (T (L (T (L (T (L (S v))))))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8) * ((1 / 3) * nrm (L (T (L (T (L (S v))))))) :=
          mul_le_mul_of_nonneg_left hb7 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3)) * nrm (L (T (L (T (L (S v)))))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3)) * (Real.sqrt 8 * nrm (T (L (T (L (S v)))))) :=
          mul_le_mul_of_nonneg_left hb6 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8) * nrm (T (L (T (L (S v))))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8) * ((1 / 4) * nrm (L (T (L (S v))))) :=
          mul_le_mul_of_nonneg_left hb5 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4)) * nrm (L (T (L (S v)))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4)) * (Real.sqrt 8 * nrm (T (L (S v)))) :=
          mul_le_mul_of_nonneg_left hb4 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8) * nrm (T (L (S v))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8) * ((1 / 5) * nrm (L (S v))) :=
          mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5)) * nrm (L (S v)) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5)) * (Real.sqrt 8 * nrm (S v)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5) * Real.sqrt 8) * nrm (S v) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5) * Real.sqrt 8) * ((1 / Real.sqrt 6) * nrm v) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6)) * nrm v := by ring
  exact le_trans hchain (mul_le_mul_of_nonneg_right hconst (nrm_nonneg v))

/-! ### 4. Integer tables (`D = 4096`) and telescoping error bound on `x² + y² < 25` -/

private def sTbl (d : ℕ) : ℤ :=
  match d with
  | 0 => 4096 | 1 => 2896 | 2 => 2636 | 3 => 2478 | 4 => 2365 | 5 => 2277 | 6 => 2205
  | 7 => 2145 | 8 => 2093 | 9 => 2048 | 10 => 2008 | 11 => 1971 | 12 => 1939 | 13 => 1909
  | 14 => 1881 | 15 => 1856 | 16 => 1832 | 17 => 1810 | 18 => 1789 | 19 => 1769 | 20 => 1751
  | 21 => 1734 | 22 => 1717 | 23 => 1701 | 24 => 1686 | 25 => 1672 | 26 => 1659 | 27 => 1646
  | 28 => 1633 | 29 => 1621 | 30 => 1609 | 31 => 1598 | 32 => 1588 | 33 => 1577 | 34 => 1567
  | 35 => 1558 | 36 => 1548 | 37 => 1539 | 38 => 1530 | 39 => 1522 | 40 => 1513 | 41 => 1505
  | 42 => 1498 | 43 => 1490 | 44 => 1483 | 45 => 1475 | 46 => 1468 | 47 => 1461 | 48 => 1455
  | 49 => 1448 | 50 => 1442 | 51 => 1436 | 52 => 1429 | 53 => 1423 | 54 => 1418 | 55 => 1412
  | 56 => 1406 | 57 => 1401 | 58 => 1395 | 59 => 1390 | 60 => 1385 | 61 => 1380 | 62 => 1375
  | 63 => 1370 | 64 => 1365 | 65 => 1361 | 66 => 1356 | 67 => 1351 | 68 => 1347
  | _ => 0

private def tTbl (d : ℕ) : ℤ :=
  match d with
  | 0 => 4096 | 1 => 2048 | 2 => 1697 | 3 => 1499 | 4 => 1365 | 5 => 1266 | 6 => 1187
  | 7 => 1123 | 8 => 1070 | 9 => 1024 | 10 => 984 | 11 => 949 | 12 => 918 | 13 => 889
  | 14 => 864 | 15 => 841 | 16 => 819 | 17 => 800 | 18 => 781 | 19 => 764 | 20 => 749
  | 21 => 734 | 22 => 720 | 23 => 707 | 24 => 694 | 25 => 683 | 26 => 672 | 27 => 661
  | 28 => 651 | 29 => 641 | 30 => 632 | 31 => 624 | 32 => 615 | 33 => 607 | 34 => 600
  | 35 => 592 | 36 => 585 | 37 => 578 | 38 => 572 | 39 => 565 | 40 => 559 | 41 => 553
  | 42 => 548 | 43 => 542 | 44 => 537 | 45 => 531 | 46 => 526 | 47 => 521 | 48 => 517
  | 49 => 512 | 50 => 507 | 51 => 503 | 52 => 499 | 53 => 495 | 54 => 491 | 55 => 487
  | 56 => 483 | 57 => 479 | 58 => 475 | 59 => 472 | 60 => 468 | 61 => 465 | 62 => 462
  | 63 => 458 | 64 => 455 | 65 => 452 | 66 => 449 | 67 => 446 | 68 => 443
  | _ => 0

private lemma tTbl_cert :
    ∀ d : Fin 69, d.1 ≠ 0 →
      0 < 2 * tTbl d.1 - 1 ∧ 2 * tTbl d.1 + 1 < 8192 ∧
      (2 * tTbl d.1 - 1) ^ 2 * (d.1 : ℤ) ≤ (8192 - (2 * tTbl d.1 - 1)) ^ 2 ∧
      (8192 - (2 * tTbl d.1 + 1)) ^ 2 ≤ (2 * tTbl d.1 + 1) ^ 2 * (d.1 : ℤ) := by
  decide

private lemma sTbl_cert :
    ∀ d : Fin 69, d.1 ≠ 0 →
      0 < 2 * sTbl d.1 - 1 ∧ 2 * sTbl d.1 + 1 < 8192 ∧
      (2 * sTbl d.1 - 1) ^ 4 * (d.1 : ℤ) ≤ (8192 ^ 2 - (2 * sTbl d.1 - 1) ^ 2) ^ 2 ∧
      (8192 ^ 2 - (2 * sTbl d.1 + 1) ^ 2) ^ 2 ≤ (2 * sTbl d.1 + 1) ^ 4 * (d.1 : ℤ) := by
  decide

private lemma sTbl_bounds : ∀ d : Fin 69, 0 ≤ sTbl d.1 ∧ sTbl d.1 ≤ 4096 := by
  decide

private lemma tTbl_bounds : ∀ d : Fin 69, 0 ≤ tTbl d.1 ∧ tTbl d.1 ≤ 4096 := by
  decide

private def sInt (p : ℤ × ℤ) : ℤ :=
  sTbl (p.1 * p.1 + p.2 * p.2).toNat

private def tInt (p : ℤ × ℤ) : ℤ :=
  tTbl (p.1 * p.1 + p.2 * p.2).toNat

private lemma tInt_approx (p : ℤ × ℤ) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 68) :
    |1 / wgt p - (tInt p : ℝ) / 4096| ≤ 1 / 8192 := by
  set d : ℕ := (p.1 * p.1 + p.2 * p.2).toNat
  have hd_cast : (d : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    have hr : (d : ℝ) = ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hr
    linarith
  have hd_lt : d < 69 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    rw [sq, sq] at hp
    omega
  have hw : wgt p = Real.sqrt (d : ℝ) + 1 := by unfold wgt; rw [hd_cast]
  change |1 / wgt p - (tTbl d : ℝ) / 4096| ≤ 1 / 8192
  rw [hw]
  by_cases hd0 : d = 0
  · rw [hd0]; simp [tTbl]
  · obtain ⟨h1, h2, h3, h4⟩ := tTbl_cert ⟨d, hd_lt⟩ hd0
    have h1r : (0 : ℝ) < 2 * (tTbl d : ℝ) - 1 := by exact_mod_cast h1
    have h2r : 2 * (tTbl d : ℝ) + 1 < 8192 := by exact_mod_cast h2
    have h3r : (2 * (tTbl d : ℝ) - 1) ^ 2 * (d : ℝ) ≤ (8192 - (2 * (tTbl d : ℝ) - 1)) ^ 2 := by
      exact_mod_cast h3
    have h4r : (8192 - (2 * (tTbl d : ℝ) + 1)) ^ 2 ≤ (2 * (tTbl d : ℝ) + 1) ^ 2 * (d : ℝ) := by
      exact_mod_cast h4
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have hlo_mul : (2 * (tTbl d : ℝ) - 1) * (Real.sqrt (d : ℝ) + 1) ≤ 8192 := by
      have hsq1 : ((2 * (tTbl d : ℝ) - 1) * Real.sqrt (d : ℝ)) ^ 2 ≤
          (8192 - (2 * (tTbl d : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, hsq]; exact h3r
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq1 (by linarith))).2
      have hdist : (2 * (tTbl d : ℝ) - 1) * (Real.sqrt (d : ℝ) + 1) =
          (2 * (tTbl d : ℝ) - 1) * Real.sqrt (d : ℝ) + (2 * (tTbl d : ℝ) - 1) := by ring
      linarith
    have hhi_mul : 8192 ≤ (2 * (tTbl d : ℝ) + 1) * (Real.sqrt (d : ℝ) + 1) := by
      have hsq2 : (8192 - (2 * (tTbl d : ℝ) + 1)) ^ 2 ≤
          ((2 * (tTbl d : ℝ) + 1) * Real.sqrt (d : ℝ)) ^ 2 := by
        rw [mul_pow, hsq]; exact h4r
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq2 (mul_nonneg (by linarith) hs0))).2
      have hdist : (2 * (tTbl d : ℝ) + 1) * (Real.sqrt (d : ℝ) + 1) =
          (2 * (tTbl d : ℝ) + 1) * Real.sqrt (d : ℝ) + (2 * (tTbl d : ℝ) + 1) := by ring
      linarith
    have hwp : 0 < Real.sqrt (d : ℝ) + 1 := by linarith
    have hlo : (2 * (tTbl d : ℝ) - 1) / 8192 ≤ 1 / (Real.sqrt (d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8192) hwp]; linarith
    have hhi : 1 / (Real.sqrt (d : ℝ) + 1) ≤ (2 * (tTbl d : ℝ) + 1) / 8192 := by
      rw [div_le_div_iff₀ hwp (by norm_num : (0 : ℝ) < 8192)]; linarith
    rw [abs_le]
    constructor <;> linarith

private lemma sInt_approx (p : ℤ × ℤ) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 68) :
    |1 / Real.sqrt (wgt p) - (sInt p : ℝ) / 4096| ≤ 1 / 8192 := by
  set d : ℕ := (p.1 * p.1 + p.2 * p.2).toNat
  have hd_cast : (d : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    have hr : (d : ℝ) = ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hr
    linarith
  have hd_lt : d < 69 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    rw [sq, sq] at hp
    omega
  have hw : wgt p = Real.sqrt (d : ℝ) + 1 := by unfold wgt; rw [hd_cast]
  change |1 / Real.sqrt (wgt p) - (sTbl d : ℝ) / 4096| ≤ 1 / 8192
  rw [hw]
  by_cases hd0 : d = 0
  · rw [hd0]; simp [sTbl]
  · obtain ⟨h1, h2, h3, h4⟩ := sTbl_cert ⟨d, hd_lt⟩ hd0
    have h1r : (0 : ℝ) < 2 * (sTbl d : ℝ) - 1 := by exact_mod_cast h1
    have h2r : 2 * (sTbl d : ℝ) + 1 < 8192 := by exact_mod_cast h2
    have h3r : (2 * (sTbl d : ℝ) - 1) ^ 4 * (d : ℝ) ≤
        (8192 ^ 2 - (2 * (sTbl d : ℝ) - 1) ^ 2) ^ 2 := by exact_mod_cast h3
    have h4r : (8192 ^ 2 - (2 * (sTbl d : ℝ) + 1) ^ 2) ^ 2 ≤
        (2 * (sTbl d : ℝ) + 1) ^ 4 * (d : ℝ) := by exact_mod_cast h4
    set a : ℝ := 2 * (sTbl d : ℝ) - 1
    set b : ℝ := 2 * (sTbl d : ℝ) + 1
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have hwp : 0 < Real.sqrt (d : ℝ) + 1 := by linarith
    have hrwp : 0 < Real.sqrt (Real.sqrt (d : ℝ) + 1) := Real.sqrt_pos.mpr hwp
    have hrwsq : Real.sqrt (Real.sqrt (d : ℝ) + 1) ^ 2 = Real.sqrt (d : ℝ) + 1 :=
      Real.sq_sqrt (le_of_lt hwp)
    have ha_lt : a < 8192 := by linarith
    have ha2_lt : a ^ 2 < 8192 ^ 2 := by nlinarith only [h1r, ha_lt]
    have hb_pos : 0 < b := by linarith
    have hlo_sq : a ^ 2 * (Real.sqrt (d : ℝ) + 1) ≤ 8192 ^ 2 := by
      have hq : (a ^ 2 * Real.sqrt (d : ℝ)) ^ 2 ≤ (8192 ^ 2 - a ^ 2) ^ 2 := by
        calc
          (a ^ 2 * Real.sqrt (d : ℝ)) ^ 2 = a ^ 4 * (Real.sqrt (d : ℝ) ^ 2) := by ring
          _ = a ^ 4 * (d : ℝ) := by rw [hsq]
          _ ≤ (8192 ^ 2 - a ^ 2) ^ 2 := h3r
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hq (by linarith))).2
      have hdist : a ^ 2 * (Real.sqrt (d : ℝ) + 1) = a ^ 2 * Real.sqrt (d : ℝ) + a ^ 2 := by ring
      linarith
    have hhi_sq : 8192 ^ 2 ≤ b ^ 2 * (Real.sqrt (d : ℝ) + 1) := by
      have hq : (8192 ^ 2 - b ^ 2) ^ 2 ≤ (b ^ 2 * Real.sqrt (d : ℝ)) ^ 2 := by
        calc
          (8192 ^ 2 - b ^ 2) ^ 2 ≤ b ^ 4 * (d : ℝ) := h4r
          _ = b ^ 4 * (Real.sqrt (d : ℝ) ^ 2) := by rw [hsq]
          _ = (b ^ 2 * Real.sqrt (d : ℝ)) ^ 2 := by ring
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hq (by positivity))).2
      have hdist : b ^ 2 * (Real.sqrt (d : ℝ) + 1) = b ^ 2 * Real.sqrt (d : ℝ) + b ^ 2 := by ring
      linarith
    have hlo_mul : a * Real.sqrt (Real.sqrt (d : ℝ) + 1) ≤ 8192 := by
      have hq : (a * Real.sqrt (Real.sqrt (d : ℝ) + 1)) ^ 2 ≤ 8192 ^ 2 := by
        rw [mul_pow, hrwsq]; exact hlo_sq
      exact (abs_le.mp (abs_le_of_sq_le_sq hq (by norm_num))).2
    have hhi_mul : 8192 ≤ b * Real.sqrt (Real.sqrt (d : ℝ) + 1) := by
      have hq : 8192 ^ 2 ≤ (b * Real.sqrt (Real.sqrt (d : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, hrwsq]; exact hhi_sq
      exact (abs_le.mp (abs_le_of_sq_le_sq hq (by positivity))).2
    have hlo : a / 8192 ≤ 1 / Real.sqrt (Real.sqrt (d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8192) hrwp]; linarith
    have hhi : 1 / Real.sqrt (Real.sqrt (d : ℝ) + 1) ≤ b / 8192 := by
      rw [div_le_div_iff₀ hrwp (by norm_num : (0 : ℝ) < 8192)]; linarith
    rw [abs_le]
    constructor <;> linarith

private noncomputable def SApprox (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ((sInt p : ℝ) / 4096) * v p

private noncomputable def TApprox (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ((tInt p : ℝ) / 4096) * v p

private noncomputable def B2Approx (v : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  SApprox (L (TApprox (L (TApprox (L (TApprox (L (SApprox v))))))))

private lemma SuppIn.SApprox {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn N (SApprox v) :=
  hv.mul_left _

private lemma SuppIn.TApprox {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : SuppIn N v) :
    SuppIn N (TApprox v) :=
  hv.mul_left _

private lemma FinSupp.SApprox {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (SApprox v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.SApprox⟩

private lemma FinSupp.TApprox {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (TApprox v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.TApprox⟩

private lemma FinSupp.B2Approx {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (B2Approx v) :=
  hv.SApprox.L.TApprox.L.TApprox.L.TApprox.L.SApprox

private lemma sTbl_eq_zero_of_ge : ∀ n : ℕ, 69 ≤ n → sTbl n = 0 := by
  intro n hn; unfold sTbl; split <;> omega

private lemma tTbl_eq_zero_of_ge : ∀ n : ℕ, 69 ≤ n → tTbl n = 0 := by
  intro n hn; unfold tTbl; split <;> omega

private lemma nrm_SApprox_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nrm (SApprox v) ≤ nrm v := by
  change nrm (fun p => ((sInt p : ℝ) / 4096) * v p) ≤ nrm v
  simpa using nrm_diag_le zero_le_one (fun p => (sInt p : ℝ) / 4096) hv fun p _ => by
    unfold sInt
    set d := (p.1 * p.1 + p.2 * p.2).toNat
    by_cases hd : d < 69
    · obtain ⟨h0, h1⟩ := sTbl_bounds ⟨d, hd⟩
      have h0r : (0 : ℝ) ≤ sTbl d := by exact_mod_cast h0
      have h1r : (sTbl d : ℝ) ≤ 4096 := by exact_mod_cast h1
      rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [sTbl_eq_zero_of_ge d (by omega)]; norm_num

private lemma nrm_TApprox_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nrm (TApprox v) ≤ nrm v := by
  change nrm (fun p => ((tInt p : ℝ) / 4096) * v p) ≤ nrm v
  simpa using nrm_diag_le zero_le_one (fun p => (tInt p : ℝ) / 4096) hv fun p _ => by
    unfold tInt
    set d := (p.1 * p.1 + p.2 * p.2).toNat
    by_cases hd : d < 69
    · obtain ⟨h0, h1⟩ := tTbl_bounds ⟨d, hd⟩
      have h0r : (0 : ℝ) ≤ tTbl d := by exact_mod_cast h0
      have h1r : (tTbl d : ℝ) ≤ 4096 := by exact_mod_cast h1
      rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [tTbl_eq_zero_of_ge d (by omega)]; norm_num

private lemma nrm_S_sub_SApprox {v : ℤ × ℤ → ℝ} (hv : FinSupp v)
    (hsupp : ∀ p : ℤ × ℤ, 68 < p.1 ^ 2 + p.2 ^ 2 → v p = 0) :
    nrm (fun p => S v p - SApprox v p) ≤ (1 / 8192 : ℝ) * nrm v := by
  have heq : (fun p => S v p - SApprox v p) =
      fun p => (1 / Real.sqrt (wgt p) - (sInt p : ℝ) / 4096) * v p := by
    ext p; unfold S SApprox; ring
  rw [heq]
  refine nrm_diag_le (by norm_num) _ hv fun p hp => ?_
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 68 := by
    by_contra hgt; exact hp (hsupp p (lt_of_not_ge hgt))
  exact sInt_approx p hle

private lemma nrm_T_sub_TApprox {v : ℤ × ℤ → ℝ} (hv : FinSupp v)
    (hsupp : ∀ p : ℤ × ℤ, 68 < p.1 ^ 2 + p.2 ^ 2 → v p = 0) :
    nrm (fun p => T v p - TApprox v p) ≤ (1 / 8192 : ℝ) * nrm v := by
  have heq : (fun p => T v p - TApprox v p) =
      fun p => (1 / wgt p - (tInt p : ℝ) / 4096) * v p := by
    ext p; unfold T TApprox; ring
  rw [heq]
  refine nrm_diag_le (by norm_num) _ hv fun p hp => ?_
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 68 := by
    by_contra hgt; exact hp (hsupp p (lt_of_not_ge hgt))
  exact tInt_approx p hle

private lemma core_l1_bound :
    ∀ x : ℤ, ∀ y : ℤ, x ^ 2 + y ^ 2 < 25 →
      |x| + |y| ≤ 6 ∧ |x| ≤ 4 ∧ |y| ≤ 4 := by
  intro x y h
  have hx : -4 ≤ x ∧ x ≤ 4 := by constructor <;> nlinarith
  have hy : -4 ≤ y ∧ y ≤ 4 := by constructor <;> nlinarith
  have h1 : |x| ≤ 4 := abs_le.mpr hx
  have h2 : |y| ≤ 4 := abs_le.mpr hy
  have h3 : |x| + |y| ≤ 6 := by
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]; nlinarith [sq_nonneg (x - y)]
    · rw [abs_of_nonneg hx0, abs_of_neg hy0]; nlinarith [sq_nonneg (x + y)]
    · rw [abs_of_neg hx0, abs_of_nonneg hy0]; nlinarith [sq_nonneg (x + y)]
    · rw [abs_of_neg hx0, abs_of_neg hy0]; nlinarith [sq_nonneg (x - y)]
  exact ⟨h3, h1, h2⟩

private lemma step_supp_68 {k : ℕ} (hk : k ≤ 4) {v : ℤ × ℤ → ℝ}
    (hv : ∀ p : ℤ × ℤ, 6 + (k : ℤ) < |p.1| + |p.2| ∨ 4 + (k : ℤ) < |p.1| ∨ 4 + (k : ℤ) < |p.2| →
      v p = 0) :
    ∀ p : ℤ × ℤ, 68 < p.1 ^ 2 + p.2 ^ 2 → v p = 0 := by
  intro p hp
  apply hv p
  by_contra h
  push Not at h
  obtain ⟨hsum, hx, hy⟩ := h
  have h1 : |p.1| ≤ 8 := by omega
  have h2 : |p.2| ≤ 8 := by omega
  have h3 : |p.1| + |p.2| ≤ 10 := by omega
  have hsq : p.1 ^ 2 + p.2 ^ 2 = |p.1| ^ 2 + |p.2| ^ 2 := by rw [sq_abs, sq_abs]
  have hle : |p.1| ^ 2 + |p.2| ^ 2 ≤ 68 := by
    have ha : 0 ≤ |p.1| := abs_nonneg _
    have hb : 0 ≤ |p.2| := abs_nonneg _
    have h4 : (|p.1| - 8) * (|p.1| - 2) ≤ 0 ∨ |p.1| ≤ 2 := by
      rcases le_or_gt |p.1| 2 with h' | h'
      · exact Or.inr h'
      · exact Or.inl (by nlinarith)
    have h5 : (|p.2| - 8) * (|p.2| - 2) ≤ 0 ∨ |p.2| ≤ 2 := by
      rcases le_or_gt |p.2| 2 with h' | h'
      · exact Or.inr h'
      · exact Or.inl (by nlinarith)
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> nlinarith
  linarith

private lemma L_step_l1 {k : ℕ} {v : ℤ × ℤ → ℝ}
    (hv : ∀ p : ℤ × ℤ, 6 + (k : ℤ) < |p.1| + |p.2| ∨ 4 + (k : ℤ) < |p.1| ∨ 4 + (k : ℤ) < |p.2| →
      v p = 0) :
    ∀ p : ℤ × ℤ, 6 + ((k + 1 : ℕ) : ℤ) < |p.1| + |p.2| ∨
      4 + ((k + 1 : ℕ) : ℤ) < |p.1| ∨ 4 + ((k + 1 : ℕ) : ℤ) < |p.2| → L v p = 0 := by
  intro ⟨x, y⟩ hp
  have hn : ∀ dx dy : ℤ, |dx| + |dy| = 1 → v (x + dx, y + dy) = 0 := by
    intro dx dy hd
    apply hv (x + dx, y + dy)
    have h1 : |x| ≤ |x + dx| + |dx| := by
      have := abs_add_le (x + dx) (-dx); simpa using this
    have h2 : |y| ≤ |y + dy| + |dy| := by
      have := abs_add_le (y + dy) (-dy); simpa using this
    push_cast at hp
    dsimp only
    rcases hp with h | h | h
    · left; linarith
    · right; left
      have hdx : |dx| ≤ 1 := by linarith [abs_nonneg dy]
      linarith
    · right; right
      have hdy : |dy| ≤ 1 := by linarith [abs_nonneg dx]
      linarith
  have h1 := hn 1 0 (by norm_num)
  have h2 := hn (-1) 0 (by norm_num)
  have h3 := hn 0 1 (by norm_num)
  have h4 := hn 0 (-1) (by norm_num)
  simp only [L, Bx, By]
  simp only [add_zero] at h1 h2 h3 h4
  have h2' : v (x - 1, y) = 0 := by simpa [sub_eq_add_neg] using h2
  have h4' : v (x, y - 1) = 0 := by simpa [sub_eq_add_neg] using h4
  simp [h1, h2', h3, h4']

private lemma nrm_B2_sub_B2Approx {v : ℤ × ℤ → ℝ}
    (hcore : ∀ p : ℤ × ℤ, 25 ≤ p.1 ^ 2 + p.2 ^ 2 → v p = 0) :
    nrm (fun p => B2 v p - B2Approx v p) ≤ (160 / 4096 : ℝ) * nrm v := by
  have h0_l1 : ∀ p : ℤ × ℤ, 6 + ((0 : ℕ) : ℤ) < |p.1| + |p.2| ∨
      4 + ((0 : ℕ) : ℤ) < |p.1| ∨ 4 + ((0 : ℕ) : ℤ) < |p.2| → v p = 0 := by
    intro p hp
    apply hcore p
    by_contra hlt
    have ⟨a, b, c⟩ := core_l1_bound p.1 p.2 (lt_of_not_ge hlt)
    push_cast at hp
    rcases hp with h | h | h <;> linarith
  have hv : FinSupp v := ⟨4, fun p hp => by
    apply h0_l1 p
    rw [mem_box_iff] at hp
    by_contra h; push Not at h
    have ⟨_, hx, hy⟩ := h
    rw [abs_le] at hx hy
    apply hp; push_cast at hx hy ⊢; omega⟩
  have h0_68 := step_supp_68 (by omega : 0 ≤ 4) h0_l1
  have h1_l1 := L_step_l1 (k := 0) (v := SApprox v) (fun p hp => by simp [SApprox, h0_l1 p hp])
  have h1_68 := step_supp_68 (by omega : 1 ≤ 4) h1_l1
  have h2_l1 := L_step_l1 (k := 1) (v := TApprox (L (SApprox v))) (fun p hp => by simp [TApprox, h1_l1 p hp])
  have h2_68 := step_supp_68 (by omega : 2 ≤ 4) h2_l1
  have h3_l1 := L_step_l1 (k := 2) (v := TApprox (L (TApprox (L (SApprox v)))))
    (fun p hp => by simp [TApprox, h2_l1 p hp])
  have h3_68 := step_supp_68 (by omega : 3 ≤ 4) h3_l1
  have h4_l1 := L_step_l1 (k := 3) (v := TApprox (L (TApprox (L (TApprox (L (SApprox v)))))))
    (fun p hp => by simp [TApprox, h3_l1 p hp])
  have h4_68 := step_supp_68 (by omega : 4 ≤ 4) h4_l1
  -- 5-step telescoping:
  set a0 := SApprox v
  set a1 := L a0
  set a2 := TApprox a1
  set a3 := L a2
  set a4 := TApprox a3
  set a5 := L a4
  set a6 := TApprox a5
  set a7 := L a6
  have ha0 : FinSupp a0 := hv.SApprox
  have ha1 : FinSupp a1 := ha0.L
  have ha2 : FinSupp a2 := ha1.TApprox
  have ha3 : FinSupp a3 := ha2.L
  have ha4 : FinSupp a4 := ha3.TApprox
  have ha5 : FinSupp a5 := ha4.L
  have ha6 : FinSupp a6 := ha5.TApprox
  have ha7 : FinSupp a7 := ha6.L
  have hn0 : nrm a0 ≤ nrm v := nrm_SApprox_le hv
  have hn1 : nrm a1 ≤ Real.sqrt 8 * nrm v :=
    le_trans (nrm_L_le ha0) (mul_le_mul_of_nonneg_left hn0 (Real.sqrt_nonneg 8))
  have hn2 : nrm a2 ≤ Real.sqrt 8 * nrm v := le_trans (nrm_TApprox_le ha1) hn1
  have hn3 : nrm a3 ≤ 8 * nrm v := by
    calc nrm a3 ≤ Real.sqrt 8 * nrm a2 := nrm_L_le ha2
      _ ≤ Real.sqrt 8 * (Real.sqrt 8 * nrm v) := mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg 8)
      _ = 8 * nrm v := by rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have hn4 : nrm a4 ≤ 8 * nrm v := le_trans (nrm_TApprox_le ha3) hn3
  have hn5 : nrm a5 ≤ 8 * Real.sqrt 8 * nrm v := by
    calc nrm a5 ≤ Real.sqrt 8 * nrm a4 := nrm_L_le ha4
      _ ≤ Real.sqrt 8 * (8 * nrm v) := mul_le_mul_of_nonneg_left hn4 (Real.sqrt_nonneg 8)
      _ = 8 * Real.sqrt 8 * nrm v := by ring
  have hn6 : nrm a6 ≤ 8 * Real.sqrt 8 * nrm v := le_trans (nrm_TApprox_le ha5) hn5
  have hn7 : nrm a7 ≤ 64 * nrm v := by
    calc nrm a7 ≤ Real.sqrt 8 * nrm a6 := nrm_L_le ha6
      _ ≤ Real.sqrt 8 * (8 * Real.sqrt 8 * nrm v) :=
          mul_le_mul_of_nonneg_left hn6 (Real.sqrt_nonneg 8)
      _ = 8 * (Real.sqrt 8 * Real.sqrt 8) * nrm v := by ring
      _ = 64 * nrm v := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  -- Propagate differences step by step:
  have d0 : nrm (fun p => S v p - a0 p) ≤ (1 / 8192) * nrm v :=
    nrm_S_sub_SApprox hv h0_68
  have d1 : nrm (fun p => L (S v) p - a1 p) ≤ (Real.sqrt 8 / 8192) * nrm v := by
    rw [show (fun p => L (S v) p - a1 p) = L (fun p => S v p - a0 p) by rw [L_sub]]
    calc nrm (L (fun p => S v p - a0 p)) ≤ Real.sqrt 8 * nrm (fun p => S v p - a0 p) :=
          nrm_L_le (hv.S.sub ha0)
      _ ≤ Real.sqrt 8 * ((1 / 8192) * nrm v) := mul_le_mul_of_nonneg_left d0 (Real.sqrt_nonneg 8)
      _ = (Real.sqrt 8 / 8192) * nrm v := by ring
  have d2 : nrm (fun p => T (L (S v)) p - a2 p) ≤ (2 * Real.sqrt 8 / 8192) * nrm v := by
    have hsplit : (fun p => T (L (S v)) p - a2 p) =
        fun p => T (fun q => L (S v) q - a1 q) p + (T a1 p - TApprox a1 p) := by
      ext p; simp only [T_sub]; ring
    rw [hsplit]
    have hA : nrm (T (fun q => L (S v) q - a1 q)) ≤ (Real.sqrt 8 / 8192) * nrm v :=
      le_trans (nrm_T_le (hv.S.L.sub ha1)) d1
    have hB : nrm (fun p => T a1 p - TApprox a1 p) ≤ (Real.sqrt 8 / 8192) * nrm v := by
      calc nrm (fun p => T a1 p - TApprox a1 p) ≤ (1 / 8192) * nrm a1 :=
            nrm_T_sub_TApprox ha1 h1_68
        _ ≤ (1 / 8192) * (Real.sqrt 8 * nrm v) := by linarith [hn1]
        _ = (Real.sqrt 8 / 8192) * nrm v := by ring
    have := nrm_add_le (hv.S.L.sub ha1).T (ha1.T.sub ha1.TApprox)
    linarith
  have d3 : nrm (fun p => L (T (L (S v))) p - a3 p) ≤ (16 / 8192) * nrm v := by
    rw [show (fun p => L (T (L (S v))) p - a3 p) = L (fun p => T (L (S v)) p - a2 p) by rw [L_sub]]
    calc nrm (L (fun p => T (L (S v)) p - a2 p)) ≤
          Real.sqrt 8 * nrm (fun p => T (L (S v)) p - a2 p) := nrm_L_le (hv.S.L.T.sub ha2)
      _ ≤ Real.sqrt 8 * ((2 * Real.sqrt 8 / 8192) * nrm v) :=
          mul_le_mul_of_nonneg_left d2 (Real.sqrt_nonneg 8)
      _ = 2 * (Real.sqrt 8 * Real.sqrt 8) / 8192 * nrm v := by ring
      _ = (16 / 8192) * nrm v := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have d4 : nrm (fun p => T (L (T (L (S v)))) p - a4 p) ≤ (24 / 8192) * nrm v := by
    have hsplit : (fun p => T (L (T (L (S v)))) p - a4 p) =
        fun p => T (fun q => L (T (L (S v))) q - a3 q) p + (T a3 p - TApprox a3 p) := by
      ext p; simp only [T_sub]; ring
    rw [hsplit]
    have hA : nrm (T (fun q => L (T (L (S v))) q - a3 q)) ≤ (16 / 8192) * nrm v :=
      le_trans (nrm_T_le (hv.S.L.T.L.sub ha3)) d3
    have hB : nrm (fun p => T a3 p - TApprox a3 p) ≤ (8 / 8192) * nrm v := by
      calc nrm (fun p => T a3 p - TApprox a3 p) ≤ (1 / 8192) * nrm a3 :=
            nrm_T_sub_TApprox ha3 h2_68
        _ ≤ (1 / 8192) * (8 * nrm v) := by linarith [hn3]
        _ = (8 / 8192) * nrm v := by ring
    have := nrm_add_le (hv.S.L.T.L.sub ha3).T (ha3.T.sub ha3.TApprox)
    linarith
  have d5 : nrm (fun p => L (T (L (T (L (S v))))) p - a5 p) ≤ (24 * Real.sqrt 8 / 8192) * nrm v := by
    rw [show (fun p => L (T (L (T (L (S v))))) p - a5 p) =
        L (fun p => T (L (T (L (S v)))) p - a4 p) by rw [L_sub]]
    calc nrm (L (fun p => T (L (T (L (S v)))) p - a4 p)) ≤
          Real.sqrt 8 * nrm (fun p => T (L (T (L (S v)))) p - a4 p) :=
            nrm_L_le (hv.S.L.T.L.T.sub ha4)
      _ ≤ Real.sqrt 8 * ((24 / 8192) * nrm v) :=
          mul_le_mul_of_nonneg_left d4 (Real.sqrt_nonneg 8)
      _ = (24 * Real.sqrt 8 / 8192) * nrm v := by ring
  have d6 : nrm (fun p => T (L (T (L (T (L (S v)))))) p - a6 p) ≤
      (32 * Real.sqrt 8 / 8192) * nrm v := by
    have hsplit : (fun p => T (L (T (L (T (L (S v)))))) p - a6 p) =
        fun p => T (fun q => L (T (L (T (L (S v))))) q - a5 q) p + (T a5 p - TApprox a5 p) := by
      ext p; simp only [T_sub]; ring
    rw [hsplit]
    have hA : nrm (T (fun q => L (T (L (T (L (S v))))) q - a5 q)) ≤
        (24 * Real.sqrt 8 / 8192) * nrm v :=
      le_trans (nrm_T_le (hv.S.L.T.L.T.L.sub ha5)) d5
    have hB : nrm (fun p => T a5 p - TApprox a5 p) ≤ (8 * Real.sqrt 8 / 8192) * nrm v := by
      calc nrm (fun p => T a5 p - TApprox a5 p) ≤ (1 / 8192) * nrm a5 :=
            nrm_T_sub_TApprox ha5 h3_68
        _ ≤ (1 / 8192) * (8 * Real.sqrt 8 * nrm v) := by linarith [hn5]
        _ = (8 * Real.sqrt 8 / 8192) * nrm v := by ring
    have := nrm_add_le (hv.S.L.T.L.T.L.sub ha5).T (ha5.T.sub ha5.TApprox)
    linarith
  have d7 : nrm (fun p => L (T (L (T (L (T (L (S v))))))) p - a7 p) ≤ (256 / 8192) * nrm v := by
    rw [show (fun p => L (T (L (T (L (T (L (S v))))))) p - a7 p) =
        L (fun p => T (L (T (L (T (L (S v)))))) p - a6 p) by rw [L_sub]]
    calc nrm (L (fun p => T (L (T (L (T (L (S v)))))) p - a6 p)) ≤
          Real.sqrt 8 * nrm (fun p => T (L (T (L (T (L (S v)))))) p - a6 p) :=
            nrm_L_le (hv.S.L.T.L.T.L.T.sub ha6)
      _ ≤ Real.sqrt 8 * ((32 * Real.sqrt 8 / 8192) * nrm v) :=
          mul_le_mul_of_nonneg_left d6 (Real.sqrt_nonneg 8)
      _ = 32 * (Real.sqrt 8 * Real.sqrt 8) / 8192 * nrm v := by ring
      _ = (256 / 8192) * nrm v := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsplit : (fun p => B2 v p - B2Approx v p) =
      fun p => S (fun q => L (T (L (T (L (T (L (S v))))))) q - a7 q) p +
        (S a7 p - SApprox a7 p) := by
    ext p; rw [B2_eq]; unfold B2Approx; simp only [S_sub]; ring
  rw [hsplit]
  have hA : nrm (S (fun q => L (T (L (T (L (T (L (S v))))))) q - a7 q)) ≤
      (256 / 8192) * nrm v :=
    le_trans (nrm_S_le (hv.S.L.T.L.T.L.T.L.sub ha7)) d7
  have hB : nrm (fun p => S a7 p - SApprox a7 p) ≤ (64 / 8192) * nrm v := by
    calc nrm (fun p => S a7 p - SApprox a7 p) ≤ (1 / 8192) * nrm a7 :=
          nrm_S_sub_SApprox ha7 h4_68
      _ ≤ (1 / 8192) * (64 * nrm v) := by linarith [hn7]
      _ = (64 / 8192) * nrm v := by ring
  have hadd := nrm_add_le (hv.S.L.T.L.T.L.T.L.sub ha7).S (ha7.S.sub ha7.SApprox)
  linarith

/-! ### 5. Fast `17 × 17` integer grid (`Vec17`) and certified core inequalities -/

private structure Vec17 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α
  v12 : α
  v13 : α
  v14 : α
  v15 : α
  v16 : α

private abbrev Grid17 : Type := Vec17 (Vec17 ℤ)

private def mkVec17 {α : Type} (f : ℤ → α) : Vec17 α :=
  ⟨f (-8), f (-7), f (-6), f (-5), f (-4), f (-3), f (-2), f (-1), f 0,
   f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8⟩

private def getVec {α : Type} [Inhabited α] (v : Vec17 α) (k : ℤ) : α :=
  match k with
  | -8 => v.v0 | -7 => v.v1 | -6 => v.v2 | -5 => v.v3 | -4 => v.v4
  | -3 => v.v5 | -2 => v.v6 | -1 => v.v7 | 0 => v.v8 | 1 => v.v9
  | 2 => v.v10 | 3 => v.v11 | 4 => v.v12 | 5 => v.v13 | 6 => v.v14
  | 7 => v.v15 | 8 => v.v16 | _ => default

private def zeroRow : Vec17 ℤ := mkVec17 (fun _ => 0)

private instance : Inhabited (Vec17 ℤ) := ⟨zeroRow⟩

private def getGrid (g : Grid17) (p : ℤ × ℤ) : ℤ :=
  if -8 ≤ p.2 ∧ p.2 ≤ 8 then getVec (getVec g p.2) p.1 else 0

private def map2Vec {α β γ : Type} (f : α → β → γ) (a : Vec17 α) (b : Vec17 β) : Vec17 γ :=
  ⟨f a.v0 b.v0, f a.v1 b.v1, f a.v2 b.v2, f a.v3 b.v3, f a.v4 b.v4, f a.v5 b.v5,
   f a.v6 b.v6, f a.v7 b.v7, f a.v8 b.v8, f a.v9 b.v9, f a.v10 b.v10, f a.v11 b.v11,
   f a.v12 b.v12, f a.v13 b.v13, f a.v14 b.v14, f a.v15 b.v15, f a.v16 b.v16⟩

private def addRow (a b : Vec17 ℤ) : Vec17 ℤ := map2Vec (· + ·) a b
private def subRow (a b : Vec17 ℤ) : Vec17 ℤ := map2Vec (· - ·) a b
private def mulRow (a b : Vec17 ℤ) : Vec17 ℤ := map2Vec (· * ·) a b
private def smulRow (c : ℤ) (a : Vec17 ℤ) : Vec17 ℤ :=
  ⟨c * a.v0, c * a.v1, c * a.v2, c * a.v3, c * a.v4, c * a.v5, c * a.v6, c * a.v7, c * a.v8,
   c * a.v9, c * a.v10, c * a.v11, c * a.v12, c * a.v13, c * a.v14, c * a.v15, c * a.v16⟩

private def dxRow (r : Vec17 ℤ) : Vec17 ℤ :=
  ⟨r.v1, r.v2 - r.v0, r.v3 - r.v1, r.v4 - r.v2, r.v5 - r.v3, r.v6 - r.v4, r.v7 - r.v5,
   r.v8 - r.v6, r.v9 - r.v7, r.v10 - r.v8, r.v11 - r.v9, r.v12 - r.v10, r.v13 - r.v11,
   r.v14 - r.v12, r.v15 - r.v13, r.v16 - r.v14, -r.v15⟩

private def stepLGrid (g : Grid17) : Grid17 :=
  ⟨subRow (dxRow g.v0) g.v1,
   addRow (dxRow g.v1) (subRow g.v2 g.v0),
   addRow (dxRow g.v2) (subRow g.v1 g.v3),
   addRow (dxRow g.v3) (subRow g.v4 g.v2),
   addRow (dxRow g.v4) (subRow g.v3 g.v5),
   addRow (dxRow g.v5) (subRow g.v6 g.v4),
   addRow (dxRow g.v6) (subRow g.v5 g.v7),
   addRow (dxRow g.v7) (subRow g.v8 g.v6),
   addRow (dxRow g.v8) (subRow g.v7 g.v9),
   addRow (dxRow g.v9) (subRow g.v10 g.v8),
   addRow (dxRow g.v10) (subRow g.v9 g.v11),
   addRow (dxRow g.v11) (subRow g.v12 g.v10),
   addRow (dxRow g.v12) (subRow g.v11 g.v13),
   addRow (dxRow g.v13) (subRow g.v14 g.v12),
   addRow (dxRow g.v14) (subRow g.v13 g.v15),
   addRow (dxRow g.v15) (subRow g.v16 g.v14),
   addRow (dxRow g.v16) g.v15⟩

private def mulGrid (a b : Grid17) : Grid17 := map2Vec mulRow a b
private def subGrid (a b : Grid17) : Grid17 := map2Vec subRow a b
private def smulGrid (c : ℤ) (a : Grid17) : Grid17 :=
  ⟨smulRow c a.v0, smulRow c a.v1, smulRow c a.v2, smulRow c a.v3, smulRow c a.v4,
   smulRow c a.v5, smulRow c a.v6, smulRow c a.v7, smulRow c a.v8, smulRow c a.v9,
   smulRow c a.v10, smulRow c a.v11, smulRow c a.v12, smulRow c a.v13, smulRow c a.v14,
   smulRow c a.v15, smulRow c a.v16⟩

private def mkGrid17 (f : ℤ × ℤ → ℤ) : Grid17 :=
  mkVec17 fun y => mkVec17 fun x => f (x, y)

private def sGrid : Grid17 := mkGrid17 sInt
private def tGrid : Grid17 := mkGrid17 tInt

private def B2Grid (g : Grid17) : Grid17 :=
  mulGrid sGrid (stepLGrid (mulGrid tGrid (stepLGrid (mulGrid tGrid
    (stepLGrid (mulGrid tGrid (stepLGrid (mulGrid sGrid g))))))))

private def sumRow (r : Vec17 ℤ) : ℤ :=
  r.v0 + r.v1 + r.v2 + r.v3 + r.v4 + r.v5 + r.v6 + r.v7 + r.v8 +
  r.v9 + r.v10 + r.v11 + r.v12 + r.v13 + r.v14 + r.v15 + r.v16

private def sumGrid (g : Grid17) : ℤ :=
  sumRow g.v0 + sumRow g.v1 + sumRow g.v2 + sumRow g.v3 + sumRow g.v4 +
  sumRow g.v5 + sumRow g.v6 + sumRow g.v7 + sumRow g.v8 + sumRow g.v9 +
  sumRow g.v10 + sumRow g.v11 + sumRow g.v12 + sumRow g.v13 + sumRow g.v14 +
  sumRow g.v15 + sumRow g.v16

private def ipGrid (a b : Grid17) : ℤ := sumGrid (mulGrid a b)
private def nsqGrid (a : Grid17) : ℤ := ipGrid a a

private lemma getVec_mkVec17 {α : Type} [Inhabited α] (f : ℤ → α) (k : ℤ)
    (hk : -8 ≤ k ∧ k ≤ 8) : getVec (mkVec17 f) k = f k := by
  rcases hk with ⟨hk1, hk2⟩
  interval_cases k <;> rfl

private lemma getVec_out {α : Type} [Inhabited α] (v : Vec17 α) (k : ℤ)
    (hk : k < -8 ∨ 8 < k) : getVec v k = default := by
  unfold getVec
  split <;> first | omega | rfl

private lemma getVec_map2Vec {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ]
    (f : α → β → γ) (a : Vec17 α) (b : Vec17 β) (k : ℤ) (hk : -8 ≤ k ∧ k ≤ 8) :
    getVec (map2Vec f a b) k = f (getVec a k) (getVec b k) := by
  rcases hk with ⟨hk1, hk2⟩
  interval_cases k <;> rfl

private lemma getVec_smulRow (c : ℤ) (a : Vec17 ℤ) (k : ℤ) :
    getVec (smulRow c a) k = c * getVec a k := by
  by_cases hk : -8 ≤ k ∧ k ≤ 8
  · rcases hk with ⟨hk1, hk2⟩
    interval_cases k <;> rfl
  · have h : k < -8 ∨ 8 < k := by omega
    rw [getVec_out _ _ h, getVec_out _ _ h]; simp

private lemma int_default : (default : ℤ) = 0 := rfl
private lemma getVec_m9 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-9) = default := rfl
private lemma getVec_m8 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-8) = v.v0 := rfl
private lemma getVec_m7 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-7) = v.v1 := rfl
private lemma getVec_m6 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-6) = v.v2 := rfl
private lemma getVec_m5 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-5) = v.v3 := rfl
private lemma getVec_m4 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-4) = v.v4 := rfl
private lemma getVec_m3 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-3) = v.v5 := rfl
private lemma getVec_m2 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-2) = v.v6 := rfl
private lemma getVec_m1 {α : Type} [Inhabited α] (v : Vec17 α) : getVec v (-1) = v.v7 := rfl
private lemma getVec_0  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 0 = v.v8 := rfl
private lemma getVec_1  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 1 = v.v9 := rfl
private lemma getVec_2  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 2 = v.v10 := rfl
private lemma getVec_3  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 3 = v.v11 := rfl
private lemma getVec_4  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 4 = v.v12 := rfl
private lemma getVec_5  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 5 = v.v13 := rfl
private lemma getVec_6  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 6 = v.v14 := rfl
private lemma getVec_7  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 7 = v.v15 := rfl
private lemma getVec_8  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 8 = v.v16 := rfl
private lemma getVec_9  {α : Type} [Inhabited α] (v : Vec17 α) : getVec v 9 = default := rfl

private lemma getVec_dxRow (r : Vec17 ℤ) (x : ℤ) (hx : -8 ≤ x ∧ x ≤ 8) :
    getVec (dxRow r) x = getVec r (x + 1) - getVec r (x - 1) := by
  rcases hx with ⟨hx1, hx2⟩
  interval_cases x <;> norm_num <;>
    simp only [dxRow, getVec_m9, getVec_m8, getVec_m7, getVec_m6, getVec_m5, getVec_m4,
      getVec_m3, getVec_m2, getVec_m1, getVec_0, getVec_1, getVec_2, getVec_3, getVec_4,
      getVec_5, getVec_6, getVec_7, getVec_8, getVec_9, int_default] <;>
    ring

private lemma getGrid_mkGrid17 (f : ℤ × ℤ → ℤ) (p : ℤ × ℤ) (hp : p ∈ box 8) :
    getGrid (mkGrid17 f) p = f p := by
  rw [mem_box_iff] at hp; norm_num at hp
  simp only [getGrid, mkGrid17, hp.2, and_self, ↓reduceIte]
  rw [getVec_mkVec17 _ p.2 hp.2, getVec_mkVec17 _ p.1 hp.1]

private lemma getGrid_out (g : Grid17) (p : ℤ × ℤ) (hp : p ∉ box 8) :
    getGrid g p = 0 := by
  rw [mem_box_iff] at hp
  unfold getGrid
  by_cases hy : -8 ≤ p.2 ∧ p.2 ≤ 8
  · rw [if_pos hy]
    have hx : p.1 < -8 ∨ 8 < p.1 := by omega
    exact getVec_out _ _ hx
  · rw [if_neg hy]

private lemma getGrid_mulGrid (a b : Grid17) (p : ℤ × ℤ) :
    getGrid (mulGrid a b) p = getGrid a p * getGrid b p := by
  by_cases hp : p ∈ box 8
  · rw [mem_box_iff] at hp; norm_num at hp
    simp only [getGrid, mulGrid, hp.2, and_self, ↓reduceIte]
    rw [getVec_map2Vec _ a b p.2 hp.2]
    exact getVec_map2Vec _ _ _ p.1 hp.1
  · rw [getGrid_out _ _ hp, getGrid_out _ _ hp, zero_mul]

private lemma getGrid_subGrid (a b : Grid17) (p : ℤ × ℤ) :
    getGrid (subGrid a b) p = getGrid a p - getGrid b p := by
  by_cases hp : p ∈ box 8
  · rw [mem_box_iff] at hp; norm_num at hp
    simp only [getGrid, subGrid, hp.2, and_self, ↓reduceIte]
    rw [getVec_map2Vec _ a b p.2 hp.2]
    exact getVec_map2Vec _ _ _ p.1 hp.1
  · rw [getGrid_out _ _ hp, getGrid_out _ _ hp, getGrid_out _ _ hp, sub_self]

private lemma getGrid_smulGrid (c : ℤ) (a : Grid17) (p : ℤ × ℤ) :
    getGrid (smulGrid c a) p = c * getGrid a p := by
  by_cases hp : p ∈ box 8
  · rw [mem_box_iff] at hp; norm_num at hp
    have hrow : getVec (smulGrid c a) p.2 = smulRow c (getVec a p.2) := by
      rcases p with ⟨x, y⟩; rcases hp with ⟨_, ⟨hy1, hy2⟩⟩; dsimp only at hy1 hy2 ⊢
      interval_cases y <;> rfl
    simp only [getGrid, hp.2, and_self, ↓reduceIte]
    rw [hrow, getVec_smulRow]
  · rw [getGrid_out _ _ hp, getGrid_out _ _ hp, mul_zero]

private lemma getGrid_stepLGrid (g : Grid17)
    (hbdr : ∀ p : ℤ × ℤ, p ∉ box 7 → getGrid g p = 0) (p : ℤ × ℤ) :
    (getGrid (stepLGrid g) p : ℝ) = L (fun q => (getGrid g q : ℝ)) p := by
  by_cases hp : p ∈ box 8
  · rw [mem_box_iff] at hp; norm_num at hp
    rcases p with ⟨x, y⟩
    dsimp only at hp ⊢
    have hgx : ∀ r : Vec17 ℤ, ((getVec (dxRow r) x : ℤ) : ℝ) =
        ((getVec r (x + 1) : ℤ) : ℝ) - ((getVec r (x - 1) : ℤ) : ℝ) := fun r => by
      exact_mod_cast getVec_dxRow r x hp.1
    have hadd : ∀ r₁ r₂ : Vec17 ℤ, ((getVec (addRow r₁ r₂) x : ℤ) : ℝ) =
        ((getVec r₁ x : ℤ) : ℝ) + ((getVec r₂ x : ℤ) : ℝ) := fun r₁ r₂ => by
      exact_mod_cast getVec_map2Vec (· + ·) r₁ r₂ x hp.1
    have hsub : ∀ r₁ r₂ : Vec17 ℤ, ((getVec (subRow r₁ r₂) x : ℤ) : ℝ) =
        ((getVec r₁ x : ℤ) : ℝ) - ((getVec r₂ x : ℤ) : ℝ) := fun r₁ r₂ => by
      exact_mod_cast getVec_map2Vec (· - ·) r₁ r₂ x hp.1
    simp only [getGrid, L, Bx, By, hp.2, and_self, ↓reduceIte]
    rcases hp with ⟨hx, ⟨hy1, hy2⟩⟩
    interval_cases y
    all_goals
      norm_num
      simp only [stepLGrid, getVec_m8, getVec_m7, getVec_m6, getVec_m5, getVec_m4,
        getVec_m3, getVec_m2, getVec_m1, getVec_0, getVec_1, getVec_2, getVec_3, getVec_4,
        getVec_5, getVec_6, getVec_7, getVec_8, hadd, hsub, hgx]
      try ring
  · rw [getGrid_out _ _ hp]
    rw [mem_box_iff] at hp
    have h1 : getGrid g (p.1 + 1, p.2) = 0 := hbdr _ (by rw [mem_box_iff]; omega)
    have h2 : getGrid g (p.1 - 1, p.2) = 0 := hbdr _ (by rw [mem_box_iff]; omega)
    have h3 : getGrid g (p.1, p.2 + 1) = 0 := hbdr _ (by rw [mem_box_iff]; omega)
    have h4 : getGrid g (p.1, p.2 - 1) = 0 := hbdr _ (by rw [mem_box_iff]; omega)
    simp [L, Bx, By, h1, h2, h3, h4]

private lemma suppIn_of_grid {N : ℕ} (g : Grid17) (hN : ∀ p, p ∉ box N → getGrid g p = 0) :
    SuppIn N (fun p => (getGrid g p : ℝ)) := by
  intro p hp; simp [hN p hp]

private lemma getGrid_B2Grid (g : Grid17)
    (hg : ∀ p : ℤ × ℤ, p ∉ box 4 → getGrid g p = 0) :
    (fun p => (getGrid (B2Grid g) p : ℝ)) =
      fun p => (4096 : ℝ) ^ 5 * B2Approx (fun q => (getGrid g q : ℝ)) p := by
  have hmS : ∀ a : Grid17, (fun p => (getGrid (mulGrid sGrid a) p : ℝ)) =
      fun p => (4096 : ℝ) * SApprox (fun q => (getGrid a q : ℝ)) p := by
    intro a; ext p
    rw [getGrid_mulGrid]
    by_cases hp : p ∈ box 8
    · rw [sGrid, getGrid_mkGrid17 _ p hp]; unfold SApprox; push_cast; ring
    · unfold SApprox; simp [getGrid_out a p hp]
  have hmT : ∀ a : Grid17, (fun p => (getGrid (mulGrid tGrid a) p : ℝ)) =
      fun p => (4096 : ℝ) * TApprox (fun q => (getGrid a q : ℝ)) p := by
    intro a; ext p
    rw [getGrid_mulGrid]
    by_cases hp : p ∈ box 8
    · rw [tGrid, getGrid_mkGrid17 _ p hp]; unfold TApprox; push_cast; ring
    · unfold TApprox; simp [getGrid_out a p hp]
  have hSuppMul : ∀ {N : ℕ} (m a : Grid17), (∀ p, p ∉ box N → getGrid a p = 0) →
      ∀ p, p ∉ box N → getGrid (mulGrid m a) p = 0 := fun m a ha p hp => by
    rw [getGrid_mulGrid, ha p hp, mul_zero]
  have hSuppL : ∀ {N : ℕ} (a : Grid17), N ≤ 7 → (∀ p, p ∉ box N → getGrid a p = 0) →
      ∀ p, p ∉ box (N + 1) → getGrid (stepLGrid a) p = 0 := by
    intro N a hN ha p hp
    have hbdr : ∀ q, q ∉ box 7 → getGrid a q = 0 := fun q hq =>
      ha q (fun hqN => hq (by rw [mem_box_iff] at hqN ⊢; omega))
    have hreal := getGrid_stepLGrid a hbdr p
    have hzero : L (fun q => (getGrid a q : ℝ)) p = 0 :=
      (suppIn_of_grid a ha).L p hp
    rw [hzero] at hreal
    exact_mod_cast hreal
  set g0 := mulGrid sGrid g
  have h0 : ∀ p, p ∉ box 4 → getGrid g0 p = 0 := hSuppMul sGrid g hg
  set g1 := stepLGrid g0
  have h1 : ∀ p, p ∉ box 5 → getGrid g1 p = 0 := hSuppL g0 (by omega) h0
  set g2 := mulGrid tGrid g1
  have h2 : ∀ p, p ∉ box 5 → getGrid g2 p = 0 := hSuppMul tGrid g1 h1
  set g3 := stepLGrid g2
  have h3 : ∀ p, p ∉ box 6 → getGrid g3 p = 0 := hSuppL g2 (by omega) h2
  set g4 := mulGrid tGrid g3
  have h4 : ∀ p, p ∉ box 6 → getGrid g4 p = 0 := hSuppMul tGrid g3 h3
  set g5 := stepLGrid g4
  have h5 : ∀ p, p ∉ box 7 → getGrid g5 p = 0 := hSuppL g4 (by omega) h4
  set g6 := mulGrid tGrid g5
  have h6 : ∀ p, p ∉ box 7 → getGrid g6 p = 0 := hSuppMul tGrid g5 h5
  set g7 := stepLGrid g6
  have e0 : (fun p => (getGrid g0 p : ℝ)) =
      fun p => 4096 * SApprox (fun q => (getGrid g q : ℝ)) p := hmS g
  have e1 : (fun p => (getGrid g1 p : ℝ)) =
      fun p => 4096 * L (SApprox (fun q => (getGrid g q : ℝ))) p := by
    ext p
    change (getGrid (stepLGrid g0) p : ℝ) = _
    rw [getGrid_stepLGrid g0 (fun q hq => h0 q (fun hq4 => hq (by rw [mem_box_iff] at hq4 ⊢; omega))),
      e0, L_smul]
  have e2 : (fun p => (getGrid g2 p : ℝ)) =
      fun p => 4096 ^ 2 * TApprox (L (SApprox (fun q => (getGrid g q : ℝ)))) p := by
    ext p
    change (getGrid (mulGrid tGrid g1) p : ℝ) = _
    rw [congrFun (hmT g1) p, e1]
    dsimp only [TApprox]; ring
  have e3 : (fun p => (getGrid g3 p : ℝ)) =
      fun p => 4096 ^ 2 * L (TApprox (L (SApprox (fun q => (getGrid g q : ℝ))))) p := by
    ext p
    change (getGrid (stepLGrid g2) p : ℝ) = _
    rw [getGrid_stepLGrid g2 (fun q hq => h2 q (fun hq5 => hq (by rw [mem_box_iff] at hq5 ⊢; omega))),
      e2, L_smul]
  have e4 : (fun p => (getGrid g4 p : ℝ)) =
      fun p => 4096 ^ 3 * TApprox (L (TApprox (L (SApprox (fun q => (getGrid g q : ℝ)))))) p := by
    ext p
    change (getGrid (mulGrid tGrid g3) p : ℝ) = _
    rw [congrFun (hmT g3) p, e3]
    dsimp only [TApprox]; ring
  have e5 : (fun p => (getGrid g5 p : ℝ)) =
      fun p => 4096 ^ 3 * L (TApprox (L (TApprox (L (SApprox (fun q => (getGrid g q : ℝ))))))) p := by
    ext p
    change (getGrid (stepLGrid g4) p : ℝ) = _
    rw [getGrid_stepLGrid g4 (fun q hq => h4 q (fun hq6 => hq (by rw [mem_box_iff] at hq6 ⊢; omega))),
      e4, L_smul]
  have e6 : (fun p => (getGrid g6 p : ℝ)) =
      fun p => 4096 ^ 4 * TApprox (L (TApprox (L (TApprox (L (SApprox
        (fun q => (getGrid g q : ℝ)))))))) p := by
    ext p
    change (getGrid (mulGrid tGrid g5) p : ℝ) = _
    rw [congrFun (hmT g5) p, e5]
    dsimp only [TApprox]; ring
  have e7 : (fun p => (getGrid g7 p : ℝ)) =
      fun p => 4096 ^ 4 * L (TApprox (L (TApprox (L (TApprox (L (SApprox
        (fun q => (getGrid g q : ℝ))))))))) p := by
    ext p
    change (getGrid (stepLGrid g6) p : ℝ) = _
    rw [getGrid_stepLGrid g6 h6, e6, L_smul]
  ext p
  change (getGrid (mulGrid sGrid g7) p : ℝ) = _
  rw [congrFun (hmS g7) p, e7]
  dsimp only [B2Approx, SApprox]
  ring

private lemma icc8_eq :
    Finset.Icc (-8 : ℤ) 8 = {-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} := by
  decide

private lemma sum_icc8 (f : ℤ → ℤ) :
    ∑ x ∈ Finset.Icc (-8 : ℤ) 8, f x =
      f (-8) + f (-7) + f (-6) + f (-5) + f (-4) + f (-3) + f (-2) + f (-1) +
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [icc8_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma sumRow_eq (r : Vec17 ℤ) :
    sumRow r = ∑ x ∈ Finset.Icc (-8 : ℤ) 8, getVec r x := by
  rw [sum_icc8]
  simp only [getVec_m8, getVec_m7, getVec_m6, getVec_m5, getVec_m4, getVec_m3, getVec_m2,
    getVec_m1, getVec_0, getVec_1, getVec_2, getVec_3, getVec_4, getVec_5, getVec_6, getVec_7,
    getVec_8, sumRow]

private lemma sumGrid_eq (g : Grid17) :
    sumGrid g = ∑ p ∈ box 8, getGrid g p := by
  unfold box
  rw [Finset.sum_product_right]
  change sumGrid g = ∑ y ∈ Finset.Icc (-8 : ℤ) 8, ∑ x ∈ Finset.Icc (-8 : ℤ) 8, getGrid g (x, y)
  have hy : ∀ y ∈ Finset.Icc (-8 : ℤ) 8,
      (∑ x ∈ Finset.Icc (-8 : ℤ) 8, getGrid g (x, y)) = sumRow (getVec g y) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [sumRow_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [getGrid, hy]
  rw [Finset.sum_congr rfl hy, sum_icc8]
  simp only [getVec_m8, getVec_m7, getVec_m6, getVec_m5, getVec_m4, getVec_m3, getVec_m2,
    getVec_m1, getVec_0, getVec_1, getVec_2, getVec_3, getVec_4, getVec_5, getVec_6, getVec_7,
    getVec_8, sumGrid]

private lemma ipGrid_eq (a b : Grid17) :
    (ipGrid a b : ℝ) = ip (fun p => (getGrid a p : ℝ)) (fun p => (getGrid b p : ℝ)) := by
  have ha : SuppIn 8 (fun p => (getGrid a p : ℝ)) := fun p hp => by simp [getGrid_out a p hp]
  rw [ip_eq_sum_left ha]
  unfold ipGrid
  rw [sumGrid_eq]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [getGrid_mulGrid]; push_cast; rfl

private lemma nsqGrid_eq (a : Grid17) :
    (nsqGrid a : ℝ) = nsq (fun p => (getGrid a p : ℝ)) := by
  rw [← ip_self, ← ipGrid_eq]; rfl

-- The 6 core `D₄` orbits (x² + y² < 25) and the 3-orbit reference vector `W`:
private def orbFn (j : Fin 6) (p : ℤ × ℤ) : ℤ :=
  match j.1 with
  | 0 => if p = (0, 0) then 1 else 0
  | 1 => if p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2) then 1 else 0
  | 2 => if p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2) then 1 else 0
  | 3 =>
      if p = (3, 1) ∨ p = (-1, 3) ∨ p = (-3, -1) ∨ p = (1, -3) then 1
      else if p = (-3, 1) ∨ p = (1, 3) ∨ p = (3, -1) ∨ p = (-1, -3) then -1
      else 0
  | 4 => if p = (4, 0) ∨ p = (-4, 0) ∨ p = (0, 4) ∨ p = (0, -4) then 1 else 0
  | _ =>
      if p = (4, 2) ∨ p = (-2, 4) ∨ p = (-4, -2) ∨ p = (2, -4) ∨
         p = (-4, 2) ∨ p = (2, 4) ∨ p = (4, -2) ∨ p = (-2, -4) then 1 else 0

private def EGrid (j : Fin 6) : Grid17 := mkGrid17 (orbFn j)

private def wFn (p : ℤ × ℤ) : ℤ :=
  42 * orbFn 0 p - 7 * orbFn 1 p + 3 * orbFn 2 p

private def WGrid : Grid17 := mkGrid17 wFn

private def PEGrid (j : Fin 6) : Grid17 :=
  subGrid (smulGrid 1996 (EGrid j)) (smulGrid (ipGrid WGrid (EGrid j)) WGrid)

private lemma nsqGrid_W : nsqGrid WGrid = 1996 := by decide

private lemma cert_mu :
    100 * ipGrid WGrid (B2Grid WGrid) ≤ -175 * 1996 * (4096 : ℤ) ^ 5 := by
  decide

private lemma cert_e1 :
    10000 * (1996 * nsqGrid (B2Grid WGrid) - (ipGrid WGrid (B2Grid WGrid)) ^ 2) ≤
      49 ^ 2 * 1996 ^ 2 * (4096 : ℤ) ^ 10 := by
  decide

private def py2Grid (j : Fin 6) : ℤ :=
  let Y := B2Grid (PEGrid j)
  1996 * nsqGrid Y - (ipGrid WGrid Y) ^ 2

set_option maxRecDepth 200000 in
private lemma py2Grid_0_eq :
    py2Grid 0 = 8902616435657794990679872177322507312488576 := by decide

set_option maxRecDepth 200000 in
private lemma py2Grid_1_eq :
    py2Grid 1 = 163833935212954576455563673917090874592473600 := by decide

set_option maxRecDepth 200000 in
private lemma py2Grid_2_eq :
    py2Grid 2 = 332133787398080001941393305716712496102524928 := by decide

set_option maxRecDepth 200000 in
private lemma py2Grid_3_eq :
    py2Grid 3 = 656033725445761111933076708631140282333429760 := by decide

set_option maxRecDepth 200000 in
private lemma py2Grid_4_eq :
    py2Grid 4 = 181651149541919374808468488826869069774061568 := by decide

set_option maxRecDepth 200000 in
private lemma py2Grid_5_eq :
    py2Grid 5 = 190892498718610022700663247546935115103966208 := by decide

private lemma cert_hs :
    10000 * (8 * py2Grid 0 + 2 * py2Grid 1 + 2 * py2Grid 2 +
        py2Grid 3 + 2 * py2Grid 4 + py2Grid 5) ≤
      17 ^ 2 * 8 * 1996 ^ 3 * (4096 : ℤ) ^ 10 := by
  rw [py2Grid_0_eq, py2Grid_1_eq, py2Grid_2_eq, py2Grid_3_eq, py2Grid_4_eq, py2Grid_5_eq]
  norm_num

/-! ### 6. Core + tail operator bound, cone invariance, and final proof -/

private noncomputable def wReal (p : ℤ × ℤ) : ℝ := (getGrid WGrid p : ℝ)
private noncomputable def EReal (j : Fin 6) (p : ℤ × ℤ) : ℝ := (getGrid (EGrid j) p : ℝ)

private lemma wGrid_supp4 (p : ℤ × ℤ) (hp : p ∉ box 4) : getGrid WGrid p = 0 := by
  by_cases h8 : p ∈ box 8
  · rw [WGrid, getGrid_mkGrid17 _ p h8]
    rw [mem_box_iff] at hp
    unfold wFn orbFn
    have h0 : p ≠ (0, 0) := by rintro rfl; apply hp; omega
    have h1 : ¬ (p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> apply hp <;> omega
    have h2 : ¬ (p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> apply hp <;> omega
    simp [h0, h1, h2]
  · exact getGrid_out _ _ h8

private lemma EGrid_supp4 (j : Fin 6) (p : ℤ × ℤ) (hp : p ∉ box 4) :
    getGrid (EGrid j) p = 0 := by
  by_cases h8 : p ∈ box 8
  · rw [EGrid, getGrid_mkGrid17 _ p h8]
    rw [mem_box_iff] at hp
    fin_cases j <;> simp only [orbFn]
    · split_ifs with h
      · exfalso; apply hp; subst h; omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h1 h2
      · exfalso; apply hp; rcases h1 with rfl | rfl | rfl | rfl <;> omega
      · exfalso; apply hp; rcases h2 with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rfl
  · exact getGrid_out _ _ h8

private lemma PEGrid_supp4 (j : Fin 6) (p : ℤ × ℤ) (hp : p ∉ box 4) :
    getGrid (PEGrid j) p = 0 := by
  unfold PEGrid
  rw [getGrid_subGrid, getGrid_smulGrid, getGrid_smulGrid, EGrid_supp4 j p hp, wGrid_supp4 p hp]
  ring

private lemma wReal_supp4 : SuppIn 4 wReal := suppIn_of_grid WGrid wGrid_supp4

private lemma EReal_supp4 (j : Fin 6) : SuppIn 4 (EReal j) :=
  suppIn_of_grid (EGrid j) (EGrid_supp4 j)

private lemma wReal_finSupp : FinSupp wReal := ⟨4, wReal_supp4⟩

private lemma EReal_finSupp (j : Fin 6) : FinSupp (EReal j) :=
  ⟨4, EReal_supp4 j⟩

private lemma wReal_core (p : ℤ × ℤ) (hp : 25 ≤ p.1 ^ 2 + p.2 ^ 2) : wReal p = 0 := by
  by_cases h4 : p ∈ box 4
  · have h8 : p ∈ box 8 := by rw [mem_box_iff] at h4 ⊢; omega
    unfold wReal WGrid
    rw [getGrid_mkGrid17 _ p h8]
    unfold wFn orbFn
    have h0 : p ≠ (0, 0) := by rintro rfl; norm_num at hp
    have h1 : ¬ (p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> norm_num at hp
    have h2 : ¬ (p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> norm_num at hp
    simp [h0, h1, h2]
  · simp [wReal, wGrid_supp4 p h4]

private lemma Q_wReal : Q wReal = wReal := by
  ext p
  unfold Q
  by_cases h4 : p ∈ box 4
  · have h8 : p ∈ box 8 := by rw [mem_box_iff] at h4 ⊢; omega
    unfold wReal WGrid
    rw [getGrid_mkGrid17 _ p h8]
    by_cases hy : Even p.2
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      unfold wFn orbFn
      have h0 : p ≠ (0, 0) := by rintro rfl; exact hy (by decide)
      have h1 : ¬ (p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2)) := by
        rintro (rfl | rfl | rfl | rfl) <;> exact hy (by decide)
      have h2 : ¬ (p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2)) := by
        rintro (rfl | rfl | rfl | rfl) <;> exact hy (by decide)
      simp [h0, h1, h2]
  · simp [wReal, wGrid_supp4 p h4]

private lemma nsq_wReal : nsq wReal = 1996 := by
  unfold wReal
  rw [← nsqGrid_eq, nsqGrid_W]
  norm_num

private lemma nrm_wReal : nrm wReal = Real.sqrt 1996 := by
  unfold nrm; rw [nsq_wReal]

private noncomputable def projW (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  v p - (ip wReal v / 1996) * wReal p

private lemma FinSupp.projW {v : ℤ × ℤ → ℝ} (hv : FinSupp v) : FinSupp (projW v) :=
  hv.sub (wReal_finSupp.smul _)

private lemma ip_wReal_projW {v : ℤ × ℤ → ℝ} (_hv : FinSupp v) :
    ip wReal (projW v) = 0 := by
  unfold projW
  rw [ip_sub_right wReal_finSupp, ip_smul_right _ wReal_finSupp, ip_self, nsq_wReal]
  ring

private lemma nsq_projW {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nsq (projW v) = nsq v - (ip wReal v) ^ 2 / 1996 := by
  unfold projW
  rw [nsq_sub hv (wReal_finSupp.smul _), ip_smul_right _ hv, ip_symm v wReal,
    nsq_smul _ wReal_finSupp, nsq_wReal]
  ring

private lemma nrm_projW_le {v : ℤ × ℤ → ℝ} (hv : FinSupp v) :
    nrm (projW v) ≤ nrm v := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  rw [nsq_projW hv]
  have : 0 ≤ (ip wReal v) ^ 2 / 1996 := by positivity
  linarith

private lemma projW_add {u v : ℤ × ℤ → ℝ} (_hu : FinSupp u) (_hv : FinSupp v) :
    projW (fun p => u p + v p) = fun p => projW u p + projW v p := by
  ext p; unfold projW; rw [ip_add_right wReal_finSupp]; ring

private lemma projW_sub {u v : ℤ × ℤ → ℝ} (_hu : FinSupp u) (_hv : FinSupp v) :
    projW (fun p => u p - v p) = fun p => projW u p - projW v p := by
  ext p; unfold projW; rw [ip_sub_right wReal_finSupp]; ring

private lemma projW_smul (c : ℝ) {v : ℤ × ℤ → ℝ} (_hv : FinSupp v) :
    projW (fun p => c * v p) = fun p => c * projW v p := by
  ext p; unfold projW; rw [ip_smul_right c wReal_finSupp]; ring

private lemma mu_bound : ip wReal (B2 wReal) / 1996 ≤ -(171 / 100 : ℝ) := by
  have hgrid : ip wReal (B2Approx wReal) ≤ -(175 / 100 : ℝ) * 1996 := by
    have h1 := getGrid_B2Grid WGrid wGrid_supp4
    have hip : (ipGrid WGrid (B2Grid WGrid) : ℝ) = (4096 : ℝ) ^ 5 * ip wReal (B2Approx wReal) := by
      rw [ipGrid_eq, h1]
      change ip wReal (fun p => (4096 : ℝ) ^ 5 * B2Approx wReal p) = _
      rw [ip_smul_right _ wReal_finSupp]
    have hcert : 100 * (ipGrid WGrid (B2Grid WGrid) : ℝ) ≤ -175 * 1996 * (4096 : ℝ) ^ 5 := by
      exact_mod_cast cert_mu
    rw [hip] at hcert
    have hpos : (0 : ℝ) < (4096 : ℝ) ^ 5 := by positivity
    nlinarith
  have herr : |ip wReal (fun p => B2 wReal p - B2Approx wReal p)| ≤ (160 / 4096 : ℝ) * 1996 := by
    calc
      |ip wReal (fun p => B2 wReal p - B2Approx wReal p)|
          ≤ nrm wReal * nrm (fun p => B2 wReal p - B2Approx wReal p) :=
            ip_abs_le wReal_finSupp (wReal_finSupp.B2.sub wReal_finSupp.B2Approx)
      _ ≤ nrm wReal * ((160 / 4096 : ℝ) * nrm wReal) :=
            mul_le_mul_of_nonneg_left (nrm_B2_sub_B2Approx wReal_core) (nrm_nonneg wReal)
      _ = (160 / 4096 : ℝ) * nsq wReal := by
            rw [show nrm wReal * ((160 / 4096 : ℝ) * nrm wReal) =
              (160 / 4096 : ℝ) * (nrm wReal) ^ 2 by ring, nrm_sq wReal_finSupp]
      _ = (160 / 4096 : ℝ) * 1996 := by rw [nsq_wReal]
  have hdiff : ip wReal (B2 wReal) - ip wReal (B2Approx wReal) =
      ip wReal (fun p => B2 wReal p - B2Approx wReal p) :=
    (ip_sub_right wReal_finSupp).symm
  have hle := (abs_le.mp herr).2
  linarith

private lemma e1_bound : nrm (projW (B2 wReal)) ≤ (53 / 100 : ℝ) * nrm wReal := by
  have happrox : nrm (projW (B2Approx wReal)) ≤ (49 / 100 : ℝ) * nrm wReal := by
    have h1 := getGrid_B2Grid WGrid wGrid_supp4
    have hip : (ipGrid WGrid (B2Grid WGrid) : ℝ) = (4096 : ℝ) ^ 5 * ip wReal (B2Approx wReal) := by
      rw [ipGrid_eq, h1]
      change ip wReal (fun p => (4096 : ℝ) ^ 5 * B2Approx wReal p) = _
      rw [ip_smul_right _ wReal_finSupp]
    have hnsq : (nsqGrid (B2Grid WGrid) : ℝ) = (4096 : ℝ) ^ 10 * nsq (B2Approx wReal) := by
      rw [nsqGrid_eq, h1]
      change nsq (fun p => (4096 : ℝ) ^ 5 * B2Approx wReal p) = _
      rw [nsq_smul _ wReal_finSupp.B2Approx]; ring
    have hcert : 10000 * (1996 * (nsqGrid (B2Grid WGrid) : ℝ) -
        (ipGrid WGrid (B2Grid WGrid) : ℝ) ^ 2) ≤ 49 ^ 2 * 1996 ^ 2 * (4096 : ℝ) ^ 10 := by
      exact_mod_cast cert_e1
    rw [hip, hnsq] at hcert
    have hpos : (0 : ℝ) < (4096 : ℝ) ^ 10 := by positivity
    have hsq : nsq (projW (B2Approx wReal)) ≤ ((49 / 100 : ℝ) * nrm wReal) ^ 2 := by
      rw [nsq_projW wReal_finSupp.B2Approx, mul_pow, nrm_sq wReal_finSupp, nsq_wReal]
      have hdiv : 1996 * nsq (B2Approx wReal) - (ip wReal (B2Approx wReal)) ^ 2 ≤
          49 ^ 2 / 10000 * 1996 ^ 2 := by
        nlinarith [show (4096 : ℝ) ^ 10 = ((4096 : ℝ) ^ 5) ^ 2 by ring]
      linarith
    have hsq' : (nrm (projW (B2Approx wReal))) ^ 2 ≤ ((49 / 100 : ℝ) * nrm wReal) ^ 2 := by
      rw [nrm_sq wReal_finSupp.B2Approx.projW]; exact hsq
    nlinarith [nrm_nonneg (projW (B2Approx wReal)), nrm_nonneg wReal]
  have hsplit : projW (B2 wReal) =
      fun p => projW (B2Approx wReal) p + projW (fun q => B2 wReal q - B2Approx wReal q) p := by
    rw [← projW_add wReal_finSupp.B2Approx (wReal_finSupp.B2.sub wReal_finSupp.B2Approx)]
    congr 1; ext p; ring
  rw [hsplit]
  calc
    nrm (fun p => projW (B2Approx wReal) p + projW (fun q => B2 wReal q - B2Approx wReal q) p)
        ≤ nrm (projW (B2Approx wReal)) + nrm (projW (fun q => B2 wReal q - B2Approx wReal q)) :=
          nrm_add_le wReal_finSupp.B2Approx.projW (wReal_finSupp.B2.sub wReal_finSupp.B2Approx).projW
    _ ≤ (49 / 100 : ℝ) * nrm wReal + nrm (fun q => B2 wReal q - B2Approx wReal q) :=
          add_le_add happrox (nrm_projW_le (wReal_finSupp.B2.sub wReal_finSupp.B2Approx))
    _ ≤ (49 / 100 : ℝ) * nrm wReal + (160 / 4096 : ℝ) * nrm wReal :=
          add_le_add le_rfl (nrm_B2_sub_B2Approx wReal_core)
    _ ≤ (53 / 100 : ℝ) * nrm wReal := by linarith [nrm_nonneg wReal]

private lemma e2_bound {r : ℤ × ℤ → ℝ} (hr : FinSupp r) (horth : ip wReal r = 0) :
    |ip wReal (B2 r)| ≤ (53 / 100 : ℝ) * nrm wReal * nrm r := by
  have hadj : ip wReal (B2 r) = ip (Q (B2 wReal)) r := by
    rw [ip_B2_adj wReal_finSupp hr, Q_wReal]
  have hproj : ip (Q (B2 wReal)) r = ip (Q (projW (B2 wReal))) r := by
    have hQ : Q (projW (B2 wReal)) = fun p => Q (B2 wReal) p - (ip wReal (B2 wReal) / 1996) * wReal p := by
      ext p
      have hqw := congrFun Q_wReal p
      unfold projW Q at hqw ⊢
      dsimp only at hqw ⊢
      split_ifs at hqw ⊢
      · ring
      · have hw0 : wReal p = 0 := by linarith
        simp [hw0]
    rw [hQ, ip_sub_left hr, ip_smul_left _ hr, horth, mul_zero, sub_zero]
  rw [hadj, hproj]
  calc
    |ip (Q (projW (B2 wReal))) r| ≤ nrm (Q (projW (B2 wReal))) * nrm r :=
      ip_abs_le wReal_finSupp.B2.projW.Q hr
    _ = nrm (projW (B2 wReal)) * nrm r := by rw [nrm_Q]
    _ ≤ ((53 / 100 : ℝ) * nrm wReal) * nrm r :=
      mul_le_mul_of_nonneg_right e1_bound (nrm_nonneg r)

-- Orbit decomposition on `x² + y² < 25` for `IsSym v`:
private def repPt (j : Fin 6) : ℤ × ℤ :=
  match j.1 with
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (2, 2) | 3 => (3, 1) | 4 => (4, 0) | _ => (4, 2)

private def orbSize (j : Fin 6) : ℝ :=
  match j.1 with | 0 => 1 | 1 => 4 | 2 => 4 | 3 => 8 | 4 => 4 | _ => 8

private def corePart (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 < 25 then v p else 0

private def orbVec (p : ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (orbFn 0 p, orbFn 1 p, orbFn 2 p, orbFn 3 p, orbFn 4 p, orbFn 5 p)

private lemma orbVec_0 : orbVec (0, 0) = (1, 0, 0, 0, 0, 0) := rfl

private lemma orbVec_1 : ∀ p ∈ ([(2, 0), (-2, 0), (0, 2), (0, -2)] : List (ℤ × ℤ)),
    orbVec p = (0, 1, 0, 0, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma orbVec_2 : ∀ p ∈ ([(2, 2), (-2, 2), (2, -2), (-2, -2)] : List (ℤ × ℤ)),
    orbVec p = (0, 0, 1, 0, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma orbVec_3 : ∀ p ∈ ([(3, 1), (-1, 3), (-3, -1), (1, -3)] : List (ℤ × ℤ)),
    orbVec p = (0, 0, 0, 1, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma orbVec_4 : ∀ p ∈ ([(-3, 1), (1, 3), (3, -1), (-1, -3)] : List (ℤ × ℤ)),
    orbVec p = (0, 0, 0, -1, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma orbVec_5 : ∀ p ∈ ([(4, 0), (-4, 0), (0, 4), (0, -4)] : List (ℤ × ℤ)),
    orbVec p = (0, 0, 0, 0, 1, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma orbVec_6 :
    ∀ p ∈ ([(4, 2), (-2, 4), (-4, -2), (2, -4), (-4, 2), (2, 4), (4, -2), (-2, -4)] : List (ℤ × ℤ)),
      orbVec p = (0, 0, 0, 0, 0, 1) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma orbVec_7 :
    ∀ p ∈ ([(1, 1), (-1, 1), (1, -1), (-1, -1), (3, 3), (-3, 3), (3, -3), (-3, -3)] : List (ℤ × ℤ)),
      orbVec p = (0, 0, 0, 0, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma orbFn_eq_zero_of_odd (j : Fin 6) (x y : ℤ) (h : ¬ Even (x + y)) :
    orbFn j (x, y) = 0 := by
  fin_cases j
  · simp only [orbFn]
    split_ifs with h1
    · exfalso; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega))
    · rfl
  · simp only [orbFn]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [orbFn]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [orbFn]
    split_ifs with h1 h2
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · exfalso; rcases h2 with h2 | h2 | h2 | h2 <;>
        (rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [orbFn]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [orbFn]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl

private lemma core_even_mem (p : ℤ × ℤ) (h : p.1 ^ 2 + p.2 ^ 2 < 25) (he : Even (p.1 + p.2)) :
    p = (0, 0) ∨
    p ∈ ([(2, 0), (-2, 0), (0, 2), (0, -2)] : List (ℤ × ℤ)) ∨
    p ∈ ([(2, 2), (-2, 2), (2, -2), (-2, -2)] : List (ℤ × ℤ)) ∨
    p ∈ ([(3, 1), (-1, 3), (-3, -1), (1, -3)] : List (ℤ × ℤ)) ∨
    p ∈ ([(-3, 1), (1, 3), (3, -1), (-1, -3)] : List (ℤ × ℤ)) ∨
    p ∈ ([(4, 0), (-4, 0), (0, 4), (0, -4)] : List (ℤ × ℤ)) ∨
    p ∈ ([(4, 2), (-2, 4), (-4, -2), (2, -4), (-4, 2), (2, 4), (4, -2), (-2, -4)] : List (ℤ × ℤ)) ∨
    p ∈ ([(1, 1), (-1, 1), (1, -1), (-1, -1), (3, 3), (-3, 3), (3, -3), (-3, -3)] : List (ℤ × ℤ)) := by
  rcases p with ⟨x, y⟩
  dsimp only at h he
  obtain ⟨k, hk⟩ := he
  have ⟨_, hx, hy⟩ := core_l1_bound x y h
  rw [abs_le] at hx hy
  have hxs : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have hys : y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hys with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (simp; done) | (exfalso; omega)

private lemma isSym_core_eq {v : ℤ × ℤ → ℝ} (hv : IsSym v) (p : ℤ × ℤ) :
    corePart v p = ∑ j : Fin 6, v (repPt j) * EReal j p := by
  obtain ⟨hpar, hR, hK, hJ⟩ := hv
  have hdiag : ∀ a : ℤ, ¬ Even a → v (a, a) = 0 ∧ v (-a, a) = 0 ∧ v (a, -a) = 0 ∧ v (-a, -a) = 0 := by
    intro a ha
    have h1 : v (-a, a) = v (a, a) := hR a a
    have h2 : v (-a, a) = -v (a, a) := by simpa [ha] using hK a a
    have haa : v (a, a) = 0 := by linarith
    have hma : v (-a, a) = 0 := by linarith
    have ham : v (a, -a) = 0 := by have := hJ a a; simp [ha, haa] at this; exact this
    have hmm : v (-a, -a) = 0 := by have := hR (-a) a; simpa [hma] using this
    exact ⟨haa, hma, ham, hmm⟩
  by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 25
  · have ⟨_, hx, hy⟩ := core_l1_bound p.1 p.2 hp
    rw [abs_le] at hx hy
    have h8 : p ∈ box 8 := by rw [mem_box_iff]; omega
    simp only [corePart, hp, ↓reduceIte, EReal, EGrid, getGrid_mkGrid17 _ p h8]
    rw [Fin.sum_univ_six]
    simp only [repPt]
    -- Helper identities from D4 symmetries for the 6 orbits
    have o1_a : v (-2, 0) = v (2, 0) := by simpa using hK 2 0
    have o1_b : v (0, 2) = v (2, 0) := by simpa using hR 2 0
    have o1_c : v (0, -2) = v (2, 0) := by
      have := hR (-2) 0; simpa [o1_a] using this
    have o2_a : v (-2, 2) = v (2, 2) := hR 2 2
    have o2_b : v (-2, -2) = v (2, 2) := by rw [← o2_a]; exact hR (-2) 2
    have o2_c : v (2, -2) = v (2, 2) := by
      have := hJ 2 2; simpa using this
    have o3_a : v (-1, 3) = v (3, 1) := hR 3 1
    have o3_b : v (-3, -1) = v (3, 1) := by rw [← o3_a]; exact hR (-1) 3
    have o3_c : v (1, -3) = v (3, 1) := by
      have := hR (-3) (-1); simpa [o3_b] using this
    have o3_d : v (-3, 1) = -v (3, 1) := by
      have := hK 3 1; simp [show ¬ Even (1 : ℤ) by decide] at this; exact this
    have o3_e : v (1, 3) = -v (3, 1) := by
      have := hK (-1) 3; simp [show ¬ Even (3 : ℤ) by decide, o3_a] at this; exact this
    have o3_f : v (3, -1) = -v (3, 1) := by
      have := hJ 3 1; simp [show ¬ Even (1 : ℤ) by decide] at this; exact this
    have o3_g : v (-1, -3) = -v (3, 1) := by
      have := hJ (-1) 3; simp [show ¬ Even (3 : ℤ) by decide, o3_a] at this; exact this
    have o4_a : v (-4, 0) = v (4, 0) := by simpa using hK 4 0
    have o4_b : v (0, 4) = v (4, 0) := by simpa using hR 4 0
    have o4_c : v (0, -4) = v (4, 0) := by
      have := hR (-4) 0; simpa [o4_a] using this
    have o5_a : v (-2, 4) = v (4, 2) := hR 4 2
    have o5_b : v (-4, -2) = v (4, 2) := by rw [← o5_a]; exact hR (-2) 4
    have o5_c : v (2, -4) = v (4, 2) := by
      have := hR (-4) (-2); simpa [o5_b] using this
    have o5_d : v (-4, 2) = v (4, 2) := by simpa using hK 4 2
    have o5_e : v (2, 4) = v (4, 2) := by
      have := hK (-2) 4; simp [show Even (4 : ℤ) by decide, o5_a] at this; exact this
    have o5_f : v (4, -2) = v (4, 2) := by simpa using hJ 4 2
    have o5_g : v (-2, -4) = v (4, 2) := by
      have := hJ (-2) 4; simp [show Even (4 : ℤ) by decide, o5_a] at this; exact this
    have d1 := hdiag 1 (by decide)
    have d3 := hdiag 3 (by decide)
    by_cases he : Even (p.1 + p.2)
    · rcases core_even_mem p hp he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · subst h0
        have hvec := orbVec_0
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero]
        rfl
      · have hvec := orbVec_1 p h1
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> simp [o1_a, o1_b, o1_c]
      · have hvec := orbVec_2 p h2
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> simp [o2_a, o2_b, o2_c]
      · have hvec := orbVec_3 p h3
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl <;> simp [o3_a, o3_b, o3_c]
      · have hvec := orbVec_4 p h4
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg,
          add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [o3_d, o3_e, o3_f, o3_g]
      · have hvec := orbVec_5 p h5
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl | rfl <;> simp [o4_a, o4_b, o4_c]
      · have hvec := orbVec_6 p h6
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [o5_a, o5_b, o5_c, o5_d, o5_e, o5_f, o5_g]
      · have hvec := orbVec_7 p h7
        simp only [orbVec, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, mul_zero, add_zero]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
        rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact d1.1
        · exact d1.2.1
        · exact d1.2.2.1
        · exact d1.2.2.2
        · exact d3.1
        · exact d3.2.1
        · exact d3.2.2.1
        · exact d3.2.2.2
    · rcases p with ⟨x, y⟩
      dsimp only at he
      rw [hpar x y he,
        orbFn_eq_zero_of_odd 0 x y he, orbFn_eq_zero_of_odd 1 x y he,
        orbFn_eq_zero_of_odd 2 x y he, orbFn_eq_zero_of_odd 3 x y he,
        orbFn_eq_zero_of_odd 4 x y he, orbFn_eq_zero_of_odd 5 x y he]
      simp only [Int.cast_zero, mul_zero, add_zero]
  · simp only [corePart, hp, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hE0 : EReal j p = 0 := by
      by_cases h8 : p ∈ box 8
      · unfold EReal EGrid; rw [getGrid_mkGrid17 _ p h8]
        have hzero : orbFn j p = 0 := by
          fin_cases j <;> simp only [orbFn]
          · split_ifs with h
            · exfalso; apply hp; subst h; norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h1 h2
            · exfalso; apply hp; rcases h1 with rfl | rfl | rfl | rfl <;> norm_num
            · exfalso; apply hp; rcases h2 with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
            · rfl
        rw [hzero]; simp
      · simp [EReal, getGrid_out _ _ h8]
    rw [hE0, mul_zero]

private lemma EReal_orth : ∀ i j : Fin 6, i ≠ j → ip (EReal i) (EReal j) = 0 := by
  intro i j hij
  have hgrid : ∀ a b : Fin 6, a ≠ b → ipGrid (EGrid a) (EGrid b) = 0 := by decide
  unfold EReal
  rw [← ipGrid_eq, hgrid i j hij]; norm_num

private lemma nsq_EReal (j : Fin 6) : nsq (EReal j) = orbSize j := by
  have hgrid : nsqGrid (EGrid 0) = 1 ∧ nsqGrid (EGrid 1) = 4 ∧ nsqGrid (EGrid 2) = 4 ∧
      nsqGrid (EGrid 3) = 8 ∧ nsqGrid (EGrid 4) = 4 ∧ nsqGrid (EGrid 5) = 8 := by decide
  fin_cases j <;> unfold EReal <;> rw [← nsqGrid_eq] <;> simp [orbSize, hgrid]

private lemma nsq_corePart {v : ℤ × ℤ → ℝ} (hv : IsSym v) :
    nsq (corePart v) = ∑ j : Fin 6, (v (repPt j)) ^ 2 * orbSize j := by
  have heq : corePart v = fun p => ∑ j : Fin 6, v (repPt j) * EReal j p :=
    funext (isSym_core_eq hv)
  have hsupp : SuppIn 4 (corePart v) := fun p hp => by
    unfold corePart; rw [if_neg]; intro hlt
    have ⟨_, hx, hy⟩ := core_l1_bound p.1 p.2 hlt
    rw [abs_le] at hx hy; apply hp; rw [mem_box_iff]; omega
  rw [nsq_eq_sum hsupp, heq]
  calc
    ∑ p ∈ box 4, (∑ j : Fin 6, v (repPt j) * EReal j p) ^ 2
        = ∑ p ∈ box 4, ∑ i : Fin 6, ∑ j : Fin 6,
            (v (repPt i) * v (repPt j)) * (EReal i p * EReal j p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 6, ∑ j : Fin 6, (v (repPt i) * v (repPt j)) * ip (EReal i) (EReal j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, ip_eq_sum_left (EReal_supp4 i)]
    _ = ∑ j : Fin 6, (v (repPt j)) ^ 2 * orbSize j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [ip_self, nsq_EReal]; ring
          · intro j _ hji; rw [EReal_orth i j (Ne.symm hji), mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma nrm_projW_B2Approx_core {v : ℤ × ℤ → ℝ} (hv : IsSym v)
    (horth : ip wReal (corePart v) = 0) :
    nrm (projW (B2Approx (corePart v))) ≤ (17 / 100 : ℝ) * nrm (corePart v) := by
  have hcore_supp : SuppIn 4 (corePart v) := fun p hp => by
    unfold corePart; rw [if_neg]; intro hlt
    have ⟨_, hx, hy⟩ := core_l1_bound p.1 p.2 hlt
    rw [abs_le] at hx hy; apply hp; rw [mem_box_iff]; omega
  have hcore_fs : FinSupp (corePart v) := ⟨4, hcore_supp⟩
  have hpe : ∀ j : Fin 6, (fun p => (getGrid (PEGrid j) p : ℝ)) =
      fun p => 1996 * projW (EReal j) p := by
    intro j; ext p
    unfold PEGrid projW
    rw [getGrid_subGrid, getGrid_smulGrid, getGrid_smulGrid]
    push_cast
    rw [ipGrid_eq]
    change 1996 * EReal j p - ip wReal (EReal j) * wReal p =
      1996 * (EReal j p - ip wReal (EReal j) / 1996 * wReal p)
    ring
  have hB2_lin : B2Approx (corePart v) =
      fun p => ∑ j : Fin 6, v (repPt j) * B2Approx (projW (EReal j)) p := by
    have hcp : corePart v = fun p => ∑ j : Fin 6, v (repPt j) * projW (EReal j) p := by
      have h1 : corePart v = projW (corePart v) := by
        ext p; unfold projW; rw [horth]; ring
      rw [h1]
      have h2 : corePart v = fun p => ∑ j : Fin 6, v (repPt j) * EReal j p :=
        funext (isSym_core_eq hv)
      ext p
      unfold projW
      rw [h2]
      have hip_sum : ip wReal (fun q => ∑ j : Fin 6, v (repPt j) * EReal j q) =
          ∑ j : Fin 6, v (repPt j) * ip wReal (EReal j) := by
        rw [ip_eq_sum_left wReal_supp4]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ip_eq_sum_left wReal_supp4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hip_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Linearity of B2Approx on finite sums:
    have hL_sum : ∀ (f : Fin 6 → ℤ × ℤ → ℝ),
        L (fun p => ∑ j : Fin 6, f j p) = fun p => ∑ j : Fin 6, L (f j) p := by
      intro f; ext p; simp only [L, Bx, By]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    have hS_sum : ∀ (f : Fin 6 → ℤ × ℤ → ℝ),
        SApprox (fun p => ∑ j : Fin 6, f j p) = fun p => ∑ j : Fin 6, SApprox (f j) p := by
      intro f; ext p; simp only [SApprox, Finset.mul_sum]
    have hT_sum : ∀ (f : Fin 6 → ℤ × ℤ → ℝ),
        TApprox (fun p => ∑ j : Fin 6, f j p) = fun p => ∑ j : Fin 6, TApprox (f j) p := by
      intro f; ext p; simp only [TApprox, Finset.mul_sum]
    have hS_sm : ∀ (c : ℝ) (g : ℤ × ℤ → ℝ),
        SApprox (fun p => c * g p) = fun p => c * SApprox g p := by
      intro c g; ext p; simp only [SApprox]; ring
    have hT_sm : ∀ (c : ℝ) (g : ℤ × ℤ → ℝ),
        TApprox (fun p => c * g p) = fun p => c * TApprox g p := by
      intro c g; ext p; simp only [TApprox]; ring
    rw [hcp]
    unfold B2Approx
    rw [hS_sum, hL_sum, hT_sum, hL_sum, hT_sum, hL_sum, hT_sum, hL_sum, hS_sum]
    ext p
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS_sm, L_smul, hT_sm, L_smul, hT_sm, L_smul, hT_sm, L_smul, hS_sm]
  set Y : Fin 6 → ℤ × ℤ → ℝ := fun j => projW (B2Approx (projW (EReal j)))
  have hY_fs : ∀ j, FinSupp (Y j) := fun j => (EReal_finSupp j).projW.B2Approx.projW
  have hproj_sum : projW (B2Approx (corePart v)) = fun p => ∑ j : Fin 6, v (repPt j) * Y j p := by
    ext p
    rw [hB2_lin]
    dsimp only [Y]
    change (∑ j : Fin 6, v (repPt j) * B2Approx (projW (EReal j)) p) -
        ip wReal (fun q => ∑ j : Fin 6, v (repPt j) * B2Approx (projW (EReal j)) q) / 1996 * wReal p =
      ∑ j : Fin 6, v (repPt j) * (B2Approx (projW (EReal j)) p -
        ip wReal (B2Approx (projW (EReal j))) / 1996 * wReal p)
    have hip_sum : ip wReal (fun q => ∑ j : Fin 6, v (repPt j) * B2Approx (projW (EReal j)) q) =
        ∑ j : Fin 6, v (repPt j) * ip wReal (B2Approx (projW (EReal j))) := by
      rw [ip_eq_sum_left wReal_supp4]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ip_eq_sum_left wReal_supp4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hip_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Triangle inequality + Cauchy-Schwarz on Fin 6:
  have htri : nrm (fun p => ∑ j : Fin 6, v (repPt j) * Y j p) ≤
      ∑ j : Fin 6, |v (repPt j)| * nrm (Y j) := by
    have haux : ∀ (s : Finset (Fin 6)),
        nrm (fun p => ∑ j ∈ s, v (repPt j) * Y j p) ≤ ∑ j ∈ s, |v (repPt j)| * nrm (Y j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        unfold nrm nsq; simp
      | @insert a s ha ih =>
        have hfs_s : FinSupp (fun p => ∑ j ∈ s, v (repPt j) * Y j p) := by
          refine ⟨8, fun p hp => Finset.sum_eq_zero fun j _ => ?_⟩
          have hE4 := EGrid_supp4 j
          have hPE4 : SuppIn 4 (projW (EReal j)) := by
            have := suppIn_of_grid (PEGrid j) (PEGrid_supp4 j)
            intro q hq; have hq0 := this q hq; rw [hpe j] at hq0; linarith
          have hY8 : SuppIn 8 (Y j) := by
            have h8 := hPE4.SApprox.L.TApprox.L.TApprox.L.TApprox.L.SApprox
            have hw8 : SuppIn 8 wReal := (suppIn_of_grid WGrid wGrid_supp4).mono (by omega)
            exact h8.sub (hw8.smul _)
          simp [hY8 p hp]
        have hsum_eq : (fun p => ∑ j ∈ insert a s, v (repPt j) * Y j p) =
            fun p => (v (repPt a) * Y a p) + (∑ j ∈ s, v (repPt j) * Y j p) := by
          ext p; exact Finset.sum_insert ha
        rw [hsum_eq, Finset.sum_insert ha]
        calc
          nrm (fun p => v (repPt a) * Y a p + ∑ j ∈ s, v (repPt j) * Y j p)
              ≤ nrm (fun p => v (repPt a) * Y a p) + nrm (fun p => ∑ j ∈ s, v (repPt j) * Y j p) :=
                nrm_add_le ((hY_fs a).smul _) hfs_s
          _ ≤ |v (repPt a)| * nrm (Y a) + ∑ j ∈ s, |v (repPt j)| * nrm (Y j) := by
                rw [nrm_smul _ (hY_fs a)]; linarith
    exact haux Finset.univ
  -- Connect `nsq (Y j)` to `py2Grid j`:
  have hY_eq : ∀ j : Fin 6, (py2Grid j : ℝ) =
      1996 ^ 3 * (4096 : ℝ) ^ 10 * nsq (Y j) := by
    intro j
    have hgrid := getGrid_B2Grid (PEGrid j) (PEGrid_supp4 j)
    have hB2_sm : B2Approx (fun p => 1996 * projW (EReal j) p) =
        fun p => 1996 * B2Approx (projW (EReal j)) p := by
      unfold B2Approx
      have hS_sm : ∀ (g : ℤ × ℤ → ℝ), SApprox (fun p => 1996 * g p) = fun p => 1996 * SApprox g p :=
        fun g => by ext p; simp only [SApprox]; ring
      have hT_sm : ∀ (g : ℤ × ℤ → ℝ), TApprox (fun p => 1996 * g p) = fun p => 1996 * TApprox g p :=
        fun g => by ext p; simp only [TApprox]; ring
      rw [hS_sm, L_smul, hT_sm, L_smul, hT_sm, L_smul, hT_sm, L_smul, hS_sm]
    have hYgrid : (fun p => (getGrid (B2Grid (PEGrid j)) p : ℝ)) =
        fun p => ((4096 : ℝ) ^ 5 * 1996) * B2Approx (projW (EReal j)) p := by
      rw [hgrid, hpe j, hB2_sm]; ext p; ring
    have hfs : FinSupp (B2Approx (projW (EReal j))) := (EReal_finSupp j).projW.B2Approx
    unfold py2Grid
    push_cast
    rw [nsqGrid_eq, ipGrid_eq, hYgrid]
    change 1996 * nsq (fun p => ((4096 : ℝ) ^ 5 * 1996) * B2Approx (projW (EReal j)) p) -
        (ip wReal (fun p => ((4096 : ℝ) ^ 5 * 1996) * B2Approx (projW (EReal j)) p)) ^ 2 = _
    rw [nsq_smul _ hfs, ip_smul_right _ wReal_finSupp]
    rw [show nsq (Y j) = nsq (B2Approx (projW (EReal j))) -
        (ip wReal (B2Approx (projW (EReal j)))) ^ 2 / 1996 from nsq_projW hfs]
    ring
  have hhs : (∑ j : Fin 6, nsq (Y j) / orbSize j) ≤ (17 / 100 : ℝ) ^ 2 := by
    have hcert : 10000 * (8 * (py2Grid 0 : ℝ) + 2 * (py2Grid 1 : ℝ) + 2 * (py2Grid 2 : ℝ) +
        (py2Grid 3 : ℝ) + 2 * (py2Grid 4 : ℝ) + (py2Grid 5 : ℝ)) ≤
        17 ^ 2 * 8 * 1996 ^ 3 * (4096 : ℝ) ^ 10 := by
      exact_mod_cast cert_hs
    simp_rw [hY_eq] at hcert
    rw [Fin.sum_univ_six]
    change nsq (Y 0) / 1 + nsq (Y 1) / 4 + nsq (Y 2) / 4 + nsq (Y 3) / 8 + nsq (Y 4) / 4 +
      nsq (Y 5) / 8 ≤ (17 / 100 : ℝ) ^ 2
    have hpos : (0 : ℝ) < 1996 ^ 3 * (4096 : ℝ) ^ 10 := by positivity
    nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 6 => |v (repPt j)| * Real.sqrt (orbSize j))
    (fun j : Fin 6 => nrm (Y j) / Real.sqrt (orbSize j))
  have hprod : (∑ j : Fin 6, |v (repPt j)| * nrm (Y j)) =
      ∑ j : Fin 6, (|v (repPt j)| * Real.sqrt (orbSize j)) * (nrm (Y j) / Real.sqrt (orbSize j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have ho : 0 < Real.sqrt (orbSize j) := by
      fin_cases j <;> simp only [orbSize] <;> positivity
    field_simp
  have hleft : (∑ j : Fin 6, (|v (repPt j)| * Real.sqrt (orbSize j)) ^ 2) = nsq (corePart v) := by
    rw [nsq_corePart hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ho : 0 ≤ orbSize j := by fin_cases j <;> simp only [orbSize] <;> positivity
    rw [mul_pow, sq_abs, Real.sq_sqrt ho]
  have hright : (∑ j : Fin 6, (nrm (Y j) / Real.sqrt (orbSize j)) ^ 2) =
      ∑ j : Fin 6, nsq (Y j) / orbSize j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have ho : 0 ≤ orbSize j := by fin_cases j <;> simp only [orbSize] <;> positivity
    rw [div_pow, nrm_sq (hY_fs j), Real.sq_sqrt ho]
  rw [hproj_sum]
  have hsq_le : (∑ j : Fin 6, |v (repPt j)| * nrm (Y j)) ^ 2 ≤
      ((17 / 100 : ℝ) * nrm (corePart v)) ^ 2 := by
    rw [hprod]
    calc
      (∑ j : Fin 6, (|v (repPt j)| * Real.sqrt (orbSize j)) * (nrm (Y j) / Real.sqrt (orbSize j))) ^ 2
          ≤ nsq (corePart v) * (∑ j : Fin 6, nsq (Y j) / orbSize j) := by
            rw [← hleft, ← hright]; exact hcs
      _ ≤ nsq (corePart v) * (17 / 100 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hhs (nsq_nonneg hcore_fs)
      _ = ((17 / 100 : ℝ) * nrm (corePart v)) ^ 2 := by
            rw [mul_pow, nrm_sq hcore_fs]; ring
  have hsum_nn : 0 ≤ ∑ j : Fin 6, |v (repPt j)| * nrm (Y j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (nrm_nonneg _)
  have hsum_le : (∑ j : Fin 6, |v (repPt j)| * nrm (Y j)) ≤ (17 / 100 : ℝ) * nrm (corePart v) := by
    nlinarith [nrm_nonneg (corePart v)]
  exact le_trans htri hsum_le

private lemma op_bound_sym {r : ℤ × ℤ → ℝ} (hr : FinSupp r) (hsym : IsSym r)
    (horth : ip wReal r = 0) :
    nrm (projW (B2 r)) ≤ (38 / 100 : ℝ) * nrm r := by
  set rc := corePart r
  set rt : ℤ × ℤ → ℝ := fun p => r p - rc p
  have hrc_core : ∀ p, 25 ≤ p.1 ^ 2 + p.2 ^ 2 → rc p = 0 := fun p hp => by
    unfold rc corePart; rw [if_neg (not_lt_of_ge hp)]
  have hrc_supp : SuppIn 4 rc := fun p hp => by
    apply hrc_core p; by_contra hlt
    have ⟨_, hx, hy⟩ := core_l1_bound p.1 p.2 (lt_of_not_ge hlt)
    rw [abs_le] at hx hy; apply hp; rw [mem_box_iff]; omega
  have hrc_fs : FinSupp rc := ⟨4, hrc_supp⟩
  have hrt_fs : FinSupp rt := hr.sub hrc_fs
  have hrt_tail : ∀ p, p.1 ^ 2 + p.2 ^ 2 < 25 → rt p = 0 := fun p hp => by
    simp [rt, rc, corePart, hp]
  have horth_rt : ip wReal rt = 0 := by
    rw [ip_eq_sum_left wReal_supp4]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 25
    · rw [hrt_tail p hp, mul_zero]
    · rw [wReal_core p (le_of_not_gt hp), zero_mul]
  have horth_rc : ip wReal rc = 0 := by
    have hsplit : r = fun p => rc p + rt p := by ext p; simp [rt]
    have := ip_add_right (u := wReal) (v₁ := rc) (v₂ := rt) wReal_finSupp
    rw [← hsplit, horth, horth_rt, add_zero] at this
    exact this.symm
  have hpyth : nsq r = nsq rc + nsq rt := by
    have hsplit : r = fun p => rc p + rt p := by ext p; simp [rt]
    have hcr : ip rc rt = 0 := by
      rw [ip_eq_sum_left hrc_supp]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 25
      · rw [hrt_tail p hp, mul_zero]
      · rw [hrc_core p (le_of_not_gt hp), zero_mul]
    rw [hsplit, nsq_add hrc_fs hrt_fs, hcr]; ring
  have hcore_bd : nrm (projW (B2 rc)) ≤ (21 / 100 : ℝ) * nrm rc := by
    have hsplit : projW (B2 rc) =
        fun p => projW (B2Approx rc) p + projW (fun q => B2 rc q - B2Approx rc q) p := by
      rw [← projW_add hrc_fs.B2Approx (hrc_fs.B2.sub hrc_fs.B2Approx)]
      congr 1; ext p; ring
    rw [hsplit]
    calc
      nrm (fun p => projW (B2Approx rc) p + projW (fun q => B2 rc q - B2Approx rc q) p)
          ≤ nrm (projW (B2Approx rc)) + nrm (projW (fun q => B2 rc q - B2Approx rc q)) :=
            nrm_add_le hrc_fs.B2Approx.projW (hrc_fs.B2.sub hrc_fs.B2Approx).projW
      _ ≤ (17 / 100 : ℝ) * nrm rc + nrm (fun q => B2 rc q - B2Approx rc q) :=
            add_le_add (nrm_projW_B2Approx_core hsym horth_rc)
              (nrm_projW_le (hrc_fs.B2.sub hrc_fs.B2Approx))
      _ ≤ (17 / 100 : ℝ) * nrm rc + (160 / 4096 : ℝ) * nrm rc :=
            add_le_add le_rfl (nrm_B2_sub_B2Approx hrc_core)
      _ ≤ (21 / 100 : ℝ) * nrm rc := by linarith [nrm_nonneg rc]
  have htail_bd : nrm (projW (B2 rt)) ≤ (31 / 100 : ℝ) * nrm rt :=
    le_trans (nrm_projW_le hrt_fs.B2) (nrm_B2_tail hrt_fs hrt_tail)
  have hr_split : projW (B2 r) = fun p => projW (B2 rc) p + projW (B2 rt) p := by
    have h1 : r = fun p => rc p + rt p := by ext p; simp [rt]
    rw [h1, B2_add, projW_add hrc_fs.B2 hrt_fs.B2]
  rw [hr_split]
  have hsum := le_trans (nrm_add_le hrc_fs.B2.projW hrt_fs.B2.projW) (add_le_add hcore_bd htail_bd)
  have hcs : ((21 / 100 : ℝ) * nrm rc + (31 / 100 : ℝ) * nrm rt) ^ 2 ≤
      ((38 / 100 : ℝ) * nrm r) ^ 2 := by
    rw [mul_pow, nrm_sq hr, hpyth]
    have hc := nrm_sq hrc_fs
    have ht := nrm_sq hrt_fs
    nlinarith [sq_nonneg ((31 / 100 : ℝ) * nrm rc - (21 / 100 : ℝ) * nrm rt)]
  have hfinal : (21 / 100 : ℝ) * nrm rc + (31 / 100 : ℝ) * nrm rt ≤ (38 / 100 : ℝ) * nrm r := by
    nlinarith [nrm_nonneg rc, nrm_nonneg rt, nrm_nonneg r]
  exact le_trans hsum hfinal

private lemma isSym_wReal : IsSym wReal := by
  have h0 : ∀ j : Fin 6, IsSym (EReal j) := by
    intro j
    have h1 : ∀ p ∈ box 4, (¬ Even (p.1 + p.2) → getGrid (EGrid j) p = 0) ∧
        getGrid (EGrid j) (-p.2, p.1) = getGrid (EGrid j) p ∧
        getGrid (EGrid j) (-p.1, p.2) = (if Even p.2 then 1 else -1) * getGrid (EGrid j) p ∧
        getGrid (EGrid j) (p.1, -p.2) = (if Even p.2 then 1 else -1) * getGrid (EGrid j) p := by
      revert j; decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hodd
      by_cases h4 : (x, y) ∈ box 4
      · simp [EReal, (h1 (x, y) h4).1 hodd]
      · simp [EReal, EGrid_supp4 j (x, y) h4]
    · intro x y
      by_cases h4 : (x, y) ∈ box 4
      · unfold EReal; exact_mod_cast (h1 (x, y) h4).2.1
      · have h4' : (-y, x) ∉ box 4 := fun h => h4 (by rw [mem_box_iff] at h ⊢; omega)
        simp [EReal, EGrid_supp4 j (x, y) h4, EGrid_supp4 j (-y, x) h4']
    · intro x y
      by_cases h4 : (x, y) ∈ box 4
      · have := (h1 (x, y) h4).2.2.1
        unfold EReal; split_ifs with hy
        · simp only [hy, ↓reduceIte, one_mul] at this ⊢; exact_mod_cast this
        · simp only [hy, ↓reduceIte, neg_one_mul] at this ⊢; exact_mod_cast this
      · have h4' : (-x, y) ∉ box 4 := fun h => h4 (by rw [mem_box_iff] at h ⊢; omega)
        simp [EReal, EGrid_supp4 j (x, y) h4, EGrid_supp4 j (-x, y) h4']
    · intro x y
      by_cases h4 : (x, y) ∈ box 4
      · have := (h1 (x, y) h4).2.2.2
        unfold EReal; split_ifs with hy
        · simp only [hy, ↓reduceIte, one_mul] at this ⊢; exact_mod_cast this
        · simp only [hy, ↓reduceIte, neg_one_mul] at this ⊢; exact_mod_cast this
      · have h4' : (x, -y) ∉ box 4 := fun h => h4 (by rw [mem_box_iff] at h ⊢; omega)
        simp [EReal, EGrid_supp4 j (x, y) h4, EGrid_supp4 j (x, -y) h4']
  have hw : ∀ p, wReal p = 42 * EReal 0 p - 7 * EReal 1 p + 3 * EReal 2 p := by
    intro p
    by_cases h8 : p ∈ box 8
    · simp only [wReal, EReal, WGrid, EGrid, getGrid_mkGrid17 _ p h8, wFn]; push_cast; ring
    · simp [wReal, EReal, getGrid_out _ p h8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hodd; rw [hw, (h0 0).1 x y hodd, (h0 1).1 x y hodd, (h0 2).1 x y hodd]; ring
  · intro x y; rw [hw, hw, (h0 0).2.1 x y, (h0 1).2.1 x y, (h0 2).2.1 x y]
  · intro x y; rw [hw, hw, (h0 0).2.2.1 x y, (h0 1).2.2.1 x y, (h0 2).2.2.1 x y]; split_ifs <;> ring
  · intro x y; rw [hw, hw, (h0 0).2.2.2 x y, (h0 1).2.2.2 x y, (h0 2).2.2.2 x y]; split_ifs <;> ring

private lemma isSym_projW {v : ℤ × ℤ → ℝ} (hv : IsSym v) : IsSym (projW v) := by
  have hw := isSym_wReal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h; unfold projW; rw [hv.1 x y h, hw.1 x y h]; ring
  · intro x y; unfold projW; rw [hv.2.1 x y, hw.2.1 x y]
  · intro x y; unfold projW; rw [hv.2.2.1 x y, hw.2.2.1 x y]; split_ifs <;> ring
  · intro x y; unfold projW; rw [hv.2.2.2 x y, hw.2.2.2 x y]; split_ifs <;> ring

private noncomputable def alphaOf (v : ℤ × ℤ → ℝ) : ℝ :=
  ip wReal v / Real.sqrt 1996

private lemma cone_step {v : ℤ × ℤ → ℝ} (hv : FinSupp v) (hsym : IsSym v)
    (hcone : nrm (projW v) ≤ (55 / 100 : ℝ) * |alphaOf v|) :
    (14 / 10 : ℝ) * |alphaOf v| ≤ |alphaOf (B2 v)| ∧
      nrm (projW (B2 v)) ≤ (55 / 100 : ℝ) * |alphaOf (B2 v)| := by
  set a : ℝ := ip wReal v / 1996
  set r := projW v
  have hr : FinSupp r := hv.projW
  have hr_sym : IsSym r := isSym_projW hsym
  have hr_orth : ip wReal r = 0 := ip_wReal_projW hv
  have hv_eq : v = fun p => a * wReal p + r p := by ext p; simp [r, projW, a]
  have hB2_eq : B2 v = fun p => a * B2 wReal p + B2 r p := by
    rw [hv_eq, B2_add, B2_smul]
  have hsqrt : Real.sqrt 1996 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1996 : Real.sqrt 1996 ^ 2 = 1996 := Real.sq_sqrt (by norm_num)
  have halpha_eq : alphaOf v = a * Real.sqrt 1996 := by
    unfold alphaOf; simp only [a]
    field_simp
    rw [hsq1996]
  have ha_abs : |a| * nrm wReal = |alphaOf v| := by
    rw [halpha_eq, abs_mul, abs_of_pos hsqrt, nrm_wReal]
  have halpha' : alphaOf (B2 v) =
      (ip wReal (B2 wReal) / 1996) * alphaOf v + ip wReal (B2 r) / Real.sqrt 1996 := by
    unfold alphaOf
    rw [hB2_eq, ip_add_right wReal_finSupp, ip_smul_right a wReal_finSupp]
    simp only [a]
    ring
  have hterm1 : (171 / 100 : ℝ) * |alphaOf v| ≤ |(ip wReal (B2 wReal) / 1996) * alphaOf v| := by
    rw [abs_mul]
    have hmu : (171 / 100 : ℝ) ≤ |ip wReal (B2 wReal) / 1996| := by
      have := mu_bound
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
  have hterm2 : |ip wReal (B2 r) / Real.sqrt 1996| ≤ (53 / 100 : ℝ) * nrm r := by
    rw [abs_div, abs_of_pos hsqrt]
    have he2 := e2_bound hr hr_orth
    rw [nrm_wReal] at he2
    rw [div_le_iff₀ hsqrt]
    linarith
  have halpha_lo : (14 / 10 : ℝ) * |alphaOf v| ≤ |alphaOf (B2 v)| := by
    have htri : |(ip wReal (B2 wReal) / 1996) * alphaOf v| -
        |ip wReal (B2 r) / Real.sqrt 1996| ≤ |alphaOf (B2 v)| := by
      have h1 := abs_add_le (alphaOf (B2 v)) (-(ip wReal (B2 r) / Real.sqrt 1996))
      have hsum : alphaOf (B2 v) + -(ip wReal (B2 r) / Real.sqrt 1996) =
          (ip wReal (B2 wReal) / 1996) * alphaOf v := by linarith [halpha']
      rw [hsum, abs_neg] at h1
      linarith
    linarith [hcone, hterm1, hterm2, abs_nonneg (alphaOf v)]
  have hr'_eq : projW (B2 v) = fun p => a * projW (B2 wReal) p + projW (B2 r) p := by
    rw [hB2_eq, projW_add (wReal_finSupp.B2.smul a) hr.B2, projW_smul a wReal_finSupp.B2]
  have hr'_bd : nrm (projW (B2 v)) ≤ (53 / 100 : ℝ) * |alphaOf v| + (38 / 100 : ℝ) * nrm r := by
    rw [hr'_eq]
    have h1 := nrm_add_le (wReal_finSupp.B2.projW.smul a) hr.B2.projW
    rw [nrm_smul a wReal_finSupp.B2.projW] at h1
    have h2 : |a| * nrm (projW (B2 wReal)) ≤ (53 / 100 : ℝ) * |alphaOf v| := by
      calc |a| * nrm (projW (B2 wReal)) ≤ |a| * ((53 / 100 : ℝ) * nrm wReal) :=
            mul_le_mul_of_nonneg_left e1_bound (abs_nonneg a)
        _ = (53 / 100 : ℝ) * (|a| * nrm wReal) := by ring
        _ = (53 / 100 : ℝ) * |alphaOf v| := by rw [ha_abs]
    have h3 := op_bound_sym hr hr_sym hr_orth
    linarith
  refine ⟨halpha_lo, ?_⟩
  linarith [hcone, hr'_bd, halpha_lo, abs_nonneg (alphaOf v)]

private lemma d0_base :
    (9 / 10 : ℝ) ≤ |alphaOf d0| ∧ nrm (projW d0) ≤ (55 / 100 : ℝ) * |alphaOf d0| := by
  have hfs : FinSupp d0 := ⟨0, suppIn_d0⟩
  have hip : ip wReal d0 = 42 := by
    rw [ip_eq_sum_right suppIn_d0]
    have hbox0 : box 0 = {(0, 0)} := by decide
    rw [hbox0, Finset.sum_singleton]
    have hw0 : wReal (0, 0) = 42 := by
      unfold wReal WGrid
      rw [getGrid_mkGrid17 _ (0, 0) (by rw [mem_box_iff]; omega)]
      have hw0_int : wFn (0, 0) = 42 := by decide
      rw [hw0_int]; norm_num
    rw [hw0]; simp [d0]
  have hnsq_d0 : nsq d0 = 1 := by
    rw [nsq_eq_sum suppIn_d0]
    have hbox0 : box 0 = {(0, 0)} := by decide
    rw [hbox0, Finset.sum_singleton]; simp [d0]
  have hsqrt : Real.sqrt 1996 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1996 : Real.sqrt 1996 ^ 2 = 1996 := Real.sq_sqrt (by norm_num)
  have halpha : alphaOf d0 = 42 / Real.sqrt 1996 := by unfold alphaOf; rw [hip]
  have halpha_pos : 0 < alphaOf d0 := by rw [halpha]; positivity
  have halpha_lo : (9 / 10 : ℝ) ≤ |alphaOf d0| := by
    rw [abs_of_pos halpha_pos, halpha, le_div_iff₀ hsqrt]
    nlinarith [hsq1996, hsqrt]
  have hr_sq : nsq (projW d0) = 232 / 1996 := by
    rw [nsq_projW hfs, hnsq_d0, hip]; norm_num
  have hcone : nrm (projW d0) ≤ (55 / 100 : ℝ) * |alphaOf d0| := by
    rw [abs_of_pos halpha_pos]
    have hsq : (nrm (projW d0)) ^ 2 ≤ ((55 / 100 : ℝ) * alphaOf d0) ^ 2 := by
      rw [nrm_sq hfs.projW, hr_sq, halpha, mul_pow, div_pow, div_pow, hsq1996]
      norm_num
    nlinarith [nrm_nonneg (projW d0), halpha_pos]
  exact ⟨halpha_lo, hcone⟩

private lemma cone_induction (m : ℕ) :
    (9 / 10 : ℝ) ≤ |alphaOf (B2^[m] d0)| ∧
      nrm (projW (B2^[m] d0)) ≤ (55 / 100 : ℝ) * |alphaOf (B2^[m] d0)| := by
  induction m with
  | zero => exact d0_base
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfs : FinSupp (B2^[m] d0) := by
      rw [← iter_B_two_mul]; exact ⟨2 * (2 * m), suppIn_iter_B (2 * m)⟩
    have hstep := cone_step hfs (isSym_iter_B2 m) ih.2
    exact ⟨by linarith [ih.1, hstep.1], hstep.2⟩

private lemma beta_even_ge (m : ℕ) :
    (3 / 10 : ℝ) ≤ OMA.S_mo_374425.beta (2 * m) := by
  have hle := abs_origin_le_beta (2 * m)
  rw [iter_B_two_mul] at hle
  set v := B2^[m] d0
  have hfs : FinSupp v := by
    change FinSupp (B2^[m] d0)
    rw [← iter_B_two_mul]; exact ⟨2 * (2 * m), suppIn_iter_B (2 * m)⟩
  obtain ⟨ha, hr⟩ := cone_induction m
  have hw0 : wReal (0, 0) = 42 := by
    unfold wReal WGrid
    rw [getGrid_mkGrid17 _ (0, 0) (by rw [mem_box_iff]; omega)]
    have hw0_int : wFn (0, 0) = 42 := by decide
    rw [hw0_int]; norm_num
  have hsqrt : Real.sqrt 1996 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1996 : Real.sqrt 1996 ^ 2 = 1996 := Real.sq_sqrt (by norm_num)
  have hv0 : v (0, 0) = (42 / Real.sqrt 1996) * alphaOf v + projW v (0, 0) := by
    unfold projW alphaOf
    rw [hw0]
    field_simp
    rw [hsq1996]
    ring
  have hr0 : |projW v (0, 0)| ≤ nrm (projW v) := abs_le_nrm hfs.projW (0, 0)
  have htri : (42 / Real.sqrt 1996) * |alphaOf v| - |projW v (0, 0)| ≤ |v (0, 0)| := by
    have h1 := abs_add_le (v (0, 0)) (-(projW v (0, 0)))
    have hsum : v (0, 0) + -(projW v (0, 0)) = (42 / Real.sqrt 1996) * alphaOf v := by
      linarith [hv0]
    rw [hsum, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 42 / Real.sqrt 1996)] at h1
    linarith
  have h42 : (9 / 10 : ℝ) ≤ 42 / Real.sqrt 1996 := by
    rw [le_div_iff₀ hsqrt]
    nlinarith [hsq1996, hsqrt]
  have hbd : (3 / 10 : ℝ) ≤ |v (0, 0)| := by
    nlinarith [h42, hr, hr0, ha, htri, abs_nonneg (alphaOf v)]
  linarith

private lemma beta_zero_eq_one : OMA.S_mo_374425.beta 0 = 1 := by
  rw [beta_eq_nrm]
  simp only [Function.iterate_zero, id_eq]
  have hS : S d0 = d0 := by
    ext p; unfold S d0; split_ifs with hp
    · subst hp; simp [wgt_zero]
    · simp
  rw [hS]
  unfold nrm
  rw [nsq_eq_sum suppIn_d0]
  have hbox0 : box 0 = {(0, 0)} := by decide
  rw [hbox0, Finset.sum_singleton]
  simp [d0]

end MO374425

theorem OMA.solution : type_of% @OMA.S_mo_374425.main := by
  refine ⟨3 / 80, by norm_num, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, MO374425.beta_zero_eq_one]
  · have hpow : (3 / 80 : ℝ) ^ k ≤ 3 / 80 := by
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, pow_succ]
      have hle1 : (3 / 80 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk2 : k = 2 * m := by omega
      rw [hk2] at hpow ⊢
      have := MO374425.beta_even_ge m
      linarith
    · rw [hm] at hpow ⊢
      have hsucc := MO374425.beta_succ_le (2 * m + 1)
      have hev := MO374425.beta_even_ge (m + 1)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hsucc
      linarith

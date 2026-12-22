import OMAReductions.R_mo_33411_R1

/-!
# Proof of `mo-33411.R1.H1`

Proves that for all sufficiently large `n`, there exist positive integers `a, d` with
`2 * a < d`, `d * d < n + a ^ 2`, and `d ∣ n + a ^ 2`, via Gauss reduction of positive
definite binary quadratic forms of discriminant `-4n`, the divisor-sum representation
formula, the hyperbola method, Estermann's lemma (1948), and Siegel's ineffective lower
bound (1935) on `L(1, χ)` for non-principal real primitive Dirichlet characters.

Credit: reduction `mo-33411.R1` and MathOverflow 33411 (@petepp2); proof follows
Estermann (1948) and Siegel (1935).
-/

-- ===== ClassBound.lean =====

/-!
# Binary quadratic form class number lower bound for `-4n`

Proves (completely elementarily, with no class-group or Dedekind zeta API):
1. `Red n`: the finite set of reduced positive-definite binary quadratic forms
   `a x² + 2 b x y + c y²` with `a c - b² = n`, `a > 0`, `|2 b| ≤ a ≤ c`.
2. Every positive-definite form of determinant `n` reduces under `SL₂(ℤ)`.
3. Any non-boundary form in `Red n` yields `(a₀, d)` with `0 < a₀`, `2 a₀ < d`,
   `d² < n + a₀²`, `d ∣ n + a₀²`.
4. At most `5 * n.divisors.card` forms in `Red n` are boundary forms.
5. Ellipse lattice point upper bound: for every `Q ∈ Red n` and `X ≥ 1`,
   `#{(x, y) ∈ ℤ² : Q.eval x y ≤ X} ≤ Real.pi * X / Real.sqrt n + 7 * Real.sqrt X`.
6. Representation lower bound: for every `n ≥ 1` and `m ≥ 1` with `m.Coprime (2 * n)`,
   `2 * ∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d ≤ ∑ Q ∈ Red n, #{(x, y) : Q.eval x y = m}`.
-/

namespace MO33411.ClassBound

/-- A binary quadratic form `a x² + 2 b x y + c y²` represented by `(a, b, c)`. -/
structure BQF where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

lemma BQF.ext {Q₁ Q₂ : BQF} (ha : Q₁.a = Q₂.a) (hb : Q₁.b = Q₂.b) (hc : Q₁.c = Q₂.c) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; dsimp only at ha hb hc; subst ha hb hc; rfl

def BQF.eval (Q : BQF) (x y : ℤ) : ℤ :=
  Q.a * x ^ 2 + 2 * Q.b * x * y + Q.c * y ^ 2

def BQF.det (Q : BQF) : ℤ := Q.a * Q.c - Q.b ^ 2

def BQF.IsReduced (Q : BQF) (n : ℕ) : Prop :=
  0 < Q.a ∧ Q.det = (n : ℤ) ∧ |2 * Q.b| ≤ Q.a ∧ Q.a ≤ Q.c

/-- An `SL₂(ℤ)` matrix `[[p, q], [r, s]]` with `p * s - q * r = 1`. -/
structure SL2 where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  det_eq : p * s - q * r = 1

lemma SL2.ext {g₁ g₂ : SL2} (hp : g₁.p = g₂.p) (hq : g₁.q = g₂.q) (hr : g₁.r = g₂.r) (hs : g₁.s = g₂.s) :
    g₁ = g₂ := by
  cases g₁; cases g₂; dsimp only at hp hq hr hs; subst hp hq hr hs; rfl

def SL2.mul (g₁ g₂ : SL2) : SL2 where
  p := g₁.p * g₂.p + g₁.q * g₂.r
  q := g₁.p * g₂.q + g₁.q * g₂.s
  r := g₁.r * g₂.p + g₁.s * g₂.r
  s := g₁.r * g₂.q + g₁.s * g₂.s
  det_eq := by
    have h1 := g₁.det_eq; have h2 := g₂.det_eq
    calc (g₁.p * g₂.p + g₁.q * g₂.r) * (g₁.r * g₂.q + g₁.s * g₂.s) -
          (g₁.p * g₂.q + g₁.q * g₂.s) * (g₁.r * g₂.p + g₁.s * g₂.r)
        = (g₁.p * g₁.s - g₁.q * g₁.r) * (g₂.p * g₂.s - g₂.q * g₂.r) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1

def SL2.inv (g : SL2) : SL2 where
  p := g.s
  q := -g.q
  r := -g.r
  s := g.p
  det_eq := by linarith [g.det_eq]

def SL2.act (g : SL2) (v : ℤ × ℤ) : ℤ × ℤ :=
  (g.p * v.1 + g.q * v.2, g.r * v.1 + g.s * v.2)

lemma SL2.act_mul (g₁ g₂ : SL2) (v : ℤ × ℤ) :
    (g₁.mul g₂).act v = g₁.act (g₂.act v) := by
  ext <;> simp [SL2.act, SL2.mul] <;> ring

lemma SL2.act_inv_left (g : SL2) (v : ℤ × ℤ) :
    g.inv.act (g.act v) = v := by
  have h := g.det_eq
  ext
  · simp [SL2.act, SL2.inv]; linear_combination v.1 * h
  · simp [SL2.act, SL2.inv]; linear_combination v.2 * h

lemma SL2.act_inv_right (g : SL2) (v : ℤ × ℤ) :
    g.act (g.inv.act v) = v := by
  have h := g.det_eq
  ext
  · simp [SL2.act, SL2.inv]; linear_combination v.1 * h
  · simp [SL2.act, SL2.inv]; linear_combination v.2 * h

def BQF.comp (Q : BQF) (g : SL2) : BQF where
  a := Q.a * g.p ^ 2 + 2 * Q.b * g.p * g.r + Q.c * g.r ^ 2
  b := Q.a * g.p * g.q + Q.b * (g.p * g.s + g.q * g.r) + Q.c * g.r * g.s
  c := Q.a * g.q ^ 2 + 2 * Q.b * g.q * g.s + Q.c * g.s ^ 2

lemma BQF.comp_eval (Q : BQF) (g : SL2) (v : ℤ × ℤ) :
    (Q.comp g).eval v.1 v.2 = Q.eval (g.act v).1 (g.act v).2 := by
  simp [BQF.comp, BQF.eval, SL2.act]; ring

lemma BQF.comp_det (Q : BQF) (g : SL2) : (Q.comp g).det = Q.det := by
  have h := g.det_eq
  have : (Q.comp g).det = Q.det * (g.p * g.s - g.q * g.r) ^ 2 := by
    simp [BQF.comp, BQF.det]; ring
  rw [this, h]; ring

lemma BQF.comp_mul (Q : BQF) (g₁ g₂ : SL2) :
    Q.comp (g₁.mul g₂) = (Q.comp g₁).comp g₂ := by
  apply BQF.ext <;> simp [BQF.comp, SL2.mul] <;> ring

lemma BQF.comp_inv (Q : BQF) (g : SL2) :
    (Q.comp g).comp g.inv = Q := by
  rw [← BQF.comp_mul]
  have h := g.det_eq
  have heq : g.mul g.inv = ⟨1, 0, 0, 1, by norm_num⟩ := by
    apply SL2.ext <;> simp [SL2.mul, SL2.inv] <;> linarith
  rw [heq]; apply BQF.ext <;> simp [BQF.comp]

lemma BQF.pos_of_det_pos {Q : BQF} {n : ℕ} (hn : 0 < n) (ha : 0 < Q.a) (hd : Q.det = n)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < Q.eval x y := by
  have hmul : Q.a * Q.eval x y = (Q.a * x + Q.b * y) ^ 2 + (n : ℤ) * y ^ 2 := by
    simp only [BQF.eval, BQF.det] at hd ⊢
    linear_combination y ^ 2 * hd
  have hpos : 0 < Q.a * Q.eval x y := by
    rw [hmul]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := hxy.resolve_right (by simp [hy])
      subst hy; simp; positivity
    · have : (0 : ℤ) < (n : ℤ) * y ^ 2 := by positivity
      nlinarith [sq_nonneg (Q.a * x + Q.b * y)]
  nlinarith

/-- Gauss reduction: every positive-definite form of determinant `n > 0` reduces under `SL₂(ℤ)`. -/
lemma exists_reduce {n : ℕ} (hn : 0 < n) (Q : BQF) (ha : 0 < Q.a) (hd : Q.det = n) :
    ∃ g : SL2, (Q.comp g).IsReduced n := by
  suffices h : ∀ k : ℕ, ∀ R : BQF, R.a.toNat = k → 0 < R.a → R.det = n →
      ∃ g : SL2, (R.comp g).IsReduced n from h Q.a.toNat Q rfl ha hd
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro R hk hRa hRd
    by_cases hca : R.c < R.a
    · let S : SL2 := ⟨0, -1, 1, 0, by norm_num⟩
      have hRSa : (R.comp S).a = R.c := by simp [BQF.comp, S]
      have hRc_pos : 0 < R.c := by
        have := R.pos_of_det_pos hn hRa hRd (x := 0) (y := 1) (Or.inr one_ne_zero)
        simpa [BQF.eval] using this
      obtain ⟨g, hg⟩ := ih (R.comp S).a.toNat (by rw [hRSa]; omega) (R.comp S) rfl (hRSa ▸ hRc_pos)
        (by rw [BQF.comp_det, hRd])
      exact ⟨S.mul g, by rwa [BQF.comp_mul]⟩
    · have hac : R.a ≤ R.c := not_lt.mp hca
      by_cases hb : |2 * R.b| ≤ R.a
      · exact ⟨⟨1, 0, 0, 1, by norm_num⟩, by
          have : R.comp ⟨1, 0, 0, 1, by norm_num⟩ = R := by apply BQF.ext <;> simp [BQF.comp]
          rw [this]; exact ⟨hRa, hRd, hb, hac⟩⟩
      · let q : ℤ := (2 * R.b + R.a) / (2 * R.a)
        let T : SL2 := ⟨1, -q, 0, 1, by norm_num⟩
        have hTa : (R.comp T).a = R.a := by simp [BQF.comp, T]
        have hTb : (R.comp T).b = R.b - q * R.a := by simp [BQF.comp, T]; ring
        have hTbd : |2 * (R.comp T).b| ≤ R.a := by
          rw [hTb]
          have hdiv : 2 * R.a * q + (2 * R.b + R.a) % (2 * R.a) = 2 * R.b + R.a :=
            Int.mul_ediv_add_emod (2 * R.b + R.a) (2 * R.a)
          have h0 : 0 ≤ (2 * R.b + R.a) % (2 * R.a) := Int.emod_nonneg _ (by omega)
          have h1 : (2 * R.b + R.a) % (2 * R.a) < 2 * R.a := Int.emod_lt_of_pos _ (by omega)
          have heq : 2 * (R.b - q * R.a) = (2 * R.b + R.a) % (2 * R.a) - R.a := by linarith
          rw [heq, abs_le]; constructor <;> omega
        by_cases hca' : (R.comp T).c < (R.comp T).a
        · let S : SL2 := ⟨0, -1, 1, 0, by norm_num⟩
          have hTSa : ((R.comp T).comp S).a = (R.comp T).c := by simp [BQF.comp, S]
          have hTc_pos : 0 < (R.comp T).c := by
            have := (R.comp T).pos_of_det_pos hn (hTa ▸ hRa) (by rw [BQF.comp_det, hRd])
              (x := 0) (y := 1) (Or.inr one_ne_zero)
            simpa [BQF.eval] using this
          obtain ⟨g, hg⟩ := ih ((R.comp T).comp S).a.toNat (by rw [hTSa]; rw [hTa] at hca'; omega)
            ((R.comp T).comp S) rfl (hTSa ▸ hTc_pos) (by rw [BQF.comp_det, BQF.comp_det, hRd])
          exact ⟨(T.mul S).mul g, by rwa [BQF.comp_mul, BQF.comp_mul]⟩
        · exact ⟨T, hTa ▸ hRa, by rw [BQF.comp_det, hRd], hTa ▸ hTbd, not_lt.mp hca'⟩

open Classical in
/-- The finite set of reduced forms of determinant `n`. -/
noncomputable def Red (n : ℕ) : Finset BQF :=
  ((Finset.Icc (1 : ℤ) (2 * n)).product
    ((Finset.Icc (-(n : ℤ)) n).product (Finset.Icc (1 : ℤ) (2 * n)))).image
    (fun t => ⟨t.1, t.2.1, t.2.2⟩)
  |>.filter (fun Q => Q.IsReduced n)

lemma mem_Red_iff {n : ℕ} (hn : 0 < n) {Q : BQF} : Q ∈ Red n ↔ Q.IsReduced n := by
  simp only [Red, Finset.mem_filter, Finset.mem_image]
  constructor
  · exact And.right
  · intro hQ
    have ha_sq : Q.a ^ 2 ≤ 4 * (n : ℤ) := by
      have h1 : (2 * Q.b) ^ 2 ≤ Q.a ^ 2 := by
        have := sq_le_sq.mpr (show |2 * Q.b| ≤ |Q.a| by rw [abs_of_pos hQ.1]; exact hQ.2.2.1)
        simpa [pow_two] using this
      have h2 : Q.a ^ 2 ≤ Q.a * Q.c := by nlinarith [hQ.1, hQ.2.2.2]
      have h3 : Q.a * Q.c - Q.b ^ 2 = n := hQ.2.1
      nlinarith
    refine ⟨⟨(Q.a, Q.b, Q.c), ?_, rfl⟩, hQ⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hQ.1, ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩⟩
    · nlinarith [hQ.1]
    · have := (abs_le.mp hQ.2.2.1).1; nlinarith [hQ.1]
    · have := (abs_le.mp hQ.2.2.1).2; nlinarith [hQ.1]
    · nlinarith [hQ.1, hQ.2.2.2]
    · have h3 : Q.a * Q.c = n + Q.b ^ 2 := by have := hQ.2.1; simp [BQF.det] at this; linarith
      have hb_sq : 4 * Q.b ^ 2 ≤ Q.a ^ 2 := by
        have := sq_le_sq.mpr (show |2 * Q.b| ≤ |Q.a| by rw [abs_of_pos hQ.1]; exact hQ.2.2.1)
        nlinarith
      have h4 : 4 * Q.a * Q.c ≤ 4 * n + Q.a ^ 2 := by linarith
      have h6 : 4 * Q.c ≤ 4 * n + Q.a := by nlinarith [hQ.1]
      nlinarith [hQ.1]

/-- A non-boundary reduced form gives a witness for `mo-33411.R1.H1`. -/
lemma witness_of_strict_reduced {n : ℕ} {Q : BQF} (hQ : Q.IsReduced n)
    (hb0 : Q.b ≠ 0) (hba : |2 * Q.b| < Q.a) (hac : Q.a < Q.c) :
    ∃ a d : ℕ, 0 < a ∧ 2 * a < d ∧ d * d < n + a ^ 2 ∧ d ∣ n + a ^ 2 := by
  have hdet : Q.a * Q.c = (n : ℤ) + Q.b ^ 2 := by have := hQ.2.1; simp [BQF.det] at this; linarith
  refine ⟨Q.b.natAbs, Q.a.natAbs, Int.natAbs_pos.mpr hb0, ?_, ?_, ?_⟩
  · zify; rw [abs_of_pos hQ.1]; exact_mod_cast (by simpa [abs_mul] using hba)
  · zify; rw [abs_of_pos hQ.1, sq_abs, ← hdet]; nlinarith [hQ.1, hac]
  · rw [← Int.natCast_dvd_natCast]; push_cast; rw [abs_of_pos hQ.1, sq_abs, ← hdet]
    exact dvd_mul_right Q.a Q.c

open Classical in
/-- At most `5 * n.divisors.card` reduced forms lie on the boundary. -/
lemma card_boundary_le {n : ℕ} (hn : 0 < n) :
    ((Red n).filter (fun Q => Q.b = 0 ∨ |2 * Q.b| = Q.a ∨ Q.a = Q.c)).card ≤
      5 * n.divisors.card := by
  let S0 := (Red n).filter (fun Q => Q.b = 0)
  let S1 := (Red n).filter (fun Q => 2 * Q.b = Q.a)
  let S2 := (Red n).filter (fun Q => 2 * Q.b = -Q.a)
  let S3 := (Red n).filter (fun Q => Q.a = Q.c ∧ 0 ≤ Q.b)
  let S4 := (Red n).filter (fun Q => Q.a = Q.c ∧ Q.b < 0)
  have hsub : (Red n).filter (fun Q => Q.b = 0 ∨ |2 * Q.b| = Q.a ∨ Q.a = Q.c) ⊆
      S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_union, S0, S1, S2, S3, S4] at hQ ⊢
    rcases hQ.2 with hb | hba | hac
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hQ.1, hb⟩)))
    · rcases abs_cases (2 * Q.b) with ⟨he, _⟩ | ⟨he, _⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ.1, by linarith⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hQ.1, by linarith⟩))
    · by_cases hb : 0 ≤ Q.b
      · exact Or.inl (Or.inr ⟨hQ.1, hac, hb⟩)
      · exact Or.inr ⟨hQ.1, hac, not_le.mp hb⟩
  have hc0 : S0.card ≤ n.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun Q => Q.a.natAbs) ?_ ?_
    · intro Q hQ
      simp only [S0, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at hQ ⊢
      rw [Nat.mem_divisors]
      refine ⟨?_, hn.ne'⟩
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, abs_of_pos hQ.1.1]
      exact ⟨Q.c, by have := hQ.1.2.1; simp [BQF.det, hQ.2] at this; linarith⟩
    · intro Q₁ h1 Q₂ h2 heq
      simp only [S0, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at h1 h2
      have ha : Q₁.a = Q₂.a := by
        have := congrArg (fun k : ℕ => (k : ℤ)) heq
        simpa [abs_of_pos h1.1.1, abs_of_pos h2.1.1] using this
      have hb : Q₁.b = Q₂.b := by rw [h1.2, h2.2]
      have hc : Q₁.c = Q₂.c := by
        have d1 := h1.1.2.1; have d2 := h2.1.2.1
        simp [BQF.det, h1.2, h2.2] at d1 d2
        rw [ha] at d1; exact mul_left_cancel₀ h2.1.1.ne' (d1.trans d2.symm)
      exact BQF.ext ha hb hc
  have hc1 : S1.card ≤ n.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun Q => Q.b.natAbs) ?_ ?_
    · intro Q hQ
      simp only [S1, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at hQ ⊢
      have hbpos : 0 < Q.b := by linarith [hQ.1.1, hQ.2]
      rw [Nat.mem_divisors]
      refine ⟨?_, hn.ne'⟩
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, abs_of_pos hbpos]
      exact ⟨2 * Q.c - Q.b, by have := hQ.1.2.1; simp [BQF.det] at this; nlinarith [hQ.2]⟩
    · intro Q₁ h1 Q₂ h2 heq
      simp only [S1, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at h1 h2
      have hb1 : 0 < Q₁.b := by linarith [h1.1.1, h1.2]
      have hb2 : 0 < Q₂.b := by linarith [h2.1.1, h2.2]
      have hb : Q₁.b = Q₂.b := by
        have := congrArg (fun k : ℕ => (k : ℤ)) heq
        simpa [abs_of_pos hb1, abs_of_pos hb2] using this
      have ha : Q₁.a = Q₂.a := by linarith [h1.2, h2.2, hb]
      have hc : Q₁.c = Q₂.c := by
        have d1 := h1.1.2.1; have d2 := h2.1.2.1
        simp [BQF.det] at d1 d2; rw [ha, hb] at d1
        exact mul_left_cancel₀ h2.1.1.ne' (by linarith)
      exact BQF.ext ha hb hc
  have hc2 : S2.card ≤ n.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun Q => Q.b.natAbs) ?_ ?_
    · intro Q hQ
      simp only [S2, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at hQ ⊢
      have hbneg : Q.b < 0 := by linarith [hQ.1.1, hQ.2]
      rw [Nat.mem_divisors]
      refine ⟨?_, hn.ne'⟩
      rw [← Int.natCast_dvd_natCast, show (Q.b.natAbs : ℤ) = -Q.b by omega]
      exact ⟨2 * Q.c + Q.b, by have := hQ.1.2.1; simp [BQF.det] at this; nlinarith [hQ.2]⟩
    · intro Q₁ h1 Q₂ h2 heq
      simp only [S2, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at h1 h2
      have hb1 : Q₁.b < 0 := by linarith [h1.1.1, h1.2]
      have hb2 : Q₂.b < 0 := by linarith [h2.1.1, h2.2]
      have hb : Q₁.b = Q₂.b := by
        have := congrArg (fun k : ℕ => (k : ℤ)) heq
        have e1 : (Q₁.b.natAbs : ℤ) = -Q₁.b := by omega
        have e2 : (Q₂.b.natAbs : ℤ) = -Q₂.b := by omega
        linarith
      have ha : Q₁.a = Q₂.a := by linarith [h1.2, h2.2, hb]
      have hc : Q₁.c = Q₂.c := by
        have d1 := h1.1.2.1; have d2 := h2.1.2.1
        simp [BQF.det] at d1 d2; rw [ha, hb] at d1
        exact mul_left_cancel₀ h2.1.1.ne' (by linarith)
      exact BQF.ext ha hb hc
  have hc3 : S3.card ≤ n.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun Q => (Q.a - Q.b).natAbs) ?_ ?_
    · intro Q hQ
      simp only [S3, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at hQ ⊢
      have hpos : 0 < Q.a - Q.b := by have := (abs_le.mp hQ.1.2.2.1).2; linarith [hQ.1.1]
      rw [Nat.mem_divisors]
      refine ⟨?_, hn.ne'⟩
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, abs_of_pos hpos]
      exact ⟨Q.a + Q.b, by have := hQ.1.2.1; simp [BQF.det, ← hQ.2.1] at this; nlinarith⟩
    · intro Q₁ h1 Q₂ h2 heq
      simp only [S3, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at h1 h2
      have hp1 : 0 < Q₁.a - Q₁.b := by have := (abs_le.mp h1.1.2.2.1).2; linarith [h1.1.1]
      have hp2 : 0 < Q₂.a - Q₂.b := by have := (abs_le.mp h2.1.2.2.1).2; linarith [h2.1.1]
      have hd : Q₁.a - Q₁.b = Q₂.a - Q₂.b := by
        have := congrArg (fun k : ℕ => (k : ℤ)) heq
        simpa [abs_of_pos hp1, abs_of_pos hp2] using this
      have hsum : Q₁.a + Q₁.b = Q₂.a + Q₂.b := by
        have d1 : (Q₁.a - Q₁.b) * (Q₁.a + Q₁.b) = n := by
          have := h1.1.2.1; simp [BQF.det, ← h1.2.1] at this; linarith
        have d2 : (Q₂.a - Q₂.b) * (Q₂.a + Q₂.b) = n := by
          have := h2.1.2.1; simp [BQF.det, ← h2.2.1] at this; linarith
        rw [hd] at d1; exact mul_left_cancel₀ hp2.ne' (d1.trans d2.symm)
      have ha : Q₁.a = Q₂.a := by linarith
      have hb : Q₁.b = Q₂.b := by linarith
      exact BQF.ext ha hb (by linarith [h1.2.1, h2.2.1])
  have hc4 : S4.card ≤ n.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun Q => (Q.a + Q.b).natAbs) ?_ ?_
    · intro Q hQ
      simp only [S4, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at hQ ⊢
      have hpos : 0 < Q.a + Q.b := by have := (abs_le.mp hQ.1.2.2.1).1; linarith [hQ.1.1]
      rw [Nat.mem_divisors]
      refine ⟨?_, hn.ne'⟩
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, abs_of_pos hpos]
      exact ⟨Q.a - Q.b, by have := hQ.1.2.1; simp [BQF.det, ← hQ.2.1] at this; nlinarith⟩
    · intro Q₁ h1 Q₂ h2 heq
      simp only [S4, Finset.mem_coe, Finset.mem_filter, mem_Red_iff hn] at h1 h2
      have hp1 : 0 < Q₁.a + Q₁.b := by have := (abs_le.mp h1.1.2.2.1).1; linarith [h1.1.1]
      have hp2 : 0 < Q₂.a + Q₂.b := by have := (abs_le.mp h2.1.2.2.1).1; linarith [h2.1.1]
      have hd : Q₁.a + Q₁.b = Q₂.a + Q₂.b := by
        have := congrArg (fun k : ℕ => (k : ℤ)) heq
        simpa [abs_of_pos hp1, abs_of_pos hp2] using this
      have hdiff : Q₁.a - Q₁.b = Q₂.a - Q₂.b := by
        have d1 : (Q₁.a + Q₁.b) * (Q₁.a - Q₁.b) = n := by
          have := h1.1.2.1; simp [BQF.det, ← h1.2.1] at this; linarith
        have d2 : (Q₂.a + Q₂.b) * (Q₂.a - Q₂.b) = n := by
          have := h2.1.2.1; simp [BQF.det, ← h2.2.1] at this; linarith
        rw [hd] at d1; exact mul_left_cancel₀ hp2.ne' (d1.trans d2.symm)
      have ha : Q₁.a = Q₂.a := by linarith
      have hb : Q₁.b = Q₂.b := by linarith
      exact BQF.ext ha hb (by linarith [h1.2.1, h2.2.1])
  calc _ ≤ (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hsub
    _ ≤ S0.card + S1.card + S2.card + S3.card + S4.card := by
        linarith [Finset.card_union_le (S0 ∪ S1 ∪ S2 ∪ S3) S4,
          Finset.card_union_le (S0 ∪ S1 ∪ S2) S3,
          Finset.card_union_le (S0 ∪ S1) S2,
          Finset.card_union_le S0 S1]
    _ ≤ 5 * n.divisors.card := by linarith

/-- Finite set of integer pairs `(x, y)` with `Q.eval x y ≤ X`. -/
noncomputable def repSetLe (n : ℕ) (Q : BQF) (X : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 2 * (Nat.sqrt (4 * n * X + 1) : ℤ) + 2
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter (fun v => Q.eval v.1 v.2 ≤ X)

lemma mem_repSetLe_iff {n : ℕ} (hn : 0 < n) {Q : BQF} (hQ : Q.IsReduced n) {X : ℕ} {v : ℤ × ℤ} :
    v ∈ repSetLe n Q X ↔ Q.eval v.1 v.2 ≤ X := by
  simp only [repSetLe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  have hmul : Q.a * Q.eval v.1 v.2 = (Q.a * v.1 + Q.b * v.2) ^ 2 + (n : ℤ) * v.2 ^ 2 := by
    have hd := hQ.2.1; simp only [BQF.eval, BQF.det] at hd ⊢; linear_combination v.2 ^ 2 * hd
  have ha_le : Q.a ^ 2 ≤ 4 * (n : ℤ) := by
    have h1 : (2 * Q.b) ^ 2 ≤ Q.a ^ 2 := by
      have := sq_le_sq.mpr (show |2 * Q.b| ≤ |Q.a| by rw [abs_of_pos hQ.1]; exact hQ.2.2.1)
      simpa [pow_two] using this
    have h2 : Q.a ^ 2 ≤ Q.a * Q.c := by nlinarith [hQ.1, hQ.2.2.2]
    have h3 : Q.a * Q.c - Q.b ^ 2 = n := hQ.2.1
    nlinarith
  have hsq_le : ∀ z : ℤ, z ^ 2 ≤ 4 * (n : ℤ) * X → |z| ≤ (Nat.sqrt (4 * n * X + 1) : ℤ) + 1 := by
    intro z hz
    have h1 : z.natAbs * z.natAbs ≤ 4 * n * X + 1 := by
      have hsq : ((z.natAbs : ℤ)) ^ 2 = z ^ 2 := by rw [← Int.natCast_pow]; exact_mod_cast (by simp [sq_abs] : (z.natAbs : ℤ) ^ 2 = z ^ 2)
      zify; nlinarith [sq_abs z]
    have h2 : z.natAbs ≤ Nat.sqrt (4 * n * X + 1) := Nat.le_sqrt.mpr h1
    rw [abs_le]; constructor <;> omega
  have hy_sq : v.2 ^ 2 ≤ Q.a * X := by
    have h1 : (n : ℤ) * v.2 ^ 2 ≤ Q.a * Q.eval v.1 v.2 := by linarith [sq_nonneg (Q.a * v.1 + Q.b * v.2)]
    have h2 : Q.a * Q.eval v.1 v.2 ≤ Q.a * X := mul_le_mul_of_nonneg_left hv hQ.1.le
    have h3 : Q.a ≤ 4 * n := by nlinarith [hQ.1]
    nlinarith
  have hy_abs : |v.2| ≤ (Nat.sqrt (4 * n * X + 1) : ℤ) + 1 :=
    hsq_le v.2 (by nlinarith [hQ.1, ha_le, hn])
  have hx_bd : |v.1| ≤ 2 * (Nat.sqrt (4 * n * X + 1) : ℤ) + 2 := by
    have hlin : (Q.a * v.1 + Q.b * v.2) ^ 2 ≤ Q.a * X := by
      nlinarith [hmul, hv, hQ.1, sq_nonneg v.2]
    have h1 : |Q.a * v.1| ≤ |Q.a * v.1 + Q.b * v.2| + |Q.b * v.2| := by
      have := abs_sub (Q.a * v.1 + Q.b * v.2) (Q.b * v.2)
      simpa using this
    have h2 : 2 * |Q.b * v.2| ≤ Q.a * |v.2| := by
      rw [abs_mul]
      have := hQ.2.2.1; rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num] at this
      nlinarith [abs_nonneg v.2]
    have h3 : |Q.a * v.1 + Q.b * v.2| ≤ Q.a * ((Nat.sqrt (4 * n * X + 1) : ℤ) + 1) := by
      have hs : (Q.a * v.1 + Q.b * v.2) ^ 2 ≤ (Q.a * ((Nat.sqrt (4 * n * X + 1) : ℤ) + 1)) ^ 2 := by
        have hsqrt : (4 * (n : ℤ) * X : ℤ) ≤ ((Nat.sqrt (4 * n * X + 1) : ℤ) + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt (4 * n * X + 1)
          zify at this; nlinarith
        nlinarith [hQ.1, hlin, hsqrt, sq_nonneg (Q.a - 1)]
      exact abs_le_of_sq_le_sq hs (mul_nonneg hQ.1.le (by omega))
    rw [abs_mul, abs_of_pos hQ.1] at h1; nlinarith [hQ.1, h2, h3, hy_abs]
  exact ⟨⟨by linarith [abs_le.mp hx_bd], by linarith [abs_le.mp hx_bd]⟩,
    ⟨by linarith [abs_le.mp hy_abs], by linarith [abs_le.mp hy_abs]⟩⟩

end MO33411.ClassBound


-- ===== EllipseAndRep.lean =====

/-!
# Ellipse lattice point count, Hensel lifting, and divisor lower bound

Proves:
1. `integral_sqrt_one_sub_sq`: `∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) = Real.pi / 4`.
2. `card_int_in_Icc_le`: number of integers in `[L, U]` is at most `(U - L) + 1` (for `L ≤ U`).
3. `ellipse_card_le`: for `a, n, X > 0`, `a^2 ≤ 4 n`, `X ≥ 1`, and any `b : ℝ`,
   `#{(x, y) ∈ ℤ² : a (x + (b/a) y)^2 + (n/a) y^2 ≤ X} ≤ Real.pi * X / Real.sqrt n + 7 * Real.sqrt X`.
4. `card_sq_eq_neg_ge_divisor_sum`: for `n ≥ 1` and `m ≥ 1` with `m.Coprime (2 * n)`,
   `∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d ≤
     ∑ k ∈ m.divisors.filter (fun k => k * k ∣ m),
       (Finset.univ.filter (fun b : ZMod (m / (k * k)) => b ^ 2 = -(n : ZMod (m / (k * k))))).card`.
5. `tau_le_rpow`: `n.divisors.card ≤ C * n ^ (1/16)`.
6. `totient_div_ge_rpow`: `c * n ^ (-(1/16)) ≤ (Nat.totient (2 * n) : ℝ) / (2 * n)`.
-/

open MeasureTheory Set

namespace MO33411.EllipseAndRep

lemma integral_sqrt_one_sub_sq :
    ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) = Real.pi / 4 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := Real.sin) (f' := Real.cos) (a := (0 : ℝ)) (b := Real.pi / 2)
    (g := fun u => Real.sqrt (1 - u ^ 2))
    (fun x _ => Real.hasDerivAt_sin x)
    (Real.continuous_cos.continuousOn)
    (by fun_prop)
  simp only [Real.sin_zero, Real.sin_pi_div_two] at hsub
  rw [← hsub]
  have hcongr : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      ((fun u => Real.sqrt (1 - u ^ 2)) ∘ Real.sin) θ * Real.cos θ = (1 + Real.cos (2 * θ)) / 2 := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply]
    rw [h1, Real.sqrt_sq hcos_nn, ← sq, Real.cos_sq]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => t / 2 + Real.sin (2 * t) / 4) ((1 + Real.cos (2 * θ)) / 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * (2 * 1) / 4) θ := by
      have hc := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      exact hc.div_const 4
    have h12 := h1.add h2
    refine h12.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.continuousOn (by continuity)).intervalIntegrable)]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  ring

lemma card_int_in_Icc_le {L U : ℝ} (hLU : L ≤ U) :
    ((Finset.Icc (Int.ceil L) (Int.floor U)).card : ℝ) ≤ (U - L) + 1 := by
  by_cases h : Int.ceil L ≤ Int.floor U
  · rw [Int.card_Icc]
    have hnn : 0 ≤ Int.floor U + 1 - Int.ceil L := by omega
    have hcast : ((Int.floor U + 1 - Int.ceil L).toNat : ℝ) = ((Int.floor U + 1 - Int.ceil L : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]; push_cast
    have h1 : (Int.floor U : ℝ) ≤ U := Int.floor_le U
    have h2 : L ≤ (Int.ceil L : ℝ) := Int.le_ceil L
    linarith
  · have : Finset.Icc (Int.ceil L) (Int.floor U) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; simp; linarith

lemma sum_antitone_le_integral {f : ℝ → ℝ} {M : ℕ} {Y : ℝ}
    (hMY : (M : ℝ) ≤ Y)
    (hf_anti : AntitoneOn f (Icc 0 Y))
    (hf_nn : ∀ t ∈ Icc 0 Y, 0 ≤ f t)
    (hf_cont : ContinuousOn f (Icc 0 Y)) :
    ∑ k ∈ Finset.Icc 1 M, f (k : ℝ) ≤ ∫ t in (0 : ℝ)..Y, f t := by
  have hpart : ∑ k ∈ Finset.Icc 1 M, f (k : ℝ) ≤ ∫ t in (0 : ℝ)..(M : ℝ), f t := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hMle : (M : ℝ) ≤ Y := le_trans (by exact_mod_cast Nat.le_succ M) hMY
      have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : ∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), f t =
          (∫ t in (0 : ℝ)..(M : ℝ), f t) + ∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), f t := by
        symm
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · exact (hf_cont.mono (by rw [uIcc_of_le (by positivity)]; exact Icc_subset_Icc_right hMle)).intervalIntegrable
        · exact (hf_cont.mono (by
            rw [uIcc_of_le (by exact_mod_cast Nat.le_succ M)]
            exact fun t ht => ⟨le_trans (by positivity) ht.1, le_trans ht.2 hMY⟩)).intervalIntegrable
      rw [h1]
      have hstep : f ((M + 1 : ℕ) : ℝ) ≤ ∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), f t := by
        have hconst : ∫ _t in (M : ℝ)..((M + 1 : ℕ) : ℝ), f ((M + 1 : ℕ) : ℝ) =
            f ((M + 1 : ℕ) : ℝ) := by
          simp
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ M)
          intervalIntegrable_const
          ((hf_cont.mono (by
            rw [uIcc_of_le (by exact_mod_cast Nat.le_succ M)]
            exact fun t ht => ⟨le_trans (by positivity) ht.1, le_trans ht.2 hMY⟩)).intervalIntegrable)
          (fun t ht => hf_anti ⟨le_trans (by positivity) ht.1, le_trans ht.2 hMY⟩
            ⟨by positivity, hMY⟩ ht.2)
      linarith [ih hMle]
  have htail : 0 ≤ ∫ t in (M : ℝ)..Y, f t :=
    intervalIntegral.integral_nonneg hMY fun t ht => hf_nn t ⟨le_trans (by positivity) ht.1, ht.2⟩
  have hadd : ∫ t in (0 : ℝ)..Y, f t =
      (∫ t in (0 : ℝ)..(M : ℝ), f t) + ∫ t in (M : ℝ)..Y, f t := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact (hf_cont.mono (by rw [uIcc_of_le (by positivity)]; exact Icc_subset_Icc_right hMY)).intervalIntegrable
    · exact (hf_cont.mono (by rw [uIcc_of_le hMY]; exact Icc_subset_Icc_left (by positivity))).intervalIntegrable
  linarith

lemma ellipse_card_le {a n X : ℝ} {b : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hX : 1 ≤ X)
    (ha_sq : a ^ 2 ≤ 4 * n) (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, a * ((v.1 : ℝ) + b / a * (v.2 : ℝ)) ^ 2 + n / a * (v.2 : ℝ) ^ 2 ≤ X) :
    (S.card : ℝ) ≤ Real.pi * X / Real.sqrt n + 7 * Real.sqrt X := by
  have ha0 : 0 < a := by linarith
  have hn0 : 0 < n := by linarith
  have hX0 : 0 < X := by linarith
  let Y : ℝ := Real.sqrt (a * X / n)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY_sq : Y ^ 2 = a * X / n := Real.sq_sqrt (by positivity)
  let M : ℕ := Nat.floor Y
  have hMY : (M : ℝ) ≤ Y := Nat.floor_le hY0
  let f : ℝ → ℝ := fun t => Real.sqrt ((X - n / a * t ^ 2) / a)
  have hf_val : ∀ y : ℤ, |(y : ℝ)| ≤ Y →
      ((S.filter (fun v => v.2 = y)).card : ℝ) ≤ 2 * f (y : ℝ) + 1 := by
    intro y hy
    let c : ℝ := -(b / a * (y : ℝ))
    let r : ℝ := f (y : ℝ)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = (X - n / a * (y : ℝ) ^ 2) / a := by
      refine Real.sq_sqrt ?_
      have hysq : (y : ℝ) ^ 2 ≤ a * X / n := by
        have := sq_le_sq.mpr (show |(y : ℝ)| ≤ |Y| by rw [abs_of_nonneg hY0]; exact hy)
        rwa [hY_sq] at this
      have : n / a * (y : ℝ) ^ 2 ≤ X := by
        calc n / a * (y : ℝ) ^ 2 ≤ n / a * (a * X / n) :=
              mul_le_mul_of_nonneg_left hysq (by positivity)
          _ = X := by field_simp
      exact div_nonneg (by linarith) ha0.le
    have hsub : (S.filter (fun v => v.2 = y)).image Prod.fst ⊆
        Finset.Icc (Int.ceil (c - r)) (Int.floor (c + r)) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [Finset.mem_filter] at hv
      have hbd := hS v hv.1
      rw [hv.2] at hbd
      have hsq : ((v.1 : ℝ) - c) ^ 2 ≤ r ^ 2 := by
        rw [hr_sq, le_div_iff₀ ha0]
        have : (v.1 : ℝ) - c = (v.1 : ℝ) + b / a * (y : ℝ) := by simp [c]
        rw [this]; linarith
      have habs : |(v.1 : ℝ) - c| ≤ r := abs_le_of_sq_le_sq hsq hr_nn
      rw [Finset.mem_Icc]
      exact ⟨Int.ceil_le.mpr (by linarith [(abs_le.mp habs).1]),
        Int.le_floor.mpr (by linarith [(abs_le.mp habs).2])⟩
    have hcard_eq : (S.filter (fun v => v.2 = y)).card =
        ((S.filter (fun v => v.2 = y)).image Prod.fst).card := by
      symm; refine Finset.card_image_of_injOn fun v1 h1 v2 h2 heq => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      exact Prod.ext heq (h1.2.trans h2.2.symm)
    rw [hcard_eq]
    calc (((S.filter (fun v => v.2 = y)).image Prod.fst).card : ℝ)
        ≤ ((Finset.Icc (Int.ceil (c - r)) (Int.floor (c + r))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (c + r - (c - r)) + 1 := card_int_in_Icc_le (by linarith)
      _ = 2 * r + 1 := by ring
  have hy_mem : ∀ v ∈ S, v.2 ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro v hv
    have hbd := hS v hv
    have hysq : (v.2 : ℝ) ^ 2 ≤ Y ^ 2 := by
      rw [hY_sq, le_div_iff₀ hn0]
      have : n / a * (v.2 : ℝ) ^ 2 ≤ X := by
        nlinarith [sq_nonneg ((v.1 : ℝ) + b / a * (v.2 : ℝ)), ha0]
      have : n * (v.2 : ℝ) ^ 2 ≤ a * X := by
        have := mul_le_mul_of_nonneg_left this ha0.le
        field_simp [ha0.ne'] at this; linarith
      linarith
    have habs : |(v.2 : ℝ)| ≤ Y := abs_le_of_sq_le_sq hysq hY0
    have hle : v.2.natAbs ≤ M := by
      refine Nat.le_floor ?_
      have : ((v.2.natAbs : ℕ) : ℝ) = |(v.2 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this]; exact habs
    rw [Finset.mem_Icc]; omega
  have hpart : (S.card : ℝ) = ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ((S.filter (fun v => v.2 = y)).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun v hv => hy_mem v hv))
  have hsum_le : (S.card : ℝ) ≤ ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (2 * f (y : ℝ) + 1) := by
    rw [hpart]; refine Finset.sum_le_sum fun y hy => hf_val y ?_
    rw [Finset.mem_Icc] at hy
    rw [abs_le]; constructor <;> (have : ((y : ℝ)) ≤ M ∧ -(M : ℝ) ≤ (y : ℝ) := ⟨by exact_mod_cast hy.2, by exact_mod_cast hy.1⟩; linarith)
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t => by simp [f]
  have hsum_split : ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (2 * f (y : ℝ) + 1) =
      2 * f 0 + 4 * (∑ k ∈ Finset.Icc 1 M, f (k : ℝ)) + (2 * (M : ℝ) + 1) := by
    rw [Finset.sum_add_distrib]
    have hones : ∑ _y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) = 2 * (M : ℝ) + 1 := by
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have hcast : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [hcast]; push_cast; ring
    rw [hones, ← Finset.mul_sum]
    have hsplit : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert 0 ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)) ∪
                  (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy y 0 with hy | rfl | hy
        · right; right; refine ⟨y.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; refine ⟨y.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    have hnotmem : (0 : ℤ) ∉ ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; rintro (⟨k, h, hk⟩ | ⟨k, h, hk⟩) <;> omega
    have hdj : Disjoint ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_Icc]
      rintro y ⟨k1, h1, rfl⟩ ⟨k2, h2, hk⟩; omega
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdj,
      Finset.sum_image (fun _ _ _ _ h => Nat.cast_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h => Nat.cast_inj.mp (neg_inj.mp h))]
    simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, hf_even]
    ring
  have hf_int : ∑ k ∈ Finset.Icc 1 M, f (k : ℝ) ≤ (Real.pi / 4) * (X / Real.sqrt n) := by
    have hf_anti : AntitoneOn f (Icc 0 Y) := fun x hx y hy hxy => by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ ha0.le)
      have : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hxy]
      nlinarith [div_nonneg hn0.le ha0.le]
    have hf_nn : ∀ t ∈ Icc 0 Y, 0 ≤ f t := fun _ _ => Real.sqrt_nonneg _
    have hf_cont : ContinuousOn f (Icc 0 Y) := (show Continuous f by fun_prop).continuousOn
    have h1 := sum_antitone_le_integral hMY hf_anti hf_nn hf_cont
    have hY_pos : 0 < Y := Real.sqrt_pos.mpr (by positivity)
    have h2 : ∫ t in (0 : ℝ)..Y, f t = Y * Real.sqrt (X / a) * ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
      have hsimp : ∫ u in (0 : ℝ)..1, f (Y * u) = Real.sqrt (X / a) * ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [f]
        have : (X - n / a * (Y * u) ^ 2) / a = (X / a) * (1 - u ^ 2) := by
          rw [mul_pow, hY_sq]; field_simp
        rw [this, Real.sqrt_mul (by positivity)]
      rw [← mul_inv_cancel_left₀ hY_pos.ne' (∫ t in (0 : ℝ)..Y, f t)]
      have hc2 : Y⁻¹ * ∫ t in (0 : ℝ)..Y, f t = ∫ u in (0 : ℝ)..1, f (Y * u) := by
        have := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1) hY_pos.ne'
        simpa [mul_zero, mul_one, smul_eq_mul] using this.symm
      rw [hc2, hsimp]; ring
    rw [h2, integral_sqrt_one_sub_sq] at h1
    have hprod : Y * Real.sqrt (X / a) = X / Real.sqrt n := by
      rw [show Y = Real.sqrt (a * X / n) from rfl, ← Real.sqrt_mul (by positivity)]
      have : a * X / n * (X / a) = X ^ 2 / n := by field_simp
      rw [this, Real.sqrt_div (sq_nonneg X), Real.sqrt_sq hX0.le]
    rw [hprod] at h1; linarith
  have herr1 : 2 * f 0 ≤ 2 * Real.sqrt X := by
    have hf0 : f 0 = Real.sqrt (X / a) := by simp [f]
    rw [hf0]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hX0.le ha)) (by norm_num)
  have herr2 : 2 * (M : ℝ) ≤ 4 * Real.sqrt X := by
    have ha_le : a ≤ 2 * Real.sqrt n := by
      have : a ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0.le]; linarith
      exact le_of_sq_le_sq this (by positivity)
    have hY_le : Y ≤ 2 * Real.sqrt X := by
      have : a * X / n ≤ 4 * X := by
        rw [div_le_iff₀ hn0]
        have : a ≤ 2 * n := by
          have : Real.sqrt n ≤ n := by
            have := Real.sq_sqrt hn0.le; nlinarith [Real.sqrt_nonneg n]
          linarith
        nlinarith
      calc Y = Real.sqrt (a * X / n) := rfl
        _ ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    linarith
  have herr3 : (1 : ℝ) ≤ Real.sqrt X := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX
  rw [hsum_split] at hsum_le
  have hmain : 4 * ((Real.pi / 4) * (X / Real.sqrt n)) = Real.pi * X / Real.sqrt n := by ring
  linarith

end MO33411.EllipseAndRep


-- ===== Divisors.lean =====

/-!
# Hensel lifting, divisor-sum comparison, and elementary bounds on `τ(n)` and `φ(2n)/(2n)`

Proves:
1. `card_sq_eq_neg_ge_divisor_sum`: for `n ≥ 1` and `m ≥ 1` with `m.Coprime (2 * n)`,
   `∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d ≤
     ∑ k ∈ m.divisors.filter (fun k => k * k ∣ m),
       (Finset.univ.filter (fun b : ZMod (m / (k * k)) => b ^ 2 = -(n : ZMod (m / (k * k))))).card`.
2. `tau_le_rpow`: `∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 16 : ℝ)`.
3. `totient_div_ge_rpow`: `∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)`.
-/

namespace MO33411.Divisors

/-- Number of square roots of `a` in `ZMod m`. -/
def sqRootCount (a : ℤ) (m : ℕ) [NeZero m] : ℕ :=
  (Finset.univ.filter (fun b : ZMod m => b ^ 2 = (a : ZMod m))).card

/-- Hensel lifting: for an odd prime `p` and `a : ℤ` with `p ∤ a`, if `a` is a square mod `p`,
then `x^2 ≡ a (mod p^t)` has at least 2 distinct solutions for every `t ≥ 1`. -/
lemma hensel_two_roots {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hsq : ∃ x : ZMod p, x ^ 2 = (a : ZMod p))
    {t : ℕ} (ht : 1 ≤ t) :
    haveI : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    2 ≤ sqRootCount a (p ^ t) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hlift : ∀ t : ℕ, 1 ≤ t → ∃ x : ℤ, x ^ 2 ≡ a [ZMOD (p ^ t : ℤ)] := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨x, hx⟩ := hsq
      refine ⟨x.val, ?_⟩
      rw [pow_one, ← ZMod.intCast_eq_intCast_iff]
      simpa [ZMod.intCast_zmod_cast] using hx
    | succ t ht ih =>
      obtain ⟨x, hx⟩ := ih
      have hdv : (p ^ t : ℤ) ∣ x ^ 2 - a := (Int.modEq_iff_dvd.mp hx.symm)
      obtain ⟨k, hk⟩ := hdv
      have hpx : ¬ ((p : ℤ) ∣ x) := by
        intro hpx
        apply ha
        have hpt : (p : ℤ) ∣ (p ^ t : ℤ) := dvd_pow_self _ (by omega)
        have h1 : (p : ℤ) ∣ x ^ 2 - a := hpt.trans ⟨k, hk⟩
        have h2 : (p : ℤ) ∣ x ^ 2 := hpx.trans (dvd_pow_self _ (by decide))
        exact (dvd_sub_right h2).mp h1
      have hp2x : (2 * x : ZMod p) ≠ 0 := by
        intro h0
        have h2p : (2 : ZMod p) ≠ 0 := by
          intro h2
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        have hxp : (x : ZMod p) = 0 := (mul_eq_zero.mp (by simpa using h0)).resolve_left h2p
        exact hpx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hxp)
      let sZ : ZMod p := -(k : ZMod p) * (2 * x : ZMod p)⁻¹
      refine ⟨x + sZ.val * (p ^ t : ℤ), ?_⟩
      rw [Int.modEq_iff_dvd]
      have hcalc : a - (x + sZ.val * (p ^ t : ℤ)) ^ 2 =
          -(p ^ t : ℤ) * (k + 2 * x * sZ.val + sZ.val ^ 2 * (p ^ t : ℤ)) := by
        linear_combination -hk
      have hs : (k + 2 * x * sZ.val : ZMod p) = 0 := by
        push_cast
        have hval : (sZ.val : ZMod p) = sZ := ZMod.natCast_zmod_val sZ
        rw [hval]
        simp only [sZ]
        rw [show 2 * (x : ZMod p) * (-(k : ZMod p) * (2 * (x : ZMod p))⁻¹) = -(k : ZMod p) by
          rw [neg_mul, mul_neg, mul_comm (k : ZMod p), ← mul_assoc, mul_inv_cancel₀ hp2x, one_mul]]
        ring
      have hdv1 : (p : ℤ) ∣ k + 2 * x * sZ.val :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using hs)
      have hdv2 : (p : ℤ) ∣ sZ.val ^ 2 * (p ^ t : ℤ) :=
        dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      have hdv_sum : (p : ℤ) ∣ k + 2 * x * sZ.val + sZ.val ^ 2 * (p ^ t : ℤ) := dvd_add hdv1 hdv2
      rw [hcalc, pow_succ, neg_mul]
      exact dvd_neg.mpr (mul_dvd_mul_left (p ^ t : ℤ) hdv_sum)
  obtain ⟨x, hx⟩ := hlift t ht
  let r : ZMod (p ^ t) := (x : ZMod (p ^ t))
  have hr : r ^ 2 = (a : ZMod (p ^ t)) := by
    have := (ZMod.intCast_eq_intCast_iff (x ^ 2) a (p ^ t)).mpr hx
    simpa [r] using this
  have hnr : (-r) ^ 2 = (a : ZMod (p ^ t)) := by simpa using hr
  have hne : r ≠ -r := by
    intro heq
    have h2r : (2 * x : ZMod (p ^ t)) = 0 := by
      have : r + r = 0 := by linear_combination heq
      simpa [r, two_mul] using this
    have hdv : ((p ^ t : ℕ) : ℤ) ∣ 2 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h2r)
    have hpdv : (p : ℤ) ∣ 2 * x := (show (p : ℤ) ∣ (p ^ t : ℤ) from dvd_pow_self _ (by omega)).trans
      (by simpa using hdv)
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpp.dvd_or_dvd hpdv with h2 | hx0
    · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · apply ha
      have h1 : (p : ℤ) ∣ x ^ 2 - a := (show (p : ℤ) ∣ (p ^ t : ℤ) from dvd_pow_self _ (by omega)).trans
        (Int.modEq_iff_dvd.mp hx.symm)
      exact (dvd_sub_right (hx0.trans (dvd_pow_self _ (by decide)))).mp h1
  unfold sqRootCount
  have hsub : ({r, -r} : Finset (ZMod (p ^ t))) ⊆
      Finset.univ.filter (fun b : ZMod (p ^ t) => b ^ 2 = (a : ZMod (p ^ t))) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hb with rfl | rfl <;> assumption
  calc 2 = ({r, -r} : Finset (ZMod (p ^ t))).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Chinese remainder multiplicativity for `sqRootCount`. -/
lemma sqRootCount_mul {a : ℤ} {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    haveI : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
    sqRootCount a (m₁ * m₂) = sqRootCount a m₁ * sqRootCount a m₂ := by
  haveI : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
  unfold sqRootCount
  let e : ZMod (m₁ * m₂) ≃+* ZMod m₁ × ZMod m₂ := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hb ⊢
    have hmap : e (b ^ 2) = e (a : ZMod (m₁ * m₂)) := congrArg e hb
    simp only [map_pow, map_intCast] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro b₁ _ b₂ _ h; exact e.injective h
  · rintro ⟨x₁, x₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨e.symm (x₁, x₂), ?_, e.apply_symm_apply _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    simp only [map_pow, e.apply_symm_apply, map_intCast]
    exact Prod.ext hx.1 hx.2

/-- Total representation count `∑_{k^2 ∣ m} sqRootCount a (m / k^2)`. -/
def repTotal (a : ℤ) (m : ℕ) : ℕ :=
  ∑ k ∈ m.divisors.filter (fun k => k * k ∣ m),
    if h : m / (k * k) = 0 then 0 else
      haveI : NeZero (m / (k * k)) := ⟨h⟩
      sqRootCount a (m / (k * k))

private lemma gcd_mul_gcd_eq {d m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (hd : d ∣ m₁ * m₂) :
    Nat.gcd d m₁ * Nat.gcd d m₂ = d := by
  have h1 : (Nat.gcd d m₁).Coprime (Nat.gcd d m₂) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m₁)).coprime_dvd_right (Nat.gcd_dvd_right d m₂)
  refine Nat.dvd_antisymm (h1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m₁) (Nat.gcd_dvd_left d m₂)) ?_
  by_cases hg : Nat.gcd d m₁ = 0
  · rw [Nat.gcd_eq_zero_iff] at hg; simp [hg.1, hg.2]
  · have hgpos : 0 < Nat.gcd d m₁ := Nat.pos_of_ne_zero hg
    have hcop' : (d / Nat.gcd d m₁).Coprime (m₁ / Nat.gcd d m₁) :=
      Nat.coprime_div_gcd_div_gcd hgpos
    have hmul1 : Nat.gcd d m₁ * (d / Nat.gcd d m₁) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d m₁)
    have hmul2 : Nat.gcd d m₁ * (m₁ / Nat.gcd d m₁) = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d m₁)
    have hdv1 : d / Nat.gcd d m₁ ∣ m₁ / Nat.gcd d m₁ * m₂ := by
      refine (Nat.mul_dvd_mul_iff_left hgpos).mp ?_
      rw [hmul1, ← mul_assoc, hmul2]; exact hd
    have hdv2 : d / Nat.gcd d m₁ ∣ m₂ := hcop'.dvd_of_dvd_mul_left hdv1
    have hdv_g2 : d / Nat.gcd d m₁ ∣ Nat.gcd d m₂ :=
      Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m₁)) hdv2
    calc d = Nat.gcd d m₁ * (d / Nat.gcd d m₁) := hmul1.symm
      _ ∣ Nat.gcd d m₁ * Nat.gcd d m₂ := mul_dvd_mul_left _ hdv_g2

private lemma sqRootCount_if_congr {a : ℤ} {x y : ℕ} (h : x = y) :
    (if hx : x = 0 then 0 else haveI : NeZero x := ⟨hx⟩; sqRootCount a x) =
      (if hy : y = 0 then 0 else haveI : NeZero y := ⟨hy⟩; sqRootCount a y) := by
  subst h; rfl

lemma repTotal_mul {a : ℤ} {m₁ m₂ : ℕ} (h1 : 0 < m₁) (h2 : 0 < m₂) (hcop : m₁.Coprime m₂) :
    repTotal a (m₁ * m₂) = repTotal a m₁ * repTotal a m₂ := by
  unfold repTotal
  rw [Finset.sum_mul_sum]
  let S1 := m₁.divisors.filter (fun k => k * k ∣ m₁)
  let S2 := m₂.divisors.filter (fun k => k * k ∣ m₂)
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨k₁, k₂⟩ hp
    simp only [Finset.mem_product, S1, S2, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    exact ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, (mul_pos h1 h2).ne'⟩, by
      rw [show (k₁ * k₂) * (k₁ * k₂) = (k₁ * k₁) * (k₂ * k₂) by ring]
      exact mul_dvd_mul hp.1.2 hp.2.2⟩
  · rintro ⟨k₁, k₂⟩ hp₁ ⟨j₁, j₂⟩ hp₂ heq
    simp only [Finset.mem_product, S1, S2, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have hck : k₁.Coprime j₂ := (hcop.coprime_dvd_left hp₁.1.1.1).coprime_dvd_right hp₂.2.1.1
    have hcj : j₁.Coprime k₂ := (hcop.coprime_dvd_left hp₂.1.1.1).coprime_dvd_right hp₁.2.1.1
    have h1' : k₁ ∣ j₁ := hck.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right k₁ k₂)
    have h1'' : j₁ ∣ k₁ := hcj.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right j₁ j₂)
    have hk1 : k₁ = j₁ := Nat.dvd_antisymm h1' h1''
    have hk2 : k₂ = j₂ := mul_left_cancel₀ (Nat.pos_of_dvd_of_pos hp₁.1.1.1 h1).ne' (hk1 ▸ heq)
    exact Prod.ext hk1 hk2
  · intro k hk
    simp only [Finset.mem_filter, Nat.mem_divisors] at hk
    let k₁ := Nat.gcd k m₁
    let k₂ := Nat.gcd k m₂
    have hkeq : k₁ * k₂ = k := gcd_mul_gcd_eq hcop hk.1.1
    have hd1 : k₁ * k₁ ∣ m₁ := by
      have : k₁ * k₁ ∣ m₁ * m₂ := (mul_dvd_mul (Nat.gcd_dvd_left k m₁) (Nat.gcd_dvd_left k m₁)).trans hk.2
      exact (hcop.coprime_dvd_left (Nat.gcd_dvd_right k m₁) |>.mul_left
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right k m₁))).dvd_of_dvd_mul_right this
    have hd2 : k₂ * k₂ ∣ m₂ := by
      have : k₂ * k₂ ∣ m₁ * m₂ := (mul_dvd_mul (Nat.gcd_dvd_left k m₂) (Nat.gcd_dvd_left k m₂)).trans hk.2
      exact (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right k m₂) |>.mul_left
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right k m₂))).dvd_of_dvd_mul_right
        (mul_comm m₁ m₂ ▸ this)
    refine ⟨(k₁, k₂), ?_, hkeq⟩
    simp only [Finset.mem_product, S1, S2, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨Nat.gcd_dvd_right k m₁, h1.ne'⟩, hd1⟩, ⟨⟨Nat.gcd_dvd_right k m₂, h2.ne'⟩, hd2⟩⟩
  · rintro ⟨k₁, k₂⟩ hp
    simp only [Finset.mem_product, S1, S2, Finset.mem_filter, Nat.mem_divisors] at hp
    have hdiv : m₁ * m₂ / ((k₁ * k₂) * (k₁ * k₂)) = (m₁ / (k₁ * k₁)) * (m₂ / (k₂ * k₂)) := by
      rw [show (k₁ * k₂) * (k₁ * k₂) = (k₁ * k₁) * (k₂ * k₂) by ring]
      exact Nat.mul_div_mul_comm hp.1.2 hp.2.2
    rw [sqRootCount_if_congr hdiv]
    have hne1 : m₁ / (k₁ * k₁) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd h1 hp.1.2)
      (mul_pos (Nat.pos_of_dvd_of_pos hp.1.1.1 h1) (Nat.pos_of_dvd_of_pos hp.1.1.1 h1))).ne'
    have hne2 : m₂ / (k₂ * k₂) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd h2 hp.2.2)
      (mul_pos (Nat.pos_of_dvd_of_pos hp.2.1.1 h2) (Nat.pos_of_dvd_of_pos hp.2.1.1 h2))).ne'
    rw [dif_neg hne1, dif_neg hne2, dif_neg (mul_ne_zero hne1 hne2)]
    exact (@sqRootCount_mul a (m₁ / (k₁ * k₁)) (m₂ / (k₂ * k₂)) ⟨hne1⟩ ⟨hne2⟩
      ((hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.2)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hp.2.2))).symm

lemma sum_jacobi_divisors_mul {a : ℤ} {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    (∑ d ∈ (m₁ * m₂).divisors, jacobiSym a d) =
      (∑ d ∈ m₁.divisors, jacobiSym a d) * (∑ d ∈ m₂.divisors, jacobiSym a d) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · rintro ⟨d₁, d₂⟩ hp₁ ⟨e₁, e₂⟩ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hd1 : d₁ ∣ e₁ := ((hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right
      (heq ▸ dvd_mul_right d₁ d₂)
    have he1 : e₁ ∣ d₁ := ((hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right
      (heq.symm ▸ dvd_mul_right e₁ e₂)
    have h1 : d₁ = e₁ := Nat.dvd_antisymm hd1 he1
    have h2 : d₂ = e₂ := mul_left_cancel₀ (Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero hp₁.1.2)).ne' (h1 ▸ heq)
    exact Prod.ext h1 h2
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have hne : m₁ ≠ 0 ∧ m₂ ≠ 0 := by
      constructor <;> intro h <;> simp [h] at hd
    refine ⟨(Nat.gcd d m₁, Nat.gcd d m₂), ?_, gcd_mul_gcd_eq hcop hd.1⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d m₁, hne.1⟩, ⟨Nat.gcd_dvd_right d m₂, hne.2⟩⟩
  · rintro ⟨d₁, d₂⟩ hd
    simp only [Finset.mem_product, Nat.mem_divisors] at hd
    have hd1 : 0 < d₁ := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2)
    have hd2 : 0 < d₂ := Nat.pos_of_dvd_of_pos hd.2.1 (Nat.pos_of_ne_zero hd.2.2)
    haveI : NeZero d₁ := ⟨hd1.ne'⟩
    haveI : NeZero d₂ := ⟨hd2.ne'⟩
    exact (jacobiSym.mul_right a d₁ d₂).symm

lemma sum_jacobi_divisors_nonneg {n m : ℕ} (hm : 0 < m) (hcop : m.Coprime (2 * n)) :
    0 ≤ ∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst h1; simp
    · have hp : m.minFac.Prime := Nat.minFac_prime h1
      let p := m.minFac
      let e := m.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
        have := (Nat.factorization_eq_zero_iff m p).mp h0
        rcases this with hnp | hnd | h0m
        · exact hnp hp
        · exact hnd (Nat.minFac_dvd m)
        · exact hm.ne' h0m
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ e
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hpe_dvd) (pow_pos hp.pos e)
      have hcop_pm' : (p ^ e).Coprime m' :=
        Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm.ne'))
      have hp_dvd_2n : ¬ p ∣ 2 * n :=
        hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left
          ((dvd_pow_self p (by omega)).trans hpe_dvd) hcop)
      have hpn : ¬ ((p : ℤ) ∣ -(n : ℤ)) := fun hd =>
        hp_dvd_2n (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (dvd_neg.mp hd)) 2)
      rw [← hmul, sum_jacobi_divisors_mul hcop_pm']
      refine mul_nonneg ?_ (ih m' (by
        have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith [hmul, hm'_pos]) hm'_pos (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpe_dvd)))
      have hdiv_pe : (p ^ e).divisors = (Finset.range (e + 1)).image (fun i => p ^ i) := by
        ext d
        rw [Nat.mem_divisors, Finset.mem_image]
        constructor
        · rintro ⟨hd, _⟩
          obtain ⟨a, ha, h⟩ := (Nat.dvd_prime_pow hp).mp hd
          exact ⟨a, Finset.mem_range.mpr (by omega), h.symm⟩
        · rintro ⟨a, ha, h⟩
          rw [Finset.mem_range] at ha
          exact ⟨(Nat.dvd_prime_pow hp).mpr ⟨a, by omega, h.symm⟩, pow_ne_zero e hp.ne_zero⟩
      rw [hdiv_pe, Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h)]
      simp_rw [jacobiSym.pow_right]
      haveI : Fact p.Prime := ⟨hp⟩
      have hleg : jacobiSym (-(n : ℤ)) p = legendreSym p (-(n : ℤ)) :=
        (jacobiSym.legendreSym.to_jacobiSym p (-(n : ℤ))).symm
      have hne0 : ((-(n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        intro h0; exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(n : ℤ)) p).mp h0)
      rcases legendreSym.eq_one_or_neg_one (a := -(n : ℤ)) p hne0 with hpos | hneg
      · have hval : ∀ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = 1 :=
          fun i _ => by rw [hleg, hpos, one_pow]
        rw [Finset.sum_congr rfl hval]; positivity
      · have hval : ∀ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = (-1 : ℤ) ^ i :=
          fun i _ => by rw [hleg, hneg]
        rw [Finset.sum_congr rfl hval]
        have : ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i = if Even e then 1 else 0 := by
          induction e with
          | zero => simp
          | succ e ihe =>
            rw [Finset.sum_range_succ, ihe]
            by_cases hev : Even e
            · have hne : ¬ Even (e + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
              rw [if_pos hev, if_neg hne, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hne)]; ring
            · have h1 : Even (e + 1) := Nat.even_add_one.mpr hev
              rw [if_neg hev, if_pos h1, Even.neg_one_pow h1]; ring
        rw [this]; split_ifs <;> norm_num

/-- For every `n ≥ 1` and `m ≥ 1` coprime to `2 * n`,
`∑_{d ∣ m} (-n / d) ≤ ∑_{k^2 ∣ m} #{b mod (m/k^2) : b^2 = -n}`. -/
lemma sum_jacobi_le_repTotal {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hcop : m.Coprime (2 * n)) :
    ∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d ≤ (repTotal (-(n : ℤ)) m : ℤ) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst h1
      rw [repTotal, show (1 : ℕ).divisors.filter (fun k => k * k ∣ 1) = {1} by decide,
        Finset.sum_singleton]
      haveI : NeZero 1 := ⟨one_ne_zero⟩
      haveI : NeZero (1 / 1) := ⟨by decide⟩
      have hcard : sqRootCount (-(n : ℤ)) 1 = 1 := by
        unfold sqRootCount
        exact Finset.card_eq_one.mpr ⟨0, by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subsingleton.elim _ _⟩⟩
      rw [dif_neg (by decide : ¬ (1 / (1 * 1) = 0)), Nat.divisors_one, Finset.sum_singleton, jacobiSym.one_right]
      change 1 ≤ (sqRootCount (-(n : ℤ)) (1 / (1 * 1)) : ℤ)
      have h1 : sqRootCount (-(n : ℤ)) (1 / (1 * 1)) = 1 := hcard
      omega
    · have hp : m.minFac.Prime := Nat.minFac_prime h1
      let p := m.minFac
      let e := m.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
        rcases (Nat.factorization_eq_zero_iff m p).mp h0 with hnp | hnd | h0m
        · exact hnp hp
        · exact hnd (Nat.minFac_dvd m)
        · exact hm.ne' h0m
      let m' := m / p ^ e
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hpe_dvd) (pow_pos hp.pos e)
      have hcop_pm' : (p ^ e).Coprime m' := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hm.ne'
      have hcop_pe : (p ^ e).Coprime (2 * n) := hcop.coprime_dvd_left hpe_dvd
      have hcop_m' : m'.Coprime (2 * n) := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpe_dvd)
      have hp_dvd_2n : ¬ p ∣ 2 * n := by
        have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hcop_pe
        exact hp.coprime_iff_not_dvd.mp this
      have hp2 : p ≠ 2 := fun h => hp_dvd_2n (h ▸ dvd_mul_right 2 n)
      have hpn : ¬ ((p : ℤ) ∣ -(n : ℤ)) := by
        intro hd
        apply hp_dvd_2n
        exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (dvd_neg.mp hd)) 2
      have hprime_pow : ∑ d ∈ (p ^ e).divisors, jacobiSym (-(n : ℤ)) d ≤ (repTotal (-(n : ℤ)) (p ^ e) : ℤ) := by
        have hdiv_pe : (p ^ e).divisors = (Finset.range (e + 1)).image (fun i => p ^ i) := by
          ext d
          rw [Nat.mem_divisors, Finset.mem_image]
          constructor
          · rintro ⟨hd, _⟩
            obtain ⟨a, ha, h⟩ := (Nat.dvd_prime_pow hp).mp hd
            exact ⟨a, Finset.mem_range.mpr (by omega), h.symm⟩
          · rintro ⟨a, ha, h⟩
            rw [Finset.mem_range] at ha
            exact ⟨(Nat.dvd_prime_pow hp).mpr ⟨a, by omega, h.symm⟩, pow_ne_zero e hp.ne_zero⟩
        rw [hdiv_pe, Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective hp.two_le h)]
        simp_rw [jacobiSym.pow_right]
        haveI : Fact p.Prime := ⟨hp⟩
        have hleg : jacobiSym (-(n : ℤ)) p = legendreSym p (-(n : ℤ)) :=
          (jacobiSym.legendreSym.to_jacobiSym p (-(n : ℤ))).symm
        have hne0 : ((-(n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          intro h0; exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(n : ℤ)) p).mp h0)
        rcases legendreSym.eq_one_or_neg_one (a := -(n : ℤ)) p hne0 with hpos | hneg
        · -- legendreSym = 1: LHS = e + 1, RHS ≥ e + 1
          have hlhs : ∑ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = (e + 1 : ℤ) := by
            have hval : ∀ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = 1 :=
              fun i _ => by rw [hleg, hpos, one_pow]
            rw [Finset.sum_congr rfl hval]
            simp
          rw [hlhs]
          have hsq : ∃ x : ZMod p, x ^ 2 = ((-(n : ℤ) : ℤ) : ZMod p) := by
            obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff (a := -(n : ℤ)) p hne0).mp hpos
            exact ⟨x, by simpa [sq] using hx.symm⟩
          have hrhs : e + 1 ≤ repTotal (-(n : ℤ)) (p ^ e) := by
            unfold repTotal
            have hsub : (Finset.range (e / 2 + 1)).image (fun j => p ^ j) ⊆
                (p ^ e).divisors.filter (fun k => k * k ∣ p ^ e) := by
              intro k hk
              simp only [Finset.mem_image, Finset.mem_range] at hk
              obtain ⟨j, hj, rfl⟩ := hk
              simp only [Finset.mem_filter, Nat.mem_divisors]
              refine ⟨⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩, ?_⟩
              rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
            have hsum_lb : e + 1 ≤ ∑ j ∈ Finset.range (e / 2 + 1), (if 2 * j = e then 1 else 2) := by
              have hcard_eq : ∑ j ∈ Finset.range (e / 2 + 1), (if 2 * j = e then 1 else 2) =
                  2 * (e / 2 + 1) - (if Even e then 1 else 0) := by
                by_cases hev : Even e
                · rw [show (if Even e then 1 else 0) = 1 from if_pos hev]
                  rcases hev with ⟨q, hq⟩
                  have hd2 : e / 2 = q := by omega
                  rw [hd2, Finset.sum_range_succ, if_pos (by omega)]
                  have hrest : ∑ j ∈ Finset.range q, (if 2 * j = e then 1 else 2) = 2 * q := by
                    rw [Finset.sum_congr rfl (fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega))]
                    simp [mul_comm]
                  omega
                · have : ¬ ∃ j, 2 * j = e := fun ⟨j, hj⟩ => hev ⟨j, by omega⟩
                  rw [if_neg hev]
                  rw [Finset.sum_congr rfl (fun j _ => if_neg (fun h => this ⟨j, h⟩))]
                  simp [mul_comm]
              have hmod : Even e ↔ e % 2 = 0 := Nat.even_iff
              by_cases hev : Even e
              · rw [hcard_eq, if_pos hev]; have := hmod.mp hev; omega
              · rw [hcard_eq, if_neg hev]; have : e % 2 ≠ 0 := fun h => hev (hmod.mpr h); omega
            let gfn : ℕ → ℕ := fun k =>
              if h : p ^ e / (k * k) = 0 then 0 else
                letI : NeZero (p ^ e / (k * k)) := ⟨h⟩
                sqRootCount (-(n : ℤ)) (p ^ e / (k * k))
            calc e + 1 ≤ ∑ j ∈ Finset.range (e / 2 + 1), (if 2 * j = e then 1 else 2) := hsum_lb
              _ ≤ ∑ j ∈ Finset.range (e / 2 + 1), gfn (p ^ j) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [Finset.mem_range] at hj
                  have hdiv : p ^ e / (p ^ j * p ^ j) = p ^ (e - 2 * j) := by
                    rw [← pow_add, show j + j = 2 * j by ring]
                    exact Nat.pow_div (by omega) hp.pos
                  have hne_div : p ^ e / (p ^ j * p ^ j) ≠ 0 := by
                    rw [hdiv]; exact pow_ne_zero _ hp.ne_zero
                  simp only [gfn, dif_neg hne_div]
                  have hcongr_cnt : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
                      sqRootCount (-(n : ℤ)) a = sqRootCount (-(n : ℤ)) b := by
                    intro a b _ _ hab; subst hab; rfl
                  haveI : NeZero (p ^ (e - 2 * j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
                  haveI : NeZero (p ^ e / (p ^ j * p ^ j)) := ⟨hne_div⟩
                  rw [hcongr_cnt hdiv]
                  split_ifs with hje
                  · have h0 : e - 2 * j = 0 := by omega
                    haveI : NeZero 1 := ⟨one_ne_zero⟩
                    rw [hcongr_cnt (show p ^ (e - 2 * j) = 1 by rw [h0, pow_zero])]
                    have hcard : sqRootCount (-(n : ℤ)) 1 = 1 := by
                      unfold sqRootCount
                      exact Finset.card_eq_one.mpr ⟨0, by
                        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                        exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subsingleton.elim _ _⟩⟩
                    omega
                  · exact hensel_two_roots hp hp2 hpn hsq (by omega)
              _ = ∑ k ∈ (Finset.range (e / 2 + 1)).image (fun j => p ^ j), gfn k :=
                  (Finset.sum_image (f := gfn) (fun x _ y _ h => Nat.pow_right_injective hp.two_le h)).symm
              _ ≤ ∑ k ∈ (p ^ e).divisors.filter (fun k => k * k ∣ p ^ e), gfn k :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
              _ = ∑ k ∈ (p ^ e).divisors.filter (fun k => k * k ∣ p ^ e),
                    (if h : p ^ e / (k * k) = 0 then 0 else
                      letI : NeZero (p ^ e / (k * k)) := ⟨h⟩
                      sqRootCount (-(n : ℤ)) (p ^ e / (k * k))) := rfl
          exact_mod_cast hrhs
        · -- legendreSym = -1: LHS = if Even e then 1 else 0 ≤ RHS
          have hlhs : ∑ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = if Even e then 1 else 0 := by
            simp only [hleg, hneg]
            induction e with
            | zero => simp
            | succ e ihe =>
              rw [Finset.sum_range_succ, ihe]
              by_cases hev : Even e
              · have hne : ¬ Even (e + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
                rw [if_pos hev, if_neg hne, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hne)]; ring
              · have h1 : Even (e + 1) := Nat.even_add_one.mpr hev
                rw [if_neg hev, if_pos h1, Even.neg_one_pow h1]; ring
          rw [hlhs]
          split_ifs with hev
          · rcases hev with ⟨q, hq⟩
            have hmem : p ^ q ∈ (p ^ e).divisors.filter (fun k => k * k ∣ p ^ e) := by
              simp only [Finset.mem_filter, Nat.mem_divisors]
              exact ⟨⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero _ hp.ne_zero⟩,
                by rw [hq, ← pow_add]⟩
            have hdiv1 : p ^ e / (p ^ q * p ^ q) = 1 := by
              rw [hq, ← pow_add, Nat.div_self (pow_pos hp.pos _)]
            have hge1 : 1 ≤ repTotal (-(n : ℤ)) (p ^ e) := by
              unfold repTotal
              let gfn : ℕ → ℕ := fun k =>
                if h : p ^ e / (k * k) = 0 then 0 else
                  letI : NeZero (p ^ e / (k * k)) := ⟨h⟩
                  sqRootCount (-(n : ℤ)) (p ^ e / (k * k))
              have hterm : 1 ≤ gfn (p ^ q) := by
                have hne1 : p ^ e / (p ^ q * p ^ q) ≠ 0 := by rw [hdiv1]; exact one_ne_zero
                simp only [gfn, dif_neg hne1]
                have hcongr_cnt : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
                    sqRootCount (-(n : ℤ)) a = sqRootCount (-(n : ℤ)) b := by
                  intro a b _ _ hab; subst hab; rfl
                haveI : NeZero 1 := ⟨one_ne_zero⟩
                haveI : NeZero (p ^ e / (p ^ q * p ^ q)) := ⟨hne1⟩
                rw [hcongr_cnt hdiv1]
                have hcard : sqRootCount (-(n : ℤ)) 1 = 1 := by
                  unfold sqRootCount
                  exact Finset.card_eq_one.mpr ⟨0, by
                    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subsingleton.elim _ _⟩⟩
                omega
              exact hterm.trans (Finset.single_le_sum (f := gfn) (fun _ _ => Nat.zero_le _) hmem)
            exact_mod_cast hge1
          · exact_mod_cast Nat.zero_le _
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hnn_pe : 0 ≤ ∑ d ∈ (p ^ e).divisors, jacobiSym (-(n : ℤ)) d := by
        have hdiv_pe : (p ^ e).divisors = (Finset.range (e + 1)).image (fun i => p ^ i) := by
          ext d
          rw [Nat.mem_divisors, Finset.mem_image]
          constructor
          · rintro ⟨hd, _⟩
            obtain ⟨a, ha, h⟩ := (Nat.dvd_prime_pow hp).mp hd
            exact ⟨a, Finset.mem_range.mpr (by omega), h.symm⟩
          · rintro ⟨a, ha, h⟩
            rw [Finset.mem_range] at ha
            exact ⟨(Nat.dvd_prime_pow hp).mpr ⟨a, by omega, h.symm⟩, pow_ne_zero e hp.ne_zero⟩
        rw [hdiv_pe, Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective hp.two_le h)]
        simp_rw [jacobiSym.pow_right]
        haveI : Fact p.Prime := ⟨hp⟩
        have hleg : jacobiSym (-(n : ℤ)) p = legendreSym p (-(n : ℤ)) :=
          (jacobiSym.legendreSym.to_jacobiSym p (-(n : ℤ))).symm
        have hne0 : ((-(n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          intro h0; exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(n : ℤ)) p).mp h0)
        rcases legendreSym.eq_one_or_neg_one (a := -(n : ℤ)) p hne0 with hpos | hneg
        · have hval : ∀ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = 1 :=
            fun i _ => by rw [hleg, hpos, one_pow]
          rw [Finset.sum_congr rfl hval]; positivity
        · have hval : ∀ i ∈ Finset.range (e + 1), jacobiSym (-(n : ℤ)) p ^ i = (-1 : ℤ) ^ i :=
            fun i _ => by rw [hleg, hneg]
          rw [Finset.sum_congr rfl hval]
          have : ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i = if Even e then 1 else 0 := by
            induction e with
            | zero => simp
            | succ e ihe =>
              rw [Finset.sum_range_succ, ihe]
              by_cases hev : Even e
              · have hne : ¬ Even (e + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
                rw [if_pos hev, if_neg hne, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hne)]; ring
              · have h1 : Even (e + 1) := Nat.even_add_one.mpr hev
                rw [if_neg hev, if_pos h1, Even.neg_one_pow h1]; ring
          rw [this]; split_ifs <;> norm_num
      have hrest : ∑ d ∈ m'.divisors, jacobiSym (-(n : ℤ)) d ≤ (repTotal (-(n : ℤ)) m' : ℤ) :=
        ih m' (by
          have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith [hmul, hm'_pos]) hm'_pos hcop_m'
      rw [← hmul, sum_jacobi_divisors_mul hcop_pm', repTotal_mul hpe_pos hm'_pos hcop_pm', Nat.cast_mul]
      exact mul_le_mul hprime_pow hrest (sum_jacobi_divisors_nonneg hm'_pos hcop_m') (by positivity)

/-- Elementary divisor bound: `τ(n) ≤ C * n ^ (1 / 16)`. -/
lemma tau_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 16 : ℝ) := by
  let S : Finset ℕ := (Finset.range (2 ^ 16)).filter Nat.Prime
  let C : ℝ := ∏ p ∈ S, (32 : ℝ)
  refine ⟨C, Finset.prod_pos fun _ _ => by norm_num, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hnrpow : (n : ℝ) ^ (1 / 16 : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (1 / 16 : ℝ)) ^ n.factorization p := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      exact_mod_cast (Nat.prod_factorization_pow_eq_self hn0).symm
    rw [hfac, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_comm]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p ∈ S then (32 : ℝ) else 1) * ((p : ℝ) ^ (1 / 16 : ℝ)) ^ n.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set e := n.factorization p
    by_cases hmem : p ∈ S
    · rw [if_pos hmem]
      have h2_le : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hp_ge2 (by norm_num)
      have hpow : (2 : ℝ) ^ ((e : ℝ) / 16) ≤ ((p : ℝ) ^ (1 / 16 : ℝ)) ^ e := by
        calc (2 : ℝ) ^ ((e : ℝ) / 16)
            = ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ e := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ ((p : ℝ) ^ (1 / 16 : ℝ)) ^ e := pow_le_pow_left₀ (by positivity) h2_le e
      have hlin : (e : ℝ) + 1 ≤ 32 * (2 : ℝ) ^ ((e : ℝ) / 16) := by
        have h1 : (e : ℝ) / 16 * Real.log 2 + 1 ≤ Real.exp (Real.log 2 * ((e : ℝ) / 16)) := by
          rw [mul_comm (Real.log 2)]; exact Real.add_one_le_exp _
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((e : ℝ) / 16)]
      have hcast : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact hlin.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    · rw [if_neg hmem, one_mul]
      have hp_big : (2 ^ 16 : ℝ) ≤ (p : ℝ) := by
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and] at hmem
        have : 2 ^ 16 ≤ p := by by_contra h; exact hmem (by omega) hpp
        exact_mod_cast this
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) := by
        have : (2 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [this]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_big) (by norm_num)
      have hpow2 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [pow_succ]; push_cast at ihe ⊢
          linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ e from one_le_pow₀ (by norm_num)]
      exact hpow2.trans (pow_le_pow_left₀ (by norm_num) h2_le e)
  rw [hcard, hnrpow]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, (if p ∈ S then (32 : ℝ) else 1) * ((p : ℝ) ^ (1 / 16 : ℝ)) ^ n.factorization p :=
        Finset.prod_le_prod (fun _ _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p ∈ S then (32 : ℝ) else 1) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (1 / 16 : ℝ)) ^ n.factorization p := Finset.prod_mul_distrib
    _ ≤ C * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (1 / 16 : ℝ)) ^ n.factorization p := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        have h1 : ∏ p ∈ n.primeFactors, (if p ∈ S then (32 : ℝ) else 1) =
            ∏ p ∈ n.primeFactors ∩ S, (32 : ℝ) := by
          rw [← Finset.prod_filter]; congr 1
        rw [h1]; change _ ≤ ∏ p ∈ S, (32 : ℝ)
        rw [← Finset.prod_sdiff (s₁ := n.primeFactors ∩ S) (s₂ := S) Finset.inter_subset_right]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by norm_num)
          (Finset.one_le_prod fun _ _ => by norm_num)

/-- Elementary lower bound: `c * n ^ (-(1 / 16)) ≤ φ(2n) / (2n)`. -/
lemma totient_div_ge_rpow :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ) := by
  let S : Finset ℕ := (Finset.range (2 ^ 16)).filter Nat.Prime
  let c : ℝ := (1 / 2 : ℝ) * ∏ p ∈ S, (1 / 2 : ℝ)
  refine ⟨c, mul_pos (by norm_num) (Finset.prod_pos fun _ _ => by norm_num), fun n hn => ?_⟩
  have h2n_pos : 0 < 2 * n := by omega
  have hphi : (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ) =
      ∏ p ∈ (2 * n).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hmul := Nat.totient_eq_mul_prod_factors (2 * n)
    have h1 : (Nat.totient (2 * n) : ℝ) = (2 * n : ℝ) * ∏ p ∈ (2 * n).primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hmul
      simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using this
    rw [h1]; field_simp
  have hprod_lb : ∀ p ∈ (2 * n).primeFactors,
      (if p ∈ S then (1 / 2 : ℝ) else (p : ℝ) ^ (-(1 / 16 : ℝ))) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    by_cases hmem : p ∈ S
    · rw [if_pos hmem]
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_ge2
      linarith
    · rw [if_neg hmem]
      have hp_big : (2 ^ 16 : ℝ) ≤ (p : ℝ) := by
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and] at hmem
        have : 2 ^ 16 ≤ p := by by_contra h; exact hmem (by omega) hpp
        exact_mod_cast this
      have h1 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) := by
        have : (2 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [this]
        exact Real.rpow_le_rpow (by positivity) hp_big (by norm_num)
      have h2 : (p : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by positivity)]
        exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
      have h3 : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ (by norm_num) hp_ge2).trans (by norm_num)
      linarith
  rw [hphi]
  calc c * (n : ℝ) ^ (-(1 / 16 : ℝ))
      ≤ (∏ p ∈ S, (1 / 2 : ℝ)) * ((2 * n : ℝ) ^ (-(1 / 16 : ℝ))) := by
        have h2 : (2 * n : ℝ) ^ (-(1 / 16 : ℝ)) = (2 : ℝ) ^ (-(1 / 16 : ℝ)) * (n : ℝ) ^ (-(1 / 16 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
        rw [h2]
        have h12 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), one_div]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (by
            calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2)
        have : c * (n : ℝ) ^ (-(1 / 16 : ℝ)) = (∏ p ∈ S, (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ))) := by
          simp only [c]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h12 (by positivity))
          (Finset.prod_nonneg fun _ _ => by norm_num)
    _ ≤ (∏ p ∈ (2 * n).primeFactors, if p ∈ S then (1 / 2 : ℝ) else 1) *
          ∏ p ∈ (2 * n).primeFactors, if p ∈ S then 1 else (p : ℝ) ^ (-(1 / 16 : ℝ)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
        · have h1 : ∏ p ∈ (2 * n).primeFactors, (if p ∈ S then (1 / 2 : ℝ) else 1) =
              ∏ p ∈ (2 * n).primeFactors ∩ S, (1 / 2 : ℝ) := by
            rw [← Finset.prod_filter]; congr 1
          rw [h1, ← Finset.prod_sdiff (s₁ := (2 * n).primeFactors ∩ S) (s₂ := S) Finset.inter_subset_right]
          exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => by norm_num)
            (Finset.prod_le_one (fun _ _ => by norm_num) (fun _ _ => by norm_num))
        · have hfac : (2 * n : ℝ) ^ (-(1 / 16 : ℝ)) =
              ∏ p ∈ (2 * n).primeFactors, ((p : ℝ) ^ (-(1 / 16 : ℝ))) ^ (2 * n).factorization p := by
            have hf : (2 * n : ℝ) = ∏ p ∈ (2 * n).primeFactors, (p : ℝ) ^ (2 * n).factorization p := by
              exact_mod_cast (Nat.prod_factorization_pow_eq_self h2n_pos.ne').symm
            rw [hf, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), mul_comm]
          rw [hfac]
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have h1 : (p : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpp.one_le) (by norm_num)
          have hfe : 1 ≤ (2 * n).factorization p :=
            Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
          split_ifs
          · exact pow_le_one₀ (by positivity) h1
          · exact pow_le_of_le_one (by positivity) h1 (by omega)
    _ = ∏ p ∈ (2 * n).primeFactors, (if p ∈ S then (1 / 2 : ℝ) else (p : ℝ) ^ (-(1 / 16 : ℝ))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => by split_ifs <;> ring
    _ ≤ ∏ p ∈ (2 * n).primeFactors, (1 - (p : ℝ)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => by split_ifs <;> positivity) hprod_lb

end MO33411.Divisors


-- ===== Siegel.lean =====

/-!
# Estermann–Siegel lower bound for real Dirichlet L-functions at s = 1

Proves that for every `ε > 0`, there exists `c > 0` such that for every
modulus `q ≥ 1` and every non-principal real primitive Dirichlet character
`χ : DirichletCharacter ℂ q`, we have
  `c * (q : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ 1).re`.

Also proves positivity and real-valuedness of `L(1, χ)` for non-principal
real characters, and the elementary Dirichlet integral representation for
both `riemannZeta` and `LFunction χ` on `{s : ℂ | 0 < s.re}`.
-/

open Complex Filter MeasureTheory Set Topology

namespace MO33411.Siegel

/-! ### 1. Shared Dirichlet integral representation (Abel summation) -/

private lemma hasDerivAt_inv_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z - 1))
      (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)) s := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
  have h2 := h1.const_cpow (Or.inl h0)
  convert h2 using 1
  rw [Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log ht.le]
  ring

private lemma norm_cpow_ofReal_neg {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

private lemma integrableOn_log_mul_rpow {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => Real.log t * t ^ (-σ - 1)) (Ioi 1) volume := by
  have h_half : 0 < σ / 2 := half_pos hσ
  have hdom : IntegrableOn (fun t : ℝ => (2 / σ) * t ^ (-(σ / 2) - 1)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -(σ / 2) - 1) (c := 1) (by linarith) zero_lt_one).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono fun t ht => ne_of_gt (zero_lt_one.trans ht)).mul
      (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (zero_lt_one.trans ht)))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg ht0.le _))]
    have hle : Real.log t ≤ (2 / σ) * t ^ (σ / 2) := by
      have h1 : (σ / 2) * Real.log t ≤ Real.exp (Real.log t * (σ / 2)) := by
        rw [mul_comm (Real.log t)]
        exact (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos ht0] at h1
      have h2 : Real.log t ≤ t ^ (σ / 2) / (σ / 2) := by
        rw [le_div_iff₀ h_half]; linarith
      linarith [show t ^ (σ / 2) / (σ / 2) = (2 / σ) * t ^ (σ / 2) by field_simp]
    calc Real.log t * t ^ (-σ - 1)
        ≤ ((2 / σ) * t ^ (σ / 2)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
      _ = (2 / σ) * (t ^ (σ / 2) * t ^ (-σ - 1)) := by ring
      _ = (2 / σ) * t ^ (-(σ / 2) - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

private lemma differentiableOn_mellin_aux {g : ℝ → ℂ} {B : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (1 : ℝ))))
    (hg_bd : ∀ t : ℝ, 1 < t → ‖g t‖ ≤ B) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ t in Ioi (1 : ℝ), g t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hg_bd 2 one_lt_two)
  have hσ₀ : 0 < s₀.re := hs₀
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hσ₀
  let F : ℂ → ℝ → ℂ := fun s t => g t * (t : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s t => g t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))
  let bound : ℝ → ℝ := fun t => B * (Real.log t * t ^ (-r - 1))
  have hball : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 1)) :=
    Eventually.of_forall fun s => hg_meas.mul <|
      (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun t ht =>
        Or.inl (by simpa using zero_lt_one.trans ht)).aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F s₀) (volume.restrict (Ioi 1)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -s₀.re - 1) (c := 1) (by linarith) zero_lt_one).const_mul B).mono'
      (hg_meas.mul <| (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
        Or.inl (by simpa using zero_lt_one.trans ht)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_ofReal_neg ht0]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_right (hg_bd t ht) (Real.rpow_nonneg ht0.le _)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 1)) := by
    refine hg_meas.mul <| ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans ht).ne'))).mul ?_
    exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
      Or.inl (by simpa using zero_lt_one.trans ht)
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 1), ∀ s ∈ Metric.ball s₀ r, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hre : r ≤ s.re := by
      have := abs_sub_lt_iff.mp ((Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs))
      change s.re - s₀.re < r ∧ s₀.re - s.re < r at this
      have hr_eq : r = s₀.re / 2 := rfl
      linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      norm_cpow_ofReal_neg ht0]
    simp only [sub_re, neg_re, one_re]
    have hrpow : t ^ (-s.re - 1) ≤ t ^ (-r - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    exact mul_le_mul (hg_bd t ht) (mul_le_mul_of_nonneg_left hrpow hlog_nn)
      (mul_nonneg hlog_nn (Real.rpow_nonneg ht0.le _)) hB
  have hbound_int : Integrable bound (volume.restrict (Ioi 1)) :=
    (integrableOn_log_mul_rpow hr).const_mul B
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 1), ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z => F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    exact (hasDerivAt_inv_cpow (zero_lt_one.trans ht) s).const_mul (g t)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    h_bd hbound_int h_diff).2.differentiableAt).differentiableWithinAt

private lemma integral_Ico_inv_cpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 0) :
    s * ∫ t in Ico (n : ℝ) ((n + 1 : ℕ) : ℝ), (t : ℂ) ^ (-s - 1) =
      ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ x ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => -(t : ℂ) ^ (-s) / s) ((x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s))
        ((-s) * (x : ℂ) ^ (-s - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx0.ne' (neg_ne_zero.mpr hs)
    have h2 : HasDerivAt (fun t : ℝ => -(t : ℂ) ^ (-s) / s)
        (-((-s) * (x : ℂ) ^ (-s - 1)) / s) x := h1.neg.div_const s
    convert h2 using 1
    field_simp [hs]
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
      Or.inl (by simpa using lt_of_lt_of_le hn0 ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hs]
  push_cast; ring

private lemma abel_integral_eq_tsum {a : ℕ → ℂ} {B : ℝ}
    (hB : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, a k‖ ≤ B)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 (Nat.floor t), a k) * (t : ℂ) ^ (-s - 1) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
  have hs0 : s ≠ 0 := fun h => by subst h; norm_num at hs
  have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hσ : 0 < s.re := by linarith
  have hfloor_meas : AEStronglyMeasurable (fun t : ℝ => S (Nat.floor t)) (volume.restrict (Ioi 1)) := by
    have : Measurable (fun t : ℝ => S (Nat.floor t)) :=
      (measurable_of_countable S).comp Nat.measurable_floor
    exact this.aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ => S (Nat.floor t) * (t : ℂ) ^ (-s - 1)) (Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (c := 1) (by linarith) zero_lt_one).const_mul B).mono'
      (hfloor_meas.mul <| (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
        Or.inl (by simpa using zero_lt_one.trans ht)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_ofReal_neg ht0]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg ht0.le _)
  have hIoi_Ici : (∫ t in Ioi (1 : ℝ), S (Nat.floor t) * (t : ℂ) ^ (-s - 1)) =
      ∑' n : ℕ, ∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        S (Nat.floor t) * (t : ℂ) ^ (-s - 1) := by
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hcov : Ici (1 : ℝ) = ⋃ n : ℕ, Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Ico]
      constructor
      · intro ht
        have hf : 1 ≤ Nat.floor t := Nat.le_floor (by simpa using ht)
        refine ⟨Nat.floor t - 1, ?_, ?_⟩
        · have : ((Nat.floor t - 1 + 1 : ℕ) : ℝ) = (Nat.floor t : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hf
          rw [this]; exact Nat.floor_le (by linarith)
        · have : ((Nat.floor t - 1 + 2 : ℕ) : ℝ) = (Nat.floor t : ℝ) + 1 := by
            have h' : Nat.floor t - 1 + 2 = Nat.floor t + 1 := by omega
            exact_mod_cast h'
          rw [this]; exact Nat.lt_floor_add_one t
      · rintro ⟨n, hn, _⟩
        exact le_trans (by exact_mod_cast Nat.succ_pos n) hn
    have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (by omega)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hy
      have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
      linarith [hx.2, hy.1]
    have hint_Ici : IntegrableOn (fun t : ℝ => S (Nat.floor t) * (t : ℂ) ^ (-s - 1)) (Ici 1) volume :=
      hint.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [hcov] at hint_Ici ⊢
    exact MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) hdisj hint_Ici
  have hpiece : ∀ n : ℕ, s * ∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      S (Nat.floor t) * (t : ℂ) ^ (-s - 1) =
        S (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
    intro n
    have hcongr : ∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        S (Nat.floor t) * (t : ℂ) ^ (-s - 1) =
        ∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        S (n + 1) * (t : ℂ) ^ (-s - 1) := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have hf : Nat.floor t = n + 1 := (Nat.floor_eq_iff (by
        have : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
        linarith [ht.1])).mpr ⟨ht.1, by have := ht.2; push_cast at this ⊢; linarith⟩
      rw [hf]
    rw [hcongr, integral_const_mul, mul_left_comm, integral_Ico_inv_cpow (Nat.succ_pos n) hs0]
  rw [hIoi_Ici, ← tsum_mul_left]
  simp_rw [hpiece]
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, S (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
        (∑ n ∈ Finset.range N, a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) -
          S N * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hS : S (N + 1) = S N + a (N + 1) := by
        simp only [S]
        rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
          ext k; simp; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      have hpow : ((N + 1 : ℕ) : ℂ) ^ (-s) = (((N + 1 : ℕ) : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_neg]
      rw [hS, div_eq_mul_inv, ← hpow]
      ring
  have htail : Tendsto (fun N : ℕ => S N * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => B * ((N + 1 : ℕ) : ℝ) ^ (-s.re))
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · rw [norm_mul, show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_ofReal_neg (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
      exact mul_le_mul_of_nonneg_right (hB N) (Real.rpow_nonneg (by positivity) _)
    · have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hσ
      simpa using (h2.comp h1).const_mul B
  have ha_summ : LSeriesSummable a s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 2 * B) (fun n hn => ?_) hs
    have hS : a n = S n - S (n - 1) := by
      simp only [S]
      have : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by ext k; simp; omega
      rw [this, Finset.sum_insert (by simp; omega)]
      ring
    rw [hS]
    calc ‖S n - S (n - 1)‖ ≤ ‖S n‖ + ‖S (n - 1)‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB n) (hB (n - 1))
      _ = 2 * B := by ring
  have hlhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 (LSeries a s)) := by
    have hsum : HasSum (fun n : ℕ => LSeries.term a s (n + 1)) (LSeries a s) := by
      have h0 : HasSum (LSeries.term a s) (LSeries a s) := ha_summ.hasSum
      rw [← hasSum_nat_add_iff' 1] at h0
      simpa [LSeries.term_zero] using h0
    convert hsum.tendsto_sum_nat using 1
    ext N; refine Finset.sum_congr rfl fun n _ => ?_
    simp
  have hrhs_tend : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, S (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)))
      atTop (𝓝 (LSeries a s)) := by
    simp_rw [hpart]
    simpa using hlhs.sub htail
  have hsum_rhs : Summable (fun n : ℕ =>
      S (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => B * ‖s‖ *
      (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) / s.re) ?_ ?_
    · have htend : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hσ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have htele : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have heq : ∀ N : ℕ, ∑ n ∈ Finset.range N,
              (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) =
              1 - ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
            intro N; induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          simp_rw [heq]; simpa using tendsto_const_nhds.sub htend
        · intro n; exact sub_nonneg.mpr <|
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (by exact_mod_cast Nat.le_succ (n + 1)) (by linarith)
      exact (htele.summable.mul_left (B * ‖s‖)).div_const s.re
    · intro n
      rw [← hpiece n, norm_mul]
      have hbd : ‖∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          S (Nat.floor t) * (t : ℂ) ^ (-s - 1)‖ ≤
          ∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), B * t ^ (-s.re - 1) := by
        refine norm_integral_le_of_norm_le ?_ ?_
        · exact (ContinuousOn.integrableOn_Icc (by
            exact (continuousOn_id.rpow_const fun t ht => Or.inl (by
              have : (0 : ℝ) < (n + 1 : ℕ) := by positivity
              dsimp only [id]; linarith [ht.1])).const_mul B)).mono_set Ico_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          rw [norm_mul, norm_cpow_ofReal_neg ht0]
          simp only [sub_re, neg_re, one_re]
          exact mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg ht0.le _)
      have heval : ∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), B * t ^ (-s.re - 1) =
          B * (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
        rw [integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle, integral_rpow (Or.inr ⟨by linarith, by
            rw [uIcc_of_le hle]; intro h0; have : (0 : ℝ) < (n + 1 : ℕ) := by positivity
            linarith [h0.1]⟩)]
        have : -s.re - 1 + 1 = -s.re := by ring
        rw [this]; field_simp [hσ.ne']; ring
      calc ‖s‖ * ‖∫ t in Ico ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
              S (Nat.floor t) * (t : ℂ) ^ (-s - 1)‖
          ≤ ‖s‖ * (B * (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
            mul_le_mul_of_nonneg_left (hbd.trans_eq heval) (norm_nonneg _)
        _ = B * ‖s‖ * (((n + 1 : ℕ) : ℝ) ^ (-s.re) - ((n + 2 : ℕ) : ℝ) ^ (-s.re)) / s.re := by ring
  exact (tendsto_nhds_unique hsum_rhs.hasSum.tendsto_sum_nat hrhs_tend).symm

/-- Dirichlet integral representation of `L(s, χ)` for non-principal `χ` and `0 < s.re`. -/
lemma LFunction_eq_integral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-s - 1) := by
  have hsum0 : ∑ k : ZMod q, χ k = 0 := by
    have : ∃ a : (ZMod q)ˣ, χ a ≠ 1 := by
      by_contra h; push Not at h; apply hχ; ext x
      exact (h x).trans (MulChar.one_apply x.isUnit).symm
    obtain ⟨a, ha⟩ := this
    have hmul : χ a * ∑ k : ZMod q, χ k = ∑ k : ZMod q, χ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => (a : ZMod q) * k) (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => (a.isUnit.mul_left_cancel h))
        (fun y _ => ⟨(a⁻¹ : ZMod q) * y, Finset.mem_univ _, by simp [← mul_assoc]⟩)
        (fun k _ => (map_mul χ _ _).symm)
    have : (χ a - 1) * ∑ k : ZMod q, χ k = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha)
  have hS_bd : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ (q : ℝ) := by
    intro n
    have hperiod : ∀ m : ℕ, ∑ k ∈ Finset.Icc (m + 1) (m + q), χ k = 0 := by
      intro m
      rw [← hsum0]
      refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy hxy
        simp only [Finset.mem_Icc] at hx hy
        have hm : x ≡ y [MOD q] := (ZMod.natCast_eq_natCast_iff x y q).mp hxy
        rcases le_total y x with h | h
        · have hd : q ∣ x - y := (Nat.modEq_iff_dvd' h).mp hm.symm
          rcases eq_or_ne (x - y) 0 with h0 | h0
          · omega
          · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
        · have hd : q ∣ y - x := (Nat.modEq_iff_dvd' h).mp hm
          rcases eq_or_ne (y - x) 0 with h0 | h0
          · omega
          · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
      · intro y _
        have hq : 0 < q := NeZero.pos q
        let r : ℕ := (y.val + q - (m + 1) % q) % q
        refine ⟨m + 1 + r, ?_, ?_⟩
        · simp only [Finset.mem_Icc]
          have : r < q := Nat.mod_lt _ hq
          omega
        · have : ((m + 1 + r : ℕ) : ZMod q) = ((m + 1 + (y.val + q - (m + 1) % q) : ℕ) : ZMod q) := by
            apply (ZMod.natCast_eq_natCast_iff _ _ q).mpr
            rw [Nat.ModEq, Nat.add_mod, Nat.add_mod (m + 1), Nat.mod_mod]
          rw [this]
          have hmod_le : (m + 1) % q ≤ y.val + q := by
            have := Nat.mod_lt (m + 1) hq; omega
          have hcalc : (m + 1 + (y.val + q - (m + 1) % q) : ℕ) ≡ y.val [MOD q] := by
            rw [Nat.ModEq]
            have h1 : m + 1 + (y.val + q - (m + 1) % q) = q * ((m + 1) / q + 1) + y.val := by
              have hdm : q * ((m + 1) / q) + (m + 1) % q = m + 1 := Nat.div_add_mod (m + 1) q
              rw [mul_add, mul_one]; omega
            rw [h1, Nat.add_comm, Nat.add_mul_mod_self_left]
          simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr hcalc
    have hred : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, χ k = ∑ k ∈ Finset.Icc 1 (n % q), χ k := by
      intro n
      have hq : 0 < q := NeZero.pos q
      induction n using Nat.strongRecOn with
      | _ n ih =>
        by_cases h : n < q
        · rw [Nat.mod_eq_of_lt h]
        · have hge : q ≤ n := not_lt.mp h
          have hsplit : Finset.Icc 1 n = Finset.Icc 1 (n - q) ∪ Finset.Icc (n - q + 1) (n - q + q) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj : Disjoint (Finset.Icc 1 (n - q)) (Finset.Icc (n - q + 1) (n - q + q)) := by
            rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsplit, Finset.sum_union hdj, hperiod (n - q), add_zero, ih (n - q) (by omega),
            Nat.mod_eq_sub_mod hge]
    rw [hred]
    calc ‖∑ k ∈ Finset.Icc 1 (n % q), χ k‖
        ≤ ∑ k ∈ Finset.Icc 1 (n % q), ‖χ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 (n % q), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            by_cases hu : IsUnit (k : ZMod q)
            · obtain ⟨u, hu⟩ := hu
              have hpow : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
                rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                  Units.val_one, map_one, norm_one]
              rw [← hu]
              by_contra hlt; push Not at hlt
              have : 1 < ‖χ u‖ ^ Fintype.card (ZMod q)ˣ :=
                one_lt_pow₀ hlt Fintype.card_ne_zero
              linarith
            · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
      _ = ((n % q : ℕ) : ℝ) := by simp
      _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le
  have hS_meas : AEStronglyMeasurable (fun t : ℝ => ∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k)
      (volume.restrict (Ioi 1)) :=
    ((measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k)).comp
      Nat.measurable_floor).aestronglyMeasurable
  have hdiff_rhs : DifferentiableOn ℂ
      (fun s : ℂ => s * ∫ t in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} :=
    differentiableOn_id.mul (differentiableOn_mellin_aux hS_meas fun t _ => hS_bd _)
  have hdiff_lhs : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hopen : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hconn : IsPreconnected {s : ℂ | 0 < s.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have heq : EqOn (DirichletCharacter.LFunction χ)
      (fun s : ℂ => s * ∫ t in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} :=
    (hdiff_lhs.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
      (hdiff_rhs.analyticOnNhd hopen) hconn (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re})
      (by
        filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
        rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
        exact abel_integral_eq_tsum (a := fun n => χ n) hS_bd hz)
  exact heq hs

/-- Integral representation of `riemannZeta s` on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
lemma riemannZeta_eq_integral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s / (s - 1) - s * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).inter isOpen_compl_singleton
  have hU_conn : IsPreconnected {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    have hpc : IsPathConnected {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
      refine ⟨2, by norm_num, fun z hz => ?_⟩
      by_cases hcol : z.im = 0
      · -- route through 2 + I
        let γ1 : Path (2 : ℂ) (2 + Complex.I) :=
          ⟨⟨fun t => (2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I, by continuity⟩, by simp, by simp⟩
        let γ2 : Path (2 + Complex.I) z :=
          ⟨⟨fun t => ((1 - (t : ℝ)) : ℂ) * (2 + Complex.I) + ((t : ℝ) : ℂ) * z, by continuity⟩, by simp, by simp⟩
        refine ⟨γ1.trans γ2, fun t => ?_⟩
        simp only [Path.trans_apply]
        split_ifs with ht
        · refine ⟨?_, ?_⟩
          · simp [γ1]
          · intro heq; have := congrArg Complex.re heq; simp [γ1] at this
        · have ht1 : (0 : ℝ) ≤ 2 * (t : ℝ) - 1 := by linarith
          have ht2 : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.2.2]
          set u : ℝ := 2 * (t : ℝ) - 1
          refine ⟨?_, ?_⟩
          · simp only [γ2, Path.coe_mk_mk, add_re, mul_re, sub_re, one_re, ofReal_re, ofReal_im,
              I_re, sub_zero, add_zero, sub_im, one_im, zero_mul, re_ofNat]
            have : 0 < z.re := hz.1
            nlinarith
          · intro heq
            have him := congrArg Complex.im heq
            simp only [γ2, Path.coe_mk_mk, add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im,
              I_im, sub_zero, add_zero, sub_im, one_im, zero_mul, hcol, im_ofNat] at him
            have hu1 : u = 1 := by linarith
            have heq' : z = 1 := by
              simp only [γ2, Path.coe_mk_mk] at heq
              rw [show (2 * (t : ℝ) - 1) = u from rfl] at heq
              simpa [hu1] using heq
            exact hz.2 (Complex.ext (congrArg Complex.re heq') (by simp [hcol]))
      · -- straight line from 2 to z stays off 1 since im ≠ 0 for t > 0
        refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) : ℂ) * (2 : ℂ) + ((t : ℝ) : ℂ) * z, by continuity⟩, by simp, by simp⟩,
          fun t => ?_⟩
        refine ⟨?_, ?_⟩
        · simp only [Path.coe_mk_mk, add_re, mul_re, sub_re, one_re, ofReal_re, ofReal_im,
            mul_zero, zero_mul, sub_zero, re_ofNat, im_ofNat]
          have h0 : 0 ≤ (t : ℝ) := t.2.1
          have h1 : (t : ℝ) ≤ 1 := t.2.2
          have hre : 0 < z.re := hz.1
          by_cases ht0 : (t : ℝ) = 0
          · simp [ht0]
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne h0 (Ne.symm ht0)
            nlinarith
        · intro heq
          have him := congrArg Complex.im heq
          simp only [Path.coe_mk_mk, add_im, mul_im, ofReal_re, ofReal_im,
            mul_zero, zero_mul, im_ofNat, add_zero, zero_add, sub_im, one_im, sub_self] at him
          have ht0 : (t : ℝ) = 0 := (mul_eq_zero.mp (by simpa using him)).resolve_right hcol
          have hre := congrArg Complex.re heq
          simp [ht0] at hre
    exact hpc.isConnected.isPreconnected
  have hfract_meas : AEStronglyMeasurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) := by
    have hm : Measurable (Int.fract : ℝ → ℝ) :=
      measurable_id.sub ((measurable_from_top (α := ℤ) (f := fun k : ℤ => (k : ℝ))).comp Int.measurable_floor)
    exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
  have hdiff_rhs : DifferentiableOn ℂ
      (fun z : ℂ => z / (z - 1) - z * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    refine (differentiableOn_id.div (differentiableOn_id.sub_const 1)
      (fun z hz => sub_ne_zero.mpr hz.2)).sub ?_
    exact differentiableOn_id.mul
      ((differentiableOn_mellin_aux hfract_meas fun t _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
        exact (Int.fract_lt_one t).le).mono fun z hz => hz.1)
  have hdiff_lhs : DifferentiableOn ℂ riemannZeta {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    differentiableOn_riemannZeta.mono fun _ hz => hz.2
  have heq : EqOn riemannZeta
      (fun z : ℂ => z / (z - 1) - z * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    refine (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hdiff_rhs.analyticOnNhd hU_open) hU_conn (by norm_num : (2 : ℂ) ∈ _) ?_
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz1 : z ≠ 1 := fun h => by subst h; norm_num at hz
    have hz0 : z ≠ 0 := fun h => by subst h; norm_num at hz
    have hσ : 1 < z.re := hz
    -- Compare zeta(z) = ∑_{n=1}^∞ n^{-z} with z ∫_1^∞ ⌊t⌋ t^{-z-1} dt
    rw [zeta_eq_tsum_one_div_nat_cpow hσ]
    have hfloor_eq : ∀ t : ℝ, (Int.floor t : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := fun t => by
      have h : (Int.floor t : ℝ) + Int.fract t = t := Int.floor_add_fract t
      have hc : (Int.floor t : ℂ) + ((Int.fract t : ℝ) : ℂ) = (t : ℂ) := by exact_mod_cast h
      linear_combination hc
    have ht_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re) (c := 1) (by linarith) zero_lt_one).mono'
        ((Complex.continuous_ofReal.continuousOn.mul
          (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
            Or.inl (by simpa using zero_lt_one.trans ht))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_cpow_ofReal_neg ht0]
      simp only [sub_re, neg_re, one_re]
      rw [← Real.rpow_one_add' ht0.le (by linarith)]
      ring_nf; exact le_rfl
    have hf_int : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (c := 1) (by linarith) zero_lt_one).mono'
        (hfract_meas.mul <| (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
          Or.inl (by simpa using zero_lt_one.trans ht)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t), norm_cpow_ofReal_neg ht0]
      simp only [sub_re, neg_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
    have hmain_int : z * ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-z - 1) = z / (z - 1) := by
      have hcongr : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-z - 1) =
          ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
        calc (t : ℂ) * (t : ℂ) ^ (-z - 1)
            = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-z - 1) := by rw [Complex.cpow_one]
          _ = (t : ℂ) ^ (1 + (-z - 1)) := (Complex.cpow_add _ _ ht0).symm
          _ = (t : ℂ) ^ (-z) := by ring_nf
      rw [hcongr, integral_Ioi_cpow_of_lt (by simp; linarith : (-z).re < -1) zero_lt_one]
      have hne : -z + 1 ≠ 0 := by intro h; exact hz1 (by linear_combination -h)
      rw [Complex.ofReal_one, Complex.one_cpow]
      field_simp [hne, sub_ne_zero.mpr hz1]
      ring
    -- Use interval integral on (1, N) and take N → ∞
    have hpart : ∀ N : ℕ, 1 ≤ N →
        z * ∫ t in Ioc (1 : ℝ) (N : ℝ), (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1) =
          (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℂ) ^ z)⁻¹) - ((N - 1 : ℕ) : ℂ) * ((N : ℂ) ^ z)⁻¹ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        have hsplit : Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ) =
            Ioc (1 : ℝ) (N : ℝ) ∪ Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hN) (by exact_mod_cast Nat.le_succ N)).symm
        have hdj : Disjoint (Ioc (1 : ℝ) (N : ℝ)) (Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hint1 : IntegrableOn (fun t : ℝ => (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1))
            (Ioc 1 (N : ℝ)) volume := by
          refine ((ContinuousOn.integrableOn_Icc (by
            exact (continuousOn_id.rpow_const (p := -z.re - 1) fun t ht => Or.inl (by
              dsimp only [id]; linarith [ht.1])).const_mul (N : ℝ))).mono_set
            Ioc_subset_Icc_self).mono' ?_ ?_
          · exact (((measurable_of_countable (fun n : ℕ => (n : ℂ))).comp Nat.measurable_floor).aestronglyMeasurable.mul
              ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
                Or.inl (by simpa using zero_lt_one.trans ht.1)).aestronglyMeasurable measurableSet_Ioc))
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have ht0 : 0 < t := zero_lt_one.trans ht.1
            rw [norm_mul, Complex.norm_natCast, norm_cpow_ofReal_neg ht0]
            simp only [sub_re, neg_re, one_re]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.floor_le_of_le ht.2)) (Real.rpow_nonneg ht0.le _)
        have hint2 : IntegrableOn (fun t : ℝ => (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1))
            (Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ)) volume := by
          have hbase : IntegrableOn (fun t : ℝ => (N : ℂ) * (t : ℂ) ^ (-z - 1))
              (Ico (N : ℝ) ((N + 1 : ℕ) : ℝ)) volume :=
            ((ContinuousOn.integrableOn_Icc (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
              Or.inl (by simpa using lt_of_lt_of_le (by exact_mod_cast hN : (0 : ℝ) < N) ht.1))).mono_set
              Ico_subset_Icc_self).const_mul (N : ℂ)
          refine (hbase.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun_ae ?_
          have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ)),
              t ∈ Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
            rw [← MeasureTheory.ae_restrict_congr_set Ioo_ae_eq_Ioc]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [hae] with t ht
          have hf : Nat.floor t = N := (Nat.floor_eq_iff (by
            have : (0 : ℝ) ≤ N := by positivity
            linarith [ht.1])).mpr ⟨ht.1.le, by simpa using ht.2⟩
          rw [hf]
        rw [hsplit, setIntegral_union hdj measurableSet_Ioc hint1 hint2, mul_add, ih]
        have hstep : z * ∫ t in Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ), (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1) =
            (N : ℂ) * (((N : ℂ) ^ (-z)) - ((N + 1 : ℕ) : ℂ) ^ (-z)) := by
          rw [← MeasureTheory.integral_Ico_eq_integral_Ioc]
          have hcongr : ∫ t in Ico (N : ℝ) ((N + 1 : ℕ) : ℝ), (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1) =
              ∫ t in Ico (N : ℝ) ((N + 1 : ℕ) : ℝ), (N : ℂ) * (t : ℂ) ^ (-z - 1) := by
            refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
            have hf : Nat.floor t = N := (Nat.floor_eq_iff (by linarith [ht.1, (by positivity : (0:ℝ) ≤ N)])).mpr
              ⟨ht.1, by simpa using ht.2⟩
            rw [hf]
          rw [hcongr, integral_const_mul, mul_left_comm, integral_Ico_inv_cpow hN hz0]
        rw [hstep, show N + 1 - 1 = N from rfl]
        have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by ext k; simp; omega
        rw [hIcc, Finset.sum_insert (by simp; omega)]
        simp only [Complex.cpow_neg]
        have : (N : ℂ) = ((N - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hN).symm
        rw [this]; ring
    have hfl_eq : ∀ t : ℝ, 1 < t → (Nat.floor t : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := fun t ht => by
      have h1 : (Nat.floor t : ℝ) = (Int.floor t : ℝ) := by
        exact_mod_cast Int.natCast_floor_eq_floor (by linarith)
      rw [← Complex.ofReal_natCast, h1, Complex.ofReal_intCast, hfloor_eq]
    have hlhs_tend : Tendsto (fun N : ℕ =>
        z * ∫ t in Ioc (1 : ℝ) (N : ℝ), (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1))
        atTop (𝓝 (z / (z - 1) - z * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))) := by
      have heq_int : ∀ N : ℕ, 1 ≤ N →
          z * ∫ t in Ioc (1 : ℝ) (N : ℝ), (Nat.floor t : ℂ) * (t : ℂ) ^ (-z - 1) =
            z * ∫ t in Ioc (1 : ℝ) (N : ℝ),
              ((t : ℂ) * (t : ℂ) ^ (-z - 1) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
        intro N _
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [hfl_eq t ht.1]; ring
      have htend_full : Tendsto (fun N : ℕ =>
          ∫ t in Ioc (1 : ℝ) (N : ℝ),
            ((t : ℂ) * (t : ℂ) ^ (-z - 1) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)))
          atTop (𝓝 (∫ t in Ioi (1 : ℝ),
            ((t : ℂ) * (t : ℂ) ^ (-z - 1) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)))) := by
        have hdiff_int := ht_int.sub hf_int
        have h := MeasureTheory.tendsto_setIntegral_of_monotone
          (f := fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-z - 1) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
          (s := fun N : ℕ => Ioc (1 : ℝ) (N : ℝ))
          (fun _ => measurableSet_Ioc)
          (fun i j hij => Ioc_subset_Ioc_right (by exact_mod_cast hij))
          (by
            rw [show (⋃ N : ℕ, Ioc (1 : ℝ) (N : ℝ)) = Ioi (1 : ℝ) by
              ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
              exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Nat.ceil t, h, Nat.le_ceil t⟩⟩]
            exact hdiff_int)
        rwa [show (⋃ N : ℕ, Ioc (1 : ℝ) (N : ℝ)) = Ioi (1 : ℝ) by
          ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
          exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Nat.ceil t, h, Nat.le_ceil t⟩⟩] at h
      have hconv := htend_full.const_mul z
      rw [integral_sub ht_int hf_int, mul_sub, hmain_int] at hconv
      exact hconv.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (heq_int N hN).symm)
    have hrhs_tend : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℂ) ^ z)⁻¹) - ((N - 1 : ℕ) : ℂ) * ((N : ℂ) ^ z)⁻¹)
        atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℂ) ^ z))) := by
      have htail : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℂ) * ((N : ℂ) ^ z)⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ => (N : ℝ) ^ (1 - z.re))
          (fun _ => norm_nonneg _) (fun N => ?_) ?_
        · by_cases hN : N = 0
          · have hne : (1 - z.re) ≠ 0 := by linarith
            simp [hN, Real.zero_rpow hne]
          · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
            rw [norm_mul, Complex.norm_natCast, norm_inv,
              show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_cpow_eq_rpow_re_of_pos hNp]
            calc ((N - 1 : ℕ) : ℝ) * ((N : ℝ) ^ z.re)⁻¹
                ≤ (N : ℝ) * ((N : ℝ) ^ z.re)⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
              _ = (N : ℝ) ^ (1 - z.re) := by
                  rw [Real.rpow_sub hNp, Real.rpow_one, div_eq_mul_inv]
        · refine ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp tendsto_natCast_atTop_atTop).congr fun N => ?_
          dsimp only [Function.comp_apply]
          congr 1; ring
      have hs1 : Summable (fun n : ℕ => 1 / ((n : ℂ) ^ z)) := by
        have h := Complex.summable_one_div_nat_cpow.mpr hσ
        exact h
      have hsum_tend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℂ) ^ z)⁻¹)
          atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℂ) ^ z))) := by
        refine hs1.hasSum.tendsto_sum_nat.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hz0, div_zero, zero_add]
        simp only [one_div]
      simpa using hsum_tend.sub htail
    exact tendsto_nhds_unique hrhs_tend (hlhs_tend.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN; exact hpart N hN))
  exact heq ⟨hs, hs1⟩

/-! ### 2. Elementary bounds on `riemannZeta` and `LFunction` -/

lemma norm_riemannZeta_le_of_sphere {s : ℂ} (hs : s ∈ Metric.sphere (2 : ℂ) (3 / 2)) :
    ‖riemannZeta s‖ ≤ 14 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hs
  have hre : (1 / 2 : ℝ) ≤ s.re := by
    have := abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hs.le)
    simp only [sub_re, re_ofNat] at this; linarith
  have hnorm : ‖s‖ ≤ 7 / 2 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 3 / 2 + 2 := by rw [hs]; norm_num
      _ = 7 / 2 := by norm_num
  have hs1_norm : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have htri : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by
      have := norm_sub_le (s - 1) (1 : ℂ)
      rw [show (s - 1) - 1 = s - 2 by ring] at this; exact this
    rw [hs, norm_one] at htri; linarith
  have hs1 : s ≠ 1 := fun h => by subst h; norm_num at hs1_norm
  rw [riemannZeta_eq_integral (by linarith) hs1]
  have hint_le : ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ 1 / s.re := by
    calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
          refine norm_integral_le_of_norm_le
            (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (c := 1) (by linarith) zero_lt_one) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t),
            norm_cpow_ofReal_neg ht0]
          simp only [sub_re, neg_re, one_re]
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
      _ = -(1 : ℝ) ^ (-s.re) / (-s.re) := by
          rw [integral_Ioi_rpow_of_lt (a := -s.re - 1) (c := 1) (by linarith) zero_lt_one,
            show -s.re - 1 + 1 = -s.re by ring]
      _ = 1 / s.re := by rw [Real.one_rpow]; field_simp
  calc ‖s / (s - 1) - s * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ + ‖s * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
        rw [norm_div, norm_mul]
    _ ≤ (7 / 2) / (1 / 2) + (7 / 2) * (1 / (1 / 2)) := by
        refine add_le_add ?_ ?_
        · exact div_le_div₀ (by norm_num) hnorm (by norm_num) hs1_norm
        · exact mul_le_mul hnorm (hint_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hre))
            (norm_nonneg _) (by norm_num)
    _ = 14 := by norm_num

lemma norm_char_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ‖χ k‖ ≤ 1 := by
  by_cases hu : IsUnit k
  · obtain ⟨u, rfl⟩ := hu
    have hpow : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one, norm_one]
    by_contra hlt; push Not at hlt
    linarith [one_lt_pow₀ hlt (Fintype.card_ne_zero (α := (ZMod q)ˣ))]
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

lemma partial_sum_char_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ (q : ℝ) := by
  have hsum0 : ∑ k : ZMod q, χ k = 0 := by
    have : ∃ a : (ZMod q)ˣ, χ a ≠ 1 := by
      by_contra h; push Not at h; apply hχ; ext x
      exact (h x).trans (MulChar.one_apply x.isUnit).symm
    obtain ⟨a, ha⟩ := this
    have hmul : χ a * ∑ k : ZMod q, χ k = ∑ k : ZMod q, χ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => (a : ZMod q) * k) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => a.isUnit.mul_left_cancel h)
        (fun y _ => ⟨(a⁻¹ : ZMod q) * y, Finset.mem_univ _, by simp [← mul_assoc]⟩)
        (fun k _ => (map_mul χ _ _).symm)
    exact (mul_eq_zero.mp (by linear_combination hmul : (χ a - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr ha)
  have hperiod : ∀ m : ℕ, ∑ k ∈ Finset.Icc (m + 1) (m + q), χ k = 0 := by
    intro m; rw [← hsum0]
    refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy hxy
      simp only [Finset.mem_Icc] at hx hy
      have hm : x ≡ y [MOD q] := (ZMod.natCast_eq_natCast_iff x y q).mp hxy
      rcases le_total y x with h | h
      · have hd : q ∣ x - y := (Nat.modEq_iff_dvd' h).mp hm.symm
        rcases eq_or_ne (x - y) 0 with h0 | h0
        · omega
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
      · have hd : q ∣ y - x := (Nat.modEq_iff_dvd' h).mp hm
        rcases eq_or_ne (y - x) 0 with h0 | h0
        · omega
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
    · intro y _
      have hq : 0 < q := NeZero.pos q
      let r : ℕ := (y.val + q - (m + 1) % q) % q
      refine ⟨m + 1 + r, by simp only [Finset.mem_Icc]; have := Nat.mod_lt (y.val + q - (m + 1) % q) hq; omega, ?_⟩
      have : ((m + 1 + r : ℕ) : ZMod q) = ((m + 1 + (y.val + q - (m + 1) % q) : ℕ) : ZMod q) := by
        apply (ZMod.natCast_eq_natCast_iff _ _ q).mpr
        rw [Nat.ModEq, Nat.add_mod, Nat.add_mod (m + 1), Nat.mod_mod]
      rw [this]
      have hcalc : (m + 1 + (y.val + q - (m + 1) % q) : ℕ) ≡ y.val [MOD q] := by
        rw [Nat.ModEq]
        have h1 : m + 1 + (y.val + q - (m + 1) % q) = q * ((m + 1) / q + 1) + y.val := by
          have hdm : q * ((m + 1) / q) + (m + 1) % q = m + 1 := Nat.div_add_mod (m + 1) q
          have := Nat.mod_lt (m + 1) hq; rw [mul_add, mul_one]; omega
        rw [h1, Nat.add_comm, Nat.add_mul_mod_self_left]
      simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr hcalc
  have hred : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, χ j = ∑ j ∈ Finset.Icc 1 (k % q), χ j := by
    intro k; have hq : 0 < q := NeZero.pos q
    induction k using Nat.strongRecOn with
    | _ k ih =>
      by_cases h : k < q
      · rw [Nat.mod_eq_of_lt h]
      · have hge : q ≤ k := not_lt.mp h
        have hsplit : Finset.Icc 1 k = Finset.Icc 1 (k - q) ∪ Finset.Icc (k - q + 1) (k - q + q) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 (k - q)) (Finset.Icc (k - q + 1) (k - q + q)) := by
          rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdj, hperiod (k - q), add_zero, ih (k - q) (by omega),
          Nat.mod_eq_sub_mod hge]
  rw [hred]
  calc ‖∑ k ∈ Finset.Icc 1 (n % q), χ k‖
      ≤ ∑ k ∈ Finset.Icc 1 (n % q), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 (n % q), (1 : ℝ) := Finset.sum_le_sum fun k _ => norm_char_le_one χ k
    _ = ((n % q : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt _ (NeZero.pos q)).le

lemma norm_LFunction_le_of_re_ge {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hre : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  have hS_bd : ∀ t : ℝ, ‖∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k‖ ≤ (q : ℝ) :=
    fun t => partial_sum_char_le hχ (Nat.floor t)
  rw [LFunction_eq_integral hχ hre, norm_mul]
  have hint_le : ‖∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-s - 1)‖ ≤
      (q : ℝ) / s.re := by
    calc _ ≤ ∫ t in Ioi (1 : ℝ), (q : ℝ) * t ^ (-s.re - 1) := by
          refine norm_integral_le_of_norm_le
            ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (c := 1) (by linarith) zero_lt_one).const_mul (q : ℝ)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, norm_cpow_ofReal_neg ht0]
          simp only [sub_re, neg_re, one_re]
          exact mul_le_mul_of_nonneg_right (hS_bd t) (Real.rpow_nonneg ht0.le _)
      _ = (q : ℝ) * (-(1 : ℝ) ^ (-s.re) / (-s.re)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -s.re - 1) (c := (1 : ℝ)) (by linarith) zero_lt_one,
            show -s.re - 1 + 1 = -s.re by ring]
      _ = (q : ℝ) / s.re := by rw [Real.one_rpow]; field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * ((q : ℝ) / s.re) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = (q : ℝ) * ‖s‖ / s.re := by ring

lemma norm_LFunction_le_of_sphere {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ Metric.sphere (2 : ℂ) (3 / 2)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 7 * (q : ℝ) := by
  rw [Metric.mem_sphere, dist_eq_norm] at hs
  have hre : (1 / 2 : ℝ) ≤ s.re := by
    have := abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hs.le)
    simp only [sub_re, re_ofNat] at this; linarith
  have hnorm : ‖s‖ ≤ 7 / 2 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 3 / 2 + 2 := by rw [hs]; norm_num
      _ = 7 / 2 := by norm_num
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re :=
        norm_LFunction_le_of_re_ge hχ (by linarith)
    _ ≤ (q : ℝ) * (7 / 2) / (1 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by norm_num) hre
    _ = 7 * (q : ℝ) := by ring

lemma norm_LFunction_one_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 2 + Real.log q := by
  rw [LFunction_eq_integral hχ (by norm_num : (0 : ℝ) < (1 : ℂ).re), one_mul]
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k
  have hS_bd : ∀ t : ℝ, ‖S t‖ ≤ (q : ℝ) := fun t => partial_sum_char_le hχ (Nat.floor t)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hint_full : IntegrableOn (fun t : ℝ => S t * (t : ℂ) ^ (-(1 : ℂ) - 1)) (Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).const_mul (q : ℝ)).mono'
      (((measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k)).comp
        Nat.measurable_floor).aestronglyMeasurable.mul
        ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
          Or.inl (by simpa using zero_lt_one.trans ht)).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_ofReal_neg ht0]
    have : (-(1 : ℂ) - 1).re = -2 := by norm_num
    rw [this]; exact mul_le_mul_of_nonneg_right (hS_bd t) (Real.rpow_nonneg ht0.le _)
  have hsplit : Ioi (1 : ℝ) = Ioc (1 : ℝ) (q : ℝ) ∪ Ioi (q : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi hq1).symm
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
    (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi hq1))]
  have h1 : ‖∫ t in Ioc (1 : ℝ) (q : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)‖ ≤ Real.log q := by
    calc _ ≤ ∫ t in Ioc (1 : ℝ) (q : ℝ), t⁻¹ := by
          refine norm_integral_le_of_norm_le
            ((ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))).mono_set
              Ioc_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht.1
          rw [norm_mul, norm_cpow_ofReal_neg ht0, show (-(1 : ℂ) - 1).re = -2 by norm_num]
          have hStriv : ‖S t‖ ≤ t := by
            calc ‖S t‖ ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor t), ‖χ k‖ := norm_sum_le _ _
              _ ≤ ∑ _k ∈ Finset.Icc 1 (Nat.floor t), (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ => by
                    by_cases hu : IsUnit (k : ZMod q)
                    · obtain ⟨u, hu⟩ := hu
                      have hpow : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
                        rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                          Units.val_one, map_one, norm_one]
                      rw [← hu]; by_contra hlt; push Not at hlt
                      linarith [one_lt_pow₀ hlt (Fintype.card_ne_zero (α := (ZMod q)ˣ))]
                    · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
              _ = (Nat.floor t : ℝ) := by simp
              _ ≤ t := Nat.floor_le ht0.le
          calc ‖S t‖ * t ^ (-2 : ℝ) ≤ t * t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hStriv (by positivity)
            _ = t⁻¹ := by rw [show (-2 : ℝ) = -1 - 1 by norm_num, Real.rpow_sub ht0, Real.rpow_neg_one, Real.rpow_one]; field_simp
      _ = Real.log q := by
          rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one (by positivity), div_one]
  have h2 : ‖∫ t in Ioi (q : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)‖ ≤ 1 := by
    calc _ ≤ ∫ t in Ioi (q : ℝ), (q : ℝ) * t ^ (-2 : ℝ) := by
          refine norm_integral_le_of_norm_le
            ((integrableOn_Ioi_rpow_of_lt (a := -2) (c := (q : ℝ)) (by norm_num) (by positivity)).const_mul (q : ℝ)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.le
          rw [norm_mul, norm_cpow_ofReal_neg ht0, show (-(1 : ℂ) - 1).re = -2 by norm_num]
          exact mul_le_mul_of_nonneg_right (hS_bd t) (Real.rpow_nonneg ht0.le _)
      _ = (q : ℝ) * (-(q : ℝ) ^ (-1 : ℝ) / (-1 : ℝ)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -2) (c := (q : ℝ)) (by norm_num) (by positivity)]
          congr 3 <;> norm_num
      _ = 1 := by rw [Real.rpow_neg_one]; field_simp
  calc _ ≤ ‖∫ t in Ioc (1 : ℝ) (q : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)‖ +
          ‖∫ t in Ioi (q : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ Real.log q + 1 := add_le_add h1 h2
    _ ≤ 2 + Real.log q := by linarith

lemma riemannZeta_real_neg_of_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ (riemannZeta (σ : ℂ)).im = 0 := by
  have hs1 : (σ : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  rw [riemannZeta_eq_integral (by simpa using h0) hs1]
  have hval : (∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) =
      ((∫ t in Ioi (1 : ℝ), Int.fract t * t ^ (-σ - 1) : ℝ) : ℂ) := by
    have hcongr : ∀ t ∈ Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
        ((Int.fract t * t ^ (-σ - 1) : ℝ) : ℂ) := fun t ht => by
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Complex.ofReal_mul, show (-(σ : ℂ) - 1) = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow ht0.le]
    have hfi : IntegrableOn (fun t : ℝ => Int.fract t * t ^ (-σ - 1)) (Ioi 1) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (c := 1) (by linarith) zero_lt_one).mono' ?_ ?_
      · have hm : Measurable (Int.fract : ℝ → ℝ) :=
          measurable_id.sub ((measurable_from_top (α := ℤ) (f := fun k : ℤ => (k : ℝ))).comp Int.measurable_floor)
        exact (hm.mul (measurable_id.pow_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [Real.norm_of_nonneg (mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact Complex.ofRealCLM.integral_comp_comm hfi
  rw [hval]
  have hpos_int : 0 ≤ ∫ t in Ioi (1 : ℝ), Int.fract t * t ^ (-σ - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hcast : (σ : ℂ) / ((σ : ℂ) - 1) - (σ : ℂ) * ((∫ t in Ioi (1 : ℝ), Int.fract t * t ^ (-σ - 1) : ℝ) : ℂ) =
      ((σ / (σ - 1) - σ * ∫ t in Ioi (1 : ℝ), Int.fract t * t ^ (-σ - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by have : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith); nlinarith, rfl⟩

/-! ### 3. Nonnegativity of `1 ⍟ χ₁` and `1 ⍟ χ₁ ⍟ χ₂ ⍟ (χ₁ * χ₂)` -/

lemma char_real_vals {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 = 1) (x : ZMod q) :
    χ x = 0 ∨ χ x = 1 ∨ χ x = -1 := by
  by_cases hu : IsUnit x
  · have h1 : (χ x) ^ 2 = 1 := by
      have := congrArg (fun ψ : DirichletCharacter ℂ q => ψ x) hsq
      rw [pow_two, MulChar.mul_apply, ← pow_two, MulChar.one_apply hu] at this
      exact this
    rcases sq_eq_one_iff.mp h1 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ hu)

private lemma geom_sum_nonneg_of_val {u : ℂ} (hu : u = 0 ∨ u = 1 ∨ u = -1) (k : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ (∑ j ∈ Finset.range (k + 1), u ^ j) = (r : ℂ) := by
  rcases hu with rfl | rfl | rfl
  · refine ⟨1, by norm_num, ?_⟩
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; exact zero_pow hb
    · simp
  · exact ⟨(k + 1 : ℝ), by positivity, by simp⟩
  · refine ⟨if Even k then 1 else 0, by split_ifs <;> norm_num, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hev : Even k
      · have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        rw [if_pos hev, if_neg hne, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hne)]; push_cast; ring
      · have h1 : Even (k + 1) := Nat.even_add_one.mpr hev
        rw [if_neg hev, if_pos h1, Even.neg_one_pow h1]; push_cast; ring

private lemma conv_nonneg_of_pair {a b : ArithmeticFunction ℂ}
    (ha : ∀ n, ∃ r : ℝ, 0 ≤ r ∧ a n = r) (hb : ∀ n, ∃ r : ℝ, 0 ≤ r ∧ b n = r) (n : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ (a * b) n = r := by
  rw [ArithmeticFunction.mul_apply]
  choose ra hra hae using ha
  choose rb hrb hbe using hb
  refine ⟨∑ p ∈ n.divisorsAntidiagonal, ra p.1 * rb p.2,
    Finset.sum_nonneg fun p _ => mul_nonneg (hra _) (hrb _), ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [hae, hbe]

private lemma coe_mul_eq_conv (a b : ArithmeticFunction ℂ) :
    ⇑(a * b) = LSeries.convolution (⇑a) (⇑b) := by
  ext n; rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]

private lemma divisorsAntidiagonal_one_eq : (1 : ℕ).divisorsAntidiagonal = {(1, 1)} := by
  ext ⟨a, b⟩; simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨hm, _⟩ => by
    have ha : a = 1 := Nat.eq_one_of_mul_eq_one_right hm
    exact ⟨ha, by subst ha; simpa using hm⟩,
    fun ⟨ha, hb⟩ => by subst ha; subst hb; simp⟩

private lemma two_factor_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 = 1) :
    let f : ArithmeticFunction ℂ := (toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n)
    (∀ n, ∃ r : ℝ, 0 ≤ r ∧ f n = r) ∧ f 1 = 1 ∧ LSeries.abscissaOfAbsConv (fun n => f n) ≤ 1 := by
  intro f
  have h1m : (toArithmeticFunction fun _ => (1 : ℂ)).IsMultiplicative :=
    ⟨by simp [toArithmeticFunction], fun {m n} _ => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [toArithmeticFunction, hm, hn]⟩
  have hχm : (toArithmeticFunction fun n => χ n).IsMultiplicative :=
    ⟨by simp [toArithmeticFunction], fun {m n} _ => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [toArithmeticFunction, hm, hn, map_mul]⟩
  have hfm : f.IsMultiplicative := h1m.mul hχm
  have hnn : ∀ n, ∃ r : ℝ, 0 ≤ r ∧ f n = r := fun n => by
    by_cases hn : n = 0
    · subst hn; exact ⟨0, le_rfl, by simp [f]⟩
    · have hpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ f (p ^ k) = r := by
        intro p hp k
        obtain ⟨r, hr, hre⟩ := geom_sum_nonneg_of_val (char_real_vals hsq (p : ZMod q)) k
        refine ⟨r, hr, ?_⟩
        rw [show f = (toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n) from rfl,
          ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal' (fun x y => (toArithmeticFunction fun _ => (1 : ℂ)) x * (toArithmeticFunction fun n => χ n) y)]
        have hdiv_pe : (p ^ k).divisors = (Finset.range (k + 1)).image (fun j => p ^ j) := by
          ext d
          simp only [Nat.mem_divisors, Nat.dvd_prime_pow hp, ne_eq, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨⟨a, ha, h⟩, _⟩ => ⟨a, by omega, h.symm⟩,
            fun ⟨a, ha, h⟩ => ⟨⟨a, by omega, h.symm⟩, fun h0 => absurd h0 (pow_ne_zero k hp.ne_zero)⟩⟩
        rw [hdiv_pe, Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h), ← hre]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hne1 : p ^ k / p ^ j ≠ 0 := by rw [Nat.pow_div (by omega) hp.pos]; exact pow_ne_zero _ hp.ne_zero
        simp [toArithmeticFunction, hne1, hp.ne_zero, map_pow]
      have hfac := (Nat.prod_factorization_pow_eq_self hn).symm
      rw [hfac]
      have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          ∃ r : ℝ, 0 ≤ r ∧ f (∏ p ∈ s, p ^ n.factorization p) = r := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact ⟨1, by norm_num, by simpa using hfm.map_one⟩
        | @insert p s hps ih =>
          have hpp_p : p.Prime := hs p (Finset.mem_insert_self p s)
          have hcop : (p ^ n.factorization p).Coprime (∏ x ∈ s, x ^ n.factorization x) :=
            Nat.Coprime.prod_right fun x hx =>
              Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp_p (hs x (Finset.mem_insert_of_mem hx))).mpr
                (fun h => hps (h ▸ hx)))
          rw [Finset.prod_insert hps, hfm.map_mul_of_coprime hcop]
          obtain ⟨rp, hrp, hpe⟩ := hpp hpp_p (n.factorization p)
          obtain ⟨rs, hrs, hse⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
          exact ⟨rp * rs, mul_nonneg hrp hrs, by rw [hpe, hse]; push_cast; rfl⟩
      exact this n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have habs : LSeries.abscissaOfAbsConv (fun n => f n) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have h1 : LSeriesSummable (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) (x : ℂ) := by
      refine (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) (by simpa using hx))
      by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]
    have h2 : LSeriesSummable (fun n => (toArithmeticFunction fun n => χ n) n) (x : ℂ) := by
      refine (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) (by simpa using hx))
      by_cases hn : n = 0
      · simp [toArithmeticFunction, hn]
      · simpa [toArithmeticFunction, hn] using norm_char_le_one χ n
    have hconv : LSeriesSummable (⇑((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n))) (x : ℂ) := by
      rw [coe_mul_eq_conv]
      exact LSeriesSummable.convolution h1 h2
    exact hconv
  exact ⟨hnn, by
    change ((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n)) 1 = 1
    rw [ArithmeticFunction.mul_apply, divisorsAntidiagonal_one_eq, Finset.sum_singleton]
    simp [toArithmeticFunction], habs⟩

private lemma pair_char_nonneg {M : ℕ} [NeZero M] {χ₁ χ₂ : DirichletCharacter ℂ M}
    (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) :
    let f : ArithmeticFunction ℂ :=
      (toArithmeticFunction fun _ => (1 : ℂ)) *
        toArithmeticFunction (fun n => χ₁ n) *
        toArithmeticFunction (fun n => χ₂ n) *
        toArithmeticFunction (fun n => (χ₁ * χ₂) n)
    (∀ n, ∃ r : ℝ, 0 ≤ r ∧ f n = r) ∧ f 1 = 1 ∧ LSeries.abscissaOfAbsConv (fun n => f n) ≤ 1 := by
  intro f
  have hmk : ∀ ψ : DirichletCharacter ℂ M, (toArithmeticFunction fun n => ψ n).IsMultiplicative := fun ψ =>
    ⟨by simp [toArithmeticFunction], fun {m n} _ => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [toArithmeticFunction, hm, hn, map_mul]⟩
  have h1m : (toArithmeticFunction fun _ => (1 : ℂ)).IsMultiplicative :=
    ⟨by simp [toArithmeticFunction], fun {m n} _ => by
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [toArithmeticFunction, hm, hn]⟩
  have hfm : f.IsMultiplicative := ((h1m.mul (hmk χ₁)).mul (hmk χ₂)).mul (hmk (χ₁ * χ₂))
  have hf_pp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ f (p ^ k) = r := by
    intro p hp k
    let oneA := toArithmeticFunction (fun _ => (1 : ℂ))
    let c1 := toArithmeticFunction (fun n => χ₁ n)
    let c2 := toArithmeticFunction (fun n => χ₂ n)
    let c12 := toArithmeticFunction (fun n => (χ₁ * χ₂) n)
    have hdiv_eq : ∀ j : ℕ, (p ^ j).divisors = (Finset.range (j + 1)).image (fun i => p ^ i) := by
      intro j; ext d
      simp only [Nat.mem_divisors, Nat.dvd_prime_pow hp, ne_eq, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨a, ha, h⟩, _⟩ => ⟨a, by omega, h.symm⟩,
        fun ⟨a, ha, h⟩ => ⟨⟨a, by omega, h.symm⟩, fun h0 => absurd h0 (pow_ne_zero j hp.ne_zero)⟩⟩
    have hmul_pp : ∀ (A B : ArithmeticFunction ℂ),
        (∀ j, ∃ r : ℝ, 0 ≤ r ∧ A (p ^ j) = r) → (∀ j, ∃ r : ℝ, 0 ≤ r ∧ B (p ^ j) = r) →
        ∀ j, ∃ r : ℝ, 0 ≤ r ∧ (A * B) (p ^ j) = r := by
      intro A B hA hB j
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun x y => A x * B y), hdiv_eq,
        Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h)]
      choose rA hrA hAe using hA; choose rB hrB hBe using hB
      refine ⟨∑ i ∈ Finset.range (j + 1), rA i * rB (j - i),
        Finset.sum_nonneg fun _ _ => mul_nonneg (hrA _) (hrB _), ?_⟩
      push_cast; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [Nat.pow_div (by omega) hp.pos, hAe, hBe]
    have heval_pair : ∀ (ψ₁ ψ₂ : DirichletCharacter ℂ M),
        (∀ j, (toArithmeticFunction (fun n => ψ₁ n) * toArithmeticFunction (fun n => ψ₂ n)) (p ^ j) =
          ∑ i ∈ Finset.range (j + 1), (ψ₁ p) ^ i * (ψ₂ p) ^ (j - i)) := by
      intro ψ₁ ψ₂ j
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun x y => (toArithmeticFunction fun n => ψ₁ n) x * (toArithmeticFunction fun n => ψ₂ n) y),
        hdiv_eq, Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [Nat.pow_div (by omega) hp.pos]
      simp [toArithmeticFunction, hp.ne_zero, map_pow]
    have h1ψ : ∀ (ψ : DirichletCharacter ℂ M), ψ ^ 2 = 1 →
        ∀ j, ∃ r : ℝ, 0 ≤ r ∧ (oneA * toArithmeticFunction (fun n => ψ n)) (p ^ j) = r := by
      intro ψ hψ j
      obtain ⟨r, hr, hre⟩ := geom_sum_nonneg_of_val (char_real_vals hψ (p : ZMod M)) j
      refine ⟨r, hr, ?_⟩
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal' (fun x y => oneA x * (toArithmeticFunction fun n => ψ n) y),
        hdiv_eq, Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h), ← hre]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hne : p ^ j / p ^ i ≠ 0 := by rw [Nat.pow_div (by omega) hp.pos]; exact pow_ne_zero _ hp.ne_zero
      simp [oneA, toArithmeticFunction, hne, hp.ne_zero, map_pow]
    have hf_perm1 : f = (oneA * c1) * (c2 * c12) := by
      change ((oneA * c1) * c2) * c12 = _; rw [mul_assoc]
    have hf_perm2 : f = (oneA * c2) * (c1 * c12) := by
      change ((oneA * c1) * c2) * c12 = _; ring
    have he_val : ∀ j : ℕ, ∃ r : ℝ, 0 ≤ r ∧ (∑ i ∈ Finset.range (j + 1), (1 : ℂ) ^ i * (-1 : ℂ) ^ (j - i)) = r := by
      intro j
      obtain ⟨r, hr, hre⟩ := geom_sum_nonneg_of_val (u := (-1 : ℂ)) (Or.inr (Or.inr rfl)) j
      refine ⟨r, hr, ?_⟩
      rw [← hre]
      calc ∑ i ∈ Finset.range (j + 1), (1 : ℂ) ^ i * (-1 : ℂ) ^ (j - i)
          = ∑ i ∈ Finset.range (j + 1), (-1 : ℂ) ^ (j - i) := Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ i ∈ Finset.range (j + 1), (-1 : ℂ) ^ i := by
            have := Finset.sum_range_reflect (fun i => (-1 : ℂ) ^ i) (j + 1)
            simpa only [Nat.add_sub_cancel] using this
    have hzero_sum : ∀ j : ℕ, (∑ i ∈ Finset.range (j + 1), (0 : ℂ) ^ i * (0 : ℂ) ^ (j - i)) =
        ((if j = 0 then (1 : ℝ) else 0) : ℂ) := by
      intro j; by_cases hj : j = 0
      · subst hj; simp
      · rw [if_neg hj]; change ∑ i ∈ Finset.range (j + 1), (0 : ℂ) ^ i * (0 : ℂ) ^ (j - i) = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi0 : i = 0
        · simp [hi0, zero_pow hj]
        · simp [zero_pow hi0]
    rcases char_real_vals h1 (p : ZMod M) with u0 | u1 | um <;>
    rcases char_real_vals h2 (p : ZMod M) with v0 | v1 | vm
    · rw [hf_perm1]; refine hmul_pp _ _ (h1ψ χ₁ h1) (fun j => ?_) k
      rw [heval_pair]; simp only [u0, v0, MulChar.mul_apply, mul_zero]
      exact ⟨if j = 0 then 1 else 0, by split_ifs <;> norm_num, by rw [hzero_sum j]; split_ifs <;> simp⟩
    · rw [hf_perm2]; refine hmul_pp _ _ (h1ψ χ₂ h2) (fun j => ?_) k
      rw [heval_pair]; simp only [u0, v1, MulChar.mul_apply, zero_mul]
      exact ⟨if j = 0 then 1 else 0, by split_ifs <;> norm_num, by rw [hzero_sum j]; split_ifs <;> simp⟩
    · rw [hf_perm2]; refine hmul_pp _ _ (h1ψ χ₂ h2) (fun j => ?_) k
      rw [heval_pair]; simp only [u0, vm, MulChar.mul_apply, zero_mul]
      exact ⟨if j = 0 then 1 else 0, by split_ifs <;> norm_num, by rw [hzero_sum j]; split_ifs <;> simp⟩
    · rw [hf_perm1]; refine hmul_pp _ _ (h1ψ χ₁ h1) (fun j => ?_) k
      rw [heval_pair]; simp only [u1, v0, MulChar.mul_apply, mul_zero]
      exact ⟨if j = 0 then 1 else 0, by split_ifs <;> norm_num, by rw [hzero_sum j]; split_ifs <;> simp⟩
    · rw [hf_perm1]; refine hmul_pp _ _ (h1ψ χ₁ h1) (fun j => ?_) k
      rw [heval_pair]; exact ⟨(j + 1 : ℝ), by positivity, by simp [u1, v1, MulChar.mul_apply]⟩
    · rw [hf_perm2]; refine hmul_pp _ _ (h1ψ χ₂ h2) (fun j => ?_) k
      rw [heval_pair]; simpa [u1, vm, MulChar.mul_apply] using he_val j
    · rw [hf_perm1]; refine hmul_pp _ _ (h1ψ χ₁ h1) (fun j => ?_) k
      rw [heval_pair]; simp only [um, v0, MulChar.mul_apply, mul_zero]
      exact ⟨if j = 0 then 1 else 0, by split_ifs <;> norm_num, by rw [hzero_sum j]; split_ifs <;> simp⟩
    · rw [hf_perm1]; refine hmul_pp _ _ (h1ψ χ₁ h1) (fun j => ?_) k
      rw [heval_pair]; simpa [um, v1, MulChar.mul_apply] using he_val j
    · rw [hf_perm1]; refine hmul_pp _ _ (h1ψ χ₁ h1) (fun j => ?_) k
      rw [heval_pair]
      obtain ⟨r, hr, hre⟩ := geom_sum_nonneg_of_val (u := (-1 : ℂ)) (Or.inr (Or.inr rfl)) j
      refine ⟨r, hr, ?_⟩; rw [← hre]
      simp [um, vm, MulChar.mul_apply]
  have hnn : ∀ n, ∃ r : ℝ, 0 ≤ r ∧ f n = r := fun n => by
    by_cases hn : n = 0
    · subst hn; exact ⟨0, le_rfl, by simp [f]⟩
    · rw [(Nat.prod_factorization_pow_eq_self hn).symm]
      have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          ∃ r : ℝ, 0 ≤ r ∧ f (∏ p ∈ s, p ^ n.factorization p) = r := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact ⟨1, by norm_num, by simpa using hfm.map_one⟩
        | @insert p s hps ih =>
          have hpp_p : p.Prime := hs p (Finset.mem_insert_self p s)
          have hcop : (p ^ n.factorization p).Coprime (∏ x ∈ s, x ^ n.factorization x) :=
            Nat.Coprime.prod_right fun x hx =>
              Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp_p (hs x (Finset.mem_insert_of_mem hx))).mpr
                (fun h => hps (h ▸ hx)))
          rw [Finset.prod_insert hps, hfm.map_mul_of_coprime hcop]
          obtain ⟨rp, hrp, hpe⟩ := hf_pp hpp_p (n.factorization p)
          obtain ⟨rs, hrs, hse⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
          exact ⟨rp * rs, mul_nonneg hrp hrs, by rw [hpe, hse]; push_cast; rfl⟩
      exact this n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have habs : LSeries.abscissaOfAbsConv (fun n => f n) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have hbd : ∀ ψ : DirichletCharacter ℂ M,
        LSeriesSummable (fun n => (toArithmeticFunction fun n => ψ n) n) (x : ℂ) := fun ψ =>
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
        by_cases hn : n = 0
        · simp [toArithmeticFunction, hn]
        · simpa [toArithmeticFunction, hn] using norm_char_le_one ψ n) (by simpa using hx)
    have h1s : LSeriesSummable (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) (x : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
        by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]) (by simpa using hx)
    have hconv : LSeriesSummable (⇑((((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ₁ n)) *
        toArithmeticFunction (fun n => χ₂ n)) * toArithmeticFunction (fun n => (χ₁ * χ₂) n))) (x : ℂ) := by
      rw [coe_mul_eq_conv]
      refine LSeriesSummable.convolution ?_ (hbd (χ₁ * χ₂))
      rw [coe_mul_eq_conv]
      refine LSeriesSummable.convolution ?_ (hbd χ₂)
      rw [coe_mul_eq_conv]
      exact LSeriesSummable.convolution h1s (hbd χ₁)
    exact hconv
  exact ⟨hnn, by
    change (((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ₁ n)) *
        toArithmeticFunction (fun n => χ₂ n) * toArithmeticFunction (fun n => (χ₁ * χ₂) n)) 1 = 1
    simp only [ArithmeticFunction.mul_apply, divisorsAntidiagonal_one_eq, Finset.sum_singleton]
    simp [toArithmeticFunction], habs⟩

/-! ### 4. Estermann's lemma and Siegel's lower bound (`L(1, χ) ≥ c * q ^ (-3/16)`) -/

open scoped ComplexOrder

private lemma iteratedDeriv_inv_sub_one (m : ℕ) :
    iteratedDeriv m (fun s : ℂ => (s - 1)⁻¹) (2 : ℂ) = (-1 : ℂ) ^ m * (m.factorial : ℂ) := by
  suffices h : ∀ s : ℂ, s ≠ 1 →
      iteratedDeriv m (fun z : ℂ => (z - 1)⁻¹) s =
        (-1 : ℂ) ^ m * (m.factorial : ℂ) * (s - 1) ^ (-(m + 1 : ℤ)) by
    have h2 := h 2 (by norm_num)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one] at h2
    exact h2
  induction m with
  | zero => intro s _; simp
  | succ m ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hnhds : iteratedDeriv m (fun w : ℂ => (w - 1)⁻¹) =ᶠ[𝓝 s]
        (fun z : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) * (z - 1) ^ (-(m + 1 : ℤ))) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      exact ih z hz
    rw [Filter.EventuallyEq.deriv_eq hnhds]
    have hd : HasDerivAt (fun z : ℂ => (z - 1) ^ (-(m + 1 : ℤ)))
        ((-(m + 1 : ℤ) : ℂ) * (s - 1) ^ (-(m + 1 : ℤ) - 1)) s := by
      have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have hc := (hasDerivAt_zpow (-(m + 1 : ℤ)) (s - 1) (Or.inl (sub_ne_zero.mpr hs))).comp s h1
      have hc' : HasDerivAt (fun z : ℂ => (z - 1) ^ (-(m + 1 : ℤ)))
          (((-(m + 1 : ℤ) : ℤ) : ℂ) * (s - 1) ^ (-(m + 1 : ℤ) - 1) * 1) s := hc
      simpa only [mul_one, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hc'
    rw [(hd.const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))).deriv]
    have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ m
    have hexp : -(m + 1 : ℤ) - 1 = -((m + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp, hfac, pow_succ]
    push_cast; ring

private lemma hasFPowerSeries_of_diff {g : ℂ → ℂ} {c : ℂ} {R : NNReal} (hR : 0 < R)
    (h : DifferentiableOn ℂ g (Metric.closedBall c R)) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall g p c R :=
  ⟨cauchyPowerSeries g c R, h.hasFPowerSeriesOnBall hR⟩

/-- Estermann's lemma: if `F = L a` on `1 < s.re` with `a ≥ 0`, `a 1 = 1`, `abscissa ≤ 1`,
`g s = F s - λ / (s - 1)` is differentiable on `ball 2 (7/4)` with `‖g s‖ ≤ M` on `sphere 2 (3/2)`,
`δ = 1/100`, and `(F (1 - δ)).re ≤ 0`, then `λ ≥ (δ / (2 * exp δ)) * (12 * M)^(-δ / log (6/5))`. -/
lemma estermann_lemma {a : ℕ → ℂ} {F G : ℂ → ℂ} {lam M eps : ℝ}
    (ha_nn : ∀ n, ∃ r : ℝ, 0 ≤ r ∧ a n = r) (ha1 : a 1 = 1)
    (habs : LSeries.abscissaOfAbsConv a ≤ 1)
    (hF_eq : {s : ℂ | 1 < s.re}.EqOn F (LSeries a))
    (hG_eq : ∀ s : ℂ, 0 < s.re → s ≠ 1 → G s = F s - (lam : ℂ) / (s - 1))
    (hlam : 0 < lam) (hM : 1 ≤ M) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 4)
    (hg_diff : DifferentiableOn ℂ G (Metric.ball (2 : ℂ) (7 / 4)))
    (hg_bd : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖G s‖ ≤ M)
    (hF_neg : (F ((1 - eps : ℝ) : ℂ)).re ≤ 0) :
    (eps / (2 * Real.exp eps)) * (12 * M) ^ (-eps / Real.log (6 / 5)) ≤ lam := by
  let g : ℂ → ℂ := G
  have hcl : Metric.closedBall (2 : ℂ) (3 / 2) ⊆ Metric.ball (2 : ℂ) (7 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hg_dcl : DiffContOnCl ℂ g (Metric.ball (2 : ℂ) (3 / 2)) :=
    ((hg_diff.mono hcl).mono Metric.closure_ball_subset_closedBall).diffContOnCl
  let R32 : NNReal := ⟨3 / 2, by norm_num⟩
  have hR32_pos : 0 < R32 := by
    exact_mod_cast (by norm_num : (0 : ℝ) < 3 / 2)
  have hR32_eq : (R32 : ENNReal) = ENNReal.ofReal (3 / 2) := by
    rw [show (3 / 2 : ℝ) = (R32 : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
  obtain ⟨p, hp⟩ : ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesOnBall g p 2 (ENNReal.ofReal (3 / 2)) := by
    have hR := hasFPowerSeries_of_diff (R := R32) hR32_pos (hg_diff.mono hcl)
    rwa [hR32_eq] at hR
  have hcoeff : ∀ m : ℕ, p m (fun _ => (1 : ℂ)) = (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 2 := fun m => by
    have hf := hp.factorial_smul (y := (1 : ℂ)) m
    have hiter : iteratedFDeriv ℂ m g 2 (fun _ => (1 : ℂ)) = iteratedDeriv m g 2 :=
      (iteratedDeriv_eq_iteratedFDeriv).symm
    have hf' : (m.factorial : ℂ) * p m (fun _ => (1 : ℂ)) = iteratedDeriv m g 2 := by
      rw [← hiter, ← nsmul_eq_mul]; exact hf
    rw [← hf', inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero m)]
  have hnorm_p : ∀ m : ℕ, ‖p m (fun _ => (1 : ℂ))‖ ≤ M * ((3 / 2 : ℝ) ^ m)⁻¹ := fun m => by
    have hce : ‖iteratedDeriv m g 2‖ ≤ (m.factorial : ℝ) * M / (3 / 2 : ℝ) ^ m := by
      refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by norm_num) hg_dcl
        (fun s hs => hg_bd s hs)
    rw [hcoeff m, norm_mul, norm_inv, Complex.norm_natCast]
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m g 2‖
        ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * M / (3 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hce (by positivity)
      _ = M * ((3 / 2 : ℝ) ^ m)⁻¹ := by
          have hfn : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
          field_simp [hfn]
  have ha_ge0 : (0 : ℕ → ℂ) ≤ a := fun n => by
    obtain ⟨r, hr, hre⟩ := ha_nn n; change 0 ≤ a n; rw [hre]; exact_mod_cast hr
  have hterm_re : ∀ m : ℕ, ∃ b : ℝ, 0 ≤ b ∧ (m = 0 → 1 ≤ b) ∧
      (-1 : ℂ) ^ m * p m (fun _ => (1 : ℂ)) = ((b - lam : ℝ) : ℂ) := by
    intro m
    have hopen : IsOpen {s : ℂ | 1 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have h2mem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    have hdg : iteratedDeriv m g 2 =
        iteratedDeriv m (LSeries a) 2 - (lam : ℂ) * iteratedDeriv m (fun s : ℂ => (s - 1)⁻¹) 2 := by
      have heq_loc : g =ᶠ[𝓝 2] (fun s => LSeries a s - (lam : ℂ) * (s - 1)⁻¹) := by
        filter_upwards [hopen.mem_nhds h2mem] with s hs
        have hre : 0 < s.re := by linarith [show 1 < s.re from hs]
        have hs1 : s ≠ 1 := fun h => by subst h; norm_num at hs
        simp [g, hG_eq s hre hs1, hF_eq hs, div_eq_mul_inv]
      rw [heq_loc.iteratedDeriv_eq]
      have hd1 : ContDiffAt ℂ m (LSeries a) 2 :=
        ((LSeries_analyticOnNhd a 2 (habs.trans_lt (by change (1 : EReal) < (2 : ℝ); exact_mod_cast (by norm_num : (1 : ℝ) < 2)))).contDiffAt).of_le le_top
      have hd2_inv : ContDiffAt ℂ m (fun s : ℂ => (s - 1)⁻¹) 2 :=
        ((contDiffAt_id (x := (2 : ℂ))).sub contDiffAt_const).inv (by norm_num)
      have hd2 : ContDiffAt ℂ m (fun s : ℂ => (lam : ℂ) * (s - 1)⁻¹) 2 :=
        contDiffAt_const.mul hd2_inv
      change iteratedDeriv m (LSeries a - fun s : ℂ => (lam : ℂ) * (s - 1)⁻¹) 2 = _
      rw [iteratedDeriv_sub hd1 hd2, iteratedDeriv_const_mul _ hd2_inv]
    rw [hcoeff m, hdg, iteratedDeriv_inv_sub_one m]
    have hfn : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have halt : 0 ≤ (-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2 :=
      LSeries.iteratedDeriv_alternating ha_ge0
        (habs.trans_lt (by change (1 : EReal) < (2 : ℝ); exact_mod_cast (by norm_num : (1 : ℝ) < 2))) m
    have hbm_im : ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2).im = 0 :=
      (Complex.le_def.mp halt).2.symm
    have hbm_re : 0 ≤ ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2).re :=
      (Complex.le_def.mp halt).1
    let b : ℝ := ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2).re / (m.factorial : ℝ)
    refine ⟨b, div_nonneg hbm_re (by positivity), ?_, ?_⟩
    · intro hm; subst hm
      simp only [b, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul, iteratedDeriv_zero]
      have hsumm : LSeriesSummable a 2 :=
        LSeriesSummable_of_abscissaOfAbsConv_lt_re
          (habs.trans_lt (by change (1 : EReal) < (2 : ℝ); exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
      have hpos : (a 1 / (1 : ℂ) ^ (2 : ℂ)).re ≤ (LSeries a 2).re := by
        rw [LSeries]
        have hre_sum : HasSum (fun n => (LSeries.term a 2 n).re) (∑' n, LSeries.term a 2 n).re :=
          Complex.reCLM.hasSum hsumm.hasSum
        have hnn : ∀ n, 0 ≤ (LSeries.term a 2 n).re := fun n => by
          by_cases hn : n = 0
          · simp [hn]
          · obtain ⟨r, hr, hre⟩ := ha_nn n
            rw [LSeries.term_of_ne_zero hn, hre,
              show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
              show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
              ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div, Complex.ofReal_re]
            exact div_nonneg hr (Real.rpow_nonneg (by positivity) _)
        have h1eq : LSeries.term a 2 1 = a 1 / (1 : ℂ) ^ (2 : ℂ) := by
          simpa using LSeries.term_of_ne_zero (one_ne_zero : (1 : ℕ) ≠ 0) a 2
        rw [← h1eq]
        exact hre_sum.tsum_eq ▸ le_hasSum hre_sum 1 (fun n _ => hnn n)
      simpa [ha1] using hpos
    · have hreal : (-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2 =
          (((-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2).re : ℂ) := Complex.ext rfl hbm_im
      calc (-1 : ℂ) ^ m * ((m.factorial : ℂ)⁻¹ *
              (iteratedDeriv m (LSeries a) 2 - (lam : ℂ) * ((-1 : ℂ) ^ m * (m.factorial : ℂ))))
          = (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries a) 2) -
              (lam : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * (m.factorial : ℂ)) := by ring
        _ = (b : ℂ) - (lam : ℂ) := by
            rw [hreal, inv_mul_cancel₀ hfn, mul_one, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, mul_one]
            simp [b, div_eq_inv_mul]
        _ = ((b - lam : ℝ) : ℂ) := by push_cast; ring
  choose b hb_nn hb0 hbeq using hterm_re
  let y : ℂ := -((1 + eps : ℝ) : ℂ)
  have hy_norm : ‖y‖ = 1 + eps := by
    rw [show y = -((1 + eps : ℝ) : ℂ) from rfl, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + eps)]
  have hy_mem : y ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (3 / 2)) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  have hsum_g : HasSum (fun m : ℕ => p m (fun _ => y)) (g ((1 - eps : ℝ) : ℂ)) := by
    have := hp.hasSum hy_mem
    rwa [show (2 : ℂ) + y = ((1 - eps : ℝ) : ℂ) by simp [y]; push_cast; ring] at this
  have hterm_eq : ∀ m : ℕ, p m (fun _ => y) = (((1 + eps) ^ m * (b m - lam) : ℝ) : ℂ) := fun m => by
    have hsmul : p m (fun _ => y) = y ^ m * p m (fun _ => (1 : ℂ)) := by
      have h := (p m).map_smul_univ (fun _ => y) (fun _ => (1 : ℂ))
      simpa [Finset.prod_const, smul_eq_mul] using h
    have hyp : y ^ m = ((1 + eps : ℝ) : ℂ) ^ m * (-1 : ℂ) ^ m := by
      rw [show y = ((1 + eps : ℝ) : ℂ) * (-1 : ℂ) by simp [y], mul_pow]
    rw [hsmul, hyp, mul_assoc, hbeq m]
    push_cast; ring
  have hsum_re : HasSum (fun m : ℕ => (1 + eps) ^ m * (b m - lam)) (g ((1 - eps : ℝ) : ℂ)).re := by
    have h1 := Complex.reCLM.hasSum hsum_g
    exact h1.congr_fun fun m => by rw [hterm_eq m]; exact Complex.ofReal_re _
  let N : ℕ := Nat.ceil (Real.log (12 * M) / Real.log (6 / 5))
  have hlog65 : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hhead : 1 - lam * ((1 + eps) ^ N - 1) / eps ≤
      ∑ m ∈ Finset.range N, (1 + eps) ^ m * (b m - lam) := by
    have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos (Real.log_pos (by linarith)) hlog65)
    have hsum_b : 1 ≤ ∑ m ∈ Finset.range N, (1 + eps) ^ m * b m := by
      have h0 : 1 ≤ (1 + eps) ^ 0 * b 0 := by simpa using hb0 0 rfl
      exact h0.trans (Finset.single_le_sum (fun m _ => mul_nonneg (by positivity) (hb_nn m))
        (Finset.mem_range.mpr hN_pos))
    have hgeom : ∑ m ∈ Finset.range N, (1 + eps) ^ m = ((1 + eps) ^ N - 1) / eps := by
      have := geom_sum_eq (x := 1 + eps) (by linarith) N
      simpa [add_sub_cancel_left] using this
    calc 1 - lam * ((1 + eps) ^ N - 1) / eps
        ≤ (∑ m ∈ Finset.range N, (1 + eps) ^ m * b m) - lam * (∑ m ∈ Finset.range N, (1 + eps) ^ m) := by
          rw [hgeom, mul_div_assoc]; linarith
      _ = ∑ m ∈ Finset.range N, (1 + eps) ^ m * (b m - lam) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
  have htail : |∑' m : ℕ, (1 + eps) ^ (m + N) * (b (m + N) - lam)| ≤ 6 * M * (5 / 6 : ℝ) ^ N := by
    have hbd_m : ∀ m : ℕ, |(1 + eps) ^ (m + N) * (b (m + N) - lam)| ≤ M * (5 / 6 : ℝ) ^ N * (5 / 6 : ℝ) ^ m := by
      intro m
      have h1 : |(1 + eps) ^ (m + N) * (b (m + N) - lam)| = ‖p (m + N) (fun _ => y)‖ := by
        rw [hterm_eq, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      have hsmul : ‖p (m + N) (fun _ => y)‖ = (1 + eps) ^ (m + N) * ‖p (m + N) (fun _ => (1 : ℂ))‖ := by
        have hpeq : p (m + N) (fun _ => y) = y ^ (m + N) * p (m + N) (fun _ => (1 : ℂ)) := by
          have h := (p (m + N)).map_smul_univ (fun _ => y) (fun _ => (1 : ℂ))
          simpa [Finset.prod_const, smul_eq_mul] using h
        rw [hpeq, norm_mul, norm_pow, hy_norm]
      rw [hsmul]
      calc (1 + eps) ^ (m + N) * ‖p (m + N) (fun _ => (1 : ℂ))‖
          ≤ (1 + eps) ^ (m + N) * (M * ((3 / 2 : ℝ) ^ (m + N))⁻¹) :=
            mul_le_mul_of_nonneg_left (hnorm_p _) (by positivity)
        _ = M * ((1 + eps) * (2 / 3 : ℝ)) ^ (m + N) := by
            rw [mul_pow, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, inv_pow]; ring
        _ ≤ M * (5 / 6 : ℝ) ^ (m + N) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
        _ = M * (5 / 6 : ℝ) ^ N * (5 / 6 : ℝ) ^ m := by rw [pow_add]; ring
    have hgeom_s : HasSum (fun m : ℕ => M * (5 / 6 : ℝ) ^ N * (5 / 6 : ℝ) ^ m)
        (6 * M * (5 / 6 : ℝ) ^ N) := by
      have hgs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num)).mul_left
        (M * (5 / 6 : ℝ) ^ N)
      have heq : M * (5 / 6 : ℝ) ^ N * (1 - 5 / 6 : ℝ)⁻¹ = 6 * M * (5 / 6 : ℝ) ^ N := by
        rw [show (1 - (5 / 6 : ℝ))⁻¹ = 6 by norm_num]; ring
      rwa [heq] at hgs
    have hsm : Summable (fun m : ℕ => ‖(1 + eps) ^ (m + N) * (b (m + N) - lam)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => by simpa only [Real.norm_eq_abs] using hbd_m m) hgeom_s.summable
    calc |∑' m : ℕ, (1 + eps) ^ (m + N) * (b (m + N) - lam)|
        = ‖∑' m : ℕ, (1 + eps) ^ (m + N) * (b (m + N) - lam)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖(1 + eps) ^ (m + N) * (b (m + N) - lam)‖ := norm_tsum_le_tsum_norm hsm
      _ ≤ ∑' m : ℕ, M * (5 / 6 : ℝ) ^ N * (5 / 6 : ℝ) ^ m :=
          hsm.tsum_le_tsum (fun m => by simpa only [Real.norm_eq_abs] using hbd_m m) hgeom_s.summable
      _ = 6 * M * (5 / 6 : ℝ) ^ N := hgeom_s.tsum_eq
  have h6M : 6 * M * (5 / 6 : ℝ) ^ N ≤ 1 / 2 := by
    have hN_ge : Real.log (12 * M) / Real.log (6 / 5) ≤ (N : ℝ) := Nat.le_ceil _
    have hpow : 12 * M ≤ (6 / 5 : ℝ) ^ N := by
      have h1 : Real.log (12 * M) ≤ (N : ℝ) * Real.log (6 / 5) := by
        have := mul_le_mul_of_nonneg_right hN_ge hlog65.le
        rwa [div_mul_cancel₀ _ hlog65.ne'] at this
      rw [← Real.log_pow] at h1
      exact (Real.log_le_log_iff (by linarith) (by positivity)).mp h1
    have hinv : (5 / 6 : ℝ) ^ N = ((6 / 5 : ℝ) ^ N)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hinv, show 6 * M * ((6 / 5 : ℝ) ^ N)⁻¹ = 6 * M / (6 / 5 : ℝ) ^ N by rfl,
      div_le_iff₀ (by positivity)]
    linarith
  have hsplit_sum : (g ((1 - eps : ℝ) : ℂ)).re =
      (∑ m ∈ Finset.range N, (1 + eps) ^ m * (b m - lam)) +
        ∑' m : ℕ, (1 + eps) ^ (m + N) * (b (m + N) - lam) := by
    have := hsum_re.summable.sum_add_tsum_nat_add N
    rw [hsum_re.tsum_eq] at this; exact this.symm
  have hg_re : (g ((1 - eps : ℝ) : ℂ)).re ≤ lam / eps := by
    have heq : (g ((1 - eps : ℝ) : ℂ)).re = (F ((1 - eps : ℝ) : ℂ)).re + lam / eps := by
      have hs1 : ((1 - eps : ℝ) : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      simp only [g, hG_eq ((1 - eps : ℝ) : ℂ) (by simp; linarith) hs1, Complex.sub_re]
      have hdiv : ((lam : ℂ) / (((1 - eps : ℝ) : ℂ) - 1)) = ((-(lam / eps) : ℝ) : ℂ) := by
        push_cast; field_simp [heps0.ne']; ring
      rw [hdiv, Complex.ofReal_re]; ring
    linarith
  have hlam_lb : eps / 2 ≤ lam * (1 + eps) ^ N := by
    have h1 := (abs_le.mp htail).1
    have hsub : lam * ((1 + eps) ^ N - 1) / eps = lam * (1 + eps) ^ N / eps - lam / eps := by ring
    have h2 : 1 / 2 ≤ lam * (1 + eps) ^ N / eps := by
      linarith [hsplit_sum, hg_re, hhead, h1, h6M, hsub]
    have := mul_le_mul_of_nonneg_right h2 heps0.le
    rw [div_mul_cancel₀ _ heps0.ne'] at this; linarith
  have hpow_ub : (1 + eps) ^ N ≤ Real.exp eps * (12 * M) ^ (eps / Real.log (6 / 5)) := by
    have hN_le : (N : ℝ) ≤ Real.log (12 * M) / Real.log (6 / 5) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) hlog65.le)).le
    calc (1 + eps) ^ N ≤ (Real.exp eps) ^ N :=
          pow_le_pow_left₀ (by linarith) (add_comm 1 eps ▸ Real.add_one_le_exp eps) N
      _ = Real.exp ((N : ℝ) * eps) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((Real.log (12 * M) / Real.log (6 / 5) + 1) * eps) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_le heps0.le)
      _ = Real.exp eps * Real.exp (Real.log (12 * M) * (eps / Real.log (6 / 5))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp eps * (12 * M) ^ (eps / Real.log (6 / 5)) := by
          rw [← Real.rpow_def_of_pos (by linarith)]
  have hprod_lb : eps / 2 ≤ lam * (Real.exp eps * (12 * M) ^ (eps / Real.log (6 / 5))) :=
    hlam_lb.trans (mul_le_mul_of_nonneg_left hpow_ub hlam.le)
  have hdiv_lb := div_le_div_of_nonneg_right hprod_lb (by positivity : 0 < Real.exp eps * (12 * M) ^ (eps / Real.log (6 / 5))).le
  rw [mul_div_cancel_right₀ _ (by positivity)] at hdiv_lb
  refine le_trans (le_of_eq ?_) hdiv_lb
  rw [neg_div, Real.rpow_neg (by linarith)]; field_simp

/-- Real-valuedness and positivity of `L(1, χ)` for non-principal real characters. -/
lemma LFunction_one_pos_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    0 < (DirichletCharacter.LFunction χ 1).re ∧ (DirichletCharacter.LFunction χ 1).im = 0 := by
  have hreal_x : ∀ σ : ℝ, 0 < σ → (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 := by
    intro σ hσ
    rw [LFunction_eq_integral hχ (by simpa using hσ)]
    have hcongr : ∀ t ∈ Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
        (((∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re) * t ^ (-σ - 1) : ℝ) : ℂ) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have him_sum : (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k).im = 0 := by
        simp only [Complex.im_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rcases char_real_vals hsq (k : ZMod q) with h | h | h <;> simp [h]
      have hs_eq : (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) =
          (((∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re) : ℝ) : ℂ) :=
        Complex.ext (by simp) him_sum
      rw [hs_eq, show (-(σ : ℂ) - 1) = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul]
    have hfi : IntegrableOn (fun t : ℝ => (∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re) * t ^ (-σ - 1)) (Ioi 1) volume := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (c := 1) (by linarith) zero_lt_one).const_mul (q : ℝ)).mono' ?_ ?_
      · exact (((measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (χ k).re)).comp
          Nat.measurable_floor).mul (measurable_id.pow_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        have hre_bd : ‖∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re‖ ≤ (q : ℝ) := by
          rw [Real.norm_eq_abs, ← Complex.re_sum]
          exact (Complex.abs_re_le_norm _).trans (partial_sum_char_le hχ (Nat.floor t))
        exact mul_le_mul_of_nonneg_right hre_bd (Real.rpow_nonneg ht0.le _)
    have hci := Complex.ofRealCLM.integral_comp_comm hfi
    dsimp only [Complex.ofRealCLM_apply] at hci
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hci, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hpos_gt1 : ∀ σ : ℝ, 1 < σ → 0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re := by
    intro σ hσ
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ)]
    -- Use positivity of the Euler product or `LSeries.positive` on `1 * χ` and `zeta`
    let f : ArithmeticFunction ℂ := (toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n)
    obtain ⟨hfnn, hf1, habs⟩ := two_factor_nonneg hsq
    have hge0 : (0 : ℕ → ℂ) ≤ (fun n => f n) := fun n => by
      obtain ⟨r, hr, hre⟩ := hfnn n
      show (0 : ℂ) ≤ f n
      change ((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n)) n = r at hre
      rw [show f n = ((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n)) n from rfl, hre]
      exact_mod_cast hr
    have hfpos : 0 < LSeries (fun n => f n) (σ : ℂ) :=
      LSeries.positive hge0 (by show (0 : ℂ) < f 1; rw [show f 1 = 1 from hf1]; norm_num)
        (habs.trans_lt (by exact_mod_cast hσ))
    have hmul : LSeries (fun n => f n) (σ : ℂ) = riemannZeta (σ : ℂ) * LSeries (fun n => χ n) (σ : ℂ) := by
      have h1s : LSeriesSummable (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) (σ : ℂ) :=
        LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
          by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]) (by simpa using hσ)
      have h2s : LSeriesSummable (fun n => (toArithmeticFunction fun n => χ n) n) (σ : ℂ) :=
        LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
          by_cases hn : n = 0
          · simp [toArithmeticFunction, hn]
          · simpa [toArithmeticFunction, hn] using norm_char_le_one χ n) (by simpa using hσ)
      have hc := LSeries_convolution' h1s h2s
      simp only [f, ArithmeticFunction.coe_mul] at hc ⊢
      rw [hc]
      congr 1
      · rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), LSeries]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · rw [hn, Nat.cast_zero, Complex.zero_cpow (by exact_mod_cast (by linarith : σ ≠ 0)), div_zero]
          simp [toArithmeticFunction]
        · simp [toArithmeticFunction, hn, one_div]
      · refine tsum_congr fun n => ?_
        by_cases hn : n = 0 <;> simp [LSeries.term_def, toArithmeticFunction, hn]
    have hzeta_pos : 0 < (riemannZeta (σ : ℂ)).re := by
      have h0 : 0 < (LSeries (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) (σ : ℂ)) :=
        LSeries.positive (fun n => by by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn])
          (by simp [toArithmeticFunction]) (by
            refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
              LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
                by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]) (by simpa using hx)).trans_lt
              (by exact_mod_cast hσ))
      have hz_eq : riemannZeta (σ : ℂ) = LSeries (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) (σ : ℂ) := by
        rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), LSeries]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · rw [hn, Nat.cast_zero, Complex.zero_cpow (by exact_mod_cast (by linarith : σ ≠ 0)), div_zero]
          simp [toArithmeticFunction]
        · simp [toArithmeticFunction, hn, one_div]
      rw [hz_eq]; exact (Complex.lt_def.mp h0).1
    have himL : (LSeries (fun n => χ n) (σ : ℂ)).im = 0 := by
      rw [← DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ)]
      exact hreal_x σ (by linarith)
    have hprod_re : (LSeries (fun n => f n) (σ : ℂ)).re =
        (riemannZeta (σ : ℂ)).re * (LSeries (fun n => χ n) (σ : ℂ)).re := by
      rw [hmul, Complex.mul_re, himL]; ring
    have hfpos_re : 0 < (LSeries (fun n => f n) (σ : ℂ)).re := (Complex.lt_def.mp hfpos).1
    nlinarith
  have hcont : Continuous (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  have hge0 : 0 ≤ (DirichletCharacter.LFunction χ 1).re := by
    have htend : Tendsto (fun n : ℕ => (DirichletCharacter.LFunction χ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re)
        atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
      have harg : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (hcont.tendsto 1).comp harg
    exact ge_of_tendsto' htend fun n => (hpos_gt1 _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).le
  have hne : DirichletCharacter.LFunction χ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have him : (DirichletCharacter.LFunction χ 1).im = 0 := by simpa using hreal_x 1 zero_lt_one
  refine ⟨lt_of_le_of_ne hge0 ?_, him⟩
  intro h0; exact hne (Complex.ext h0.symm him)

set_option maxHeartbeats 800000 in
/-- Effective Siegel lower bound (with fixed exponent `3/16`) for all non-principal real
primitive Dirichlet characters. -/
theorem siegel_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → χ.IsPrimitive →
      c * (q : ℝ) ^ (-(3 / 16 : ℝ)) ≤ (DirichletCharacter.LFunction χ 1).re := by
  let eps : ℝ := 1 / 200
  have heps0 : 0 < eps := by norm_num
  have heps1 : eps ≤ 1 / 4 := by norm_num
  have hlog65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
    have : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      have h := Real.exp_bound (x := (1 / 6 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      have := (abs_le.mp h).2; norm_num at this ⊢; linarith
    calc (1 / 6 : ℝ) = Real.log (Real.exp (1 / 6)) := (Real.log_exp _).symm
      _ ≤ Real.log (6 / 5) := Real.log_le_log (Real.exp_pos _) this
  have hexp_le : eps / Real.log (6 / 5) ≤ 1 / 32 := by
    rw [div_le_iff₀ (by linarith)]
    calc eps = 1 / 200 := rfl
      _ ≤ (1 / 32 : ℝ) * (1 / 6) := by norm_num
      _ ≤ (1 / 32 : ℝ) * Real.log (6 / 5) := mul_le_mul_of_nonneg_left hlog65 (by norm_num)
  have hlog_le_rpow : ∀ x : ℝ, 1 ≤ x → 2 + Real.log x ≤ 34 * x ^ (1 / 32 : ℝ) := fun x hx => by
    have hx0 : 0 < x := by linarith
    have h1 : (1 / 32 : ℝ) * Real.log x + 1 ≤ Real.exp (Real.log x * (1 / 32)) := by
      rw [mul_comm (Real.log x)]; exact Real.add_one_le_exp _
    rw [← Real.rpow_def_of_pos hx0] at h1
    have h2 : 1 ≤ x ^ (1 / 32 : ℝ) := Real.one_le_rpow hx (by norm_num)
    linarith
  let ζ_reg : ℂ → ℂ := fun s => 1 - s * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)
  have hζ_reg_diff : DifferentiableOn ℂ ζ_reg {s : ℂ | 0 < s.re} := by
    have hfract_meas : AEStronglyMeasurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) := by
      have hm : Measurable (Int.fract : ℝ → ℝ) :=
        measurable_id.sub ((measurable_from_top (α := ℤ) (f := fun k : ℤ => (k : ℝ))).comp Int.measurable_floor)
      exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    exact (differentiableOn_const 1).sub (differentiableOn_id.mul
      (differentiableOn_mellin_aux hfract_meas fun t _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
        exact (Int.fract_lt_one t).le))
  have hζ_reg_eq : ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 1 / (s - 1) + ζ_reg s := by
    intro s hs hs1
    rw [riemannZeta_eq_integral hs hs1]
    simp only [ζ_reg]
    have : s / (s - 1) = 1 / (s - 1) + 1 := by field_simp [sub_ne_zero.mpr hs1]; ring
    rw [this]; ring
  have hreg_diff_prod : ∀ (H : ℂ → ℂ), Differentiable ℂ H →
      DifferentiableOn ℂ (fun s : ℂ => ζ_reg s * H s + dslope H 1 s) (Metric.ball (2 : ℂ) (7 / 4)) := by
    intro H hH
    have hsub : Metric.ball (2 : ℂ) (7 / 4) ⊆ {s : ℂ | 0 < s.re} := fun s hs => by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have := abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hs.le)
      simp only [sub_re, re_ofNat] at this; change 0 < s.re; linarith
    exact ((hζ_reg_diff.mono hsub).mul hH.differentiableOn).add
      ((differentiableOn_dslope (s := univ) (isOpen_univ.mem_nhds (mem_univ 1))).mpr hH.differentiableOn |>.mono (subset_univ _))
  have hreg_eq_prod : ∀ (H : ℂ → ℂ) (s : ℂ), 0 < s.re → s ≠ 1 →
      ζ_reg s * H s + dslope H 1 s = riemannZeta s * H s - H 1 / (s - 1) := by
    intro H s hs hs1
    rw [dslope_of_ne H hs1, slope_def_field, hζ_reg_eq s hs hs1]
    field_simp [sub_ne_zero.mpr hs1]; ring
  by_cases hex : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ χ₁.IsPrimitive ∧ 1 - eps ≤ β ∧ β < 1 ∧
      DirichletCharacter.LFunction χ₁ (β : ℂ) = 0
  · -- Subcase B: Siegel zero `β ∈ [1 - eps, 1)` exists for some real primitive `χ₁ mod q₁`
    obtain ⟨q₁, hq₁, χ₁, β, hχ₁, hsq₁, hprim₁, hβ1, hβ2, hzero⟩ := hex
    letI : NeZero q₁ := hq₁
    have hL1_pos := LFunction_one_pos_real hχ₁ hsq₁
    let eps' : ℝ := 1 - β
    have heps'0 : 0 < eps' := by linarith
    have heps'1 : eps' ≤ 1 / 4 := by
      change 1 - β ≤ 1 / 4; change (1 / 200 : ℝ) ≤ 1 / 4 at heps1
      have : 1 - 1 / 200 ≤ β := hβ1; linarith
    have hexp' : eps' / Real.log (6 / 5) ≤ 1 / 32 :=
      (div_le_div_of_nonneg_right (by linarith : eps' ≤ eps) (by linarith)).trans hexp_le
    let Cnum : ℝ := 14 * 7 * 7 * 7 * (q₁ : ℝ) ^ 3 + 2 * 34 * 34 * 34 * (q₁ : ℝ)
    let c₀ : ℝ := min
      ((DirichletCharacter.LFunction χ₁ 1).re)
      (((eps' / (2 * Real.exp eps')) * (12 * Cnum) ^ (-(1 / 32 : ℝ))) /
        ((q₁ : ℝ) * 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ)))
    have hq1_pos_c : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast NeZero.pos q₁
    have hCnum_pos : 0 < Cnum := by
      change 0 < 14 * 7 * 7 * 7 * (q₁ : ℝ) ^ 3 + 2 * 34 * 34 * 34 * (q₁ : ℝ)
      positivity
    have hc0_pos : 0 < c₀ :=
      lt_min hL1_pos.1 (div_pos
        (mul_pos (div_pos heps'0 (by positivity))
          (Real.rpow_pos_of_pos (mul_pos (by norm_num) hCnum_pos) _))
        (mul_pos (mul_pos (mul_pos hq1_pos_c (by norm_num)) (by norm_num))
          (Real.rpow_pos_of_pos hq1_pos_c _)))
    refine ⟨c₀, hc0_pos, fun q hq χ hχ hsq hprim => ?_⟩
    · letI : NeZero q := hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
      have hq1_1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast NeZero.pos q₁
      by_cases heq_χ : ∀ k : ℕ, k.Coprime (q₁ * q) → χ k = χ₁ k
      · -- Since χ and χ₁ are primitive and agree on integers coprime to q₁ * q, q = q₁ and χ = χ₁
        have hch : DirichletCharacter.LFunction χ 1 = DirichletCharacter.LFunction χ₁ 1 := by
          let M : ℕ := q₁ * q
          haveI : NeZero M := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q)⟩
          have h12 : DirichletCharacter.changeLevel (dvd_mul_right q₁ q) χ₁ =
              DirichletCharacter.changeLevel (dvd_mul_left q q₁) χ := by
            ext u
            have hcop : u.val.val.Coprime M := (ZMod.isUnit_iff_coprime _ M).mp (by simpa using u.isUnit)
            have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q) u
            have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ (dvd_mul_left q q₁) u
            rw [h1, h2]
            simpa [ZMod.natCast_zmod_val] using (heq_χ u.val.val hcop).symm
          have hcond : q₁ = q := by
            have := congrArg DirichletCharacter.conductor h12
            rw [DirichletCharacter.conductor_changeLevel χ₁ (dvd_mul_right q₁ q),
              DirichletCharacter.conductor_changeLevel χ (dvd_mul_left q q₁),
              hprim₁, hprim] at this
            exact this
          have hL := congrArg (fun ψ : DirichletCharacter ℂ M => DirichletCharacter.LFunction ψ 1) h12
          rw [DirichletCharacter.LFunction_changeLevel (dvd_mul_right q₁ q) χ₁ (Or.inl hχ₁),
            DirichletCharacter.LFunction_changeLevel (dvd_mul_left q q₁) χ (Or.inl hχ)] at hL
          have hprod_eq : (∏ p ∈ M.primeFactors, (1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ)))) =
              ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-(1 : ℂ))) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpdv : p ∣ q₁ ∧ p ∣ q := by
              have hpm : p ∣ q₁ * q := Nat.dvd_of_mem_primeFactors hp
              rw [hcond] at hpm ⊢
              exact ⟨(hpp.dvd_mul.mp hpm).elim id id, (hpp.dvd_mul.mp hpm).elim id id⟩
            have hz1 : χ₁ p = 0 := MulChar.map_nonunit χ₁ fun hu =>
              hpp.not_dvd_one (Nat.dvd_gcd (dvd_refl p) hpdv.1 |> fun _ =>
                (Nat.coprime_iff_gcd_eq_one.mp ((ZMod.isUnit_iff_coprime p q₁).mp hu) ▸
                  Nat.dvd_gcd (dvd_refl p) hpdv.1))
            have hz2 : χ p = 0 := MulChar.map_nonunit χ fun hu =>
              hpp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp ((ZMod.isUnit_iff_coprime p q).mp hu)) ▸
                Nat.dvd_gcd (dvd_refl p) hpdv.2)
            rw [hz1, hz2]
          have hprod_ne : (∏ p ∈ M.primeFactors, (1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ)))) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
            have hpp := Nat.prime_of_mem_primeFactors hp
            intro h0
            have : ‖χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖ = 1 := by
              rw [sub_eq_zero.mp h0 |>.symm, norm_one]
            have hlt : ‖χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖ < 1 := by
              rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
                norm_cpow_ofReal_neg (by exact_mod_cast hpp.pos)]
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
              calc ‖χ₁ p‖ * (p : ℝ) ^ (-1 : ℝ) ≤ 1 * (p : ℝ)⁻¹ := by
                    rw [Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_right (norm_char_le_one χ₁ p) (by positivity)
                _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ (by linarith)
            linarith
          rw [hprod_eq] at hL hprod_ne
          exact (mul_right_cancel₀ hprod_ne hL).symm
        rw [hch]
        calc c₀ * (q : ℝ) ^ (-(3 / 16 : ℝ))
            ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)) hc0_pos.le
          _ = c₀ := mul_one c₀
          _ ≤ (DirichletCharacter.LFunction χ₁ 1).re := min_le_left _ _
      · push Not at heq_χ
        obtain ⟨k₀, hk₀_cop, hk₀_ne⟩ := heq_χ
        let M : ℕ := q₁ * q
        haveI : NeZero M := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q)⟩
        let ψ₁ : DirichletCharacter ℂ M := DirichletCharacter.changeLevel (dvd_mul_right q₁ q) χ₁
        let ψ₂ : DirichletCharacter ℂ M := DirichletCharacter.changeLevel (dvd_mul_left q q₁) χ
        have hψ1_sq : ψ₁ ^ 2 = 1 := by rw [← map_pow, hsq₁, map_one]
        have hψ2_sq : ψ₂ ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
        have hψ12_ne : ψ₁ * ψ₂ ≠ 1 := by
          intro hprod
          apply hk₀_ne
          have huM : IsUnit (k₀ : ZMod M) := (ZMod.isUnit_iff_coprime k₀ M).mpr hk₀_cop
          have heval := congrArg (fun ψ : DirichletCharacter ℂ M => ψ k₀) hprod
          rw [MulChar.mul_apply, MulChar.one_apply huM] at heval
          have h1eq : ψ₁ k₀ = χ₁ k₀ := by
            change (DirichletCharacter.changeLevel (dvd_mul_right q₁ q) χ₁) (huM.unit : ZMod M) = χ₁ k₀
            simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q) huM.unit
          have h2eq : ψ₂ k₀ = χ k₀ := by
            change (DirichletCharacter.changeLevel (dvd_mul_left q q₁) χ) (huM.unit : ZMod M) = χ k₀
            simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd χ (dvd_mul_left q q₁) huM.unit
          rw [h1eq, h2eq] at heval
          have hsqk : χ₁ k₀ * χ₁ k₀ = 1 := by
            have := congrArg (fun ψ : DirichletCharacter ℂ q₁ => ψ k₀) hsq₁
            have hu1 : IsUnit (k₀ : ZMod q₁) := (ZMod.isUnit_iff_coprime k₀ q₁).mpr
              (hk₀_cop.coprime_dvd_right (dvd_mul_right q₁ q))
            simpa [pow_two, MulChar.mul_apply, MulChar.one_apply hu1] using this
          calc χ k₀ = 1 * χ k₀ := (one_mul _).symm
            _ = (χ₁ k₀ * χ₁ k₀) * χ k₀ := by rw [hsqk]
            _ = χ₁ k₀ * (χ₁ k₀ * χ k₀) := mul_assoc _ _ _
            _ = χ₁ k₀ := by rw [heval, mul_one]
        have hψ1_ne : ψ₁ ≠ 1 := by
          intro h
          have := congrArg DirichletCharacter.conductor h
          rw [DirichletCharacter.conductor_changeLevel χ₁ (dvd_mul_right q₁ q), hprim₁] at this
          have hq1_eq1 : q₁ = 1 := by simpa [DirichletCharacter.conductor_one] using this
          exact hχ₁ (by
            subst hq1_eq1; ext u; have : u = 1 := Subsingleton.elim u 1; subst this; simp)
        have hψ2_ne : ψ₂ ≠ 1 := by
          intro h
          have := congrArg DirichletCharacter.conductor h
          rw [DirichletCharacter.conductor_changeLevel χ (dvd_mul_left q q₁), hprim] at this
          have hq_eq1 : q = 1 := by simpa [DirichletCharacter.conductor_one] using this
          exact hχ (by
            subst hq_eq1; ext u; have : u = 1 := Subsingleton.elim u 1; subst this; simp)
        let H : ℂ → ℂ := fun s =>
          DirichletCharacter.LFunction ψ₁ s *
            DirichletCharacter.LFunction ψ₂ s * DirichletCharacter.LFunction (ψ₁ * ψ₂) s
        let F : ℂ → ℂ := fun s => riemannZeta s * H s
        let G : ℂ → ℂ := fun s => ζ_reg s * H s + dslope H 1 s
        have hH_diff : Differentiable ℂ H :=
          ((DirichletCharacter.differentiable_LFunction hψ1_ne).mul
            (DirichletCharacter.differentiable_LFunction hψ2_ne)).mul
            (DirichletCharacter.differentiable_LFunction hψ12_ne)
        have hL12_pos := LFunction_one_pos_real hψ12_ne (by rw [mul_pow, hψ1_sq, hψ2_sq, one_mul])
        have hLψ1_pos := LFunction_one_pos_real hψ1_ne hψ1_sq
        have hLψ2_pos := LFunction_one_pos_real hψ2_ne hψ2_sq
        let lam : ℝ := (H 1).re
        have hlam_eq : (lam : ℂ) = H 1 := by
          have him : (H 1).im = 0 := by
            simp only [H, Complex.mul_im, hLψ1_pos.2, hLψ2_pos.2, hL12_pos.2]; ring
          exact Complex.ext rfl him.symm
        have hlam_pos : 0 < lam := by
          have : lam = (DirichletCharacter.LFunction ψ₁ 1).re *
              (DirichletCharacter.LFunction ψ₂ 1).re * (DirichletCharacter.LFunction (ψ₁ * ψ₂) 1).re := by
            simp only [lam, H, Complex.mul_re, Complex.mul_im, hLψ1_pos.2, hLψ2_pos.2, hL12_pos.2]; ring
          rw [this]; exact mul_pos (mul_pos hLψ1_pos.1 hLψ2_pos.1) hL12_pos.1
        obtain ⟨hfnn, hf1, habs⟩ := pair_char_nonneg hψ1_sq hψ2_sq
        let f : ArithmeticFunction ℂ :=
          (toArithmeticFunction fun _ => (1 : ℂ)) *
            toArithmeticFunction (fun n => ψ₁ n) *
            toArithmeticFunction (fun n => ψ₂ n) *
            toArithmeticFunction (fun n => (ψ₁ * ψ₂) n)
        have hF_eq : {s : ℂ | 1 < s.re}.EqOn F (LSeries (fun n => f n)) := by
          intro s hs
          have h1s : LSeriesSummable (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) s :=
            LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
              by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]) hs
          have hcs : ∀ ψ : DirichletCharacter ℂ M,
              LSeriesSummable (fun n => (toArithmeticFunction fun n => ψ n) n) s := fun ψ =>
            LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
              by_cases hn : n = 0
              · simp [toArithmeticFunction, hn]
              · simpa [toArithmeticFunction, hn] using norm_char_le_one ψ n) hs
          have hz_eq : riemannZeta s = LSeries (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) s :=
            (zeta_eq_tsum_one_div_nat_cpow hs).trans (tsum_congr fun n => by
              by_cases hn : n = 0
              · rw [hn, Nat.cast_zero, Complex.zero_cpow (by intro h; have := congrArg Complex.re h; change 1 < s.re at hs; simp at this; linarith), div_zero]
                simp [toArithmeticFunction]
              · simp [toArithmeticFunction, hn, one_div])
          have hL_eq : ∀ ψ : DirichletCharacter ℂ M,
              DirichletCharacter.LFunction ψ s = LSeries (fun n => (toArithmeticFunction fun n => ψ n) n) s :=
            fun ψ => (DirichletCharacter.LFunction_eq_LSeries ψ hs).trans
              (tsum_congr fun n => by by_cases hn : n = 0 <;> simp [LSeries.term_def, toArithmeticFunction, hn])
          have hc1 := LSeries_convolution' h1s (hcs ψ₁)
          have hc2 := LSeries_convolution' (h1s.convolution (hcs ψ₁)) (hcs ψ₂)
          have hc3 := LSeries_convolution' ((h1s.convolution (hcs ψ₁)).convolution (hcs ψ₂)) (hcs (ψ₁ * ψ₂))
          change riemannZeta s * (DirichletCharacter.LFunction ψ₁ s * DirichletCharacter.LFunction ψ₂ s *
            DirichletCharacter.LFunction (ψ₁ * ψ₂) s) = LSeries (⇑f) s
          rw [hz_eq, hL_eq ψ₁, hL_eq ψ₂, hL_eq (ψ₁ * ψ₂)]
          have hf_eq : LSeries (⇑f) s =
              LSeries (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) s *
                LSeries (fun n => (toArithmeticFunction fun n => ψ₁ n) n) s *
                LSeries (fun n => (toArithmeticFunction fun n => ψ₂ n) n) s *
                LSeries (fun n => (toArithmeticFunction fun n => (ψ₁ * ψ₂) n) n) s := by
            show LSeries (⇑(((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => ψ₁ n)) *
              toArithmeticFunction (fun n => ψ₂ n) * toArithmeticFunction (fun n => (ψ₁ * ψ₂) n))) s = _
            rw [coe_mul_eq_conv, coe_mul_eq_conv, coe_mul_eq_conv, hc3, hc2, hc1]
          rw [hf_eq]; ring
        have hG_eq_all : ∀ s : ℂ, 0 < s.re → s ≠ 1 → G s = F s - (lam : ℂ) / (s - 1) := by
          intro s hs hs1; rw [hlam_eq]; exact hreg_eq_prod H s hs hs1
        have hF_zero : (F ((1 - eps' : ℝ) : ℂ)).re ≤ 0 := by
          have heqβ : 1 - eps' = β := by simp [eps']
          rw [heqβ]
          have hψ1_zero : DirichletCharacter.LFunction ψ₁ (β : ℂ) = 0 := by
            rw [DirichletCharacter.LFunction_changeLevel (dvd_mul_right q₁ q) χ₁ (Or.inl hχ₁), hzero, zero_mul]
          simp [F, H, hψ1_zero]
        have hM_eq : (M : ℝ) = (q₁ : ℝ) * (q : ℝ) := by push_cast [M]; rfl
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by rw [hM_eq]; nlinarith
        have hlogM : 2 + Real.log M ≤ 34 * (q₁ : ℝ) ^ (1 / 32 : ℝ) * (q : ℝ) ^ (1 / 32 : ℝ) := by
          have := hlog_le_rpow M hM1
          rw [hM_eq, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at this
          rwa [← hM_eq] at this
        have hcube : (2 + Real.log M) ^ 3 ≤ (34 * 34 * 34) * (q₁ : ℝ) * (q : ℝ) ^ 3 := by
          have h1 : (2 + Real.log M) ^ 3 ≤ (34 * (q₁ : ℝ) ^ (1 / 32 : ℝ) * (q : ℝ) ^ (1 / 32 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg hM1]) hlogM 3
          have h2 : (34 * (q₁ : ℝ) ^ (1 / 32 : ℝ) * (q : ℝ) ^ (1 / 32 : ℝ)) ^ 3 =
              (34 * 34 * 34) * ((q₁ : ℝ) ^ (1 / 32 : ℝ)) ^ 3 * ((q : ℝ) ^ (1 / 32 : ℝ)) ^ 3 := by ring
          have h3 : ((q₁ : ℝ) ^ (1 / 32 : ℝ)) ^ 3 ≤ q₁ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            exact (Real.rpow_le_rpow_of_exponent_le hq1_1 (by norm_num)).trans_eq (Real.rpow_one _)
          have h4 : ((q : ℝ) ^ (1 / 32 : ℝ)) ^ 3 ≤ (q : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            exact (Real.rpow_le_rpow_of_exponent_le hq1 (show (1 / 32 : ℝ) * (3 : ℕ) ≤ (3 : ℕ) by norm_num)).trans_eq
              (Real.rpow_natCast (q : ℝ) 3)
          calc _ ≤ (34 * 34 * 34) * ((q₁ : ℝ) ^ (1 / 32 : ℝ)) ^ 3 * ((q : ℝ) ^ (1 / 32 : ℝ)) ^ 3 := h2 ▸ h1
            _ ≤ (34 * 34 * 34) * q₁ * (q : ℝ) ^ 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4 (by positivity) (by positivity)
        have hM_le : 14 * 7 * 7 * 7 * (M : ℝ) ^ 3 + 2 * (2 + Real.log M) ^ 3 ≤ Cnum * (q : ℝ) ^ 3 := by
          have hM3 : (M : ℝ) ^ 3 = (q₁ : ℝ) ^ 3 * (q : ℝ) ^ 3 := by rw [hM_eq]; ring
          rw [hM3]; simp only [Cnum]; linarith
        let Mbd : ℝ := Cnum * (q : ℝ) ^ 3
        have hMbd1 : 1 ≤ Mbd := by
          have : (1 : ℝ) ≤ (q₁ : ℝ) ^ 3 := one_le_pow₀ hq1_1
          have : (1 : ℝ) ≤ Cnum := by simp only [Cnum]; nlinarith
          have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq1
          simp only [Mbd]; nlinarith
        have hlam_ub : lam ≤ (2 + Real.log M) ^ 3 := by
          have heq : lam = (DirichletCharacter.LFunction ψ₁ 1).re *
              (DirichletCharacter.LFunction ψ₂ 1).re * (DirichletCharacter.LFunction (ψ₁ * ψ₂) 1).re := by
            simp only [lam, H, Complex.mul_re, Complex.mul_im, hLψ1_pos.2, hLψ2_pos.2, hL12_pos.2]; ring
          have hb1 : (DirichletCharacter.LFunction ψ₁ 1).re ≤ 2 + Real.log M :=
            (Complex.abs_re_le_norm _).trans (norm_LFunction_one_le hψ1_ne) |>.trans' (le_abs_self _)
          have hb2 : (DirichletCharacter.LFunction ψ₂ 1).re ≤ 2 + Real.log M :=
            (Complex.abs_re_le_norm _).trans (norm_LFunction_one_le hψ2_ne) |>.trans' (le_abs_self _)
          have hb12 : (DirichletCharacter.LFunction (ψ₁ * ψ₂) 1).re ≤ 2 + Real.log M :=
            (Complex.abs_re_le_norm _).trans (norm_LFunction_one_le hψ12_ne) |>.trans' (le_abs_self _)
          rw [heq, pow_three]
          calc _ ≤ (2 + Real.log M) * (2 + Real.log M) * (2 + Real.log M) := by
                refine mul_le_mul (mul_le_mul hb1 hb2 hLψ2_pos.1.le (by linarith [hLψ1_pos.1])) hb12
                  hL12_pos.1.le (mul_nonneg (by linarith [hLψ1_pos.1]) (by linarith [hLψ2_pos.1]))
            _ = (2 + Real.log M) * ((2 + Real.log M) * (2 + Real.log M)) := mul_assoc _ _ _
        have hbd_M : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖G s‖ ≤ Mbd := by
          intro s hs
          have hs_mem := hs; rw [Metric.mem_sphere, dist_eq_norm] at hs_mem
          have hre : (1 / 2 : ℝ) ≤ s.re := by
            have := abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hs_mem.le)
            simp only [sub_re, re_ofNat] at this; linarith
          have hs1_n : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
            have htri : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by
              rw [show s - 2 = (s - 1) - 1 by ring]; exact norm_sub_le _ _
            rw [hs_mem, norm_one] at htri; linarith
          have hs1 : s ≠ 1 := fun h => by subst h; norm_num at hs1_n
          rw [hG_eq_all s (by linarith) hs1]
          have hFbd : ‖F s‖ ≤ 14 * 7 * 7 * 7 * (M : ℝ) ^ 3 := by
            simp only [F, H, norm_mul]
            have hz := norm_riemannZeta_le_of_sphere hs
            have h1 := norm_LFunction_le_of_sphere hψ1_ne hs
            have h2 := norm_LFunction_le_of_sphere hψ2_ne hs
            have h12 := norm_LFunction_le_of_sphere hψ12_ne hs
            calc ‖riemannZeta s‖ * (‖DirichletCharacter.LFunction ψ₁ s‖ *
                    ‖DirichletCharacter.LFunction ψ₂ s‖ * ‖DirichletCharacter.LFunction (ψ₁ * ψ₂) s‖)
                ≤ 14 * (7 * (M : ℝ) * (7 * (M : ℝ)) * (7 * (M : ℝ))) :=
                  mul_le_mul hz (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h12
                    (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
              _ = 14 * 7 * 7 * 7 * (M : ℝ) ^ 3 := by ring
          calc ‖F s - (lam : ℂ) / (s - 1)‖ ≤ ‖F s‖ + ‖(lam : ℂ)‖ / ‖s - 1‖ := by
                simpa [norm_div] using norm_sub_le (F s) ((lam : ℂ) / (s - 1))
            _ ≤ 14 * 7 * 7 * 7 * (M : ℝ) ^ 3 + (2 + Real.log M) ^ 3 / (1 / 2) := by
                refine add_le_add hFbd (div_le_div₀ (by positivity) ?_ (by norm_num) hs1_n)
                rw [Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_ub
            _ = 14 * 7 * 7 * 7 * (M : ℝ) ^ 3 + 2 * (2 + Real.log M) ^ 3 := by ring
            _ ≤ Mbd := hM_le
        have hest := estermann_lemma hfnn hf1 habs hF_eq hG_eq_all hlam_pos hMbd1 heps'0 heps'1
          (hreg_diff_prod H hH_diff) hbd_M hF_zero
        have hlam_lb : (eps' / (2 * Real.exp eps')) * (12 * Cnum) ^ (-(1 / 32 : ℝ)) *
            (q : ℝ) ^ (-(3 / 32 : ℝ)) ≤ lam := by
          have h1 : (12 * Mbd) ^ (-(1 / 32 : ℝ)) =
              (12 * Cnum) ^ (-(1 / 32 : ℝ)) * (q : ℝ) ^ (-(3 / 32 : ℝ)) := by
            rw [show 12 * Mbd = (12 * Cnum) * (q : ℝ) ^ 3 by simp [Mbd]; ring,
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_mul (by positivity)]
            norm_num
          have h2 : (12 * Mbd) ^ (-(1 / 32 : ℝ)) ≤ (12 * Mbd) ^ (-eps' / Real.log (6 / 5)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [neg_div]; exact neg_le_neg hexp')
          calc _ = (eps' / (2 * Real.exp eps')) * (12 * Mbd) ^ (-(1 / 32 : ℝ)) := by rw [h1, mul_assoc]
            _ ≤ (eps' / (2 * Real.exp eps')) * (12 * Mbd) ^ (-eps' / Real.log (6 / 5)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ lam := hest
        have hden_ub : (DirichletCharacter.LFunction ψ₁ 1).re * (DirichletCharacter.LFunction (ψ₁ * ψ₂) 1).re ≤
            34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ) := by
          have hb1 : (DirichletCharacter.LFunction ψ₁ 1).re ≤ 2 + Real.log M :=
            (Complex.abs_re_le_norm _).trans (norm_LFunction_one_le hψ1_ne) |>.trans' (le_abs_self _)
          have hb12 : (DirichletCharacter.LFunction (ψ₁ * ψ₂) 1).re ≤ 2 + Real.log M :=
            (Complex.abs_re_le_norm _).trans (norm_LFunction_one_le hψ12_ne) |>.trans' (le_abs_self _)
          calc _ ≤ (2 + Real.log M) * (2 + Real.log M) :=
                mul_le_mul hb1 hb12 hL12_pos.1.le (by linarith [hLψ1_pos.1])
            _ ≤ (34 * (q₁ : ℝ) ^ (1 / 32 : ℝ) * (q : ℝ) ^ (1 / 32 : ℝ)) *
                  (34 * (q₁ : ℝ) ^ (1 / 32 : ℝ) * (q : ℝ) ^ (1 / 32 : ℝ)) :=
                mul_le_mul hlogM hlogM (by linarith [Real.log_nonneg hM1]) (by positivity)
            _ = 34 * 34 * ((q₁ : ℝ) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ)) *
                  ((q : ℝ) ^ (1 / 32 : ℝ) * (q : ℝ) ^ (1 / 32 : ℝ)) := by ring
            _ = 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ) := by
                rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
        have hψ2_le_χ : (DirichletCharacter.LFunction ψ₂ 1).re ≤
            (q₁ : ℝ) * (DirichletCharacter.LFunction χ 1).re := by
          have hL_χ_pos := LFunction_one_pos_real hχ hsq
          have hrel := DirichletCharacter.LFunction_changeLevel (dvd_mul_left q q₁) χ (s := 1) (Or.inl hχ)
          have h1eq : DirichletCharacter.LFunction ψ₂ 1 =
              DirichletCharacter.LFunction χ 1 * ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-(1 : ℂ))) := hrel
          have hre_le : (DirichletCharacter.LFunction ψ₂ 1).re ≤
              ‖DirichletCharacter.LFunction ψ₂ 1‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
          have hre_le' : (DirichletCharacter.LFunction ψ₂ 1).re ≤
              ‖DirichletCharacter.LFunction χ 1‖ * ∏ p ∈ M.primeFactors, ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖ :=
            hre_le.trans_eq (by rw [h1eq, norm_mul, norm_prod])
          have hχ_norm : ‖DirichletCharacter.LFunction χ 1‖ = (DirichletCharacter.LFunction χ 1).re := by
            have hre_eq : DirichletCharacter.LFunction χ 1 = ((DirichletCharacter.LFunction χ 1).re : ℂ) :=
              Complex.ext (Complex.ofReal_re _).symm (hL_χ_pos.2.trans (Complex.ofReal_im _).symm)
            calc ‖DirichletCharacter.LFunction χ 1‖ = ‖((DirichletCharacter.LFunction χ 1).re : ℂ)‖ :=
                  congrArg norm hre_eq
              _ = (DirichletCharacter.LFunction χ 1).re := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hL_χ_pos.1.le]
          rw [hχ_norm] at hre_le'
          have hprod_ub : (∏ p ∈ M.primeFactors, ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖) ≤ (q₁ : ℝ) := by
            have hfac : ∀ p ∈ M.primeFactors,
                ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ if p ∈ q₁.primeFactors then (p : ℝ) else 1 := by
              intro p hp
              have hpp := Nat.prime_of_mem_primeFactors hp
              by_cases hpq1 : p ∈ q₁.primeFactors
              · rw [if_pos hpq1]
                calc ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖
                    ≤ ‖(1 : ℂ)‖ + ‖χ p * (p : ℂ) ^ (-(1 : ℂ))‖ := norm_sub_le _ _
                  _ = 1 + ‖χ p‖ * ‖(p : ℂ) ^ (-(1 : ℂ))‖ := by rw [norm_one, norm_mul]
                  _ ≤ 1 + 1 * 1 := by
                      have hp_le1 : ‖(p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
                        rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
                          norm_cpow_ofReal_neg (by exact_mod_cast hpp.pos)]
                        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpp.one_le) (by norm_num)
                      linarith [mul_le_mul (norm_char_le_one χ p) hp_le1 (norm_nonneg _) (by norm_num)]
                  _ = 2 := by norm_num
                  _ ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
              · rw [if_neg hpq1]
                have hpdvq : p ∣ q := by
                  have hpm : p ∣ q₁ * q := Nat.dvd_of_mem_primeFactors hp
                  exact (hpp.dvd_mul.mp hpm).resolve_left fun hd =>
                    hpq1 (Nat.mem_primeFactors.mpr ⟨hpp, hd, NeZero.ne q₁⟩)
                have hzero_p : χ p = 0 := MulChar.map_nonunit χ fun hu =>
                  hpp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp ((ZMod.isUnit_iff_coprime p q).mp hu)) ▸
                    Nat.dvd_gcd (dvd_refl p) hpdvq)
                simp [hzero_p]
            have hsub : q₁.primeFactors ⊆ M.primeFactors := fun p hp =>
              Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
                (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right q₁ q), NeZero.ne M⟩
            calc ∏ p ∈ M.primeFactors, ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖
                ≤ ∏ p ∈ M.primeFactors, (if p ∈ q₁.primeFactors then (p : ℝ) else 1) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
              _ = ∏ p ∈ q₁.primeFactors, (p : ℝ) := by
                  rw [← Finset.prod_filter]; congr 1; ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  exact fun hp => hsub hp
              _ ≤ (q₁ : ℝ) := by
                  rw [← Nat.cast_prod]
                  exact Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q₁) (Nat.prod_primeFactors_dvd q₁))
          calc (DirichletCharacter.LFunction ψ₂ 1).re
              ≤ (DirichletCharacter.LFunction χ 1).re * ∏ p ∈ M.primeFactors, ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖ := hre_le'
            _ ≤ (DirichletCharacter.LFunction χ 1).re * (q₁ : ℝ) :=
                mul_le_mul_of_nonneg_left hprod_ub hL_χ_pos.1.le
            _ = (q₁ : ℝ) * (DirichletCharacter.LFunction χ 1).re := mul_comm _ _
        have hlam_eq_prod : lam = (DirichletCharacter.LFunction ψ₂ 1).re *
            ((DirichletCharacter.LFunction ψ₁ 1).re * (DirichletCharacter.LFunction (ψ₁ * ψ₂) 1).re) := by
          simp only [lam, H, Complex.mul_re, Complex.mul_im, hLψ1_pos.2, hLψ2_pos.2, hL12_pos.2]; ring
        have hlam_upper : lam ≤ ((q₁ : ℝ) * 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ)) *
            (DirichletCharacter.LFunction χ 1).re := by
          have hL_χ_pos := LFunction_one_pos_real hχ hsq
          rw [hlam_eq_prod]
          calc _ ≤ ((q₁ : ℝ) * (DirichletCharacter.LFunction χ 1).re) *
                    (34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ)) :=
                  mul_le_mul hψ2_le_χ hden_ub (mul_nonneg hLψ1_pos.1.le hL12_pos.1.le)
                    (mul_nonneg (by positivity) hL_χ_pos.1.le)
            _ = _ := by ring
        have hden_pos : 0 < (q₁ : ℝ) * 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) := by positivity
        have hq_exp : (q : ℝ) ^ (-(3 / 16 : ℝ)) ≤ (q : ℝ) ^ (-(5 / 32 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
        have hdiv := div_le_div_of_nonneg_right (hlam_lb.trans hlam_upper)
          (by positivity : 0 < (q₁ : ℝ) * 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ)).le
        rw [mul_div_cancel_left₀ _ (by positivity)] at hdiv
        calc c₀ * (q : ℝ) ^ (-(3 / 16 : ℝ))
            ≤ (((eps' / (2 * Real.exp eps')) * (12 * Cnum) ^ (-(1 / 32 : ℝ))) /
                ((q₁ : ℝ) * 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ))) * (q : ℝ) ^ (-(5 / 32 : ℝ)) :=
              mul_le_mul (min_le_right _ _) hq_exp (by positivity) (by positivity)
          _ = ((eps' / (2 * Real.exp eps')) * (12 * Cnum) ^ (-(1 / 32 : ℝ)) * (q : ℝ) ^ (-(3 / 32 : ℝ))) /
                ((q₁ : ℝ) * 34 * 34 * (q₁ : ℝ) ^ (1 / 16 : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ)) := by
              have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
              rw [show (-(5 / 32 : ℝ)) = -(3 / 32 : ℝ) - (1 / 16 : ℝ) by norm_num, Real.rpow_sub hqpos,
                div_mul_div_comm]
          _ ≤ (DirichletCharacter.LFunction χ 1).re := hdiv
  · -- Subcase A: no real primitive character has a zero in (1 - eps, 1)
    push Not at hex
    let c₀ : ℝ := (eps / (2 * Real.exp eps)) * (12 * (14 * 7 + 2 * 34)) ^ (-(1 / 32 : ℝ))
    refine ⟨c₀, by positivity, fun q hq χ hχ hsq hprim => ?_⟩
    letI : NeZero q := hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hL_pos := LFunction_one_pos_real hχ hsq
    have hL_real : ∀ σ : ℝ, 0 < σ → (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 := by
      intro σ hσ
      rw [LFunction_eq_integral hχ (by simpa using hσ)]
      have hcongr : ∀ t ∈ Ioi (1 : ℝ),
          (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
          (((∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re) * t ^ (-σ - 1) : ℝ) : ℂ) := by
        intro t ht; have ht0 : 0 < t := zero_lt_one.trans ht
        have him_sum : (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k).im = 0 := by
          simp only [Complex.im_sum]
          exact Finset.sum_eq_zero fun k _ => by rcases char_real_vals hsq (k : ZMod q) with h | h | h <;> simp [h]
        have hs_eq : (∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k) =
            (((∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re) : ℝ) : ℂ) := by
          refine Complex.ext ?_ him_sum
          exact (Complex.re_sum _ _).trans (Complex.ofReal_re _).symm
        rw [hs_eq, show (-(σ : ℂ) - 1) = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul]
      have hfi : IntegrableOn (fun t : ℝ => (∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re) * t ^ (-σ - 1)) (Ioi 1) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (c := 1) (by linarith) zero_lt_one).const_mul (q : ℝ)).mono' ?_ ?_
        · exact (((measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (χ k).re)).comp
            Nat.measurable_floor).mul (measurable_id.pow_const _)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
          have hre_bd : ‖∑ k ∈ Finset.Icc 1 (Nat.floor t), (χ k).re‖ ≤ (q : ℝ) := by
            rw [Real.norm_eq_abs, ← Complex.re_sum]
            exact (Complex.abs_re_le_norm _).trans (partial_sum_char_le hχ (Nat.floor t))
          exact mul_le_mul_of_nonneg_right hre_bd (Real.rpow_nonneg ht0.le _)
      have hci := Complex.ofRealCLM.integral_comp_comm hfi
      dsimp only [Complex.ofRealCLM_apply] at hci
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hci, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hL_neg_pos : 0 < (DirichletCharacter.LFunction χ ((1 - eps : ℝ) : ℂ)).re := by
      by_contra hle; push Not at hle
      have hcont : ContinuousOn (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re) (Icc (1 - eps) 1) :=
        (Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
          Complex.continuous_ofReal)).continuousOn
      obtain ⟨β, hβmem, hβ0⟩ := intermediate_value_Icc (by linarith) hcont ⟨hle, hL_pos.1.le⟩
      have hβ_lt : β < 1 := lt_of_le_of_ne hβmem.2 fun h => by
        subst h; simp at hβ0; linarith [hL_pos.1]
      have hβ_gt : 1 - eps ≤ β := hβmem.1
      have hβ_pos : 0 < β := lt_of_lt_of_le (by change (0 : ℝ) < 1 - 1 / 200; norm_num) hβ_gt
      exact hex q hq χ β hχ hsq hprim hβ_gt hβ_lt (Complex.ext hβ0 (hL_real β hβ_pos))
    let F : ℂ → ℂ := fun s => riemannZeta s * DirichletCharacter.LFunction χ s
    let f : ArithmeticFunction ℂ := (toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n)
    obtain ⟨hfnn, hf1, habs⟩ := two_factor_nonneg hsq
    let lam : ℝ := (DirichletCharacter.LFunction χ 1).re
    let M : ℝ := (14 * 7 + 2 * 34) * (q : ℝ)
    have hM1 : 1 ≤ M := by linarith
    have hF_neg : (F ((1 - eps : ℝ) : ℂ)).re ≤ 0 := by
      have h1e : 0 < 1 - eps ∧ 1 - eps < 1 := by change 0 < 1 - 1 / 200 ∧ 1 - 1 / 200 < 1; norm_num
      have hz := riemannZeta_real_neg_of_Ioo (σ := 1 - eps) h1e.1 h1e.2
      simp only [F, Complex.mul_re, hz.2, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hz.1.le hL_neg_pos.le
    have hF_eq : {s : ℂ | 1 < s.re}.EqOn F (LSeries (fun n => f n)) := by
      intro s hs
      have h1s : LSeriesSummable (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) s :=
        LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
          by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]) hs
      have h2s : LSeriesSummable (fun n => (toArithmeticFunction fun n => χ n) n) s :=
        LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
          by_cases hn : n = 0
          · simp [toArithmeticFunction, hn]
          · simpa [toArithmeticFunction, hn] using norm_char_le_one χ n) hs
      have hc := LSeries_convolution' h1s h2s
      have hz_eq : riemannZeta s = LSeries (fun n => (toArithmeticFunction fun _ => (1 : ℂ)) n) s :=
        (zeta_eq_tsum_one_div_nat_cpow hs).trans
          (tsum_congr fun n => by
            by_cases hn : n = 0
            · rw [hn, Nat.cast_zero, Complex.zero_cpow (by intro h; have := congrArg Complex.re h; change 1 < s.re at hs; simp at this; linarith), div_zero]
              simp [toArithmeticFunction]
            · simp [toArithmeticFunction, hn, one_div])
      have hL_eq : DirichletCharacter.LFunction χ s =
          LSeries (fun n => (toArithmeticFunction fun n => χ n) n) s :=
        (DirichletCharacter.LFunction_eq_LSeries χ hs).trans
          (tsum_congr fun n => by by_cases hn : n = 0 <;> simp [LSeries.term_def, toArithmeticFunction, hn])
      change riemannZeta s * DirichletCharacter.LFunction χ s = LSeries (⇑f) s
      rw [hz_eq, hL_eq]
      show _ = LSeries (⇑((toArithmeticFunction fun _ => (1 : ℂ)) * toArithmeticFunction (fun n => χ n))) s
      rw [coe_mul_eq_conv]
      exact hc.symm
    let G : ℂ → ℂ := fun s => ζ_reg s * DirichletCharacter.LFunction χ s +
      dslope (DirichletCharacter.LFunction χ) 1 s
    have hlam_eq : (lam : ℂ) = DirichletCharacter.LFunction χ 1 :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hL_pos.2.symm)
    have hG_eq_all : ∀ s : ℂ, 0 < s.re → s ≠ 1 → G s = F s - (lam : ℂ) / (s - 1) := by
      intro s hs hs1; rw [hlam_eq]; exact hreg_eq_prod _ s hs hs1
    have hg_diff : DifferentiableOn ℂ G (Metric.ball (2 : ℂ) (7 / 4)) :=
      hreg_diff_prod (DirichletCharacter.LFunction χ) (DirichletCharacter.differentiable_LFunction hχ)
    have hg_bd : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖G s‖ ≤ M := by
      intro s hs
      have hs_mem := hs; rw [Metric.mem_sphere, dist_eq_norm] at hs_mem
      have hre : (1 / 2 : ℝ) ≤ s.re := by
        have := abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hs_mem.le)
        simp only [sub_re, re_ofNat] at this; linarith
      have hs1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
        have htri : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by
          rw [show s - 2 = (s - 1) - 1 by ring]; exact norm_sub_le _ _
        rw [hs_mem, norm_one] at htri; linarith
      have hs1_ne : s ≠ 1 := fun h => by subst h; norm_num at hs1
      rw [hG_eq_all s (by linarith) hs1_ne]
      calc ‖F s - (lam : ℂ) / (s - 1)‖
          ≤ ‖F s‖ + ‖(lam : ℂ) / (s - 1)‖ := norm_sub_le _ _
        _ = ‖riemannZeta s‖ * ‖DirichletCharacter.LFunction χ s‖ + |lam| / ‖s - 1‖ := by
            rw [show F s = riemannZeta s * DirichletCharacter.LFunction χ s from rfl,
              norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 14 * (7 * q) + (2 + Real.log q) / (1 / 2) := by
            refine add_le_add
              (mul_le_mul (norm_riemannZeta_le_of_sphere hs) (norm_LFunction_le_of_sphere hχ hs)
                (norm_nonneg _) (by norm_num))
              (div_le_div₀ (by linarith [Real.log_nonneg hq1])
                (by rw [abs_of_pos hL_pos.1]
                    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_LFunction_one_le hχ)))
                (by norm_num) hs1)
        _ ≤ 14 * (7 * q) + 2 * (34 * q ^ (1 / 32 : ℝ)) := by
            linarith [hlog_le_rpow q hq1]
        _ ≤ M := by
            have : (q : ℝ) ^ (1 / 32 : ℝ) ≤ q :=
              (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)).trans_eq (Real.rpow_one q)
            simp only [M]; linarith
    have hest := estermann_lemma (a := ⇑f) (F := F) (G := G) hfnn hf1 habs hF_eq hG_eq_all hL_pos.1 hM1 heps0 heps1 hg_diff hg_bd hF_neg
    calc c₀ * (q : ℝ) ^ (-(3 / 16 : ℝ))
        ≤ (eps / (2 * Real.exp eps)) * (12 * M) ^ (-(1 / 32 : ℝ)) := by
          have h1 : (12 * M) ^ (-(1 / 32 : ℝ)) =
              (12 * (14 * 7 + 2 * 34) : ℝ) ^ (-(1 / 32 : ℝ)) * (q : ℝ) ^ (-(1 / 32 : ℝ)) := by
            rw [show 12 * M = (12 * (14 * 7 + 2 * 34)) * (q : ℝ) by simp [M]; ring,
              Real.mul_rpow (by norm_num) (by positivity)]
          rw [h1]
          have h2 : (q : ℝ) ^ (-(3 / 16 : ℝ)) ≤ (q : ℝ) ^ (-(1 / 32 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c₀)
          simpa [c₀, mul_assoc] using this
      _ ≤ (eps / (2 * Real.exp eps)) * (12 * M) ^ (-eps / Real.log (6 / 5)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [neg_div]; exact neg_le_neg hexp_le)
      _ ≤ lam := hest

end MO33411.Siegel


-- ===== Main.lean =====

/-!
# Main assembly for `mo-33411.R1.H1`

Combines `ClassBound`, `EllipseAndRep`, `Divisors`, and `Siegel` to prove:
for all sufficiently large `n`, there exist `a d : ℕ` with `0 < a`, `2 * a < d`,
`d * d < n + a ^ 2`, and `d ∣ n + a ^ 2`.
-/

namespace MO33411.Main

open MO33411.ClassBound MO33411.EllipseAndRep MO33411.Divisors MO33411.Siegel
open MeasureTheory Set Filter Topology

/-! ### 1. The quadratic Dirichlet character `d ↦ jacobiSym (-n) d` mod `8 * n` -/

private lemma jacobiSym_neg_one_modEq {a b : ℕ} (ha : Odd a) (hb : Odd b) (hmod : a ≡ b [MOD 4]) :
    jacobiSym (-1) a = jacobiSym (-1) b := by
  have h1 := jacobiSym.at_neg_one ha
  have h2 := jacobiSym.at_neg_one hb
  have hz : (a : ZMod 4) = (b : ZMod 4) := (ZMod.natCast_eq_natCast_iff a b 4).mpr hmod
  rw [h1, h2, hz]

private lemma jacobiSym_two_modEq {a b : ℕ} (ha : Odd a) (hb : Odd b) (hmod : a ≡ b [MOD 8]) :
    jacobiSym 2 a = jacobiSym 2 b := by
  have h1 := jacobiSym.at_two ha
  have h2 := jacobiSym.at_two hb
  have hz : (a : ZMod 8) = (b : ZMod 8) := (ZMod.natCast_eq_natCast_iff a b 8).mpr hmod
  rw [h1, h2, hz]

private lemma jacobiSym_odd_modEq {m a b : ℕ} (hm : Odd m) (ha : Odd a) (hb : Odd b)
    (h4 : a ≡ b [MOD 4]) (hmod : a ≡ b [MOD m]) :
    jacobiSym (m : ℤ) a = jacobiSym (m : ℤ) b := by
  have hleft : jacobiSym (a : ℤ) m = jacobiSym (b : ℤ) m := by
    rw [jacobiSym.mod_left (a : ℤ) m, jacobiSym.mod_left (b : ℤ) m]
    have : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) := by exact_mod_cast hmod
    rw [this]
  have hpow : (-1 : ℤ) ^ (a / 2) = (-1 : ℤ) ^ (b / 2) := by
    have ha4 : a % 4 = b % 4 := h4
    rcases Nat.even_or_odd (a / 2) with h1 | h1 <;> rcases Nat.even_or_odd (b / 2) with h2 | h2
    · rw [Even.neg_one_pow h1, Even.neg_one_pow h2]
    · exfalso; rcases h1 with ⟨t1, ht1⟩; rcases h2 with ⟨t2, ht2⟩; omega
    · exfalso; rcases h1 with ⟨t1, ht1⟩; rcases h2 with ⟨t2, ht2⟩; omega
    · rw [Odd.neg_one_pow h1, Odd.neg_one_pow h2]
  calc jacobiSym (m : ℤ) a
      = (-1 : ℤ) ^ ((m / 2) * (a / 2)) * jacobiSym (a : ℤ) m := jacobiSym.quadratic_reciprocity hm ha
    _ = (-1 : ℤ) ^ ((m / 2) * (b / 2)) * jacobiSym (b : ℤ) m := by
          rw [hleft]; congr 1
          rw [mul_comm (m / 2) (a / 2), mul_comm (m / 2) (b / 2), pow_mul, pow_mul, hpow]
    _ = jacobiSym (m : ℤ) b := (jacobiSym.quadratic_reciprocity hm hb).symm

private lemma jacobiSym_eq_one_or_neg_one {a : ℤ} {b : ℕ} (hcop : a.gcd (b : ℤ) = 1) :
    jacobiSym a b = 1 ∨ jacobiSym a b = -1 := by
  have hne : jacobiSym a b ≠ 0 := by
    intro h0; exact (jacobiSym.eq_zero_iff.mp h0).2 hcop
  rcases jacobiSym.trichotomy a b with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h

lemma jacobiSym_neg_modEq {n : ℕ} (hn : 0 < n) {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hmod : a ≡ b [MOD 8 * n]) :
    jacobiSym (-(n : ℤ)) a = jacobiSym (-(n : ℤ)) b := by
  let k : ℕ := n.factorization 2
  let m : ℕ := ordCompl[2] n
  have hm_odd : Odd m := by
    have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    exact Nat.odd_iff.mpr (by omega)
  have hfac : (2 ^ k) * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hsplit : ∀ c : ℕ, jacobiSym (-(n : ℤ)) c =
      jacobiSym (-1) c * (jacobiSym 2 c) ^ k * jacobiSym (m : ℤ) c := fun c => by
    have hn_eq : (-(n : ℤ)) = (-1) * (2 : ℤ) ^ k * (m : ℤ) := by
      have : (n : ℤ) = (2 : ℤ) ^ k * (m : ℤ) := by exact_mod_cast hfac.symm
      linarith
    rw [hn_eq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
  rw [hsplit a, hsplit b]
  have h4 : a ≡ b [MOD 4] := hmod.of_dvd ⟨2 * n, by ring⟩
  have h8 : a ≡ b [MOD 8] := hmod.of_dvd ⟨n, by ring⟩
  have hm : a ≡ b [MOD m] := hmod.of_dvd ((Nat.ordCompl_dvd n 2).trans ⟨8, by ring⟩)
  rw [jacobiSym_neg_one_modEq ha hb h4, jacobiSym_two_modEq ha hb h8,
    jacobiSym_odd_modEq hm_odd ha hb h4 hm]

private lemma odd_of_coprime_8n {n a : ℕ} (hcop : a.Coprime (8 * n)) : Odd a := by
  have h2 : a.Coprime 2 := hcop.coprime_dvd_right ⟨4 * n, by ring⟩
  exact Nat.odd_iff.mpr (by
    have := Nat.prime_two.coprime_iff_not_dvd.mp h2.symm; omega)

/-- The quadratic Dirichlet character `d ↦ jacobiSym (-n) d` modulo `8 * n`. -/
noncomputable def jacobiChar (n : ℕ) (hn : 0 < n) : DirichletCharacter ℂ (8 * n) :=
  haveI : NeZero (8 * n) := ⟨by omega⟩
  haveI : Fact (1 < 8 * n) := ⟨by omega⟩
  MulChar.ofUnitHom
    { toFun := fun u =>
        let val : ℤ := jacobiSym (-(n : ℤ)) u.val.val
        have hcop : u.val.val.Coprime (8 * n) := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u.isUnit)
        have hgcd : (-(n : ℤ)).gcd (u.val.val : ℤ) = 1 := by
          rw [Int.gcd_def, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
          exact hcop.coprime_dvd_right ⟨8, by ring⟩
        have hunit : val = 1 ∨ val = -1 := jacobiSym_eq_one_or_neg_one hgcd
        ⟨(val : ℂ), (val : ℂ), by rcases hunit with h | h <;> simp [h], by rcases hunit with h | h <;> simp [h]⟩
      map_one' := by
        apply Units.ext; dsimp only
        rw [Units.val_one, ZMod.val_one, jacobiSym.one_right]
        norm_num
      map_mul' := fun u₁ u₂ => by
        apply Units.ext; dsimp only [Units.val_mul]
        have hc1 : u₁.val.val.Coprime (8 * n) := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u₁.isUnit)
        have hc2 : u₂.val.val.Coprime (8 * n) := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u₂.isUnit)
        have hmod : (u₁.val * u₂.val).val ≡ u₁.val.val * u₂.val.val [MOD 8 * n] := by
          rw [ZMod.val_mul]; exact Nat.mod_modEq _ _
        have ho_prod : Odd (u₁.val.val * u₂.val.val) := (odd_of_coprime_8n hc1).mul (odd_of_coprime_8n hc2)
        have ho_val : Odd (u₁.val * u₂.val).val := odd_of_coprime_8n
          ((ZMod.isUnit_iff_coprime _ _).mp (by
            rw [ZMod.natCast_zmod_val, ← Units.val_mul]; exact (u₁ * u₂).isUnit))
        haveI : NeZero u₁.val.val := ⟨(odd_of_coprime_8n hc1).pos.ne'⟩
        haveI : NeZero u₂.val.val := ⟨(odd_of_coprime_8n hc2).pos.ne'⟩
        have hJ := jacobiSym_neg_modEq hn ho_val ho_prod hmod
        change (jacobiSym (-(n : ℤ)) (u₁.val * u₂.val).val : ℂ) =
          (jacobiSym (-(n : ℤ)) u₁.val.val : ℂ) * (jacobiSym (-(n : ℤ)) u₂.val.val : ℂ)
        rw [hJ, jacobiSym.mul_right]
        push_cast; rfl }

lemma jacobiChar_apply_nat {n : ℕ} (hn : 0 < n) {d : ℕ} (hcop : d.Coprime (2 * n)) :
    jacobiChar n hn (d : ZMod (8 * n)) = (jacobiSym (-(n : ℤ)) d : ℂ) := by
  haveI : NeZero (8 * n) := ⟨by omega⟩
  have hc8 : d.Coprime (8 * n) := by
    refine (Nat.coprime_mul_iff_right.mpr ?_)
    have h2 : d.Coprime 2 := hcop.coprime_dvd_right (dvd_mul_right 2 n)
    have hn' : d.Coprime n := hcop.coprime_dvd_right (dvd_mul_left n 2)
    exact ⟨by simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_right 3, hn'⟩
  have hu : IsUnit (d : ZMod (8 * n)) := (ZMod.isUnit_iff_coprime d (8 * n)).mpr hc8
  have hev : jacobiChar n hn (hu.unit : ZMod (8 * n)) =
      (jacobiSym (-(n : ℤ)) (hu.unit : ZMod (8 * n)).val : ℂ) := by
    rw [jacobiChar, MulChar.ofUnitHom_coe]; rfl
  have hcast : (hu.unit : ZMod (8 * n)) = (d : ZMod (8 * n)) := rfl
  rw [← hcast, hev, hcast]
  have hmod : (d : ZMod (8 * n)).val ≡ d [MOD 8 * n] := by
    rw [ZMod.val_natCast]; exact Nat.mod_modEq d (8 * n)
  have hcop_mod : (d % (8 * n)).Coprime (8 * n) := by
    rw [Nat.Coprime, ← Nat.gcd_rec (8 * n) d, Nat.gcd_comm]; exact hc8
  have hod : Odd d := odd_of_coprime_8n hc8
  have hov : Odd (d : ZMod (8 * n)).val := odd_of_coprime_8n (by
    rw [ZMod.val_natCast]; exact hcop_mod)
  exact_mod_cast jacobiSym_neg_modEq hn hov hod hmod

lemma jacobiChar_apply_noncoprime {n : ℕ} (hn : 0 < n) {d : ℕ} (hnc : ¬ d.Coprime (2 * n)) :
    jacobiChar n hn (d : ZMod (8 * n)) = 0 := by
  haveI : NeZero (8 * n) := ⟨by omega⟩
  refine MulChar.map_nonunit _ fun hu => hnc ?_
  have hc8 := (ZMod.isUnit_iff_coprime d (8 * n)).mp hu
  exact hc8.coprime_dvd_right ⟨4, by ring⟩

lemma jacobiChar_sq_eq_one {n : ℕ} (hn : 0 < n) : jacobiChar n hn ^ 2 = 1 := by
  haveI : NeZero (8 * n) := ⟨by omega⟩
  ext u
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  have hc8 : u.val.val.Coprime (8 * n) := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u.isUnit)
  have hc2 : u.val.val.Coprime (2 * n) := hc8.coprime_dvd_right ⟨4, by ring⟩
  have hval : jacobiChar n hn (u : ZMod (8 * n)) = (jacobiSym (-(n : ℤ)) u.val.val : ℂ) := by
    simpa [ZMod.natCast_zmod_val] using jacobiChar_apply_nat hn hc2
  rw [hval]
  have hgcd : (-(n : ℤ)).gcd (u.val.val : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
    exact hc2.coprime_dvd_right (dvd_mul_left n 2)
  rcases jacobiSym_eq_one_or_neg_one hgcd with h | h <;> simp [h]

lemma jacobiChar_ne_one {n : ℕ} (hn : 0 < n) : jacobiChar n hn ≠ 1 := by
  haveI : NeZero (8 * n) := ⟨by omega⟩
  intro h1
  -- Decompose n = 2^k * g^2 * m0 with m0 odd squarefree
  let k : ℕ := n.factorization 2
  let m : ℕ := ordCompl[2] n
  have hfac : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 hn.ne'
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'; omega)
  let m0 : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), p
  have hm0_pos : 0 < m0 := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hjac_red : ∀ d : ℕ, d.Coprime (2 * n) →
      jacobiSym (-(n : ℤ)) d = jacobiSym (-1) d * (jacobiSym 2 d) ^ k * jacobiSym (m0 : ℤ) d := by
    intro d hd
    have hn_eq : (-(n : ℤ)) = (-1) * (2 : ℤ) ^ k * (m : ℤ) := by
      have : (n : ℤ) = (2 : ℤ) ^ k * (m : ℤ) := by exact_mod_cast hfac.symm
      linarith
    rw [hn_eq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
    congr 1
    have hmf : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    have hprod_m : jacobiSym (m : ℤ) d = ∏ p ∈ m.primeFactors, (jacobiSym (p : ℤ) d) ^ m.factorization p := by
      have hind : ∀ S : Finset ℕ, jacobiSym (∏ p ∈ S, (p : ℤ) ^ m.factorization p) d =
          ∏ p ∈ S, (jacobiSym (p : ℤ) d) ^ m.factorization p := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.prod_insert hps, Finset.prod_insert hps, jacobiSym.mul_left, jacobiSym.pow_left, ih]
      have hcast : (m : ℤ) = ∏ p ∈ m.primeFactors, (p : ℤ) ^ m.factorization p := by
        exact_mod_cast hmf
      rw [hcast, hind]
    have hprod_m0 : jacobiSym (m0 : ℤ) d = ∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), jacobiSym (p : ℤ) d := by
      have hind : ∀ S : Finset ℕ, jacobiSym (∏ p ∈ S, (p : ℤ)) d = ∏ p ∈ S, jacobiSym (p : ℤ) d := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          rw [Finset.prod_insert hps, Finset.prod_insert hps, jacobiSym.mul_left, ih]
      have hcast : (m0 : ℤ) = ∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), (p : ℤ) := by
        dsimp only [m0]; push_cast; rfl
      rw [hcast, hind]
    rw [hprod_m, hprod_m0, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : ¬ (p ∣ d) := by
      have hpm : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.ordCompl_dvd n 2)
      exact fun h => hpp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp (hd.coprime_dvd_right (dvd_mul_of_dvd_right hpm 2))) ▸
        Nat.dvd_gcd h (dvd_refl p))
    have hgcd : (p : ℤ).gcd (d : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hpp.coprime_iff_not_dvd.mpr hpd
    rcases jacobiSym_eq_one_or_neg_one hgcd with h | h
    · rw [h, one_pow]; split_ifs <;> rfl
    · rw [h]
      by_cases hodd : Odd (m.factorization p)
      · rw [if_pos hodd, Odd.neg_one_pow hodd]
      · rw [if_neg hodd, Even.neg_one_pow (Nat.not_odd_iff_even.mp hodd)]
  have hcontra : ∀ d : ℕ, d.Coprime (2 * n) → jacobiSym (-(n : ℤ)) d = -1 → False := by
    intro d hd hneg
    have hval := jacobiChar_apply_nat hn hd
    rw [h1] at hval
    have hc8 : d.Coprime (8 * n) := by
      refine Nat.coprime_mul_iff_right.mpr ⟨?_, hd.coprime_dvd_right (dvd_mul_left n 2)⟩
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using (hd.coprime_dvd_right (dvd_mul_right 2 n)).pow_right 3
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime d (8 * n)).mpr hc8), hneg] at hval
    norm_num at hval
  by_cases hm0_1 : m0 = 1
  · -- m0 = 1: choose d ≡ 3 (mod 8) if Even k, or d ≡ 5 (mod 8) if Odd k, and d ≡ 1 (mod m)
    let r : ℕ := if Even k then 3 else 5
    have hcop8m : Nat.Coprime 8 m := by
      have : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn.ne')
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using this.pow_left 3
    obtain ⟨d, hd8, hdm⟩ := Nat.chineseRemainder hcop8m r 1
    have hd_cop : d.Coprime (2 * n) := by
      have hd8' : d.Coprime 8 := by
        rw [Nat.ModEq] at hd8
        have : d.gcd 8 = r.gcd 8 := by
          rw [Nat.gcd_comm d 8, Nat.gcd_rec, hd8, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [Nat.Coprime, this]; dsimp [r]; split_ifs <;> decide
      have hdm' : d.Coprime m := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec m d, hdm, ← Nat.gcd_rec m 1, Nat.gcd_comm, Nat.gcd_one_left]
      have : d.Coprime (2 ^ (k + 1) * m) :=
        Nat.Coprime.mul_right (by exact (hd8'.coprime_dvd_right (by decide : 2 ∣ 8)).pow_right (k + 1)) hdm'
      rwa [show 2 ^ (k + 1) * m = 2 * n by rw [pow_succ', mul_assoc, hfac]] at this
    have hd_odd : Odd d := by
      have : d % 8 = r % 8 := hd8
      have : r % 2 = 1 := by dsimp [r]; split_ifs <;> norm_num
      exact Nat.odd_iff.mpr (by omega)
    have hJ := hjac_red d hd_cop
    rw [hm0_1, Nat.cast_one, jacobiSym.one_left, mul_one,
      jacobiSym.at_neg_one hd_odd, jacobiSym.at_two hd_odd] at hJ
    have hmod4 : d % 4 = r % 4 := by have : d % 8 = r % 8 := hd8; omega
    have hmod8 : d % 8 = r % 8 := hd8
    rw [ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, hmod4, hmod8] at hJ
    by_cases hk : Even k
    · simp only [r, if_pos hk] at hJ
      have h34 : ZMod.χ₄ ((3 % 4 : ℕ) : ZMod 4) = -1 := by decide
      have h38 : ZMod.χ₈ ((3 % 8 : ℕ) : ZMod 8) = -1 := by decide
      rw [h34, h38, Even.neg_one_pow hk] at hJ
      norm_num at hJ
      exact hcontra d hd_cop hJ
    · simp only [r, if_neg hk] at hJ
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
      have h58 : ZMod.χ₈ ((5 % 8 : ℕ) : ZMod 8) = -1 := by decide
      have h54 : ZMod.χ₄ ((5 % 4 : ℕ) : ZMod 4) = 1 := by decide
      rw [h54, h58, Odd.neg_one_pow hk_odd] at hJ
      norm_num at hJ
      exact hcontra d hd_cop hJ
  · -- m0 > 1: pick an odd prime p ∣ m0 and a quadratic nonresidue r mod p
    obtain ⟨p, hp_mem⟩ := Finset.nonempty_of_ne_empty (show (m.primeFactors.filter fun p => Odd (m.factorization p)) ≠ ∅ from by
      intro he; apply hm0_1; simp [m0, he])
    have hp_f := Finset.mem_filter.mp hp_mem
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_f.1
    have hp2 : p ≠ 2 := fun h => by
      have := Nat.dvd_of_mem_primeFactors hp_f.1
      rw [h] at this; exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne' this
    haveI : Fact p.Prime := ⟨hpp⟩
    obtain ⟨rZ, hrZ⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
      rw [ZMod.ringChar_zmod_n p]; exact hp2)
    have hleg_r : legendreSym p (rZ.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      intro hsq
      apply hrZ
      obtain ⟨x, hx⟩ := hsq
      exact ⟨x, by simpa [sq, ZMod.natCast_zmod_val] using hx⟩
    let m1 : ℕ := ordCompl[p] m
    let ep : ℕ := m.factorization p
    have hm_eq : p ^ ep * m1 = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop_pm1 : (p ^ ep).Coprime m1 :=
      Nat.Coprime.pow_left ep (hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpp hm_pos.ne'))
    have hcop_8m : Nat.Coprime 8 (p ^ ep * m1) := by
      rw [hm_eq]
      have : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn.ne')
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using this.pow_left 3
    obtain ⟨d1, hd1p, hd1m1⟩ := Nat.chineseRemainder hcop_pm1 rZ.val 1
    obtain ⟨d, hd8, hdm⟩ := Nat.chineseRemainder hcop_8m 1 d1
    have hdp : d ≡ rZ.val [MOD p] := by
      have hp_dvd_pe : p ∣ p ^ ep := dvd_pow_self p (by
        dsimp only [ep]; intro h0; have := hp_f.2; rw [h0] at this; exact Nat.not_odd_zero this)
      have h1 : d ≡ d1 [MOD p] := hdm.of_dvd (hp_dvd_pe.trans (dvd_mul_right _ m1))
      have h2 : d1 ≡ rZ.val [MOD p] := hd1p.of_dvd hp_dvd_pe
      exact h1.trans h2
    have hdm1 : d ≡ 1 [MOD m1] := (hdm.of_dvd (dvd_mul_left m1 _)).trans hd1m1
    have hd_cop : d.Coprime (2 * n) := by
      have hd_odd_cop : d.Coprime 2 := by
        have : d % 8 = 1 := hd8
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      have hd_m_cop : d.Coprime m := by
        refine Nat.coprime_of_dvd fun q hqp hqd hqm => ?_
        by_cases hqe : q = p
        · subst hqe
          have hqr : q ∣ rZ.val := by
            have := Nat.modEq_iff_dvd.mp hdp.symm
            exact Int.natCast_dvd_natCast.mp ((dvd_sub_right (Int.natCast_dvd_natCast.mpr hqd)).mp this)
          have hzr : rZ = 0 := by
            rw [← ZMod.natCast_zmod_val rZ, ZMod.natCast_eq_zero_iff]; exact hqr
          exact hrZ ⟨0, by simp [hzr]⟩
        · have hqm1 : q ∣ m1 := by
            rw [← hm_eq] at hqm
            exact (hqp.dvd_mul.mp hqm).resolve_left fun hd =>
              hqe ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow hd))
          have h1dvd : q ∣ 1 := by
            have h1 := Nat.modEq_iff_dvd.mp (hdm1.of_dvd hqm1).symm
            exact Int.natCast_dvd_natCast.mp ((dvd_sub_right (Int.natCast_dvd_natCast.mpr hqd)).mp h1)
          exact hqp.not_dvd_one h1dvd
      have : d.Coprime (2 ^ (k + 1) * m) := Nat.Coprime.mul_right (hd_odd_cop.pow_right (k + 1)) hd_m_cop
      rwa [show 2 ^ (k + 1) * m = 2 * n by rw [pow_succ', mul_assoc, hfac]] at this
    have hd_odd : Odd d := Nat.odd_iff.mpr (by have : d % 8 = 1 := hd8; omega)
    have hJ := hjac_red d hd_cop
    have h8_val : jacobiSym (-1) d = 1 ∧ jacobiSym 2 d = 1 := by
      have hm4 : d % 4 = 1 := by have : d % 8 = 1 := hd8; omega
      have hm8 : d % 8 = 1 := hd8
      rw [jacobiSym.at_neg_one hd_odd, jacobiSym.at_two hd_odd,
        ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, hm4, hm8]
      exact ⟨rfl, rfl⟩
    rw [h8_val.1, h8_val.2, one_pow, one_mul, one_mul] at hJ
    have hprod_m0 : jacobiSym (m0 : ℤ) d =
        ∏ q ∈ m.primeFactors.filter (fun q => Odd (m.factorization q)), jacobiSym (q : ℤ) d := by
      have hind : ∀ S : Finset ℕ, jacobiSym (∏ q ∈ S, (q : ℤ)) d = ∏ q ∈ S, jacobiSym (q : ℤ) d := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert q s hqs ih =>
          rw [Finset.prod_insert hqs, Finset.prod_insert hqs, jacobiSym.mul_left, ih]
      have hcast : (m0 : ℤ) = ∏ q ∈ m.primeFactors.filter (fun q => Odd (m.factorization q)), (q : ℤ) := by
        dsimp only [m0]; push_cast; rfl
      rw [hcast, hind]
    have hfac_val : ∀ q ∈ m.primeFactors.filter (fun q => Odd (m.factorization q)),
        jacobiSym (q : ℤ) d = if q = p then -1 else 1 := fun q hq => by
      have hqf := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
      have hq_odd : Odd q := Nat.odd_iff.mpr (by
        have h2 : q ≠ 2 := fun h => by
          have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hqf.1
          rw [h] at hqd; exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne' hqd
        exact (hqp.eq_two_or_odd).resolve_left h2)
      rw [jacobiSym.quadratic_reciprocity hq_odd hd_odd]
      have hd4 : d / 2 % 2 = 0 := by have : d % 8 = 1 := hd8; omega
      have hpow1 : (-1 : ℤ) ^ (q / 2 * (d / 2)) = 1 := by
        rcases Nat.even_or_odd (d / 2) with hev | hodd
        · exact Even.neg_one_pow (hev.mul_left _)
        · exfalso; rcases hodd with ⟨t, ht⟩; omega
      rw [hpow1, one_mul]
      haveI : Fact q.Prime := ⟨hqp⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym q (d : ℤ)]
      by_cases hqe : q = p
      · subst hqe; rw [if_pos rfl]
        have hmod : (d : ZMod q) = (rZ.val : ZMod q) := by
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdp
        have heq_leg : legendreSym q (d : ℤ) = legendreSym q (rZ.val : ℤ) := by
          simp [legendreSym, hmod]
        rw [heq_leg, hleg_r]
      · rw [if_neg hqe]
        have hqm1 : q ∣ m1 := by
          have := Nat.dvd_of_mem_primeFactors hqf.1
          rw [← hm_eq] at this
          exact (hqp.dvd_mul.mp this).resolve_left fun hd =>
            hqe ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow hd))
        have hmod : (d : ZMod q) = (1 : ZMod q) := by
          simpa using (ZMod.natCast_eq_natCast_iff d 1 q).mpr (hdm1.of_dvd hqm1)
        simp [legendreSym, hmod]
    rw [hprod_m0, Finset.prod_congr rfl hfac_val, Finset.prod_ite_eq', if_pos hp_mem] at hJ
    exact hcontra d hd_cop hJ

/-! ### 2. Gauss reduction injection (`2 * repTotal (-n) m ≤ ∑ Q ∈ Red n, r_Q(m)`) -/

lemma rep_lower_bound {n X : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m) (hmX : m ≤ X) (_hcop : m.Coprime (2 * n)) :
    2 * repTotal (-(n : ℤ)) m ≤
      ∑ Q ∈ Red n, ((repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ))).card := by
  let S_tgt : Finset (Σ _Q : BQF, ℤ × ℤ) :=
    (Red n).sigma (fun Q => (repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ)))
  have hcard_tgt : S_tgt.card = ∑ Q ∈ Red n, ((repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ))).card :=
    Finset.card_sigma _ _
  rw [← hcard_tgt]
  let I_m : Finset (ℕ × ℕ) :=
    (m.divisors.filter (fun k => k * k ∣ m)).biUnion fun k =>
      ((Finset.range (m / (k * k))).filter
        (fun (b : ℕ) => (b : ℤ) ^ 2 ≡ -(n : ℤ) [ZMOD ((m / (k * k) : ℕ) : ℤ)])).image (fun b => (k, b))
  have hcard_I : I_m.card = repTotal (-(n : ℤ)) m := by
    have hdj : Set.PairwiseDisjoint (m.divisors.filter (fun k => k * k ∣ m) : Set ℕ) fun k =>
        ((Finset.range (m / (k * k))).filter
          (fun (b : ℕ) => (b : ℤ) ^ 2 ≡ -(n : ℤ) [ZMOD ((m / (k * k) : ℕ) : ℤ)])).image (fun b => (k, b)) := by
      intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
      exact hne (congrArg Prod.fst heq).symm
    rw [show I_m.card = _ from Finset.card_biUnion hdj, repTotal]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hk
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1.1 hm
    have ha_pos : 0 < m / (k * k) := Nat.div_pos (Nat.le_of_dvd hm hk.2) (mul_pos hk_pos hk_pos)
    haveI : NeZero (m / (k * k)) := ⟨ha_pos.ne'⟩
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), dif_neg ha_pos.ne']
    change ((Finset.range (m / (k * k))).filter
        (fun (b : ℕ) => (b : ℤ) ^ 2 ≡ -(n : ℤ) [ZMOD ((m / (k * k) : ℕ) : ℤ)])).card =
      (Finset.univ.filter (fun b : ZMod (m / (k * k)) => b ^ 2 = ((-(n : ℤ) : ℤ) : ZMod (m / (k * k))))).card
    refine Finset.card_bij (fun b _ => (b : ZMod (m / (k * k)))) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hz := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hb.2
      simpa using hz
    · intro b1 h1 b2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      have hmod := (ZMod.natCast_eq_natCast_iff b1 b2 (m / (k * k))).mp heq
      simpa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] using hmod
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.val_lt, ?_⟩, ZMod.natCast_zmod_val z⟩
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      simpa [ZMod.natCast_zmod_val] using hz
  let mkQ : ℕ × ℕ → BQF := fun x =>
    let a0 : ℕ := m / (x.1 * x.1)
    let b0 : ℤ := x.2
    let c0 : ℤ := (b0 ^ 2 + (n : ℤ)) / (a0 : ℤ)
    ⟨(a0 : ℤ), b0, c0⟩
  have hmkQ_ok : ∀ x ∈ I_m, 0 < (mkQ x).a ∧ (mkQ x).det = (n : ℤ) ∧
      0 < x.1 ∧ x.1 * x.1 * (m / (x.1 * x.1)) = m ∧ x.2 < m / (x.1 * x.1) := by
    intro x hx
    simp only [I_m, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors, Finset.mem_range] at hx
    obtain ⟨k, ⟨⟨hkd, _⟩, hk2⟩, b, ⟨hblt, hcong⟩, rfl⟩ := hx
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd hm
    have ha_pos : 0 < m / (k * k) := Nat.div_pos (Nat.le_of_dvd hm hk2) (mul_pos hk_pos hk_pos)
    have hdvd : ((m / (k * k) : ℕ) : ℤ) ∣ ((b : ℤ) ^ 2 + (n : ℤ)) := by
      have h := Int.modEq_iff_dvd.mp hcong.symm
      simpa [sub_neg_eq_add] using h
    have hdet : (mkQ (k, b)).det = (n : ℤ) := by
      simp only [mkQ, BQF.det]
      rw [Int.mul_ediv_cancel' hdvd]; ring
    exact ⟨Nat.cast_pos.mpr ha_pos, hdet, hk_pos, Nat.mul_div_cancel' hk2, hblt⟩
  let gOf : ℕ × ℕ → SL2 := fun x =>
    if hx : x ∈ I_m then
      Classical.choose (exists_reduce hn (mkQ x) (hmkQ_ok x hx).1 (hmkQ_ok x hx).2.1)
    else ⟨1, 0, 0, 1, by norm_num⟩
  have hgOf_red : ∀ x ∈ I_m, ((mkQ x).comp (gOf x)).IsReduced n := fun x hx => by
    simp only [gOf, dif_pos hx]
    exact Classical.choose_spec (exists_reduce hn (mkQ x) (hmkQ_ok x hx).1 (hmkQ_ok x hx).2.1)
  let φ : (ℕ × ℕ) × Bool → (Σ _Q : BQF, ℤ × ℤ) := fun p =>
    let g := gOf p.1
    ⟨(mkQ p.1).comp g, g.inv.act (if p.2 then (p.1.1 : ℤ) else -(p.1.1 : ℤ), 0)⟩
  have hcard_dom : (I_m ×ˢ (Finset.univ : Finset Bool)).card = 2 * repTotal (-(n : ℤ)) m := by
    rw [Finset.card_product, hcard_I]; simp [mul_comm]
  rw [← hcard_dom]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hok := hmkQ_ok p.1 hp
    have hred := hgOf_red p.1 hp
    have heval : ((mkQ p.1).comp (gOf p.1)).eval (φ p).2.1 (φ p).2.2 = (m : ℤ) := by
      rw [show (φ p).2 = (gOf p.1).inv.act (if p.2 then (p.1.1 : ℤ) else -(p.1.1 : ℤ), 0) from rfl,
        BQF.comp_eval, SL2.act_inv_right]
      simp only [BQF.eval, mkQ, mul_zero, add_zero, zero_pow two_ne_zero]
      have hm_eq : ((m / (p.1.1 * p.1.1) : ℕ) : ℤ) * ((p.1.1 : ℤ) ^ 2) = (m : ℤ) := by
        exact_mod_cast (by linarith [hok.2.2.2.1] : m / (p.1.1 * p.1.1) * p.1.1 ^ 2 = m)
      cases hpb : p.2
      · simp only [hpb, Bool.false_eq_true, ite_false, neg_sq]; exact hm_eq
      · simp only [hpb, ite_true]; exact hm_eq
    simp only [S_tgt, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_Red_iff hn, φ]
    exact ⟨hred, (mem_repSetLe_iff hn hred).mpr (by rw [heval]; exact_mod_cast hmX), heval⟩
  · intro p1 h1 p2 h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
    have hok1 := hmkQ_ok p1.1 h1
    have hok2 := hmkQ_ok p2.1 h2
    have hQeq : (mkQ p1.1).comp (gOf p1.1) = (mkQ p2.1).comp (gOf p2.1) := congrArg Sigma.fst heq
    have hveq : (gOf p1.1).inv.act (if p1.2 then (p1.1.1 : ℤ) else -(p1.1.1 : ℤ), 0) =
        (gOf p2.1).inv.act (if p2.2 then (p2.1.1 : ℤ) else -(p2.1.1 : ℤ), 0) :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    let h : SL2 := (gOf p2.1).mul (gOf p1.1).inv
    have hact : h.act (if p1.2 then (p1.1.1 : ℤ) else -(p1.1.1 : ℤ), 0) =
        (if p2.2 then (p2.1.1 : ℤ) else -(p2.1.1 : ℤ), 0) := by
      simp only [h, SL2.act_mul, hveq, SL2.act_inv_right]
    have hgcd_inv : ∀ (g : SL2) (v : ℤ × ℤ), Int.gcd (g.act v).1 (g.act v).2 = Int.gcd v.1 v.2 := by
      intro g v
      have h1 : (Int.gcd (g.act v).1 (g.act v).2 : ℤ) ∣ Int.gcd v.1 v.2 := by
        have hv : v = g.inv.act (g.act v) := (SL2.act_inv_left g v).symm
        let w : ℤ × ℤ := g.act v
        have d1 : (Int.gcd w.1 w.2 : ℤ) ∣ w.1 := Int.gcd_dvd_left _ _
        have d2 : (Int.gcd w.1 w.2 : ℤ) ∣ w.2 := Int.gcd_dvd_right _ _
        have hw : v = g.inv.act w := hv
        have hdvd1 : (Int.gcd w.1 w.2 : ℤ) ∣ (g.inv.act w).1 :=
          dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
        have hdvd2 : (Int.gcd w.1 w.2 : ℤ) ∣ (g.inv.act w).2 :=
          dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
        rw [← hw] at hdvd1 hdvd2
        exact Int.dvd_coe_gcd hdvd1 hdvd2
      have h2 : (Int.gcd v.1 v.2 : ℤ) ∣ Int.gcd (g.act v).1 (g.act v).2 := by
        dsimp only [SL2.act]
        have d1 : (Int.gcd v.1 v.2 : ℤ) ∣ v.1 := Int.gcd_dvd_left _ _
        have d2 : (Int.gcd v.1 v.2 : ℤ) ∣ v.2 := Int.gcd_dvd_right _ _
        exact Int.dvd_coe_gcd (dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _))
          (dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _))
      exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h1) (Int.natCast_dvd_natCast.mp h2)
    have hk_eq : p1.1.1 = p2.1.1 := by
      have hg := hgcd_inv h (if p1.2 then (p1.1.1 : ℤ) else -(p1.1.1 : ℤ), 0)
      rw [hact] at hg
      cases hb1 : p1.2 <;> cases hb2 : p2.2 <;> simp [hb1, hb2] at hg <;> exact hg.symm
    have hQ12 : mkQ p1.1 = (mkQ p2.1).comp h := by
      have := congrArg (fun Q => Q.comp (gOf p1.1).inv) hQeq
      rwa [BQF.comp_inv, ← BQF.comp_mul] at this
    have hs1_ne : (if p1.2 then (p1.1.1 : ℤ) else -(p1.1.1 : ℤ)) ≠ 0 := by
      cases p1.2 <;> simp [hok1.2.2.1.ne']
    have hr0 : h.r = 0 := by
      have h2nd := congrArg Prod.snd hact
      simp only [SL2.act, mul_zero, add_zero] at h2nd
      exact (mul_eq_zero.mp h2nd).resolve_right hs1_ne
    have hps : h.p * h.s = 1 := by
      have hd := h.det_eq; rw [hr0] at hd; linarith
    have hb_cong : (mkQ p1.1).b = (mkQ p2.1).a * h.p * h.q + (mkQ p2.1).b := by
      have := congrArg BQF.b hQ12
      simpa [BQF.comp, hr0, hps] using this
    have hb_eq : p1.1.2 = p2.1.2 := by
      have hdvd : ((m / (p1.1.1 * p1.1.1) : ℕ) : ℤ) ∣ ((p1.1.2 : ℤ) - (p2.1.2 : ℤ)) := by
        refine ⟨h.p * h.q, ?_⟩
        simp only [mkQ, hk_eq] at hb_cong ⊢
        linarith
      have hmod : p1.1.2 ≡ p2.1.2 [MOD (m / (p1.1.1 * p1.1.1))] := by
        have hdvd' : ((m / (p1.1.1 * p1.1.1) : ℕ) : ℤ) ∣ ((p2.1.2 : ℤ) - (p1.1.2 : ℤ)) := by
          rw [show (p2.1.2 : ℤ) - (p1.1.2 : ℤ) = -((p1.1.2 : ℤ) - (p2.1.2 : ℤ)) by ring]
          exact dvd_neg.mpr hdvd
        have hz := Int.modEq_iff_dvd.mpr hdvd'
        exact_mod_cast hz
      have hlt2 : p2.1.2 < m / (p1.1.1 * p1.1.1) := hk_eq ▸ hok2.2.2.2.2
      have hlt1 : p1.1.2 < m / (p1.1.1 * p1.1.1) := hok1.2.2.2.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hmod
    have hx_eq : p1.1 = p2.1 := Prod.ext hk_eq hb_eq
    have hp1 : h.p = 1 := by
      have : h = ⟨1, 0, 0, 1, by norm_num⟩ := by
        simp only [h, hx_eq]
        have hd := (gOf p2.1).det_eq
        apply SL2.ext <;> simp [SL2.mul, SL2.inv] <;> linarith
      rw [this]
    have hs_eq : p1.2 = p2.2 := by
      have h1st := congrArg Prod.fst hact
      simp only [SL2.act, hp1, one_mul, mul_zero, add_zero, hx_eq] at h1st
      have hk_pos_z : (0 : ℤ) < (p2.1.1 : ℤ) := by exact_mod_cast hok2.2.2.1
      cases h1b : p1.2 <;> cases h2b : p2.2
      · rfl
      · simp only [h1b, h2b, ite_true, ite_false, Bool.false_eq_true] at h1st; linarith
      · simp only [h1b, h2b, ite_true, ite_false, Bool.false_eq_true] at h1st; linarith
      · rfl
    exact Prod.ext hx_eq hs_eq

/-! ### 3. Hyperbola method and final class-number lower bound -/

/-- For `χ ≠ 1` modulo `q`, partial sum `∑_{1 ≤ d ≤ D} χ(d)/d` approximates `L(1, χ)` to `16 q / (D + 1)`. -/
lemma norm_partial_L1_sub_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (D : ℕ) :
    ‖DirichletCharacter.LFunction χ 1 - ∑ d ∈ Finset.Icc 1 D, χ d / (d : ℂ)‖ ≤
      16 * (q : ℝ) / ((D : ℝ) + 1) := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 (Nat.floor t), χ k
  have hS_bd : ∀ t : ℝ, ‖S t‖ ≤ (q : ℝ) := fun t => partial_sum_char_le hχ (Nat.floor t)
  have htail : DirichletCharacter.LFunction χ 1 - ∑ d ∈ Finset.Icc 1 D, χ d / (d : ℂ) =
      (∫ t in Ioi ((D + 1 : ℕ) : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)) -
        S (D : ℝ) / ((D + 1 : ℕ) : ℂ) := by
    have hL := LFunction_eq_integral hχ (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    rw [one_mul] at hL
    have hint : IntegrableOn (fun t : ℝ => S t * (t : ℂ) ^ (-(1 : ℂ) - 1)) (Ioi 1) volume := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).const_mul (q : ℝ)).mono'
        (((measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k)).comp
          Nat.measurable_floor).aestronglyMeasurable.mul
          ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht =>
            Or.inl (by simpa using zero_lt_one.trans ht)).aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [sub_re, neg_re, one_re]
      rw [show (-1 - 1 : ℝ) = -2 by norm_num]
      exact mul_le_mul_of_nonneg_right (hS_bd t) (Real.rpow_nonneg ht0.le _)
    have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hD1))
    rw [Ioc_union_Ioi_eq_Ioi hD1] at hsplit
    rw [hL, hsplit]
    have hhead : (∫ t in Ioc (1 : ℝ) ((D + 1 : ℕ) : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)) =
        (∑ d ∈ Finset.Icc 1 D, χ d / (d : ℂ)) - S (D : ℝ) / ((D + 1 : ℕ) : ℂ) := by
      clear hD1 hsplit
      induction D with
      | zero => simp [S]
      | succ D ih =>
        have hD1' : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
        have hD12 : ((D + 1 : ℕ) : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (D + 1)
        have hsp := setIntegral_union
          (s := Ioc (1 : ℝ) ((D + 1 : ℕ) : ℝ))
          (t := Ioc ((D + 1 : ℕ) : ℝ) ((D + 2 : ℕ) : ℝ))
          (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint.mono_set Ioc_subset_Ioi_self)
          (hint.mono_set fun t ht => lt_of_le_of_lt hD1' ht.1)
        rw [Ioc_union_Ioc_eq_Ioc hD1' hD12] at hsp
        rw [show D + 1 + 1 = D + 2 by ring, hsp, ih]
        have hstep : (∫ t in Ioc ((D + 1 : ℕ) : ℝ) ((D + 2 : ℕ) : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)) =
            S ((D + 1 : ℕ) : ℝ) * (((D + 1 : ℕ) : ℂ)⁻¹ - ((D + 2 : ℕ) : ℂ)⁻¹) := by
          have hc_ae : ∀ᵐ t ∂(volume.restrict (Ioc ((D + 1 : ℕ) : ℝ) ((D + 2 : ℕ) : ℝ))),
              S t * (t : ℂ) ^ (-(1 : ℂ) - 1) = S ((D + 1 : ℕ) : ℝ) * (t : ℂ) ^ (-(2 : ℂ)) := by
            have hne : ∀ᵐ t : ℝ ∂volume, t ≠ ((D + 2 : ℕ) : ℝ) := by
              rw [ae_iff]; simp
            filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with t hne ht
            have hfl : Nat.floor t = D + 1 := (Nat.floor_eq_iff (by linarith [hD1', ht.1])).mpr
              ⟨ht.1.le, by have hlt := lt_of_le_of_ne ht.2 hne; push_cast at hlt ⊢; linarith⟩
            dsimp only [S]
            have hfl1 : ⌊((D + 1 : ℕ) : ℝ)⌋₊ = D + 1 := Nat.floor_natCast (D + 1)
            rw [hfl, hfl1, show (-(1 : ℂ) - 1) = -(2 : ℂ) by norm_num]
          rw [integral_congr_ae hc_ae, integral_const_mul,
            ← intervalIntegral.integral_of_le hD12]
          have hderiv : ∀ t ∈ uIcc ((D + 1 : ℕ) : ℝ) ((D + 2 : ℕ) : ℝ),
              HasDerivAt (fun x : ℝ => -((x : ℂ)⁻¹)) ((t : ℂ) ^ (-(2 : ℂ))) t := fun t ht => by
            rw [uIcc_of_le hD12] at ht
            have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hD1', ht.1] : t ≠ 0)
            have hd := (hasDerivAt_inv ht0).neg.comp_ofReal
            refine hd.congr_deriv ?_
            rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
            simp [zpow_neg, inv_pow, sq]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht => by
              rw [uIcc_of_le hD12] at ht; left; exact Complex.ofReal_re _ ▸ by linarith [hD1', ht.1]).intervalIntegrable)]
          push_cast; ring
        rw [hstep]
        have hSdiff : S ((D + 1 : ℕ) : ℝ) - S (D : ℝ) = χ (D + 1) := by
          simp only [S, Nat.floor_natCast]
          have hsp' : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext k; simp; omega
          rw [hsp', Finset.sum_insert (by simp)]; push_cast; ring
        have hsum_sp : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext k; simp; omega
        rw [hsum_sp, Finset.sum_insert (by simp)]
        have : S ((D + 1 : ℕ) : ℝ) = S (D : ℝ) + χ (D + 1) := by linear_combination hSdiff
        rw [this]; push_cast; ring
    rw [hhead]; ring
  rw [htail]
  have h1 : ‖∫ t in Ioi ((D + 1 : ℕ) : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)‖ ≤ (q : ℝ) / ((D : ℝ) + 1) := by
    have hD1_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
    calc _ ≤ ∫ t in Ioi ((D + 1 : ℕ) : ℝ), (q : ℝ) * t ^ (-2 : ℝ) := by
          refine norm_integral_le_of_norm_le
            ((integrableOn_Ioi_rpow_of_lt (a := -2) (c := ((D + 1 : ℕ) : ℝ)) (by norm_num) hD1_pos).const_mul (q : ℝ)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := hD1_pos.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp only [sub_re, neg_re, one_re]
          rw [show (-1 - 1 : ℝ) = -2 by norm_num]
          exact mul_le_mul_of_nonneg_right (hS_bd t) (Real.rpow_nonneg ht0.le _)
      _ = (q : ℝ) * (-((D + 1 : ℕ) : ℝ) ^ (-1 : ℝ) / (-1 : ℝ)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -2) (c := ((D + 1 : ℕ) : ℝ)) (by norm_num) hD1_pos,
            show (-2 : ℝ) + 1 = -1 by norm_num]
      _ = (q : ℝ) / ((D : ℝ) + 1) := by rw [Real.rpow_neg_one]; push_cast; field_simp
  have h2 : ‖S (D : ℝ) / ((D + 1 : ℕ) : ℂ)‖ ≤ (q : ℝ) / ((D : ℝ) + 1) := by
    rw [norm_div, show ‖((D + 1 : ℕ) : ℂ)‖ = (D : ℝ) + 1 by rw [Complex.norm_natCast]; push_cast; rfl]
    exact div_le_div_of_nonneg_right (hS_bd D) (by positivity)
  calc ‖_ - _‖ ≤ ‖∫ t in Ioi ((D + 1 : ℕ) : ℝ), S t * (t : ℂ) ^ (-(1 : ℂ) - 1)‖ + ‖S (D : ℝ) / ((D + 1 : ℕ) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (q : ℝ) / ((D : ℝ) + 1) + (q : ℝ) / ((D : ℝ) + 1) := add_le_add h1 h2
    _ ≤ 16 * (q : ℝ) / ((D : ℝ) + 1) := by
        have hpos : 0 ≤ (q : ℝ) / ((D : ℝ) + 1) := by positivity
        rw [mul_div_assoc]; linarith

/-- Möbius count estimate for integers in `1..Y` coprime to `M`. -/
lemma card_coprime_Icc_sub_le {M : ℕ} (hM : 0 < M) (Y : ℕ) :
    |(((Finset.Icc 1 Y).filter (fun k => k.Coprime M)).card : ℝ) -
      (Y : ℝ) * ((Nat.totient M : ℝ) / (M : ℝ))| ≤ (M.divisors.card : ℝ) := by
  have hcount : (((Finset.Icc 1 Y).filter (fun k => k.Coprime M)).card : ℝ) =
      ∑ g ∈ M.divisors, (ArithmeticFunction.moebius g : ℝ) * ((Y / g : ℕ) : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 Y, (if k.Coprime M then (1 : ℝ) else 0) =
        ∑ g ∈ M.divisors, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) else 0 := fun k _ => by
      have hconv : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd k M) =
          if Nat.gcd k M = 1 then 1 else 0 := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply]
      have hconv_d : ∑ d ∈ (Nat.gcd k M).divisors,
          ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd k M / d) =
          if Nat.gcd k M = 1 then 1 else 0 := by
        rw [← hconv, ArithmeticFunction.mul_apply]
        exact (Nat.sum_divisorsAntidiagonal (f := fun x y =>
          ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)
          (n := Nat.gcd k M)).symm
      have hsum : (∑ d ∈ (Nat.gcd k M).divisors, (ArithmeticFunction.moebius d : ℝ)) =
          if k.Coprime M then (1 : ℝ) else 0 := by
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) hconv_d
        rw [Int.cast_sum] at hcast
        simpa [Nat.Coprime, ArithmeticFunction.zeta_apply] using
          (Eq.trans (Finset.sum_congr rfl fun d hd => by
            have hne : Nat.gcd k M / d ≠ 0 := (Nat.div_pos
              (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hM) (Nat.dvd_of_mem_divisors hd))
              (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.gcd_pos_of_pos_right k hM))).ne'
            simp [ArithmeticFunction.zeta_apply, hne]) hcast)
      rw [← hsum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨hg, hne⟩; exact ⟨⟨hg.2, hM.ne'⟩, hg.1⟩
      · rintro ⟨⟨hgM, _⟩, hgk⟩; exact ⟨⟨hgk, hgM⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right k hM)⟩
    have hL : (((Finset.Icc 1 Y).filter (fun k => k.Coprime M)).card : ℝ) =
        ∑ k ∈ Finset.Icc 1 Y, if k.Coprime M then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [hL, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) hM
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard_div : ((Finset.Icc 1 Y).filter (fun k => g ∣ k)).card = Y / g := by
      have himg : (Finset.Icc 1 (Y / g)).image (fun j => g * j) = (Finset.Icc 1 Y).filter (fun k => g ∣ k) := by
        ext k; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hg_pos).mp hj2 |>.trans_eq' (mul_comm _ _)⟩, dvd_mul_right g j⟩
        · rintro ⟨⟨hk1, hk2⟩, ⟨j, rfl⟩⟩
          exact ⟨j, ⟨by nlinarith, (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith)⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hg_pos.ne' h), Nat.card_Icc]
      simp
    exact_mod_cast hcard_div
  have hphi : (Nat.totient M : ℝ) / (M : ℝ) =
      ∑ g ∈ M.divisors, (ArithmeticFunction.moebius g : ℝ) / (g : ℝ) := by
    have hmul := Nat.totient_eq_mul_prod_factors M
    have hprod : (Nat.totient M : ℝ) / (M : ℝ) = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have h1 : (Nat.totient M : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hmul
        simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using this
      rw [h1]; field_simp
    rw [hprod, show (∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ M.primeFactors, ((-(p : ℝ)⁻¹) + 1) from Finset.prod_congr rfl fun _ _ => by ring,
      Finset.prod_add]
    have hsqf : (∑ g ∈ M.divisors, (ArithmeticFunction.moebius g : ℝ) / (g : ℝ)) =
        ∑ g ∈ M.divisors.filter Squarefree, (ArithmeticFunction.moebius g : ℝ) / (g : ℝ) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hns => ?_
      simp only [Finset.mem_filter, not_and] at hns
      have := ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hns hg)
      simp [this]
    rw [hsqf]
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powerset] at hs
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hM.ne'⟩, ?_⟩
      · exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd M)
      · rw [Nat.squarefree_iff_prime_squarefree]
        intro p hpp hsq
        have hpd : p ∣ ∏ q ∈ s, q := (dvd_mul_right p p).trans hsq
        obtain ⟨q, hqs, hpq⟩ := hpp.prime.dvd_finset_prod_iff id |>.mp hpd
        have hqp := Nat.prime_of_mem_primeFactors (hs hqs)
        have hpe : q = p := ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq).symm
        subst hpe
        have hmul_eq : ∏ r ∈ s, r = q * ∏ r ∈ s.erase q, r :=
          (Finset.mul_prod_erase s id hqs).symm
        rw [hmul_eq] at hsq
        have hq_rest : q ∣ ∏ r ∈ s.erase q, r := (mul_dvd_mul_iff_left hpp.ne_zero).mp hsq
        obtain ⟨r, hrs, hqr⟩ := hpp.prime.dvd_finset_prod_iff id |>.mp hq_rest
        have hrp := Nat.prime_of_mem_primeFactors (hs (Finset.mem_erase.mp hrs).2)
        exact (Finset.mem_erase.mp hrs).1 (((Nat.prime_dvd_prime_iff_eq hpp hrp).mp hqr).symm)
    · intro s1 h1 s2 h2 heq
      rw [Finset.mem_powerset] at h1 h2
      ext p; constructor <;> intro hp
      · have hpp := Nat.prime_of_mem_primeFactors (h1 hp)
        have hd : p ∣ ∏ q ∈ s2, q := heq ▸ Finset.dvd_prod_of_mem _ hp
        obtain ⟨q, hq, hpq⟩ := hpp.prime.dvd_finset_prod_iff id |>.mp hd
        have hqp := Nat.prime_of_mem_primeFactors (h2 hq)
        exact ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq) ▸ hq
      · have hpp := Nat.prime_of_mem_primeFactors (h2 hp)
        have hd : p ∣ ∏ q ∈ s1, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
        obtain ⟨q, hq, hpq⟩ := hpp.prime.dvd_finset_prod_iff id |>.mp hd
        have hqp := Nat.prime_of_mem_primeFactors (h1 hq)
        exact ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq) ▸ hq
    · intro g hg
      simp only [Finset.mem_filter, Nat.mem_divisors] at hg
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg.1.1 hM
      refine ⟨g.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hg.1.1 hM.ne'), ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hg.2
    · intro s hs
      rw [Finset.mem_powerset] at hs
      have hcard : ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          have hpp := Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_self p s))
          have hcop : p.Coprime (∏ q ∈ s, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hq)))).mpr
                (fun h => hps (h ▸ hq))
          rw [Finset.prod_insert hps, Finset.card_insert_of_notMem hps,
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hpp,
            ih (fun q hq => hs (Finset.mem_insert_of_mem hq)), pow_succ']
      simp only [Finset.prod_const_one, one_mul, hcard, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_inv_distrib]
      have : (∏ p ∈ s, (-(p : ℝ)⁻¹)) = (-1 : ℝ) ^ s.card * (∏ p ∈ s, (p : ℝ))⁻¹ := by
        calc (∏ p ∈ s, (-(p : ℝ)⁻¹)) = ∏ p ∈ s, (-1 : ℝ) * (p : ℝ)⁻¹ :=
              Finset.prod_congr rfl fun _ _ => by ring
          _ = (-1 : ℝ) ^ s.card * (∏ p ∈ s, (p : ℝ))⁻¹ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib]
      simpa [div_eq_mul_inv] using this
  rw [hcount, hphi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ g ∈ M.divisors, ((ArithmeticFunction.moebius g : ℝ) * ((Y / g : ℕ) : ℝ) -
          (Y : ℝ) * ((ArithmeticFunction.moebius g : ℝ) / (g : ℝ)))|
      ≤ ∑ g ∈ M.divisors, |(ArithmeticFunction.moebius g : ℝ) *
          (((Y / g : ℕ) : ℝ) - (Y : ℝ) / (g : ℝ))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun g _ => by congr 1; ring)
    _ ≤ ∑ _g ∈ M.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) hM
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := g)
          exact_mod_cast this
        have hfl : |((Y / g : ℕ) : ℝ) - (Y : ℝ) / (g : ℝ)| ≤ 1 := by
          have h1 : (g : ℝ) * ((Y / g : ℕ) : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast Nat.mul_div_le Y g
          have h2 : (Y : ℝ) < (g : ℝ) * (((Y / g : ℕ) : ℝ) + 1) := by
            have := Nat.lt_div_mul_add hg_pos (a := Y)
            have : Y < g * (Y / g + 1) := by linarith
            exact_mod_cast this
          have hgp : (0 : ℝ) < g := by exact_mod_cast hg_pos
          have hlo : ((Y / g : ℕ) : ℝ) ≤ (Y : ℝ) / (g : ℝ) := (le_div_iff₀ hgp).mpr (by linarith)
          have hhi : (Y : ℝ) / (g : ℝ) < ((Y / g : ℕ) : ℝ) + 1 := (div_lt_iff₀ hgp).mpr (by linarith)
          rw [abs_le]; constructor <;> linarith
        exact (mul_le_mul hmu hfl (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    _ = (M.divisors.card : ℝ) := by simp

/-- Hyperbola-method lower bound on `∑_{1 ≤ m ≤ X, (m, 2n) = 1} ∑_{d ∣ m} (-n / d)`. -/
lemma hyperbola_lower_bound {n : ℕ} [NeZero (8 * n)] (hn : 0 < n) :
    let X : ℕ := n ^ 4
    (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) * (DirichletCharacter.LFunction (jacobiChar n hn) 1).re -
      272 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ) ≤
    ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
      ((∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d : ℤ) : ℝ) := by
  intro X
  let ψ := jacobiChar n hn
  have hψ_ne : ψ ≠ 1 := jacobiChar_ne_one hn
  have hψ_sq : ψ ^ 2 = 1 := jacobiChar_sq_eq_one hn
  let D : ℕ := n ^ 2
  have hD_sq : D * D = X := by simp [D, X]; ring
  have hsum_eq : ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
      ((∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d : ℤ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, (ψ d).re *
        (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) := by
    have hL : ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
        ((∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d : ℤ) : ℝ) =
        ∑ p ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
          (fun p => p.1 * p.2 ≤ X ∧ p.1.Coprime (2 * n) ∧ p.2.Coprime (2 * n)),
          (ψ p.1).re := by
      rw [show (∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
            ((∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d : ℤ) : ℝ)) =
          ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
            ∑ d ∈ m.divisors, (ψ d).re from Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_filter] at hm
        push_cast; refine Finset.sum_congr rfl fun d hd => ?_
        have hcd : d.Coprime (2 * n) := hm.2.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
        rw [jacobiChar_apply_nat hn hcd]; simp]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.2, x.1 / x.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨m, d⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hx
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
        have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hx.2.1
        have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2.1) hd_pos
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hx.2.1).trans hx.1.1.2⟩,
          ⟨hq_pos, (Nat.div_le_self m d).trans hx.1.1.2⟩⟩,
          by rw [hm_eq]; exact hx.1.1.2,
          hx.1.2.coprime_dvd_left hx.2.1,
          hx.1.2.coprime_dvd_left (Nat.div_dvd_of_dvd hx.2.1)⟩
      · rintro ⟨m1, d1⟩ h1 ⟨m2, d2⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h1 h2
        have hd : d1 = d2 := congrArg Prod.fst heq
        have hq : m1 / d1 = m2 / d2 := congrArg Prod.snd heq
        have hm : m1 = m2 := by
          rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, hd]
          congr 1; exact hd ▸ hq
        exact Sigma.ext hm (heq_of_eq hd)
      · rintro ⟨d, k⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        refine ⟨⟨d * k, d⟩, ?_, Prod.ext rfl (Nat.mul_div_right k hp.1.1.1)⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨⟨Nat.succ_le_of_lt (mul_pos hp.1.1.1 hp.1.2.1), hp.2.1⟩, Nat.Coprime.mul_left hp.2.2.1 hp.2.2.2⟩,
          dvd_mul_right d k, (mul_pos hp.1.1.1 hp.1.2.1).ne'⟩
    rw [hL, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    by_cases hcd : d.Coprime (2 * n)
    · have hset : (Finset.Icc 1 X).filter (fun k => d * k ≤ X ∧ d.Coprime (2 * n) ∧ k.Coprime (2 * n)) =
          (Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hcd, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, hle, hc⟩ => ⟨⟨h1, (Nat.le_div_iff_mul_le hd.1).mpr (by linarith)⟩, hc.2⟩,
          fun ⟨⟨h1, h2⟩, hc⟩ => ⟨⟨h1, h2.trans (Nat.div_le_self X d)⟩,
            by linarith [(Nat.le_div_iff_mul_le hd.1).mp h2], hcd, hc⟩⟩
      rw [← Finset.sum_filter, hset]; simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · have hz : ψ d = 0 := jacobiChar_apply_noncoprime hn hcd
      simp [hcd, hz]
  rw [hsum_eq]
  have hsplit_Icc : Finset.Icc 1 X = Finset.Icc 1 D ∪ Finset.Icc (D + 1) X := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]
    have : D ≤ X := by rw [← hD_sq]; exact Nat.le_mul_self D
    omega
  have hdj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) X) := by
    rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit_Icc, Finset.sum_union hdj]
  -- Bound Part 1: 1 ≤ d ≤ D
  have hpart1 : (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) *
      (DirichletCharacter.LFunction ψ 1).re - 129 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 D, (ψ d).re *
        (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) := by
    have htau2n : ((2 * n).divisors.card : ℝ) ≤ 2 * (n.divisors.card : ℝ) := by
      have h1 : (2 * n).divisors.card ≤ 2 * n.divisors.card := by
        have hsub : (2 * n).divisors ⊆ n.divisors ∪ n.divisors.image (2 * ·) := by
          intro d hd
          simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image] at hd ⊢
          by_cases h2 : 2 ∣ d
          · obtain ⟨d', rfl⟩ := h2
            right; refine ⟨d', ⟨?_, hn.ne'⟩, rfl⟩
            exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd.1
          · left; exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_left hd.1, hn.ne'⟩
        calc (2 * n).divisors.card ≤ (n.divisors ∪ n.divisors.image (2 * ·)).card := Finset.card_le_card hsub
          _ ≤ n.divisors.card + (n.divisors.image (2 * ·)).card := Finset.card_union_le _ _
          _ ≤ n.divisors.card + n.divisors.card := Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * n.divisors.card := by ring
      exact_mod_cast h1
    have hdiff1 : |∑ d ∈ Finset.Icc 1 D, (ψ d).re *
        ((((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
          (X : ℝ) / (d : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)))| ≤
        2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ) + (D : ℝ) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 D, |(ψ d).re| *
              |(((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
                (X : ℝ) / (d : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ _d ∈ Finset.Icc 1 D, (((2 * n).divisors.card : ℝ) + 1) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
            have hψ1 : |(ψ d).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_char_le_one ψ d)
            have hc := card_coprime_Icc_sub_le (show 0 < 2 * n by omega) (X / d)
            have hfl : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
              have hdp : (0 : ℝ) < d := by exact_mod_cast hd_pos
              have hlo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
                (le_div_iff₀ hdp).mpr (by exact_mod_cast Nat.div_mul_le_self X d)
              have hhi : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
                rw [div_le_iff₀ hdp]
                have hlt := Nat.lt_div_mul_add hd_pos (a := X)
                exact_mod_cast (by linarith : X ≤ (X / d + 1) * d)
              rw [abs_le]; constructor <;> linarith
            have hphi_le : (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le (2 * n)) (by positivity)
            have htot : |(((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
                (X : ℝ) / (d : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))| ≤
                ((2 * n).divisors.card : ℝ) + 1 := by
              have htri := abs_add_le
                ((((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
                  ((X / d : ℕ) : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)))
                ((((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)))
              have heq : ((((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
                  ((X / d : ℕ) : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))) +
                  ((((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))) =
                  (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
                  (X : ℝ) / (d : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) := by ring
              rw [heq] at htri
              have h2 : |(((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))| ≤ 1 := by
                have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
                rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) h2n_pos.le)]
                exact (mul_le_mul hfl hphi_le (div_nonneg (Nat.cast_nonneg _) h2n_pos.le) (by norm_num)).trans_eq (one_mul 1)
              have hc' : |(((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
                  ((X / d : ℕ) : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))| ≤ ((2 * n).divisors.card : ℝ) := by
                simpa [Nat.cast_mul, Nat.cast_ofNat] using hc
              linarith
            exact (mul_le_mul hψ1 htot (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
        _ = (D : ℝ) * (((2 * n).divisors.card : ℝ) + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ ≤ (D : ℝ) * (2 * (n.divisors.card : ℝ) + 1) := by nlinarith
        _ = 2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ) + (D : ℝ) := by simp [D]; ring
    have hL_approx : |(DirichletCharacter.LFunction ψ 1).re -
        ∑ d ∈ Finset.Icc 1 D, (ψ d).re / (d : ℝ)| ≤ 128 * (n : ℝ) / ((D : ℝ) + 1) := by
      have h := norm_partial_L1_sub_le hψ_ne D
      have hre : (DirichletCharacter.LFunction ψ 1 - ∑ d ∈ Finset.Icc 1 D, ψ d / (d : ℂ)).re =
          (DirichletCharacter.LFunction ψ 1).re - ∑ d ∈ Finset.Icc 1 D, (ψ d).re / (d : ℝ) := by
        rw [Complex.sub_re, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun d _ => by
          rw [show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]
      rw [← hre]
      have hcalc : 16 * ((8 * n : ℕ) : ℝ) / ((D : ℝ) + 1) = 128 * (n : ℝ) / ((D : ℝ) + 1) := by
        push_cast; ring
      exact ((Complex.abs_re_le_norm _).trans h).trans_eq hcalc
    have hmain_eq : ∑ d ∈ Finset.Icc 1 D, (ψ d).re * ((X : ℝ) / (d : ℝ) *
        ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))) =
        (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, (ψ d).re / (d : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have hsub_eq : (∑ d ∈ Finset.Icc 1 D, (ψ d).re *
        (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ)) -
        (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, (ψ d).re / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 D, (ψ d).re *
          ((((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) -
            (X : ℝ) / (d : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ))) := by
      rw [← hmain_eq, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
    have hphi_le : (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le (2 * n)) (by positivity)
    have herr_main : (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) *
        ((DirichletCharacter.LFunction ψ 1).re - ∑ d ∈ Finset.Icc 1 D, (ψ d).re / (d : ℝ)) ≤
        128 * (n : ℝ) ^ 3 := by
      have h1 : (X : ℝ) * (128 * (n : ℝ) / ((D : ℝ) + 1)) ≤ 128 * (n : ℝ) ^ 3 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        simp only [X, D]; push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      have h2 := (abs_le.mp hL_approx).2
      calc _ ≤ (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) * (128 * (n : ℝ) / ((D : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (X : ℝ) * (128 * (n : ℝ) / ((D : ℝ) + 1)) := by
            have := mul_le_mul_of_nonneg_left hphi_le (show 0 ≤ (X : ℝ) * (128 * (n : ℝ) / ((D : ℝ) + 1)) by positivity)
            linarith
        _ ≤ 128 * (n : ℝ) ^ 3 := h1
    have hD_le : (D : ℝ) ≤ (n : ℝ) ^ 3 := by
      simp only [D]; push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have h1 := (abs_le.mp hdiff1).1
    linarith [hsub_eq, herr_main, hD_le]
  -- Bound Part 2: D < d ≤ X (swap summation order!)
  have hpart2 : -(16 * (n : ℝ) ^ 3) ≤
      ∑ d ∈ Finset.Icc (D + 1) X, (ψ d).re *
        (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) := by
    have hswap : ∑ d ∈ Finset.Icc (D + 1) X, (ψ d).re *
        (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) =
        ∑ k ∈ (Finset.Icc 1 D).filter (fun k => k.Coprime (2 * n)),
          ∑ d ∈ Finset.Icc (D + 1) (X / k), (ψ d).re := by
      have hL : ∑ d ∈ Finset.Icc (D + 1) X, (ψ d).re *
          (((Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n))).card : ℝ) =
          ∑ p ∈ (Finset.Icc (D + 1) X ×ˢ Finset.Icc 1 D).filter
            (fun p => p.1 * p.2 ≤ X ∧ p.2.Coprime (2 * n)), (ψ p.1).re := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        have hsub : (Finset.Icc 1 D).filter (fun k => d * k ≤ X ∧ k.Coprime (2 * n)) =
            (Finset.Icc 1 (X / d)).filter (fun k => k.Coprime (2 * n)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, _⟩, hle, hc⟩
            exact ⟨⟨h1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)⟩, hc⟩
          · rintro ⟨⟨h1, h2⟩, hc⟩
            have hle : d * k ≤ X := by linarith [(Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h2]
            have hkD : k ≤ D := by nlinarith [hd.1, hD_sq]
            exact ⟨⟨h1, hkD⟩, hle, hc⟩
        rw [← Finset.sum_filter, hsub]; simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hL, Finset.sum_filter, Finset.sum_product_right, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      by_cases hck : k.Coprime (2 * n)
      · rw [if_pos hck, ← Finset.sum_filter]
        exact Finset.sum_congr (by
          ext d; constructor
          · intro hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
            exact ⟨hd.1.1, (Nat.le_div_iff_mul_le hk.1).mpr hd.2.1⟩
          · intro hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
            exact ⟨⟨hd.1, hd.2.trans (Nat.div_le_self X k)⟩, (Nat.le_div_iff_mul_le hk.1).mp hd.2, hck⟩)
          fun _ _ => rfl
      · simp [hck]
    rw [hswap]
    have hbd : |∑ k ∈ (Finset.Icc 1 D).filter (fun k => k.Coprime (2 * n)),
        ∑ d ∈ Finset.Icc (D + 1) (X / k), (ψ d).re| ≤ 16 * (n : ℝ) ^ 3 := by
      calc _ ≤ ∑ k ∈ (Finset.Icc 1 D).filter (fun k => k.Coprime (2 * n)),
              |∑ d ∈ Finset.Icc (D + 1) (X / k), (ψ d).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ (Finset.Icc 1 D).filter (fun k => k.Coprime (2 * n)), (16 * (n : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hdiff : ∑ d ∈ Finset.Icc (D + 1) (X / k), (ψ d).re =
                (∑ d ∈ Finset.Icc 1 (X / k), (ψ d).re) - ∑ d ∈ Finset.Icc 1 D, (ψ d).re := by
              by_cases hle : D ≤ X / k
              · have hs : Finset.Icc 1 (X / k) = Finset.Icc 1 D ∪ Finset.Icc (D + 1) (X / k) := by
                  ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
                have hdj' : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) (X / k)) := by
                  rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
                rw [hs, Finset.sum_union hdj']; ring
              · exfalso; have hkD := (Finset.mem_filter.mp (by assumption)).1; simp only [Finset.mem_Icc] at hkD
                have : D ≤ X / k := (Nat.le_div_iff_mul_le hkD.1).mpr (by nlinarith [hkD.2, hD_sq])
                exact hle this
            rw [hdiff]
            have hb1 : |∑ d ∈ Finset.Icc 1 (X / k), (ψ d).re| ≤ ((8 * n : ℕ) : ℝ) := by
              rw [← Complex.re_sum]
              exact (Complex.abs_re_le_norm _).trans (partial_sum_char_le hψ_ne (X / k))
            have hb2 : |∑ d ∈ Finset.Icc 1 D, (ψ d).re| ≤ ((8 * n : ℕ) : ℝ) := by
              rw [← Complex.re_sum]
              exact (Complex.abs_re_le_norm _).trans (partial_sum_char_le hψ_ne D)
            have := abs_sub (∑ d ∈ Finset.Icc 1 (X / k), (ψ d).re) (∑ d ∈ Finset.Icc 1 D, (ψ d).re)
            push_cast at hb1 hb2; linarith
        _ ≤ ((Finset.Icc 1 D).card : ℝ) * (16 * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ = 16 * (n : ℝ) ^ 3 := by simp [D]; ring
    linarith [(abs_le.mp hbd).1]
  have hn_pos_r : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  dsimp only [ψ] at hpart1
  linarith [hpart1, hpart2, hn_pos_r]

/-- Lower bound on `L(1, jacobiChar n)` via Siegel's theorem on its primitive character. -/
lemma L1_jacobiChar_ge_rpow :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero (8 * n)] (hn : 0 < n),
      c * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (DirichletCharacter.LFunction (jacobiChar n hn) 1).re := by
  obtain ⟨cS, hcS_pos, hcS⟩ := siegel_lower_bound
  obtain ⟨cφ, hcφ_pos, hcφ⟩ := totient_div_ge_rpow
  refine ⟨cS * cφ * (8 : ℝ) ^ (-(3 / 16 : ℝ)), by positivity, fun n _ hn => ?_⟩
  let ψ := jacobiChar n hn
  have hψ_ne : ψ ≠ 1 := jacobiChar_ne_one hn
  have hψ_sq : ψ ^ 2 = 1 := jacobiChar_sq_eq_one hn
  let q0 := ψ.conductor
  have hq0_dvd : q0 ∣ 8 * n := DirichletCharacter.conductor_dvd_level ψ
  have hq0_pos : 0 < q0 := Nat.pos_of_dvd_of_pos hq0_dvd (by omega)
  haveI : NeZero q0 := ⟨hq0_pos.ne'⟩
  let χ0 : DirichletCharacter ℂ q0 := ψ.primitiveCharacter
  have hχ0_prim : χ0.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive ψ
  have hχ0_ne : χ0 ≠ 1 := by
    intro h1
    apply hψ_ne
    have hch := DirichletCharacter.changeLevel_primitiveCharacter ψ
    dsimp only [χ0] at h1
    rw [h1, map_one] at hch; exact hch.symm
  have hχ0_sq : χ0 ^ 2 = 1 := by
    have hch : DirichletCharacter.changeLevel hq0_dvd (χ0 ^ 2) = 1 := by
      have hcp := DirichletCharacter.changeLevel_primitiveCharacter ψ
      rw [map_pow]; change (DirichletCharacter.changeLevel hq0_dvd ψ.primitiveCharacter) ^ 2 = 1
      rw [hcp, hψ_sq]
    ext u
    obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hq0_dvd u
    have heval := congrArg (fun ξ : DirichletCharacter ℂ (8 * n) => ξ (w : ZMod (8 * n))) hch
    rw [MulChar.one_apply w.isUnit] at heval
    have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd (χ0 ^ 2) hq0_dvd w
    have hw' : (w : ZMod (8 * n)).cast = (u : ZMod q0) := by
      have := congrArg Units.val hw; exact this
    rw [hcl, hw'] at heval
    rw [MulChar.one_apply u.isUnit]
    exact heval
  have hLrel := DirichletCharacter.LFunction_changeLevel hq0_dvd χ0 (s := 1) (Or.inl hχ0_ne)
  rw [DirichletCharacter.changeLevel_primitiveCharacter ψ] at hLrel
  have hL0_pos := LFunction_one_pos_real hχ0_ne hχ0_sq
  have hprod_real : ∀ p ∈ (8 * n).primeFactors,
      ∃ r : ℝ, (1 - (p : ℝ)⁻¹) ≤ r ∧ (1 - χ0 p * (p : ℂ) ^ (-(1 : ℂ))) = (r : ℂ) := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpow : (p : ℂ) ^ (-(1 : ℂ)) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [show (-(1 : ℂ)) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg_one]
      push_cast; rfl
    rcases char_real_vals hχ0_sq (p : ZMod q0) with h | h | h
    · exact ⟨1, by have := inv_nonneg.mpr hp_pos.le; linarith, by rw [h, zero_mul, sub_zero]; simp⟩
    · exact ⟨1 - (p : ℝ)⁻¹, le_rfl, by rw [h, one_mul, hpow]; push_cast; ring⟩
    · exact ⟨1 + (p : ℝ)⁻¹, by have := inv_nonneg.mpr hp_pos.le; linarith,
        by rw [h, neg_one_mul, sub_neg_eq_add, hpow]; push_cast; ring⟩
  choose rp hrp_lb hrp_eq using hprod_real
  have hprod_eq : (∏ p ∈ (8 * n).primeFactors, (1 - χ0 p * (p : ℂ) ^ (-(1 : ℂ)))) =
      ((∏ p ∈ (8 * n).primeFactors, if h : p ∈ (8 * n).primeFactors then rp p h else 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p hp => by rw [dif_pos hp, hrp_eq p hp]
  have hre_eq : (DirichletCharacter.LFunction ψ 1).re =
      (DirichletCharacter.LFunction χ0 1).re *
        ∏ p ∈ (8 * n).primeFactors, (if h : p ∈ (8 * n).primeFactors then rp p h else 1) := by
    rw [hLrel, hprod_eq, Complex.mul_re, hL0_pos.2, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hpf_eq : (8 * n).primeFactors = (2 * n).primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hpp, hd, _⟩
      refine ⟨hpp, ?_, by omega⟩
      rcases hpp.dvd_mul.mp hd with h8 | hnn
      · exact dvd_mul_of_dvd_left (hpp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using h8)) n
      · exact dvd_mul_of_dvd_right hnn 2
    · rintro ⟨hpp, hd, _⟩
      exact ⟨hpp, hd.trans ⟨4, by ring⟩, by omega⟩
  have hphi_eq : (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ) =
      ∏ p ∈ (2 * n).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hmul := Nat.totient_eq_mul_prod_factors (2 * n)
    have h1 : (Nat.totient (2 * n) : ℝ) = (2 * n : ℝ) * ∏ p ∈ (2 * n).primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hmul
      simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using this
    rw [h1]; field_simp
  have hprod_lb : (Nat.totient (2 * n) : ℝ) / (2 * n : ℝ) ≤
      ∏ p ∈ (8 * n).primeFactors, (if h : p ∈ (8 * n).primeFactors then rp p h else 1) := by
    rw [hphi_eq, ← hpf_eq]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => by rw [dif_pos hp]; exact hrp_lb p hp)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    linarith [inv_le_one_of_one_le₀ hp1]
  have hL0_lb : cS * (8 * (n : ℝ)) ^ (-(3 / 16 : ℝ)) ≤ (DirichletCharacter.LFunction χ0 1).re := by
    have hq_le : (q0 : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hq0_dvd
    have hrp : (8 * (n : ℝ)) ^ (-(3 / 16 : ℝ)) ≤ (q0 : ℝ) ^ (-(3 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq0_pos) hq_le (by norm_num)
    exact (mul_le_mul_of_nonneg_left hrp hcS_pos.le).trans (hcS q0 χ0 hχ0_ne hχ0_sq hχ0_prim)
  rw [hre_eq]
  calc cS * cφ * (8 : ℝ) ^ (-(3 / 16 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ))
      = (cS * (8 * (n : ℝ)) ^ (-(3 / 16 : ℝ))) * (cφ * (n : ℝ) ^ (-(1 / 16 : ℝ))) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          show (-(1 / 4 : ℝ)) = -(3 / 16 : ℝ) + -(1 / 16 : ℝ) by norm_num, Real.rpow_add (by positivity)]
        ring
    _ ≤ (DirichletCharacter.LFunction χ0 1).re * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) :=
        mul_le_mul hL0_lb (hcφ n hn) (by positivity) hL0_pos.1.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod_lb hL0_pos.1.le

/-- Main theorem: for all sufficiently large `n`, there exist `a, d : ℕ` with
`0 < a`, `2 * a < d`, `d * d < n + a ^ 2`, and `d ∣ n + a ^ 2`. -/
theorem exists_small_divisor :
    ∃ N : ℕ, ∀ n > N, ∃ a d : ℕ, 0 < a ∧ 2 * a < d ∧ d * d < n + a ^ 2 ∧ d ∣ n + a ^ 2 := by
  obtain ⟨cL, hcL_pos, hcL⟩ := L1_jacobiChar_ge_rpow
  obtain ⟨cφ, hcφ_pos, hcφ⟩ := totient_div_ge_rpow
  obtain ⟨Cτ, hCτ_pos, hCτ⟩ := tau_le_rpow
  let K : ℝ := (2 / 11 : ℝ) * cφ * cL
  have hK_pos : 0 < K := by positivity
  let N : ℕ := Nat.ceil (((6 * Cτ + 60) / K) ^ (8 : ℕ)) + 1
  refine ⟨N, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  haveI : NeZero (8 * n) := ⟨by omega⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_big : (6 * Cτ + 60) / K ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (((6 * Cτ + 60) / K) ^ (8 : ℕ)) ≤ (n : ℝ) := by
      have := Nat.le_ceil (((6 * Cτ + 60) / K) ^ (8 : ℕ))
      have hN : (Nat.ceil (((6 * Cτ + 60) / K) ^ (8 : ℕ)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      exact this.trans hN
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    simpa [show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num] using h2
  let X : ℕ := n ^ 4
  have hX_pos : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.one_le_pow 4 n hn_pos
  -- Upper bound on ∑_{Q ∈ Red n} (repSetLe n Q X).card
  have hup : (∑ Q ∈ Red n, ((repSetLe n Q X).card : ℝ)) ≤
      ((Red n).card : ℝ) * (11 * (n : ℝ) ^ (7 / 2 : ℝ)) := by
    calc _ ≤ ∑ _Q ∈ Red n, (Real.pi * (X : ℝ) / Real.sqrt n + 7 * Real.sqrt X) := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have hred := (mem_Red_iff hn_pos).mp hQ
          have ha1 : (1 : ℝ) ≤ (Q.a : ℝ) := by exact_mod_cast hred.1
          have ha_sq : (Q.a : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
            have h1 : (2 * Q.b) ^ 2 ≤ Q.a ^ 2 := by
              have := sq_le_sq.mpr (show |2 * Q.b| ≤ |Q.a| by rw [abs_of_pos hred.1]; exact hred.2.2.1)
              simpa [pow_two] using this
            have h2 : Q.a ^ 2 ≤ Q.a * Q.c := by nlinarith [hred.1, hred.2.2.2]
            have h3 : Q.a * Q.c - Q.b ^ 2 = n := hred.2.1
            exact_mod_cast (by nlinarith : Q.a ^ 2 ≤ 4 * (n : ℤ))
          refine ellipse_card_le ha1 hn1 hX_pos ha_sq (b := (Q.b : ℝ)) (repSetLe n Q X) fun v hv => ?_
          have hev := (mem_repSetLe_iff hn_pos hred).mp hv
          have hmul : (Q.a : ℝ) * ((Q.a : ℝ) * ((v.1 : ℝ) + (Q.b : ℝ) / (Q.a : ℝ) * (v.2 : ℝ)) ^ 2 +
              (n : ℝ) / (Q.a : ℝ) * (v.2 : ℝ) ^ 2) = (Q.a : ℝ) * (Q.eval v.1 v.2 : ℝ) := by
            have hd : (Q.a : ℝ) * (Q.c : ℝ) - (Q.b : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hred.2.1
            simp only [BQF.eval]; push_cast; field_simp; nlinarith [hd]
          have ha0 : (0 : ℝ) < (Q.a : ℝ) := by linarith
          exact le_of_mul_le_mul_left (hmul.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hev) ha0.le)) ha0
      _ = ((Red n).card : ℝ) * (Real.pi * (X : ℝ) / Real.sqrt n + 7 * Real.sqrt X) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Red n).card : ℝ) * (11 * (n : ℝ) ^ (7 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (X : ℝ) / Real.sqrt n = (n : ℝ) ^ (7 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, show (X : ℝ) = (n : ℝ) ^ (4 : ℝ) by simp [X],
              ← Real.rpow_sub (by positivity)]; norm_num
          have h2 : Real.sqrt X = (n : ℝ) ^ (2 : ℝ) := by
            rw [show (X : ℝ) = ((n : ℝ) ^ 2) ^ 2 by simp [X]; ring, Real.sqrt_sq (by positivity)]
            exact (Real.rpow_natCast (n : ℝ) 2).symm
          have h3 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (7 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          have hpi : Real.pi < 4 := Real.pi_lt_four
          have hpi' : Real.pi * (n : ℝ) ^ (7 / 2 : ℝ) ≤ 4 * (n : ℝ) ^ (7 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpi.le (Real.rpow_nonneg (by positivity) _)
          rw [mul_div_assoc, h1, h2]; linarith
  -- Lower bound on ∑_{Q ∈ Red n} (repSetLe n Q X).card
  have hlow : 2 * ((X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) *
      (DirichletCharacter.LFunction (jacobiChar n hn_pos) 1).re -
      272 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ)) ≤
      ∑ Q ∈ Red n, ((repSetLe n Q X).card : ℝ) := by
    have h1 := hyperbola_lower_bound hn_pos
    have h2 : ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
        ((∑ d ∈ m.divisors, jacobiSym (-(n : ℤ)) d : ℤ) : ℝ) ≤
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
          (repTotal (-(n : ℤ)) m : ℝ) :=
      Finset.sum_le_sum fun m hm => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        exact_mod_cast sum_jacobi_le_repTotal hn_pos hm.1.1 hm.2
    have h3 : 2 * ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
        (repTotal (-(n : ℤ)) m : ℝ) ≤
        ∑ Q ∈ Red n, ((repSetLe n Q X).card : ℝ) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
              ∑ Q ∈ Red n, (((repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ))).card : ℝ) :=
            Finset.sum_le_sum fun m hm => by
              rw [Finset.mem_filter, Finset.mem_Icc] at hm
              exact_mod_cast rep_lower_bound hn_pos hm.1.1 hm.1.2 hm.2
        _ = ∑ Q ∈ Red n, ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
              (((repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ))).card : ℝ) :=
            Finset.sum_comm
        _ ≤ ∑ Q ∈ Red n, ((repSetLe n Q X).card : ℝ) := by
            refine Finset.sum_le_sum fun Q hQ => ?_
            have hred := (mem_Red_iff hn_pos).mp hQ
            have hdisj : Set.PairwiseDisjoint ((Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)) : Set ℕ)
                (fun m => (repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ))) := by
              intro m1 _ m2 _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro v h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (by exact_mod_cast h1.2.symm.trans h2.2)
            rw [show (∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n)),
                  (((repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ))).card : ℝ)) =
                ((((Finset.Icc 1 X).filter (fun m => m.Coprime (2 * n))).biUnion
                  (fun m => (repSetLe n Q X).filter (fun v => Q.eval v.1 v.2 = (m : ℤ)))).card : ℝ) by
              exact_mod_cast (Finset.card_biUnion hdisj).symm]
            exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    linarith
  -- Combine to get |Red n| > 5 * n.divisors.card
  have hgt : 5 * n.divisors.card < (Red n).card := by
    by_contra hle; push Not at hle
    have hcard_le : ((Red n).card : ℝ) ≤ 5 * Cτ * (n : ℝ) ^ (1 / 16 : ℝ) :=
      (by exact_mod_cast hle : ((Red n).card : ℝ) ≤ 5 * (n.divisors.card : ℝ)).trans
        (by linarith [hCτ n hn_pos])
    have hmain_lb : 2 * cφ * cL * (n : ℝ) ^ (59 / 16 : ℝ) ≤
        2 * (X : ℝ) * ((Nat.totient (2 * n) : ℝ) / (2 * n : ℝ)) *
          (DirichletCharacter.LFunction (jacobiChar n hn_pos) 1).re := by
      have hXeq : (X : ℝ) = (n : ℝ) ^ (4 : ℝ) := by simp [X]
      have hp : (n : ℝ) ^ (59 / 16 : ℝ) =
          (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
      rw [hXeq, hp]
      have hphi := hcφ n hn_pos
      have hL := hcL n hn_pos
      have hprod := mul_le_mul hphi hL (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * (n : ℝ) ^ (4 : ℝ) by positivity)
      calc 2 * cφ * cL * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)))
          = 2 * (n : ℝ) ^ (4 : ℝ) * (cφ * (n : ℝ) ^ (-(1 / 16 : ℝ)) * (cL * (n : ℝ) ^ (-(1 / 4 : ℝ)))) := by ring
        _ ≤ _ := by linarith
    have htau_err : 2 * (272 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ)) ≤
        (544 + 4 * Cτ) * (n : ℝ) ^ (3 : ℝ) := by
      have hτ := hCτ n hn_pos
      have hp : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      rw [Real.rpow_one] at hp
      have hτ_n : (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) :=
        hτ.trans (mul_le_mul_of_nonneg_left hp hCτ_pos.le)
      have hn3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by norm_cast
      rw [hn3]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
    have hstrict : (6 * Cτ + 60) * (n : ℝ) ^ (57 / 16 : ℝ) ≤ K * (n : ℝ) ^ (59 / 16 : ℝ) := by
      have h1 : 6 * Cτ + 60 ≤ K * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [div_le_iff₀ hK_pos] at hn_big; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (57 / 16 : ℝ))
      rwa [mul_assoc, ← Real.rpow_add (by positivity), show (1 / 8 : ℝ) + 57 / 16 = 59 / 16 by norm_num] at h2
    have hup_bd : ((Red n).card : ℝ) * (11 * (n : ℝ) ^ (7 / 2 : ℝ)) ≤
        55 * Cτ * (n : ℝ) ^ (57 / 16 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ 11 * (n : ℝ) ^ (7 / 2 : ℝ))
      have heq : (5 * Cτ * (n : ℝ) ^ (1 / 16 : ℝ)) * (11 * (n : ℝ) ^ (7 / 2 : ℝ)) =
          55 * Cτ * (n : ℝ) ^ (57 / 16 : ℝ) := by
        rw [show (5 * Cτ * (n : ℝ) ^ (1 / 16 : ℝ)) * (11 * (n : ℝ) ^ (7 / 2 : ℝ)) =
            55 * Cτ * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (7 / 2 : ℝ)) by ring,
          ← Real.rpow_add (by positivity)]; norm_num
      linarith
    have h3_le : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (57 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hcontra : 11 * (6 * Cτ + 60) * (n : ℝ) ^ (57 / 16 : ℝ) ≤
        55 * Cτ * (n : ℝ) ^ (57 / 16 : ℝ) + (544 + 4 * Cτ) * (n : ℝ) ^ (57 / 16 : ℝ) := by
      have h11K : 11 * K = 2 * cφ * cL := by simp [K]; ring
      have hst11 : 11 * (6 * Cτ + 60) * (n : ℝ) ^ (57 / 16 : ℝ) ≤ 2 * cφ * cL * (n : ℝ) ^ (59 / 16 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hstrict (by norm_num : (0 : ℝ) ≤ 11)
        linarith [show 11 * (K * (n : ℝ) ^ (59 / 16 : ℝ)) = 2 * cφ * cL * (n : ℝ) ^ (59 / 16 : ℝ) by
          rw [← mul_assoc, h11K]]
      have htau_bd : 2 * (272 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 * (n.divisors.card : ℝ)) ≤
          (544 + 4 * Cτ) * (n : ℝ) ^ (57 / 16 : ℝ) :=
        htau_err.trans (mul_le_mul_of_nonneg_left h3_le (by linarith))
      linarith [hlow, hup, hmain_lb, htau_bd, hst11, hup_bd]
    have hpos_p : (0 : ℝ) < (n : ℝ) ^ (57 / 16 : ℝ) := by positivity
    have hcoeff : 11 * (6 * Cτ + 60) ≤ 55 * Cτ + (544 + 4 * Cτ) :=
      le_of_mul_le_mul_right (by linarith [hcontra]) hpos_p
    linarith
  -- Extract a non-boundary reduced form and produce the witness (a, d)
  have hbnd := card_boundary_le hn_pos
  have hlt : ((Red n).filter (fun Q => Q.b = 0 ∨ |2 * Q.b| = Q.a ∨ Q.a = Q.c)).card < (Red n).card :=
    lt_of_le_of_lt hbnd hgt
  obtain ⟨Q, hQ_mem, hQ_nb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hQ_red : Q.IsReduced n := (mem_Red_iff hn_pos).mp hQ_mem
  have hnb : ¬ (Q.b = 0 ∨ |2 * Q.b| = Q.a ∨ Q.a = Q.c) := fun h => hQ_nb (Finset.mem_filter.mpr ⟨hQ_mem, h⟩)
  push Not at hnb
  exact witness_of_strict_reduced hQ_red hnb.1
    (lt_of_le_of_ne hQ_red.2.2.1 hnb.2.1) (lt_of_le_of_ne hQ_red.2.2.2 hnb.2.2)

end MO33411.Main


theorem OMA.solution : OMA.R_mo_33411_R1.H1 := by
  obtain ⟨N, hN⟩ := MO33411.Main.exists_small_divisor
  exact ⟨N, fun n hn _ => hN n hn⟩

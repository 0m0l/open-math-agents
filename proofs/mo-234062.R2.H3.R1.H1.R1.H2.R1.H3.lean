import OMAReductions.R_mo_234062_R2_H3_R1_H1_R1_H2_R1

/-!
# Lemma C (τ → 0), actual outer profile — Lean-ready statement + split glue (wDG run 8)

Profile (wDH7.2): for `m ≥ 30`, `ε = 1/m`, `β = m/(m+1)`, `c = √(1+a²)`, `R = √(a²+t²)`,
`g(t) = (c − R)(1 + a²/(2 m R²))`, `F(t) = (1 − β t) g(t)²` on `[0,1]`.
Lemma C: `∫₀¹ F(t) cos(ξ t) dt ≥ 0` for all real `ξ`
(equivalently `I(ξ) = ∫₀¹ F''(t)(1 − cos ξt) dt = ξ² ∫₀¹ F cos ξt ≥ 0`, two integrations by parts, `F(1) = F'(1) = 0`),
in the outer regime `a·m ≥ L0(m) = (2/3)(0.52 m)^{1/4}` ⟺ `2025 a⁴ m³ ≥ 208`.
Split used by the proof: END 1 (`0 ≤ ξ ≤ 157/50 < π`, all `a`), small `a ≤ 1/2` (R1d/R1e, wDH),
window `1/2 ≤ a ≤ 10` (Route A-2D certificate, wDG run 8: .oma/scratch/wDG/r8/final_cert.json),
large `a ≥ 10` (by hand, wDG run 8 N27 after wDH6.1/7.2d), and evenness in `ξ`.
-/

namespace WDG234LC

/-- actual outer profile `g(t) = (√(1+a²) − √(a²+t²)) (1 + a²/(2 m (a²+t²)))` -/
noncomputable def gprof (m : ℕ) (a t : ℝ) : ℝ :=
  (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

/-- `F(t) = (1 − (m/(m+1)) t) g(t)²` -/
noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

/-- cosine form of Lemma C at one `(m, a, ξ)` -/
def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t)

/-- LEMMA C (τ → 0), outer regime `a·m ≥ L0(m)`, every real `ξ` -/
def LemmaC : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ

/-- END 1 piece: `0 ≤ ξ ≤ 157/50` (`< π`), every `a > 0` -/
def LemmaC_end1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 157 / 50 → LemmaCcos m a ξ

/-- small-`a` piece (wDH R1d/R1e + corner): `0 < a ≤ 1/2`, outer regime, `ξ ≥ 157/50` -/
def LemmaC_small : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- WINDOW piece (wDG run 8, Route A-2D certificate): `1/2 ≤ a ≤ 10`, `ξ ≥ 157/50` -/
def LemmaC_window : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 10 → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- large-`a` piece (by hand, dossier wDG N27): `a ≥ 10`, `ξ ≥ 157/50` -/
def LemmaC_large : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 10 ≤ a → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- evenness in `ξ` -/
theorem lemmaCcos_neg (m : ℕ) (a ξ : ℝ) : LemmaCcos m a (-ξ) ↔ LemmaCcos m a ξ := by
  unfold LemmaCcos
  have h : (fun t => Fprof m a t * Real.cos (-ξ * t)) = (fun t => Fprof m a t * Real.cos (ξ * t)) := by
    funext t; rw [neg_mul, Real.cos_neg]
  rw [h]

/-- GLUE: the four pieces give Lemma C -/
theorem lemmaC_of_split (h1 : LemmaC_end1) (h2 : LemmaC_small) (h3 : LemmaC_window)
    (h4 : LemmaC_large) : LemmaC := by
  intro m hm a ha hL ξ
  have key : ∀ x : ℝ, 0 ≤ x → LemmaCcos m a x := by
    intro x hx
    rcases le_or_gt x (157 / 50) with hx1 | hx1
    · exact h1 m hm a ha x hx hx1
    · rcases le_or_gt a (1 / 2) with ha1 | ha1
      · exact h2 m hm a ha ha1 hL x hx1.le
      · rcases le_or_gt a 10 with ha2 | ha2
        · exact h3 m hm a ha1.le ha2 x hx1.le
        · exact h4 m hm a ha2.le x hx1.le
  rcases le_or_gt 0 ξ with hξ | hξ
  · exact key ξ hξ
  · have := key (-ξ) (by linarith)
    exact (lemmaCcos_neg m a ξ).mp this

/-! ## END 1, proved: `0 ≤ ξ ≤ 157/50 (< π)` (universal END 1, wDH5.24): `F ≥ 0` decreasing on `[0,1]` ⇒
`∫₀¹ F cos ξt ≥ ∫₀¹ F cos πt = ∫₀^{1/2} (F t − F (1−t)) cos πt ≥ 0`. -/

lemma gprof_anti {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := by
  unfold gprof
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsq : s ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hU1 : Real.sqrt (a ^ 2 + s ^ 2) ≤ Real.sqrt (a ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hU2 : Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hUu : 0 ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) := by linarith
  have hUle : Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + s ^ 2) := by
    linarith
  have hs0 : 0 < a ^ 2 + s ^ 2 := by positivity
  have hVle : a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) ≤ a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + s ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hVu : 0 ≤ 1 + a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) := by positivity
  refine ⟨mul_nonneg hUu hVu, ?_⟩
  apply mul_le_mul hUle (by linarith) hVu (by linarith)

lemma Fprof_anti {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ Fprof m a u ∧ Fprof m a u ≤ Fprof m a s := by
  unfold Fprof
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hb0 : 0 ≤ (m:ℝ) / ((m:ℝ) + 1) := by positivity
  have hb1 : (m:ℝ) / ((m:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1u : 0 ≤ 1 - (m:ℝ) / ((m:ℝ) + 1) * u := by nlinarith
  have h1le : 1 - (m:ℝ) / ((m:ℝ) + 1) * u ≤ 1 - (m:ℝ) / ((m:ℝ) + 1) * s := by nlinarith
  obtain ⟨hg0, hgle⟩ := gprof_anti hm ha hs hsu hu
  have hsq : gprof m a u ^ 2 ≤ gprof m a s ^ 2 := pow_le_pow_left₀ hg0 hgle 2
  refine ⟨mul_nonneg h1u (sq_nonneg _), ?_⟩
  exact mul_le_mul h1le hsq (sq_nonneg _) (by linarith)

lemma Fprof_cont {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) : Continuous (fun t => Fprof m a t) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hden : ∀ t : ℝ, 2 * (m:ℝ) * (a ^ 2 + t ^ 2) ≠ 0 := fun t => by positivity
  unfold Fprof gprof
  refine Continuous.mul (by fun_prop) (Continuous.pow (Continuous.mul (by fun_prop)
    (Continuous.add continuous_const (Continuous.div continuous_const (by fun_prop) hden))) 2)

theorem lemmaC_end1_proof : LemmaC_end1 := by
  intro m hm a ha ξ hξ0 hξ
  have hm0 : 0 < m := by omega
  have hpi : (157 / 50 : ℝ) < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hξpi : ξ ≤ Real.pi := by linarith
  have hc := Fprof_cont hm0 ha
  set F : ℝ → ℝ := fun t => Fprof m a t with hFdef
  have hint : ∀ (c x y : ℝ), IntervalIntegrable (fun t => F t * Real.cos (c * t)) MeasureTheory.volume x y :=
    fun c x y => (hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable x y
  have hF0 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t := fun t ht => (Fprof_anti hm0 ha ht.1 le_rfl ht.2).1
  -- step 1: cos(ξ t) ≥ cos(π t) on [0,1]
  have step1 : ∫ t in (0:ℝ)..1, F t * Real.cos (Real.pi * t) ≤ ∫ t in (0:ℝ)..1, F t * Real.cos (ξ * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hint _ _ _) (hint _ _ _)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hF0 t ht)
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg hξ0 ht.1
    · nlinarith [ht.2, Real.pi_pos]
    · nlinarith [ht.1]
  -- step 2: reflection t ↦ 1 − t
  set G : ℝ → ℝ := fun t => F t * Real.cos (Real.pi * t) with hGdef
  have hGc : Continuous G := hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ t in (0:ℝ)..1, G t = (∫ t in (0:ℝ)..(1/2), G t) + ∫ t in (1/2:ℝ)..1, G t :=
    (intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)).symm
  have hrefl : ∫ t in (1/2:ℝ)..1, G t = ∫ t in (0:ℝ)..(1/2), G (1 - t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => G t) (1:ℝ)]
    norm_num
  have hsum : (∫ t in (0:ℝ)..(1/2), G t) + ∫ t in (0:ℝ)..(1/2), G (1 - t)
      = ∫ t in (0:ℝ)..(1/2), (G t + G (1 - t)) :=
    (intervalIntegral.integral_add (hGc.intervalIntegrable _ _)
      ((hGc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
  have step2 : 0 ≤ ∫ t in (0:ℝ)..1, G t := by
    rw [hsplit, hrefl, hsum]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have hrw : G t + G (1 - t) = (F t - F (1 - t)) * Real.cos (Real.pi * t) := by
      simp only [hGdef]
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.cos_pi_sub]
      ring
    rw [hrw]
    apply mul_nonneg
    · have := (Fprof_anti (s := t) (u := 1 - t) hm0 ha ht.1 (by linarith [ht.2]) (by linarith [ht.1])).2
      linarith
    · apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  unfold LemmaCcos
  exact le_trans step2 step1

end WDG234LC

namespace WDJ234

/-! ## Fixed-point interval arithmetic (scale `D = 2^64`), kernel-evaluable -/

/-- fixed-point scale `D = 2^64` -/
def D : ℤ := 18446744073709551616

/-- floor / ceiling division by `D` -/
def fd (p : ℤ) : ℤ := p / D
def cd (p : ℤ) : ℤ := -((-p) / D)

/-- an interval `[lo/D, hi/D]` -/
structure Iz where
  lo : ℤ
  hi : ℤ

def Iz.pt (v : ℤ) : Iz := ⟨v, v⟩
def Iz.add (I J : Iz) : Iz := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iz.neg (I : Iz) : Iz := ⟨-I.hi, -I.lo⟩
def Iz.sub (I J : Iz) : Iz := ⟨I.lo - J.hi, I.hi - J.lo⟩
def Iz.mul (I J : Iz) : Iz :=
  ⟨fd (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))),
   cd (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))⟩
/-- inverse of a positive interval -/
def Iz.inv (I : Iz) : Option Iz :=
  if 0 < I.lo then some ⟨(D * D) / I.hi, -((-(D * D)) / I.lo)⟩ else none
/-- square root of a nonnegative interval -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then isqrtAux n f ((x + n / x) / 2) else x
/-- Newton integer square root (any result is fine: `sqLo`/`sqHi` check it) -/
def isqrt (n : ℕ) : ℕ := isqrtAux n 80 (1 <<< (n.log2 / 2 + 1))
def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0
def sqHi (n : ℕ) : ℕ :=
  if n ≤ isqrt n * isqrt n then isqrt n else if n ≤ (isqrt n + 1) * (isqrt n + 1) then isqrt n + 1 else n + 1
def Iz.sqrt (I : Iz) : Option Iz :=
  if 0 ≤ I.lo then some ⟨(sqLo (I.lo.toNat * D.toNat) : ℤ), (sqHi (I.hi.toNat * D.toNat) : ℤ)⟩ else none
/-- the integer constant `k` -/
def Iz.c (k : ℤ) : Iz := ⟨k * D, k * D⟩
def Iz.half : Iz := ⟨D / 2, D / 2⟩
/-- upper bound of `|x|` -/
def Iz.absUp (I : Iz) : ℤ := max I.hi (-I.lo)

/-- interval enclosure of `F''` (straight-line program; mirrors `F2s`) -/
def F2iv (T A E B : Iz) : Option Iz := do
  let one := Iz.c 1
  let a2 := A.mul A
  let t2 := T.mul T
  let R ← (a2.add t2).sqrt
  let c ← (one.add a2).sqrt
  let icR ← (c.add R).inv
  let n := (one.sub t2).mul icR
  let iR ← R.inv
  let iR2 := iR.mul iR
  let iR4 := iR2.mul iR2
  let n1 := (T.mul iR).neg
  let n2 := ((a2.mul iR2).mul iR).neg
  let ea := E.mul a2
  let q := one.add ((ea.mul iR2).mul Iz.half)
  let q1 := ((ea.mul T).mul iR4).neg
  let q2 := ((ea.mul iR4).neg).add ((((Iz.c 4).mul ea).mul t2).mul (iR4.mul iR2))
  let g := n.mul q
  let g1 := (n1.mul q).add (n.mul q1)
  let g2 := ((n2.mul q).add ((Iz.c 2).mul (n1.mul q1))).add (n.mul q2)
  let bt := one.sub (B.mul T)
  pure ((bt.mul (((Iz.c 2).mul (g1.mul g1)).add ((Iz.c 2).mul (g.mul g2)))).sub
    ((Iz.c 4).mul (B.mul (g.mul g1))))

/-- the `t`-piece `[i/N, (i+1)/N]` (`N` divides `D`) -/
def tpiece (N i : ℕ) : Iz := ⟨(i : ℤ) * (D / N), ((i : ℤ) + 1) * (D / N)⟩

/-- `lo_i ≤ (F''-enclosure on piece i).lo` for every piece -/
def losOK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match F2iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOK N A E B (i + 1) ls

/-- rotation `(C + iS)(c + is)` -/
def rot (C S c s : Iz) : Iz × Iz := ((C.mul c).sub (S.mul s), (S.mul c).add (C.mul s))

/-- `[(C_1,S_1), …, (C_k,S_k)]`, `(C_{j+1}, S_{j+1}) = rot (C_j, S_j) (c, s)` -/
def rowAux (c s : Iz) : ℕ → Iz → Iz → List (Iz × Iz)
  | 0, _, _ => []
  | k + 1, C, S => match rot C S c s with
    | (C', S') => (C', S') :: rowAux c s k C' S'

/-- `[l_0 − l_1, …, l_{n−2} − l_{n−1}, l_{n−1}]` -/
def diffs : List ℤ → List ℤ
  | [] => []
  | [l] => [l]
  | l :: l' :: ls => (l - l') :: diffs (l' :: ls)

/-- exact integer × interval (scale `D · D`) -/
def smul (k : ℤ) (I : Iz) : Iz := if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- `(Σ d_j S_j, Σ j d_j C_j)` over `j = i, i+1, …` (exact, scale `D²`) -/
def accT : ℕ → List ℤ → List (Iz × Iz) → Iz × Iz
  | _, [], _ => (Iz.pt 0, Iz.pt 0)
  | _, _ :: _, [] => (Iz.pt 0, Iz.pt 0)
  | j, d :: ds, cs :: rs => match accT (j + 1) ds rs with
    | (T1, T2) => ((smul d cs.2).add T1, (smul ((j : ℤ) * d) cs.1).add T2)

/-- sum and `Σ |l_i| ((i+1)³ − i³)` -/
def sumL : List ℤ → ℤ
  | [] => 0
  | l :: ls => l + sumL ls
def absL : List ℤ → ℤ
  | [] => 0
  | l :: ls => |l| + absL ls
def s3L : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, l :: ls => |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + s3L (i + 1) ls

/-- the check at the centre `x = k/4` (ξ-cell `[x − 1/4, x + 1/4]`) for one `a`-cell with lower bounds `los`, given the trig row:
`J(x) − |J'(x)|/4 − L/32 > 0` multiplied by `96 N³ k² D²` -/
def centreOK (N : ℕ) (los : List ℤ) (k : ℤ) (row : List (Iz × Iz)) : Bool :=
  match accT 1 (diffs los) row with
  | (T1, T2) => decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

/-- a cell: `a`-box, lower bounds, number of centres -/
structure Cell where
  A : Iz
  los : List ℤ
  G : ℕ

/-- the fixed `ε`- and `β`-boxes: `[0, 1/30]`, `[30/31, 1]` (outward) -/
def Ebox : Iz := ⟨0, 614891469123651721⟩
def Bbox : Iz := ⟨17851687813267308015, 18446744073709551616⟩

/-- per-cell checks: lower bounds, positivity of `A`, tail `A·(3 + G/2) ≥ V` -/
def cellPre (N : ℕ) (cl : Cell) : Bool :=
  losOK N cl.A Ebox Bbox 0 cl.los && decide (0 < sumL cl.los) &&
  decide (2 * (N : ℤ) * absL (diffs cl.los) ≤ sumL cl.los * (6 + (cl.G : ℤ)))

/-- centres `g, g+1, …` (`k` of them); `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)`, `(zc, zs) ∋ (cos, sin)(2θ₀)`, `θ₀ = 1/(4N)` -/
def centres (N : ℕ) (cells : List Cell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    (cells.all fun cl => decide (cl.G ≤ g) || centreOK N cl.los (13 + 2 * (g : ℤ)) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => centres N cells zc zs k (g + 1) c' s')

/-- `(cos, sin)(k θ)` from `(cos, sin) θ` -/
def zpow (c s : Iz) : ℕ → Iz × Iz
  | 0 => (Iz.c 1, Iz.pt 0)
  | k + 1 => match zpow c s k with
    | (C, S) => rot C S c s

/-- the whole check of a group of `a`-cells; `(z0c, z0s) ∋ (cos, sin)(1/(4N))`, `GM` = max centres -/
def groupOK (N GM : ℕ) (z0c z0s : Iz) (cells : List Cell) : Bool :=
  (cells.all fun cl => cellPre N cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => centres N cells zc zs GM 0 c s)

/-! ## Soundness of the fixed-point interval arithmetic -/

/-- real value of a fixed-point integer -/
noncomputable def vz (v : ℤ) : ℝ := (v : ℝ) / (D : ℝ)

def Iz.mem (x : ℝ) (I : Iz) : Prop := vz I.lo ≤ x ∧ x ≤ vz I.hi

lemma D_posZ : (0 : ℤ) < D := by norm_num [D]
lemma D_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D_posZ

lemma vz_add (u v : ℤ) : vz (u + v) = vz u + vz v := by unfold vz; push_cast; ring
lemma vz_neg (u : ℤ) : vz (-u) = -vz u := by unfold vz; push_cast; ring
lemma vz_sub (u v : ℤ) : vz (u - v) = vz u - vz v := by unfold vz; push_cast; ring
lemma vz_mul (u v : ℤ) : vz u * vz v = ((u * v : ℤ) : ℝ) / (D : ℝ) ^ 2 := by unfold vz; push_cast; ring
lemma vz_le {u v : ℤ} (h : u ≤ v) : vz u ≤ vz v := by
  unfold vz; exact div_le_div_of_nonneg_right (by exact_mod_cast h) D_pos.le
lemma vz_D : vz D = 1 := by unfold vz; exact div_self (ne_of_gt D_pos)
lemma vz_cD (k : ℤ) : vz (k * D) = k := by unfold vz; push_cast; field_simp [ne_of_gt D_pos]

lemma fd_le (p : ℤ) : vz (fd p) ≤ (p : ℝ) / (D : ℝ) ^ 2 := by
  unfold vz fd
  have h := Int.ediv_mul_le p (ne_of_gt D_posZ)
  have h' : ((p / D : ℤ) : ℝ) * (D : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ D_pos (pow_pos D_pos 2)]
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma le_cd (p : ℤ) : (p : ℝ) / (D : ℝ) ^ 2 ≤ vz (cd p) := by
  unfold vz cd
  have h := Int.ediv_mul_le (-p) (ne_of_gt D_posZ)
  have h' : (((-p) / D : ℤ) : ℝ) * (D : ℝ) ≤ -(p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (pow_pos D_pos 2) D_pos]
  push_cast
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma mem_pt (v : ℤ) : (Iz.pt v).mem (vz v) := ⟨le_rfl, le_rfl⟩
lemma mem_c (k : ℤ) : (Iz.c k).mem (k : ℝ) := by
  unfold Iz.mem Iz.c; simp only [vz_cD]; exact ⟨le_rfl, le_rfl⟩
lemma mem_half : Iz.half.mem (1 / 2) := by
  unfold Iz.mem Iz.half vz; norm_num [D]

lemma mem_add {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  unfold Iz.mem Iz.add at *; simp only [vz_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
lemma mem_neg {x : ℝ} {I : Iz} (hx : I.mem x) : I.neg.mem (-x) := by
  unfold Iz.mem Iz.neg at *; simp only [vz_neg]; constructor <;> linarith [hx.1, hx.2]
lemma mem_sub {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  unfold Iz.mem Iz.sub at *; simp only [vz_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mul_lo_le {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 ha
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h2.trans h1)
  · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 hb
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h2.trans h1)

lemma le_mul_hi {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 hb
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 ha
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma divD2_le {p q : ℤ} (h : p ≤ q) : (p : ℝ) / (D : ℝ) ^ 2 ≤ (q : ℝ) / (D : ℝ) ^ 2 :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma mem_mul {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have lo := mul_lo_le h1 h2 h3 h4
  have hi := le_mul_hi h1 h2 h3 h4
  rw [vz_mul, vz_mul, vz_mul, vz_mul] at lo hi
  unfold Iz.mem Iz.mul
  constructor
  · refine le_trans (fd_le _) (le_trans ?_ lo)
    refine le_min (le_min (divD2_le ?_) (divD2_le ?_)) (le_min (divD2_le ?_) (divD2_le ?_))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · refine le_trans hi (le_trans ?_ (le_cd _))
    refine max_le (max_le (divD2_le ?_) (divD2_le ?_)) (max_le (divD2_le ?_) (divD2_le ?_))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- `vz (p / q) ≤ vz p / vz q`-type bounds: `⌊P/q⌋/D ≤ P/(q D)` and `P/(qD) ≤ ⌈P/q⌉/D` for `q > 0` -/
lemma ediv_le (P q : ℤ) (hq : 0 < q) : vz (P / q) ≤ (P : ℝ) / ((q : ℝ) * D) := by
  unfold vz
  have h := Int.ediv_mul_le P (ne_of_gt hq)
  have h' : ((P / q : ℤ) : ℝ) * (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ D_pos (mul_pos hq' D_pos)]
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

lemma le_cdiv (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (-((-P) / q)) := by
  unfold vz
  have h := Int.ediv_mul_le (-P) (ne_of_gt hq)
  have h' : (((-P) / q : ℤ) : ℝ) * (q : ℝ) ≤ -(P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (mul_pos hq' D_pos) D_pos]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

lemma mem_inv {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.inv = some J) : J.mem x⁻¹ := by
  unfold Iz.inv at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hlo : (0 : ℝ) < vz I.lo := by unfold vz; exact div_pos (by exact_mod_cast hc) D_pos
  have hhiZ : 0 < I.hi := by
    by_contra hh; push_neg at hh
    have : vz I.hi ≤ 0 := by unfold vz; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) D_pos.le
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le hlo h1
  unfold Iz.mem
  constructor
  · refine le_trans (ediv_le _ _ hhiZ) ?_
    have e : (((D * D : ℤ) : ℝ)) / (((I.hi : ℤ) : ℝ) * D) = (vz I.hi)⁻¹ := by
      unfold vz; push_cast; field_simp
    rw [e]
    exact inv_anti₀ hx0 h2
  · refine le_trans ?_ (le_cdiv _ _ hc)
    have e : (((D * D : ℤ) : ℝ)) / (((I.lo : ℤ) : ℝ) * D) = (vz I.lo)⁻¹ := by
      unfold vz; push_cast; field_simp
    rw [e]
    exact inv_anti₀ hlo h1

lemma isqrt_any_lo (n : ℕ) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp
lemma isqrt_any_hi (n : ℕ) : n ≤ sqHi n * sqHi n := by
  unfold sqHi; split_ifs with h1 h2
  · exact h1
  · exact h2
  · nlinarith

lemma mem_sqrt {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.sqrt = some J) : J.mem (Real.sqrt x) := by
  unfold Iz.sqrt at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hDp := D_pos
  have hD : ((D.toNat : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast Int.toNat_of_nonneg D_posZ.le
  have hlo : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
  have hlo0 : (0 : ℝ) ≤ I.lo := by exact_mod_cast hc
  have hx0 : 0 ≤ x := le_trans (div_nonneg hlo0 hDp.le) h1
  have hhi0 : 0 ≤ I.hi := by
    by_contra hh
    push_neg at hh
    have : vz I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hh) hDp
    linarith
  have hhi : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi0
  have h1' : (I.lo : ℝ) ≤ x * D := by
    have := (div_le_iff₀ hDp).1 h1; linarith
  have h2' : x * D ≤ (I.hi : ℝ) := by
    have := (le_div_iff₀ hDp).1 h2; linarith
  unfold Iz.mem vz
  push_cast
  constructor
  · set r := sqLo (I.lo.toNat * D.toNat)
    have hs : ((r * r : ℕ) : ℝ) ≤ ((I.lo.toNat * D.toNat : ℕ) : ℝ) := by exact_mod_cast isqrt_any_lo _
    push_cast at hs
    rw [hlo, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hDp.le
    rw [Real.le_sqrt hr0 hx0, div_pow, div_le_iff₀ (pow_pos hDp 2)]
    nlinarith
  · set r := sqHi (I.hi.toNat * D.toNat)
    have hs : ((I.hi.toNat * D.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast isqrt_any_hi _
    push_cast at hs
    rw [hhi, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hDp.le
    rw [Real.sqrt_le_left hr0, div_pow, le_div_iff₀ (pow_pos hDp 2)]
    nlinarith

/-! ## The profile, its closed-form derivatives, and the IBP identity -/

noncomputable def Rr (a t : ℝ) : ℝ := Real.sqrt (a * a + t * t)
noncomputable def cc (a : ℝ) : ℝ := Real.sqrt (1 + a * a)
noncomputable def iR (a t : ℝ) : ℝ := (Rr a t)⁻¹

lemma Rr_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rr a t :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos ha ha, mul_self_nonneg t])
lemma Rr_sq (a t : ℝ) : Rr a t * Rr a t = a * a + t * t :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t))
lemma iR_mul {a : ℝ} (ha : 0 < a) (t : ℝ) : Rr a t * iR a t = 1 := mul_inv_cancel₀ (Rr_pos ha t).ne'

noncomputable def nnf (a t : ℝ) : ℝ := cc a - Rr a t
noncomputable def n1f (a t : ℝ) : ℝ := -(t * iR a t)
noncomputable def n2f (a t : ℝ) : ℝ := -((a * a * (iR a t * iR a t)) * iR a t)
noncomputable def qf (a e t : ℝ) : ℝ := 1 + (e * (a * a) * (iR a t * iR a t)) * (1 / 2)
noncomputable def q1f (a e t : ℝ) : ℝ := -((e * (a * a) * t) * ((iR a t * iR a t) * (iR a t * iR a t)))
noncomputable def q2f (a e t : ℝ) : ℝ := -(e * (a * a) * ((iR a t * iR a t) * (iR a t * iR a t))) +
    (4 * (e * (a * a)) * (t * t)) * (((iR a t * iR a t) * (iR a t * iR a t)) * (iR a t * iR a t))
noncomputable def ggf (a e t : ℝ) : ℝ := nnf a t * qf a e t
noncomputable def g1f (a e t : ℝ) : ℝ := n1f a t * qf a e t + nnf a t * q1f a e t
noncomputable def g2f (a e t : ℝ) : ℝ := (n2f a t * qf a e t + 2 * (n1f a t * q1f a e t)) + nnf a t * q2f a e t
noncomputable def FFf (a e b t : ℝ) : ℝ := (1 - b * t) * (ggf a e t * ggf a e t)
noncomputable def F1f (a e b t : ℝ) : ℝ := -b * (ggf a e t * ggf a e t) + (1 - b * t) * (2 * (ggf a e t * g1f a e t))
noncomputable def F2f (a e b t : ℝ) : ℝ :=
  (1 - b * t) * (2 * (g1f a e t * g1f a e t) + 2 * (ggf a e t * g2f a e t)) - 4 * (b * (ggf a e t * g1f a e t))

section deriv
variable {a : ℝ} (ha : 0 < a) (e b : ℝ)
include ha

lemma hd_Rr (t : ℝ) : HasDerivAt (fun t => Rr a t) (t * iR a t) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * a + t * t) (1 * t + t * 1) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_add (a * a)
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have h2 := h1.sqrt hu.ne'
  have hs : Real.sqrt (a * a + t * t) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  refine h2.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold iR Rr
  field_simp
  ring

lemma hd_iR (t : ℝ) : HasDerivAt (fun t => iR a t) (-(t * iR a t) * (iR a t * iR a t)) t := by
  have := (hd_Rr ha t).inv (Rr_pos ha t).ne'
  refine this.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold iR
  ring

lemma hd_nn (t : ℝ) : HasDerivAt (fun t => nnf a t) (n1f a t) t := by
  have := (hd_Rr ha t).const_sub (cc a)
  refine this.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold n1f
  ring

lemma hd_n1 (t : ℝ) : HasDerivAt (fun t => n1f a t) (n2f a t) t := by
  have h := ((hasDerivAt_id' t).mul (hd_iR ha t)).neg
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold n2f
  have hm := iR_mul ha t
  have hs := Rr_sq a t
  linear_combination (iR a t * (1 + Rr a t * iR a t)) * hm - (iR a t) ^ 3 * hs

lemma hd_q (t : ℝ) : HasDerivAt (fun t => qf a e t) (q1f a e t) t := by
  have hu := hd_iR ha t
  have h := (((hu.mul hu).const_mul (e * (a * a))).mul_const (1 / 2)).const_add 1
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold q1f
  ring

lemma hd_q1 (t : ℝ) : HasDerivAt (fun t => q1f a e t) (q2f a e t) t := by
  have hu := hd_iR ha t
  have h := (((hasDerivAt_id' t).const_mul (e * (a * a))).mul ((hu.mul hu).mul (hu.mul hu))).neg
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold q2f
  ring

lemma hd_g (t : ℝ) : HasDerivAt (fun t => ggf a e t) (g1f a e t) t :=
  (hd_nn ha t).mul (hd_q ha e t)

lemma hd_g1 (t : ℝ) : HasDerivAt (fun t => g1f a e t) (g2f a e t) t := by
  have h := ((hd_n1 ha t).mul (hd_q ha e t)).add ((hd_nn ha t).mul (hd_q1 ha e t))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold g2f
  ring

lemma hd_F (t : ℝ) : HasDerivAt (fun t => FFf a e b t) (F1f a e b t) t := by
  have hb : HasDerivAt (fun t : ℝ => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id' t).const_mul b).const_sub 1
  have h := hb.mul ((hd_g ha e t).mul (hd_g ha e t))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold F1f
  ring

lemma hd_F1 (t : ℝ) : HasDerivAt (fun t => F1f a e b t) (F2f a e b t) t := by
  have hb : HasDerivAt (fun t : ℝ => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id' t).const_mul b).const_sub 1
  have hgg := (hd_g ha e t).mul (hd_g ha e t)
  have hgg1 := (hd_g ha e t).mul (hd_g1 ha e t)
  have h := (hgg.const_mul (-b)).add (hb.mul (hgg1.const_mul 2))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold F2f
  ring

lemma cont_iR : Continuous (fun t => iR a t) := by
  have hR : Continuous (fun t => Rr a t) := by unfold Rr; fun_prop
  exact hR.inv₀ (fun t => (Rr_pos ha t).ne')

lemma cont_Rr : Continuous (fun t => Rr a t) := by unfold Rr; fun_prop

lemma cont_F2 : Continuous (fun t => F2f a e b t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold F2f g1f g2f ggf nnf n1f n2f qf q1f q2f
  fun_prop

end deriv

lemma Rr_one (a : ℝ) : Rr a 1 = cc a := by
  unfold Rr cc; congr 1; ring

lemma FF_one (a e b : ℝ) : FFf a e b 1 = 0 := by
  simp [FFf, ggf, nnf, Rr_one]
lemma F1_one (a e b : ℝ) : F1f a e b 1 = 0 := by
  simp [F1f, ggf, nnf, Rr_one]

/-- two integrations by parts as one FTC (wDG `ibp_cos2`, r10/lean/LargeFull.lean) -/
lemma ibp_cos2 (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hc2 : Continuous f2) (h1 : f 1 = 0) (h1' : f1 1 = 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t) = -(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hi1 : IntervalIntegrable (fun t => f t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hcf.mul hcc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => f2 t * Real.cos (ξ * t) / ξ ^ 2) MeasureTheory.volume 0 1 :=
    ((hc2.mul hcc).div_const _).intervalIntegrable 0 1
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => f t * Real.sin (ξ * t) / ξ + f1 t * Real.cos (ξ * t) / ξ ^ 2)
      (f t * Real.cos (ξ * t) + f2 t * Real.cos (ξ * t) / ξ ^ 2) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).fun_mul hs).div_const ξ).fun_add (((hf1 t).fun_mul hc).div_const (ξ ^ 2))
    refine h.congr_deriv ?_
    field_simp <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hFTC
  simp only [h1, h1', zero_mul, zero_div, add_zero, zero_add, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_one, zero_sub] at hFTC
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have e1 : ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t)
      = (-(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t)) / ξ ^ 2 := by
    rw [sub_div, neg_div]
    linarith [hFTC]
  rw [e1, mul_div_assoc', mul_div_cancel_left₀ _ hξ2]

/-- `ξ² ∫₀¹ F cos ξt = ∫₀¹ F'' (1 − cos ξt)` for the profile -/
lemma ibp_main {a : ℝ} (ha : 0 < a) (e b : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, FFf a e b t * Real.cos (ξ * t)
      = ∫ t in (0:ℝ)..1, F2f a e b t * (1 - Real.cos (ξ * t)) := by
  rw [ibp_cos2 (fun t => FFf a e b t) (fun t => F1f a e b t) (fun t => F2f a e b t) hξ
    (hd_F ha e b) (hd_F1 ha e b) (cont_F2 ha e b) (FF_one a e b) (F1_one a e b)]
  have hc2 := cont_F2 ha e b
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hftc : ∫ t in (0:ℝ)..1, F2f a e b t = F1f a e b 1 - F1f a e b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_F1 ha e b t) (hc2.intervalIntegrable 0 1)
  have hi1 : IntervalIntegrable (fun t => F2f a e b t) MeasureTheory.volume 0 1 := hc2.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => F2f a e b t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hc2.mul hcc).intervalIntegrable 0 1
  have e2 : ∫ t in (0:ℝ)..1, F2f a e b t * (1 - Real.cos (ξ * t))
      = (∫ t in (0:ℝ)..1, F2f a e b t) - ∫ t in (0:ℝ)..1, F2f a e b t * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; funext t; ring
  rw [e2, hftc, F1_one]
  ring

/-! ## Second-order Taylor bound and the pointwise cosine step (copied verbatim from wDG r10/lean/Chord.lean, WDG234L5, compiled there) -/

lemma hd_tsq' (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

/-- one side, `d ≥ 0`: `f'' ≥ −M` ⇒ `f d − f 0 − d f'(0) ≥ −M d²/2` -/
lemma taylor2_lower {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, -M ≤ f'' x) {d : ℝ} (hd : 0 ≤ d) :
    -(M * d ^ 2 / 2) ≤ f d - f 0 - d * f' 0 := by
  have hp1 : ∀ y, HasDerivAt (fun y => f' y - f' 0 + M * y) (f'' y + M) y := by
    intro y
    refine (((hf' y).sub_const (f' 0)).fun_add ((hasDerivAt_id y).const_mul M)).congr_deriv ?_
    simp
  have hp0 : ∀ y, HasDerivAt (fun y => f y - f 0 - y * f' 0 + M / 2 * y ^ 2) (f' y - f' 0 + M * y) y := by
    intro y
    refine ((((hf y).sub_const (f 0)).fun_sub ((hasDerivAt_id y).mul_const (f' 0))).fun_add
      ((hd_tsq' y).const_mul (M / 2))).congr_deriv ?_
    ring
  have h1 : MonotoneOn (fun y => f' y - f' 0 + M * y) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun y => f'' y + M)
    · exact (continuous_iff_continuousAt.2 fun y => (hp1 y).continuousAt).continuousOn
    · intro y _; exact (hp1 y).hasDerivWithinAt
    · intro y _; have := hM y; show 0 ≤ f'' y + M; linarith
  have h2 : MonotoneOn (fun y => f y - f 0 - y * f' 0 + M / 2 * y ^ 2) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun y => f' y - f' 0 + M * y)
    · exact (continuous_iff_continuousAt.2 fun y => (hp0 y).continuousAt).continuousOn
    · intro y _; exact (hp0 y).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : (0:ℝ) < y := hy
      have h := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy'.le) hy'.le
      simp only [sub_self, mul_zero, add_zero] at h
      exact h
  have h := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd) hd
  simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  linarith

/-- SECOND-ORDER TAYLOR BOUND: `|f''| ≤ M` everywhere ⇒ `|f d − f 0 − d f'(0)| ≤ M d²/2` (every real `d`) -/
lemma taylor2_abs {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, |f'' x| ≤ M) (d : ℝ) :
    |f d - f 0 - d * f' 0| ≤ M * d ^ 2 / 2 := by
  have hlo : ∀ x, -M ≤ f'' x := fun x => by linarith [neg_abs_le (f'' x), hM x]
  have hup : ∀ x, -M ≤ -f'' x := fun x => by linarith [le_abs_self (f'' x), hM x]
  have hnf : ∀ x, HasDerivAt (fun x => -f x) (-f' x) x := fun x => (hf x).neg
  have hnf' : ∀ x, HasDerivAt (fun x => -f' x) (-f'' x) x := fun x => (hf' x).neg
  -- reflected function g(y) = f(−y)
  have hg : ∀ x, HasDerivAt (fun y => f (-y)) (-f' (-x)) x := by
    intro x
    have := (hf (-x)).comp x (hasDerivAt_neg x)
    refine this.congr_deriv ?_
    ring
  have hg' : ∀ x, HasDerivAt (fun y => -f' (-y)) (f'' (-x)) x := by
    intro x
    have := ((hf' (-x)).comp x (hasDerivAt_neg x)).neg
    refine this.congr_deriv ?_
    ring
  rw [abs_le]
  rcases le_total 0 d with hd | hd
  · have a1 := taylor2_lower hf hf' hlo hd
    have a2 := taylor2_lower hnf hnf' hup hd
    constructor <;> linarith
  · have hd' : 0 ≤ -d := by linarith
    have a1 := taylor2_lower hg hg' (fun x => hlo (-x)) hd'
    have hgn : ∀ x, HasDerivAt (fun y => -f (-y)) (f' (-x)) x := by
      intro x; refine ((hg x).neg).congr_deriv ?_; ring
    have hgn' : ∀ x, HasDerivAt (fun y => f' (-y)) (-f'' (-x)) x := by
      intro x; refine ((hf' (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_; ring
    have a2 := taylor2_lower hgn hgn' (fun x => hup (-x)) hd'
    simp only [neg_neg, neg_zero] at a1 a2
    constructor <;> nlinarith [a1, a2]

/-- (L7) pointwise cosine step: `|cos((x+d)t) − cos(xt) + d t sin(xt)| ≤ d² t²/2` -/
lemma cos_step (x d t : ℝ) :
    |Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t)| ≤ t ^ 2 * d ^ 2 / 2 := by
  have hf : ∀ y, HasDerivAt (fun y => Real.cos ((x + y) * t)) (-(t * Real.sin ((x + y) * t))) y := by
    intro y
    have := (((hasDerivAt_id y).const_add x).mul_const t).cos
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hf' : ∀ y, HasDerivAt (fun y => -(t * Real.sin ((x + y) * t))) (-(t ^ 2 * Real.cos ((x + y) * t))) y := by
    intro y
    have := ((((hasDerivAt_id y).const_add x).mul_const t).sin.const_mul t).neg
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hM : ∀ y, |-(t ^ 2 * Real.cos ((x + y) * t))| ≤ t ^ 2 := by
    intro y
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_cos_le_one _)
  have h := taylor2_abs hf hf' hM d
  simp only [add_zero] at h
  have e : Real.cos ((x + d) * t) - Real.cos (x * t) - d * -(t * Real.sin (x * t))
      = Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t) := by ring
  rw [e] at h
  exact h

/-! ## Soundness of the `F''` enclosure and of the piecewise lower bounds -/

lemma nn_eq {a : ℝ} (ha : 0 < a) (t : ℝ) : (1 - t * t) * (cc a + Rr a t)⁻¹ = nnf a t := by
  have hc : 0 < cc a := Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg a])
  have hR := Rr_pos ha t
  have hcs : cc a * cc a = 1 + a * a := Real.mul_self_sqrt (by nlinarith [mul_self_nonneg a])
  have hRs := Rr_sq a t
  have hne : cc a + Rr a t ≠ 0 := (add_pos hc hR).ne'
  unfold nnf
  rw [← div_eq_mul_inv, div_eq_iff hne]
  linear_combination (-1 : ℝ) * hcs + hRs

lemma mem_one : (Iz.c 1).mem 1 := by simpa using mem_c 1
lemma mem_two : (Iz.c 2).mem 2 := by simpa using mem_c 2
lemma mem_four : (Iz.c 4).mem 4 := by simpa using mem_c 4

theorem F2iv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : F2iv T A E B = some J) :
    J.mem (F2f a e b t) := by
  unfold F2iv at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨R, hR, c, hc, icR, hicR, iRv, hiR, rfl⟩ := h
  have ma2 := mem_mul ha ha
  have mt2 := mem_mul ht ht
  have mR : R.mem (Rr a t) := mem_sqrt (mem_add ma2 mt2) hR
  have mc : c.mem (cc a) := mem_sqrt (mem_add mem_one ma2) hc
  have micR : icR.mem (cc a + Rr a t)⁻¹ := mem_inv (mem_add mc mR) hicR
  have mn : (((Iz.c 1).sub (T.mul T)).mul icR).mem (nnf a t) := by
    rw [← nn_eq ha0 t]; exact mem_mul (mem_sub mem_one mt2) micR
  have miR : iRv.mem (iR a t) := mem_inv mR hiR
  have miR2 := mem_mul miR miR
  have miR4 := mem_mul miR2 miR2
  have mn1 : ((T.mul iRv).neg).mem (n1f a t) := mem_neg (mem_mul ht miR)
  have mn2 : ((((A.mul A).mul (iRv.mul iRv)).mul iRv).neg).mem (n2f a t) :=
    mem_neg (mem_mul (mem_mul ma2 miR2) miR)
  have mea := mem_mul he ma2
  have mq : ((Iz.c 1).add (((E.mul (A.mul A)).mul (iRv.mul iRv)).mul Iz.half)).mem (qf a e t) :=
    mem_add mem_one (mem_mul (mem_mul mea miR2) mem_half)
  have mq1 : ((((E.mul (A.mul A)).mul T).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).mem (q1f a e t) :=
    mem_neg (mem_mul (mem_mul mea ht) miR4)
  have mq2 : ((((E.mul (A.mul A)).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).add
      ((((Iz.c 4).mul (E.mul (A.mul A))).mul (T.mul T)).mul
        (((iRv.mul iRv).mul (iRv.mul iRv)).mul (iRv.mul iRv)))).mem (q2f a e t) :=
    mem_add (mem_neg (mem_mul mea miR4)) (mem_mul (mem_mul (mem_mul mem_four mea) mt2) (mem_mul miR4 miR2))
  have mg := mem_mul mn mq
  have mg1 := mem_add (mem_mul mn1 mq) (mem_mul mn mq1)
  have mg2 := mem_add (mem_add (mem_mul mn2 mq) (mem_mul mem_two (mem_mul mn1 mq1))) (mem_mul mn mq2)
  have mbt := mem_sub mem_one (mem_mul hb ht)
  exact mem_sub (mem_mul mbt (mem_add (mem_mul mem_two (mem_mul mg1 mg1)) (mem_mul mem_two (mem_mul mg mg2))))
    (mem_mul mem_four (mem_mul hb (mem_mul mg mg1)))

/-- the lower bounds `los` (from index `i`) hold piecewise for `f` -/
def losBound (f : ℝ → ℝ) (N : ℕ) : ℕ → List ℤ → Prop
  | _, [] => True
  | i, l :: ls => (∀ t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N), vz l ≤ f t) ∧ losBound f N (i + 1) ls

lemma D64 : (D / 64 : ℤ) * 64 = D := by norm_num [D]

lemma vz_piece (i : ℕ) : vz ((i : ℤ) * (D / 64)) = (i : ℝ) / 64 := by
  unfold vz
  have h : ((D / 64 : ℤ) : ℝ) = (D : ℝ) / 64 := by
    have := D64
    have h' : ((D / 64 : ℤ) : ℝ) * 64 = (D : ℝ) := by exact_mod_cast this
    linarith
  push_cast
  rw [h]
  have := ne_of_gt D_pos
  field_simp

lemma mem_tpiece {i : ℕ} {t : ℝ} (ht : t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64)) : (tpiece 64 i).mem t := by
  unfold Iz.mem tpiece
  have h1 := vz_piece i
  have h2 := vz_piece (i + 1)
  push_cast at h2
  simp only [Nat.cast_ofNat] at h1 h2 ⊢
  constructor
  · rw [h1]; exact ht.1
  · rw [h2]; exact ht.2

theorem losOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), losOK 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (F2f a e b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [losOK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [losOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

/-! ## Trigonometric enclosures: rotations -/

lemma mem_zero : (Iz.pt 0).mem 0 := by simpa [vz] using mem_pt 0

lemma rot_sound {C S c s : Iz} {α β : ℝ} (hC : C.mem (Real.cos α)) (hS : S.mem (Real.sin α))
    (hc : c.mem (Real.cos β)) (hs : s.mem (Real.sin β)) :
    (rot C S c s).1.mem (Real.cos (α + β)) ∧ (rot C S c s).2.mem (Real.sin (α + β)) := by
  rw [Real.cos_add, Real.sin_add]
  exact ⟨mem_sub (mem_mul hC hc) (mem_mul hS hs), mem_add (mem_mul hS hc) (mem_mul hC hs)⟩

lemma zpow_sound {c s : Iz} {θ : ℝ} (hc : c.mem (Real.cos θ)) (hs : s.mem (Real.sin θ)) :
    ∀ k : ℕ, (zpow c s k).1.mem (Real.cos (k * θ)) ∧ (zpow c s k).2.mem (Real.sin (k * θ))
  | 0 => by
    simp only [zpow, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
    exact ⟨mem_one, mem_zero⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := zpow_sound hc hs k
    rcases hz : zpow c s k with ⟨C, S⟩
    rw [hz] at h1 h2
    have h := rot_sound h1 h2 hc hs
    have e : (k : ℝ) * θ + θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [e] at h
    simp only [zpow, hz]
    exact h

/-- the row entries enclose `(cos, sin)(x j/N)` from index `j` on -/
def rowGood (x : ℝ) (N : ℕ) : ℕ → List (Iz × Iz) → Prop
  | _, [] => True
  | j, r :: rs => r.1.mem (Real.cos (x * ((j : ℝ) / N))) ∧ r.2.mem (Real.sin (x * ((j : ℝ) / N))) ∧
      rowGood x N (j + 1) rs

lemma rowAux_sound {c s : Iz} {x : ℝ} {N : ℕ} (hc : c.mem (Real.cos (x / N))) (hs : s.mem (Real.sin (x / N))) :
    ∀ (k j : ℕ) (C S : Iz), C.mem (Real.cos (x * ((j : ℝ) / N))) → S.mem (Real.sin (x * ((j : ℝ) / N))) →
      rowGood x N (j + 1) (rowAux c s k C S) ∧ (rowAux c s k C S).length = k
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | k + 1, j, C, S, hC, hS => by
    have h := rot_sound hC hS hc hs
    have e : x * ((j : ℝ) / N) + x / N = x * (((j + 1 : ℕ) : ℝ) / N) := by push_cast; ring
    rw [e] at h
    rcases hr : rot C S c s with ⟨C', S'⟩
    rw [hr] at h
    obtain ⟨ih1, ih2⟩ := rowAux_sound hc hs k (j + 1) C' S' h.1 h.2
    simp only [rowAux, hr]
    exact ⟨⟨h.1, h.2, ih1⟩, by simp [ih2]⟩

/-! ## Exact accumulations and the Abel identity -/

/-- `Σ_j d_j s(j)` (raw integers) over a list starting at index `j` -/
noncomputable def sumZ (s : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | j, d :: ds => (d : ℝ) * s j + sumZ s (j + 1) ds

lemma mem_smul {k : ℤ} {I : Iz} {y : ℝ} (h : I.mem y) : (smul k I).mem ((k : ℝ) * y) := by
  obtain ⟨h1, h2⟩ := h
  unfold smul Iz.mem vz at *
  split_ifs with hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hk'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hk'
  · have hk' : (k : ℝ) ≤ 0 := by push_neg at hk; exact_mod_cast hk.le
    push_cast
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left h2 hk'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left h1 hk'

lemma accT_sound {x : ℝ} {N : ℕ} : ∀ (ds : List ℤ) (j : ℕ) (row : List (Iz × Iz)), rowGood x N j row →
    ds.length ≤ row.length →
    (accT j ds row).1.mem (sumZ (fun k => Real.sin (x * ((k : ℝ) / N))) j ds) ∧
    (accT j ds row).2.mem (sumZ (fun k => (k : ℝ) * Real.cos (x * ((k : ℝ) / N))) j ds)
  | [], j, row, _, _ => by
    cases row <;> exact ⟨mem_zero, mem_zero⟩
  | d :: ds, j, [], _, h => by simp at h
  | d :: ds, j, r :: rs, hg, h => by
    obtain ⟨hr1, hr2, hg'⟩ := hg
    have ih := accT_sound ds (j + 1) rs hg' (by simp at h; omega)
    rcases hacc : accT (j + 1) ds rs with ⟨T1, T2⟩
    rw [hacc] at ih
    simp only [accT, hacc]
    refine ⟨mem_add (mem_smul hr2) ih.1, ?_⟩
    have := mem_add (mem_smul (k := (j : ℤ) * d) hr1) ih.2
    simp only [sumZ]
    convert this using 2
    push_cast
    ring

/-- `Σ_i vz(l_i) (s(i+1) − s(i))` -/
noncomputable def sumW (s : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (s (i + 1) - s i) + sumW s (i + 1) ls

lemma abel (s : ℕ → ℝ) : ∀ (rest : List ℤ) (l : ℤ) (i : ℕ),
    sumW s i (l :: rest) = sumZ s (i + 1) (diffs (l :: rest)) / D - vz l * s i
  | [], l, i => by simp only [sumW, diffs, sumZ, vz]; ring
  | l' :: rest, l, i => by
    have ih := abel s rest l' (i + 1)
    simp only [sumW] at ih ⊢
    rw [ih]
    simp only [diffs, sumZ, vz]
    push_cast
    ring

lemma abel0 (s : ℕ → ℝ) (hs : s 0 = 0) (ls : List ℤ) : sumW s 0 ls = sumZ s 1 (diffs ls) / D := by
  cases ls with
  | nil => simp [sumW, diffs, sumZ]
  | cons l rest => rw [abel s rest l 0, hs]; ring

lemma sumZ_abs (s : ℕ → ℝ) (hs : ∀ k, |s k| ≤ 1) : ∀ (ds : List ℤ) (j : ℕ), |sumZ s j ds| ≤ (absL ds : ℝ)
  | [], j => by simp [sumZ, absL]
  | d :: ds, j => by
    simp only [sumZ, absL]
    push_cast
    have ih := sumZ_abs s hs ds (j + 1)
    have h1 : |(d : ℝ) * s j| ≤ |(d : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs j)
    calc |(d : ℝ) * s j + sumZ s (j + 1) ds| ≤ |(d : ℝ) * s j| + |sumZ s (j + 1) ds| := abs_add_le _ _
      _ ≤ |(d : ℝ)| + (absL ds : ℝ) := add_le_add h1 ih

lemma sumZ_const_mul (c : ℝ) (f : ℕ → ℝ) : ∀ (ds : List ℤ) (j : ℕ),
    sumZ (fun k => c * f k) j ds = c * sumZ f j ds
  | [], j => by simp [sumZ]
  | d :: ds, j => by simp only [sumZ]; rw [sumZ_const_mul c f ds (j + 1)]; ring

/-! ## The quadrature lower bound and the second-order ξ-step -/

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} (1 − cos ξt)` -/
noncomputable def wsum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))) + wsum ξ N (i + 1) ls

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} t sin ξt` -/
noncomputable def usum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * Real.sin (ξ * t)) + usum ξ N (i + 1) ls

/-- `Σ_i |vz(l_i)| (t_{i+1}³ − t_i³)/3` -/
noncomputable def lsum (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => |vz l| * (((((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3) / 3) + lsum N (i + 1) ls

lemma w_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, (1 - Real.cos (x * t)) = (t1 - t0) - (Real.sin (x * t1) - Real.sin (x * t0)) / x := by
  have hd : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt (fun t => t - Real.sin (x * t) / x) (1 - Real.cos (x * t)) t := by
    intro t _
    have h := ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).const_mul x).sin).div_const x))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma u_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, t * Real.sin (x * t) =
      -(t1 * Real.cos (x * t1) - t0 * Real.cos (x * t0)) / x + (Real.sin (x * t1) - Real.sin (x * t0)) / x ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt (fun t => -(t * Real.cos (x * t)) / x + Real.sin (x * t) / x ^ 2)
      (t * Real.sin (x * t)) t := by
    intro t _
    have hc := ((hasDerivAt_id' t).const_mul x).cos
    have hs := ((hasDerivAt_id' t).const_mul x).sin
    have h := (((hasDerivAt_id' t).fun_mul hc).neg.div_const x).fun_add (hs.div_const (x ^ 2))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma piece_step (x d t0 t1 : ℝ) (h01 : t0 ≤ t1) :
    |(∫ t in t0..t1, (1 - Real.cos ((x + d) * t))) - ((∫ t in t0..t1, (1 - Real.cos (x * t))) +
        d * ∫ t in t0..t1, t * Real.sin (x * t))| ≤ d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
  have c1 : Continuous (fun t : ℝ => 1 - Real.cos ((x + d) * t)) := by fun_prop
  have c2 : Continuous (fun t : ℝ => 1 - Real.cos (x * t)) := by fun_prop
  have c3 : Continuous (fun t : ℝ => t * Real.sin (x * t)) := by fun_prop
  have i1 : IntervalIntegrable (fun t : ℝ => 1 - Real.cos ((x + d) * t)) MeasureTheory.volume t0 t1 :=
    c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => 1 - Real.cos (x * t)) MeasureTheory.volume t0 t1 := c2.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => d * (t * Real.sin (x * t))) MeasureTheory.volume t0 t1 :=
    (c3.const_mul d).intervalIntegrable _ _
  have i23 : IntervalIntegrable (fun t : ℝ => (1 - Real.cos (x * t)) + d * (t * Real.sin (x * t)))
      MeasureTheory.volume t0 t1 := ((c2.add (c3.const_mul d))).intervalIntegrable _ _
  have hf : (fun t : ℝ => -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))) =
      (fun t : ℝ => (1 - Real.cos ((x + d) * t)) - ((1 - Real.cos (x * t)) + d * (t * Real.sin (x * t)))) := by
    funext t; ring
  have hsub := intervalIntegral.integral_sub i1 i23
  have hadd := intervalIntegral.integral_add i2 i3
  have hcm : ∫ t in t0..t1, d * (t * Real.sin (x * t)) = d * ∫ t in t0..t1, t * Real.sin (x * t) :=
    intervalIntegral.integral_const_mul _ _
  have e : (∫ t in t0..t1, (1 - Real.cos ((x + d) * t))) - ((∫ t in t0..t1, (1 - Real.cos (x * t))) +
        d * ∫ t in t0..t1, t * Real.sin (x * t)) =
      ∫ t in t0..t1, -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t)) := by
    rw [hf, hsub, hadd, hcm]
  rw [e]
  have hcs : Continuous (fun t : ℝ => -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))) := by
    fun_prop
  calc |∫ t in t0..t1, -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))|
      ≤ ∫ t in t0..t1, |-(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))| :=
        intervalIntegral.abs_integral_le_integral_abs h01
    _ ≤ ∫ t in t0..t1, d ^ 2 / 2 * t ^ 2 := by
        apply intervalIntegral.integral_mono_on h01 (hcs.abs.intervalIntegrable t0 t1) (by
          apply Continuous.intervalIntegrable; fun_prop)
        intro t _
        rw [abs_neg]
        exact le_of_le_of_eq (cos_step x d t) (by ring)
    _ = d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        ring

lemma wsum_step (x d : ℝ) (N : ℕ) (hN : 0 < N) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x N i ls + d * usum x N i ls - d ^ 2 / 2 * lsum N i ls ≤ wsum (x + d) N i ls
  | [], i => by simp [wsum, usum, lsum]
  | l :: ls, i => by
    have ih := wsum_step x d N hN ls (i + 1)
    simp only [wsum, usum, lsum]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h01 : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := div_le_div_of_nonneg_right (by linarith) hN'.le
    have hp := piece_step x d ((i : ℝ) / N) (((i : ℝ) + 1) / N) h01
    set W1 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos ((x + d) * t))
    set W0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (x * t))
    set U0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * Real.sin (x * t)
    set E0 := (((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3
    have key : vz l * (W0 + d * U0) - |vz l| * (d ^ 2 / 2 * (E0 / 3)) ≤ vz l * W1 := by
      have h1 : |vz l * (W1 - (W0 + d * U0))| ≤ |vz l| * (d ^ 2 / 2 * (E0 / 3)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have h2 := neg_abs_le (vz l * (W1 - (W0 + d * U0)))
      nlinarith [h1, h2]
    nlinarith [key, ih]

/-- QUADRATURE: piecewise lower bounds give a lower bound of `∫ f (1 − cos ξt)` -/
lemma quad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) : ∀ (ls : List ℤ) (i : ℕ), i + ls.length = 64 →
    losBound f 64 i ls → wsum ξ 64 i ls ≤ ∫ t in ((i : ℝ) / 64)..1, f t * (1 - Real.cos (ξ * t))
  | [], i, hl, _ => by
    simp only [List.length_nil, add_zero] at hl
    subst hl
    simp [wsum]
  | l :: ls, i, hl, hb => by
    obtain ⟨hb1, hb2⟩ := hb
    simp only [List.length_cons] at hl
    have ih := quad f hf ξ ls (i + 1) (by omega) hb2
    simp only [wsum]
    have hc : Continuous (fun t => f t * (1 - Real.cos (ξ * t))) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((i : ℝ) + 1) / 64))
      (hc.intervalIntegrable _ _)]
    have e : ((i + 1 : ℕ) : ℝ) / 64 = ((i : ℝ) + 1) / 64 := by push_cast; ring
    rw [e] at ih
    have h01 : (i : ℝ) / 64 ≤ ((i : ℝ) + 1) / 64 := by linarith
    have hp : vz l * (∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))) ≤
        ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), f t * (1 - Real.cos (ξ * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      have h1 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
      have h2 := hb1 t (by simpa using ht)
      exact mul_le_mul_of_nonneg_right h2 h1
    linarith

/-! ## Closed forms of the sums in terms of the kernel accumulations -/

lemma wsum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x 64 i ls = vz (sumL ls) / 64 - sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x
  | [], i => by simp [wsum, sumL, sumW, vz]
  | l :: ls, i => by
    simp only [wsum, sumL, sumW]
    rw [wsum_closed x hx ls (i + 1), w_closed x _ _ hx, vz_add]
    push_cast
    field_simp
    ring

lemma usum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    usum x 64 i ls = -(sumW (fun k => (k : ℝ) / 64 * Real.cos (x * ((k : ℝ) / 64))) i ls) / x +
      sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x ^ 2
  | [], i => by simp [usum, sumW]
  | l :: ls, i => by
    simp only [usum, sumW]
    rw [usum_closed x hx ls (i + 1), u_closed x _ _ hx]
    push_cast
    field_simp
    ring

lemma lsum_closed : ∀ (ls : List ℤ) (i : ℕ), lsum 64 i ls = (s3L i ls : ℝ) / (3 * 64 ^ 3 * D)
  | [], i => by simp [lsum, s3L]
  | l :: ls, i => by
    simp only [lsum, s3L]
    rw [lsum_closed ls (i + 1)]
    unfold vz
    push_cast
    rw [abs_div, abs_of_pos D_pos]
    field_simp
    try ring

/-! ## Per-centre soundness -/

lemma diffs_length : ∀ ls : List ℤ, (diffs ls).length = ls.length
  | [] => rfl
  | [_] => rfl
  | l :: l' :: ls => by simp only [diffs, List.length_cons, diffs_length (l' :: ls)]

lemma abs_le_absUp {y : ℝ} {I : Iz} (h : I.mem y) : |y| ≤ vz I.absUp := by
  obtain ⟨h1, h2⟩ := h
  unfold Iz.absUp
  rw [abs_le]
  constructor
  · have : vz (-I.lo) ≤ vz (max I.hi (-I.lo)) := vz_le (le_max_right _ _)
    rw [vz_neg] at this; linarith
  · exact le_trans h2 (vz_le (le_max_left _ _))

/-- the kernel check at one centre `x = k/4` gives `W − B/4 − L/32 > 0` with `|U| ≤ B` -/
lemma centre_sound (los : List ℤ) (k : ℕ) (hk : 0 < k) (row : List (Iz × Iz))
    (hrow : rowGood ((k : ℝ) / 4) 64 1 row) (hlen : (diffs los).length ≤ row.length)
    (h : centreOK 64 los (k : ℤ) row = true) :
    ∃ B : ℝ, |usum ((k : ℝ) / 4) 64 0 los| ≤ B ∧
      0 < wsum ((k : ℝ) / 4) 64 0 los - B / 4 - lsum 64 0 los / 32 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < (k : ℝ) / 4 := div_pos hkr (by norm_num)
  obtain ⟨hT1, hT2⟩ := accT_sound (x := (k : ℝ) / 4) (N := 64) (diffs los) 1 row hrow hlen
  unfold centreOK at h
  rcases hp : accT 1 (diffs los) row with ⟨T1, T2⟩
  rw [hp] at hT1 hT2 h
  simp only [decide_eq_true_eq] at h
  obtain ⟨P, hP⟩ : ∃ P, P = sumZ (fun j : ℕ => Real.sin ((k : ℝ) / 4 * ((j : ℝ) / ((64 : ℕ) : ℝ)))) 1 (diffs los) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = sumZ (fun j : ℕ => (j : ℝ) * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / ((64 : ℕ) : ℝ)))) 1
      (diffs los) := ⟨_, rfl⟩
  rw [← hP] at hT1
  rw [← hQ] at hT2
  have hT1' : T1.mem P := hT1
  have hT2' : T2.mem Q := hT2
  have hPhi : P ≤ vz T1.hi := hT1'.2
  have hPa := abs_le_absUp hT1'
  have hQa := abs_le_absUp hT2'
  have hW : wsum ((k : ℝ) / 4) 64 0 los = vz (sumL los) / 64 - P / D / ((k : ℝ) / 4) := by
    rw [wsum_closed _ hx.ne' los 0, abel0 (fun j : ℕ => Real.sin ((k : ℝ) / 4 * ((j : ℝ) / 64))) (by simp) los, hP]
    push_cast; ring
  have hU : usum ((k : ℝ) / 4) 64 0 los = -((1 / 64) * Q / D) / ((k : ℝ) / 4) + P / D / ((k : ℝ) / 4) ^ 2 := by
    rw [usum_closed _ hx.ne' los 0,
      abel0 (fun j : ℕ => (j : ℝ) / 64 * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / 64))) (by simp) los,
      abel0 (fun j : ℕ => Real.sin ((k : ℝ) / 4 * ((j : ℝ) / 64))) (by simp) los]
    have htc : (fun j : ℕ => (j : ℝ) / 64 * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / 64))) =
        (fun j : ℕ => (1 / 64) * ((j : ℝ) * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / 64)))) := by funext j; ring
    rw [htc, sumZ_const_mul, hP, hQ]
    push_cast; ring
  have hL := lsum_closed los 0
  have hD := D_pos
  set x : ℝ := (k : ℝ) / 4 with hxdef
  refine ⟨vz T2.absUp / (64 * D * x) + vz T1.absUp / (D * x ^ 2), ?_, ?_⟩
  · rw [hU]
    have e1 : |-((1 / 64) * Q / D) / x| = |Q| / (64 * D * x) := by
      rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos hD, abs_of_pos hx]
      norm_num
      field_simp
    have e2 : |P / D / x ^ 2| = |P| / (D * x ^ 2) := by
      rw [abs_div, abs_div, abs_of_pos hD, abs_of_pos (pow_pos hx 2)]
      field_simp
    calc |-((1 / 64) * Q / D) / x + P / D / x ^ 2| ≤ |-((1 / 64) * Q / D) / x| + |P / D / x ^ 2| := abs_add_le _ _
      _ = |Q| / (64 * D * x) + |P| / (D * x ^ 2) := by rw [e1, e2]
      _ ≤ vz T2.absUp / (64 * D * x) + vz T1.absUp / (D * x ^ 2) := by
          gcongr
  · rw [hW, hL]
    have hint : (0 : ℝ) < ((96 * (64 : ℤ) ^ 2 * (k : ℤ) ^ 2 * D * sumL los - 384 * (64 : ℤ) ^ 3 * (k : ℤ) * T1.hi
      - 96 * (64 : ℤ) ^ 2 * (k : ℤ) * T2.absUp - 384 * (64 : ℤ) ^ 3 * T1.absUp - (k : ℤ) ^ 2 * D * s3L 0 los : ℤ) : ℝ) := by
      exact_mod_cast h
    have hden : (0 : ℝ) < 96 * 64 ^ 3 * (k : ℝ) ^ 2 * (D : ℝ) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (pow_pos hkr 2)) (pow_pos D_pos 2)
    have hpos := div_pos hint hden
    have e : (((96 * (64 : ℤ) ^ 2 * (k : ℤ) ^ 2 * D * sumL los - 384 * (64 : ℤ) ^ 3 * (k : ℤ) * T1.hi
      - 96 * (64 : ℤ) ^ 2 * (k : ℤ) * T2.absUp - 384 * (64 : ℤ) ^ 3 * T1.absUp - (k : ℤ) ^ 2 * D * s3L 0 los : ℤ) : ℝ))
        / (96 * 64 ^ 3 * (k : ℝ) ^ 2 * (D : ℝ) ^ 2)
        = vz (sumL los) / 64 - vz T1.hi / D / x - (vz T2.absUp / (64 * D * x) + vz T1.absUp / (D * x ^ 2)) / 4
          - (s3L 0 los : ℝ) / (3 * 64 ^ 3 * D) / 32 := by
      have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkr
      rw [hxdef]; unfold vz; push_cast; field_simp; ring
    rw [e] at hpos
    have h1 : P / D / x ≤ vz T1.hi / D / x := by
      apply div_le_div_of_nonneg_right _ hx.le
      exact div_le_div_of_nonneg_right hPhi hD.le
    linarith

/-! ## Base trigonometric values (`θ₀ = 1/256`) -/

lemma sin_enc (y lo hi : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hlo : lo ≤ y - y ^ 3 / 6 - y ^ 5 / 100)
    (hhi : y - y ^ 3 / 6 + y ^ 5 / 100 ≤ hi) : lo ≤ Real.sin y ∧ Real.sin y ≤ hi := by
  have h := Real.sin_bound (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  rw [abs_le, abs_of_pos hy0] at h
  constructor <;> linarith [h.1, h.2]

lemma cos_enc (y lo hi slo shi : ℝ) (hs : slo ≤ Real.sin (y / 2) ∧ Real.sin (y / 2) ≤ shi) (hslo : 0 ≤ slo)
    (hlo : lo ≤ 1 - 2 * shi ^ 2) (hhi : 1 - 2 * slo ^ 2 ≤ hi) : lo ≤ Real.cos y ∧ Real.cos y ≤ hi := by
  have hc : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (y / 2)
    have h2 := Real.sin_sq_add_cos_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h1
    linarith
  rw [hc]
  have hs0 : 0 ≤ Real.sin (y / 2) := le_trans hslo hs.1
  constructor
  · nlinarith [hs.2, hs0]
  · nlinarith [hs.1, hs0, hslo]

/-! ## Assembly: one `a`-cell -/

lemma memE (m : ℕ) (hm : 30 ≤ m) : Ebox.mem (1 / (m : ℝ)) := by
  have hm' : (30 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Iz.mem Ebox vz
  constructor
  · simp only [Int.cast_zero, zero_div]; positivity
  · have h1 : 1 / (m : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) hm'
    have h2 : (1 : ℝ) / 30 ≤ ((614891469123651721 : ℤ) : ℝ) / ((D : ℤ) : ℝ) := by norm_num [D]
    linarith

lemma memB (m : ℕ) (hm : 30 ≤ m) : Bbox.mem ((m : ℝ) / ((m : ℝ) + 1)) := by
  have hm' : (30 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Iz.mem Bbox vz
  constructor
  · have h1 : (30 : ℝ) / 31 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h2 : ((17851687813267308015 : ℤ) : ℝ) / ((D : ℤ) : ℝ) ≤ 30 / 31 := by norm_num [D]
    linarith
  · have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : ((18446744073709551616 : ℤ) : ℝ) / ((D : ℤ) : ℝ) = 1 := by norm_num [D]
    linarith

lemma Fprof_eq (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    WDG234LC.Fprof m a t = FFf a (1 / (m : ℝ)) ((m : ℝ) / ((m : ℝ) + 1)) t := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have hR : Real.sqrt (a * a + t * t) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hii : (Real.sqrt (a * a + t * t))⁻¹ * (Real.sqrt (a * a + t * t))⁻¹ = (a * a + t * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hu.le]
  unfold WDG234LC.Fprof WDG234LC.gprof FFf ggf nnf qf iR Rr cc
  rw [hii]
  simp only [sq]
  field_simp
  try ring

lemma s3L_nonneg : ∀ (i : ℕ) (ls : List ℤ), 0 ≤ s3L i ls
  | _, [] => le_refl 0
  | i, l :: ls => by
    simp only [s3L]
    have h1 : (0 : ℤ) ≤ ((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3 := by
      have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      nlinarith [sq_nonneg (i : ℤ)]
    exact add_nonneg (mul_nonneg (abs_nonneg l) h1) (s3L_nonneg (i + 1) ls)

/-- the real content of `cellPre` + all centre checks: Lemma C on the cell, `ξ ≥ 3` -/
theorem cell_sound (cl : Cell) (hpre : cellPre 64 cl = true)
    (hcent : ∀ g : ℕ, g < cl.G → ∃ row : List (Iz × Iz), rowGood (((13 + 2 * g : ℕ) : ℝ) / 4) 64 1 row ∧
      (diffs cl.los).length ≤ row.length ∧ centreOK 64 cl.los ((13 + 2 * g : ℕ) : ℤ) row = true)
    (hA : 0 < vz cl.A.lo) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ → WDG234LC.LemmaCcos m a ξ := by
  intro m hm a ha ξ hξ
  have ha0 : 0 < a := lt_of_lt_of_le hA ha.1
  have hm0 : 0 < m := by omega
  unfold cellPre at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨hlos, hsum⟩, htail⟩ := hpre
  obtain ⟨hlen, hbd⟩ := losOK_sound ha0 ha (memE m hm) (memB m hm) cl.los 0 hlos
  simp only [zero_add] at hlen
  set e := 1 / (m : ℝ)
  set b := (m : ℝ) / ((m : ℝ) + 1)
  have hquad : ∀ y : ℝ, wsum y 64 0 cl.los ≤ ∫ t in (0 : ℝ)..1, F2f a e b t * (1 - Real.cos (y * t)) := by
    intro y
    have := quad (F2f a e b) (cont_F2 ha0 e b) y cl.los 0 (by simpa using hlen) hbd
    simpa using this
  have hξ0 : 0 < ξ := by linarith
  -- positivity of the quadrature lower bound at ξ
  have hJ : 0 ≤ wsum ξ 64 0 cl.los := by
    rcases le_or_gt ((6 + (cl.G : ℝ)) / 2) ξ with hT | hT
    · -- tail
      rw [wsum_closed ξ hξ0.ne' cl.los 0, abel0 (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (by simp) cl.los]
      have hab := sumZ_abs (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (fun j => Real.abs_sin_le_one _)
        (diffs cl.los) 1
      have htail' : (2 * 64 * absL (diffs cl.los) : ℝ) ≤ (sumL cl.los : ℝ) * (6 + (cl.G : ℝ)) := by
        exact_mod_cast htail
      have hD := D_pos
      have hsumpos : (0 : ℝ) < sumL cl.los := by exact_mod_cast hsum
      have h1 : sumZ (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) 1 (diffs cl.los) / D / ξ ≤
          (absL (diffs cl.los) : ℝ) / D / ξ := by
        apply div_le_div_of_nonneg_right _ hξ0.le
        exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hD.le
      have key : (absL (diffs cl.los) : ℝ) * 64 ≤ (sumL cl.los : ℝ) * ξ := by
        nlinarith [mul_le_mul_of_nonneg_left (show (6 + (cl.G : ℝ)) ≤ 2 * ξ by linarith) hsumpos.le]
      have h2 : (absL (diffs cl.los) : ℝ) / D / ξ ≤ vz (sumL cl.los) / 64 := by
        unfold vz
        rw [div_div, div_div, div_le_div_iff₀ (mul_pos hD hξ0) (mul_pos hD (by norm_num))]
        nlinarith [mul_le_mul_of_nonneg_right key hD.le]
      linarith
    · -- centre cell
      set g := ⌊2 * ξ - 6⌋₊ with hg
      have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
      have hgl : (g : ℝ) ≤ 2 * ξ - 6 := Nat.floor_le h2ξ
      have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
      have hgG : g < cl.G := by
        have : 2 * ξ - 6 < (cl.G : ℝ) := by linarith
        exact (Nat.floor_lt h2ξ).2 this
      obtain ⟨row, hrow, hrl, hc⟩ := hcent g hgG
      have hk0 : 0 < 13 + 2 * g := by omega
      obtain ⟨B, hB, hpos⟩ := centre_sound cl.los (13 + 2 * g) hk0 row hrow hrl hc
      set x : ℝ := ((13 + 2 * g : ℕ) : ℝ) / 4 with hxdef
      have hxg : x = (13 + 2 * (g : ℝ)) / 4 := by rw [hxdef]; push_cast; ring
      have hd : |ξ - x| ≤ 1 / 4 := by rw [abs_le, hxg]; constructor <;> linarith
      have hstep := wsum_step x (ξ - x) 64 (by norm_num) cl.los 0
      rw [show x + (ξ - x) = ξ by ring] at hstep
      have hl0 : 0 ≤ lsum 64 0 cl.los := by
        rw [lsum_closed]
        apply div_nonneg _ (mul_pos (by norm_num) D_pos).le
        exact_mod_cast s3L_nonneg 0 cl.los
      have hdu : -(B / 4) ≤ (ξ - x) * usum x 64 0 cl.los := by
        have := abs_mul (ξ - x) (usum x 64 0 cl.los)
        have h3 : |(ξ - x) * usum x 64 0 cl.los| ≤ 1 / 4 * B := by
          rw [abs_mul]; exact mul_le_mul hd hB (abs_nonneg _) (by norm_num)
        linarith [neg_abs_le ((ξ - x) * usum x 64 0 cl.los)]
      have hdd : (ξ - x) ^ 2 / 2 * lsum 64 0 cl.los ≤ lsum 64 0 cl.los / 32 := by
        have : (ξ - x) ^ 2 ≤ 1 / 16 := by
          have := sq_abs (ξ - x); nlinarith [abs_nonneg (ξ - x)]
        nlinarith
      linarith
  -- conclude via the IBP identity
  unfold WDG234LC.LemmaCcos
  have hF : (fun t => WDG234LC.Fprof m a t * Real.cos (ξ * t)) = (fun t => FFf a e b t * Real.cos (ξ * t)) := by
    funext t; rw [Fprof_eq m hm0 ha0 t]
  rw [hF]
  have hI := ibp_main ha0 e b hξ0.ne'
  have hpos : 0 ≤ ξ ^ 2 * ∫ t in (0:ℝ)..1, FFf a e b t * Real.cos (ξ * t) := by
    rw [hI]; exact le_trans hJ (hquad ξ)
  have hξ2 : 0 < ξ ^ 2 := pow_pos hξ0 2
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpos) hξ2

/-! ## Centres, groups of cells, covering of the window -/

lemma centres_sound (cells : List Cell) (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256)))
    (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → centres 64 cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ c' s' : Iz, c'.mem (Real.cos (((13 + 2 * (g + j) : ℕ) : ℝ) / 256)) ∧
        s'.mem (Real.sin (((13 + 2 * (g + j) : ℕ) : ℝ) / 256)) ∧
        ∀ cl ∈ cells, (decide (cl.G ≤ g + j) ||
          centreOK 64 cl.los (13 + 2 * ((g + j : ℕ) : ℤ)) (rowAux c' s' 64 (Iz.c 1) (Iz.pt 0))) = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [centres, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · refine ⟨c, s, by simpa using hc, by simpa using hs, ?_⟩
      intro cl hcl
      have := List.all_eq_true.1 h1 cl hcl
      simpa using this
    · have hr := rot_sound hc hs hz1 hz2
      have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
      rw [e] at hr
      rcases hrr : rot c s zc zs with ⟨c', s'⟩
      rw [hrr] at hr h2
      simp only at h2
      have ih := centres_sound cells zc zs hz1 hz2 K (g + 1) c' s' hr.1 hr.2 h2 j (by omega)
      rw [show g + 1 + j = g + (j + 1) by ring] at ih
      exact ih

lemma losOK_len {A E B : Iz} : ∀ (ls : List ℤ) (i : ℕ), losOK 64 A E B i ls = true → i + ls.length = 64
  | [], i, h => by simp only [losOK, beq_iff_eq] at h; simpa using h
  | l :: ls, i, h => by
    simp only [losOK, Bool.and_eq_true] at h
    have := losOK_len ls (i + 1) h.2
    simp only [List.length_cons]; omega

/-- the whole group check gives Lemma C on every cell of the group (`ξ ≥ 3`) -/
theorem group_sound (GM : ℕ) (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (cells : List Cell) (h : groupOK 64 GM z0c z0s cells = true) (hG : ∀ cl ∈ cells, cl.G ≤ GM)
    (hA : ∀ cl ∈ cells, 0 < vz cl.A.lo) :
    ∀ cl ∈ cells, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ → WDG234LC.LemmaCcos m a ξ := by
  unfold groupOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hpre, hcen⟩ := h
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 13
  rw [show ((13 : ℕ) : ℝ) * (1 / 256) = ((13 + 2 * 0 : ℕ) : ℝ) / 256 by norm_num] at h13
  rcases hrz : rot z0c z0s z0c z0s with ⟨zc, zs⟩
  rcases hzp : zpow z0c z0s 13 with ⟨c0, s0⟩
  rw [hrz] at hz
  rw [hzp] at h13
  rw [hrz, hzp] at hcen
  simp only at hcen
  have hC := centres_sound cells zc zs hz.1 hz.2 GM 0 c0 s0 h13.1 h13.2 hcen
  intro cl hcl
  apply cell_sound cl (List.all_eq_true.1 hpre cl hcl) _ (hA cl hcl)
  intro g hg
  obtain ⟨c', s', hc', hs', hall⟩ := hC g (lt_of_lt_of_le hg (hG cl hcl))
  have hcl' := hall cl hcl
  simp only [zero_add, Bool.or_eq_true, decide_eq_true_eq] at hcl'
  rcases hcl' with hle | hok
  · omega
  · have ex : ((13 + 2 * (0 + g) : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by
      push_cast; ring
    rw [ex] at hc' hs'
    have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_one
    have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_zero
    obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
    refine ⟨rowAux c' s' 64 (Iz.c 1) (Iz.pt 0), hrow, ?_, ?_⟩
    · rw [hlen, diffs_length]
      have hp := List.all_eq_true.1 hpre cl hcl
      unfold cellPre at hp
      simp only [Bool.and_eq_true] at hp
      have := losOK_len cl.los 0 hp.1.1
      omega
    · simpa [zero_add] using hok

/-- covering of `[vz p, vz q]` by consecutive cells -/
def coverOK : ℤ → ℤ → List Cell → Bool
  | p, q, [] => decide (q < p)
  | p, q, cl :: cls => decide (cl.A.lo ≤ p) && (decide (q ≤ cl.A.hi) || coverOK cl.A.hi q cls)

lemma coverOK_sound : ∀ (cls : List Cell) (p q : ℤ), coverOK p q cls = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ cl ∈ cls, cl.A.mem a
  | [], p, q, h, a, h1, h2 => by
    simp only [coverOK, decide_eq_true_eq] at h
    have := vz_le h.le
    have : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | cl :: cls, p, q, h, a, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    rcases le_or_gt a (vz cl.A.hi) with ha | ha
    · exact ⟨cl, List.mem_cons_self .., le_trans (vz_le hlo) h1, ha⟩
    · rcases hrest with hq | hc
      · exact absurd (le_trans h2 (vz_le hq)) (not_le.2 ha)
      · obtain ⟨cl', hm, hmem⟩ := coverOK_sound cls cl.A.hi q hc a ha.le h2
        exact ⟨cl', List.mem_cons_of_mem _ hm, hmem⟩

/-! ## Trig rows as verified data (computed once per file, shared by all cells) -/

/-- A table row with midpoint pairs at the original scale and a common radius. -/
structure TRow where
  r : ℤ
  ms : List (ℤ × ℤ)

def T32 : ℤ := 281474976710656

def TRow.ivs (R : TRow) : List (Iz × Iz) :=
  R.ms.map fun m => (⟨(m.1 - R.r) * T32, (m.1 + R.r) * T32⟩, ⟨(m.2 - R.r) * T32, (m.2 + R.r) * T32⟩)

/-- `I ⊆ J` -/
def Iz.sub? (I J : Iz) : Bool := decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)

/-- the computed row is contained in the data row, entrywise -/
def enclL : List (Iz × Iz) → List (Iz × Iz) → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.1.sub? q.1 && p.2.sub? q.2 && enclL ps qs
  | _, _ => false

/-- check of the table: row `g` encloses `rowAux` at `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)` -/
def rowsOK (N : ℕ) (zc zs : Iz) : Iz → Iz → List TRow → Bool
  | _, _, [] => true
  | c, s, R :: Rs => enclL (rowAux c s N (Iz.c 1) (Iz.pt 0)) R.ivs &&
      (match rot c s zc zs with
       | (c', s') => rowsOK N zc zs c' s' Rs)

/-- all centres with the table rows -/
def centresT (cells : List Cell) : ℕ → List TRow → Bool
  | _, [] => true
  | g, R :: Rs => (cells.all fun cl => decide (cl.G ≤ g) || centreOK 64 cl.los (13 + 2 * (g : ℤ)) R.ivs) &&
      centresT cells (g + 1) Rs

def groupT (cells : List Cell) (rows : List TRow) : Bool :=
  (cells.all fun cl => cellPre 64 cl && decide (cl.G ≤ rows.length)) && centresT cells 0 rows

/-! ## Soundness of the table route -/

lemma mem_of_sub {x : ℝ} {I J : Iz} (hI : I.mem x) (h : I.sub? J = true) : J.mem x := by
  unfold Iz.sub? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨le_trans (vz_le h.1) hI.1, le_trans hI.2 (vz_le h.2)⟩

lemma enclL_good {x : ℝ} {N : ℕ} : ∀ (comp data : List (Iz × Iz)) (j : ℕ), rowGood x N j comp →
    enclL comp data = true → rowGood x N j data ∧ data.length = comp.length
  | [], [], _, _, _ => ⟨trivial, rfl⟩
  | [], _ :: _, _, _, h => by simp [enclL] at h
  | _ :: _, [], _, _, h => by simp [enclL] at h
  | p :: ps, q :: qs, j, hg, h => by
    simp only [enclL, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨ih1, ih2⟩ := enclL_good ps qs (j + 1) g3 h3
    exact ⟨⟨mem_of_sub g1 h1, mem_of_sub g2 h2, ih1⟩, by simp [ih2]⟩

/-- every table row from index `g` on is a good row of length 64 for its centre -/
def rowsGood : ℕ → List TRow → Prop
  | _, [] => True
  | g, R :: Rs => rowGood (((13 + 2 * g : ℕ) : ℝ) / 4) 64 1 R.ivs ∧ R.ivs.length = 64 ∧ rowsGood (g + 1) Rs

lemma rowsOK_sound (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256))) (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (Rs : List TRow) (g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → rowsOK 64 zc zs c s Rs = true → rowsGood g Rs
  | [], _, _, _, _, _, _ => trivial
  | R :: Rs, g, c, s, hc, hs, h => by
    simp only [rowsOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ex : ((13 + 2 * g : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by push_cast; ring
    have hc' := hc; have hs' := hs
    rw [ex] at hc' hs'
    have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_one
    have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_zero
    obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
    obtain ⟨hR1, hR2⟩ := enclL_good _ _ 1 hrow h1
    have hr := rot_sound hc hs hz1 hz2
    have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
    rw [e] at hr
    rcases hrr : rot c s zc zs with ⟨c', s'⟩
    rw [hrr] at hr h2
    simp only at h2
    exact ⟨hR1, by rw [hR2, hlen], rowsOK_sound zc zs hz1 hz2 Rs (g + 1) c' s' hr.1 hr.2 h2⟩

lemma centresT_sound (cells : List Cell) : ∀ (Rs : List TRow) (g : ℕ), rowsGood g Rs → centresT cells g Rs = true →
    ∀ cl ∈ cells, ∀ k : ℕ, k < Rs.length → g + k < cl.G → ∃ row : List (Iz × Iz),
      rowGood (((13 + 2 * (g + k) : ℕ) : ℝ) / 4) 64 1 row ∧ row.length = 64 ∧
      centreOK 64 cl.los ((13 + 2 * (g + k) : ℕ) : ℤ) row = true
  | [], _, _, _, _, _, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | R :: Rs, g, hg, h, cl, hcl, k, hk, hG => by
    simp only [centresT, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨gr1, gr2, gr3⟩ := hg
    rcases k with _ | k
    · have := List.all_eq_true.1 h1 cl hcl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with hle | hok
      · omega
      · refine ⟨R.ivs, by simpa using gr1, gr2, ?_⟩
        have e : ((13 + 2 * (g + 0) : ℕ) : ℤ) = 13 + 2 * (g : ℤ) := by push_cast; ring
        rw [e]; exact hok
    · simp only [List.length_cons] at hk
      obtain ⟨row, h3, h4, h5⟩ := centresT_sound cells Rs (g + 1) gr3 h2 cl hcl k (by omega) (by omega)
      refine ⟨row, ?_, h4, ?_⟩
      · rw [show g + (k + 1) = g + 1 + k by ring]; exact h3
      · rw [show g + (k + 1) = g + 1 + k by ring]; exact h5

/-- the table route: Lemma C on every cell of a group (`ξ ≥ 3`) -/
theorem groupT_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (rows : List TRow) (hrows : rowsOK 64 (rot z0c z0s z0c z0s).1 (rot z0c z0s z0c z0s).2
      (zpow z0c z0s 13).1 (zpow z0c z0s 13).2 rows = true)
    (cells : List Cell) (h : groupT cells rows = true) (hA : ∀ cl ∈ cells, 0 < vz cl.A.lo) :
    ∀ cl ∈ cells, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ → WDG234LC.LemmaCcos m a ξ := by
  unfold groupT at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hpre, hcen⟩ := h
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 13
  rw [show ((13 : ℕ) : ℝ) * (1 / 256) = ((13 + 2 * 0 : ℕ) : ℝ) / 256 by norm_num] at h13
  have hRG := rowsOK_sound _ _ hz.1 hz.2 rows 0 _ _ h13.1 h13.2 hrows
  have hC := centresT_sound cells rows 0 hRG hcen
  intro cl hcl
  have hp := List.all_eq_true.1 hpre cl hcl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  apply cell_sound cl hp.1 _ (hA cl hcl)
  intro g hg
  obtain ⟨row, h1, h2, h3⟩ := hC cl hcl g (by omega) (by simpa using hg)
  refine ⟨row, by simpa using h1, ?_, by simpa using h3⟩
  rw [h2, diffs_length]
  have hpp := hp.1
  unfold cellPre at hpp
  simp only [Bool.and_eq_true] at hpp
  have := losOK_len cl.los 0 hpp.1.1
  omega

/-- Lemma C on the `a`-range `[lo, hi]` (piece of the window), `ξ ≥ 157/50` -/
def WinPart (lo hi : ℝ) : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, lo ≤ a → a ≤ hi → ∀ ξ : ℝ, 157 / 50 ≤ ξ → WDG234LC.LemmaCcos m a ξ

/-! ## Base trigonometric values for θ₀ = 1/256 -/
/-- Lift a midpoint and a nonnegative-weight radius coefficient to scaled endpoints. -/
def midIv (r : ℤ) (v : ℤ × ℤ) : Iz :=
  ⟨(v.1 - v.2 * r) * T32, (v.1 + v.2 * r) * T32⟩

lemma smul_midIv (z r : ℤ) (v : ℤ × ℤ) :
    smul z (midIv r v) = midIv r (z * v.1, |z| * v.2) := by
  by_cases h : 0 ≤ z
  · simp [smul, midIv, h, abs_of_nonneg h] <;> ring_nf <;> simp
  · simp [smul, midIv, h, abs_of_neg (lt_of_not_ge h)] <;> ring_nf <;> simp

lemma midIv_add (r : ℤ) (v w : ℤ × ℤ) :
    (midIv r v).add (midIv r w) = midIv r (v.1 + w.1, v.2 + w.2) := by
  simp [Iz.add, midIv] <;> ring_nf <;> simp

/-- Two integer midpoint dot products and the corresponding absolute weights. -/
def accMid : ℕ → List ℤ → List (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ)
  | _, [], _ => ((0, 0), (0, 0))
  | _, _ :: _, [] => ((0, 0), (0, 0))
  | j, d :: ds, m :: ms =>
      let a := accMid (j + 1) ds ms
      let e := (j : ℤ) * d
      ((d * m.2 + a.1.1, |d| + a.1.2), (e * m.1 + a.2.1, |e| + a.2.2))

theorem accT_mids (r : ℤ) : ∀ (j : ℕ) (ds : List ℤ) (ms : List (ℤ × ℤ)),
    accT j ds (ms.map (fun m => (midIv r (m.1, 1), midIv r (m.2, 1)))) =
      (midIv r (accMid j ds ms).1, midIv r (accMid j ds ms).2)
  | _, [], _ => by simp [accT, accMid, midIv, Iz.pt]
  | _, _ :: _, [] => by simp [accT, accMid, midIv, Iz.pt]
  | j, d :: ds, m :: ms => by
      simp only [List.map_cons, accT, accT_mids, accMid, smul_midIv, midIv_add, mul_one]

def centreOKMid (N : ℕ) (los : List ℤ) (k : ℤ) (row : TRow) : Bool :=
  let m := accMid 1 (diffs los) row.ms
  let T1 := midIv row.r m.1
  let T2 := midIv row.r m.2
  decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

theorem centreOKMid_eq (N : ℕ) (los : List ℤ) (k : ℤ) (row : TRow) :
    centreOKMid N los k row = centreOK N los k row.ivs := by
  have h : row.ivs = row.ms.map (fun m => (midIv row.r (m.1, 1), midIv row.r (m.2, 1))) := by
    simp [TRow.ivs, midIv]
  unfold centreOKMid centreOK
  rw [h, accT_mids]

def centresMid (cells : List Cell) : ℕ → List TRow → Bool
  | _, [] => true
  | g, r :: rs => (cells.all fun cl => decide (cl.G ≤ g) || centreOKMid 64 cl.los (13 + 2 * (g : ℤ)) r) &&
      centresMid cells (g + 1) rs

theorem centresMid_eq (cells : List Cell) : ∀ (g : ℕ) (rows : List TRow),
    centresMid cells g rows = centresT cells g rows
  | _, [] => rfl
  | g, r :: rs => by rw [centresMid, centresT, centresMid_eq]; simp only [centreOKMid_eq]

def advanceRows (zc zs : Iz) : ℕ → Iz → Iz → Iz × Iz
  | 0, c, s => (c, s)
  | n + 1, c, s =>
      let q := rot c s zc zs
      advanceRows zc zs n q.1 q.2

theorem rowsOK_append (N : ℕ) (zc zs : Iz) (l r : List TRow) (c s : Iz) :
    rowsOK N zc zs c s (l ++ r) =
      (rowsOK N zc zs c s l &&
        rowsOK N zc zs (advanceRows zc zs l.length c s).1 (advanceRows zc zs l.length c s).2 r) := by
  induction l generalizing c s with
  | nil => simp [rowsOK, advanceRows]
  | cons row l ih =>
      cases h : rot c s zc zs with
      | mk u v => simp [rowsOK, advanceRows, h, ih, Bool.and_assoc]

def groupMid (cells : List Cell) (rows : List TRow) : Bool :=
  (cells.all fun cl => cellPre 64 cl && decide (cl.G ≤ rows.length)) && centresMid cells 0 rows

theorem groupMid_eq (cells : List Cell) (rows : List TRow) :
    groupMid cells rows = groupT cells rows := by
  unfold groupMid groupT
  rw [centresMid_eq]

def z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma base_sin : z0s.mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz z0s.lo) (vz z0s.hi) (by norm_num) (by norm_num)
    (by simp only [z0s, vz, D]; norm_num) (by simp only [z0s, vz, D]; norm_num)
  exact h
lemma base_cos : z0c.mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz z0c.lo) (vz z0c.hi) _ _ hs (by norm_num)
    (by simp only [z0c, vz, D]; norm_num) (by simp only [z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
/-- a data pair from two offset natural numbers (fast to elaborate). -/
def rowP (A B : ℕ) : ℤ × ℤ := ((A : ℤ) - 131072, (B : ℤ) - 131072)
def rowsW_row0 : TRow := ⟨2, [rowP 196523 134398, rowP 196270 137716, rowP 195848 141017, rowP 195260 144292, rowP 194506 147533, rowP 193589 150732, rowP 192510 153880, rowP 191273 156969, rowP 189881 159992, rowP 188338 162939, rowP 186646 165805, rowP 184811 168581, rowP 182838 171261, rowP 180731 173837, rowP 178497 176302, rowP 176140 178651, rowP 173666 180878, rowP 171083 182975, rowP 168397 184939, rowP 165615 186765, rowP 162743 188446, rowP 159790 189980, rowP 156763 191362, rowP 153670 192588, rowP 150518 193656, rowP 147316 194562, rowP 144072 195305, rowP 140795 195882, rowP 137493 196292, rowP 134174 196534, rowP 130847 196607, rowP 127521 196511, rowP 124204 196247, rowP 120904 195814, rowP 117631 195215, rowP 114393 194450, rowP 111197 193521, rowP 108053 192432, rowP 104968 191184, rowP 101950 189782, rowP 99008 188228, rowP 96148 186527, rowP 93378 184683, rowP 90705 182700, rowP 88137 180585, rowP 85679 178342, rowP 83338 175977, rowP 81120 173496, rowP 79031 170906, rowP 77076 168213, rowP 75260 165424, rowP 73589 162547, rowP 72065 159588, rowP 70694 156557, rowP 69478 153459, rowP 68421 150304, rowP 67525 147099, rowP 66794 143852, rowP 66228 140573, rowP 65829 137270, rowP 65599 133950, rowP 65537 130623, rowP 65644 127297, rowP 65920 123981]⟩
def rowsW_row1 : TRow := ⟨2, [rowP 196495 134909, rowP 196158 138734, rowP 195598 142532, rowP 194816 146291, rowP 193815 149998, rowP 192599 153640, rowP 191172 157204, rowP 189538 160679, rowP 187704 164052, rowP 185676 167312, rowP 183460 170447, rowP 181064 173447, rowP 178497 176302, rowP 175767 179002, rowP 172883 181537, rowP 169856 183899, rowP 166696 186079, rowP 163413 188071, rowP 160020 189867, rowP 156527 191462, rowP 152947 192849, rowP 149292 194024, rowP 145574 194983, rowP 141807 195722, rowP 138002 196240, rowP 134174 196534, rowP 130335 196603, rowP 126499 196448, rowP 122678 196068, rowP 118887 195465, rowP 115137 194641, rowP 111441 193598, rowP 107813 192342, rowP 104265 190874, rowP 100809 189202, rowP 97457 187330, rowP 94220 185265, rowP 91110 183014, rowP 88137 180585, rowP 85311 177986, rowP 82642 175225, rowP 80140 172313, rowP 77812 169260, rowP 75667 166076, rowP 73712 162771, rowP 71954 159358, rowP 70399 155847, rowP 69052 152252, rowP 67919 148584, rowP 67001 144855, rowP 66304 141080, rowP 65829 137270, rowP 65578 133438, rowP 65552 129599, rowP 65751 125765, rowP 66174 121949, rowP 66819 118164, rowP 67685 114423, rowP 68769 110740, rowP 70067 107126, rowP 71573 103595, rowP 73285 100158, rowP 75194 96827, rowP 77295 93614]⟩
def rowsW_row2 : TRow := ⟨2, [rowP 196463 135420, rowP 196030 139750, rowP 195311 144041, rowP 194309 148276, rowP 193028 152434, rowP 191474 156498, rowP 189654 160450, rowP 187575 164273, rowP 185247 167949, rowP 182681 171463, rowP 179887 174798, rowP 176878 177941, rowP 173666 180878, rowP 170268 183594, rowP 166696 186079, rowP 162967 188322, rowP 159098 190312, rowP 155105 192042, rowP 151006 193502, rowP 146820 194687, rowP 142563 195592, rowP 138257 196212, rowP 133918 196546, rowP 129567 196590, rowP 125223 196346, rowP 120904 195814, rowP 116631 194997, rowP 112421 193898, rowP 108293 192521, rowP 104265 190874, rowP 100356 188964, rowP 96582 186798, rowP 92960 184387, rowP 89506 181740, rowP 86236 178870, rowP 83163 175790, rowP 80301 172512, rowP 77663 169052, rowP 75260 165424, rowP 73104 161645, rowP 71203 157731, rowP 69566 153699, rowP 68200 149568, rowP 67111 145355, rowP 66304 141080, rowP 65783 136760, rowP 65549 132415, rowP 65605 128064, rowP 65948 123726, rowP 66579 119421, rowP 67495 115167, rowP 68690 110984, rowP 70161 106888, rowP 71900 102900, rowP 73899 99035, rowP 76151 95312, rowP 78645 91747, rowP 81370 88354, rowP 84314 85151, rowP 87465 82149, rowP 90807 79363, rowP 94327 76805, rowP 98009 74487, rowP 101837 72417]⟩
def rowsW_row3 : TRow := ⟨2, [rowP 196427 135931, rowP 195887 140764, rowP 194990 145543, rowP 193741 150243, rowP 192147 154837, rowP 190216 159300, rowP 187960 163608, rowP 185391 167737, rowP 182523 171664, rowP 179371 175367, rowP 175953 178827, rowP 172289 182023, rowP 168397 184939, rowP 164300 187559, rowP 160020 189867, rowP 155581 191852, rowP 151006 193502, rowP 146322 194808, rowP 141554 195764, rowP 136728 196363, rowP 131871 196603, rowP 127010 196482, rowP 122171 196000, rowP 117381 195162, rowP 112666 193970, rowP 108053 192432, rowP 103566 190556, rowP 99231 188353, rowP 95071 185834, rowP 91110 183014, rowP 87368 179908, rowP 83867 176533, rowP 80626 172907, rowP 77663 169052, rowP 74994 164987, rowP 72633 160735, rowP 70595 156320, rowP 68889 151767, rowP 67525 147099, rowP 66512 142343, rowP 65854 137524, rowP 65555 132671, rowP 65617 127808, rowP 66039 122964, rowP 66819 118164, rowP 67953 113435, rowP 69435 108803, rowP 71256 104294, rowP 73406 99933, rowP 75874 95742, rowP 78645 91747, rowP 81705 87967, rowP 85038 84426, rowP 88623 81141, rowP 92442 78130, rowP 96474 75412, rowP 100697 73000, rowP 105086 70907, rowP 109619 69146, rowP 114270 67726, rowP 119013 66654, rowP 123823 65938, rowP 128673 65579, rowP 133536 65582]⟩
def rowsW_row4 : TRow := ⟨2, [rowP 196387 136441, rowP 195727 141775, rowP 194633 147037, rowP 193111 152192, rowP 191172 157204, rowP 188828 162041, rowP 186097 166669, rowP 182995 171058, rowP 179544 175178, rowP 175767 179002, rowP 171689 182503, rowP 167338 185658, rowP 162743 188446, rowP 157936 190848, rowP 152947 192849, rowP 147812 194433, rowP 142563 195592, rowP 137238 196317, rowP 131871 196603, rowP 126499 196448, rowP 121157 195853, rowP 115883 194823, rowP 110710 193364, rowP 105674 191486, rowP 100809 189202, rowP 96148 186527, rowP 91721 183479, rowP 87559 180078, rowP 83690 176348, rowP 80140 172313, rowP 76931 168001, rowP 74087 163441, rowP 71627 158663, rowP 69566 153699, rowP 67919 148584, rowP 66696 143350, rowP 65906 138034, rowP 65555 132671, rowP 65644 127297, rowP 66174 121949, rowP 67139 116662, rowP 68535 111472, rowP 70351 106413, rowP 72576 101521, rowP 75194 96827, rowP 78188 92364, rowP 81537 88161, rowP 85220 84246, rowP 89211 80647, rowP 93484 77386, rowP 98009 74487, rowP 102757 71968, rowP 107695 69847, rowP 112790 68137, rowP 118008 66851, rowP 123315 65996, rowP 128673 65579, rowP 134047 65603, rowP 139402 66067, rowP 144700 66968, rowP 149907 68301, rowP 154987 70055, rowP 159906 72220, rowP 164632 74780]⟩
def rowsW_row5 : TRow := ⟨2, [rowP 196343 136952, rowP 195552 142784, rowP 194241 148522, rowP 192421 154120, rowP 190105 159531, rowP 187314 164713, rowP 184069 169624, rowP 180396 174223, rowP 176325 178475, rowP 171889 182344, rowP 167125 185799, rowP 162069 188813, rowP 156763 191362, rowP 151250 193424, rowP 145574 194983, rowP 139781 196026, rowP 133918 196546, rowP 128032 196537, rowP 122171 196000, rowP 116381 194940, rowP 110710 193364, rowP 105203 191286, rowP 99905 188722, rowP 94858 185693, rowP 90103 182224, rowP 85679 178342, rowP 81621 174078, rowP 77961 169468, rowP 74731 164548, rowP 71954 159358, rowP 69655 153939, rowP 67851 148337, rowP 66557 142595, rowP 65783 136760, rowP 65536 130879, rowP 65817 125000, rowP 66625 119169, rowP 67953 113435, rowP 69790 107843, rowP 72121 102438, rowP 74928 97265, rowP 78188 92364, rowP 81874 87775, rowP 85957 83535, rowP 90404 79679, rowP 95179 76238, rowP 100244 73239, rowP 105557 70706, rowP 111076 68660, rowP 116757 67118, rowP 122553 66092, rowP 128417 65589, rowP 134303 65615, rowP 140163 66169, rowP 145950 67247, rowP 151616 68839, rowP 157117 70933, rowP 162408 73513, rowP 167446 76556, rowP 172190 80040, rowP 176603 83935, rowP 180649 88210, rowP 184294 92831, rowP 187511 97761]⟩
def rowsW_row6 : TRow := ⟨2, [rowP 196295 137461, rowP 195361 143790, rowP 193815 149998, rowP 191671 156025, rowP 188949 161815, rowP 185676 167312, rowP 181882 172463, rowP 177604 177220, rowP 172883 181537, rowP 167763 185373, rowP 162294 188692, rowP 156527 191462, rowP 150518 193656, rowP 144323 195254, rowP 138002 196240, rowP 131615 196605, rowP 125223 196346, rowP 118887 195465, rowP 112666 193970, rowP 106621 191876, rowP 100809 189202, rowP 95286 185974, rowP 90103 182224, rowP 85311 177986, rowP 80955 173300, rowP 77076 168213, rowP 73712 162771, rowP 70895 157027, rowP 68651 151036, rowP 67001 144855, rowP 65963 138543, rowP 65545 132159, rowP 65751 125765, rowP 66579 119421, rowP 68023 113189, rowP 70067 107126, rowP 72692 101293, rowP 75874 95742, rowP 79581 90529, rowP 83779 85702, rowP 88428 81307, rowP 93484 77386, rowP 98897 73977, rowP 104617 71112, rowP 110589 68818, rowP 116757 67118, rowP 123060 66027, rowP 129441 65556, rowP 135836 65709, rowP 142186 66485, rowP 148431 67876, rowP 154510 69870, rowP 160365 72447, rowP 165942 75582, rowP 171186 79247, rowP 176047 83405, rowP 180481 88017, rowP 184443 93040, rowP 187897 98425, rowP 190809 104121, rowP 193153 110074, rowP 194904 116227, rowP 196047 122521, rowP 196571 128897]⟩
def rowsW_row7 : TRow := ⟨2, [rowP 196243 137971, rowP 195155 144793, rowP 193354 151463, rowP 190861 157907, rowP 187704 164052, rowP 183918 169830, rowP 179544 175178, rowP 174631 180036, rowP 169234 184350, rowP 163413 188071, rowP 157233 191159, rowP 150762 193579, rowP 144072 195305, rowP 137238 196317, rowP 130335 196603, rowP 123441 196162, rowP 116631 194997, rowP 109981 193121, rowP 103566 190556, rowP 97457 187330, rowP 91721 183479, rowP 86423 179045, rowP 81621 174078, rowP 77368 168633, rowP 73712 162771, rowP 70694 156557, rowP 68346 150059, rowP 66696 143350, rowP 65761 136505, rowP 65552 129599, rowP 66071 122710, rowP 67313 115913, rowP 69263 109286, rowP 71900 102900, rowP 75194 96827, rowP 79110 91135, rowP 83603 85887, rowP 88623 81141, rowP 94115 76949, rowP 100018 73360, rowP 106266 70411, rowP 112790 68137, rowP 119517 66562, rowP 126372 65704, rowP 133280 65573, rowP 140163 66169, rowP 146945 67487, rowP 153550 69511, rowP 159906 72220, rowP 165942 75582, rowP 171589 79562, rowP 176787 84113, rowP 181476 89187, rowP 185605 94726, rowP 189129 100669, rowP 192007 106949, rowP 194207 113498, rowP 195707 120243, rowP 196487 127107, rowP 196541 134016, rowP 195868 140892, rowP 194474 147658, rowP 192375 154241, rowP 189596 160566]⟩
def rowsW_row8 : TRow := ⟨2, [rowP 196187 138480, rowP 194933 145793, rowP 192859 152917, rowP 189994 159762, rowP 186373 166238, rowP 182043 172264, rowP 177060 177762, rowP 171488 182661, rowP 165397 186899, rowP 158866 190421, rowP 151979 193183, rowP 144824 195148, rowP 137493 196292, rowP 130079 196600, rowP 122678 196068, rowP 115385 194702, rowP 108293 192521, rowP 101492 189553, rowP 95071 185834, rowP 89112 181414, rowP 83690 176348, rowP 78876 170702, rowP 74731 164548, rowP 71308 157964, rowP 68651 151036, rowP 66794 143852, rowP 65761 136505, rowP 65566 129087, rowP 66210 121695, rowP 67685 114423, rowP 69973 107365, rowP 73045 100610, rowP 76860 94246, rowP 81370 88354, rowP 86517 83010, rowP 92236 78282, rowP 98452 74230, rowP 105086 70907, rowP 112054 68355, rowP 119265 66608, rowP 126628 65686, rowP 134047 65603, rowP 141429 66359, rowP 148677 67945, rowP 155700 70339, rowP 162408 73513, rowP 168713 77424, rowP 174536 82023, rowP 179802 87250, rowP 184443 93040, rowP 188400 99316, rowP 191622 106000, rowP 194068 113006, rowP 195707 120243, rowP 196516 127618, rowP 196487 135038, rowP 195620 142407, rowP 193925 149631, rowP 191424 156617, rowP 188149 163276, rowP 184143 169521, rowP 179457 175274, rowP 174150 180460, rowP 168291 185013]⟩
def rowsW_row9 : TRow := ⟨2, [rowP 196128 138988, rowP 194695 146789, rowP 192330 154359, rowP 189069 161589, rowP 184958 168371, rowP 180057 174607, rowP 174439 180206, rowP 168187 185085, rowP 161390 189173, rowP 154149 192410, rowP 146571 194748, rowP 138765 196154, rowP 130847 196607, rowP 122932 196100, rowP 115137 194641, rowP 107574 192250, rowP 100356 188964, rowP 93588 184830, rowP 87368 179908, rowP 81789 174271, rowP 76931 168001, rowP 72867 161191, rowP 69655 153939, rowP 67342 146353, rowP 65963 138543, rowP 65537 130623, rowP 66071 122710, rowP 67557 114919, rowP 69973 107365, rowP 73285 100158, rowP 77442 93404, rowP 82385 87201, rowP 88041 81641, rowP 94327 76805, rowP 101151 72764, rowP 108414 69577, rowP 116008 67290, rowP 123823 65938, rowP 131744 65539, rowP 139656 66100, rowP 147441 67613, rowP 154987 70055, rowP 162183 73391, rowP 168922 77571, rowP 175108 82535, rowP 180649 88210, rowP 185463 94513, rowP 189481 101351, rowP 192643 108624, rowP 194904 116227, rowP 196230 124046, rowP 196601 131969, rowP 196013 139878, rowP 194474 147658, rowP 192006 155196, rowP 188645 162380, rowP 184442 169105, rowP 179457 175274, rowP 173763 180795, rowP 167444 185588, rowP 160592 189582, rowP 153308 192720, rowP 145698 194955, rowP 137874 196254]⟩
def rowsW_row10 : TRow := ⟨2, [rowP 196064 139496, rowP 194442 147781, rowP 191768 155789, rowP 188087 163386, rowP 183460 170447, rowP 177963 176855, rowP 171689 182503, rowP 164740 187298, rowP 157233 191159, rowP 149292 194024, rowP 141048 195844, rowP 132639 196589, rowP 124204 196247, rowP 115883 194823, rowP 107813 192342, rowP 100130 188843, rowP 92960 184387, rowP 86423 179045, rowP 80626 172907, rowP 75667 166076, rowP 71627 158663, rowP 68573 150792, rowP 66557 142595, rowP 65610 134206, rowP 65751 125765, rowP 66975 117412, rowP 69263 109286, rowP 72576 101521, rowP 76860 94246, rowP 82044 87583, rowP 88041 81641, rowP 94752 76520, rowP 102066 72304, rowP 109861 69063, rowP 118008 66851, rowP 126372 65704, rowP 134814 65642, rowP 143194 66666, rowP 151373 68759, rowP 159215 71886, rowP 166589 75995, rowP 173375 81018, rowP 179458 86871, rowP 184739 93458, rowP 189129 100669, rowP 192555 108384, rowP 194962 116476, rowP 196308 124810, rowP 196571 133248, rowP 195748 141650, rowP 193852 149877, rowP 190913 157791, rowP 186982 165262, rowP 182123 172165, rowP 176417 178387, rowP 169958 183824, rowP 162854 188385, rowP 155223 191995, rowP 147191 194594, rowP 138891 196139, rowP 130462 196605, rowP 122043 195983, rowP 113773 194283, rowP 105791 191535]⟩
def rowsW_row11 : TRow := ⟨2, [rowP 195996 140004, rowP 194173 148769, rowP 191172 157204, rowP 187049 165152, rowP 181882 172463, rowP 175767 179002, rowP 168817 184646, rowP 161163 189291, rowP 152947 192849, rowP 144323 195254, rowP 135452 196461, rowP 126499 196448, rowP 117631 195215, rowP 109014 192784, rowP 100809 189202, rowP 93169 184535, rowP 86236 178870, rowP 80140 172313, rowP 74994 164987, rowP 70895 157027, rowP 67919 148584, rowP 66121 139813, rowP 65536 130879, rowP 66174 121949, rowP 68023 113189, rowP 71048 104762, rowP 75194 96827, rowP 80383 89531, rowP 86517 83010, rowP 93484 77386, rowP 101151 72764, rowP 109377 69230, rowP 118008 66851, rowP 126883 65669, rowP 135836 65709, rowP 144700 66968, rowP 153310 69424, rowP 161504 73030, rowP 169131 77720, rowP 176047 83405, rowP 182124 89979, rowP 187249 97321, rowP 191324 105293, rowP 194276 113745, rowP 196047 122521, rowP 196606 131457, rowP 195942 140385, rowP 194068 149140, rowP 191017 157557, rowP 186848 165480, rowP 181638 172761, rowP 175484 179264, rowP 168501 184867, rowP 160820 189467, rowP 152584 192976, rowP 143946 195331, rowP 135068 196486, rowP 126115 196420, rowP 117255 195134, rowP 108652 192653, rowP 100468 189023, rowP 92855 184311, rowP 85956 178606, rowP 79898 172013]⟩
def rowsW_row12 : TRow := ⟨2, [rowP 195924 140511, rowP 193889 149753, rowP 190543 158605, rowP 185957 166884, rowP 180227 174416, rowP 173472 181044, rowP 165832 186629, rowP 157468 191057, rowP 148553 194233, rowP 139274 196092, rowP 129823 196596, rowP 120399 195733, rowP 111197 193521, rowP 102410 190008, rowP 94220 185265, rowP 86799 179392, rowP 80301 172512, rowP 74862 164768, rowP 70595 156320, rowP 67589 147347, rowP 65906 138034, rowP 65583 128576, rowP 66625 119169, rowP 69012 110011, rowP 72692 101293, rowP 77590 93195, rowP 83603 85887, rowP 90605 79521, rowP 98452 74230, rowP 106979 70125, rowP 116008 67290, rowP 125352 65786, rowP 134814 65642, rowP 144199 66864, rowP 153310 69424, rowP 161957 73270, rowP 169960 78321, rowP 177152 84472, rowP 183383 91595, rowP 188524 99541, rowP 192466 108144, rowP 195128 117226, rowP 196455 126596, rowP 196417 136060, rowP 195018 145420, rowP 192284 154480, rowP 188275 163052, rowP 183072 170958, rowP 176785 178031, rowP 169545 184126, rowP 161502 189114, rowP 152825 192892, rowP 143695 195380, rowP 134301 196528, rowP 124839 196311, rowP 115508 194733, rowP 106501 191827, rowP 98007 187655, rowP 90202 182303, rowP 83249 175882, rowP 77294 168527, rowP 72460 160391, rowP 68848 151644, rowP 66534 142468]⟩
def rowsW_row13 : TRow := ⟨2, [rowP 195848 141017, rowP 193589 150732, rowP 189881 159992, rowP 184811 168581, rowP 178497 176302, rowP 171083 182975, rowP 162743 188446, rowP 153670 192588, rowP 144072 195305, rowP 134174 196534, rowP 124204 196247, rowP 114393 194450, rowP 104968 191184, rowP 96148 186527, rowP 88137 180585, rowP 81120 173496, rowP 75260 165424, rowP 70694 156557, rowP 67525 147099, rowP 65829 137270, rowP 65644 127297, rowP 66975 117412, rowP 69790 107843, rowP 74025 98812, rowP 79581 90529, rowP 86330 83184, rowP 94115 76949, rowP 102757 71968, rowP 112054 68355, rowP 121792 66196, rowP 131744 65539, rowP 141681 66400, rowP 151373 68759, rowP 160594 72562, rowP 169131 77720, rowP 176787 84113, rowP 183383 91595, rowP 188768 99990, rowP 192817 109106, rowP 195435 118731, rowP 196562 128641, rowP 196173 138608, rowP 194275 148400, rowP 190913 157791, rowP 186165 166563, rowP 180141 174512, rowP 172981 181456, rowP 164849 187232, rowP 155935 191708, rowP 146445 194779, rowP 136599 196374, rowP 126625 196457, rowP 116754 195025, rowP 107215 192111, rowP 98228 187784, rowP 90002 182143, rowP 82728 175319, rowP 76573 167470, rowP 71680 158778, rowP 68164 149444, rowP 66104 139685, rowP 65549 129726, rowP 66512 119798, rowP 68971 110131]⟩
def rowsW_row14 : TRow := ⟨2, [rowP 195769 141523, rowP 193274 151706, rowP 189187 161362, rowP 183613 170242, rowP 176694 178120, rowP 168607 184793, rowP 159560 190092, rowP 149783 193879, rowP 139528 196060, rowP 129056 196576, rowP 118635 195417, rowP 108533 192610, rowP 99008 188228, rowP 90303 182383, rowP 82642 175225, rowP 76221 166937, rowP 71203 157731, rowP 67718 147842, rowP 65854 137524, rowP 65660 127041, rowP 67139 116662, rowP 70255 106651, rowP 74928 97265, rowP 81038 88744, rowP 88428 81307, rowP 96910 75143, rowP 106266 70411, rowP 116258 67232, rowP 126628 65686, rowP 137112 65814, rowP 147441 67613, rowP 157352 71035, rowP 166589 75995, rowP 174918 82364, rowP 182124 89979, rowP 188024 98647, rowP 192466 108144, rowP 195337 118228, rowP 196562 128641, rowP 196112 139116, rowP 193997 149386, rowP 190271 159186, rowP 185030 168267, rowP 178407 176396, rowP 170574 183364, rowP 161729 188995, rowP 152099 193142, rowP 141932 195701, rowP 131486 196606, rowP 121030 195834, rowP 110830 193403, rowP 101149 189378, rowP 92234 183860, rowP 84313 176991, rowP 77588 168946, rowP 72233 159933, rowP 68383 150180, rowP 66138 139938, rowP 65555 129470, rowP 66649 119042, rowP 69392 108923, rowP 73713 99370, rowP 79503 90629, rowP 86612 82922]⟩
def rowsW_row15 : TRow := ⟨2, [rowP 195685 142028, rowP 192944 152676, rowP 188462 162716, rowP 182364 171865, rowP 174822 179866, rowP 166049 186493, rowP 156291 191561, rowP 145824 194926, rowP 134941 196493, rowP 123949 196219, rowP 113158 194112, rowP 102871 190230, rowP 93378 184683, rowP 84946 177627, rowP 77812 169260, rowP 72177 159819, rowP 68200 149568, rowP 65992 138797, rowP 65617 127808, rowP 67084 116911, rowP 70351 106413, rowP 75328 96609, rowP 81874 87775, rowP 89805 80159, rowP 98897 73977, rowP 108895 69402, rowP 119517 66562, rowP 130464 65538, rowP 141429 66359, rowP 152102 69001, rowP 162183 73391, rowP 171388 79404, rowP 179458 86871, rowP 186167 95582, rowP 191324 105293, rowP 194786 115728, rowP 196455 126596, rowP 196283 137590, rowP 194275 148400, rowP 190489 158723, rowP 185030 168267, rowP 178052 176764, rowP 169752 183975, rowP 160363 189697, rowP 150150 193769, rowP 139399 196076, rowP 128415 196554, rowP 117505 195188, rowP 106977 192017, rowP 97127 187132, rowP 88233 180668, rowP 80544 172808, rowP 74278 163773, rowP 69610 153818, rowP 66672 143223, rowP 65547 132286, rowP 66266 121314, rowP 68809 110617, rowP 73105 100496, rowP 79032 91236, rowP 86425 83096, rowP 95073 76307, rowP 104735 71060, rowP 115139 67502]⟩
def rowsW_row16 : TRow := ⟨2, [rowP 195598 142532, rowP 192599 153640, rowP 187704 164052, rowP 181064 173447, rowP 172883 181537, rowP 163413 188071, rowP 152947 192849, rowP 141807 195722, rowP 130335 196603, rowP 118887 195465, rowP 107813 192342, rowP 97457 187330, rowP 88137 180585, rowP 80140 172313, rowP 73712 162771, rowP 69052 152252, rowP 66304 141080, rowP 65552 129599, rowP 66819 118164, rowP 70067 107126, rowP 75194 96827, rowP 82044 87583, rowP 90404 79679, rowP 100018 73360, rowP 110589 68818, rowP 121792 66196, rowP 133280 65573, rowP 144700 66968, rowP 155700 70339, rowP 165942 75582, rowP 175108 82535, rowP 182917 90984, rowP 189129 100669, rowP 193551 111290, rowP 196047 122521, rowP 196541 134016, rowP 195018 145420, rowP 191523 156381, rowP 186165 166563, rowP 179110 175650, rowP 170574 183364, rowP 160820 189467, rowP 150150 193769, rowP 138891 196139, rowP 127392 196504, rowP 116006 194852, rowP 105084 191235, rowP 94964 185763, rowP 85956 178606, rowP 78338 169984, rowP 72346 160162, rowP 68164 149444, rowP 65920 138160, rowP 65684 126657, rowP 67464 115290, rowP 71204 104410, rowP 76789 94351, rowP 84047 85424, rowP 92754 77904, rowP 102642 72023, rowP 113407 67961, rowP 124716 65844, rowP 136220 65738, rowP 147566 67645]⟩
def rowsW_row17 : TRow := ⟨2, [rowP 195506 143036, rowP 192239 154598, rowP 186916 165370, rowP 179716 174989, rowP 170880 183131, rowP 160707 189524, rowP 149538 193952, rowP 137748 196267, rowP 125733 196390, rowP 113898 194317, rowP 102640 190119, rowP 92338 183936, rowP 83338 175977, rowP 75942 166507, rowP 70399 155847, rowP 66896 144354, rowP 65549 132415, rowP 66405 120430, rowP 69435 108803, rowP 74536 97925, rowP 81537 88161, rowP 90204 79839, rowP 100244 73239, rowP 111320 68583, rowP 123060 66027, rowP 135070 65658, rowP 146945 67487, rowP 158286 71453, rowP 168713 77424, rowP 177875 85197, rowP 185463 94513, rowP 191223 105057, rowP 194962 116476, rowP 196552 128385, rowP 195942 140385, rowP 193152 152072, rowP 188275 163052, rowP 181475 172958, rowP 172981 181456, rowP 163078 188260, rowP 152099 193142, rowP 140414 195938, rowP 128415 196554, rowP 116505 194968, rowP 105084 191235, rowP 94537 185479, rowP 85218 177895, rowP 77441 168737, rowP 71466 158313, rowP 67494 146973, rowP 65659 135099, rowP 66023 123090, rowP 68574 111348, rowP 73225 100270, rowP 79820 90227, rowP 88138 81557, rowP 97900 74551, rowP 108776 69445, rowP 120401 66410, rowP 132385 65549, rowP 144325 66890, rowP 155820 70388, rowP 166483 75926, rowP 175955 83318]⟩
def rowsW_row18 : TRow := ⟨2, [rowP 195411 143539, rowP 191864 155551, rowP 186097 166669, rowP 178320 176487, rowP 168817 184646, rowP 157936 190848, rowP 146073 194867, rowP 133663 196556, rowP 121157 195853, rowP 109014 192784, rowP 97677 187461, rowP 87559 180078, rowP 79031 170906, rowP 72403 160278, rowP 67919 148584, rowP 65740 136250, rowP 65948 123726, rowP 68535 111472, rowP 73406 99933, rowP 80383 89531, rowP 89211 80647, rowP 99568 73604, rowP 111076 68660, rowP 123315 65996, rowP 135836 65709, rowP 148184 67809, rowP 159906 72220, rowP 170576 78780, rowP 179802 87250, rowP 187249 97321, rowP 192643 108624, rowP 195789 120748, rowP 196571 133248, rowP 194961 145669, rowP 191017 157557, rowP 184884 168477, rowP 176785 178031, rowP 167017 185870, rowP 155935 191708, rowP 143946 195331, rowP 131486 196606, rowP 119011 195488, rowP 106977 192017, rowP 95822 186321, rowP 85956 178606, rowP 77737 169155, rowP 71466 158313, rowP 67372 146476, rowP 65604 134077, rowP 66228 121567, rowP 69221 109405, rowP 74472 98034, rowP 81791 87870, rowP 90909 79284, rowP 101495 72589, rowP 113160 68031, rowP 125480 65774, rowP 138005 65903, rowP 150276 68412, rowP 161845 73210, rowP 172291 80121, rowP 181231 88893, rowP 188339 99206, rowP 193355 110682]⟩
def rowsW_row19 : TRow := ⟨2, [rowP 195311 144041, rowP 191474 156498, rowP 185247 167949, rowP 176878 177941, rowP 166696 186079, rowP 155105 192042, rowP 142563 195592, rowP 129567 196590, rowP 116631 194997, rowP 104265 190874, rowP 92960 184387, rowP 83163 175790, rowP 75260 165424, rowP 69566 153699, rowP 66304 141080, rowP 65605 128064, rowP 67495 115167, rowP 71900 102900, rowP 78645 91747, rowP 87465 82149, rowP 98009 74487, rowP 109861 69063, rowP 122553 66092, rowP 135581 65691, rowP 148431 67876, rowP 160594 72562, rowP 171589 79562, rowP 180982 88599, rowP 188400 99316, rowP 193551 111290, rowP 196230 124046, rowP 196331 137080, rowP 193852 149877, rowP 188888 161929, rowP 181638 172761, rowP 172387 181944, rowP 161502 189114, rowP 149414 193988, rowP 136599 196374, rowP 123567 196176, rowP 110830 193403, rowP 98895 188165, rowP 88233 180668, rowP 79265 171209, rowP 72346 160162, rowP 67750 147965, rowP 65659 135099, rowP 66156 122074, rowP 69221 109405, rowP 74732 97593, rowP 82472 87106, rowP 92134 78357, rowP 103336 71694, rowP 115636 67379, rowP 128546 65584, rowP 141556 66380, rowP 154152 69734, rowP 165834 75515, rowP 176141 83493, rowP 184666 93354, rowP 191070 104706, rowP 195101 117102, rowP 196600 130050, rowP 195506 143038]⟩
def rowsW_row20 : TRow := ⟨2, [rowP 195208 144543, rowP 191069 157439, rowP 184368 169209, rowP 175391 179350, rowP 164521 187429, rowP 152222 193101, rowP 139020 196124, rowP 125478 196368, rowP 112175 193824, rowP 99680 188600, rowP 88525 180919, rowP 79187 171109, rowP 72065 159588, rowP 67463 146850, rowP 65578 133438, rowP 66490 119925, rowP 70161 106888, rowP 76432 94884, rowP 85038 84426, rowP 95609 75959, rowP 107695 69847, rowP 120779 66349, rowP 134303 65615, rowP 147689 67677, rowP 160365 72447, rowP 171790 79720, rowP 181476 89187, rowP 189009 100442, rowP 194068 113006, rowP 196437 126341, rowP 196013 139878, rowP 192816 153039, rowP 186982 165262, rowP 178760 176024, rowP 168501 184867, rowP 156644 191412, rowP 143695 195380, rowP 130206 196602, rowP 116754 195025, rowP 103914 190716, rowP 92234 183860, rowP 82212 174749, rowP 74278 163773, rowP 68768 151401, rowP 65920 138160, rowP 65854 124616, rowP 68574 111348, rowP 73963 98923, rowP 81791 87870, rowP 91723 78663, rowP 103336 71694, rowP 116134 67261, rowP 129570 65553, rowP 143069 66643, rowP 156057 70485, rowP 167977 76915, rowP 178321 85658, rowP 186647 96340, rowP 192600 108505, rowP 195925 121635, rowP 196479 135167, rowP 194241 148525, rowP 189304 161137, rowP 181881 172465]⟩
def rowsW_row21 : TRow := ⟨2, [rowP 195101 145043, rowP 190650 158373, rowP 183460 170447, rowP 173861 180711, rowP 162294 188692, rowP 149292 194024, rowP 135452 196461, rowP 121411 195892, rowP 107813 192342, rowP 95286 185974, rowP 84403 177083, rowP 75667 166076, rowP 69478 153459, rowP 66121 139813, rowP 65751 125765, rowP 68384 111961, rowP 73899 99035, rowP 82044 87583, rowP 92442 78130, rowP 104617 71112, rowP 118008 66851, rowP 132000 65542, rowP 145950 67247, rowP 159215 71886, rowP 171186 79247, rowP 181312 88990, rowP 189129 100669, rowP 194276 113745, rowP 196516 127618, rowP 195748 141650, rowP 192006 155196, rowP 185462 167632, rowP 176417 178387, rowP 165287 186967, rowP 152584 192976, rowP 138891 196139, rowP 124839 196311, rowP 111074 193482, rowP 98228 187784, rowP 86893 179478, rowP 77588 168946, rowP 70743 156673, rowP 66672 143223, rowP 65562 129214, rowP 67464 115290, rowP 72291 102092, rowP 79820 90227, rowP 89706 80239, rowP 101495 72589, rowP 114643 67628, rowP 128546 65584, rowP 142566 66551, rowP 156057 70485, rowP 168399 77205, rowP 179025 86401, rowP 187446 97652, rowP 193275 110439, rowP 196244 124175, rowP 196216 138228, rowP 193192 151951, rowP 187313 164715, rowP 178847 175932, rowP 168185 185086, rowP 155816 191757]⟩
def rowsW_row22 : TRow := ⟨3, [rowP 194990 145543, rowP 190216 159300, rowP 182523 171664, rowP 172289 182023, rowP 160020 189867, rowP 146322 194808, rowP 131871 196603, rowP 117381 195162, rowP 103566 190556, rowP 91110 183014, rowP 80626 172907, rowP 72633 160735, rowP 67525 147099, rowP 65555 132671, rowP 66819 118164, rowP 71256 104294, rowP 78645 91747, rowP 88623 81141, rowP 100697 73000, rowP 114270 67726, rowP 128673 65579, rowP 143194 66666, rowP 157117 70933, rowP 169754 78169, rowP 180481 88017, rowP 188768 99990, rowP 194207 113498, rowP 196529 127874, rowP 195620 142407, rowP 191523 156381, rowP 184442 169105, rowP 174726 179952, rowP 162854 188385, rowP 149414 193988, rowP 135068 196486, rowP 120524 195753, rowP 106501 191827, rowP 93692 184902, rowP 82728 175319, rowP 74150 163551, rowP 68383 150180, rowP 65711 135865, rowP 66266 121314, rowP 70020 107245, rowP 76789 94351, rowP 86237 83271, rowP 97900 74551, rowP 111199 68621, rowP 125480 65774, rowP 140037 66152, rowP 154152 69734, rowP 167127 76345, rowP 178321 85658, rowP 187183 97212, rowP 193275 110439, rowP 196295 124684, rowP 196096 139245, rowP 192686 153401, rowP 186234 166456, rowP 177059 177764, rowP 165613 186766, rowP 152462 193018, rowP 138254 196213, rowP 123693 196191]⟩
def rowsW_row23 : TRow := ⟨2, [rowP 194875 146042, rowP 189768 160221, rowP 181557 172859, rowP 170677 183286, rowP 157702 190953, rowP 143319 195453, rowP 128288 196548, rowP 113405 194181, rowP 99455 188477, rowP 87178 179737, rowP 77222 168423, rowP 70113 155135, rowP 66228 140573, rowP 65772 125510, rowP 68769 110740, rowP 75061 97046, rowP 84314 85151, rowP 96041 75684, rowP 109619 69146, rowP 124332 65883, rowP 139402 66067, rowP 154031 69689, rowP 167446 76556, rowP 178937 86307, rowP 187897 98425, rowP 193852 112269, rowP 196487 127107, rowP 195663 142155, rowP 191424 156617, rowP 183993 169728, rowP 173763 180795, rowP 161275 189232, rowP 147191 194594, rowP 132254 196597, rowP 117255 195134, rowP 102986 190284, rowP 90202 182303, rowP 79580 171612, rowP 71680 158778, rowP 66922 144478, rowP 65555 129470, rowP 67653 114546, rowP 73105 100496, rowP 81622 88063, rowP 92754 77904, rowP 105912 70557, rowP 120401 66410, rowP 135454 65682, rowP 150276 68412, rowP 164081 74456, rowP 176141 83493, rowP 185818 95047, rowP 192600 108505, rowP 196128 123157, rowP 196216 138228, rowP 192859 152919, rowP 186234 166456, rowP 176692 178121, rowP 164738 187299, rowP 151004 193503, rowP 136216 196405, rowP 121155 195853, rowP 106619 191875, rowP 93376 184681]⟩
def rowsW_row24 : TRow := ⟨2, [rowP 194756 146540, rowP 189305 161135, rowP 180564 174030, rowP 169026 184498, rowP 155343 191947, rowP 140289 195956, rowP 124713 196298, rowP 109497 192955, rowP 95500 186114, rowP 83514 176163, rowP 74214 163663, rowP 68128 149322, rowP 65599 133950, rowP 66769 118415, rowP 71573 103595, rowP 79740 90328, rowP 90807 79363, rowP 104150 71321, rowP 119013 66654, rowP 134559 65628, rowP 149907 68301, rowP 164191 74520, rowP 176603 83935, rowP 186442 96014, rowP 193153 110074, rowP 196355 125320, rowP 195868 140892, rowP 191719 155908, rowP 184143 169521, rowP 173568 180961, rowP 160592 189582, rowP 145947 194897, rowP 130462 196605, rowP 115011 194609, rowP 100468 189023, rowP 87654 180162, rowP 77294 168527, rowP 69973 154776, rowP 66104 139685, rowP 65907 124107, rowP 69392 108923, rowP 76362 94990, rowP 86425 83096, rowP 99010 73914, rowP 113407 67961, rowP 128802 65575, rowP 144325 66890, rowP 159100 71832, rowP 172291 80121, rowP 183152 91290, rowP 191070 104706, rowP 195598 119613, rowP 196479 135167, rowP 193665 150490, rowP 187313 164715, rowP 177783 177039, rowP 165613 186766, rowP 151491 193345, rowP 136216 196405, rowP 120649 195773, rowP 105672 191485, rowP 92130 183783, rowP 80789 173102, rowP 72289 160046]⟩
def rowsW_row25 : TRow := ⟨2, [rowP 194633 147037, rowP 188828 162041, rowP 179544 175178, rowP 167338 185658, rowP 152947 192849, rowP 137238 196317, rowP 121157 195853, rowP 105674 191486, rowP 91721 183479, rowP 80140 172313, rowP 71627 158663, rowP 66696 143350, rowP 65644 127297, rowP 68535 111472, rowP 75194 96827, rowP 85220 84246, rowP 98009 74487, rowP 112790 68137, rowP 128673 65579, rowP 144700 66968, rowP 159906 72220, rowP 173375 81018, rowP 184294 92831, rowP 192007 106949, rowP 196047 122521, rowP 196173 138608, rowP 192375 154241, rowP 184884 168477, rowP 174150 180460, rowP 160820 189467, rowP 145698 194955, rowP 129694 196593, rowP 113773 194283, rowP 98895 188165, rowP 85956 178606, rowP 75735 166183, rowP 68848 151644, rowP 65711 135865, rowP 66512 119798, rowP 71204 104410, rowP 79503 90629, rowP 90909 79284, rowP 104735 71060, rowP 120149 66452, rowP 136220 65738, rowP 151981 68961, rowP 166483 75926, rowP 178850 86214, rowP 188339 99206, rowP 194376 114117, rowP 196600 130050, rowP 194874 146044, rowP 189304 161137, rowP 180225 174417, rowP 168185 185086, rowP 153908 192500, rowP 138254 196213, rowP 122168 196000, rowP 106619 191875, rowP 92543 184086, rowP 80789 173102, rowP 72064 159586, rowP 66895 144352, rowP 65593 128317]⟩
def rowsW_row26 : TRow := ⟨2, [rowP 194506 147533, rowP 188338 162939, rowP 178497 176302, rowP 165615 186765, rowP 150518 193656, rowP 134174 196534, rowP 117631 195215, rowP 101950 189782, rowP 88137 180585, rowP 77076 168213, rowP 69478 153459, rowP 65829 137270, rowP 66364 120683, rowP 71048 104762, rowP 79581 90529, rowP 91416 78895, rowP 105793 70607, rowP 121792 66196, rowP 138385 65945, rowP 154510 69870, rowP 169131 77720, rowP 181312 88990, rowP 190272 102959, rowP 195435 118731, rowP 196471 135294, rowP 193314 151586, rowP 186165 166563, rowP 175484 179264, rowP 161955 188874, rowP 146445 194779, rowP 129950 196598, rowP 113527 194215, rowP 98228 187784, rowP 85036 177716, rowP 74795 164657, rowP 68164 149444, rowP 65565 133053, rowP 67168 116536, rowP 72868 100950, rowP 82300 87296, rowP 94860 76448, rowP 109741 69104, rowP 125991 65733, rowP 142566 66551, rowP 158404 71507, rowP 172489 80282, rowP 183919 92314, rowP 191960 106832, rowP 196096 122903, rowP 196063 139498, rowP 191863 155553, rowP 183764 170038, rowP 172287 182025, rowP 158167 190744, rowP 142309 195637, rowP 125731 196390, rowP 109495 192954, rowP 94643 185550, rowP 82126 174653, rowP 72749 160961, rowP 67111 145353, rowP 65574 128829, rowP 68237 112449, rowP 74929 97263]⟩
def rowsW_row27 : TRow := ⟨2, [rowP 194376 148028, rowP 187833 163830, rowP 177424 177401, rowP 163858 187817, rowP 148059 194368, rowP 131103 196607, rowP 114145 194384, rowP 98340 187848, rowP 84764 177446, rowP 74342 163885, rowP 67784 148090, rowP 65536 131135, rowP 67751 114176, rowP 74279 98368, rowP 84675 84787, rowP 98230 74358, rowP 114023 67792, rowP 130976 65536, rowP 147936 67743, rowP 163748 74263, rowP 177334 84652, rowP 187769 98203, rowP 194343 113992, rowP 196607 130945, rowP 194408 147906, rowP 187896 163720, rowP 177513 177311, rowP 163968 187753, rowP 148181 194335, rowP 131230 196607, rowP 114268 194417, rowP 98450 187912, rowP 84854 177536, rowP 74406 163995, rowP 67817 148212, rowP 65536 131262, rowP 67718 114298, rowP 74216 98478, rowP 84585 84877, rowP 98121 74422, rowP 113900 67825, rowP 130850 65536, rowP 147814 67710, rowP 163638 74200, rowP 177244 84563, rowP 187705 98093, rowP 194310 113870, rowP 196607 130818, rowP 194441 147783, rowP 187959 163610, rowP 177603 177221, rowP 164077 187689, rowP 148304 194301, rowP 131357 196607, rowP 114390 194449, rowP 98560 187975, rowP 84944 177625, rowP 74470 164105, rowP 67850 148334, rowP 65536 131389, rowP 67686 114421, rowP 74153 98588, rowP 84496 84967, rowP 98011 74486]⟩
def rowsW_row28 : TRow := ⟨2, [rowP 194241 148522, rowP 187314 164713, rowP 176325 178475, rowP 162069 188813, rowP 145574 194983, rowP 128032 196537, rowP 110710 193364, rowP 94858 185693, rowP 81621 174078, rowP 71954 159358, rowP 66557 142595, rowP 65817 125000, rowP 69790 107843, rowP 78188 92364, rowP 90404 79679, rowP 105557 70706, rowP 122553 66092, rowP 140163 66169, rowP 157117 70933, rowP 172190 80040, rowP 184294 92831, rowP 192555 108384, rowP 196377 125575, rowP 195482 143163, rowP 189937 159878, rowP 180141 174512, rowP 166802 186010, rowP 150883 193541, rowP 133533 196561, rowP 116006 194852, rowP 99566 188538, rowP 85402 178074, rowP 74535 164216, rowP 67750 147965, rowP 65538 130494, rowP 68058 113064, rowP 75128 96935, rowP 86237 83271, rowP 100584 73059, rowP 117133 67035, rowP 134688 65635, rowP 151981 68961, rowP 167765 76771, rowP 180900 88502, rowP 190436 103308, rowP 195686 120117, rowP 196270 137718, rowP 192146 154839, rowP 183612 170244, rowP 171284 182820, rowP 156053 191660, rowP 139017 196124, rowP 121408 195891, rowP 104497 190978, rowP 89505 181739, rowP 77514 168841, rowP 69390 153216, rowP 65720 135992, rowP 66770 118413, rowP 72462 101747, rowP 82387 87200, rowP 95826 75820, rowP 111811 68430, rowP 129187 65563]⟩
def rowsW_row29 : TRow := ⟨2, [rowP 194103 149015, rowP 186781 165588, rowP 175202 179522, rowP 160250 189754, rowP 143067 195500, rowP 124968 196323, rowP 107335 192158, rowP 91517 183325, rowP 78721 170498, rowP 69927 154658, rowP 65806 137015, rowP 66672 118918, rowP 72461 101750, rowP 82729 86822, rowP 96692 75277, rowP 113282 67996, rowP 131232 65536, rowP 149170 68084, rowP 165724 75447, rowP 179630 87060, rowP 189825 102038, rowP 195530 119234, rowP 196307 137335, rowP 192100 154957, rowP 183227 170754, rowP 170369 183518, rowP 154507 192274, rowP 136855 196352, rowP 118760 195441, rowP 101606 189610, rowP 86704 179305, rowP 75193 165314, rowP 67953 148706, rowP 65536 130750, rowP 68129 112818, rowP 75532 96282, rowP 87180 82405, rowP 102182 72247, rowP 119392 66585, rowP 137495 65851, rowP 155107 70102, rowP 170882 79013, rowP 183615 91903, rowP 192331 107786, rowP 196366 125449, rowP 195410 143541, rowP 189537 160681, rowP 179196 175557, rowP 165177 187034, rowP 148551 194234, rowP 130589 196606, rowP 112664 193969, rowP 96146 186526, rowP 82297 174844, rowP 72176 159817, rowP 66556 142592, rowP 65867 124488, rowP 70161 106886, rowP 79111 91133, rowP 92032 78432, rowP 107936 69755, rowP 125609 65764, rowP 143699 66764, rowP 160824 72679]⟩
def rowsW_row30 : TRow := ⟨3, [rowP 193961 149507, rowP 186235 166454, rowP 174054 180543, rowP 158402 190637, rowP 140542 195920, rowP 121917 195965, rowP 104032 190769, rowP 88330 180752, rowP 76081 166723, rowP 68273 149814, rowP 65536 131391, rowP 68093 112942, rowP 75736 95958, rowP 87848 81810, rowP 103451 71640, rowP 121285 66270, rowP 139909 66134, rowP 157820 71243, rowP 173570 81183, rowP 185888 95153, rowP 193778 112024, rowP 196604 130433, rowP 194138 148893, rowP 186578 165915, rowP 174534 180122, rowP 158981 190368, rowP 141174 195824, rowP 122550 196051, rowP 104615 191030, rowP 88817 181166, rowP 76431 167257, rowP 68458 150425, rowP 65543 132030, rowP 67919 113557, rowP 75396 96499, rowP 87370 82234, rowP 102873 71912, rowP 120654 66369, rowP 139276 66051, rowP 157235 70985, rowP 173082 80771, rowP 185535 94620, rowP 193590 111413, rowP 196595 129794, rowP 194308 148278, rowP 186915 165372, rowP 175011 179696, rowP 159558 190093, rowP 141804 195723, rowP 123184 196131, rowP 105201 191285, rowP 89307 181576, rowP 76786 167788, rowP 68650 151034, rowP 65555 132668, rowP 67751 114174, rowP 75062 97044, rowP 86896 82662, rowP 102298 72190, rowP 120024 66473, rowP 138642 65974, rowP 156648 70733, rowP 172589 80364, rowP 185177 94091]⟩
def rowsW_row31 : TRow := ⟨2, [rowP 193815 149998, rowP 185676 167312, rowP 172883 181537, rowP 156527 191462, rowP 138002 196240, rowP 118887 195465, rowP 100809 189202, rowP 85311 177986, rowP 73712 162771, rowP 67001 144855, rowP 65751 125765, rowP 70067 107126, rowP 79581 90529, rowP 93484 77386, rowP 110589 68818, rowP 129441 65556, rowP 148431 67876, rowP 165942 75582, rowP 180481 88017, rowP 190809 104121, rowP 196047 122521, rowP 195748 141650, rowP 189937 159878, rowP 179110 175650, rowP 164189 187624, rowP 146445 194779, rowP 127392 196504, rowP 108652 192653, rowP 91823 183555, rowP 78338 169984, rowP 69347 153097, rowP 65617 134332, rowP 67464 115290, rowP 74732 97593, rowP 86801 82749, rowP 102642 72023, rowP 120907 66329, rowP 140037 66152, rowP 158404 71507, rowP 174441 81939, rowP 186783 96557, rowP 194376 114117, rowP 196575 133122, rowP 193192 151951, rowP 184515 169002, rowP 171284 182820, rowP 154626 192228, rowP 135960 196425, rowP 116878 195052, rowP 99006 188227, rowP 83866 176531, rowP 72749 160961, rowP 66602 142844, rowP 65949 123724, rowP 70845 105230, rowP 80875 88938, rowP 95181 76237, rowP 112547 68208, rowP 131491 65537, rowP 150399 68450, rowP 167660 76700, rowP 181803 89584, rowP 191623 106003, rowP 196283 124558]⟩
def rowsW_row32 : TRow := ⟨2, [rowP 193665 150488, rowP 185103 168160, rowP 171689 182503, rowP 154628 192228, rowP 135452 196461, rowP 115883 194823, rowP 97677 187461, rowP 82470 175036, rowP 71627 158663, rowP 66121 139813, rowP 66447 120178, rowP 72576 101521, rowP 83957 85517, rowP 99568 73604, rowP 118008 66851, rowP 137621 65864, rowP 156646 70732, rowP 173375 81018, rowP 186305 95798, rowP 194276 113745, rowP 196571 133248, rowP 192986 152556, rowP 183841 169935, rowP 169958 183824, rowP 152584 192976, rowP 133278 196570, rowP 113773 194283, rowP 95822 186321, rowP 81036 173397, rowP 70743 156673, rowP 65867 137651, rowP 66845 118037, rowP 73590 99594, rowP 85496 83977, rowP 101495 72589, rowP 120149 66452, rowP 139784 66117, rowP 158636 71614, rowP 175014 82450, rowP 187446 97652, rowP 194816 115854, rowP 196463 135423, rowP 192238 154601, rowP 182521 171666, rowP 168185 185086, rowP 150516 193657, rowP 131101 196607, rowP 111683 193674, rowP 94007 185119, rowP 79658 171712, rowP 69926 154655, rowP 65684 135481, rowP 67313 115911, rowP 74667 97702, rowP 87085 82490, rowP 103453 71639, rowP 122301 66125, rowP 141936 66442, rowP 160596 72563, rowP 176605 83937, rowP 188525 99543, rowP 195287 117980, rowP 196282 137592, rowP 191423 156619]⟩
def rowsW_row33 : TRow := ⟨3, [rowP 193512 150976, rowP 184517 169000, rowP 170472 183441, rowP 152706 192934, rowP 132895 196582, rowP 112912 194041, rowP 94645 185551, rowP 79819 171914, rowP 69835 154419, rowP 65637 134717, rowP 67621 114671, rowP 75599 96175, rowP 88818 80975, rowP 106030 70509, rowP 125607 65764, rowP 145700 67189, rowP 164411 74650, rowP 179973 87441, rowP 190914 104354, rowP 196202 123792, rowP 195336 143917, rowP 188399 162829, rowP 176046 178740, rowP 159443 190148, rowP 140161 195974, rowP 120019 195669, rowP 100922 189261, rowP 84673 177355, rowP 72808 161076, rowP 66447 141963, rowP 66192 121821, rowP 72066 102552, rowP 83515 85979, rowP 99457 73665, rowP 118386 66775, rowP 138513 65959, rowP 157938 71295, rowP 174824 82279, rowP 187576 97872, rowP 194990 116602, rowP 196365 136699, rowP 191572 156264, rowP 181063 173449, rowP 165830 186631, rowP 147314 194563, rowP 127263 196497, rowP 107572 192249, rowP 90101 182222, rowP 76501 167363, rowP 68057 149074, rowP 65566 129085, rowP 69263 109283, rowP 78801 91540, rowP 93276 77532, rowP 111323 68582, rowP 131235 65536, rowP 151131 68681, rowP 169133 77721, rowP 183539 91801, rowP 192987 109591, rowP 196586 129411, rowP 193996 149388, rowP 185460 167634, rowP 171787 182426]⟩
def rowsW_row34 : TRow := ⟨3, [rowP 193354 151463, rowP 183918 169830, rowP 169234 184350, rowP 150762 193579, rowP 130335 196603, rowP 109981 193121, rowP 91721 183479, rowP 77368 168633, rowP 68346 150059, rowP 65552 129599, rowP 69263 109286, rowP 79110 91135, rowP 94115 76949, rowP 112790 68137, rowP 133280 65573, rowP 153550 69511, rowP 171589 79562, rowP 185605 94726, rowP 194207 113498, rowP 196541 134016, rowP 192375 154241, rowP 182123 172165, rowP 166802 186010, rowP 147934 194401, rowP 127392 196504, rowP 107215 192111, rowP 89407 181658, rowP 75735 166183, rowP 67557 147222, rowP 65684 126657, rowP 70304 106531, rowP 80956 88841, rowP 96584 75344, rowP 115636 67379, rowP 136220 65738, rowP 156293 70583, rowP 173862 81434, rowP 187183 97212, rowP 194933 116352, rowP 196343 136954, rowP 191273 156971, rowP 180225 174417, rowP 164298 187560, rowP 145072 195095, rowP 124456 196273, rowP 104497 190978, rowP 87176 179735, rowP 74213 163661, rowP 66895 144352, rowP 65949 123724, rowP 71468 103826, rowP 82904 86632, rowP 99122 73851, rowP 118513 66750, rowP 139150 66035, rowP 158985 71777, rowP 176049 83406, rowP 188648 99767, rowP 195530 119236, rowP 196013 139880, rowP 190048 159650, rowP 178228 176582, rowP 161727 188996, rowP 142182 195659]⟩
def rowsW_row35 : TRow := ⟨3, [rowP 193193 151949, rowP 183306 170651, rowP 167975 185229, rowP 148800 194164, rowP 127777 196525, rowP 107097 192065, rowP 88915 181250, rowP 75127 165206, rowP 67167 145605, rowP 65867 124490, rowP 71361 104061, rowP 83076 86446, rowP 99793 73481, rowP 119769 66517, rowP 140923 66280, rowP 161050 72794, rowP 178054 85381, rowP 190161 102728, rowP 196112 123029, rowP 195286 144168, rowP 187768 163942, rowP 174343 180291, rowP 156408 191512, rowP 135834 196434, rowP 114763 194546, rowP 95392 186044, rowP 79738 171813, rowP 69434 153337, rowP 65552 132542, rowP 68497 111593, rowP 77963 92673, rowP 92962 77755, rowP 111933 68392, rowP 132897 65561, rowP 153672 69556, rowP 172091 79960, rowP 186237 95691, rowP 194634 115108, rowP 196407 136189, rowP 191373 156736, rowP 180056 174609, rowP 163634 187946, rowP 143819 195356, rowP 122676 196068, rowP 102408 190007, rowP 85126 177805, rowP 72632 160733, rowP 66228 140571, rowP 66580 119419, rowP 73652 99481, rowP 86707 82835, rowP 104385 71215, rowP 124844 65832, rowP 145952 67247, rowP 165509 75313, rowP 181478 89189, rowP 192194 107428, rowP 196542 128132, rowP 194067 149142, rowP 185028 168269, rowP 170367 183520, rowP 151612 193305, rowP 130716 196607, rowP 109857 193079]⟩
def rowsW_row36 : TRow := ⟨3, [rowP 193028 152434, rowP 182681 171463, rowP 166696 186079, rowP 146820 194687, rowP 125223 196346, rowP 104265 190874, rowP 86236 178870, rowP 73104 161645, rowP 66304 141080, rowP 66579 119421, rowP 73899 99035, rowP 87465 82149, rowP 105793 70607, rowP 126883 65669, rowP 148431 67876, rowP 168082 76986, rowP 183690 92004, rowP 193551 111290, rowP 196586 132736, rowP 192465 154001, rowP 181638 172761, rowP 165287 186967, rowP 145198 195067, rowP 123567 196176, rowP 102755 190174, rowP 85036 177716, rowP 72346 160162, rowP 66071 139431, rowP 66896 117786, rowP 74732 97593, rowP 88722 81057, rowP 107338 69984, rowP 128546 65584, rowP 150031 68338, rowP 169444 77944, rowP 184666 93354, rowP 194033 112884, rowP 196523 134400, rowP 191863 155553, rowP 180562 174032, rowP 163856 187818, rowP 143568 195405, rowP 121915 195965, rowP 101262 189436, rowP 83866 176531, rowP 71626 158661, rowP 65879 137777, rowP 67254 116160, rowP 75600 96173, rowP 90006 79997, rowP 108897 69401, rowP 130211 65541, rowP 151618 68840, rowP 170781 78936, rowP 185607 94728, rowP 194475 114489, rowP 196417 136062, rowP 191221 157090, rowP 179455 175276, rowP 162404 188633, rowP 141929 195702, rowP 120269 195711, rowP 99789 188659, rowP 82726 175317]⟩
def rowsW_row37 : TRow := ⟨3, [rowP 192859 152917, rowP 182043 172264, rowP 165397 186899, rowP 144824 195148, rowP 122678 196068, rowP 101492 189553, rowP 83690 176348, rowP 71308 157964, rowP 65761 136505, rowP 67685 114423, rowP 76860 94246, rowP 92236 78282, rowP 112054 68355, rowP 134047 65603, rowP 155700 70339, rowP 174536 82023, rowP 188400 99316, rowP 195707 120243, rowP 195620 142407, rowP 188149 163276, rowP 174150 180460, rowP 155223 191995, rowP 133533 196561, rowP 111562 193636, rowP 91823 183555, rowP 76573 167470, rowP 67557 147222, rowP 65806 125126, rowP 71520 103710, rowP 84047 85424, rowP 101952 72360, rowP 123189 66011, rowP 145327 67105, rowP 165834 75515, rowP 182365 90280, rowP 193029 109711, rowP 196605 131586, rowP 192686 153401, rowP 181719 172663, rowP 164958 187167, rowP 144321 195254, rowP 122168 196000, rowP 101034 189319, rowP 83336 175975, rowP 71098 157495, rowP 65720 135992, rowP 67818 113926, rowP 77151 93822, rowP 92651 77979, rowP 112547 68208, rowP 134561 65628, rowP 156176 70535, rowP 174920 82365, rowP 188648 99767, rowP 195790 120750, rowP 195529 142914, rowP 187895 163722, rowP 173761 180796, rowP 154744 192183, rowP 133019 196579, rowP 111072 193481, rowP 91412 183245, rowP 76289 167041, rowP 67432 146723]⟩
def rowsW_row38 : TRow := ⟨3, [rowP 192687 153399, rowP 181394 173056, rowP 164079 187688, rowP 142815 195547, rowP 120146 195690, rowP 98785 188102, rowP 81286 173691, rowP 69744 154179, rowP 65541 131903, rowP 69178 109527, rowP 80221 89729, rowP 97348 74878, rowP 118511 66751, rowP 141176 66319, rowP 162632 73636, rowP 180312 87824, rowP 192100 107188, rowP 196586 129409, rowP 193233 151829, rowP 182442 171765, rowP 165505 186833, rowP 144447 195228, rowP 121789 195947, rowP 100242 188903, rowP 82383 174940, rowP 70350 155728, rowP 65583 133565, rowP 68651 111104, rowP 79188 91033, rowP 95933 75752, rowP 116883 67090, rowP 139530 66084, rowP 161165 72853, rowP 179199 86589, rowP 191475 105647, rowP 196523 127747, rowP 193740 150245, rowP 183458 170449, rowP 166909 185941, rowP 146071 194868, rowP 123438 196161, rowP 101719 189667, rowP 83512 176161, rowP 70996 157260, rowP 65667 135226, rowP 68165 112694, rowP 78189 92362, rowP 94541 76661, rowP 115264 67470, rowP 137878 65890, rowP 159678 72109, rowP 178055 85382, rowP 190810 104123, rowP 196418 126088, rowP 194206 148649, rowP 184441 169107, rowP 168289 185014, rowP 147684 194467, rowP 125092 196334, rowP 103215 190393, rowP 84671 177353, rowP 71679 158776, rowP 65794 136884, rowP 67719 114296]⟩
def rowsW_row39 : TRow := ⟨3, [rowP 192510 153880, rowP 180731 173837, rowP 162743 188446, rowP 140795 195882, rowP 117631 195215, rowP 96148 186527, rowP 79031 170906, rowP 68421 150304, rowP 65644 127297, rowP 71048 104762, rowP 83957 85517, rowP 102757 71968, rowP 125097 65808, rowP 148184 67809, rowP 169131 77720, rowP 185320 94301, rowP 194726 115480, rowP 196173 138608, rowP 189480 160794, rowP 175484 179264, rowP 155935 191708, rowP 133278 196570, rowP 110344 193243, rowP 90002 182143, rowP 74795 164657, rowP 66625 142971, rowP 66512 119798, rowP 74472 98034, rowP 89508 80401, rowP 109741 69104, rowP 132641 65554, rowP 155345 70197, rowP 175014 82450, rowP 189188 100783, rowP 196096 122903, rowP 194874 146044, rowP 185674 167314, rowP 169647 184051, rowP 148797 194165, rowP 125731 196390, rowP 103332 190447, rowP 84402 177081, rowP 71307 157962, rowP 65684 135481, rowP 68237 112449, rowP 78647 91745, rowP 95611 75958, rowP 117009 67062, rowP 140165 66169, rowP 162185 73392, rowP 180314 87826, rowP 192286 107667, rowP 196604 130435, rowP 192729 153282, rowP 181144 173352, rowP 163299 188136, rowP 141424 195785, rowP 118255 195342, rowP 96688 186863, rowP 79420 171409, rowP 68611 150911, rowP 65611 127933, rowP 70796 105347, rowP 83517 85977]⟩
def rowsW_row40 : TRow := ⟨4, [rowP 192330 154359, rowP 180057 174607, rowP 161390 189173, rowP 138765 196154, rowP 115137 194641, rowP 93588 184830, rowP 76931 168001, rowP 67342 146353, rowP 66071 122710, rowP 73285 100158, rowP 88041 81641, rowP 108414 69577, rowP 131744 65539, rowP 154987 70055, rowP 175108 82535, rowP 189481 101351, rowP 196230 124046, rowP 194474 147658, rowP 184442 169105, rowP 167444 185588, rowP 145698 194955, rowP 122043 195983, rowP 99566 188538, rowP 81202 173592, rowP 69347 153097, rowP 65549 129726, rowP 70304 106531, rowP 82990 86539, rowP 101952 72360, rowP 124716 65844, rowP 148308 67843, rowP 169651 78094, rowP 185958 95261, rowP 195101 117102, rowP 195886 140766, rowP 188211 163165, rowP 173078 181375, rowP 152462 193018, rowP 129053 196576, rowP 105908 191584, rowP 86048 178693, rowP 72064 159586, rowP 65783 136757, rowP 68023 113186, rowP 78493 91950, rowP 95826 75820, rowP 117760 66902, rowP 141431 66359, rowP 163750 74264, rowP 181803 89584, rowP 193235 110318, rowP 196552 133762, rowP 191323 156855, rowP 178228 176582, rowP 158979 190369, rowP 136087 196415, rowP 112540 193933, rowP 91412 183245, rowP 75461 165747, rowP 66768 143723, rowP 66469 120048, rowP 74603 97812, rowP 90107 79916, rowP 110958 68698]⟩
def rowsW_row41 : TRow := ⟨5, [rowP 192147 154837, rowP 179371 175367, rowP 160020 189867, rowP 136728 196363, rowP 112666 193970, rowP 91110 183014, rowP 74994 164987, rowP 66512 142343, rowP 66819 118164, rowP 75874 95742, rowP 92442 78130, rowP 114270 67726, rowP 138385 65945, rowP 161504 73030, rowP 180481 88017, rowP 192731 108865, rowP 196586 132736, rowP 191523 156381, rowP 178230 176580, rowP 158517 190584, rowP 135068 196486, rowP 111074 193482, rowP 89803 181982, rowP 74150 163551, rowP 66246 140699, rowP 67168 116536, rowP 76789 94351, rowP 93800 77166, rowP 115885 67319, rowP 140037 66152, rowP 162969 73822, rowP 181559 89286, rowP 193275 110439, rowP 196523 134400, rowP 190861 157909, rowP 177059 177764, rowP 156996 191262, rowP 133404 196566, rowP 109495 192954, rowP 88523 180917, rowP 73343 162095, rowP 66023 139049, rowP 67558 114917, rowP 77739 92984, rowP 95181 76237, rowP 117509 66954, rowP 141684 66400, rowP 164413 74651, rowP 182604 90582, rowP 193779 112026, rowP 196417 136062, rowP 190159 159419, rowP 175858 178917, rowP 155459 191901, rowP 131740 196604, rowP 107930 192386, rowP 87270 179820, rowP 72574 160618, rowP 65841 137394, rowP 67989 113308, rowP 78724 91642, rowP 96586 75342, rowP 119143 66630, rowP 143323 66691]⟩
def rowsW_row42 : TRow := ⟨5, [rowP 191959 155314, rowP 178673 176117, rowP 158634 190530, rowP 134685 196508, rowP 110224 193203, rowP 88720 181085, rowP 73224 161871, rowP 65934 138288, rowP 67885 113682, rowP 78799 91542, rowP 97129 75010, rowP 120274 66431, rowP 144950 67022, rowP 167658 76699, rowP 185176 94089, rowP 195018 116726, rowP 195789 141397, rowP 187379 164604, rowP 170981 183054, rowP 148922 194130, rowP 124330 196260, rowP 100695 189142, rowP 81369 173787, rowP 69094 152372, rowP 65611 127935, rowP 71414 103943, rowP 85680 83800, rowP 106386 70362, rowP 130594 65537, rowP 154869 70009, rowP 175768 83143, rowP 190327 103076, rowP 196480 126980, rowP 193354 151465, rowP 181392 173057, rowP 162292 188693, rowP 138763 196155, rowP 114143 194383, rowP 91924 183631, rowP 75259 165422, rowP 66512 142340, rowP 66922 117660, rowP 76434 94882, rowP 93696 77238, rowP 116260 67231, rowP 140925 66281, rowP 164193 74521, rowP 182762 90784, rowP 193998 112762, rowP 196307 137337, rowP 189362 161024, rowP 174148 180461, rowP 152823 192892, rowP 128412 196554, rowP 104379 190925, rowP 84132 176806, rowP 70544 156199, rowP 65542 132027, rowP 69837 107720, rowP 82818 86725, rowP 102644 72022, rowP 126504 65695, rowP 151011 68642, rowP 172689 80446]⟩
def rowsW_row43 : TRow := ⟨6, [rowP 191768 155789, rowP 177963 176855, rowP 157233 191159, rowP 132639 196589, rowP 107813 192342, rowP 86423 179045, rowP 71627 158663, rowP 65610 134206, rowP 69263 109286, rowP 82044 87583, rowP 102066 72304, rowP 126372 65704, rowP 151373 68759, rowP 173375 81018, rowP 189129 100669, rowP 196308 124810, rowP 193852 149877, rowP 182123 172165, rowP 162854 188385, rowP 138891 196139, rowP 113773 194283, rowP 91210 183091, rowP 74535 164216, rowP 66209 140445, rowP 67464 115290, rowP 78113 92466, rowP 96584 75344, rowP 120149 66452, rowP 145327 67105, rowP 168399 77205, rowP 185958 95261, rowP 195411 118606, rowP 195361 143793, rowP 185816 167100, rowP 168185 185086, rowP 145072 195095, rowP 119892 195647, rowP 96363 186662, rowP 77960 169466, rowP 67402 146599, rowP 66247 121440, rowP 74667 97702, rowP 91418 78894, rowP 114025 67791, rowP 139150 66035, rowP 163082 73885, rowP 182286 90181, rowP 193926 112516, rowP 196282 137592, rowP 189007 161705, rowP 173175 181293, rowP 151125 193464, rowP 126112 196420, rowP 101833 189723, rowP 81871 174365, rowP 69176 152611, rowP 65623 127677, rowP 71737 103244, rowP 86614 82921, rowP 108057 69709, rowP 132900 65561, rowP 157472 71088, rowP 178145 85475, rowP 191866 106596]⟩
def rowsW_row44 : TRow := ⟨7, [rowP 191573 156262, rowP 177242 177582, rowP 155818 191756, rowP 130591 196606, rowP 105438 191387, rowP 84224 176900, rowP 70207 155372, rowP 65543 130111, rowP 70946 104997, rowP 85587 83889, rowP 107217 70031, rowP 132512 65551, rowP 157586 71139, rowP 178586 85934, rowP 192285 107665, rowP 196579 132992, rowP 190808 158024, rowP 175859 178915, rowP 154029 192455, rowP 128671 196564, rowP 103682 190609, rowP 82901 175507, rowP 69521 153578, rowP 65599 128191, rowP 71736 103246, rowP 86990 82576, rowP 109017 69358, rowP 134432 65622, rowP 159331 71941, rowP 179888 87346, rowP 192945 109469, rowP 196495 134912, rowP 189993 159764, rowP 174438 180207, rowP 152220 193102, rowP 126752 196465, rowP 101948 189781, rowP 81619 174076, rowP 68888 151764, rowP 65711 126273, rowP 72577 101519, rowP 88430 81305, rowP 110835 68738, rowP 136349 65748, rowP 161052 72795, rowP 181149 88796, rowP 193551 111292, rowP 196354 136828, rowP 189127 161478, rowP 172979 181457, rowP 150392 193695, rowP 124837 196310, rowP 100240 188902, rowP 80380 172608, rowP 68308 149933, rowP 65880 124359, rowP 73468 99817, rowP 89907 80077, rowP 112671 68172, rowP 138261 65931, rowP 162747 73699, rowP 182367 90282, rowP 194104 113132, rowP 196157 138739]⟩
def rowsW_row45 : TRow := ⟨8, [rowP 191374 156734, rowP 176510 178298, rowP 154389 192319, rowP 128544 196559, rowP 103102 190340, rowP 82128 174655, rowP 68970 152009, rowP 65730 126020, rowP 72926 100837, rowP 89408 80483, rowP 112544 68209, rowP 138639 65974, rowP 163526 74136, rowP 183229 91391, rowP 194602 114983, rowP 195829 141145, rowP 186713 165698, rowP 168711 184721, rowP 144698 195175, rowP 118508 195392, rowP 94325 185336, rowP 76011 166614, rowP 66490 142215, rowP 67283 116037, rowP 78264 92260, rowP 97679 74681, rowP 122427 66108, rowP 148555 67911, rowP 171891 79801, rowP 188708 99879, rowP 196320 124939, rowP 193511 150978, rowP 180730 173838, rowP 160018 189868, rowP 134683 196508, rowP 108771 192697, rowP 86421 179043, rowP 71202 157729, rowP 65544 132157, rowP 70352 106411, rowP 84857 84604, rowP 106743 70218, rowP 132515 65551, rowP 158055 71349, rowP 179287 86684, rowP 192818 109108, rowP 196487 135041, rowP 189709 160339, rowP 173566 180963, rowP 150637 193619, rowP 124582 196285, rowP 99564 188537, rowP 79578 171611, rowP 67816 148210, rowP 66156 122072, rowP 74864 97371, rowP 92549 78053, rowP 116386 67202, rowP 142568 66552, rowP 166914 76206, rowP 185536 94622, rowP 195460 118860, rowP 195100 145048, rowP 184514 169004]⟩
def rowsW_row46 : TRow := ⟨9, [rowP 191172 157204, rowP 175767 179002, rowP 152947 192849, rowP 126499 196448, rowP 100809 189202, rowP 80140 172313, rowP 67919 148584, rowP 66174 121949, rowP 75194 96827, rowP 93484 77386, rowP 118008 66851, rowP 144700 66968, rowP 169131 77720, rowP 187249 97321, rowP 196047 122521, rowP 194068 149140, rowP 181638 172761, rowP 160820 189467, rowP 135068 196486, rowP 108652 192653, rowP 85956 178606, rowP 70743 156673, rowP 65538 130494, rowP 71204 104410, rowP 86801 82749, rowP 109741 69104, rowP 136220 65738, rowP 161845 73210, rowP 182365 90280, rowP 194376 114117, rowP 195886 140766, rowP 186645 165807, rowP 168185 185086, rowP 143568 195405, rowP 116878 195052, rowP 92543 184086, rowP 74599 164325, rowP 66023 139049, rowP 68237 112449, rowP 80875 88938, rowP 101839 72416, rowP 127652 65625, rowP 154033 69690, rowP 176605 83937, rowP 191623 106003, rowP 196597 132227, rowP 190702 158260, rowP 174915 179782, rowP 151855 193225, rowP 125347 196357, rowP 99789 188659, rowP 79420 171409, rowP 67620 147467, rowP 66345 120806, rowP 75807 95847, rowP 94436 76732, rowP 119143 66630, rowP 145828 67218, rowP 170066 78399, rowP 187835 98317, rowP 196188 123668, rowP 193739 150247, rowP 180895 173646, rowP 159786 189982]⟩
def rowsW_row47 : TRow := ⟨11, [rowP 190966 157673, rowP 175012 179694, rowP 151493 193344, rowP 124458 196273, rowP 98562 187976, rowP 78263 169882, rowP 67056 145105, rowP 66870 117913, rowP 77738 92986, rowP 97788 74616, rowP 123569 65966, rowP 150641 68526, rowP 174344 81853, rowP 190597 103655, rowP 196601 130177, rowP 191323 156853, rowP 175672 179090, rowP 152342 193060, rowP 125349 196357, rowP 99342 188414, rowP 78798 170599, rowP 67253 145978, rowP 66696 118791, rowP 77223 93718, rowP 97021 75076, rowP 122681 66075, rowP 149785 68264, rowP 173668 81267, rowP 190217 102845, rowP 196583 129282, rowP 191670 156028, rowP 176323 178476, rowP 153186 192764, rowP 126241 196429, rowP 100128 188842, rowP 79342 171309, rowP 67463 146848, rowP 66535 119671, rowP 76718 94457, rowP 96259 75546, rowP 121794 66196, rowP 148926 68015, rowP 172984 80690, rowP 189826 102040, rowP 196553 128388, rowP 192005 155198, rowP 176967 177854, rowP 154026 192456, rowP 127134 196489, rowP 100920 189259, rowP 79897 172012, rowP 67684 147715, rowP 66385 120553, rowP 76223 95202, rowP 95504 76027, rowP 120909 66328, rowP 148063 67777, rowP 172292 80122, rowP 189424 101240, rowP 196510 127494, rowP 192329 154364, rowP 177601 177223, rowP 154862 192137, rowP 128028 196537]⟩
def rowsW_row48 : TRow := ⟨14, [rowP 190756 158140, rowP 174247 180375, rowP 150028 193806, rowP 122424 196035, rowP 96365 186663, rowP 76502 167364, rowP 66384 141585, rowP 67817 113929, rowP 80545 89333, rowP 102296 72191, rowP 129185 65563, rowP 156410 70632, rowP 179111 86494, rowP 193234 110316, rowP 196257 137845, rowP 187639 164163, rowP 168921 184573, rowP 143443 195429, rowP 115757 194793, rowP 90805 182778, rowP 73044 161530, rowP 65644 134844, rowP 69928 107483, rowP 85130 84335, rowP 108535 69532, rowP 135965 65718, rowP 162521 73575, rowP 183461 91698, rowP 195046 116852, rowP 195208 144545, rowP 183916 169832, rowP 163189 188198, rowP 136726 196363, rowP 109253 192869, rowP 85677 178340, rowP 70207 155370, rowP 65605 128062, rowP 72693 101290, rowP 90206 79837, rowP 115016 67533, rowP 142693 66574, rowP 168295 77133, rowP 187250 97323, rowP 196173 123540, rowP 193472 151101, rowP 179627 175086, rowP 157113 191212, rowP 129948 196598, rowP 102984 190283, rowP 81035 173395, rowP 68021 148950, rowP 66266 121312, rowP 76083 95417, rowP 95720 75888, rowP 121668 66214, rowP 149296 68121, rowP 173670 81269, rowP 190437 103310, rowP 196603 130308, rowP 191067 157443, rowP 174818 179869, rowP 150758 193581, rowP 123182 196131, rowP 97015 187063]⟩
def rowsW_row49 : TRow := ⟨16, [rowP 190543 158605, rowP 173472 181044, rowP 148553 194233, rowP 120399 195733, rowP 94220 185265, rowP 74862 164768, rowP 65906 138034, rowP 69012 110011, rowP 83603 85887, rowP 106979 70125, rowP 134814 65642, rowP 161957 73270, rowP 183383 91595, rowP 195128 117226, rowP 195018 145420, rowP 183072 170958, rowP 161502 189114, rowP 134301 196528, rowP 106501 191827, rowP 83249 175882, rowP 68848 151644, rowP 65963 123598, rowP 75128 96935, rowP 94647 76590, rowP 120907 66329, rowP 149048 68049, rowP 173862 81434, rowP 190757 104005, rowP 196605 131586, rowP 190325 159071, rowP 173078 181375, rowP 148057 194368, rowP 119892 195647, rowP 93796 184974, rowP 74599 164325, rowP 65854 137522, rowP 69179 109525, rowP 83959 85516, rowP 107458 69937, rowP 135328 65674, rowP 162410 73514, rowP 183692 92006, rowP 195235 117729, rowP 194903 145921, rowP 182757 171365, rowP 161046 189351, rowP 133787 196551, rowP 106025 191633, rowP 82899 175506, rowP 68689 151155, rowP 66024 123087, rowP 75398 96497, rowP 95075 76306, rowP 121415 66251, rowP 149542 68192, rowP 174251 81771, rowP 190968 104474, rowP 196599 132100, rowP 190103 159535, rowP 172682 181703, rowP 147559 194500, rowP 119385 195557, rowP 93374 184680, rowP 74340 163881]⟩
def rowsW_row50 : TRow := ⟨19, [rowP 190326 159069, rowP 172686 181700, rowP 147068 194625, rowP 118384 195368, rowP 92132 183785, rowP 73345 162097, rowP 65623 134461, rowP 70448 106176, rowP 86894 82663, rowP 111809 68430, rowP 140416 66205, rowP 167232 76415, rowP 187116 97102, rowP 196257 124301, rowP 192901 152798, rowP 177694 177130, rowP 153548 192633, rowP 125094 196334, rowP 97786 187526, rowP 76859 167895, rowP 66324 141205, rowP 68201 112573, rowP 82130 87487, rowP 105441 70756, rowP 133665 65587, rowP 161392 72971, rowP 183307 91493, rowP 195208 117603, rowP 194815 146294, rowP 182202 172067, rowP 159788 189981, rowP 131869 196603, rowP 103797 190662, rowP 80953 173299, rowP 67717 147840, rowP 66626 119167, rowP 77889 92776, rowP 99346 73726, rowP 126886 65669, rowP 155227 70150, rowP 178939 86309, rowP 193474 111048, rowP 196047 139627, rowP 186164 166565, rowP 165721 186699, rowP 138635 196170, rowP 110099 193161, rowP 85584 178250, rowP 69788 154296, rowP 65741 125889, rowP 74217 98476, rowP 93591 77311, rowP 120151 66452, rowP 148804 67980, rowP 174058 81603, rowP 191071 104709, rowP 196583 132868, rowP 189536 160683, rowP 171282 182822, rowP 145320 195040, rowP 116626 194996, rowP 90702 182697, rowP 72516 160503, rowP 65555 132666]⟩
def rowsW_row51 : TRow := ⟨22, [rowP 190105 159531, rowP 171889 182344, rowP 145574 194983, rowP 116381 194940, rowP 90103 182224, rowP 71954 159358, rowP 65536 130879, rowP 72121 102438, rowP 90404 79679, rowP 116757 67118, rowP 145950 67247, rowP 172190 80040, rowP 190272 102959, rowP 196606 131457, rowP 189937 159878, rowP 171587 182583, rowP 145198 195067, rowP 116006 194852, rowP 89803 181982, rowP 71789 159010, rowP 65538 130494, rowP 72291 102092, rowP 90707 79441, rowP 117133 67035, rowP 146324 67335, rowP 172489 80282, rowP 190436 103308, rowP 196603 131842, rowP 189767 160223, rowP 171284 182820, rowP 144822 195149, rowP 115631 194763, rowP 89505 181739, rowP 71626 158661, rowP 65543 130109, rowP 72462 101747, rowP 91011 79205, rowP 117509 66954, rowP 146699 67426, rowP 172787 80527, rowP 190598 103657, rowP 196597 132227, rowP 189595 160568, rowP 170979 183056, rowP 144445 195228, rowP 115257 194671, rowP 89208 181493, rowP 71465 158311, rowP 65549 129724, rowP 72635 101403, rowP 91317 78970, rowP 117886 66876, rowP 147072 67519, rowP 173083 80773, rowP 190758 104007, rowP 196589 132612, rowP 189420 160911, rowP 170673 183289, rowP 144068 195306, rowP 114884 194577, rowP 88912 181247, rowP 71306 157960, rowP 65558 129338, rowP 72811 101061]⟩
def rowsW_row52 : TRow := ⟨26, [rowP 189881 159992, rowP 171083 182975, rowP 144072 195305, rowP 114393 194450, rowP 88137 180585, rowP 70694 156557, rowP 65644 127297, rowP 74025 98812, rowP 94115 76949, rowP 121792 66196, rowP 151373 68759, rowP 176787 84113, rowP 192817 109106, rowP 196173 138608, rowP 186165 166563, rowP 164849 187232, rowP 136599 196374, rowP 107215 192111, rowP 82728 175319, rowP 68164 149444, rowP 66512 119798, rowP 78113 92466, rowP 100584 73059, rowP 129314 65559, rowP 158404 71507, rowP 181884 89682, rowP 194933 116352, rowP 194874 146044, rowP 181719 172663, rowP 158167 190744, rowP 129053 196576, rowP 100354 188963, rowP 77960 169466, rowP 66468 142088, rowP 68237 112449, rowP 82904 86632, rowP 107458 69937, rowP 136859 65792, rowP 165072 75045, rowP 186306 95800, rowP 196202 123794, rowP 192729 153282, rowP 176600 178211, rowP 151125 193464, rowP 121534 195910, rowP 93900 185046, rowP 73897 163104, rowP 65630 134586, rowP 70796 105347, rowP 88334 81388, rowP 114645 67628, rowP 144328 66890, rowP 171290 79327, rowP 189996 102386, rowP 196607 131332, rowP 189766 160225, rowP 170877 183134, rowP 143817 195356, rowP 114141 194383, rowP 87940 180414, rowP 70593 156316, rowP 65660 127037, rowP 74154 98586, rowP 94331 76803]⟩
def rowsW_row53 : TRow := ⟨31, [rowP 189654 160450, rowP 170268 183594, rowP 142563 195592, rowP 112421 193898, rowP 86236 178870, rowP 69566 153699, rowP 65948 123726, rowP 76151 95312, rowP 98009 74487, rowP 126883 65669, rowP 156646 70732, rowP 180982 88599, rowP 194726 115480, rowP 194961 145669, rowP 181638 172761, rowP 157584 191005, rowP 127903 196531, rowP 98895 188165, rowP 76715 167683, rowP 66071 139431, rowP 69221 109405, rowP 85496 83977, rowP 111444 68544, rowP 141556 66380, rowP 169444 77944, rowP 189188 100783, rowP 196600 130050, rowP 190104 159533, rowP 171082 182977, rowP 143568 195405, rowP 113402 194181, rowP 86986 179563, rowP 69926 154655, rowP 65842 124742, rowP 75600 96173, rowP 97131 75009, rowP 125864 65743, rowP 155703 70340, rowP 180314 87826, rowP 194475 114489, rowP 195181 144671, rowP 182282 171968, rowP 158515 190585, rowP 128924 196572, rowP 99789 188659, rowP 77293 168526, rowP 66209 140443, rowP 68890 110372, rowP 84767 84694, rowP 110471 68857, rowP 140547 66224, rowP 168611 77352, rowP 188709 99881, rowP 196576 129029, rowP 190541 158610, rowP 171886 182347, rowP 144569 195202, rowP 114388 194448, rowP 87748 180245, rowP 70301 155606, rowP 65751 125760, rowP 75063 97042, rowP 96261 75545, rowP 124846 65832]⟩
def rowsW_row54 : TRow := ⟨36, [rowP 189422 160907, rowP 169442 184200, rowP 141048 195844, rowP 110467 193284, rowP 84403 177083, rowP 68573 150792, rowP 66447 120178, rowP 78492 91952, rowP 102066 72304, rowP 132000 65542, rowP 161731 73149, rowP 184739 93458, rowP 195979 122014, rowP 192986 152556, rowP 176417 178387, rowP 149905 193843, rowP 119263 195535, rowP 91210 183091, rowP 71899 159241, rowP 65562 129214, rowP 73590 99594, rowP 94222 76877, rowP 122935 66043, rowP 153431 69468, rowP 179025 86401, rowP 194104 113130, rowP 195361 143793, rowP 182521 171666, rowP 158400 190638, rowP 128286 196548, rowP 98783 188101, rowP 76360 167149, rowP 65934 138286, rowP 69791 107841, rowP 87085 82490, rowP 114025 67791, rowP 144702 66969, rowP 172391 80202, rowP 191019 104590, rowP 196502 134785, rowP 187638 164165, rowP 166370 186289, rowP 137362 196305, rowP 106975 192017, rowP 81871 174365, rowP 67556 147219, rowP 67168 116533, rowP 80793 89035, rowP 105443 70755, rowP 135712 65700, rowP 164964 74980, rowP 186784 96559, rowP 196388 125706, rowP 191669 156030, rowP 173663 180881, rowP 146318 194809, rowP 115629 194762, rowP 88327 180749, rowP 70397 155843, rowP 65772 125505, rowP 75466 96388, rowP 97352 74876, rowP 126632 65686, rowP 156886 70834]⟩
def rowsW_row55 : TRow := ⟨43, [rowP 189187 161362, rowP 168607 184793, rowP 139528 196060, rowP 108533 192610, rowP 82642 175225, rowP 67718 147842, rowP 67139 116662, rowP 81038 88744, rowP 106266 70411, rowP 137112 65814, rowP 166589 75995, rowP 188024 98647, rowP 196562 128641, rowP 190271 159186, rowP 170574 183364, rowP 141932 195701, rowP 110830 193403, rowP 84313 176991, rowP 68383 150180, rowP 66649 119042, rowP 79503 90629, rowP 104034 71373, rowP 134688 65635, rowP 164523 74716, rowP 186783 96557, rowP 196427 126214, rowP 191273 156971, rowP 172486 181864, rowP 144321 195254, rowP 113156 194111, rowP 86048 178693, rowP 69135 152492, rowP 66247 121440, rowP 78039 92569, rowP 101839 72416, rowP 132259 65546, rowP 162410 73514, rowP 185464 94515, rowP 196202 123794, rowP 192192 154721, rowP 174341 180293, rowP 146692 194719, rowP 115506 194732, rowP 87845 180330, rowP 69972 154774, rowP 65935 123850, rowP 76647 94562, rowP 99684 73541, rowP 129828 65547, rowP 160254 72391, rowP 184071 92523, rowP 195888 121384, rowP 193027 152438, rowP 176136 178654, rowP 149041 194096, rowP 117877 195266, rowP 89701 181899, rowP 70893 157023, rowP 65712 126271, rowP 75331 96605, rowP 97572 74744, rowP 127399 65638, rowP 158058 71349, rowP 182605 90584]⟩
def rowsW_row56 : TRow := ⟨50, [rowP 188949 161815, rowP 167763 185373, rowP 138002 196240, rowP 106621 191876, rowP 80955 173300, rowP 67001 144855, rowP 68023 113189, rowP 83779 85702, rowP 110589 68818, rowP 142186 66485, rowP 171186 79247, rowP 190809 104121, rowP 196471 135294, rowP 186848 165480, rowP 164189 187624, rowP 133789 196551, rowP 102755 190174, rowP 78338 169984, rowP 66246 140699, rowP 69306 109164, rowP 86801 82749, rowP 114643 67628, rowP 146324 67335, rowP 174441 81939, rowP 192422 108025, rowP 196063 139498, rowP 184515 169002, rowP 160476 189640, rowP 129565 196590, rowP 99006 188227, rowP 75941 166505, rowP 65761 136502, rowP 70845 105230, rowP 90006 79997, rowP 118764 66701, rowP 150399 68450, rowP 177517 84835, rowP 193779 112026, rowP 195386 143668, rowP 181961 172366, rowP 156642 191413, rowP 125347 196357, rowP 95390 186042, rowP 73772 162880, rowP 65547 132283, rowP 72635 101403, rowP 93382 77458, rowP 122937 66042, rowP 154393 69826, rowP 180399 87923, rowP 194876 116105, rowP 194440 147785, rowP 179194 175559, rowP 152701 192935, rowP 121153 195853, rowP 91923 183629, rowP 71842 159122, rowP 65605 128059, rowP 74668 97700, rowP 96914 75141, rowP 127143 65653, rowP 158291 71455, rowP 183076 91191, rowP 195707 120247]⟩
def rowsW_row57 : TRow := ⟨59, [rowP 188707 162266, rowP 166911 185940, rowP 136473 196385, rowP 104733 191082, rowP 79344 171311, rowP 66426 141838, rowP 69094 109769, rowP 86706 82836, rowP 115014 67533, rowP 147193 67549, rowP 175486 82881, rowP 193070 109831, rowP 195706 141903, rowP 182759 171363, rowP 157349 191108, rowP 125604 196379, rowP 95177 185904, rowP 73405 162208, rowP 65536 131006, rowP 73467 99819, rowP 95288 76167, rowP 125735 65753, rowP 157470 71087, rowP 182840 90884, rowP 195728 120370, rowP 193027 152436, rowP 175389 179351, rowP 147066 194626, rowP 114886 194577, rowP 86609 179218, rowP 69052 152250, rowP 66448 120175, rowP 79425 90728, rowP 104854 71008, rowP 136604 65769, rowP 167021 76275, rowP 188770 99992, rowP 196607 131203, rowP 188644 162382, rowP 166800 186012, rowP 136342 196395, rowP 104613 191029, rowP 79263 171207, rowP 66404 141708, rowP 69137 109645, rowP 86802 82747, rowP 115141 67501, rowP 147321 67582, rowP 175582 82970, rowP 193113 109956, rowP 195684 142032, rowP 182678 171466, rowP 157229 191161, rowP 125473 196368, rowP 95068 185832, rowP 73342 162093, rowP 65536 130874, rowP 73530 99703, rowP 95398 76096, rowP 125867 65743, rowP 157590 71140, rowP 182920 90988, rowP 195749 120500, rowP 192984 152560]⟩
def rowsW_row58 : TRow := ⟨68, [rowP 188462 162716, rowP 166049 186493, rowP 134941 196493, rowP 102871 190230, rowP 77812 169260, rowP 65992 138797, rowP 70351 106413, rowP 89805 80159, rowP 119517 66562, rowP 152102 69001, rowP 179458 86871, rowP 194786 115728, rowP 194275 148400, rowP 178052 176764, rowP 150150 193769, rowP 117505 195188, rowP 88233 180668, rowP 69610 153818, rowP 66266 121314, rowP 79032 91236, rowP 104735 71060, rowP 136985 65803, rowP 167765 76771, rowP 189423 101238, rowP 196575 133122, rowP 187444 164495, rowP 164298 187560, rowP 132893 196582, rowP 101034 189319, rowP 76643 167575, rowP 65783 136757, rowP 71152 104526, rowP 91418 78894, rowP 121541 66232, rowP 154033 69690, rowP 180817 88406, rowP 195235 117729, rowP 193702 150369, rowP 176600 178211, rowP 148179 194335, rowP 115506 194732, rowP 86702 179303, rowP 68928 151885, rowP 66603 119292, rowP 80304 89627, rowP 106626 70266, rowP 139024 66020, rowP 169446 77946, rowP 190328 103078, rowP 196479 135169, rowP 186371 166242, rowP 162515 188572, rowP 130843 196607, rowP 99227 188351, rowP 75528 165855, rowP 65637 134712, rowP 72012 102665, rowP 93069 77679, rowP 123574 65966, rowP 155942 70438, rowP 182127 89983, rowP 195621 119743, rowP 193068 152318, rowP 175103 179612]⟩
def rowsW_row59 : TRow := ⟨79, [rowP 188213 163163, rowP 165179 187033, rowP 133407 196566, rowP 101037 189320, rowP 76361 167151, rowP 65702 135739, rowP 71790 103131, rowP 93065 77681, rowP 124078 65910, rowP 156882 70832, rowP 183073 91187, rowP 195943 121760, rowP 192192 154719, rowP 172784 181619, rowP 142688 195570, rowP 109617 192996, rowP 82042 174558, rowP 67028 144979, rowP 68422 111837, rowP 85865 83623, rowP 114891 67564, rowP 148061 67776, rowP 176879 84203, rowP 193962 112638, rowP 194932 145795, rowP 179542 175180, rowP 151734 193265, rowP 118633 195416, rowP 88718 181083, rowP 69654 153937, rowP 66324 120933, rowP 79583 90527, rowP 106032 70508, rowP 138896 66004, rowP 169756 78171, rowP 190705 103890, rowP 196376 136573, rowP 185317 167846, rowP 160361 189698, rowP 127901 196531, rowP 96253 186593, rowP 73526 162431, rowP 65541 130235, rowP 74344 98254, rowP 97681 74680, rowP 129572 65553, rowP 161847 73211, rowP 186238 95693, rowP 196495 127238, rowP 189992 159766, rowP 168393 184942, rowP 137233 196317, rowP 104495 190977, rowP 78565 170289, rowP 66087 139554, rowP 70257 106646, rowP 90008 79996, rowP 120278 66430, rowP 153314 69426, rowP 180652 88214, rowP 195287 117982, rowP 193471 151104, rowP 175669 179093, rowP 146441 194780]⟩
def rowsW_row60 : TRow := ⟨91, [rowP 187960 163608, rowP 164300 187559, rowP 131871 196603, rowP 99231 188353, rowP 74994 164987, rowP 65555 132671, rowP 73406 99933, rowP 96474 75412, rowP 128673 65579, rowP 161504 73030, rowP 186305 95798, rowP 196529 127874, rowP 189480 160794, rowP 167017 185870, rowP 135068 196486, rowP 102064 189838, rowP 76715 167683, rowP 65711 135865, rowP 71955 102783, rowP 93800 77166, rowP 125480 65774, rowP 158636 71614, rowP 184518 93145, rowP 196295 124684, rowP 190861 157909, rowP 169647 184051, rowP 138254 196213, rowP 104966 191184, rowP 78566 170291, rowP 66023 139049, rowP 70645 105701, rowP 91214 79049, rowP 122301 66125, rowP 155703 70340, rowP 182604 90582, rowP 195906 121509, rowP 192099 154960, rowP 172186 182106, rowP 141424 195785, rowP 107930 192386, rowP 80542 172806, rowP 66490 142213, rowP 69480 108680, rowP 88723 81055, rowP 119143 66630, rowP 152710 69211, rowP 180567 88116, rowP 195362 118357, rowP 193192 151954, rowP 174628 180039, rowP 144569 195202, rowP 110949 193442, rowP 82639 175222, rowP 67110 145351, rowP 68460 111711, rowP 86333 83181, rowP 116013 67289, rowP 149666 68229, rowP 178412 85752, rowP 194665 115236, rowP 194136 148898, rowP 176965 177856, rowP 147682 194467, rowP 114016 194349]⟩
def rowsW_row61 : TRow := ⟨105, [rowP 187704 164052, rowP 163413 188071, rowP 130335 196603, rowP 97457 187330, rowP 73712 162771, rowP 65552 129599, rowP 75194 96827, rowP 100018 73360, rowP 133280 65573, rowP 165942 75582, rowP 189129 100669, rowP 196541 134016, rowP 186165 166563, rowP 160820 189467, rowP 127392 196504, rowP 94964 185763, rowP 72346 160162, rowP 65684 126657, rowP 76789 94351, rowP 102642 72023, rowP 136220 65738, rowP 168399 77205, rowP 190436 103308, rowP 196343 136954, rowP 184515 169002, rowP 158167 190744, rowP 124456 196273, rowP 92543 184086, rowP 71098 157495, rowP 65949 123724, rowP 78493 91950, rowP 105324 70805, rowP 139150 66035, rowP 170781 78936, rowP 191623 106003, rowP 196013 139880, rowP 182757 171365, rowP 155459 191901, rowP 121534 195910, rowP 90200 182301, rowP 69972 154774, rowP 66345 120806, rowP 80304 89627, rowP 108057 69709, rowP 142064 66464, rowP 173083 80773, rowP 192688 108748, rowP 195552 142789, rowP 180895 173646, rowP 152701 192935, rowP 118630 195416, rowP 87940 180414, rowP 68969 152005, rowP 66871 117908, rowP 82217 87388, rowP 110837 68737, rowP 144955 67023, rowP 175301 82711, rowP 193629 111539, rowP 194960 145674, rowP 178932 175841, rowP 149900 193844, rowP 115752 194792, rowP 85767 178426]⟩
def rowsW_row62 : TRow := ⟨122, [rowP 187445 164493, rowP 162519 188570, rowP 128800 196568, rowP 95716 186252, rowP 72518 160507, rowP 65693 126531, rowP 77149 93824, rowP 103684 71533, rowP 137876 65890, rowP 170166 78473, rowP 191524 105764, rowP 195978 140132, rowP 182283 171966, rowP 154268 192365, rowP 119767 195625, rowP 88427 180835, rowP 69011 152129, rowP 66949 117536, rowP 82816 86727, rowP 112178 68318, rowP 146822 67456, rowP 177062 84383, rowP 194442 114364, rowP 194102 149018, rowP 176138 178653, rowP 145572 194983, rowP 110951 193442, rowP 81957 174461, rowP 66696 143348, rowP 69435 108801, rowP 89410 80482, rowP 121034 66309, rowP 155465 70245, rowP 183075 91189, rowP 196143 123285, rowP 191016 157559, rowP 169127 184426, rowP 136597 196374, rowP 102522 190062, rowP 76430 167255, rowP 65617 134330, rowP 73106 100494, rowP 96804 75208, rowP 130084 65543, rowP 163640 74201, rowP 188089 98761, rowP 196595 132356, rowP 186779 165592, rowP 161386 189175, rowP 127516 196511, rowP 94641 185549, rowP 71952 159353, rowP 65795 125250, rowP 77890 92774, rowP 104856 71007, rowP 139152 66036, rowP 171189 79249, rowP 192008 106954, rowP 195788 141402, rowP 181472 172962, rowP 153062 192808, rowP 118504 195391, rowP 87459 179989, rowP 68610 150909]⟩
def rowsW_row63 : TRow := ⟨140, [rowP 187182 164933, rowP 161617 189054, rowP 127265 196497, rowP 94009 185121, rowP 71413 158198, rowP 65978 123472, rowP 79266 90932, rowP 107456 69938, rowP 142439 66529, rowP 174152 81685, rowP 193473 111046, rowP 194845 146168, rowP 177873 176947, rowP 147439 194531, rowP 112297 193861, rowP 82555 175130, rowP 66769 143726, rowP 69479 108682, rowP 89905 80078, rowP 122173 66142, rowP 157000 70883, rowP 184370 92936, rowP 196408 125959, rowP 189653 160452, rowP 166047 186494, rowP 132381 196594, rowP 98338 187847, rowP 73711 162769, rowP 65583 128573, rowP 76293 95096, rowP 102759 71967, rowP 137369 65839, rowP 170168 78474, rowP 191721 106239, rowP 195828 141147, rowP 181309 173156, rowP 152340 193061, rowP 117252 195134, rowP 86140 178780, rowP 67952 148703, rowP 67920 113555, rowP 86053 83445, rowP 117135 67034, rowP 152226 69044, rowP 181232 88895, rowP 195810 120878, rowP 191766 155793, rowP 170264 183597, rowP 137488 196293, rowP 102867 190228, rowP 76358 167147, rowP 65588 133690, rowP 73653 99479, rowP 98234 74356, rowP 132261 65546, rowP 165945 75585, rowP 189599 101584, rowP 196417 136064, rowP 184439 169109, rowP 157110 191212, rowP 122292 196017, rowP 89999 182140, rowP 69520 153574, rowP 66746 118535]⟩
def rowsW_row64 : TRow := ⟨160, [rowP 186916 165370, rowP 160707 189524, rowP 125733 196390, rowP 92338 183936, rowP 70399 155847, rowP 66405 120430, rowP 81537 88161, rowP 111320 68583, rowP 146945 67487, rowP 177875 85197, rowP 194962 116476, rowP 193152 152072, rowP 172981 181456, rowP 140414 195938, rowP 105084 191235, rowP 77441 168737, rowP 65659 135099, rowP 73225 100270, rowP 97900 74551, rowP 132385 65549, rowP 166483 75926, rowP 190106 102614, rowP 196270 137718, rowP 183149 170857, rowP 154626 192228, rowP 119136 195511, rowP 87176 179735, rowP 68199 149566, rowP 67818 113926, rowP 86145 83358, rowP 117760 66902, rowP 153312 69425, rowP 182286 90181, rowP 196112 123031, rowP 190702 158260, rowP 167654 185447, rowP 133787 196551, rowP 99116 188289, rowP 73897 163104, rowP 65588 128444, rowP 76647 94562, rowP 103803 71478, rowP 139024 66020, rowP 171893 79802, rowP 192688 108748, rowP 195259 144297, rowP 178845 175934, rowP 148302 194302, rowP 112662 193969, rowP 82467 175032, rowP 66648 143094, rowP 69883 107599, rowP 91216 79047, rowP 124337 65882, rowP 159450 71998, rowP 186169 95586, rowP 196593 129669, rowP 187637 164167, rowP 161951 188877, rowP 127132 196489, rowP 93478 184753, rowP 70943 157140, rowP 66192 121816, rowP 80631 89230]⟩
def rowsW_row65 : TRow := ⟨183, [rowP 186646 165805, rowP 159790 189980, rowP 124204 196247, rowP 90705 182700, rowP 69478 153459, rowP 66975 117412, rowP 83957 85517, rowP 115262 67471, rowP 151373 68759, rowP 181312 88990, rowP 195979 122014, rowP 190913 157791, rowP 167656 185445, rowP 133278 196570, rowP 98228 187784, rowP 73163 161757, rowP 65702 126402, rowP 78113 92466, rowP 106623 70266, rowP 142566 66551, rowP 175014 82450, rowP 194104 113130, rowP 194032 149264, rowP 174820 179867, rowP 142309 195637, rowP 106382 191779, rowP 77960 169466, rowP 65684 135481, rowP 73286 100156, rowP 98454 74229, rowP 133538 65582, rowP 167872 76844, rowP 191019 104590, rowP 195942 140387, rowP 181144 173352, rowP 151125 193464, rowP 115009 194609, rowP 83776 176438, rowP 66921 144476, rowP 69567 108439, rowP 90911 79283, rowP 124463 65870, rowP 160024 72278, rowP 186784 96559, rowP 196607 131332, rowP 186508 166026, rowP 159556 190094, rowP 123945 196219, rowP 90500 182539, rowP 69389 153214, rowP 67030 117157, rowP 84139 85330, rowP 115515 67409, rowP 151621 68840, rowP 181479 89190, rowP 196014 122272, rowP 190807 158029, rowP 167440 185590, rowP 133017 196579, rowP 98003 187653, rowP 73042 161526, rowP 65721 126142, rowP 78267 92256, rowP 106865 70170]⟩
def rowsW_row66 : TRow := ⟨207, [rowP 186373 166238, rowP 158866 190421, rowP 122678 196068, rowP 89112 181414, rowP 68651 151036, rowP 67685 114423, rowP 86517 83010, rowP 119265 66608, rowP 155700 70339, rowP 184443 93040, rowP 196516 127618, rowP 188149 163276, rowP 161955 188874, rowP 126115 196420, rowP 91823 183555, rowP 69789 154298, rowP 66896 117786, rowP 84047 85424, rowP 115885 67319, rowP 152466 69126, rowP 182365 90280, rowP 196244 124175, rowP 189767 160223, rowP 164958 187167, rowP 129565 196590, rowP 94643 185550, rowP 71098 157495, rowP 66285 121186, rowP 81707 87966, rowP 112547 68208, rowP 149172 68085, rowP 180144 87634, rowP 195790 120750, rowP 191221 157090, rowP 167866 185303, rowP 133019 196579, rowP 97564 187394, rowP 72574 160618, rowP 65854 124614, rowP 79504 90627, rowP 109260 69272, rowP 145828 67218, rowP 177787 85109, rowP 195156 117354, rowP 192509 153884, rowP 170673 183289, rowP 136468 196385, rowP 100578 189081, rowP 74212 163659, rowP 65605 128059, rowP 77445 93400, rowP 106034 70507, rowP 142443 66530, rowP 175301 82711, rowP 194344 113997, rowP 193626 150615, rowP 173369 181130, rowP 139902 196010, rowP 103677 190607, rowP 76008 166610, rowP 65537 131513, rowP 75534 96278, rowP 102877 71910, rowP 139027 66020]⟩
def rowsW_row67 : TRow := ⟨234, [rowP 186097 166669, rowP 157936 190848, rowP 121157 195853, rowP 87559 180078, rowP 67919 148584, rowP 68535 111472, rowP 89211 80647, rowP 123315 65996, rowP 159906 72220, rowP 187249 97321, rowP 196571 133248, rowP 184884 168477, rowP 155935 191708, rowP 119011 195488, rowP 85956 178606, rowP 67372 146476, rowP 69221 109405, rowP 90909 79284, rowP 125480 65774, rowP 161845 73210, rowP 188339 99206, rowP 196463 135423, rowP 183612 170244, rowP 153908 192500, rowP 116878 195052, rowP 84402 177081, rowP 66895 144352, rowP 69974 107363, rowP 92651 77979, rowP 127652 65625, rowP 163750 74264, rowP 189365 101125, rowP 196282 137592, rowP 182282 171968, rowP 151855 193225, rowP 114761 194545, rowP 82899 175506, rowP 66490 142213, rowP 70796 105347, rowP 94436 76732, rowP 129828 65547, rowP 165619 75381, rowP 190328 103078, rowP 196030 139755, rowP 180895 173646, rowP 149779 193881, rowP 112662 193969, rowP 81450 173881, rowP 66155 140062, rowP 71683 103359, rowP 96261 75545, rowP 132005 65542, rowP 167449 76559, rowP 191225 105062, rowP 195705 141907, rowP 179453 175277, rowP 147682 194467, rowP 110583 193322, rowP 80055 172209, rowP 65892 137901, rowP 72636 101401, rowP 98125 74419, rowP 134181 65609, rowP 169240 77797]⟩
def rowsW_row68 : TRow := ⟨263, [rowP 185817 167098, rowP 156998 191261, rowP 119642 195603, rowP 86049 178695, rowP 67283 146104, rowP 69522 108563, rowP 92030 78434, rowP 127394 65639, rowP 163970 74391, rowP 189711 101808, rowP 196143 138862, rowP 181146 173351, rowP 149659 193916, rowP 112052 193787, rowP 80707 173005, rowP 65948 138414, rowP 72634 101406, rowP 98564 74166, rowP 135199 65666, rowP 170474 78704, rowP 192774 108987, rowP 194755 146542, rowP 175765 179003, rowP 142057 195680, rowP 104731 191081, rowP 76080 166721, rowP 65537 130621, rowP 76575 94669, rowP 105559 70705, rowP 142945 66620, rowP 176420 83759, rowP 194962 116478, rowP 192465 154003, rowP 169750 183977, rowP 134298 196528, rowP 97784 187524, rowP 72232 159931, rowP 66055 122833, rowP 81289 88449, rowP 112916 68100, rowP 150522 68489, rowP 181723 89486, rowP 196244 124177, rowP 189303 161139, rowP 163187 188199, rowP 126494 196447, rowP 91309 183167, rowP 69218 152731, rowP 67496 115163, rowP 86709 82833, rowP 120531 66389, rowP 157824 71245, rowP 186307 95802, rowP 196601 131973, rowP 185316 167848, rowP 156168 191612, rowP 118755 195440, rowP 85398 178071, rowP 67082 145225, rowP 69838 107718, rowP 92758 77902, rowP 128295 65594, rowP 164746 74849, rowP 190108 102618]⟩
def rowsW_row69 : TRow := ⟨294, [rowP 185534 167525, rowP 156055 191659, rowP 118133 195318, rowP 84583 177265, rowP 66744 143601, rowP 70644 105703, rowP 94966 76378, rowP 131488 65537, rowP 167870 76842, rowP 191816 106474, rowP 195234 144419, rowP 176968 177852, rowP 143192 195477, rowP 105320 191336, rowP 76150 166829, rowP 65541 130238, rowP 77077 93928, rowP 106861 70171, rowP 144826 66995, rowP 178143 85473, rowP 195553 119361, rowP 191171 157206, rowP 166479 186219, rowP 129821 196596, rowP 93586 184828, rowP 70019 154894, rowP 67084 116909, rowP 85774 83710, rowP 119771 66517, rowP 157588 71140, rowP 186444 96016, rowP 196586 132739, rowP 184589 168898, rowP 154505 192275, rowP 116502 194968, rowP 83423 176067, rowP 66446 141961, rowP 71309 104174, rowP 96369 75478, rowP 133156 65569, rowP 169238 77796, rowP 192422 108028, rowP 194874 146047, rowP 175763 179005, rowP 141549 195764, rowP 103795 190661, rowP 75258 165420, rowP 65583 128571, rowP 78040 92567, rowP 108418 69575, rowP 146452 67366, rowP 179288 86686, rowP 195830 121005, rowP 190487 158727, rowP 165064 187102, rowP 128154 196543, rowP 92230 183857, rowP 69432 153333, rowP 67465 115286, rowP 86993 82573, rowP 121417 66250, rowP 159104 71834, rowP 187317 97436, rowP 196523 134405]⟩
def rowsW_row70 : TRow := ⟨328, [rowP 185247 167949, rowP 155105 192042, rowP 116631 194997, rowP 83163 175790, rowP 66304 141080, rowP 71900 102900, rowP 98009 74487, rowP 135581 65691, rowP 171589 79562, rowP 193551 111290, rowP 193852 149877, rowP 172387 181944, rowP 136599 196374, rowP 98895 188165, rowP 72346 160162, rowP 66156 122074, rowP 82472 87106, rowP 115636 67379, rowP 154152 69734, rowP 184666 93354, rowP 196600 130050, rowP 185816 167100, rowP 156053 191660, rowP 117629 195214, rowP 83866 176531, rowP 66468 142088, rowP 71468 103826, rowP 97131 75009, rowP 134561 65628, rowP 170781 78936, rowP 193235 110318, rowP 194137 148896, rowP 173175 181293, rowP 137617 196280, rowP 99789 188659, rowP 72807 161074, rowP 66024 123087, rowP 81792 87868, rowP 114645 67628, rowP 153193 69382, rowP 184071 92523, rowP 196576 129029, rowP 186371 166242, rowP 156994 191263, rowP 118630 195416, rowP 84580 177262, rowP 66648 143094, rowP 71050 104758, rowP 96261 75545, rowP 133540 65582, rowP 169964 78323, rowP 192904 109352, rowP 194407 147910, rowP 173953 180631, rowP 138632 196170, rowP 100691 189140, rowP 73281 161979, rowP 65907 124102, rowP 81125 88642, rowP 113658 67891, rowP 152228 69044, rowP 183464 91702, rowP 196536 128008, rowP 186912 165376]⟩
def rowsW_row71 : TRow := ⟨365, [rowP 184958 168371, rowP 154149 192410, rowP 115137 194641, rowP 81789 174271, rowP 65963 138543, rowP 73285 100158, rowP 101151 72764, rowP 139656 66100, rowP 175108 82535, rowP 194904 116227, rowP 192006 155196, rowP 167444 185588, rowP 129950 196598, rowP 92855 184311, rowP 69347 153097, rowP 67784 114051, rowP 88722 81057, rowP 124716 65844, rowP 162969 73822, rowP 189882 102153, rowP 195886 140766, rowP 178847 175932, rowP 144822 195149, rowP 105908 191584, rowP 75941 166505, rowP 65574 128829, rowP 78493 91950, rowP 110106 68980, rowP 149172 68085, rowP 181803 89584, rowP 196398 125833, rowP 187767 163944, rowP 158979 190369, rowP 120269 195711, rowP 85400 178072, rowP 66768 143723, rowP 70998 104876, rowP 96586 75342, rowP 134434 65622, rowP 171087 79170, rowP 193513 111171, rowP 193739 150247, rowP 171685 182506, rowP 135192 196478, rowP 97234 187196, rowP 71306 157960, rowP 66626 119165, rowP 84859 84602, rowP 119522 66561, rowP 158291 71455, rowP 187382 97545, rowP 196454 135554, rowP 182280 171969, rowP 149900 193844, rowP 110826 193402, rowP 78950 170799, rowP 65604 134072, rowP 75534 96278, rowP 105209 70854, rowP 144079 66839, rowP 178324 85661, rowP 195770 120627, rowP 190213 159307, rowP 163630 187948]⟩
def rowsW_row72 : TRow := ⟨404, [rowP 184664 168791, rowP 153188 192763, rowP 113651 194250, rowP 80463 172710, rowP 65721 135994, rowP 74797 97484, rowP 104383 71216, rowP 143697 66763, rowP 178409 85749, rowP 195868 121254, rowP 189710 160337, rowP 162180 188753, rowP 123312 196147, rowP 87272 179822, rowP 67196 145729, rowP 70400 106294, rowP 95718 75889, rowP 133921 65597, rowP 171085 79169, rowP 193666 111658, rowP 193433 151222, rowP 170471 183442, rowP 133149 196575, rowP 95069 185833, rowP 70112 155132, rowP 67373 115662, rowP 87850 81808, rowP 124080 65909, rowP 162858 73760, rowP 190051 102500, rowP 195748 141652, rowP 177871 176949, rowP 142938 195524, rowP 103679 190608, rowP 74405 163993, rowP 65783 125379, rowP 80958 88839, rowP 114397 67692, rowP 153914 69645, rowP 185105 93986, rowP 196603 131844, rowP 184216 169420, rowP 152459 193019, rowP 112908 194040, rowP 79976 172111, rowP 65667 135223, rowP 75197 96823, rowP 105091 70905, rowP 144454 66916, rowP 178940 86310, rowP 195979 122018, rowP 189361 161026, rowP 161498 189116, rowP 122546 196051, rowP 86700 179302, rowP 67027 144975, rowP 70696 105580, rowP 96371 75476, rowP 134692 65636, rowP 171694 79644, rowP 193891 112397, rowP 193191 151956, rowP 169850 183903, rowP 132376 196595]⟩
def rowsW_row73 : TRow := ⟨445, [rowP 184368 169209, rowP 152222 193101, rowP 112175 193824, rowP 79187 171109, rowP 65578 133438, rowP 76432 94884, rowP 107695 69847, rowP 147689 67677, rowP 181476 89187, rowP 196437 126341, rowP 186982 165262, rowP 156644 191412, rowP 116754 195025, rowP 82212 174749, rowP 65920 138160, rowP 73963 98923, rowP 103336 71694, rowP 143069 66643, rowP 178321 85658, rowP 195925 121635, rowP 189304 161137, rowP 160933 189409, rowP 121408 195891, rowP 85493 178162, rowP 66602 142844, rowP 71791 103129, rowP 99122 73851, rowP 138387 65945, rowP 174920 82365, rowP 195074 116978, rowP 191323 156855, rowP 165066 187101, rowP 126112 196420, rowP 89011 181330, rowP 67620 147467, rowP 69929 107481, rowP 95075 76306, rowP 133667 65587, rowP 171290 79327, rowP 193890 112395, rowP 193027 152438, rowP 169022 184501, rowP 130843 196607, rowP 92748 184235, rowP 68969 152005, rowP 68385 111956, rowP 91216 79047, rowP 128933 65570, rowP 167449 76559, rowP 192378 107909, rowP 194407 147910, rowP 172780 181622, rowP 135574 196453, rowP 96686 186862, rowP 70642 156433, rowP 67169 116531, rowP 87565 82060, rowP 124211 65896, rowP 163420 74075, rowP 190546 103544, rowP 195458 143295, rowP 176320 178480, rowP 140282 195957, rowP 100803 189199]⟩
def rowsW_row74 : TRow := ⟨487, [rowP 184069 169624, rowP 151250 193424, rowP 110710 193364, rowP 77961 169468, rowP 65536 130879, rowP 78188 92364, rowP 111076 68660, rowP 151616 68839, rowP 184294 92831, rowP 196606 131457, rowP 183841 169935, rowP 150883 193541, rowP 110344 193243, rowP 77737 169155, rowP 65538 130494, rowP 78416 92054, rowP 111444 68544, rowP 151981 68961, rowP 184518 93145, rowP 196603 131842, rowP 183612 170244, rowP 150516 193657, rowP 109979 193121, rowP 77514 168841, rowP 65543 130109, rowP 78647 91745, rowP 111811 68430, rowP 152346 69085, rowP 184740 93460, rowP 196597 132227, rowP 183381 170552, rowP 150148 193770, rowP 109615 192995, rowP 77293 168526, rowP 65549 129724, rowP 78879 91437, rowP 112180 68317, rowP 152710 69211, rowP 184960 93776, rowP 196589 132612, rowP 183148 170859, rowP 149779 193881, rowP 109251 192868, rowP 77073 168209, rowP 65558 129338, rowP 79112 91131, rowP 112549 68207, rowP 153073 69339, rowP 185178 94093, rowP 196579 132997, rowP 182913 171164, rowP 149409 193990, rowP 108888 192739, rowP 76856 167891, rowP 65570 128953, rowP 79348 90827, rowP 112919 68100, rowP 153436 69469, rowP 185395 94412, rowP 196567 133382, rowP 182676 171468, rowP 149039 194096, rowP 108526 192608, rowP 76641 167572]⟩
def rowsW_row75 : TRow := ⟨534, [rowP 183766 170037, rowP 150273 193731, rowP 109256 192870, rowP 76788 167790, rowP 65593 128320, rowP 80060 89928, rowP 114518 67661, rowP 155463 70244, rowP 186849 96665, rowP 196376 136570, rowP 180311 174320, rowP 144948 195122, rowP 104147 190822, rowP 73898 163106, rowP 66055 122836, rowP 83692 85793, rowP 119896 66495, rowP 160481 72505, rowP 189539 101466, rowP 195685 142030, rowP 176508 178299, rowP 139525 196060, rowP 99229 188352, rowP 71412 158196, rowP 66975 117410, rowP 87658 81978, rowP 125354 65785, rowP 165291 75179, rowP 191817 106476, rowP 194537 147413, rowP 172386 181945, rowP 134043 196540, rowP 94535 185478, rowP 69347 153094, rowP 68348 112080, rowP 91930 78508, rowP 130852 65536, rowP 169860 78247, rowP 193667 111660, rowP 192943 152680, rowP 167971 185232, rowP 128539 196559, rowP 90099 182221, rowP 67716 147838, rowP 70162 106884, rowP 96478 75409, rowP 136351 65749, rowP 174155 81688, rowP 195075 116980, rowP 190911 157795, rowP 163297 188137, rowP 123054 196115, rowP 85952 178603, rowP 66533 142463, rowP 72406 101859, rowP 101271 72703, rowP 141814 66422, rowP 178147 85477, rowP 196031 122400, rowP 188458 162722, rowP 158395 190640, rowP 117624 195213, rowP 82123 174649, rowP 65805 137008]⟩
def rowsW_row76 : TRow := ⟨583, [rowP 183460 170447, rowP 149292 194024, rowP 107813 192342, rowP 75667 166076, rowP 65751 125765, rowP 82044 87583, rowP 118008 66851, rowP 159215 71886, rowP 189129 100669, rowP 195748 141650, rowP 176417 178387, rowP 138891 196139, rowP 98228 187784, rowP 70743 156673, rowP 67464 115290, rowP 89706 80239, rowP 128546 65584, rowP 168399 77205, rowP 193275 110439, rowP 193192 151951, rowP 168185 185086, rowP 128286 196548, rowP 89505 181739, rowP 67402 146599, rowP 70845 105230, rowP 98454 74229, rowP 139150 66035, rowP 176605 83937, rowP 195790 120750, rowP 189007 161705, rowP 158979 190369, rowP 117753 195240, rowP 81871 174365, rowP 65730 136118, rowP 75807 95847, rowP 108057 69709, rowP 149542 68192, rowP 183616 91905, rowP 196607 131332, rowP 183303 170655, rowP 149041 194096, rowP 107570 192249, rowP 75528 165855, rowP 65772 125505, rowP 82217 87388, rowP 118264 66799, rowP 159450 71998, rowP 189249 100900, rowP 195705 141907, rowP 176228 178567, rowP 138632 196170, rowP 98003 187653, rowP 70642 156433, rowP 67527 115038, rowP 89909 80075, rowP 128807 65575, rowP 168613 77354, rowP 193356 110686, rowP 193109 152198, rowP 167969 185233, rowP 128025 196537, rowP 89303 181573, rowP 67340 146346, rowP 70949 104991]⟩
def rowsW_row77 : TRow := ⟨633, [rowP 183151 170855, rowP 148306 194301, rowP 106384 191780, rowP 74600 164327, rowP 66008 123218, rowP 84135 85334, rowP 121538 66233, rowP 162856 73759, rowP 191121 104823, rowP 194725 146666, rowP 172188 182105, rowP 132766 196586, rowP 92648 184162, rowP 68309 149935, rowP 69745 107962, rowP 96367 75479, rowP 137240 65826, rowP 175581 82969, rowP 195642 119865, rowP 189186 161364, rowP 158864 190422, rowP 117128 195107, rowP 81118 173494, rowP 65623 134459, rowP 77006 94033, rowP 110592 68818, rowP 152588 69168, rowP 185748 94941, rowP 196454 135552, rowP 180309 174322, rowP 143943 195331, rowP 102292 189950, rowP 72459 160389, rowP 66697 118788, rowP 87372 82232, rowP 125993 65733, rowP 166700 76066, rowP 192775 108989, rowP 193510 150980, rowP 168604 184796, rowP 128283 196548, rowP 89108 181411, rowP 67166 145601, rowP 71469 103823, rowP 100248 73236, rowP 141686 66401, rowP 178765 86124, rowP 196257 124305, rowP 186980 165266, rowP 154742 192184, rowP 112783 194004, rowP 78335 169980, rowP 65545 129977, rowP 79664 90424, rowP 114895 67563, rowP 156769 70784, rowP 188090 98763, rowP 195995 140011, rowP 177237 177587, rowP 139521 196061, rowP 98334 187845, rowP 70592 156314, rowP 67687 114417, rowP 90813 79359]⟩
def rowsW_row78 : TRow := ⟨685, [rowP 182838 171261, rowP 147316 194562, rowP 104968 191184, rowP 73589 162547, rowP 66364 120683, rowP 86330 83184, rowP 125097 65808, rowP 166374 75856, rowP 192817 109106, rowP 193314 151586, rowP 167656 185445, rowP 126625 196457, rowP 87463 179992, rowP 66625 142971, rowP 72868 100950, rowP 103568 71586, rowP 145826 67218, rowP 181884 89682, rowP 196590 129538, rowP 183764 170038, rowP 148797 194165, rowP 106382 191779, rowP 74341 163883, rowP 66139 122200, rowP 85222 84244, rowP 123571 65966, rowP 165072 75045, rowP 192286 107667, rowP 193777 150124, rowP 168919 184574, rowP 128157 196543, rowP 88620 180999, rowP 66921 144476, rowP 72179 102320, rowP 102184 72246, rowP 144328 66890, rowP 180901 88504, rowP 196536 128005, rowP 184662 168795, rowP 150269 193733, rowP 107809 192340, rowP 75124 165202, rowP 65949 123722, rowP 84139 85330, rowP 122050 66159, rowP 163752 74265, rowP 191722 106241, rowP 194206 148651, rowP 170160 183674, rowP 129689 196593, rowP 89799 181979, rowP 67252 145974, rowP 71522 103706, rowP 100815 72938, rowP 142822 66598, rowP 179891 87350, rowP 196446 126474, rowP 185530 167530, rowP 151730 193266, rowP 109249 192868, rowP 75938 166502, rowP 65795 125248, rowP 83081 86441, rowP 120533 66388]⟩
def rowsW_row79 : TRow := ⟨738, [rowP 182523 171664, rowP 146322 194808, rowP 103566 190556, rowP 72633 160735, rowP 66819 118164, rowP 88623 81141, rowP 128673 65579, rowP 169754 78169, rowP 194207 113498, rowP 191523 156381, rowP 162854 188385, rowP 120524 195753, rowP 82728 175319, rowP 65711 135865, rowP 76789 94351, rowP 111199 68621, rowP 154152 69734, rowP 187183 97212, rowP 196096 139245, rowP 177059 177764, rowP 138254 196213, rowP 96363 186662, rowP 69390 153216, rowP 68931 110252, rowP 95181 76237, rowP 136859 65792, rowP 176049 83406, rowP 195906 121509, rowP 187895 163722, rowP 155459 191901, rowP 112540 193933, rowP 77587 168945, rowP 65623 127677, rowP 81792 87868, rowP 119143 66630, rowP 161621 73091, rowP 190968 104474, rowP 194569 147290, rowP 170877 183134, rowP 130075 196600, rowP 89701 181899, rowP 67110 145351, rowP 72012 102665, rowP 102300 72189, rowP 144955 67023, rowP 181642 89388, rowP 196593 129669, rowP 183379 170554, rowP 147682 194467, rowP 104845 191131, rowP 73281 161979, rowP 66558 119541, rowP 87565 82060, rowP 127272 65646, rowP 168613 77354, rowP 193817 112152, rowP 192051 155082, rowP 164073 187692, rowP 121910 195964, rowP 83685 176343, rowP 65829 137263, rowP 76016 95521, rowP 109868 69060, rowP 152834 69254]⟩
def rowsW_row80 : TRow := ⟨792, [rowP 182204 172065, rowP 145324 195039, rowP 102180 189895, rowP 71735 158895, rowP 67372 115664, rowP 91009 79206, rowP 132256 65546, rowP 172982 80689, rowP 195286 117977, rowP 189363 161022, rowP 157818 190901, rowP 114515 194482, rowP 78491 170189, rowP 65578 128702, rowP 81454 88257, rowP 119140 66631, rowP 162071 73331, rowP 191375 105411, rowP 194172 148771, rowP 169232 184351, rowP 127519 196511, rowP 87367 179906, rowP 66426 141836, rowP 73901 99033, rowP 106506 70314, rowP 149909 68301, rowP 185032 93880, rowP 196436 135807, rowP 179108 175652, rowP 140665 195902, rowP 98005 187654, rowP 69880 154535, rowP 68652 111102, rowP 94862 76447, rowP 136988 65803, rowP 176513 83849, rowP 196064 122652, rowP 187047 165156, rowP 153425 192678, rowP 109977 193120, rowP 75801 166288, rowP 65921 123976, rowP 84678 84783, rowP 123828 65937, rowP 166162 75721, rowP 193072 109836, rowP 192728 153284, rowP 165283 186969, rowP 122799 196083, rowP 83952 176621, rowP 65817 137136, rowP 76365 94986, rowP 110960 68698, rowP 154395 69826, rowP 187579 97876, rowP 195923 140517, rowP 175761 179007, rowP 135956 196425, rowP 94003 185117, rowP 68344 150052, rowP 70258 106644, rowP 98903 73974, rowP 141688 66401, rowP 179807 87255]⟩
def rowsW_row81 : TRow := ⟨847, [rowP 181882 172463, rowP 144323 195254, rowP 100809 189202, rowP 70895 157027, rowP 68023 113189, rowP 93484 77386, rowP 135836 65709, rowP 176047 83405, rowP 196047 122521, rowP 186848 165480, rowP 152584 192976, rowP 108652 192653, rowP 74795 164657, rowP 66228 121567, rowP 86801 82749, rowP 127268 65646, rowP 169444 77944, rowP 194376 114117, rowP 190861 157909, rowP 160476 189640, rowP 116878 195052, rowP 79658 171712, rowP 65543 130109, rowP 80875 88938, rowP 118764 66701, rowP 162185 73392, rowP 191623 106003, rowP 193851 149879, rowP 167866 185303, rowP 125347 196357, rowP 85400 178072, rowP 65977 138666, rowP 75807 95847, rowP 110471 68857, rowP 154393 69826, rowP 187835 98317, rowP 195768 141527, rowP 174628 180039, rowP 133914 196546, rowP 91923 183629, rowP 67524 147094, rowP 71683 103359, rowP 102530 72077, rowP 146203 67306, rowP 183076 91191, rowP 196579 132997, rowP 180644 173938, rowP 142432 195615, rowP 99114 188288, rowP 70158 155248, rowP 68575 111344, rowP 95077 76305, rowP 137755 65877, rowP 177429 84747, rowP 196271 124434, rowP 185813 167104, rowP 150756 193582, rowP 106852 191968, rowP 73833 162989, rowP 66536 119666, rowP 88240 81469, rowP 129192 65562, rowP 170988 79095, rowP 194847 115984]⟩
def rowsW_row82 : TRow := ⟨901, [rowP 181557 172859, rowP 143319 195453, rowP 99455 188477, rowP 70113 155135, rowP 68769 110740, rowP 96041 75684, rowP 139402 66067, rowP 178937 86307, rowP 196487 127107, rowP 183993 169728, rowP 147191 194594, rowP 102986 190284, rowP 71680 158778, rowP 67653 114546, rowP 92754 77904, rowP 135454 65682, rowP 176141 83493, rowP 196128 123157, rowP 186234 166456, rowP 151004 193503, rowP 106619 191875, rowP 73465 162320, rowP 66770 118413, rowP 89608 80320, rowP 131491 65537, rowP 173181 80854, rowP 195530 119236, rowP 188273 163054, rowP 154744 192183, rowP 110342 193243, rowP 75461 165747, rowP 66122 122326, rowP 86614 82921, rowP 127526 65631, rowP 170066 78399, rowP 194696 115359, rowP 190103 159535, rowP 158398 190639, rowP 114141 194383, rowP 77660 169048, rowP 65712 126271, rowP 83783 85698, rowP 123574 65966, rowP 166808 76136, rowP 193629 111539, rowP 191717 155912, rowP 161951 188877, rowP 118002 195291, rowP 80055 172209, rowP 65541 130233, rowP 81125 88642, rowP 119649 66539, rowP 163420 74075, rowP 192333 107790, rowP 193109 152198, rowP 165391 186903, rowP 121910 195964, rowP 82637 175220, rowP 65610 134199, rowP 78649 91741, rowP 115766 67348, rowP 159913 72223, rowP 190812 104127, rowP 194273 148407]⟩
def rowsW_row83 : TRow := ⟨955, [rowP 181229 173252, rowP 142311 195636, rowP 98119 187720, rowP 69391 153218, rowP 69611 108322, rowP 98674 74103, rowP 142942 66620, rowP 181639 89384, rowP 196604 131713, rowP 180814 173740, rowP 141679 195743, rowP 97566 187395, rowP 69177 152614, rowP 69836 107722, rowP 99233 73789, rowP 143572 66739, rowP 182045 89881, rowP 196595 132354, rowP 180394 174225, rowP 141046 195844, rowP 97017 187065, rowP 68969 152007, rowP 70067 107124, rowP 99795 73480, rowP 144201 66864, rowP 182445 90381, rowP 196579 132995, rowP 179970 174706, rowP 140412 195938, rowP 96470 186729, rowP 68768 151399, rowP 70305 106529, rowP 100360 73177, rowP 144829 66996, rowP 182841 90886, rowP 196557 133636, rowP 179541 175182, rowP 139777 196027, rowP 95928 186388, rowP 68572 150788, rowP 70548 105935, rowP 100928 72879, rowP 145455 67133, rowP 183232 91394, rowP 196529 134276, rowP 179107 175654, rowP 139141 196109, rowP 95388 186041, rowP 68382 150176, rowP 70796 105344, rowP 101499 72587, rowP 146080 67277, rowP 183617 91906, rowP 196495 134916, rowP 178668 176122, rowP 138504 196185, rowP 94852 185689, rowP 68198 149561, rowP 71051 104756, rowP 102072 72301, rowP 146703 67427, rowP 183998 92422, rowP 196454 135556, rowP 178225 176585]⟩
def rowsW_row84 : TRow := ⟨1010, [rowP 180898 173642, rowP 141301 195804, rowP 96800 186932, rowP 68729 151280, rowP 70546 105940, rowP 101379 72648, rowP 146448 67365, rowP 184144 92624, rowP 196397 136315, rowP 177332 177493, rowP 136089 196415, rowP 92440 184011, rowP 67312 146227, rowP 72751 101178, rowP 106149 70459, rowP 151496 68799, rowP 187051 96993, rowP 195768 141525, rowP 173470 181045, rowP 130845 196607, rowP 88329 180751, rowP 66304 141077, rowP 75329 96607, rowP 111079 68660, rowP 156413 70633, rowP 189598 101582, rowP 194725 146668, rowP 169335 184277, rowP 125602 196379, rowP 84491 177171, rowP 65711 135863, rowP 78266 92258, rowP 116136 67260, rowP 161167 72854, rowP 191770 106359, rowP 193273 151711, rowP 164956 187168, rowP 120394 195732, rowP 80952 173297, rowP 65537 130618, rowP 81541 88157, rowP 121290 66270, rowP 165728 75449, rowP 193552 111295, rowP 191422 156621, rowP 160359 189699, rowP 115255 194670, rowP 77734 169151, rowP 65783 125376, rowP 85133 84332, rowP 126506 65695, rowP 170068 78400, rowP 194934 116357, rowP 189184 161368, rowP 155574 191855, rowP 110217 193201, rowP 74858 164762, rowP 66448 120171, rowP 89020 80806, rowP 131751 65539, rowP 174157 81689, rowP 195907 121514, rowP 186574 165921, rowP 150632 193620]⟩
def rowsW_row85 : TRow := ⟨1062, [rowP 180564 174030, rowP 140289 195956, rowP 95500 186114, rowP 68128 149322, rowP 71573 103595, rowP 104150 71321, rowP 149907 68301, rowP 186442 96014, rowP 195868 140892, rowP 173568 180961, rowP 130462 196605, rowP 87654 180162, rowP 66104 139685, rowP 76362 94990, rowP 113407 67961, rowP 159100 71832, rowP 191070 104706, rowP 193665 150490, rowP 165613 186766, rowP 120649 195773, rowP 80789 173102, rowP 65547 129853, rowP 82387 87200, rowP 123063 66027, rowP 167660 76700, rowP 194343 113994, rowP 190048 159650, rowP 156877 191313, rowP 111072 193481, rowP 75058 165093, rowP 66469 120048, rowP 89510 80400, rowP 132900 65561, rowP 175394 82797, rowP 196188 123668, rowP 185100 168164, rowP 147559 194500, rowP 101946 189780, rowP 70593 156316, rowP 68850 110492, rowP 97572 74744, rowP 142695 66575, rowP 182127 89983, rowP 196562 133509, rowP 178932 175841, rowP 137869 196254, rowP 93478 184753, rowP 67493 146969, rowP 72636 101401, rowP 106390 70361, rowP 152228 69044, rowP 187708 98097, rowP 195458 143295, rowP 171683 182507, rowP 128025 196537, rowP 85859 178514, rowP 65829 137263, rowP 77742 92980, rowP 115766 67348, rowP 161284 72915, rowP 192009 106956, rowP 192899 152804, rowP 163518 188012, rowP 118250 195341]⟩
def rowsW_row86 : TRow := ⟨1112, [rowP 180227 174416, rowP 139274 196092, rowP 94220 185265, rowP 67589 147347, rowP 72692 101293, rowP 106979 70125, rowP 153310 69424, rowP 188524 99541, rowP 195018 145420, rowP 169545 184126, rowP 124839 196311, rowP 83249 175882, rowP 65565 133053, rowP 80628 89234, rowP 120907 66329, rowP 166267 75788, rowP 194033 112884, rowP 190325 159071, rowP 156996 191262, rowP 110708 193363, rowP 74599 164325, rowP 66721 118664, rowP 91011 79205, rowP 135328 65674, rowP 177517 84835, rowP 196488 127109, rowP 182757 171365, rowP 143190 195477, rowP 97564 187394, rowP 68689 151155, rowP 70998 104876, rowP 103338 71693, rowP 149542 68192, rowP 186512 96125, rowP 195768 141527, rowP 172682 181703, rowP 128795 196568, rowP 86046 178692, rowP 65805 137010, rowP 78191 92360, rowP 117011 67062, rowP 162860 73762, rowP 192818 109111, rowP 191909 155438, rowP 160588 189584, rowP 114511 194481, rowP 76713 167679, rowP 66088 122577, rowP 87949 81722, rowP 131366 65536, rowP 174636 82112, rowP 196128 123162, rowP 185099 168166, rowP 147061 194627, rowP 101030 189317, rowP 70017 154890, rowP 69525 108556, rowP 99799 73478, rowP 145707 67191, rowP 184298 92837, rowP 196282 137597, rowP 175667 179095, rowP 132759 196586, rowP 89007 181327]⟩
def rowsW_row87 : TRow := ⟨1160, [rowP 179887 174798, rowP 138257 196212, rowP 92960 184387, rowP 67111 145355, rowP 73899 99035, rowP 109861 69063, rowP 156646 70732, rowP 190381 103191, rowP 193852 149877, rowP 165287 186967, rowP 119263 195535, rowP 79265 171209, rowP 65702 126402, rowP 85496 83977, rowP 128546 65584, rowP 172885 80608, rowP 195887 121381, rowP 185816 167100, rowP 147809 194434, rowP 101262 189436, rowP 69926 154655, rowP 69791 107841, rowP 100926 72880, rowP 147443 67613, rowP 185607 94728, rowP 195942 140387, rowP 173175 181293, rowP 128924 196572, rowP 85769 178428, rowP 65730 136118, rowP 79034 91234, rowP 118891 66677, rowP 164964 74980, rowP 193742 111905, rowP 190541 158610, rowP 156994 191263, rowP 110219 193202, rowP 74085 163437, rowP 67030 117157, rowP 92653 77977, rowP 137881 65890, rowP 179634 87064, rowP 196606 130693, rowP 180138 174516, rowP 138632 196170, rowP 93269 184606, rowP 67195 145724, rowP 73715 99366, rowP 109504 69186, rowP 156298 70585, rowP 190219 102849, rowP 193959 149514, rowP 165609 186768, rowP 119635 195602, rowP 79497 171507, rowP 65676 126779, rowP 85225 84241, rowP 128168 65600, rowP 172593 80367, rowP 195830 121008, rowP 186023 166784, rowP 148175 194336, rowP 101599 189607, rowP 70063 155008]⟩
def rowsW_row88 : TRow := ⟨1205, [rowP 179544 175178, rowP 137238 196317, rowP 91721 183479, rowP 66696 143350, rowP 75194 96827, rowP 112790 68137, rowP 159906 72220, rowP 192007 106949, rowP 192375 154241, rowP 160820 189467, rowP 113773 194283, rowP 75735 166183, rowP 66512 119798, rowP 90909 79284, rowP 136220 65738, rowP 178850 86214, rowP 196600 130050, rowP 180225 174417, rowP 138254 196213, rowP 92543 184086, rowP 66895 144352, rowP 74667 97702, rowP 111811 68430, rowP 158985 71777, rowP 191623 106003, rowP 192729 153282, rowP 161727 188996, rowP 114761 194545, rowP 76289 167041, rowP 66345 120806, rowP 90107 79916, rowP 135201 65666, rowP 178145 85475, rowP 196576 129029, rowP 180895 173646, rowP 139269 196093, rowP 93374 184680, rowP 67110 145351, rowP 74154 98586, rowP 110837 68737, rowP 158058 71349, rowP 191225 105062, rowP 193068 152318, rowP 162626 188511, rowP 115752 194792, rowP 76856 167891, rowP 66192 121816, rowP 89314 80561, rowP 134181 65609, rowP 177429 84747, rowP 196536 128008, rowP 181553 172864, rowP 140282 195957, rowP 94214 185261, rowP 67340 146346, rowP 73654 99477, rowP 109868 69060, rowP 157123 70936, rowP 190812 104127, rowP 193391 151349, rowP 163518 188012, rowP 116748 195023, rowP 77437 168731, rowP 66056 122829]⟩
def rowsW_row89 : TRow := ⟨1245, [rowP 179198 175556, rowP 136218 196405, rowP 90504 182542, rowP 66344 141333, rowP 76574 94671, rowP 115759 67349, rowP 163080 73884, rowP 193394 110803, rowP 190596 158490, rowP 156172 191610, rowP 108412 192565, rowP 72691 160848, rowP 67988 113311, rowP 96802 75209, rowP 143824 66788, rowP 184070 92521, rowP 196158 138736, rowP 173665 180879, rowP 128542 196559, rowP 84763 177444, rowP 65588 133692, rowP 81205 88547, rowP 123317 65996, rowP 169549 78020, rowP 195337 118231, rowP 186981 165264, rowP 148919 194130, rowP 101375 189493, rowP 69609 153816, rowP 70498 106055, rowP 103571 71585, rowP 151254 68721, rowP 188215 98984, rowP 194815 146296, rowP 167547 185519, rowP 120900 195813, rowP 79657 171710, rowP 65731 126015, rowP 86521 83007, rowP 130981 65536, rowP 175489 82884, rowP 196398 125835, rowP 182598 171568, rowP 141422 195785, rowP 94746 185619, rowP 67371 146472, rowP 73840 99142, rowP 110717 68777, rowP 158408 71509, rowP 191576 105888, rowP 192597 153646, rowP 160929 189411, rowP 113398 194179, rowP 75257 165418, rowP 66771 118408, rowP 92448 78126, rowP 138646 65975, rowP 180820 88410, rowP 196562 133511, rowP 177508 177316, rowP 133782 196551, rowP 88616 180996, rowP 66007 138916, rowP 77967 92668]⟩
def rowsW_row90 : TRow := ⟨1282, [rowP 178849 175930, rowP 135196 196478, rowP 89309 181577, rowP 66055 139305, rowP 78037 92571, rowP 118762 66702, rowP 166158 75719, rowP 194539 114735, rowP 188523 162604, rowP 151371 193385, rowP 103217 190394, rowP 70160 155252, rowP 70114 107006, rowP 103105 71802, rowP 151252 68720, rowP 188463 99429, rowP 194570 147288, rowP 166263 186357, rowP 118884 195464, rowP 78110 169673, rowP 66039 122961, rowP 89213 80645, rowP 135072 65658, rowP 178763 86122, rowP 196607 130947, rowP 178934 175840, rowP 135321 196470, rowP 89405 181657, rowP 66071 139429, rowP 77964 92671, rowP 118640 66725, rowP 166053 75652, rowP 194507 114614, rowP 188583 162495, rowP 151489 193346, rowP 103330 190446, rowP 70206 155368, rowP 70068 107122, rowP 102992 71856, rowP 151134 68682, rowP 188402 99321, rowP 194600 147167, rowP 166368 186290, rowP 119007 195487, rowP 78184 169774, rowP 66024 123085, rowP 89117 80725, rowP 134948 65650, rowP 178678 86031, rowP 196607 130823, rowP 179019 175749, rowP 135445 196461, rowP 89501 181736, rowP 66087 139552, rowP 77891 92772, rowP 118517 66749, rowP 165947 75586, rowP 194476 114494, rowP 188642 162386, rowP 151607 193307, rowP 103443 190499, rowP 70252 155484, rowP 70023 107238, rowP 102880 71909]⟩
def rowsW_row91 : TRow := ⟨1313, [rowP 178497 176302, rowP 134174 196534, rowP 88137 180585, rowP 65829 137270, rowP 79581 90529, rowP 121792 66196, rowP 169131 77720, rowP 195435 118731, rowP 186165 166563, rowP 146445 194779, rowP 98228 187784, rowP 68164 149444, rowP 72868 100950, rowP 109741 69104, rowP 158404 71507, rowP 191960 106832, rowP 191863 155553, rowP 158167 190744, rowP 109495 192954, rowP 72749 160961, rowP 68237 112449, rowP 98454 74229, rowP 146699 67426, rowP 186306 95800, rowP 195386 143668, rowP 168919 184574, rowP 121534 195910, rowP 79420 171409, rowP 65854 124614, rowP 88334 81388, rowP 134434 65622, rowP 178676 86030, rowP 196607 131332, rowP 178316 176491, rowP 133914 196546, rowP 87940 180414, rowP 65805 137010, rowP 79743 90324, rowP 122050 66159, rowP 169343 77871, rowP 195484 118987, rowP 186024 166782, rowP 146192 194839, rowP 98003 187653, rowP 68091 149194, rowP 72988 100719, rowP 109988 69019, rowP 158641 71616, rowP 192056 107074, rowP 191765 155795, rowP 157929 190851, rowP 109249 192868, rowP 72630 160729, rowP 68312 112199, rowP 98680 74100, rowP 146952 67489, rowP 186446 96020, rowP 195335 143924, rowP 168706 184725, rowP 121276 195871, rowP 79260 171203, rowP 65881 124355, rowP 88532 81218, rowP 134695 65636]⟩
def rowsW_row92 : TRow := ⟨1339, [rowP 178142 176671, rowP 133151 196575, rowP 86988 179565, rowP 65667 135228, rowP 81204 88549, rowP 124842 65832, rowP 171990 79880, rowP 196080 122775, rowP 183536 170346, rowP 141426 195784, rowP 93482 184756, rowP 66720 143474, rowP 76222 95204, rowP 116633 67146, rowP 165181 75111, rowP 194507 114612, rowP 188086 163388, rowP 149535 193953, rowP 100580 189082, rowP 68808 151521, rowP 72122 102436, rowP 108656 69488, rowP 157822 71244, rowP 191913 106714, rowP 191718 155910, rowP 157347 191109, rowP 108169 192476, rowP 71898 159239, rowP 68972 110129, rowP 101041 72821, rowP 150033 68338, rowP 188340 99208, rowP 194375 148033, rowP 164736 187300, rowP 116127 194881, rowP 75939 166503, rowP 66820 118159, rowP 93908 77091, rowP 141939 66443, rowP 183845 92214, rowP 196012 139883, rowP 171584 182586, rowP 124325 196259, rowP 80869 173198, rowP 65702 126397, rowP 87373 82230, rowP 133670 65587, rowP 178502 85846, rowP 196605 131591, rowP 177779 177043, rowP 132632 196589, rowP 86605 179214, rowP 65637 134710, rowP 81542 88155, rowP 125359 65785, rowP 172395 80205, rowP 196144 123290, rowP 183223 170760, rowP 140914 195864, rowP 93058 184456, rowP 66624 142964, rowP 76508 94771, rowP 117140 67033, rowP 165623 75383]⟩
def rowsW_row93 : TRow := ⟨1359, [rowP 177784 177038, rowP 132127 196599, rowP 85864 178519, rowP 65570 133183, rowP 82902 86634, rowP 127906 65612, rowP 174727 82193, rowP 196471 126852, rowP 180647 173934, rowP 136344 196395, rowP 89013 181331, rowP 65841 137396, rowP 80141 89828, rowP 123697 65952, rowP 171490 79483, rowP 196064 122649, rowP 183304 170653, rowP 140540 195920, rowP 92336 183935, rowP 66384 141583, rowP 77591 93193, rowP 119519 66562, rowP 168084 76988, rowP 195387 118482, rowP 185744 167208, rowP 144696 195176, rowP 95821 186319, rowP 67195 145726, rowP 75263 96715, rowP 115390 67439, rowP 164525 74717, rowP 194443 114367, rowP 187958 163612, rowP 148795 194165, rowP 99451 188475, rowP 68271 149809, rowP 73166 100380, rowP 111325 68581, rowP 160826 72680, rowP 193236 110321, rowP 189935 159882, rowP 152821 192893, rowP 103213 190392, rowP 69608 153814, rowP 71310 104172, rowP 107342 69982, rowP 157005 70885, rowP 191770 106361, rowP 191668 156032, rowP 156757 191364, rowP 107090 192062, rowP 71200 157724, rowP 69702 108076, rowP 103458 71637, rowP 153075 69340, rowP 190053 102504, rowP 193150 152078, rowP 160586 189585, rowP 111067 193480, rowP 73041 161524, rowP 68349 112075, rowP 99688 73539, rowP 149055 68051, rowP 188091 98765]⟩
def rowsW_row94 : TRow := ⟨1372, [rowP 177424 177401, rowP 131103 196607, rowP 84764 177446, rowP 65536 131135, rowP 84675 84787, rowP 130976 65536, rowP 177334 84652, rowP 196607 130945, rowP 177513 177311, rowP 131230 196607, rowP 84854 177536, rowP 65536 131262, rowP 84585 84877, rowP 130850 65536, rowP 177244 84563, rowP 196607 130818, rowP 177603 177221, rowP 131357 196607, rowP 84944 177625, rowP 65536 131389, rowP 84496 84967, rowP 130723 65536, rowP 177154 84473, rowP 196606 130691, rowP 177692 177131, rowP 131484 196606, rowP 85034 177714, rowP 65537 131515, rowP 84407 85057, rowP 130596 65537, rowP 177064 84384, rowP 196606 130564, rowP 177781 177041, rowP 131611 196605, rowP 85125 177803, rowP 65538 131642, rowP 84318 85147, rowP 130469 65538, rowP 176973 84295, rowP 196604 130437, rowP 177870 176951, rowP 131737 196604, rowP 85215 177892, rowP 65539 131769, rowP 84229 85238, rowP 130342 65540, rowP 176883 84207, rowP 196603 130311, rowP 177958 176860, rowP 131864 196603, rowP 85306 177981, rowP 65541 131896, rowP 84140 85328, rowP 130215 65541, rowP 176792 84118, rowP 196601 130184, rowP 178047 176769, rowP 131991 196601, rowP 85397 178069, rowP 65542 132023, rowP 84052 85419, rowP 130089 65543, rowP 176701 84030, rowP 196600 130057]⟩
def rowsW_row95 : TRow := ⟨1401, [rowP 177060 177762, rowP 130079 196600, rowP 83690 176348, rowP 65566 129087, rowP 86517 83010, rowP 134047 65603, rowP 179802 87250, rowP 196487 135038, rowP 174150 180460, rowP 126115 196420, rowP 81036 173397, rowP 65806 125126, rowP 89508 80401, rowP 138005 65903, rowP 182365 90280, rowP 196127 138990, rowP 171082 182977, rowP 122168 196000, rowP 78566 170291, rowP 66285 121186, rowP 92651 77979, rowP 141936 66442, rowP 184740 93460, rowP 195529 142914, rowP 167866 185303, rowP 118255 195342, rowP 76289 167041, rowP 67002 117283, rowP 95935 75750, rowP 145828 67218, rowP 186918 96777, rowP 194694 146793, rowP 164517 187431, rowP 114388 194448, rowP 74212 163659, rowP 67954 113431, rowP 99348 73725, rowP 149666 68229, rowP 188892 100220, rowP 193626 150615, rowP 161044 189352, rowP 110583 193322, rowP 72344 160158, rowP 69138 109643, rowP 102877 71910, rowP 153436 69469, rowP 190653 103776, rowP 192328 154366, rowP 157461 191059, rowP 106852 191968, rowP 70691 156550, rowP 70549 105933, rowP 106510 70312, rowP 157123 70936, rowP 192196 107433, rowP 190806 158031, rowP 153782 192547, rowP 103211 190391, rowP 69260 152849, rowP 72181 102316, rowP 110233 68937, rowP 160715 72623, rowP 193515 111176, rowP 189064 161597]⟩
def rowsW_row96 : TRow := ⟨1424, [rowP 176694 178120, rowP 129056 196576, rowP 82642 175225, rowP 65660 127041, rowP 88428 81307, rowP 137112 65814, rowP 182124 89979, rowP 196112 139116, rowP 170574 183364, rowP 121030 195834, rowP 77588 168946, rowP 66649 119042, rowP 94860 76448, rowP 145077 67049, rowP 186783 96557, rowP 194632 147039, rowP 163856 187818, rowP 113156 194111, rowP 73343 162095, rowP 68613 111225, rowP 101839 72416, rowP 152830 69253, rowP 190598 103657, rowP 192192 154721, rowP 156642 191413, rowP 105553 191435, rowP 69972 154774, rowP 71521 103708, rowP 109260 69272, rowP 160254 72391, rowP 193513 111171, rowP 188826 162045, rowP 149041 194096, rowP 98336 187846, rowP 67524 147094, rowP 75331 96605, rowP 117011 67062, rowP 167236 76417, rowP 195484 118987, rowP 184587 168900, rowP 141169 195825, rowP 91614 183398, rowP 66038 139172, rowP 79983 90023, rowP 124975 65820, rowP 173672 81270, rowP 196480 126985, rowP 179539 175184, rowP 133144 196575, rowP 85489 178159, rowP 65536 131128, rowP 85408 84062, rowP 133031 65565, rowP 179463 86876, rowP 196487 135045, rowP 173757 180800, rowP 125087 196334, rowP 80054 172208, rowP 66024 123083, rowP 91524 78813, rowP 141057 66301, rowP 184522 93151, rowP 195504 143045, rowP 167330 185663]⟩
def rowsW_row97 : TRow := ⟨1439, [rowP 176325 178475, rowP 128032 196537, rowP 81621 174078, rowP 65817 125000, rowP 90404 79679, rowP 140163 66169, rowP 184294 92831, rowP 195482 143163, rowP 166802 186010, rowP 116006 194852, rowP 74535 164216, rowP 68058 113064, rowP 100584 73059, rowP 151981 68961, rowP 190436 103308, rowP 192146 154839, rowP 156053 191660, rowP 104497 190978, rowP 69390 153216, rowP 72462 101747, rowP 111811 68430, rowP 163082 73885, rowP 194539 114737, rowP 186712 165700, rowP 144445 195228, rowP 93900 185046, rowP 66363 141455, rowP 78879 91437, rowP 123700 65951, rowP 173083 80773, rowP 196463 126727, rowP 179368 175371, rowP 132378 196594, rowP 84580 177262, rowP 65558 129338, rowP 87087 82488, rowP 135841 65709, rowP 181642 89388, rowP 196142 138867, rowP 170365 183521, rowP 120267 195711, rowP 76856 167891, rowP 67003 117281, rowP 96806 75207, rowP 147818 67711, rowP 188465 99434, rowP 193587 150739, rowP 160014 189870, rowP 108526 192608, rowP 70994 157256, rowP 70647 105697, rowP 107701 69844, rowP 159221 71889, rowP 193317 110566, rowP 188885 161935, rowP 148668 194201, rowP 97560 187391, rowP 67194 145722, rowP 76366 94984, rowP 119399 66583, rowP 169657 78099, rowP 196032 122402, rowP 182198 172072, rowP 136719 196364]⟩
def rowsW_row98 : TRow := ⟨1449, [rowP 175953 178827, rowP 127010 196482, rowP 80626 172907, rowP 66039 122964, rowP 92442 78130, rowP 143194 66666, rowP 186305 95798, rowP 194601 147162, rowP 162854 188385, rowP 111074 193482, rowP 71899 159241, rowP 70020 107245, rowP 106623 70266, rowP 158636 71614, rowP 193275 110439, rowP 188706 162268, rowP 147809 194434, rowP 96363 186662, rowP 66793 143850, rowP 77739 92984, rowP 122301 66125, rowP 172391 80202, rowP 196437 126343, rowP 179282 175464, rowP 131740 196604, rowP 83776 176438, rowP 65623 127677, rowP 88723 81055, rowP 138516 65960, rowP 183616 91905, rowP 195597 142537, rowP 166907 185942, rowP 115629 194762, rowP 74085 163437, rowP 68460 111711, rowP 102300 72189, rowP 154275 69781, rowP 191624 106005, rowP 190807 158029, rowP 152337 193061, rowP 100464 189021, rowP 67883 148455, rowP 75130 96931, rowP 117638 66927, rowP 168613 77354, rowP 195925 121639, rowP 182359 171870, rowP 136466 196385, rowP 87173 179732, rowP 65549 132408, rowP 85225 84241, rowP 133799 65592, rowP 180653 88216, rowP 196256 137852, rowP 170772 183214, rowP 120265 195710, rowP 76569 167464, rowP 67227 116279, rowP 98127 74418, rowP 149792 68266, rowP 189658 101701, rowP 192596 153649, rowP 156754 191365, rowP 104725 191078]⟩
def rowsW_row99 : TRow := ⟨1452, [rowP 175579 179176, rowP 125988 196410, rowP 79660 171714, rowP 66324 120936, rowP 94539 76662, rowP 146199 67305, rowP 188150 98870, rowP 193472 151099, rowP 158749 190476, rowP 106264 191731, rowP 69699 154058, rowP 72519 101634, rowP 112914 68101, rowP 164962 74979, rowP 195261 117853, rowP 184367 169210, rowP 139271 196092, rowP 88914 181248, rowP 65610 134203, rowP 84316 85149, rowP 133026 65565, rowP 180482 88019, rowP 196229 138101, rowP 170162 183673, rowP 119009 195488, rowP 75597 165964, rowP 67785 114049, rowP 100587 73057, rowP 152952 69296, rowP 191275 105178, rowP 190964 157677, rowP 152217 193102, rowP 99901 188720, rowP 67587 147342, rowP 76014 95523, rowP 119774 66517, rowP 170783 78938, rowP 196308 124815, rowP 179968 174707, rowP 132249 196597, rowP 83775 176436, rowP 65652 127163, rowP 89512 80398, rowP 140042 66152, rowP 184815 93567, rowP 195099 145050, rowP 164294 187562, rowP 112169 193822, rowP 72174 159812, rowP 69976 107358, rowP 106985 70122, rowP 159452 71999, rowP 193705 111785, rowP 187764 163948, rowP 145441 195013, rowP 93897 185044, rowP 66208 140439, rowP 80145 89822, rowP 126764 65677, rowP 176146 83498, rowP 196603 131849, rowP 175005 179701, rowP 125214 196345, rowP 79181 171101]⟩
def rowsW_row100 : TRow := ⟨1448, [rowP 175202 179522, rowP 124968 196323, rowP 78721 170498, rowP 66672 118918, rowP 96692 75277, rowP 149170 68084, rowP 189825 102038, rowP 192100 154957, rowP 154507 192274, rowP 101606 189610, rowP 67953 148706, rowP 75532 96282, rowP 119392 66585, rowP 170882 79013, rowP 196366 125449, rowP 179196 175557, rowP 130589 196606, rowP 82297 174844, rowP 65867 124488, rowP 92032 78432, rowP 143699 66764, rowP 187118 97104, rowP 193924 149633, rowP 159672 190037, rowP 106737 191922, rowP 69698 154056, rowP 72752 101175, rowP 113903 67824, rowP 166269 75789, rowP 195643 119867, rowP 182835 171265, rowP 136213 196405, rowP 86232 178867, rowP 65543 130106, rowP 87660 81976, rowP 138135 65917, rowP 183997 92421, rowP 195285 144172, rowP 164626 187366, rowP 112047 193785, rowP 71897 159237, rowP 70402 106289, rowP 108540 69531, rowP 161396 72973, rowP 194443 114369, rowP 186093 166675, rowP 141800 195723, rowP 90498 182538, rowP 65701 135732, rowP 83607 85882, rowP 132519 65551, rowP 180485 88022, rowP 196172 138615, rowP 169332 184280, rowP 117498 195186, rowP 74531 164210, rowP 68499 111586, rowP 103343 71691, rowP 156300 70586, rowP 192777 108993, rowP 188945 161823, rowP 147307 194565, rowP 95064 185829, rowP 66342 141323]⟩
def rowsW_row101 : TRow := ⟨1438, [rowP 174822 179866, rowP 123949 196219, rowP 77812 169260, rowP 67084 116911, rowP 98897 73977, rowP 152102 69001, rowP 191324 105293, rowP 190489 158723, rowP 150150 193769, rowP 97127 187132, rowP 66672 143223, rowP 79032 91236, rowP 125991 65733, rowP 176327 83670, rowP 196575 133122, rowP 173274 181210, rowP 121915 195965, rowP 76643 167575, rowP 67558 114917, rowP 100699 72999, rowP 154033 69690, rowP 192101 107190, rowP 189595 160568, rowP 148179 194335, rowP 95390 186042, rowP 66323 141203, rowP 80304 89627, rowP 128037 65606, rowP 177787 85109, rowP 196479 135169, rowP 171685 182506, rowP 119890 195646, rowP 75528 165855, rowP 68094 112938, rowP 102530 72077, rowP 155942 70438, rowP 192818 109111, rowP 188643 162384, rowP 146192 194839, rowP 93688 184899, rowP 66038 139172, rowP 81625 88060, rowP 130086 65543, rowP 179202 86592, rowP 196319 137213, rowP 170056 183751, rowP 117875 195265, rowP 74467 164101, rowP 68692 110977, rowP 104390 71213, rowP 157826 71245, rowP 193475 111053, rowP 187636 164169, rowP 144190 195281, rowP 92022 183704, rowP 65817 137134, rowP 82995 86534, rowP 132137 65544, rowP 180570 88120, rowP 196095 139251, rowP 168390 184945, rowP 115873 194821, rowP 73462 162314, rowP 69351 109035]⟩
def rowsW_row102 : TRow := ⟨1421, [rowP 174439 180206, rowP 122932 196100, rowP 76931 168001, rowP 67557 114919, rowP 101151 72764, rowP 154987 70055, rowP 192643 108624, rowP 188645 162380, rowP 145698 194955, rowP 92855 184311, rowP 65867 137651, rowP 82990 86539, rowP 132641 65554, rowP 181231 88893, rowP 195886 140766, rowP 166694 186081, rowP 113402 194181, rowP 72064 159586, rowP 70645 105701, rowP 110106 68980, rowP 163750 74264, rowP 195287 117980, rowP 183381 170552, rowP 136087 196415, rowP 85400 178072, rowP 65611 127933, rowP 90107 79916, rowP 142316 66507, rowP 186918 96777, rowP 193739 150247, rowP 158165 190745, rowP 104261 190873, rowP 68495 150544, rowP 75063 97042, rowP 119522 66561, rowP 171794 79723, rowP 196517 127623, rowP 176965 177856, rowP 126365 196438, rowP 78950 170799, rowP 66795 118284, rowP 98125 74419, rowP 151743 68881, rowP 191377 105416, rowP 190213 159307, rowP 149039 194096, rowP 95710 186249, rowP 66303 141073, rowP 80713 89131, rowP 129192 65562, rowP 178942 86312, rowP 196307 137342, rowP 169539 184130, rowP 116748 195023, rowP 73646 162652, rowP 69394 108916, rowP 106868 70169, rowP 160715 72623, rowP 194509 114619, rowP 185386 167745, rowP 139518 196061, rowP 87937 180411, rowP 65536 131382, rowP 87472 82143]⟩
def rowsW_row103 : TRow := ⟨1399, [rowP 174054 180543, rowP 121917 195965, rowP 76081 166723, rowP 68093 112942, rowP 103451 71640, rowP 157820 71243, rowP 193778 112024, rowP 186578 165915, rowP 141174 195824, rowP 88817 181166, rowP 65543 132030, rowP 87370 82234, rowP 139276 66051, rowP 185535 94620, rowP 194308 148278, rowP 159558 190093, rowP 105201 191285, rowP 68650 151034, rowP 75062 97044, rowP 120024 66473, rowP 172589 80364, rowP 196579 129155, rowP 175482 179265, rowP 123819 196205, rowP 77147 168315, rowP 67590 114792, rowP 101725 72473, rowP 156059 70486, rowP 193195 110198, rowP 187573 164277, rowP 143063 195501, rowP 90299 182380, rowP 65599 133945, rowP 85961 83532, rowP 137371 65839, rowP 184446 93043, rowP 194785 146421, rowP 161271 189235, rowP 106972 192016, rowP 69260 152851, rowP 74091 98696, rowP 118140 66824, rowP 171089 79172, rowP 196495 127241, rowP 176873 177946, rowP 125726 196389, rowP 78259 169876, rowP 67141 116655, rowP 100025 73356, rowP 154277 69781, rowP 192558 108391, rowP 188519 162611, rowP 144941 195123, rowP 91817 183551, rowP 65711 135858, rowP 84590 84872, rowP 135461 65683, rowP 183311 91499, rowP 195206 144552, rowP 162959 188327, rowP 108765 192694, rowP 69924 154649, rowP 73169 100376, rowP 116267 67230]⟩
def rowsW_row104 : TRow := ⟨1372, [rowP 173666 180878, rowP 120904 195814, rowP 75260 165424, rowP 68690 110984, rowP 105793 70607, rowP 160594 72562, rowP 194726 115480, rowP 184293 169314, rowP 136599 196374, rowP 85036 177716, rowP 65702 126402, rowP 92134 78357, rowP 145826 67218, rowP 189188 100783, rowP 191863 155553, rowP 151977 193184, rowP 97455 187329, rowP 66468 142088, rowP 80710 89134, rowP 130211 65541, rowP 180314 87826, rowP 195942 140387, rowP 166154 186427, rowP 111805 193711, rowP 70944 157142, rowP 72179 102320, rowP 114645 67628, rowP 168611 77352, rowP 196296 124686, rowP 178316 176491, rowP 127261 196497, rowP 78873 170698, rowP 67030 117157, rowP 100022 73357, rowP 154753 69964, rowP 192904 109352, rowP 187766 163946, rowP 142936 195525, rowP 89799 181979, rowP 65558 132793, rowP 87183 82401, rowP 139535 66084, rowP 185961 95265, rowP 193959 149514, rowP 157929 190851, rowP 103096 190337, rowP 67849 148330, rowP 76864 94241, rowP 123830 65937, rowP 175866 83234, rowP 196541 134023, rowP 171380 182745, rowP 117999 195291, rowP 73770 162876, rowP 69658 108195, rowP 108542 69530, rowP 163199 73951, rowP 195363 118362, rowP 182517 171671, rowP 133653 196557, rowP 82982 175595, rowP 65979 123463, rowP 94547 76657, rowP 148686 67947]⟩
def rowsW_row105 : TRow := ⟨1340, [rowP 173276 181209, rowP 119894 195647, rowP 74471 164107, rowP 69348 109044, rowP 108174 69666, rowP 163303 74009, rowP 195483 118982, rowP 181800 172563, rowP 131998 196601, rowP 81536 173981, rowP 66344 120808, rowP 97240 74943, rowP 152224 69043, rowP 192147 107308, rowP 188584 162493, rowP 144070 195305, rowP 90301 182382, rowP 65562 132924, rowP 87466 82147, rowP 140419 66206, rowP 186716 96449, rowP 193393 151345, rowP 155696 191805, rowP 100466 189022, rowP 67028 144977, rowP 79190 91031, rowP 128293 65594, rowP 179374 86779, rowP 196063 139501, rowP 166477 186221, rowP 111681 193673, rowP 70692 156552, rowP 72694 101288, rowP 116262 67231, rowP 170375 78629, rowP 196503 127367, rowP 176042 178743, rowP 123562 196176, rowP 76428 167253, rowP 68202 112568, rowP 104740 71058, rowP 160026 72279, rowP 194697 115361, rowP 184064 169629, rowP 135700 196444, rowP 84040 176712, rowP 65868 124483, rowP 94121 76945, rowP 148684 67947, rowP 190707 103894, rowP 190268 159192, rowP 147680 194468, rowP 93267 184604, rowP 65771 136624, rowP 84771 84690, rowP 136737 65781, rowP 184670 93360, rowP 194439 147790, rowP 159089 190316, rowP 103790 190659, rowP 67916 148575, rowP 77010 94027, rowP 124596 65856, rowP 176793 84120]⟩
def rowsW_row106 : TRow := ⟨1303, [rowP 172883 181537, rowP 118887 195465, rowP 73712 162771, rowP 70067 107126, rowP 110589 68818, rowP 165942 75582, rowP 196047 122521, rowP 179110 175650, rowP 127392 196504, rowP 78338 169984, rowP 67464 115290, rowP 102642 72023, rowP 158404 71507, rowP 194376 114117, rowP 184515 169002, rowP 135960 196425, rowP 83866 176531, rowP 65949 123724, rowP 95181 76237, rowP 150399 68450, rowP 191623 106003, rowP 189007 161705, rowP 144445 195228, rowP 90200 182301, rowP 65547 132283, rowP 88334 81388, rowP 142064 66464, rowP 187835 98317, rowP 192509 153884, rowP 152701 192935, rowP 97234 187196, rowP 66265 140822, rowP 82217 87388, rowP 133540 65582, rowP 183076 91191, rowP 194960 145674, rowP 160588 189584, rowP 104845 191131, rowP 68091 149194, rowP 76935 94136, rowP 124975 65820, rowP 177429 84747, rowP 196319 137213, rowP 167969 185233, rowP 112905 194039, rowP 70994 157256, rowP 72579 101515, rowP 116514 67173, rowP 170988 79095, rowP 196563 128648, rowP 174720 179956, rowP 121276 195871, rowP 74923 164870, rowP 69223 109399, rowP 108302 69618, rowP 163866 74331, rowP 195687 120124, rowP 180725 173844, rowP 129814 196595, rowP 79813 171907, rowP 66924 117653, rowP 100478 73114, rowP 156183 70537, rowP 193706 111788]⟩
def rowsW_row107 : TRow := ⟨1262, [rowP 172488 181862, rowP 117882 195267, rowP 72985 161418, rowP 70844 105232, rowP 113036 68066, rowP 168503 77277, rowP 196418 126085, rowP 176232 178564, rowP 122804 196084, rowP 75462 165749, rowP 69053 109889, rowP 108295 69621, rowP 164302 74585, rowP 195849 121128, rowP 179714 174990, rowP 127774 196525, rowP 78262 169880, rowP 67621 114669, rowP 103686 71532, rowP 159908 72221, rowP 194905 116229, rowP 182914 171162, rowP 132764 196586, rowP 81367 173785, rowP 66557 119544, rowP 99235 73788, rowP 155347 70197, rowP 193590 111415, rowP 185814 167102, rowP 137743 196267, rowP 84761 177443, rowP 65867 124485, rowP 94969 76376, rowP 150646 68527, rowP 191914 106716, rowP 188397 162833, rowP 142684 195571, rowP 88423 180832, rowP 65555 129465, rowP 90913 79281, rowP 145831 67219, rowP 189884 102158, rowP 190647 158379, rowP 147557 194500, rowP 92332 183932, rowP 65623 134454, rowP 87089 82487, rowP 140930 66281, rowP 187514 97767, rowP 192552 153768, rowP 152335 193062, rowP 96466 186726, rowP 66070 139424, rowP 83520 85974, rowP 135972 65719, rowP 184817 93569, rowP 194101 149024, rowP 156990 191265, rowP 100801 189198, rowP 66894 144345, rowP 80227 89722, rowP 130986 65536, rowP 181808 89589, rowP 195284 144177]⟩
def rowsW_row108 : TRow := ⟨1217, [rowP 172089 182184, rowP 116881 195053, rowP 72290 160049, rowP 71681 103363, rowP 115510 67410, rowP 170983 79090, rowP 196592 129665, rowP 173177 181292, rowP 118257 195342, rowP 72925 161304, rowP 71100 104644, rowP 114148 67758, rowP 169858 78246, rowP 196547 128259, rowP 174245 180376, rowP 119640 195603, rowP 73588 162545, rowP 70547 105937, rowP 112792 68136, rowP 168715 77425, rowP 196472 126854, rowP 175294 179438, rowP 121027 195833, rowP 74276 163771, rowP 70021 107242, rowP 111446 68543, rowP 167555 76630, rowP 196366 125451, rowP 176322 178478, rowP 122420 196034, rowP 74991 164983, rowP 69524 108558, rowP 110108 68979, rowP 166378 75859, rowP 196230 124051, rowP 177329 177496, rowP 123816 196205, rowP 75732 166179, rowP 69055 109885, rowP 108780 69443, rowP 165185 75114, rowP 196065 122654, rowP 178315 176492, rowP 125216 196345, rowP 76499 167359, rowP 68614 111221, rowP 107462 69936, rowP 163976 74394, rowP 195869 121261, rowP 179279 175468, rowP 126618 196456, rowP 77290 168522, rowP 68202 112566, rowP 106156 70457, rowP 162751 73701, rowP 195643 119872, rowP 180221 174423, rowP 128023 196537, rowP 78106 169667, rowP 67820 113920, rowP 104860 71005, rowP 161513 73034, rowP 195388 118489, rowP 181140 173358]⟩
def rowsW_row109 : TRow := ⟨1171, [rowP 171689 182503, rowP 115883 194823, rowP 71627 158663, rowP 72576 101521, rowP 118008 66851, rowP 173375 81018, rowP 196571 133248, rowP 169958 183824, rowP 113773 194283, rowP 70743 156673, rowP 73590 99594, rowP 120149 66452, rowP 175014 82450, rowP 196463 135423, rowP 168185 185086, rowP 111683 193674, rowP 69926 154655, rowP 74667 97702, rowP 122301 66125, rowP 176605 83937, rowP 196282 137592, rowP 166370 186289, rowP 109615 192995, rowP 69176 152611, rowP 75807 95847, rowP 124463 65870, rowP 178145 85475, rowP 196030 139755, rowP 164517 187431, rowP 107570 192249, rowP 68495 150544, rowP 77007 94031, rowP 126632 65686, rowP 179634 87064, rowP 195705 141907, rowP 162626 188511, rowP 105551 191434, rowP 67883 148455, rowP 78267 92256, rowP 128807 65575, rowP 181069 88701, rowP 195310 144048, rowP 160701 189527, rowP 103560 190553, rowP 67340 146346, rowP 79585 90523, rowP 130983 65536, rowP 182448 90385, rowP 194843 146175, rowP 158743 190479, rowP 101599 189607, rowP 66868 144221, rowP 80961 88836, rowP 133160 65569, rowP 183771 92114, rowP 194307 148285, rowP 156754 191365, rowP 99671 188595, rowP 66467 142081, rowP 82391 87194, rowP 135335 65674, rowP 185036 93886, rowP 193700 150375, rowP 154738 192185]⟩
def rowsW_row110 : TRow := ⟨1121, [rowP 171286 182819, rowP 114888 194578, rowP 70996 157262, rowP 73528 99708, rowP 120526 66389, rowP 175674 83055, rowP 196354 136825, rowP 166587 186150, rowP 109375 192912, rowP 68929 151887, rowP 76504 94777, rowP 126246 65713, rowP 179717 87156, rowP 195597 142535, rowP 161615 189055, rowP 104030 190768, rowP 67341 146351, rowP 79901 90126, rowP 132003 65542, rowP 183385 91596, rowP 194342 148155, rowP 156406 191513, rowP 98893 188164, rowP 66246 140696, rowP 83693 85792, rowP 137752 65877, rowP 186649 96342, rowP 192597 153644, rowP 151002 193503, rowP 94005 185118, rowP 65651 134968, rowP 87852 81807, rowP 143450 66715, rowP 189483 101355, rowP 190378 158959, rowP 145444 195012, rowP 89403 181655, rowP 65562 129209, rowP 92344 78203, rowP 149053 68050, rowP 191866 106598, rowP 187701 164058, rowP 139774 196027, rowP 85123 177802, rowP 65978 123465, rowP 97135 75007, rowP 154516 69873, rowP 193780 112030, rowP 184586 168902, rowP 134038 196540, rowP 81198 173587, rowP 66898 117780, rowP 102188 72244, rowP 159799 72167, rowP 195210 117609, rowP 181058 173455, rowP 128279 196548, rowP 77658 169044, rowP 68312 112197, rowP 107465 69935, rowP 164859 74917, rowP 196144 123292, rowP 177144 177679, rowP 122541 196050]⟩
def rowsW_row111 : TRow := ⟨1070, [rowP 170880 183131, rowP 113898 194317, rowP 70399 155847, rowP 74536 97925, rowP 123060 66027, rowP 177875 85197, rowP 195942 140385, rowP 163078 188260, rowP 105084 191235, rowP 67494 146973, rowP 79820 90227, rowP 132385 65549, rowP 183919 92314, rowP 193960 149510, rowP 154626 192228, rowP 96798 186931, rowP 65879 137777, rowP 86145 83358, rowP 141684 66400, rowP 188890 100218, rowP 190702 158260, rowP 145696 194955, rowP 89208 181493, rowP 65588 128444, rowP 93382 77458, rowP 150767 68565, rowP 192688 108748, rowP 186233 166458, rowP 136468 196385, rowP 82467 175032, rowP 66626 119165, rowP 101384 72646, rowP 159450 71998, rowP 195235 117731, rowP 180644 173938, rowP 127132 196489, rowP 76713 167679, rowP 68972 110127, rowP 109988 69019, rowP 167557 76631, rowP 196480 126985, rowP 174049 180548, rowP 117875 195265, rowP 72062 159582, rowP 72579 101515, rowP 119020 66653, rowP 174923 82368, rowP 196397 136322, rowP 166582 186153, rowP 108886 192738, rowP 68609 150907, rowP 77373 93502, rowP 128297 65594, rowP 181400 89095, rowP 194988 145552, rowP 158393 190641, rowP 100348 188959, rowP 66424 141829, rowP 83257 86252, rowP 137631 65865, rowP 186854 96673, rowP 192281 154489, rowP 149650 193919, rowP 92433 184006]⟩
def rowsW_row112 : TRow := ⟨1016, [rowP 170472 183441, rowP 112912 194041, rowP 69835 154419, rowP 75599 96175, rowP 125607 65764, rowP 179973 87441, rowP 195336 143917, rowP 159443 190148, rowP 100922 189261, rowP 66447 141963, rowP 83515 85979, rowP 138513 65959, rowP 187576 97872, rowP 191572 156264, rowP 147314 194563, rowP 90101 182222, rowP 65566 129085, rowP 93276 77532, rowP 151131 68681, rowP 192987 109591, rowP 185460 167634, rowP 134554 196515, rowP 80870 173200, rowP 67226 116284, rowP 104503 71162, rowP 162971 73823, rowP 195997 122144, rowP 177239 177585, rowP 121659 195928, rowP 73586 162543, rowP 71363 104057, rowP 116761 67117, rowP 173574 81186, rowP 196487 135043, rowP 167227 185732, rowP 109129 192825, rowP 68533 150665, rowP 77816 92877, rowP 129574 65553, rowP 182527 90484, rowP 194440 147788, rowP 155811 191758, rowP 97451 187327, rowP 65906 138027, rowP 86335 83180, rowP 142445 66530, rowP 189484 101357, rowP 189934 159884, rowP 143436 195430, rowP 87077 179646, rowP 65806 125119, rowP 96590 75340, rowP 154875 70011, rowP 194175 113383, rowP 183145 170863, rowP 130582 196606, rowP 78409 170080, rowP 68239 112442, rowP 108183 69662, rowP 166382 75861, rowP 196418 126095, rowP 174335 180297, rowP 117746 195239, rowP 71785 159001]⟩
def rowsW_row113 : TRow := ⟨961, [rowP 170062 183747, rowP 111930 193750, rowP 69305 152977, rowP 76717 94458, rowP 128161 65600, rowP 181964 89780, rowP 194538 147410, rowP 155698 191804, rowP 96908 186999, rowP 65794 136886, rowP 87561 82063, rowP 144576 66942, rowP 190651 103772, rowP 188460 162718, rowP 139779 196026, rowP 84044 176715, rowP 66406 120428, rowP 101153 72763, rowP 160138 72334, rowP 195576 119488, rowP 178758 176026, rowP 123310 196146, rowP 74149 163549, rowP 71101 104642, rowP 116635 67145, rowP 173864 81435, rowP 196427 135936, rowP 166045 186496, rowP 107331 192156, rowP 67849 148332, rowP 79584 90525, rowP 133029 65565, rowP 184888 93671, rowP 193150 152076, rowP 151123 193465, rowP 92851 184309, rowP 65542 132025, rowP 91319 78969, rowP 149299 68121, rowP 192513 108270, rowP 185953 166890, rowP 134934 196494, rowP 80786 173099, rowP 67374 115658, rowP 105564 70703, rowP 164417 74653, rowP 196258 124308, rowP 175290 179442, rowP 118501 195391, rowP 71896 159235, rowP 73228 100264, rowP 121420 66250, rowP 177430 84748, rowP 195885 140773, rowP 161835 188938, rowP 102863 190226, rowP 66743 143592, rowP 82735 86815, rowP 137885 65891, rowP 187515 97769, rowP 191420 156626, rowP 146436 194781, rowP 89006 181325, rowP 65652 127159]⟩
def rowsW_row114 : TRow := ⟨904, [rowP 169649 184050, rowP 110953 193443, rowP 68808 151523, rowP 77887 92778, rowP 130720 65536, rowP 183842 92210, rowP 193550 150855, rowP 151857 193224, rowP 93064 184460, rowP 65539 131774, rowP 91928 78509, rowP 150520 68488, rowP 193112 109954, rowP 184663 168793, rowP 132125 196599, rowP 78720 170496, rowP 68385 111958, rowP 109621 69145, rowP 168505 77279, rowP 196592 129667, rowP 170776 183211, rowP 112295 193860, rowP 69261 152853, rowP 77079 93927, rowP 129316 65559, rowP 182998 91088, rowP 193960 149512, rowP 153184 192764, rowP 94216 185262, rowP 65569 133178, rowP 90811 79360, rowP 149175 68085, rowP 192645 108629, rowP 185459 167636, rowP 133529 196561, rowP 79577 171609, rowP 67989 113306, rowP 108299 69619, rowP 167344 76489, rowP 196547 128263, rowP 171884 182348, rowP 113644 194248, rowP 69742 154173, rowP 76295 95092, rowP 127913 65612, rowP 182129 89985, rowP 194340 148160, rowP 154501 192276, rowP 95386 186040, rowP 65630 134581, rowP 89712 80235, rowP 147821 67712, rowP 192150 107315, rowP 186230 166462, rowP 134932 196494, rowP 80457 172703, rowP 67623 114662, rowP 106988 70121, rowP 166166 75724, rowP 196472 126861, rowP 172973 181462, rowP 115002 194607, rowP 70251 155482, rowP 75537 96274]⟩
def rowsW_row115 : TRow := ⟨851, [rowP 169234 184350, rowP 109981 193121, rowP 68346 150059, rowP 79110 91135, rowP 133280 65573, rowP 185605 94726, rowP 192375 154241, rowP 147934 194401, rowP 89407 181658, rowP 65684 126657, rowP 96584 75344, rowP 156293 70583, rowP 194933 116352, rowP 180225 174417, rowP 124456 196273, rowP 74213 163661, rowP 71468 103826, rowP 118513 66750, rowP 176049 83406, rowP 196013 139880, rowP 161727 188996, rowP 101833 189723, rowP 66363 141455, rowP 84949 84513, rowP 142064 66464, rowP 189996 102386, rowP 188705 162270, rowP 139269 196093, rowP 82985 175599, rowP 66871 117908, rowP 104387 71214, rowP 164195 74522, rowP 196332 125070, rowP 173953 180631, rowP 115752 194792, rowP 70349 155723, rowP 75671 96061, rowP 127272 65646, rowP 182048 89884, rowP 194240 148529, rowP 153663 192591, rowP 94214 185261, rowP 65555 132664, rowP 91626 78736, rowP 150648 68528, rowP 193317 110566, rowP 183988 169734, rowP 130455 196605, rowP 77437 168731, rowP 69223 109399, rowP 112675 68170, rowP 171495 79488, rowP 196547 133896, rowP 166903 185945, rowP 107327 192155, rowP 67586 147338, rowP 80879 88933, rowP 136101 65729, rowP 187121 97110, rowP 191320 156861, rowP 145189 195069, rowP 87265 179815, rowP 65935 123843, rowP 99018 73909]⟩
def rowsW_row116 : TRow := ⟨797, [rowP 168817 184646, rowP 109014 192784, rowP 67919 148584, rowP 80383 89531, rowP 135836 65709, rowP 187249 97321, rowP 191017 157557, rowP 143946 195331, rowP 85956 178606, rowP 66228 121567, rowP 101495 72589, rowP 161845 73210, rowP 196096 122903, rowP 175200 179524, rowP 116878 195052, rowP 70594 156318, rowP 75600 96173, rowP 127652 65625, rowP 182604 90582, rowP 193851 149879, rowP 151855 193225, rowP 92232 183859, rowP 65549 129724, rowP 94436 76732, rowP 154393 69826, rowP 194571 114862, rowP 180895 173646, rowP 124963 196322, rowP 74212 163659, rowP 71683 103359, rowP 119522 66561, rowP 177156 84475, rowP 195705 141907, rowP 159439 190150, rowP 99114 188288, rowP 65892 137901, rowP 87949 81722, rowP 146578 67396, rowP 192056 107074, rowP 185813 167104, rowP 133144 196575, rowP 78717 170492, rowP 68692 110977, rowP 111571 68504, rowP 170988 79095, rowP 196552 133767, rowP 166582 186153, rowP 106495 191825, rowP 67252 145971, rowP 82134 87481, rowP 138520 65960, rowP 188589 99660, rowP 189877 160000, rowP 141292 195806, rowP 84039 176710, rowP 66674 118909, rowP 103925 71422, rowP 164199 74525, rowP 196377 125584, rowP 173170 181298, rowP 114259 194414, rowP 69606 153810, rowP 77083 93921, rowP 130347 65540]⟩
def rowsW_row117 : TRow := ⟨744, [rowP 168397 184939, rowP 108053 192432, rowP 67525 147099, rowP 81705 87967, rowP 138385 65945, rowP 188768 99990, rowP 189480 160794, rowP 139907 196009, rowP 82728 175319, rowP 67168 116536, rowP 106623 70266, rowP 167127 76345, rowP 196590 129538, rowP 169647 184051, rowP 109495 192954, rowP 67918 148581, rowP 80710 89134, rowP 136859 65792, rowP 188025 98649, rowP 190159 159419, rowP 141424 195785, rowP 83776 176438, rowP 66845 118035, rowP 105207 70855, rowP 165836 75516, rowP 196536 128005, rowP 170877 183134, rowP 110949 193442, rowP 68345 150054, rowP 79743 90324, rowP 135330 65674, rowP 187251 97325, rowP 190807 158029, rowP 142936 195525, rowP 84851 177532, rowP 66558 119541, rowP 103805 71477, rowP 164527 74718, rowP 196446 126474, rowP 172084 182188, rowP 112414 193896, rowP 68806 151517, rowP 78803 91537, rowP 133799 65592, rowP 186446 96020, rowP 191421 156624, rowP 144441 195229, rowP 85951 178601, rowP 66306 121054, rowP 102418 72131, rowP 163199 73951, rowP 196321 124946, rowP 173269 181215, rowP 113889 194315, rowP 69302 152968, rowP 77893 92770, rowP 132266 65546, rowP 185611 94734, rowP 192002 155204, rowP 145938 194899, rowP 87075 179644, rowP 66089 122572, rowP 101047 72818, rowP 161853 73214]⟩
def rowsW_row118 : TRow := ⟨690, [rowP 167975 185229, rowP 107097 192065, rowP 67167 145605, rowP 83076 86446, rowP 140923 66280, rowP 190161 102728, rowP 187768 163942, rowP 135834 196434, rowP 79738 171813, rowP 68497 111593, rowP 111933 68392, rowP 172091 79960, rowP 196407 136189, rowP 163634 187946, rowP 102408 190007, rowP 66228 140571, rowP 86707 82835, rowP 145952 67247, rowP 192194 107428, rowP 185028 168269, rowP 130716 196607, rowP 76714 167681, rowP 70209 106766, rowP 116885 67089, rowP 175957 83319, rowP 195808 141274, rowP 159094 190314, rowP 97894 187589, rowP 65684 135479, rowP 90609 79518, rowP 150890 68604, rowP 193854 112273, rowP 181959 172368, rowP 125600 196379, rowP 74021 163325, rowP 72293 102088, rowP 121924 66177, rowP 179548 86970, rowP 194814 146298, rowP 154382 192322, rowP 93582 184826, rowP 65539 130360, rowP 94758 76516, rowP 155707 70342, rowP 195130 117233, rowP 178579 176215, rowP 120517 195752, rowP 71677 158772, rowP 74735 97587, rowP 127019 65661, rowP 182844 90890, rowP 193431 151229, rowP 149529 193955, rowP 89499 181734, rowP 65795 125245, rowP 99129 73847, rowP 160373 72451, rowP 196015 122277, rowP 174909 179787, rowP 115499 194730, rowP 69696 154049, rowP 77522 93291, rowP 132139 65544, rowP 185823 95055]⟩
def rowsW_row119 : TRow := ⟨638, [rowP 167551 185516, rowP 106147 191683, rowP 66844 144103, rowP 84494 84968, rowP 143446 66714, rowP 191425 105528, rowP 185886 166992, rowP 131742 196604, rowP 77003 168106, rowP 70208 106768, rowP 117383 66981, rowP 176696 84025, rowP 195552 142787, rowP 157231 191160, rowP 95714 186251, rowP 65549 132412, rowP 93486 77385, rowP 154751 69963, rowP 195019 116728, rowP 178583 176212, rowP 120017 195668, rowP 71254 157845, rowP 75533 96280, rowP 129060 65566, rowP 184371 92938, rowP 192419 154124, rowP 146068 194869, rowP 86419 179042, rowP 66365 120678, rowP 103688 71531, rowP 165293 75180, rowP 196553 128390, rowP 169748 183978, rowP 108648 192652, rowP 67431 146720, rowP 82647 86913, rowP 140802 66262, rowP 190329 103080, rowP 187310 164719, rowP 134423 196522, rowP 78564 170287, rowP 69265 109279, rowP 114772 67595, rowP 174733 82197, rowP 195977 140138, rowP 159668 190039, rowP 98001 187652, rowP 65659 135092, rowP 91320 78968, rowP 152231 69045, rowP 194378 114124, rowP 180390 174230, rowP 122669 196067, rowP 72399 160270, rowP 74156 98582, rowP 126382 65704, rowP 182766 90789, rowP 193311 151595, rowP 148666 194201, rowP 88420 180829, rowP 65994 123334, rowP 101275 72701, rowP 162977 73827, rowP 196388 125713]⟩
def rowsW_row120 : TRow := ⟨588, [rowP 167125 185799, rowP 105203 191286, rowP 66557 142595, rowP 85957 83535, rowP 145950 67247, rowP 192555 108384, rowP 183841 169935, rowP 127648 196518, rowP 74535 164216, rowP 72291 102092, rowP 122935 66043, rowP 180900 88502, rowP 194032 149264, rowP 150516 193657, rowP 89505 181739, rowP 65893 124233, rowP 100926 72880, rowP 163082 73885, rowP 196437 126343, rowP 170979 183056, rowP 109615 192995, rowP 67556 147219, rowP 82645 86914, rowP 141306 66340, rowP 190758 104007, rowP 186508 166026, rowP 132378 196594, rowP 77073 168209, rowP 70353 106409, rowP 118264 66799, rowP 177698 85018, rowP 195180 144674, rowP 154980 192091, rowP 93269 184606, rowP 65570 128953, rowP 96806 75207, rowP 158873 71725, rowP 195925 121639, rowP 174626 180041, rowP 114139 194382, rowP 68887 151760, rowP 79585 90523, rowP 136609 65770, rowP 188650 99771, rowP 188885 161935, rowP 137102 196329, rowP 79894 172008, rowP 68732 110854, rowP 113660 67891, rowP 174254 81774, rowP 195995 140013, rowP 159321 190207, rowP 97230 187194, rowP 65588 133685, rowP 92865 77825, rowP 154518 69873, rowP 195076 116985, rowP 178045 176771, rowP 118750 195439, rowP 70541 156193, rowP 76794 94344, rowP 131883 65541, rowP 186242 95699, rowP 190961 157684]⟩
def rowsW_row121 : TRow := ⟨540, [rowP 166696 186079, rowP 104265 190874, rowP 66304 141080, rowP 87465 82149, rowP 148431 67876, rowP 193551 111290, rowP 181638 172761, rowP 123567 196176, rowP 72346 160162, rowP 74732 97593, rowP 128546 65584, rowP 184666 93354, rowP 191863 155553, rowP 143568 195405, rowP 83866 176531, rowP 67254 116160, rowP 108897 69401, rowP 170781 78936, rowP 196417 136062, rowP 162404 188633, rowP 99789 188659, rowP 65730 136118, rowP 91317 78970, rowP 153193 69382, rowP 194876 116105, rowP 178316 176491, rowP 118630 195416, rowP 70301 155606, rowP 77445 93400, rowP 133540 65582, rowP 187382 97545, rowP 189822 160112, rowP 138632 196170, rowP 80541 172804, rowP 68575 111344, rowP 113658 67891, rowP 174636 82112, rowP 195847 141024, rowP 157929 190851, rowP 95494 186110, rowP 65536 131128, rowP 95400 76094, rowP 157826 71245, rowP 195830 121008, rowP 174720 179956, rowP 113767 194282, rowP 68609 150907, rowP 80469 89426, rowP 138520 65960, rowP 189772 101930, rowP 187440 164501, rowP 133653 196557, rowP 77510 168835, rowP 70259 106642, rowP 118520 66749, rowP 178238 85571, rowP 194901 145928, rowP 153299 192723, rowP 91407 183241, rowP 65722 126137, rowP 99690 73537, rowP 162304 73457, rowP 196409 125968, rowP 170871 183138]⟩
def rowsW_row122 : TRow := ⟨494, [rowP 166265 186356, rowP 103334 190448, rowP 66087 139559, rowP 89014 80810, rowP 150885 68602, rowP 194409 114239, rowP 179284 175463, rowP 119515 195580, rowP 70447 155965, rowP 77516 93298, rowP 134176 65609, rowP 187961 98537, rowP 189068 161591, rowP 136471 196385, rowP 78874 170700, rowP 69611 108320, rowP 117259 67008, rowP 177697 85017, rowP 194961 145671, rowP 153064 192807, rowP 90803 182777, rowP 65830 124869, rowP 101268 72704, rowP 164304 74586, rowP 196567 128773, rowP 168183 185088, rowP 105434 191385, rowP 66425 141833, rowP 87277 82317, rowP 148682 67946, rowP 193780 112028, rowP 180811 173744, rowP 121785 195946, rowP 71358 158076, rowP 76224 95200, rowP 131878 65540, rowP 186785 96561, rowP 190102 159538, rowP 138758 196155, rowP 80297 172507, rowP 68851 110490, rowP 115020 67532, rowP 176053 83409, rowP 195433 143421, rowP 155216 191998, rowP 92642 184158, rowP 65652 127161, rowP 99239 73786, rowP 162302 73456, rowP 196446 126477, rowP 170055 183752, rowP 107565 192247, rowP 66842 144094, rowP 85594 83883, rowP 146457 67367, rowP 193073 109840, rowP 182277 171973, rowP 124066 196232, rowP 72342 160154, rowP 75000 97146, rowP 129579 65552, rowP 185540 94628, rowP 191065 157449, rowP 141037 195845]⟩
def rowsW_row123 : TRow := ⟨448, [rowP 165832 186629, rowP 102410 190008, rowP 65906 138034, rowP 90605 79521, rowP 153310 69424, rowP 195128 117226, rowP 176785 178031, rowP 115508 194733, rowP 68848 151644, rowP 80628 89234, rowP 139784 66117, rowP 190757 104005, rowP 185674 167314, rowP 129309 196584, rowP 74599 164325, rowP 72927 100835, rowP 125864 65743, rowP 183692 92006, rowP 192099 154960, rowP 143190 195477, rowP 82899 175506, rowP 67852 113802, rowP 112180 68317, rowP 174251 81771, rowP 195768 141527, rowP 156523 191463, rowP 93374 184680, rowP 65630 127548, rowP 99348 73725, rowP 162860 73762, rowP 196517 127623, rowP 168707 184723, rowP 105551 191434, rowP 66363 141453, rowP 87949 81722, rowP 150035 68339, rowP 194311 113874, rowP 179193 175561, rowP 118880 195463, rowP 70017 154890, rowP 78496 91946, rowP 136354 65749, rowP 189250 100902, rowP 187506 164390, rowP 132759 196586, rowP 76427 167251, rowP 71417 103937, rowP 122434 66107, rowP 181563 89292, rowP 193271 151715, rowP 146562 194751, rowP 85304 177979, rowP 67031 117152, rowP 108904 69398, rowP 171597 79567, rowP 196229 138108, rowP 159666 190041, rowP 96247 186589, rowP 65536 130996, rowP 96375 75474, rowP 159801 72168, rowP 196245 124184, rowP 171478 182668, rowP 108763 192694]⟩
def rowsW_row124 : TRow := ⟨407, [rowP 165397 186899, rowP 101492 189553, rowP 65761 136505, rowP 92236 78282, rowP 155700 70339, rowP 195707 120243, rowP 174150 180460, rowP 111562 193636, rowP 67557 147222, rowP 84047 85424, rowP 145327 67105, rowP 193029 109711, rowP 181719 172663, rowP 122168 196000, rowP 71098 157495, rowP 77151 93822, rowP 134561 65628, rowP 188648 99767, rowP 187895 163722, rowP 133019 196579, rowP 76289 167041, rowP 71737 103244, rowP 123700 65951, rowP 182684 90684, rowP 192509 153884, rowP 143817 195356, rowP 82985 175599, rowP 67954 113431, rowP 113041 68065, rowP 175301 82711, rowP 195434 143419, rowP 154264 192367, rowP 91004 182932, rowP 65907 124102, rowP 102877 71910, rowP 166702 76067, rowP 196589 132614, rowP 164073 187692, rowP 100124 188840, rowP 65651 134966, rowP 93489 77382, rowP 157123 70936, rowP 195944 121767, rowP 172975 181460, rowP 110095 193160, rowP 67194 145722, rowP 85135 84330, rowP 146829 67458, rowP 193515 111176, rowP 180725 173844, rowP 120642 195772, rowP 70493 156075, rowP 78043 92563, rowP 136101 65729, rowP 189369 101131, rowP 187110 165051, rowP 131477 196606, rowP 75457 165741, rowP 72409 101855, rowP 125235 65796, rowP 183620 91910, rowP 191955 155324, rowP 142300 195638, rowP 81950 174454]⟩
def rowsW_row125 : TRow := ⟨367, [rowP 164960 187166, rowP 100582 189083, rowP 65652 134973, rowP 93904 77094, rowP 158053 71348, rowP 196143 123283, rowP 171386 182741, rowP 107693 192296, rowP 66579 142720, rowP 87753 81894, rowP 150764 68564, rowP 194756 115605, rowP 177241 177584, rowP 115134 194640, rowP 68420 150301, rowP 82216 87390, rowP 143196 66667, rowP 192467 108146, rowP 182441 171767, rowP 122802 196084, rowP 71150 157611, rowP 77371 93506, rowP 135457 65682, rowP 189307 101012, rowP 186913 165374, rowP 130587 196606, rowP 74728 164544, rowP 73287 100154, rowP 127655 65625, rowP 185322 94305, rowP 190594 158495, rowP 138378 196199, rowP 79105 171002, rowP 70022 107240, rowP 119901 66495, rowP 180569 88118, rowP 193431 151226, rowP 146066 194869, rowP 84219 176895, rowP 67623 114664, rowP 112306 68280, rowP 175113 82540, rowP 195385 143673, rowP 153542 192635, rowP 89997 182138, rowP 66122 122321, rowP 104976 70955, rowP 169034 77650, rowP 196426 135940, rowP 160699 189528, rowP 96357 186658, rowP 65543 130102, rowP 98017 74482, rowP 162416 73517, rowP 196542 128139, rowP 167436 185593, rowP 103209 190390, rowP 65892 137896, rowP 91526 78811, rowP 155354 70200, rowP 195729 120379, rowP 173658 180885, rowP 110456 193280, rowP 67165 145594]⟩
def rowsW_row126 : TRow := ⟨330, [rowP 164521 187429, rowP 99680 188600, rowP 65578 133438, rowP 95609 75959, rowP 160365 72447, rowP 196437 126341, rowP 168501 184867, rowP 103914 190716, rowP 65920 138160, rowP 91723 78663, rowP 156057 70485, rowP 195925 121635, rowP 172287 182025, rowP 108291 192521, rowP 66602 142844, rowP 88043 81640, rowP 151618 68840, rowP 195074 116978, rowP 175858 178917, rowP 112786 194005, rowP 67620 147467, rowP 84587 84875, rowP 147072 67519, rowP 193890 112395, rowP 179194 175559, rowP 117376 195161, rowP 68969 152005, rowP 81373 88351, rowP 142443 66530, rowP 192378 107909, rowP 182280 171969, rowP 122038 195982, rowP 70642 156433, rowP 78419 92050, rowP 137755 65877, rowP 190546 103544, rowP 185099 168166, rowP 126747 196465, rowP 72630 160729, rowP 75740 95952, rowP 133031 65565, rowP 188404 99323, rowP 187636 164169, rowP 131479 196606, rowP 74923 164870, rowP 73349 100038, rowP 128297 65594, rowP 185962 95267, rowP 189877 160000, rowP 136209 196406, rowP 77510 168835, rowP 71259 104286, rowP 123578 65965, rowP 183235 91398, rowP 191812 155680, rowP 140911 195865, rowP 80375 172603, rowP 69482 108673, rowP 118898 66676, rowP 180235 87736, rowP 193430 151231, rowP 145563 194985, rowP 83506 176154, rowP 68026 113177]⟩
def rowsW_row127 : TRow := ⟨294, [rowP 164079 187688, rowP 98785 188102, rowP 65541 131903, rowP 97348 74878, rowP 162632 73636, rowP 196586 129409, rowP 165505 186833, rowP 100242 188903, rowP 65583 133565, rowP 95933 75752, rowP 161165 72853, rowP 196523 127747, rowP 166909 185941, rowP 101719 189667, rowP 65667 135226, rowP 94541 76661, rowP 159678 72109, rowP 196418 126088, rowP 168289 185014, rowP 103215 190393, rowP 65794 136884, rowP 93173 77605, rowP 158173 71402, rowP 196270 124432, rowP 169646 184053, rowP 104729 191080, rowP 65962 138538, rowP 91828 78584, rowP 156651 70733, rowP 196081 122780, rowP 170977 183057, rowP 106260 191729, rowP 66173 140187, rowP 90509 79596, rowP 155112 70104, rowP 195850 121133, rowP 172283 182028, rowP 107807 192339, rowP 66425 141831, rowP 89217 80642, rowP 153557 69514, rowP 195577 119493, rowP 173563 180966, rowP 109369 192910, rowP 66719 143468, rowP 87951 81720, rowP 151988 68963, rowP 195262 117860, rowP 174815 179872, rowP 110944 193440, rowP 67054 145096, rowP 86712 82830, rowP 150406 68452, rowP 194906 116236, rowP 176039 178746, rowP 112533 193931, rowP 67430 146716, rowP 85503 83971, rowP 148811 67982, rowP 194509 114621, rowP 177234 177590, rowP 114134 194381, rowP 67848 148325, rowP 84323 85142]⟩
def rowsW_row128 : TRow := ⟨263, [rowP 163636 187944, rowP 97898 187591, rowP 65539 130367, rowP 99120 73852, rowP 164851 74912, rowP 196592 132481, rowP 162406 188631, rowP 96690 186865, rowP 65570 128958, rowP 100358 73178, rowP 166051 75651, rowP 196547 133889, rowP 161161 189292, rowP 95498 186113, rowP 65630 127550, rowP 101610 72531, rowP 167234 76416, rowP 196471 135296, rowP 159902 189925, rowP 94323 185335, rowP 65721 126144, rowP 102875 71911, rowP 168401 77206, rowP 196365 136701, rowP 158630 190532, rowP 93165 184532, rowP 65842 124740, rowP 104154 71319, rowP 169551 78021, rowP 196229 138104, rowP 157345 191110, rowP 92024 183705, rowP 65993 123339, rowP 105445 70754, rowP 170682 78861, rowP 196063 139503, rowP 156048 191661, rowP 90902 182853, rowP 66175 121942, rowP 106748 70217, rowP 171796 79725, rowP 195867 140898, rowP 154740 192184, rowP 89798 181978, rowP 66386 120548, rowP 108062 69708, rowP 172890 80612, rowP 195640 142289, rowP 153420 192679, rowP 88713 181078, rowP 66627 119160, rowP 109386 69227, rowP 173965 81523, rowP 195384 143675, rowP 152091 193145, rowP 87647 180156, rowP 66898 117777, rowP 110721 68775, rowP 175021 82457, rowP 195098 145055, rowP 150751 193583, rowP 86602 179211, rowP 67199 116401, rowP 112065 68352]⟩
def rowsW_row129 : TRow := ⟨235, [rowP 163191 188197, rowP 97019 187066, rowP 65574 128831, rowP 100924 72881, rowP 167019 76274, rowP 196454 135549, rowP 159212 190258, rowP 93272 184608, rowP 65880 124362, rowP 104970 70958, rowP 170679 78858, rowP 195996 140006, rowP 155103 192042, rowP 89703 181901, rowP 66491 119923, rowP 109138 69315, rowP 174153 81686, rowP 195233 144421, rowP 150881 193542, rowP 86327 178955, rowP 67403 115537, rowP 113409 67960, rowP 177427 84745, rowP 194171 148774, rowP 146566 194749, rowP 83160 175786, rowP 68613 111223, rowP 117762 66901, rowP 180484 88021, rowP 192815 153043, rowP 142179 195659, rowP 80216 172408, rowP 70116 107002, rowP 122178 66142, rowP 183310 91497, rowP 191169 157211, rowP 137741 196267, rowP 77511 168837, rowP 71903 102893, rowP 126635 65686, rowP 185892 95159, rowP 189243 161256, rowP 133271 196571, rowP 75056 165089, rowP 73966 98917, rowP 131113 65536, rowP 188217 98988, rowP 187044 165160, rowP 128790 196568, rowP 72863 161183, rowP 76296 95090, rowP 135590 65691, rowP 190276 102968, rowP 184585 168904, rowP 124321 196259, rowP 70941 157135, rowP 78883 91432, rowP 140047 66153, rowP 192058 107078, rowP 181875 172472, rowP 119883 195645, rowP 69301 152966, rowP 81713 87959, rowP 144461 66918]⟩
def rowsW_row130 : TRow := ⟨209, [rowP 162743 188446, rowP 96148 186527, rowP 65644 127297, rowP 102757 71968, rowP 169131 77720, rowP 196173 138608, rowP 155935 191708, rowP 90002 182143, rowP 66512 119798, rowP 109741 69104, rowP 175014 82450, rowP 194874 146044, rowP 148797 194165, rowP 84402 177081, rowP 68237 112449, rowP 117009 67062, rowP 180314 87826, rowP 192729 153282, rowP 141424 195785, rowP 79420 171409, rowP 70796 105347, rowP 124463 65870, rowP 184960 93776, rowP 189766 160225, rowP 133914 196546, rowP 75124 165202, rowP 74154 98586, rowP 132005 65542, rowP 188892 100220, rowP 186024 166782, rowP 126365 196438, rowP 71571 158542, rowP 78267 92256, rowP 139535 66084, rowP 192056 107074, rowP 181553 172864, rowP 118880 195463, rowP 68806 151517, rowP 83081 86441, rowP 146952 67489, rowP 194411 114246, rowP 176412 178392, rowP 111556 193634, rowP 66868 144221, rowP 88532 81218, rowP 154158 69737, rowP 195926 121642, rowP 170669 183292, rowP 104491 190975, rowP 65782 136750, rowP 94547 76657, rowP 161058 72798, rowP 196580 129162, rowP 164401 187499, rowP 97778 187521, rowP 65562 129205, rowP 101047 72818, rowP 167561 76633, rowP 196365 136708, rowP 157691 190958, rowP 91508 183318, rowP 66211 121684, rowP 107945 69752, rowP 173579 81191]⟩
def rowsW_row131 : TRow := ⟨185, [rowP 162294 188692, rowP 95286 185974, rowP 65751 125765, rowP 104617 71112, rowP 171186 79247, rowP 195748 141650, rowP 152584 192976, rowP 86893 179478, rowP 67464 115290, rowP 114643 67628, rowP 179025 86401, rowP 193192 151951, rowP 142309 195637, rowP 79658 171712, rowP 70845 105230, rowP 125099 65808, rowP 185607 94728, rowP 189007 161705, rowP 131740 196604, rowP 73772 162880, rowP 75807 95847, rowP 135712 65700, rowP 190758 104007, rowP 183303 170655, rowP 121153 195853, rowP 69389 153214, rowP 82217 87388, rowP 146203 67306, rowP 194344 113997, rowP 176228 178567, rowP 110826 193402, rowP 66624 142967, rowP 89909 80075, rowP 156298 70585, rowP 196271 124434, rowP 167969 185233, rowP 101030 189317, rowP 65549 132408, rowP 98680 74100, rowP 165730 75450, rowP 196487 135045, rowP 158743 190479, rowP 92022 183704, rowP 66193 121814, rowP 108302 69618, rowP 174254 81774, rowP 194988 145552, rowP 148791 194167, rowP 84039 176710, rowP 68538 111463, rowP 118520 66749, rowP 181645 89391, rowP 191812 155680, rowP 138374 196199, rowP 77289 168520, rowP 72523 101626, rowP 129067 65566, rowP 187710 98101, rowP 187043 165162, rowP 127765 196524, rowP 71949 159347, rowP 78044 92561, rowP 139667 66102, rowP 192289 107676]⟩
def rowsW_row132 : TRow := ⟨162, [rowP 161843 188934, rowP 94432 185409, rowP 65893 124235, rowP 106504 70315, rowP 173179 80853, rowP 195181 144669, rowP 149168 194060, rowP 83955 176624, rowP 68730 110861, rowP 119644 66539, rowP 182682 90682, rowP 190965 157675, rowP 135705 196443, rowP 75529 165857, rowP 74280 98366, rowP 133282 65573, rowP 189939 102269, rowP 184142 169523, rowP 122041 195982, rowP 69521 153576, rowP 82302 87294, rowP 146824 67457, rowP 194634 115110, rowP 175009 179697, rowP 108769 192696, rowP 66191 140315, rowP 92446 78128, rowP 159680 72110, rowP 196563 128646, rowP 163964 187756, rowP 96468 186728, rowP 65685 126652, rowP 104272 71266, rowP 171291 79329, rowP 195641 142287, rowP 151487 193347, rowP 85674 178337, rowP 68024 113182, rowP 117264 67007, rowP 181152 88800, rowP 191909 155440, rowP 138121 196227, rowP 76855 167889, rowP 73108 100490, rowP 130857 65536, rowP 188833 100110, rowP 185529 167532, rowP 124449 196272, rowP 70396 155839, rowP 80715 89129, rowP 144459 66917, rowP 194000 112769, rowP 176778 178038, rowP 111065 193479, rowP 66577 142710, rowP 90513 79594, rowP 157478 71091, rowP 196428 126224, rowP 166039 186499, rowP 98552 187970, rowP 65566 129076, rowP 102077 72299, rowP 169349 77875, rowP 196012 139890]⟩
def rowsW_row133 : TRow := ⟨143, [rowP 161390 189173, rowP 93588 184830, rowP 66071 122710, rowP 108414 69577, rowP 175108 82535, rowP 194474 147658, rowP 145698 194955, rowP 81202 173592, rowP 70304 106531, rowP 124716 65844, rowP 185958 95261, rowP 188211 163165, rowP 129053 196576, rowP 72064 159586, rowP 78493 91950, rowP 141431 66359, rowP 193235 110318, rowP 178228 176582, rowP 112540 193933, rowP 66768 143723, rowP 90107 79916, rowP 157472 71088, rowP 196463 126727, rowP 165175 187035, rowP 97234 187196, rowP 65660 127037, rowP 104387 71214, rowP 171794 79723, rowP 195434 143419, rowP 149900 193844, rowP 84130 176804, rowP 68811 110613, rowP 120406 66409, rowP 183464 91702, rowP 190213 159307, rowP 133400 196566, rowP 74084 163435, rowP 76016 95521, rowP 137119 65815, rowP 191722 106244, rowP 181141 173356, rowP 116748 195023, rowP 67748 147958, rowP 86806 82744, rowP 153438 69470, rowP 196032 122402, rowP 168809 184652, rowP 101028 189316, rowP 65536 131382, rowP 100478 73114, rowP 168301 77137, rowP 196111 139126, rowP 154020 192458, rowP 87265 179815, rowP 67591 114785, rowP 116143 67258, rowP 180739 88315, rowP 191955 155324, rowP 137736 196268, rowP 76355 167141, rowP 73780 99249, rowP 132780 65558, rowP 189943 102278, rowP 183834 169944]⟩
def rowsW_row134 : TRow := ⟨125, [rowP 160935 189408, rowP 92752 184237, rowP 66285 121189, rowP 110346 68899, rowP 176970 84292, rowP 193627 150611, rowP 142184 195658, rowP 78644 170395, rowP 72178 102322, rowP 129826 65547, rowP 188830 100104, rowP 184956 168373, rowP 122422 196034, rowP 69304 152975, rowP 83428 86071, rowP 149418 68156, rowP 195436 118733, rowP 171384 182742, rowP 103447 190501, rowP 65583 133563, rowP 99012 73913, rowP 167342 76487, rowP 196187 138484, rowP 154145 192411, rowP 86985 179562, rowP 67819 113924, rowP 117512 66954, rowP 181967 89784, rowP 191015 157561, rowP 134807 196501, rowP 74532 164212, rowP 75808 95845, rowP 137245 65827, rowP 191962 106836, rowP 180391 174229, rowP 115130 194639, rowP 67223 145848, rowP 88824 80971, rowP 156417 70635, rowP 196418 126092, rowP 165281 186970, rowP 96902 186995, rowP 65721 126139, rowP 105683 70653, rowP 173283 80940, rowP 194931 145802, rowP 147059 194628, rowP 81783 174264, rowP 70164 106880, rowP 124851 65831, rowP 186310 95806, rowP 187634 164171, rowP 127383 196504, rowP 71147 157604, rowP 80147 89820, rowP 144585 66944, rowP 194312 113879, rowP 175193 179530, rowP 108042 192428, rowP 65961 138531, rowP 94762 76513, rowP 163090 73890, rowP 196562 133516, rowP 158739 190481]⟩
def rowsW_row135 : TRow := ⟨109, [rowP 160479 189639, rowP 91926 183632, rowP 66534 119673, rowP 112299 68282, rowP 178762 86120, rowP 192643 153521, rowP 138637 196169, rowP 76290 167043, rowP 74343 98256, rowP 134943 65650, rowP 191274 105176, rowP 181228 173254, rowP 115880 194823, rowP 67282 146102, rowP 89016 80809, rowP 157119 70934, rowP 196503 127365, rowP 163744 187882, rowP 94962 185762, rowP 65993 123341, rowP 108778 69444, rowP 176143 83495, rowP 193814 150002, rowP 142307 195637, rowP 78412 170084, rowP 72578 101517, rowP 131237 65536, rowP 189713 101813, rowP 183533 170349, rowP 119510 195580, rowP 68234 149685, rowP 86241 83268, rowP 153676 69557, rowP 196188 123670, rowP 166905 185944, rowP 98113 187717, rowP 65660 127034, rowP 105328 70803, rowP 173380 81022, rowP 194784 146424, rowP 145940 194898, rowP 80703 173000, rowP 71000 104872, rowP 127530 65631, rowP 187965 98543, rowP 185671 167319, rowP 123177 196130, rowP 69388 153209, rowP 83609 85880, rowP 150161 68377, rowP 195665 119999, rowP 169951 183829, rowP 101369 189490, rowP 65536 130740, rowP 101961 72356, rowP 170482 78709, rowP 195550 142796, rowP 149526 193955, rowP 83155 175781, rowP 69615 108312, rowP 123835 65936, rowP 186034 95377, rowP 187633 164173, rowP 126869 196473]⟩
def rowsW_row136 : TRow := ⟨94, [rowP 160020 189867, rowP 91110 183014, rowP 66819 118164, rowP 114270 67726, rowP 180481 88017, rowP 191523 156381, rowP 135068 196486, rowP 74150 163551, rowP 76789 94351, rowP 140037 66152, rowP 193275 110439, rowP 177059 177764, rowP 109495 192954, rowP 66023 139049, rowP 95181 76237, rowP 164413 74651, rowP 196417 136062, rowP 155459 191901, rowP 87270 179820, rowP 67989 113308, rowP 119143 66630, rowP 183616 91905, rowP 189420 160911, rowP 130075 196600, rowP 71842 159122, rowP 79743 90324, rowP 144955 67023, rowP 194665 115236, rowP 173369 181130, rowP 104845 191131, rowP 65604 134072, rowP 99461 73663, rowP 168613 77354, rowP 195847 141024, rowP 150756 193582, rowP 83685 176343, rowP 69525 108556, rowP 124085 65909, rowP 186446 96020, rowP 186978 165268, rowP 125087 196334, rowP 69878 154530, rowP 82995 86534, rowP 149792 68266, rowP 195687 120124, rowP 169435 184206, rowP 100348 188959, rowP 65566 129078, rowP 103925 71422, rowP 172595 80369, rowP 194901 145928, rowP 145938 194899, rowP 80375 172603, rowP 71418 103935, rowP 129067 65566, rowP 188954 100338, rowP 184212 169426, rowP 120135 195689, rowP 68269 149802, rowP 86526 83002, rowP 154520 69874, rowP 196333 125077, rowP 165277 186973, rowP 96029 186452]⟩
def rowsW_row137 : TRow := ⟨81, [rowP 159560 190092, rowP 90303 182383, rowP 67139 116662, rowP 116258 67232, rowP 182124 89979, rowP 190271 159186, rowP 131486 196606, rowP 72233 159933, rowP 79503 90629, rowP 145077 67049, rowP 194816 115854, rowP 172486 181864, rowP 103332 190447, rowP 65541 131901, rowP 101839 72416, rowP 171187 79248, rowP 195181 144671, rowP 146692 194719, rowP 80542 172806, rowP 71521 103708, rowP 129828 65547, rowP 189540 101468, rowP 183148 170859, rowP 117877 195266, rowP 67524 147094, rowP 89018 80807, rowP 158058 71349, rowP 196587 129414, rowP 161044 189352, rowP 91614 183398, rowP 66795 118284, rowP 114647 67627, rowP 181069 88701, rowP 190963 157679, rowP 133144 196575, rowP 72982 161412, rowP 78496 91946, rowP 143453 66716, rowP 194411 114246, rowP 173757 180800, rowP 104843 191130, rowP 65583 133558, rowP 100364 73175, rowP 169864 78250, rowP 195504 143045, rowP 148297 194303, rowP 81614 174071, rowP 70848 105223, rowP 128171 65600, rowP 188773 99999, rowP 184138 169529, rowP 119506 195579, rowP 67950 148697, rowP 87760 81887, rowP 156538 70686, rowP 196524 127757, rowP 162509 188575, rowP 92951 184380, rowP 66492 119914, rowP 113047 68063, rowP 179981 87450, rowP 191617 156156, rowP 134800 196501, rowP 73768 162872]⟩
def rowsW_row138 : TRow := ⟨70, [rowP 159098 190312, rowP 89506 181740, rowP 67495 115167, rowP 118259 66800, rowP 183690 92004, rowP 188888 161929, rowP 127903 196531, rowP 70545 156201, rowP 82472 87106, rowP 150031 68338, rowP 195887 121381, rowP 167549 185517, rowP 97455 187329, rowP 65842 124742, rowP 108897 69401, rowP 177336 84654, rowP 192815 153041, rowP 137617 196280, rowP 74926 164874, rowP 76505 94775, rowP 140547 66224, rowP 193742 111905, rowP 175198 179525, rowP 106143 191681, rowP 65623 134457, rowP 100022 73357, rowP 169964 78323, rowP 195385 143670, rowP 147186 194595, rowP 80541 172804, rowP 71738 103242, rowP 130854 65536, rowP 190219 102849, rowP 181878 172468, rowP 115378 194701, rowP 66843 144097, rowP 91830 78583, rowP 161737 73153, rowP 196541 134023, rowP 156402 191514, rowP 87267 179817, rowP 68275 112320, rowP 121167 66288, rowP 185396 94414, rowP 187440 164501, rowP 124959 196322, rowP 69475 153450, rowP 84501 84962, rowP 152836 69255, rowP 196258 124310, rowP 165060 187105, rowP 94956 185758, rowP 66193 121811, rowP 111697 68465, rowP 179379 86784, rowP 191763 155799, rowP 134674 196508, rowP 73461 162312, rowP 78195 92354, rowP 143457 66717, rowP 194542 114746, rowP 172972 181463, rowP 103439 190497, rowP 65537 131506]⟩
def rowsW_row139 : TRow := ⟨60, [rowP 158634 190530, rowP 88720 181085, rowP 67885 113682, rowP 120274 66431, rowP 185176 94089, rowP 187379 164604, rowP 124330 196260, rowP 69094 152372, rowP 85680 83800, rowP 154869 70009, rowP 196480 126980, rowP 162292 188693, rowP 91924 183631, rowP 66922 117660, rowP 116260 67231, rowP 182762 90784, rowP 189362 161024, rowP 128412 196554, rowP 70544 156199, rowP 82818 86725, rowP 151011 68642, rowP 196097 122905, rowP 165828 186632, rowP 95282 185972, rowP 66210 121691, rowP 112304 68280, rowP 180146 87636, rowP 191118 157327, rowP 132505 196592, rowP 72231 159928, rowP 80144 89824, rowP 147075 67519, rowP 195460 118862, rowP 169229 184354, rowP 98779 188099, rowP 65751 125758, rowP 108420 69574, rowP 177339 84657, rowP 192640 153527, rowP 136592 196375, rowP 74147 163545, rowP 77668 93084, rowP 143076 66644, rowP 194572 114867, rowP 172480 181868, rowP 102401 190004, rowP 65547 129846, rowP 104626 71108, rowP 174351 81859, rowP 193922 149640, rowP 140658 195903, rowP 76285 167035, rowP 75401 96491, rowP 139031 66021, rowP 193437 110934, rowP 175570 179184, rowP 106136 191678, rowP 65598 133938, rowP 100934 72876, rowP 171195 79254, rowP 194958 145681, rowP 144686 195178, rowP 78637 170385, rowP 73351 100034]⟩
def rowsW_row140 : TRow := ⟨52, [rowP 158169 190743, rowP 87944 180417, rowP 68310 112206, rowP 122299 66125, rowP 186579 96230, rowP 185746 167206, rowP 120777 195794, rowP 67884 148459, rowP 89114 80728, rowP 159562 72052, rowP 196589 132610, rowP 156761 191363, rowP 86797 179391, rowP 68770 110738, rowP 123826 65937, rowP 187381 97543, rowP 184883 168479, rowP 119261 195534, rowP 67493 146971, rowP 90307 79757, rowP 160939 72737, rowP 196535 134147, rowP 155339 191949, rowP 85675 178338, rowP 69264 109281, rowP 125356 65785, rowP 188153 98874, rowP 183990 169732, rowP 117751 195239, rowP 67138 145475, rowP 91522 78814, rowP 162300 73454, rowP 196445 135683, rowP 153903 192502, rowP 84578 177260, rowP 69793 107836, rowP 126890 65669, rowP 188893 100222, rowP 183068 170963, rowP 116248 194909, rowP 66817 143970, rowP 92760 77900, rowP 163644 74203, rowP 196319 137216, rowP 152455 193021, rowP 83507 176156, rowP 70355 106405, rowP 128426 65589, rowP 189601 101588, rowP 182117 172173, rowP 114754 194544, rowP 66532 142458, rowP 94018 77016, rowP 164970 74983, rowP 196157 138746, rowP 150995 193506, rowP 82462 175027, rowP 70951 104986, rowP 129964 65545, rowP 190277 102970, rowP 181138 173359, rowP 113269 194143, rowP 66283 140940, rowP 95297 76161]⟩
def rowsW_row141 : TRow := ⟨44, [rowP 157702 190953, rowP 87178 179737, rowP 68769 110740, rowP 124332 65883, rowP 187897 98425, rowP 183993 169728, rowP 117255 195134, rowP 66922 144478, rowP 92754 77904, rowP 164081 74456, rowP 196216 138228, rowP 151004 193503, rowP 82126 174653, rowP 71362 104059, rowP 131491 65537, rowP 191122 104825, rowP 179455 175276, rowP 110342 193243, rowP 65841 137394, rowP 98789 74038, rowP 170066 78399, rowP 195045 145298, rowP 144068 195306, rowP 77660 169048, rowP 74668 97700, rowP 138644 65974, rowP 193629 111539, rowP 174339 180294, rowP 103677 190607, rowP 65541 130233, rowP 105209 70854, rowP 175584 82972, rowP 193109 152198, rowP 136976 196341, rowP 73833 162989, rowP 78649 91741, rowP 145707 67191, rowP 195388 118486, rowP 168706 184725, rowP 97340 187260, rowP 66024 123083, rowP 111939 68390, rowP 180570 88120, rowP 190431 158846, rowP 129814 196595, rowP 70690 156548, rowP 83257 86252, rowP 152595 69171, rowP 196377 125584, rowP 162622 188513, rowP 91407 183241, rowP 67286 116028, rowP 118898 66676, rowP 184964 93781, rowP 187043 165162, rowP 122667 196066, rowP 68269 149802, rowP 88437 81299, rowP 159225 71891, rowP 196586 132748, rowP 156161 191615, rowP 85947 178598, rowP 69310 109153, rowP 126002 65732]⟩
def rowsW_row142 : TRow := ⟨38, [rowP 157233 191159, rowP 86423 179045, rowP 69263 109286, rowP 126372 65704, rowP 189129 100669, rowP 182123 172165, rowP 113773 194283, rowP 66209 140445, rowP 96584 75344, rowP 168399 77205, rowP 195361 143793, rowP 145072 195095, rowP 77960 169466, rowP 74667 97702, rowP 139150 66035, rowP 193926 112516, rowP 173175 181293, rowP 101833 189723, rowP 65623 127677, rowP 108057 69709, rowP 178145 85475, rowP 191669 156030, rowP 132378 196594, rowP 71517 158426, rowP 82217 87388, rowP 151621 68840, rowP 196332 125070, rowP 162626 188511, rowP 91004 182932, rowP 67527 115038, rowP 120406 66409, rowP 186100 95480, rowP 185672 167317, rowP 119635 195602, rowP 67340 146346, rowP 91626 78736, rowP 163309 74013, rowP 196256 137852, rowP 150876 193543, rowP 81699 174169, rowP 71848 103008, rowP 133160 65569, rowP 191962 106838, rowP 177598 177226, rowP 107327 192155, rowP 65588 133685, rowP 102534 72075, rowP 173772 81356, rowP 193700 150375, rowP 138374 196199, rowP 74273 163765, rowP 78422 92046, rowP 145835 67220, rowP 195508 119118, rowP 167754 185380, rowP 95922 186384, rowP 66326 120924, rowP 114529 67658, rowP 182610 90590, rowP 188762 162165, rowP 125593 196378, rowP 69007 152118, rowP 86998 82569, rowP 157948 71300]⟩
def rowsW_row143 : TRow := ⟨32, [rowP 156763 191362, rowP 85679 178342, rowP 69790 107843, rowP 128417 65589, rowP 190272 102959, rowP 180141 174512, rowP 110344 193243, rowP 65751 136376, rowP 100584 73059, rowP 172489 80282, rowP 194032 149264, rowP 139017 196124, rowP 74341 163883, rowP 78647 91745, rowP 146699 67426, rowP 195749 120497, rowP 166154 186427, rowP 93900 185046, rowP 66845 118035, rowP 117886 66876, rowP 184960 93776, rowP 186508 166026, rowP 120647 195773, rowP 67462 146846, rowP 91624 78738, rowP 163752 74265, rowP 196142 138867, rowP 149409 193990, rowP 80378 172607, rowP 72988 100719, rowP 136225 65738, rowP 193195 110200, rowP 174626 180041, rowP 103096 190337, rowP 65583 128569, rowP 107701 69844, rowP 178237 85570, rowP 191421 156624, rowP 131223 196607, rowP 70841 156902, rowP 83697 85788, rowP 154158 69737, rowP 196547 128266, rowP 159321 190207, rowP 87744 180242, rowP 68852 110488, rowP 125616 65763, rowP 189014 100450, rowP 181956 172372, rowP 113025 194074, rowP 66038 139168, rowP 98129 74417, rowP 170277 78556, rowP 194753 146551, rowP 141795 195724, rowP 75798 166282, rowP 77011 94025, rowP 143960 66815, rowP 195237 117738, rowP 168492 184874, rowP 96245 186588, rowP 66346 120797, rowP 115150 67499, rowP 183314 91503]⟩
def rowsW_row144 : TRow := ⟨27, [rowP 156291 191561, rowP 84946 177627, rowP 70351 106413, rowP 130464 65538, rowP 191324 105293, rowP 178052 176764, rowP 106977 192017, rowP 65547 132286, rowP 104735 71060, rowP 176327 83670, rowP 192238 154601, rowP 132893 196582, rowP 71307 157962, rowP 83253 86257, rowP 154033 69690, rowP 196563 128644, rowP 158515 190585, rowP 86702 179303, rowP 69480 108680, rowP 128037 65606, rowP 190328 103078, rowP 179712 174992, rowP 109251 192868, rowP 65637 134712, rowP 102530 72077, rowP 174540 82026, rowP 193068 152318, rowP 135318 196470, rowP 72344 160158, rowP 81625 88060, rowP 151743 68881, rowP 196428 126219, rowP 160701 189527, rowP 88519 180914, rowP 68692 110977, rowP 125614 65763, rowP 189250 100902, rowP 181306 173160, rowP 111556 193634, rowP 65817 137134, rowP 100364 73175, rowP 172693 80449, rowP 193812 150007, rowP 137738 196268, rowP 73462 162314, rowP 80066 89921, rowP 149425 68158, rowP 196203 123801, rowP 162846 188389, rowP 90395 182456, rowP 67991 113302, rowP 123198 66010, rowP 188093 98767, rowP 182831 171270, rowP 113887 194314, rowP 66086 139547, rowP 98240 74352, rowP 170789 78942, rowP 194471 147670, rowP 140149 195976, rowP 74659 164427, rowP 78576 91839, rowP 147082 67521, rowP 195889 121393]⟩
def rowsW_row145 : TRow := ⟨23, [rowP 155818 191756, rowP 84224 176900, rowP 70946 104997, rowP 132512 65551, rowP 192285 107665, rowP 175859 178915, rowP 103682 190609, rowP 65599 128191, rowP 109017 69358, rowP 179888 87346, rowP 189993 159764, rowP 126752 196465, rowP 68888 151764, rowP 88430 81305, rowP 161052 72795, rowP 196354 136828, rowP 150392 193695, rowP 80380 172608, rowP 73468 99817, rowP 138261 65931, rowP 194104 113132, rowP 171484 182664, rowP 98558 187974, rowP 66105 122451, rowP 114522 67659, rowP 183540 91803, rowP 187245 164828, rowP 121025 195833, rowP 67311 146223, rowP 92966 77752, rowP 166055 75654, rowP 195596 142539, rowP 144817 195150, rowP 76927 167996, rowP 76436 94878, rowP 143955 66814, rowP 195436 118738, rowP 166796 186014, rowP 93686 184898, rowP 67113 116779, rowP 120156 66451, rowP 186786 96563, rowP 184063 169631, rowP 115376 194700, rowP 66227 140564, rowP 97796 74612, rowP 170787 78940, rowP 194340 148162, rowP 139136 196109, rowP 73894 163097, rowP 79826 90220, rowP 149549 68194, rowP 196271 124439, rowP 161833 188940, rowP 89103 181406, rowP 68616 111216, rowP 125874 65742, rowP 189602 101590, rowP 180472 174137, rowP 109848 193076, rowP 65643 134832, rowP 102884 71907, rowP 175212 82630, rowP 192594 153653]⟩
def rowsW_row146 : TRow := ⟨19, [rowP 155343 191947, rowP 83514 176163, rowP 71573 103595, rowP 134559 65628, rowP 193153 110074, rowP 173568 180961, rowP 100468 189023, rowP 65907 124107, rowP 113407 67961, rowP 183152 91290, rowP 187313 164715, rowP 120649 195773, rowP 67111 145353, rowP 94117 76948, rowP 167660 76700, rowP 195127 144922, rowP 141929 195702, rowP 75058 165093, rowP 78724 91642, rowP 148311 67843, rowP 196188 123668, rowP 162065 188816, rowP 88912 181247, rowP 68850 110492, rowP 127143 65653, rowP 190383 103195, rowP 178932 175841, rowP 107211 192109, rowP 65537 131513, rowP 106390 70361, rowP 178324 85661, rowP 190753 158146, rowP 128025 196537, rowP 69133 152487, rowP 88240 81469, rowP 161284 72915, rowP 196282 137597, rowP 149161 194061, rowP 79260 171203, rowP 74605 97808, rowP 141057 66301, rowP 194935 116359, rowP 168390 184945, rowP 94850 185688, rowP 66924 117653, rowP 119778 66516, rowP 186854 96673, rowP 183683 170148, rowP 114259 194414, rowP 66006 138914, rowP 99690 73537, rowP 172892 80614, rowP 193430 151231, rowP 135440 196462, rowP 71949 159347, rowP 82910 86625, rowP 154520 69874, rowP 196602 130188, rowP 156161 191615, rowP 84126 176799, rowP 71209 104399, rowP 133677 65587, rowP 192864 109239, rowP 174237 180384]⟩
def rowsW_row147 : TRow := ⟨16, [rowP 154867 192135, rowP 82815 175414, rowP 72234 102208, rowP 136602 65769, rowP 193925 112514, rowP 171184 182898, rowP 97346 187264, rowP 66469 120050, rowP 117884 66876, rowP 186098 95476, rowP 184217 169418, rowP 114638 194514, rowP 65992 138795, rowP 100246 73238, rowP 173766 81351, rowP 192901 152800, rowP 133275 196570, rowP 70843 156907, rowP 85131 84333, rowP 157940 71296, rowP 196523 134403, rowP 151732 193266, rowP 80623 172904, rowP 73777 99255, rowP 139914 66135, rowP 194787 115733, rowP 168498 184870, rowP 94534 185477, rowP 67113 116781, rowP 121164 66289, rowP 187836 98319, rowP 182200 172070, rowP 111435 193596, rowP 65684 135477, rowP 103226 71745, rowP 176238 83586, rowP 191716 155915, rowP 129943 196598, rowP 69607 153812, rowP 87566 82059, rowP 160943 72739, rowP 196269 137725, rowP 148544 194235, rowP 78562 170285, rowP 75468 96384, rowP 143203 66668, rowP 195485 118991, rowP 165715 186703, rowP 91815 183549, rowP 67922 113548, rowP 124470 65869, rowP 189428 101246, rowP 180049 174616, rowP 108282 192517, rowP 65544 132147, rowP 106277 70407, rowP 178594 85943, rowP 190375 158965, rowP 126614 196456, rowP 68531 150658, rowP 90114 79911, rowP 163870 74333, rowP 195846 141031, rowP 145311 195042]⟩
def rowsW_row148 : TRow := ⟨14, [rowP 154389 192319, rowP 82128 174655, rowP 72926 100837, rowP 138639 65974, rowP 194602 114983, rowP 168711 184721, rowP 94325 185336, rowP 67283 116037, rowP 122427 66108, rowP 188708 99879, rowP 180730 173838, rowP 108771 192697, rowP 65544 132157, rowP 106743 70218, rowP 179287 86684, rowP 189709 160339, rowP 124582 196285, rowP 67816 148210, rowP 92549 78053, rowP 166914 76206, rowP 195100 145048, rowP 140791 195883, rowP 73959 163214, rowP 80712 89133, rowP 152348 69086, rowP 196572 128902, rowP 156404 191514, rowP 83598 176251, rowP 71957 102779, rowP 136480 65759, rowP 194034 112888, rowP 170467 183445, rowP 96142 186523, rowP 66821 118157, rowP 120281 66430, rowP 187644 97988, rowP 182119 172171, rowP 110824 193401, rowP 65616 134325, rowP 104742 71057, rowP 177791 85112, rowP 190646 158381, rowP 126745 196465, rowP 68418 150295, rowP 90814 79357, rowP 165078 75049, rowP 195527 142920, rowP 142931 195526, rowP 75055 165087, rowP 79351 90823, rowP 150284 68415, rowP 196464 126734, rowP 158391 190642, rowP 85120 177798, rowP 71053 104752, rowP 134315 65616, rowP 193398 110814, rowP 172179 182112, rowP 97997 187649, rowP 66428 120291, rowP 118147 66823, rowP 186517 96133, rowP 183451 170458, rowP 112899 194037]⟩
def rowsW_row149 : TRow := ⟨11, [rowP 153910 192499, rowP 81453 173885, rowP 73651 99483, rowP 140670 66242, rowP 195182 117476, rowP 166156 186425, rowP 91414 183247, rowP 68347 112082, rowP 127012 65661, rowP 190967 104472, rowP 176876 177943, rowP 103100 190339, rowP 65772 125507, rowP 113531 67926, rowP 184146 92626, rowP 185603 167421, rowP 116004 194852, rowP 66038 139175, rowP 100813 72939, rowP 175016 82452, rowP 191957 155318, rowP 129563 196590, rowP 69134 152489, rowP 89412 80480, rowP 163974 74393, rowP 195663 142160, rowP 143187 195478, rowP 74925 164872, rowP 79823 90223, rowP 151500 68801, rowP 196558 128519, rowP 156285 191563, rowP 83158 175785, rowP 72464 101743, rowP 138138 65918, rowP 194604 114990, rowP 168285 185017, rowP 93476 184752, rowP 67655 114539, rowP 124468 65869, rowP 189885 102160, rowP 178667 176123, rowP 105430 191383, rowP 65605 128055, rowP 111085 68657, rowP 182608 90588, rowP 186977 165270, rowP 118499 195390, rowP 66403 141701, rowP 98572 74161, rowP 173089 80777, rowP 192855 152928, rowP 132115 196599, rowP 70015 154885, rowP 87473 82141, rowP 161741 73155, rowP 196045 139636, rowP 145686 194957, rowP 76284 167033, rowP 78271 92250, rowP 149059 68052, rowP 196409 125971, rowP 158622 190535, rowP 84936 177617]⟩
def rowsW_row150 : TRow := ⟨10, [rowP 153429 192676, rowP 80790 173104, rowP 74407 98146, rowP 142691 66574, rowP 195664 119990, rowP 163524 188008, rowP 88621 181001, rowP 69655 108201, rowP 131618 65538, rowP 192860 109228, rowP 172684 181701, rowP 97675 187460, rowP 66673 118915, rowP 120529 66389, rowP 188277 99095, rowP 180646 173936, rowP 107690 192295, rowP 65545 129979, rowP 109744 69103, rowP 182046 89882, rowP 187180 164937, rowP 118379 195367, rowP 66303 141075, rowP 99573 73602, rowP 174348 81856, rowP 192098 154962, rowP 129434 196587, rowP 68928 151882, rowP 90309 79755, rowP 165403 75248, rowP 195259 144299, rowP 140535 195921, rowP 73341 162091, rowP 82219 87387, rowP 155469 70246, rowP 196571 133255, rowP 151364 193387, rowP 79417 171405, rowP 75535 96276, rowP 144833 66997, rowP 195997 122149, rowP 161608 189058, rowP 86981 179559, rowP 70452 106168, rowP 133801 65592, rowP 193554 111299, rowP 170974 183060, rowP 95815 186316, rowP 67114 116776, rowP 122690 66074, rowP 189311 101019, rowP 179190 175564, rowP 105663 191482, rowP 65617 127797, rowP 111820 68427, rowP 183390 91604, rowP 186020 166787, rowP 116244 194908, rowP 66006 138911, rowP 101505 72584, rowP 175964 83326, rowP 191268 156982, rowP 127251 196496, rowP 68269 149800]⟩
def rowsW_row151 : TRow := ⟨8, [rowP 152947 192849, rowP 80140 172313, rowP 75194 96827, rowP 144700 66968, rowP 196047 122521, rowP 160820 189467, rowP 85956 178606, rowP 71204 104410, rowP 136220 65738, rowP 194376 114117, rowP 168185 185086, rowP 92543 184086, rowP 68237 112449, rowP 127652 65625, rowP 191623 106003, rowP 174915 179782, rowP 99789 188659, rowP 66345 120806, rowP 119143 66630, rowP 187835 98317, rowP 180895 173646, rowP 107570 192249, rowP 65558 129338, rowP 110837 68737, rowP 183076 91191, rowP 186024 166782, rowP 115752 194792, rowP 65892 137901, rowP 102877 71910, rowP 177429 84747, rowP 190213 159307, rowP 124197 196246, rowP 67340 146346, rowP 95400 76094, rowP 170988 79095, rowP 193391 151349, rowP 132759 196586, rowP 69878 154530, rowP 88532 81218, rowP 163866 74331, rowP 195504 143045, rowP 141292 195806, rowP 73462 162314, rowP 82391 87194, rowP 156183 70537, rowP 196516 134536, rowP 149650 193919, rowP 78030 169563, rowP 77083 93921, rowP 148070 67778, rowP 196409 125968, rowP 157691 190958, rowP 83506 176154, rowP 72697 101282, rowP 139667 66102, rowP 195184 117488, rowP 165277 186973, rowP 89794 181975, rowP 69310 109153, rowP 131117 65536, rowP 192864 109239, rowP 172278 182032, rowP 96788 186925, rowP 66978 117398]⟩
def rowsW_row152 : TRow := ⟨7, [rowP 152464 193018, rowP 79501 171513, rowP 76012 95527, rowP 146696 67425, rowP 196332 125065, rowP 158051 190796, rowP 83425 176069, rowP 72986 100723, rowP 140797 66261, rowP 195507 119109, rowP 163411 188072, rowP 87749 180246, rowP 70449 106174, rowP 134817 65643, rowP 194139 113254, rowP 168499 184868, rowP 92439 184010, rowP 68422 111835, rowP 128804 65575, rowP 192241 107549, rowP 173272 181212, rowP 97453 187328, rowP 66923 117658, rowP 122811 66058, rowP 189827 102042, rowP 177690 177133, rowP 102750 190172, rowP 65964 123593, rowP 116887 67089, rowP 186919 96779, rowP 181716 172667, rowP 108286 192519, rowP 65552 129592, rowP 111083 68658, rowP 183541 91805, rowP 185315 167850, rowP 114014 194349, rowP 65692 135603, rowP 105447 70753, rowP 179722 87161, rowP 188457 162724, rowP 119885 195646, rowP 66383 141576, rowP 100027 73355, rowP 175493 82887, rowP 191116 157331, rowP 125850 196399, rowP 67618 147461, rowP 94868 76443, rowP 170890 79019, rowP 193270 151717, rowP 131860 196603, rowP 69387 153207, rowP 90013 79991, rowP 165951 75589, rowP 194901 145930, rowP 137862 196255, rowP 71675 158767, rowP 85504 83969, rowP 160720 72625, rowP 195994 140017, rowP 143808 195358, rowP 74464 164095, rowP 81379 88344]⟩
def rowsW_row153 : TRow := ⟨6, [rowP 151979 193183, rowP 78876 170702, rowP 76860 94246, rowP 148677 67945, rowP 196516 127618, rowP 155223 191995, rowP 81036 173397, rowP 74995 97154, rowP 145327 67105, rowP 196244 124175, rowP 158400 190638, rowP 83336 175975, rowP 73286 100156, rowP 141936 66442, rowP 195790 120750, rowP 161500 189115, rowP 85769 178428, rowP 71737 103244, rowP 138516 65960, rowP 195156 117354, rowP 164517 187431, rowP 88327 180749, rowP 70353 106409, rowP 135075 65658, rowP 194344 113997, rowP 167440 185590, rowP 91004 182932, rowP 69138 109643, rowP 131622 65538, rowP 193356 110686, rowP 170262 183598, rowP 93792 184972, rowP 68095 112936, rowP 128168 65600, rowP 192196 107433, rowP 172975 181460, rowP 96684 186861, rowP 67227 116279, rowP 124723 65844, rowP 190865 104245, rowP 175572 179182, rowP 99671 188595, rowP 66536 119664, rowP 121294 66269, rowP 189369 101131, rowP 178045 176771, rowP 102746 190170, rowP 66025 123080, rowP 117893 66874, rowP 187710 98101, rowP 180388 174232, rowP 105900 191581, rowP 65694 126519, rowP 114529 67658, rowP 185894 95163, rowP 182594 171574, rowP 109123 192823, rowP 65545 129970, rowP 111211 68617, rowP 183926 92324, rowP 184656 168802, rowP 112407 193894, rowP 65578 133424, rowP 107947 69751]⟩
def rowsW_row154 : TRow := ⟨5, [rowP 151493 193344, rowP 78263 169882, rowP 77738 92986, rowP 150641 68526, rowP 196601 130177, rowP 152342 193060, rowP 78798 170599, rowP 77223 93718, rowP 149785 68264, rowP 196583 129282, rowP 153186 192764, rowP 79342 171309, rowP 76718 94457, rowP 148926 68015, rowP 196553 128388, rowP 154026 192456, rowP 79897 172012, rowP 76223 95202, rowP 148063 67777, rowP 196510 127494, rowP 154862 192137, rowP 80460 172706, rowP 75738 95954, rowP 147198 67551, rowP 196455 126601, rowP 155694 191806, rowP 81033 173394, rowP 75264 96713, rowP 146329 67336, rowP 196388 125709, rowP 156521 191464, rowP 81616 174073, rowP 74800 97478, rowP 145457 67134, rowP 196308 124817, rowP 157343 191111, rowP 82208 174744, rowP 74347 98250, rowP 144583 66943, rowP 196217 123927, rowP 158160 190747, rowP 82809 175407, rowP 73904 99027, rowP 143706 66765, rowP 196113 123038, rowP 158973 190372, rowP 83418 176062, rowP 73472 99811, rowP 142827 66598, rowP 195998 122151, rowP 159780 189985, rowP 84037 176709, rowP 73050 100600, rowP 141946 66444, rowP 195870 121265, rowP 160581 189588, rowP 84665 177346, rowP 72640 101395, rowP 141062 66301, rowP 195730 120381, rowP 161378 189179, rowP 85301 177976, rowP 72240 102196, rowP 140177 66171]⟩
def rowsW_row155 : TRow := ⟨5, [rowP 151006 193502, rowP 77663 169052, rowP 78645 91747, rowP 152586 69168, rowP 196586 132736, rowP 149414 193988, rowP 76715 167683, rowP 79661 90427, rowP 154152 69734, rowP 196523 134400, rowP 147809 194434, rowP 75803 166290, rowP 80710 89134, rowP 155703 70340, rowP 196417 136062, rowP 146194 194839, rowP 74926 164874, rowP 81792 87868, rowP 157238 70986, rowP 196269 137721, rowP 144569 195202, rowP 74085 163437, rowP 82906 86630, rowP 158756 71670, rowP 196079 139375, rowP 142936 195525, rowP 73281 161979, rowP 84050 85421, rowP 160256 72392, rowP 195847 141024, rowP 141294 195805, rowP 72515 160501, rowP 85225 84241, rowP 161737 73153, rowP 195574 142666, rowP 139646 196044, rowP 71786 159003, rowP 86430 83092, rowP 163199 73951, rowP 195258 144301, rowP 137993 196241, rowP 71095 157488, rowP 87663 81973, rowP 164640 74785, rowP 194901 145928, rowP 136335 196396, rowP 70444 155956, rowP 88924 80886, rowP 166059 75656, rowP 194503 147545, rowP 134674 196508, rowP 69831 154408, rowP 90213 79831, rowP 167455 76563, rowP 194064 149151, rowP 133010 196579, rowP 69258 152844, rowP 91528 78810, rowP 168828 77505, rowP 193585 150745, rowP 131345 196607, rowP 68725 151267, rowP 92869 77822, rowP 170177 78481]⟩
def rowsW_row156 : TRow := ⟨4, [rowP 150518 193656, rowP 77076 168213, rowP 79581 90529, rowP 154510 69870, rowP 196471 135294, rowP 146445 194779, rowP 74795 164657, rowP 82300 87296, rowP 158404 71507, rowP 196063 139498, rowP 142309 195637, rowP 72749 160961, rowP 85222 84244, rowP 162185 73392, rowP 195386 143668, rowP 138126 196227, rowP 70944 157142, rowP 88334 81388, rowP 165836 75516, rowP 194440 147785, rowP 133914 196546, rowP 69389 153214, rowP 91624 78738, rowP 169343 77871, rowP 193232 151833, rowP 129689 196593, rowP 68091 149194, rowP 95077 76305, rowP 172691 80448, rowP 191765 155795, rowP 125471 196368, rowP 67054 145099, rowP 98680 74100, rowP 175866 83234, rowP 190046 159654, rowP 121276 195871, rowP 66284 140945, rowP 102418 72131, rowP 178855 86219, rowP 188082 163394, rowP 117121 195106, rowP 65782 136750, rowP 106275 70408, rowP 181645 89391, rowP 185881 167000, rowP 113025 194074, rowP 65552 132532, rowP 110235 68936, rowP 184226 92736, rowP 183453 170456, rowP 109003 192780, rowP 65594 128308, rowP 114281 67723, rowP 186585 96240, rowP 180807 173749, rowP 105074 191230, rowP 65908 124095, rowP 118398 66773, rowP 188714 99889, rowP 177954 176865, rowP 101252 189430, rowP 66493 119912, rowP 122566 66090, rowP 190603 103668]⟩
def rowsW_row157 : TRow := ⟨4, [rowP 150028 193806, rowP 76502 167364, rowP 80545 89333, rowP 156410 70632, rowP 196257 137845, rowP 143443 195429, rowP 73044 161530, rowP 85130 84335, rowP 162521 73575, rowP 195208 144545, rowP 136726 196363, rowP 70207 155370, rowP 90206 79837, rowP 168295 77133, rowP 193472 151101, rowP 129948 196598, rowP 68021 148950, rowP 95720 75888, rowP 173670 81269, rowP 191067 157443, rowP 123182 196131, rowP 66511 142338, rowP 101612 72530, rowP 178589 85938, rowP 188021 163502, rowP 116500 194967, rowP 65693 135605, rowP 107820 69799, rowP 182999 91090, rowP 184364 169214, rowP 109975 193119, rowP 65574 128824, rowP 114277 67724, rowP 186853 96671, rowP 180137 174518, rowP 103675 190606, rowP 66157 122067, rowP 120914 66327, rowP 190110 102620, rowP 175384 179356, rowP 97669 187456, rowP 67435 115407, rowP 127659 65624, rowP 192734 108874, rowP 170156 183677, rowP 92021 183702, rowP 69395 108914, rowP 134441 65622, rowP 194698 115366, rowP 164510 187435, rowP 86790 179385, rowP 72015 102658, rowP 141187 66321, rowP 195980 122025, rowP 158506 190589, rowP 82034 174549, rowP 75268 96707, rowP 147825 67713, rowP 196567 128782, rowP 152208 193105, rowP 77804 169249, rowP 79118 91124, rowP 154283 69784, rowP 196453 135563]⟩
def rowsW_row158 : TRow := ⟨3, [rowP 149538 193952, rowP 75942 166507, rowP 81537 88161, rowP 158286 71453, rowP 195942 140385, rowP 140414 195938, rowP 71466 158313, rowP 88138 81557, rowP 166483 75926, rowP 193960 149510, rowP 131101 196607, rowP 68199 149566, rowP 95611 75958, rowP 173960 81518, rowP 190702 158260, rowP 121787 195947, rowP 66209 140443, rowP 103803 71478, rowP 180567 88116, rowP 186233 166458, rowP 112662 193969, rowP 65536 131130, rowP 112549 68207, rowP 186169 95586, rowP 180644 173938, rowP 103910 190714, rowP 66192 121816, rowP 121671 66213, rowP 190653 103776, rowP 174049 180548, rowP 95710 186249, rowP 68166 112690, rowP 130983 65536, rowP 193927 112521, rowP 166582 186153, rowP 88227 180663, rowP 71417 103937, rowP 140298 66188, rowP 195926 121642, rowP 158393 190641, rowP 81614 174071, rowP 75879 95734, rowP 149425 68158, rowP 196607 130954, rowP 149650 193919, rowP 76006 166606, rowP 81461 88249, rowP 158179 71405, rowP 195959 140269, rowP 140530 195921, rowP 71515 158420, rowP 88050 81634, rowP 166384 75863, rowP 193993 149397, rowP 131218 196607, rowP 68232 149679, rowP 95512 76022, rowP 173871 81441, rowP 190750 158153, rowP 121903 195963, rowP 66226 140559, rowP 103696 71527, rowP 180490 88028, rowP 186296 166359]⟩
def rowsW_row159 : TRow := ⟨3, [rowP 149046 194094, rowP 75395 165642, rowP 82557 87012, rowP 160136 72333, rowP 195529 142911, rowP 137364 196305, rowP 70066 155014, rowP 91315 78972, rowP 170269 78550, rowP 192330 154361, rowP 125476 196368, rowP 66744 143599, rowP 101381 72647, rowP 179113 86496, rowP 187114 165045, rowP 113771 194283, rowP 65539 131771, rowP 112425 68244, rowP 186376 95909, rowP 180054 174611, rowP 102636 190117, rowP 66491 119921, rowP 124082 65909, rowP 191818 106479, rowP 171382 182744, rowP 92437 184008, rowP 69568 108437, rowP 135970 65719, rowP 195262 117858, rowP 161384 189176, rowP 83509 176158, rowP 74669 97698, rowP 147696 67679, rowP 196593 129672, rowP 150388 193696, rowP 76146 166823, rowP 81627 88058, rowP 158875 71725, rowP 195767 141532, rowP 138756 196155, rowP 70591 156312, rowP 90211 79833, rowP 169139 77725, rowP 192813 153048, rowP 126872 196473, rowP 67026 144970, rowP 100140 73294, rowP 178150 85480, rowP 187827 163840, rowP 115125 194638, rowP 65569 133171, rowP 111087 68657, rowP 185612 94735, rowP 180973 173555, rowP 103904 190711, rowP 66268 121303, rowP 122692 66073, rowP 191279 105187, rowP 172477 181871, rowP 93576 184822, rowP 69099 109756, rowP 134573 65629, rowP 194965 116490, rowP 162618 188515]⟩
def rowsW_row160 : TRow := ⟨3, [rowP 148553 194233, rowP 74862 164768, rowP 83603 85887, rowP 161957 73270, rowP 195018 145420, rowP 134301 196528, rowP 68848 151644, rowP 94647 76590, rowP 173862 81434, rowP 190325 159071, rowP 119892 195647, rowP 65854 137522, rowP 107458 69937, rowP 183692 92006, rowP 182757 171365, rowP 106025 191633, rowP 66024 123087, rowP 121415 66251, rowP 190968 104474, rowP 172682 181703, rowP 93374 184680, rowP 69350 109040, rowP 135841 65709, rowP 195338 118233, rowP 160588 189584, rowP 82552 175126, rowP 75671 96061, rowP 150035 68339, rowP 196589 132614, rowP 147061 194627, rowP 74084 163435, rowP 84679 84782, rowP 163309 74013, rowP 194662 146921, rowP 132759 196586, rowP 68381 150173, rowP 95939 75748, rowP 175019 82455, rowP 189649 160459, rowP 118375 195366, rowP 65720 135985, rowP 108904 69398, rowP 184597 93256, rowP 181794 172570, rowP 104607 191026, rowP 66230 121558, rowP 122944 66041, rowP 191577 105892, rowP 171478 182668, rowP 92123 183778, rowP 69886 107593, rowP 137378 65840, rowP 195622 119749, rowP 159202 190263, rowP 81528 173972, rowP 76510 94767, rowP 151507 68803, rowP 196535 134156, rowP 145560 194986, rowP 73338 162084, rowP 85782 83702, rowP 164644 74788, rowP 194271 148414, rowP 131216 196607]⟩
def rowsW_row161 : TRow := ⟨3, [rowP 148059 194368, rowP 74342 163885, rowP 84675 84787, rowP 163748 74263, rowP 194408 147906, rowP 131230 196607, rowP 67817 148212, rowP 98121 74422, rowP 177244 84563, rowP 187959 163610, rowP 114390 194449, rowP 65536 131389, rowP 113778 67858, rowP 187641 97984, rowP 177692 177131, rowP 98670 188038, rowP 67654 114544, rowP 130596 65537, rowP 194243 113625, rowP 164296 187561, rowP 85125 177803, rowP 74027 98808, rowP 147446 67614, rowP 196604 130437, rowP 148671 194200, rowP 74662 164433, rowP 84229 85238, rowP 163197 73949, rowP 194568 147292, rowP 131864 196603, rowP 67986 148823, rowP 97574 74743, rowP 176792 84118, rowP 188271 163058, rowP 115005 194607, rowP 65542 132023, rowP 113167 68029, rowP 187319 97438, rowP 178135 176678, rowP 99223 188348, rowP 67497 115158, rowP 129962 65545, rowP 194071 113015, rowP 164841 187237, rowP 85579 178246, rowP 73718 99362, rowP 146831 67459, rowP 196595 129803, rowP 149281 194027, rowP 74988 164977, rowP 83788 85693, rowP 162642 73641, rowP 194722 146677, rowP 132498 196592, rowP 68160 149433, rowP 97030 75070, rowP 176335 83678, rowP 188578 162503, rowP 115620 194760, rowP 65555 132657, rowP 112558 68205, rowP 186991 96895, rowP 178574 176221, rowP 99779 188654]⟩
def rowsW_row162 : TRow := ⟨3, [rowP 147564 194498, rowP 73836 162995, rowP 85772 83712, rowP 165507 75312, rowP 193703 150366, rowP 128159 196543, rowP 66974 144729, rowP 101723 72474, rowP 180397 87921, rowP 185246 167951, rowP 109012 192783, rowP 65794 125252, rowP 120276 66431, rowP 190915 104356, rowP 171987 182266, rowP 91821 183553, rowP 70401 106291, rowP 139786 66117, rowP 196128 123160, rowP 155101 192043, rowP 78109 169671, rowP 80386 89527, rowP 158523 71562, rowP 195574 142664, rowP 136084 196415, rowP 69092 152367, rowP 94864 76446, rowP 174827 82282, rowP 189302 161141, rowP 116624 194995, rowP 65569 133176, rowP 112551 68207, rowP 187252 97327, rowP 177868 176952, rowP 98444 187908, rowP 67853 113797, rowP 131881 65540, rowP 194697 115363, rowP 162286 188696, rowP 83156 175783, rowP 75741 95950, rowP 151138 68683, rowP 196502 134792, rowP 143937 195332, rowP 72116 159694, rowP 88534 81217, rowP 168617 77356, rowP 192506 153891, rowP 124447 196272, rowP 66302 141068, rowP 105097 70903, rowP 182767 90791, rowP 183065 170967, rowP 105544 191432, rowP 66230 121556, rowP 123963 65922, rowP 192335 107797, rowP 169014 184506, rowP 88905 181241, rowP 71906 102887, rowP 143459 66717, rowP 196472 126866, rowP 151601 193309, rowP 76003 166602]⟩
def rowsW_row163 : TRow := ⟨3, [rowP 147068 194625, rowP 73345 162097, rowP 86894 82663, rowP 167232 76415, rowP 192901 152798, rowP 125094 196334, rowP 66324 141205, rowP 105441 70756, rowP 183307 91493, rowP 182202 172067, rowP 103797 190662, rowP 66626 119167, rowP 126886 65669, rowP 193474 111048, rowP 165721 186699, rowP 85584 178250, rowP 74217 98476, rowP 148804 67980, rowP 196583 132868, rowP 145320 195040, rowP 72516 160503, rowP 88238 81471, rowP 168717 77427, rowP 192283 154484, rowP 123308 196146, rowP 66070 139426, rowP 107103 70076, rowP 184372 92940, rowP 181059 173453, rowP 102174 189892, rowP 66976 117405, rowP 128680 65579, rowP 193999 112766, rowP 164183 187628, rowP 84308 176986, rowP 75132 96929, rowP 150527 68490, rowP 196509 134663, rowP 143561 195406, rowP 71731 158887, rowP 89614 80315, rowP 170173 78479, rowP 191618 156153, rowP 121527 195909, rowP 65866 137641, rowP 108784 69442, rowP 185397 94416, rowP 179879 174807, rowP 100572 189078, rowP 67375 115653, rowP 130476 65538, rowP 194477 114498, rowP 162620 188514, rowP 83067 175687, rowP 76088 95409, rowP 152235 69047, rowP 196386 136455, rowP 141793 195725, rowP 70991 157249, rowP 91020 79198, rowP 171600 79570, rowP 190908 157804, rowP 119753 195623, rowP 65710 135851]⟩
def rowsW_row164 : TRow := ⟨3, [rowP 146571 194748, rowP 72867 161191, rowP 88041 81641, rowP 168922 77571, rowP 192006 155196, rowP 122043 195983, rowP 65867 137651, rowP 109258 69272, rowP 185958 95261, rowP 178847 175932, rowP 98783 188101, rowP 68023 113186, rowP 133538 65582, rowP 195287 117980, rowP 158979 190369, rowP 80057 172211, rowP 79034 91234, rowP 157472 71088, rowP 195597 142537, rowP 135192 196478, rowP 68495 150544, rowP 97352 74876, rowP 177698 85018, rowP 186846 165484, rowP 110826 193402, rowP 65721 126142, rowP 120406 66409, rowP 191377 105416, rowP 170262 183598, rowP 89303 181573, rowP 72124 102432, rowP 144957 67023, rowP 196587 129416, rowP 148175 194336, rowP 73646 162652, rowP 86806 82744, rowP 167559 76632, rowP 192596 153649, rowP 123686 196190, rowP 66054 139296, rowP 107704 69843, rowP 185036 93886, rowP 179965 174711, rowP 100234 188899, rowP 67591 114785, rowP 131883 65541, rowP 194935 116362, rowP 160468 189645, rowP 81112 173487, rowP 78044 92561, rowP 155948 70441, rowP 195866 140903, rowP 136843 196353, rowP 69007 152118, rowP 95943 75745, rowP 176520 83855, rowP 187697 164064, rowP 112407 193894, rowP 65617 127794, rowP 118776 66699, rowP 190710 103900, rowP 171576 182592, rowP 90593 182612, rowP 71420 103930]⟩
def rowsW_row165 : TRow := ⟨3, [rowP 146073 194867, rowP 72403 160278, rowP 89211 80647, rowP 170576 78780, rowP 191017 157557, rowP 119011 195488, rowP 65604 134077, rowP 113160 68031, rowP 188339 99206, rowP 175200 179524, rowP 94007 185119, rowP 69974 107363, rowP 140165 66169, rowP 196332 125067, rowP 151855 193225, rowP 75326 165530, rowP 84767 84694, rowP 165619 75381, rowP 193192 151954, rowP 124963 196322, rowP 66155 140062, rowP 107460 69937, rowP 185178 94093, rowP 179453 175277, rowP 99114 188288, rowP 68059 113060, rowP 134181 65609, rowP 195507 119114, rowP 157461 191059, rowP 78717 170492, rowP 80713 89131, rowP 160371 72450, rowP 194843 146175, rowP 130967 196607, rowP 67252 145971, rowP 101959 72357, rowP 181563 89292, rowP 183300 170659, rowP 104491 190975, rowP 66674 118909, rowP 128171 65600, rowP 194141 113261, rowP 162846 188389, rowP 82549 175123, rowP 77083 93921, rowP 154878 70012, rowP 195959 140269, rowP 136972 196341, rowP 68885 151755, rowP 96702 75271, rowP 177523 84841, rowP 186707 165707, rowP 110090 193158, rowP 65831 124859, rowP 122185 66141, rowP 192244 107558, rowP 167964 185237, rowP 86789 179383, rowP 73906 99023, rowP 149184 68088, rowP 196529 134285, rowP 142926 195526, rowP 71042 157366, rowP 91734 78654]⟩
def rowsW_row166 : TRow := ⟨2, [rowP 145574 194983, rowP 71954 159358, rowP 90404 79679, rowP 172190 80040, rowP 189937 159878, rowP 116006 194852, rowP 65538 130494, rowP 117133 67035, rowP 190436 103308, rowP 171284 182820, rowP 89505 181739, rowP 72462 101747, rowP 146699 67426, rowP 196597 132227, rowP 144445 195228, rowP 71465 158311, rowP 91317 78970, rowP 173083 80773, rowP 189420 160911, rowP 114884 194577, rowP 65558 129338, rowP 118264 66799, rowP 190916 104359, rowP 170365 183521, rowP 88618 180998, rowP 72988 100719, rowP 147818 67711, rowP 196567 133382, rowP 143312 195454, rowP 70994 157256, rowP 92242 78278, rowP 173964 81521, rowP 188885 161935, rowP 113767 194282, rowP 65599 128184, rowP 119399 66583, rowP 191378 105418, rowP 169435 184206, rowP 87744 180242, rowP 73532 99699, rowP 148933 68016, rowP 196516 134536, rowP 142175 195660, rowP 70541 156193, rowP 93178 77601, rowP 174831 82285, rowP 188332 162950, rowP 112655 193967, rowP 65660 127030, rowP 120538 66388, rowP 191821 106485, rowP 168492 184874, rowP 86884 179470, rowP 74094 98690, rowP 150042 68341, rowP 196445 135690, rowP 141034 195846, rowP 70108 155122, rowP 94127 76941, rowP 175684 83064, rowP 187761 163954, rowP 111549 193632, rowP 65742 125877, rowP 121680 66212]⟩
def rowsW_row167 : TRow := ⟨2, [rowP 145074 195094, rowP 71519 158431, rowP 91620 78740, rowP 173765 81350, rowP 188767 162155, rowP 113034 194076, rowP 65668 126913, rowP 121160 66289, rowP 192240 107547, rowP 167123 185801, rowP 85309 177984, rowP 75465 96390, rowP 153071 69338, rowP 196080 139373, rowP 136852 196352, rowP 68534 150667, rowP 98566 74165, rowP 179719 87158, rowP 184365 169212, rowP 105199 191284, rowP 66721 118662, rowP 129445 65556, rowP 194727 115484, rowP 159900 189926, rowP 79736 171810, rowP 80305 89625, rowP 160713 72622, rowP 194505 147540, rowP 128537 196558, rowP 66555 142588, rowP 106036 70506, rowP 184889 93673, rowP 179105 175656, rowP 97780 187522, rowP 68811 110611, rowP 137757 65877, rowP 196189 123673, rowP 152213 193104, rowP 74989 164979, rowP 85964 83529, rowP 167878 76848, rowP 191908 155442, rowP 120262 195710, rowP 65616 134323, rowP 113909 67823, rowP 189193 100791, rowP 173071 181381, rowP 90898 182850, rowP 71905 102889, rowP 145961 67249, rowP 196601 131980, rowP 144185 195282, rowP 71146 157602, rowP 92349 78198, rowP 174450 81946, rowP 188331 162952, rowP 112162 193820, rowP 65732 126006, rowP 122059 66158, rowP 192560 108397, rowP 166360 186295, rowP 84663 177345, rowP 75951 95622, rowP 153925 69649]⟩
def rowsW_row168 : TRow := ⟨3, [rowP 144574 195201, rowP 71099 157497, rowP 92857 77830, rowP 175297 82708, rowP 187509 164384, rowP 110101 193162, rowP 65993 123344, rowP 125225 65797, rowP 193741 111902, rowP 162741 188447, rowP 81451 173883, rowP 78955 91336, rowP 159217 71887, rowP 194785 146419, rowP 129180 196580, rowP 66579 142717, rowP 106388 70362, rowP 185394 94410, rowP 178139 176675, rowP 96144 186524, rowP 69612 108318, rowP 140674 66243, rowP 196488 127112, rowP 148424 194268, rowP 72805 161072, rowP 89710 80236, rowP 172294 80124, rowP 189419 160913, rowP 113891 194316, rowP 65645 127290, rowP 121292 66269, rowP 192469 108151, rowP 166150 186429, rowP 84129 176803, rowP 76650 94558, rowP 155589 70294, rowP 195596 142541, rowP 133142 196575, rowP 67400 146593, rowP 102765 71964, rowP 183079 91195, rowP 180808 173748, rowP 99558 188533, rowP 68350 112073, rowP 136740 65781, rowP 196129 123166, rowP 152211 193105, rowP 74725 164538, rowP 86714 82828, rowP 169141 77726, rowP 191116 157333, rowP 117744 195238, rowP 65536 131250, rowP 117394 66979, rowP 190972 104483, rowP 169431 184208, rowP 86978 179556, rowP 74543 97913, rowP 151872 68924, rowP 196171 138622, rowP 137096 196330, rowP 68454 150411, rowP 99246 73782, rowP 180575 88125]⟩
def rowsW_row169 : TRow := ⟨3, [rowP 144072 195305, rowP 70694 156557, rowP 94115 76949, rowP 176787 84113, rowP 186165 166563, rowP 107215 192111, rowP 66512 119798, rowP 129314 65559, rowP 194933 116352, rowP 158167 190744, rowP 77960 169466, rowP 82904 86632, rowP 165072 75045, rowP 192729 153282, rowP 121534 195910, rowP 65630 134586, rowP 114645 67628, rowP 189996 102386, rowP 170877 183134, rowP 87940 180414, rowP 74154 98586, rowP 151621 68840, rowP 196142 138867, rowP 136340 196395, rowP 68091 149194, rowP 100815 72938, rowP 182048 89884, rowP 181553 172864, rowP 100124 188840, rowP 68312 112199, rowP 137119 65815, rowP 196231 124053, rowP 150876 193543, rowP 73770 162876, rowP 88532 81218, rowP 171495 79488, rowP 189649 160459, rowP 113889 194315, rowP 65676 126777, rowP 122308 66124, rowP 192990 109598, rowP 164401 187499, rowP 82377 174933, rowP 78422 92046, rowP 158877 71726, rowP 194753 146551, rowP 128532 196558, rowP 66382 141574, rowP 107945 69752, rowP 186585 96240, rowP 176223 178572, rowP 93472 184749, rowP 71002 104868, rowP 144838 66998, rowP 196603 131853, rowP 143305 195456, rowP 70394 155834, rowP 94764 76512, rowP 177344 84662, rowP 185738 167218, rowP 106488 191822, rowP 66652 119029, rowP 130096 65543, rowP 195104 117116]⟩
def rowsW_row170 : TRow := ⟨2, [rowP 143570 195405, rowP 70303 155610, rowP 95394 76098, rowP 178232 85565, rowP 184737 168687, rowP 104381 190926, rowP 67225 116286, rowP 133409 65577, rowP 195809 120875, rowP 153427 192677, rowP 74861 164766, rowP 87276 82318, rowP 170577 78781, rowP 189936 159880, rowP 114018 194350, rowP 65702 126399, rowP 123191 66011, rowP 193435 110928, rowP 162739 188449, rowP 80787 173101, rowP 80224 89726, rowP 161961 73272, rowP 193701 150371, rowP 124071 196233, rowP 65771 136626, rowP 113165 68029, rowP 189542 101470, rowP 171280 182823, rowP 87938 180412, rowP 74410 98140, rowP 152593 69170, rowP 195941 140392, rowP 134294 196528, rowP 67431 146718, rowP 103575 71583, rowP 184224 92734, rowP 178842 175937, rowP 96140 186522, rowP 69977 107356, rowP 142700 66575, rowP 196602 130186, rowP 144438 195230, rowP 70640 156429, rowP 94654 76585, rowP 177613 84931, rowP 185241 167959, rowP 105192 191281, rowP 67031 117150, rowP 132524 65552, rowP 195666 120002, rowP 154257 192369, rowP 75321 165522, rowP 86621 82914, rowP 169867 78252, rowP 190320 159082, rowP 114875 194575, rowP 65645 127283, rowP 122313 66123, rowP 193157 110087, rowP 163512 188015, rowP 81360 173776, rowP 79670 90416, rowP 161177 72860, rowP 193956 149523]⟩
def rowsW_row171 : TRow := ⟨2, [rowP 143067 195500, rowP 69927 154658, rowP 96692 75277, rowP 179630 87060, rowP 183227 170754, rowP 101606 189610, rowP 68129 112818, rowP 137495 65851, rowP 196366 125449, rowP 148551 194234, rowP 72176 159817, rowP 92032 78432, rowP 175675 83056, rowP 186440 166133, rowP 106737 191922, rowP 66795 118286, rowP 131876 65540, rowP 195643 119867, rowP 153905 192501, rowP 74859 164764, rowP 87660 81976, rowP 171391 79407, rowP 189244 161254, rowP 112047 193785, rowP 65935 123848, rowP 126251 65713, rowP 194443 114369, rowP 159092 190315, rowP 77957 169462, rowP 83607 85882, rowP 166810 76138, rowP 191619 156151, rowP 117498 195186, rowP 65555 129463, rowP 120661 66368, rowP 192777 108993, rowP 164071 187693, rowP 81447 173878, rowP 79905 90120, rowP 161965 73274, rowP 193547 150864, rowP 123049 196115, rowP 65659 135090, rowP 115148 67499, rowP 190655 103781, rowP 168807 184653, rowP 85302 177977, rowP 76581 94661, rowP 156893 70837, rowP 195015 145431, rowP 128659 196563, rowP 66245 140687, rowP 109752 69100, rowP 188094 98769, rowP 173265 181218, rowP 89496 181731, rowP 73658 99471, rowP 151629 68843, rowP 196011 139892, rowP 134287 196529, rowP 67309 146214, rowP 104514 71158, rowP 185112 93996, rowP 177412 177413]⟩
def rowsW_row172 : TRow := ⟨2, [rowP 142563 195592, rowP 69566 153699, rowP 98009 74487, rowP 180982 88599, rowP 181638 172761, rowP 98895 188165, rowP 69221 109405, rowP 141556 66380, rowP 196600 130050, rowP 143568 195405, rowP 69926 154655, rowP 97131 75009, rowP 180314 87826, rowP 182282 171968, rowP 99789 188659, rowP 68890 110372, rowP 140547 66224, rowP 196576 129029, rowP 144569 195202, rowP 70301 155606, rowP 96261 75545, rowP 179634 87064, rowP 182913 171164, rowP 100691 189140, rowP 68575 111344, rowP 139535 66084, rowP 196536 128008, rowP 145567 194984, rowP 70691 156550, rowP 95400 76094, rowP 178942 86312, rowP 183532 170351, rowP 101599 189607, rowP 68275 112320, rowP 138520 65960, rowP 196480 126987, rowP 146562 194751, rowP 71095 157488, rowP 94547 76657, rowP 178238 85571, rowP 184138 169529, rowP 102516 190059, rowP 67991 113302, rowP 137505 65852, rowP 196409 125968, rowP 147553 194501, rowP 71515 158420, rowP 93703 77233, rowP 177523 84841, rowP 184731 168697, rowP 103439 190497, rowP 67721 114287, rowP 136487 65760, rowP 196321 124950, rowP 148539 194237, rowP 71948 159345, rowP 92869 77822, rowP 176797 84123, rowP 185311 167856, rowP 104368 190921, rowP 67467 115277, rowP 135468 65683, rowP 196218 123934, rowP 149522 193957]⟩
def rowsW_row173 : TRow := ⟨2, [rowP 142059 195680, rowP 69220 152736, rowP 99344 73727, rowP 182285 90179, rowP 179971 174704, rowP 96255 186594, rowP 70497 106057, rowP 145576 67161, rowP 196509 134656, rowP 138509 196184, rowP 68127 149320, rowP 102528 72078, rowP 184445 93041, rowP 177512 177313, rowP 93270 184607, rowP 71956 102781, rowP 149050 68050, rowP 196215 138230, rowP 134936 196493, rowP 67224 145850, rowP 105798 70605, rowP 186445 96018, rowP 174913 179784, rowP 90399 182459, rowP 73592 99590, rowP 152470 69128, rowP 195726 141782, rowP 131352 196607, rowP 66511 142336, rowP 109143 69313, rowP 188279 99099, rowP 172183 182109, rowP 87649 180158, rowP 75400 96493, rowP 155827 70391, rowP 195044 145303, rowP 127767 196524, rowP 65991 138788, rowP 112553 68206, rowP 189942 102276, rowP 169330 184281, rowP 85029 177709, rowP 77375 93500, rowP 159108 71836, rowP 194170 148780, rowP 124192 196245, rowP 65667 135216, rowP 116020 67287, rowP 191429 105539, rowP 166362 186294, rowP 82547 175121, rowP 79510 90619, rowP 162306 73458, rowP 193107 152205, rowP 120638 195772, rowP 65538 131633, rowP 119531 66560, rowP 192735 108878, rowP 163289 188142, rowP 80211 172401, rowP 81800 87860, rowP 165411 75252, rowP 191858 155566, rowP 117115 195104]⟩
def rowsW_row174 : TRow := ⟨3, [rowP 141554 195764, rowP 68889 151767, rowP 100697 73000, rowP 183537 91799, rowP 178230 176580, rowP 93692 184902, rowP 71955 102783, rowP 149540 68192, rowP 196096 139245, rowP 133404 196566, rowP 66793 143850, rowP 108176 69665, rowP 188025 98649, rowP 172186 182106, rowP 87270 179820, rowP 75945 95632, rowP 157238 70986, rowP 194569 147290, rowP 125218 196346, rowP 65702 135734, rowP 116013 67289, rowP 191624 106005, rowP 165501 186835, rowP 81533 173977, rowP 80795 89033, rowP 164527 74718, rowP 192051 155082, rowP 117124 195106, rowP 65630 127546, rowP 124085 65909, rowP 194278 113752, rowP 158278 190693, rowP 76569 167464, rowP 86430 83092, rowP 171293 79330, rowP 188580 162499, rowP 109247 192867, rowP 66581 119412, rowP 132266 65546, rowP 195944 121770, rowP 150630 193621, rowP 72456 160383, rowP 92762 77899, rowP 177432 84750, rowP 184212 169426, rowP 101711 189663, rowP 68539 111460, rowP 140428 66207, rowP 196598 129932, rowP 142677 195572, rowP 69258 152844, rowP 99692 73536, rowP 182847 90893, rowP 179014 175754, rowP 94633 185544, rowP 71472 103815, rowP 148444 67880, rowP 196228 138113, rowP 134542 196516, rowP 67025 144965, rowP 107112 70072, rowP 187453 97664, rowP 173067 181384, rowP 88124 180574]⟩
def rowsW_row175 : TRow := ⟨2, [rowP 141048 195844, rowP 68573 150792, rowP 102066 72304, rowP 184739 93458, rowP 176417 178387, rowP 91210 183091, rowP 73590 99594, rowP 153431 69468, rowP 195361 143793, rowP 128286 196548, rowP 65934 138286, rowP 114025 67791, rowP 191019 104590, rowP 166370 186289, rowP 81871 174365, rowP 80793 89035, rowP 164964 74980, rowP 191669 156030, rowP 115629 194762, rowP 65772 125505, rowP 126632 65686, rowP 195019 116730, rowP 154980 192091, rowP 74403 163991, rowP 89909 80075, rowP 175207 82625, rowP 185672 167317, rowP 103560 190553, rowP 68095 112936, rowP 139409 66068, rowP 196587 129416, rowP 142681 195571, rowP 69091 152365, rowP 100591 73055, rowP 183771 92114, rowP 177598 177226, rowP 92537 184082, rowP 72813 101056, rowP 151868 68923, rowP 195662 142164, rowP 129941 196598, rowP 66137 139929, rowP 112432 68242, rowP 190331 103084, rowP 167754 185380, rowP 82981 175594, rowP 79747 90319, rowP 163536 74141, rowP 192280 154491, rowP 117243 195132, rowP 65653 127156, rowP 124982 65819, rowP 194636 115119, rowP 156514 191467, rowP 75253 165412, rowP 88634 81131, rowP 173969 81526, rowP 186570 165927, rowP 105071 191229, rowP 67657 114533, rowP 137764 65878, rowP 196524 127761, rowP 144307 195257, rowP 69649 153924]⟩
def rowsW_row176 : TRow := ⟨2, [rowP 140542 195920, rowP 68273 149814, rowP 103451 71640, rowP 185888 95153, rowP 174534 180122, rowP 88817 181166, rowP 75396 96499, rowP 157235 70985, rowP 194308 148278, rowP 123184 196131, rowP 65555 132668, rowP 120024 66473, rowP 193395 110805, rowP 160132 189812, rowP 77147 168315, rowP 86426 83095, rowP 172093 79962, rowP 187573 164277, rowP 106380 191778, rowP 67434 115411, rowP 137371 65839, rowP 196530 127879, rowP 143690 195381, rowP 69260 152851, rowP 100589 73056, rowP 184073 92525, rowP 176873 177946, rowP 91307 183166, rowP 73778 99253, rowP 154277 69781, rowP 195072 145176, rowP 126363 196438, rowP 65711 135858, rowP 116890 67088, rowP 192334 107792, rowP 162959 188327, rowP 79025 170898, rowP 84142 85327, rowP 169554 78024, rowP 189123 161485, rowP 109366 192909, rowP 66747 118530, rowP 134186 65610, rowP 196296 124693, rowP 146808 194690, rowP 70395 155836, rowP 97798 74610, rowP 182132 89988, rowP 179102 175659, rowP 93893 185041, rowP 72296 102082, rowP 151263 68724, rowP 195683 142042, rowP 129553 196590, rowP 66021 139037, rowP 113789 67855, rowP 191127 104835, rowP 165711 186705, rowP 81027 173387, rowP 81969 87668, rowP 166924 76212, rowP 190536 158620, rowP 112405 193893, rowP 66212 121679]⟩
def rowsW_row177 : TRow := ⟨3, [rowP 140035 195992, rowP 67987 148830, rowP 104852 71009, rowP 186983 96883, rowP 172586 181782, rowP 86516 179131, rowP 77369 93508, rowP 160937 72736, rowP 192943 152678, rowP 118130 195317, rowP 65660 127039, rowP 126119 65723, rowP 195129 117228, rowP 153546 192633, rowP 73162 161755, rowP 92756 77903, rowP 178500 85844, rowP 182361 171868, rowP 97673 187459, rowP 70646 105699, rowP 147941 67744, rowP 196111 139121, rowP 131993 196601, rowP 66284 140947, rowP 112427 68243, rowP 190759 104009, rowP 166043 186497, rowP 80950 173295, rowP 82390 87196, rowP 167876 76846, rowP 189821 160114, rowP 110338 193241, rowP 66650 119035, rowP 134183 65609, rowP 196344 125201, rowP 145815 194928, rowP 69832 154410, rowP 99577 73599, rowP 183696 92012, rowP 176962 177859, rowP 91000 182930, rowP 74220 98469, rowP 155591 70295, rowP 194630 147049, rowP 123938 196218, rowP 65561 132915, rowP 120285 66429, rowP 193631 111545, rowP 158971 190373, rowP 76144 166819, rowP 88147 81549, rowP 174258 81777, rowP 185809 167110, rowP 102858 190224, rowP 68616 111214, rowP 142200 66487, rowP 196571 133262, rowP 137860 196255, rowP 67429 146711, rowP 106874 70166, rowP 188095 98771, rowP 170867 183141, rowP 84934 177615, rowP 78655 91734]⟩
def rowsW_row178 : TRow := ⟨2, [rowP 139528 196060, rowP 67718 147842, rowP 106266 70411, rowP 188024 98647, rowP 170574 183364, rowP 84313 176991, rowP 79503 90629, rowP 164523 74716, rowP 191273 156971, rowP 113156 194111, rowP 66247 121440, rowP 132259 65546, rowP 196202 123794, rowP 146692 194719, rowP 69972 154774, rowP 99684 73541, rowP 184071 92523, rowP 176136 178654, rowP 89701 181899, rowP 75331 96605, rowP 158058 71349, rowP 193776 150126, rowP 120267 195711, rowP 65579 128698, rowP 124975 65820, rowP 194991 116607, rowP 153663 192591, rowP 72982 161412, rowP 93489 77382, rowP 179463 86876, rowP 181141 173356, rowP 95601 186179, rowP 71848 103008, rowP 151259 68722, rowP 195504 143045, rowP 127512 196511, rowP 65720 135985, rowP 117767 66900, rowP 192990 109598, rowP 160355 189701, rowP 76710 167675, rowP 87760 81887, rowP 174256 81776, rowP 185527 167534, rowP 101940 189777, rowP 69098 109758, rowP 144210 66866, rowP 196436 135816, rowP 134800 196501, rowP 66670 143212, rowP 110723 68775, rowP 190222 102855, rowP 166684 186087, rowP 81111 173485, rowP 82566 87001, rowP 168515 77285, rowP 189239 161262, rowP 108639 192649, rowP 67115 116772, rowP 136999 65804, rowP 196558 128528, rowP 142043 195683, rowP 68416 150288, rowP 103931 71419]⟩
def rowsW_row179 : TRow := ⟨2, [rowP 139020 196124, rowP 67463 146850, rowP 107695 69847, rowP 189009 100442, rowP 168501 184867, rowP 82212 174749, rowP 81791 87870, rowP 167977 76915, rowP 189304 161137, rowP 108291 192521, rowP 67313 115911, rowP 138387 65945, rowP 196604 130435, rowP 139651 196043, rowP 67620 147467, rowP 107101 70076, rowP 188709 99881, rowP 169022 184501, rowP 82639 175222, rowP 81373 88351, rowP 167449 76559, rowP 189593 160570, rowP 108888 192739, rowP 67169 116531, rowP 137755 65877, rowP 196595 129799, rowP 140282 195957, rowP 67782 148083, rowP 106510 70312, rowP 188404 99323, rowP 169539 184130, rowP 83070 175690, rowP 80961 88836, rowP 166918 76208, rowP 189877 160000, rowP 109488 192952, rowP 67031 117152, rowP 137121 65815, rowP 196580 129162, rowP 140911 195865, rowP 67950 148697, rowP 105921 70554, rowP 188093 98767, rowP 170053 183754, rowP 83506 176154, rowP 80553 89324, rowP 166384 75863, rowP 190155 159428, rowP 110090 193158, rowP 66899 117775, rowP 136487 65760, rowP 196558 128526, rowP 141540 195766, rowP 68124 149309, rowP 105335 70801, rowP 187776 98215, rowP 170563 183373, rowP 83946 176614, rowP 80150 89817, rowP 165846 75522, rowP 190428 158852, rowP 110694 193359, rowP 66772 118399, rowP 135852 65710]⟩
def rowsW_row180 : TRow := ⟨2, [rowP 138511 196184, rowP 67225 145855, rowP 109136 69315, rowP 189938 102267, rowP 166372 186288, rowP 80219 172412, rowP 84226 85241, rowP 171288 79326, rowP 187048 165154, rowP 103564 190555, rowP 68850 110495, rowP 144452 66916, rowP 196331 137083, rowP 132508 196592, rowP 66138 139936, rowP 114893 67564, rowP 192332 107788, rowP 161159 189293, rowP 76642 167573, rowP 88627 81138, rowP 175864 83233, rowP 183686 170144, rowP 98224 187782, rowP 70999 104874, rowP 150280 68414, rowP 195505 143043, rowP 126492 196447, rowP 65598 133943, rowP 120786 66348, rowP 194209 113505, rowP 155692 191807, rowP 73523 162427, rowP 93386 77455, rowP 180063 87543, rowP 179881 174805, rowP 93161 184530, rowP 73655 99475, rowP 155946 70440, rowP 194135 148902, rowP 120515 195752, rowP 65611 127926, rowP 126766 65677, rowP 195554 119370, rowP 150017 193809, rowP 70890 157017, rowP 98462 74224, rowP 183849 92220, rowP 175663 179098, rowP 88418 180827, rowP 76795 94342, rowP 161402 72977, rowP 192234 154611, rowP 114627 194511, rowP 66176 121935, rowP 132782 65558, rowP 196356 125334, rowP 144183 195283, rowP 68764 151387, rowP 103814 71473, rowP 187190 97224, rowP 171070 182985, rowP 84034 176705, rowP 80393 89518, rowP 166603 76004]⟩
def rowsW_row181 : TRow := ⟨2, [rowP 138002 196240, rowP 67001 144855, rowP 110589 68818, rowP 190809 104121, rowP 164189 187624, rowP 78338 169984, rowP 86801 82749, rowP 174441 81939, rowP 184515 169002, rowP 99006 188227, rowP 70845 105230, rowP 150399 68450, rowP 195386 143668, rowP 125347 196357, rowP 65547 132283, rowP 122937 66042, rowP 194876 116105, rowP 152701 192935, rowP 71842 159122, rowP 96914 75141, rowP 183076 91191, rowP 176228 178567, rowP 88618 180998, rowP 76935 94136, rowP 162075 73333, rowP 191765 155795, rowP 112905 194039, rowP 66536 119666, rowP 135588 65691, rowP 196563 128648, rowP 140407 195939, rowP 67555 147215, rowP 108302 69618, rowP 189772 101930, rowP 166257 186361, rowP 79813 171907, rowP 85044 84419, rowP 172595 80369, rowP 185881 167000, rowP 101141 189374, rowP 69931 107475, rowP 148070 67778, rowP 195807 141281, rowP 127765 196524, rowP 65636 134705, rowP 120538 66388, rowP 194279 113756, rowP 154974 192093, rowP 72920 161293, rowP 94869 76442, rowP 181566 89295, rowP 177954 176865, rowP 90493 182534, rowP 75607 96163, rowP 159919 72226, rowP 192638 153534, rowP 115246 194668, rowP 66158 122060, rowP 133167 65569, rowP 196428 126228, rowP 142799 195550, rowP 68195 149552, rowP 106045 70502, rowP 188654 99780]⟩
def rowsW_row182 : TRow := ⟨2, [rowP 137493 196292, rowP 66794 143852, rowP 112054 68355, rowP 191622 106000, rowP 161955 188874, rowP 76573 167470, rowP 89508 80401, rowP 177425 84743, rowP 181719 172663, rowP 94643 185550, rowP 73286 100156, rowP 156176 70535, rowP 193777 150124, rowP 118255 195342, rowP 65854 124614, rowP 131108 65536, rowP 196296 124686, rowP 143817 195356, rowP 68345 150054, rowP 106034 70507, rowP 188892 100220, rowP 167440 185590, rowP 80378 172607, rowP 84769 84692, rowP 172691 80448, rowP 185530 167530, rowP 100124 188840, rowP 70549 105933, rowP 150159 68377, rowP 195335 143924, rowP 124578 196285, rowP 65536 130999, rowP 124723 65844, rowP 195363 118362, rowP 150019 193809, rowP 70493 156075, rowP 100252 73234, rowP 185611 94734, rowP 172579 181788, rowP 84666 177348, rowP 80471 89424, rowP 167561 76633, rowP 188823 162051, rowP 105900 191581, rowP 68387 111950, rowP 143960 66815, rowP 196281 137601, rowP 130962 196607, rowP 65840 137384, rowP 118398 66773, rowP 193819 112158, rowP 156042 191664, rowP 73217 161859, rowP 94764 76512, rowP 181811 89593, rowP 177322 177502, rowP 89396 181649, rowP 76654 94552, rowP 162083 73337, rowP 191567 156277, rowP 111915 193745, rowP 66822 118148, rowP 137638 65865, rowP 196607 131217]⟩
def rowsW_row183 : TRow := ⟨2, [rowP 136983 196340, rowP 66602 142847, rowP 113529 67927, rowP 192376 107905, rowP 159674 190036, rowP 74927 164876, rowP 92340 78205, rowP 180228 87729, rowP 178671 176118, rowP 90502 182541, rowP 76152 95310, rowP 161733 73151, rowP 191522 156383, rowP 111316 193559, rowP 67057 117033, rowP 139278 66051, rowP 196567 133380, rowP 134681 196508, rowP 66227 140569, rowP 115764 67348, rowP 193154 110078, rowP 157580 191007, rowP 73771 162878, rowP 94226 76874, rowP 181724 89487, rowP 177055 177767, rowP 88714 181080, rowP 77446 93398, rowP 163754 74266, rowP 190593 158497, rowP 109127 192824, rowP 67591 114787, rowP 141563 66381, rowP 196445 135685, rowP 132374 196595, rowP 65933 138279, rowP 118018 66849, rowP 193855 112278, rowP 155452 191904, rowP 72687 160840, rowP 96158 75610, rowP 183158 91297, rowP 175382 179357, rowP 86979 179557, rowP 78806 91533, rowP 165734 75453, rowP 189590 160576, rowP 106966 192013, rowP 68204 112561, rowP 143835 66790, rowP 196242 137985, rowP 130065 196600, rowP 65720 135980, rowP 120288 66429, rowP 194478 114501, rowP 153294 192725, rowP 71674 158765, rowP 98133 74415, rowP 184526 93156, rowP 173654 180888, rowP 85299 177974, rowP 80231 89717, rowP 167672 76708, rowP 188515 162619]⟩
def rowsW_row184 : TRow := ⟨2, [rowP 136473 196385, rowP 66426 141838, rowP 115014 67533, rowP 193070 109831, rowP 157349 191108, rowP 73405 162208, rowP 95288 76167, rowP 182840 90884, rowP 175389 179351, rowP 86609 179218, rowP 79425 90728, rowP 167021 76275, rowP 188644 162382, rowP 104613 191029, rowP 69137 109645, rowP 147321 67582, rowP 195684 142032, rowP 125473 196368, rowP 65536 130874, rowP 125867 65743, rowP 195749 120500, rowP 146938 194658, rowP 69009 152125, rowP 104974 70956, rowP 188832 100108, rowP 166690 186083, rowP 79183 171103, rowP 86899 82659, rowP 175679 83060, rowP 182597 171570, rowP 94958 185759, rowP 73593 99588, rowP 157710 71194, rowP 192941 152685, rowP 114631 194512, rowP 66492 119916, rowP 136866 65792, rowP 196606 131466, rowP 136080 196416, rowP 66362 141449, rowP 115396 67438, rowP 193197 110205, rowP 156988 191266, rowP 73218 161861, rowP 95619 75953, rowP 183081 91196, rowP 175098 179617, rowP 86320 178949, rowP 79668 90418, rowP 167350 76493, rowP 188455 162728, rowP 104253 190869, rowP 69267 109272, rowP 147703 67681, rowP 195617 142421, rowP 125080 196333, rowP 65538 130480, rowP 126260 65712, rowP 195812 120889, rowP 146555 194752, rowP 68884 151751, rowP 105337 70800, rowP 189017 100457, rowP 166358 186297]⟩
def rowsW_row185 : TRow := ⟨2, [rowP 135963 196425, rowP 66266 140827, rowP 116507 67174, rowP 193703 111779, rowP 154985 192089, rowP 72009 159472, rowP 98342 74293, rowP 185249 94196, rowP 171888 182345, rowP 82987 175601, rowP 83078 86444, rowP 171992 79881, rowP 185173 168058, rowP 98226 187783, rowP 72067 102550, rowP 155109 70103, rowP 193664 150492, rowP 116377 194939, rowP 66286 121184, rowP 136096 65728, rowP 196607 131205, rowP 135829 196435, rowP 66246 140694, rowP 116638 67145, rowP 193743 111907, rowP 154860 192138, rowP 71951 159351, rowP 98458 74227, rowP 185324 94307, rowP 171783 182429, rowP 82896 175502, rowP 83169 86346, rowP 172097 79965, rowP 185098 168168, rowP 98111 187715, rowP 72126 102430, rowP 155234 70152, rowP 193624 150620, rowP 116246 194909, rowP 66306 121052, rowP 136230 65739, rowP 196607 131339, rowP 135696 196444, rowP 66226 140562, rowP 116768 67115, rowP 193782 112035, rowP 154735 192186, rowP 71894 159231, rowP 98574 74160, rowP 185399 94417, rowP 171678 182512, rowP 82805 175404, rowP 83261 86249, rowP 172201 80049, rowP 185022 168278, rowP 97995 187648, rowP 72184 102310, rowP 155358 70202, rowP 193584 150748, rowP 116116 194878, rowP 66327 120920, rowP 136363 65749, rowP 196606 131473, rowP 135562 196453]⟩
def rowsW_row186 : TRow := ⟨2, [rowP 135452 196461, rowP 66121 139813, rowP 118008 66851, rowP 194276 113745, rowP 152584 192976, rowP 70743 156673, rowP 101495 72589, rowP 187446 97652, rowP 168185 185086, rowP 79658 171712, rowP 87085 82490, rowP 176605 83937, rowP 181144 173352, rowP 92232 183859, rowP 75807 95847, rowP 162523 73576, rowP 190541 158610, rowP 107570 192249, rowP 68460 111711, rowP 146203 67306, rowP 195705 141907, rowP 124580 196285, rowP 65570 128953, rowP 128807 65575, rowP 196271 124434, rowP 142052 195681, rowP 67340 146346, rowP 111571 68504, rowP 192196 107433, rowP 158743 190479, rowP 73646 162652, rowP 95723 75886, rowP 183771 92114, rowP 173464 181050, rowP 84039 176710, rowP 82391 87194, rowP 171597 79567, rowP 185169 168063, rowP 97778 187521, rowP 72523 101626, rowP 156538 70686, rowP 193024 152445, rowP 113887 194314, rowP 66821 118152, rowP 139667 66102, rowP 196471 135305, rowP 131218 196607, rowP 65692 135598, rowP 122185 66141, rowP 195263 117865, rowP 148539 194237, rowP 69215 152722, rowP 105335 70801, rowP 189487 101364, rowP 164617 187371, rowP 77140 168306, rowP 90316 79749, rowP 179555 86977, rowP 178308 176499, rowP 88903 181239, rowP 78198 92350, rowP 166172 75728, rowP 188638 162394, rowP 103667 190603]⟩
def rowsW_row187 : TRow := ⟨2, [rowP 134941 196493, rowP 65992 138797, rowP 119517 66562, rowP 194786 115728, rowP 150150 193769, rowP 69610 153818, rowP 104735 71060, rowP 189423 101238, rowP 164298 187560, rowP 76643 167575, rowP 91418 78894, rowP 180817 88406, rowP 176600 178211, rowP 86702 179303, rowP 80304 89627, rowP 169446 77946, rowP 186371 166242, rowP 99227 188351, rowP 72012 102665, rowP 155942 70438, rowP 193068 152318, rowP 113522 194214, rowP 67003 117281, rowP 141055 66300, rowP 196319 137213, rowP 128793 196568, rowP 65555 132664, rowP 125614 65763, rowP 195944 121767, rowP 144190 195281, rowP 67748 147958, rowP 110476 68856, rowP 191962 106838, rowP 158858 190425, rowP 73462 162314, rowP 96482 75407, rowP 184597 93256, rowP 171981 182271, rowP 82377 174933, rowP 84412 85052, rowP 174256 81776, rowP 182831 171270, rowP 93999 185114, rowP 74934 97255, rowP 161515 73036, rowP 190804 158035, rowP 107682 192291, rowP 68577 111337, rowP 147082 67521, rowP 195456 143301, rowP 122664 196066, rowP 65694 126517, rowP 131758 65539, rowP 196530 127888, rowP 138114 196228, rowP 66445 141949, rowP 116397 67200, rowP 193966 112651, rowP 153173 192768, rowP 70787 156777, rowP 101851 72410, rowP 187905 98439, rowP 167003 185879, rowP 78481 170176]⟩
def rowsW_row188 : TRow := ⟨2, [rowP 134430 196521, rowP 65880 137779, rowP 121032 66309, rowP 195234 117727, rowP 147687 194466, rowP 68611 150913, rowP 108055 69710, rowP 191173 104941, rowP 160247 189755, rowP 73960 163216, rowP 96043 75683, rowP 184593 93250, rowP 171586 182584, rowP 81702 174172, rowP 85498 83976, rowP 175770 83144, rowP 181226 173255, rowP 91513 183322, rowP 76863 94243, rowP 165074 75047, rowP 188765 162159, rowP 102981 190282, rowP 70499 106052, rowP 152954 69297, rowP 193887 149759, rowP 115627 194762, rowP 66674 118911, rowP 139916 66135, rowP 196376 136577, rowP 128919 196572, rowP 65547 132279, rowP 126508 65695, rowP 196129 123164, rowP 142302 195638, rowP 67165 145596, rowP 113291 67993, rowP 193156 110082, rowP 155214 191998, rowP 71462 158305, rowP 100820 72936, rowP 187581 97880, rowP 167115 185806, rowP 78256 169872, rowP 89615 80314, rowP 179638 87069, rowP 177505 177320, rowP 87263 179814, rowP 80148 89819, rowP 169661 78101, rowP 185950 166896, rowP 98106 187713, rowP 72815 101052, rowP 158066 71353, rowP 192094 154971, rowP 110331 193239, rowP 67923 113544, rowP 145340 67108, rowP 195682 142044, rowP 123424 196160, rowP 65677 126770, rowP 132017 65542, rowP 196563 128658, rowP 136838 196353, rowP 66171 140176]⟩
def rowsW_row189 : TRow := ⟨2, [rowP 133918 196546, rowP 65783 136760, rowP 122553 66092, rowP 195620 119738, rowP 145198 195067, rowP 67750 147965, rowP 111444 68544, rowP 192688 108746, rowP 156053 191660, rowP 71626 158661, rowP 100926 72880, rowP 187898 98427, rowP 166154 186427, rowP 77293 168526, rowP 91317 78970, rowP 181397 89091, rowP 175198 179525, rowP 84580 177262, rowP 82906 86630, rowP 173378 81021, rowP 182913 171164, rowP 93269 184606, rowP 75946 95630, rowP 164085 74458, rowP 189065 161595, rowP 103096 190337, rowP 70647 105697, rowP 153797 69602, rowP 193470 151106, rowP 113767 194282, rowP 67169 116529, rowP 142825 66598, rowP 195995 140013, rowP 124959 196322, rowP 65617 127799, rowP 131498 65537, rowP 196563 128651, rowP 136335 196396, rowP 66038 139168, rowP 120158 66451, rowP 195157 117361, rowP 147553 194501, rowP 68418 150292, rowP 109147 69312, rowP 191821 106485, rowP 158274 190695, rowP 72686 160838, rowP 98797 74034, rowP 186654 96350, rowP 168175 185093, rowP 78713 170487, rowP 89419 80475, rowP 179811 87261, rowP 176958 177862, rowP 86318 178947, rowP 81297 88440, rowP 171501 79492, rowP 184359 169222, rowP 95272 185966, rowP 74674 97690, rowP 161971 73277, rowP 190153 159432, rowP 105304 191330, rowP 69751 107946]⟩
def rowsW_row190 : TRow := ⟨2, [rowP 133407 196566, rowP 65702 135739, rowP 124078 65910, rowP 195943 121760, rowP 142688 195570, rowP 67028 144979, rowP 114891 67564, rowP 193962 112638, rowP 151734 193265, rowP 69654 153937, rowP 106032 70508, rowP 190705 103890, rowP 160361 189698, rowP 73526 162431, rowP 97681 74680, rowP 186238 95693, rowP 168393 184942, rowP 78565 170289, rowP 90008 79996, rowP 180652 88214, rowP 175669 179093, rowP 84670 177351, rowP 83168 86348, rowP 174060 81604, rowP 182039 172270, rowP 91716 183475, rowP 77299 93608, rowP 166595 75999, rowP 187375 164610, rowP 99560 188535, rowP 72522 101628, rowP 158410 71510, rowP 191569 156271, rowP 108044 192429, rowP 68933 110245, rowP 149671 68230, rowP 194536 147420, rowP 116995 195078, rowP 66604 119285, rowP 140553 66225, rowP 196215 138237, rowP 126232 196429, rowP 65583 128564, rowP 131244 65536, rowP 196572 128909, rowP 135567 196453, rowP 65892 137894, rowP 121931 66176, rowP 195600 119625, rowP 144811 195151, rowP 67522 147085, rowP 112804 68133, rowP 193319 110573, rowP 153775 192549, rowP 70442 155952, rowP 104047 71367, rowP 189775 101937, rowP 162280 188700, rowP 74592 164313, rowP 95838 75812, rowP 185040 93892, rowP 170151 183681, rowP 79888 172001, rowP 88345 81379]⟩
def rowsW_row191 : TRow := ⟨2, [rowP 132895 196582, rowP 65637 134717, rowP 125607 65764, rowP 196202 123792, rowP 140161 195974, rowP 66447 141963, rowP 118386 66775, rowP 194990 116602, rowP 147314 194563, rowP 68057 149074, rowP 111323 68582, rowP 192987 109591, rowP 154266 192366, rowP 70446 155962, rowP 104503 71162, rowP 190218 102847, rowP 160931 189410, rowP 73586 162543, rowP 98013 74484, rowP 186717 96451, rowP 167227 185732, rowP 77438 168733, rowP 91932 78507, rowP 182527 90484, rowP 173074 181378, rowP 81953 174458, rowP 86335 83180, rowP 177700 85020, rowP 178403 176401, rowP 87077 179646, rowP 81292 88445, rowP 172296 80125, rowP 183145 170863, rowP 92745 184232, rowP 76865 94239, rowP 166382 75861, rowP 187243 164832, rowP 98887 188160, rowP 73109 100488, rowP 160031 72281, rowP 190645 158384, rowP 105428 191382, rowP 70071 107116, rowP 153321 69428, rowP 193310 151597, rowP 112286 193857, rowP 67787 114040, rowP 146336 67338, rowP 195205 144556, rowP 119376 195556, rowP 66287 121175, rowP 139162 66037, rowP 196306 137349, rowP 126611 196456, rowP 65589 128432, rowP 131888 65541, rowP 196600 130064, rowP 133902 196546, rowP 65701 135723, rowP 124603 65855, rowP 196082 122791, rowP 141157 195827, rowP 66622 142955, rowP 117399 66978]⟩
def rowsW_row192 : TRow := ⟨2, [rowP 132383 196594, rowP 65588 133694, rowP 127139 65654, rowP 196398 125830, rowP 137619 196280, rowP 66008 138923, rowP 121920 66178, rowP 195769 120623, rowP 142813 195547, rowP 66844 144101, rowP 116759 67117, rowP 194726 115482, rowP 147932 194402, rowP 68092 149196, rowP 111690 68467, rowP 193276 110441, rowP 152943 192850, rowP 69743 154175, rowP 106745 70218, rowP 191426 105532, rowP 157813 190903, rowP 71787 159006, rowP 101957 72358, rowP 189191 100787, rowP 162513 188573, rowP 74211 163657, rowP 97354 74874, rowP 186583 96236, rowP 167011 185874, rowP 76999 168100, rowP 92968 77751, rowP 183619 91908, rowP 171278 182824, rowP 80134 172306, rowP 88826 80969, rowP 180318 87831, rowP 175289 179443, rowP 83595 176248, rowP 84954 84508, rowP 176703 84031, rowP 179016 175752, rowP 87360 179900, rowP 81378 88346, rowP 172794 80533, rowP 182435 171774, rowP 91405 183240, rowP 78120 92457, rowP 168619 77358, rowP 185526 167536, rowP 95704 186245, rowP 75201 96815, rowP 164203 74527, rowP 188268 163065, rowP 100230 188897, rowP 72641 101393, rowP 159575 72058, rowP 190643 158388, rowP 104953 191178, rowP 70454 106161, rowP 154764 69968, rowP 192637 153536, rowP 109844 193074, rowP 68656 111089, rowP 149801 68269]⟩
def rowsW_row193 : TRow := ⟨2, [rowP 131871 196603, rowP 65555 132671, rowP 128673 65579, rowP 196529 127874, rowP 135068 196486, rowP 65711 135865, rowP 125480 65774, rowP 196295 124684, rowP 138254 196213, rowP 66023 139049, rowP 122301 66125, rowP 195906 121509, rowP 141424 195785, rowP 66490 142213, rowP 119143 66630, rowP 195362 118357, rowP 144569 195202, rowP 67110 145351, rowP 116013 67289, rowP 194665 115236, rowP 147682 194467, rowP 67883 148455, rowP 112919 68100, rowP 193817 112152, rowP 150756 193582, rowP 68806 151517, rowP 109868 69060, rowP 192819 109113, rowP 153782 192547, rowP 69878 154530, rowP 106868 70169, rowP 191674 106126, rowP 156754 191365, rowP 71095 157488, rowP 103925 71422, rowP 190385 103199, rowP 159666 190041, rowP 72456 160383, rowP 101047 72818, rowP 188954 100338, rowP 162509 188575, rowP 73956 163208, rowP 98240 74352, rowP 187386 97551, rowP 165277 186973, rowP 75592 165957, rowP 95512 76022, rowP 185683 94843, rowP 167964 185237, rowP 77360 168622, rowP 92869 77822, rowP 183851 92222, rowP 170563 183373, rowP 79256 171198, rowP 90316 79749, rowP 181892 89693, rowP 173067 181384, rowP 81275 173678, rowP 87860 81799, rowP 179813 87262, rowP 175472 179275, rowP 83414 176057, rowP 85508 83966, rowP 177617 84936]⟩
def rowsW_row194 : TRow := ⟨2, [rowP 131359 196607, rowP 65538 131647, rowP 130208 65541, rowP 196597 129921, rowP 132510 196592, rowP 65558 132798, rowP 129058 65566, rowP 196567 128770, rowP 133660 196556, rowP 65599 133948, rowP 127908 65612, rowP 196517 127621, rowP 134810 196501, rowP 65659 135097, rowP 126759 65678, rowP 196446 126472, rowP 135958 196425, rowP 65740 136245, rowP 125611 65763, rowP 196355 125325, rowP 137105 196329, rowP 65841 137391, rowP 124465 65869, rowP 196244 124179, rowP 138250 196213, rowP 65962 138536, rowP 123322 65995, rowP 196113 123036, rowP 139393 196077, rowP 66103 139678, rowP 122180 66141, rowP 195962 121895, rowP 140533 195921, rowP 66264 140817, rowP 121041 66308, rowP 195791 120757, rowP 141670 195745, rowP 66445 141954, rowP 119906 66494, rowP 195600 119622, rowP 142804 195549, rowP 66646 143087, rowP 118773 66700, rowP 195389 118491, rowP 143934 195333, rowP 66867 144216, rowP 117645 66926, rowP 195158 117363, rowP 145061 195097, rowP 67108 145342, rowP 116521 67171, rowP 194907 116240, rowP 146183 194842, rowP 67368 146463, rowP 115401 67437, rowP 194637 115122, rowP 147300 194566, rowP 67649 147579, rowP 114286 67722, rowP 194347 114008, rowP 148413 194272, rowP 67948 148690, rowP 113176 68026, rowP 194038 112899]⟩
def rowsW_row195 : TRow := ⟨2, [rowP 130847 196607, rowP 65537 130623, rowP 131744 65539, rowP 196601 131969, rowP 129950 196598, rowP 65549 129726, rowP 132641 65554, rowP 196583 132866, rowP 129053 196576, rowP 65574 128829, rowP 133538 65582, rowP 196552 133762, rowP 128157 196543, rowP 65611 127933, rowP 134434 65622, rowP 196509 134658, rowP 127261 196497, rowP 65660 127037, rowP 135330 65674, rowP 196454 135554, rowP 126365 196438, rowP 65721 126142, rowP 136225 65738, rowP 196387 136448, rowP 125471 196368, rowP 65795 125248, rowP 137119 65815, rowP 196307 137342, rowP 124578 196285, rowP 65881 124355, rowP 138012 65904, rowP 196215 138235, rowP 123686 196190, rowP 65979 123463, rowP 138903 66005, rowP 196111 139126, rowP 122795 196083, rowP 66089 122572, rowP 139793 66118, rowP 195994 140015, rowP 121906 195963, rowP 66211 121684, rowP 140681 66244, rowP 195866 140903, rowP 121018 195832, rowP 66346 120797, rowP 141568 66382, rowP 195725 141789, rowP 120133 195688, rowP 66493 119912, rowP 142452 66531, rowP 195572 142673, rowP 119249 195532, rowP 66652 119029, rowP 143335 66693, rowP 195408 143555, rowP 118368 195364, rowP 66822 118148, rowP 144215 66867, rowP 195231 144435, rowP 117489 195185, rowP 67005 117270, rowP 145093 67053, rowP 195042 145312]⟩
def rowsW_row196 : TRow := ⟨2, [rowP 130335 196603, rowP 65552 129599, rowP 133280 65573, rowP 196541 134016, rowP 127392 196504, rowP 65684 126657, rowP 136220 65738, rowP 196343 136954, rowP 124456 196273, rowP 65949 123724, rowP 139150 66035, rowP 196013 139880, rowP 121534 195910, rowP 66345 120806, rowP 142064 66464, rowP 195552 142789, rowP 118630 195416, rowP 66871 117908, rowP 144955 67023, rowP 194960 145674, rowP 115752 194792, rowP 67527 115038, rowP 147818 67711, rowP 194240 148529, rowP 112905 194039, rowP 68312 112199, rowP 150648 68528, rowP 193391 151349, rowP 110095 193160, rowP 69223 109399, rowP 153438 69470, rowP 192418 154129, rowP 107327 192155, rowP 70259 106642, rowP 156183 70537, rowP 191320 156861, rowP 104607 191026, rowP 71418 103935, rowP 158877 71726, rowP 190100 159542, rowP 101940 189777, rowP 72697 101282, rowP 161515 73036, rowP 188762 162165, rowP 99332 188409, rowP 74094 98690, rowP 164091 74462, rowP 187307 164725, rowP 96788 186925, rowP 75607 96163, rowP 166601 76002, rowP 185738 167218, rowP 94314 185328, rowP 77231 93706, rowP 169039 77654, rowP 184059 169637, rowP 91913 183622, rowP 78964 91325, rowP 171401 79414, rowP 182273 171978, rowP 89592 181810, rowP 80802 89024, rowP 173681 81278, rowP 180384 174237]⟩
def rowsW_row197 : TRow := ⟨2, [rowP 129823 196596, rowP 65583 128576, rowP 134814 65642, rowP 196417 136060, rowP 124839 196311, rowP 65963 123598, rowP 139784 66117, rowP 195848 141019, rowP 119892 195647, rowP 66721 118664, rowP 144702 66969, rowP 194903 145921, rowP 115009 194609, rowP 67852 113802, rowP 149542 68192, rowP 193588 150736, rowP 110219 193202, rowP 69350 109040, rowP 154275 69781, rowP 191909 155438, rowP 105551 191434, rowP 71206 104406, rowP 158873 71725, rowP 189878 159998, rowP 101030 189317, rowP 73409 99926, rowP 163309 74013, rowP 187506 164390, rowP 96684 186861, rowP 75947 95628, rowP 167559 76632, rowP 184806 168589, rowP 92537 184082, rowP 78805 91535, rowP 171597 79567, rowP 181794 172570, rowP 88614 180995, rowP 81966 87671, rowP 175399 82801, rowP 178489 176311, rowP 84937 177618, rowP 85412 84059, rowP 178945 86315, rowP 174908 179789, rowP 81528 173972, rowP 89123 80720, rowP 182213 90089, rowP 171072 182984, rowP 78407 170076, rowP 93077 77673, rowP 185184 94101, rowP 167005 185878, rowP 75590 165955, rowP 97252 74936, rowP 187841 98327, rowP 162729 188454, rowP 73096 161630, rowP 101622 72525, rowP 190168 102743, rowP 158269 190697, rowP 70938 157129, rowP 106164 70453, rowP 192153 107323, rowP 153652 192595]⟩
def rowsW_row198 : TRow := ⟨2, [rowP 129311 196584, rowP 65630 127553, rowP 136347 65748, rowP 196230 138099, rowP 122296 196017, rowP 66385 120555, rowP 143321 66690, rowP 195100 145046, rowP 115383 194702, rowP 67885 113679, rowP 150154 68375, rowP 193233 151831, rowP 108650 192653, rowP 70115 107004, rowP 156767 70783, rowP 190648 158377, rowP 102176 189893, rowP 73047 100606, rowP 163084 73886, rowP 187376 164608, rowP 96035 186455, rowP 76648 94560, rowP 169032 77649, rowP 183456 170453, rowP 90298 182379, rowP 80878 88934, rowP 174541 82027, rowP 178931 175843, rowP 85031 177711, rowP 85685 83795, rowP 179550 86972, rowP 173854 180717, rowP 80295 172505, rowP 91017 79201, rowP 183999 92424, rowP 168283 185018, rowP 76145 166821, rowP 96810 75205, rowP 187838 98323, rowP 162284 188698, rowP 72628 160725, rowP 102998 71853, rowP 191023 104599, rowP 155924 191712, rowP 69785 154287, rowP 109510 69184, rowP 193516 111180, rowP 149278 194028, rowP 67649 147581, rowP 116271 67229, rowP 195289 117991, rowP 142422 195617, rowP 66244 140685, rowP 123203 66010, rowP 196321 124953, rowP 135436 196462, rowP 65587 133678, rowP 130225 65541, rowP 196601 131985, rowP 128398 196553, rowP 65685 126641, rowP 137257 65828, rowP 196125 139007, rowP 121392 195889]⟩
def rowsW_row199 : TRow := ⟨2, [rowP 128800 196568, rowP 65693 126531, rowP 137876 65890, rowP 195978 140132, rowP 119767 195625, rowP 66949 117536, rowP 146822 67456, rowP 194102 149018, rowP 110951 193442, rowP 69435 108801, rowP 155465 70245, rowP 191016 157559, rowP 102522 190062, rowP 73106 100494, rowP 163640 74201, rowP 186779 165592, rowP 94641 185549, rowP 77890 92774, rowP 171189 79249, rowP 181472 172962, rowP 87459 179989, rowP 83695 85790, rowP 177968 85293, rowP 175197 179527, rowP 81115 173490, rowP 90410 79675, rowP 183847 92216, rowP 168074 185162, rowP 75731 166177, rowP 97906 74547, rowP 188711 99885, rowP 160241 189758, rowP 71409 158189, rowP 106038 70505, rowP 192469 108153, rowP 151848 193227, rowP 68233 149681, rowP 114652 67626, rowP 195048 116861, rowP 143056 195502, rowP 66264 140815, rowP 123580 65965, rowP 196399 125842, rowP 134033 196541, rowP 65539 131762, rowP 132653 65555, rowP 196494 134923, rowP 124954 196321, rowP 66073 122696, rowP 141695 66402, rowP 195334 143931, rowP 115992 194849, rowP 67855 113791, rowP 150534 68492, rowP 192939 152691, rowP 107320 192152, rowP 70851 105217, rowP 158998 71783, rowP 189356 161036, rowP 99104 188282, rowP 75003 97140, rowP 166926 76213, rowP 184654 168806, rowP 91502 183313]⟩
def rowsW_row200 : TRow := ⟨2, [rowP 128288 196548, rowP 65772 125510, rowP 139402 66067, rowP 195663 142155, rowP 117255 195134, rowP 67653 114546, rowP 150276 68412, rowP 192859 152919, rowP 106619 191875, rowP 71362 104059, rowP 160596 72563, rowP 188273 163054, rowP 96688 186863, rowP 76790 94349, rowP 170066 78399, rowP 182040 172268, rowP 87748 180245, rowP 83783 85698, rowP 178412 85752, rowP 174339 180294, rowP 80055 172209, rowP 92138 78354, rowP 185395 94412, rowP 165391 186903, rowP 73833 162989, rowP 101614 72529, rowP 190812 104127, rowP 155454 191903, rowP 69260 152849, rowP 111939 68390, rowP 194509 114619, rowP 144815 195150, rowP 66467 142081, rowP 122816 66058, rowP 196377 125584, rowP 133780 196552, rowP 65536 130996, rowP 133930 65598, rowP 196365 136708, rowP 122667 196066, rowP 66492 119914, rowP 144962 67024, rowP 194471 147670, rowP 111796 193709, rowP 69310 109153, rowP 155594 70296, rowP 190750 158153, rowP 101480 189546, rowP 73906 99023, rowP 165519 75319, rowP 185311 167856, rowP 92017 183699, rowP 80150 89817, rowP 174452 81948, rowP 178308 176499, rowP 83679 176336, rowP 87860 81799, rowP 182135 89992, rowP 169945 183833, rowP 76706 167669, rowP 96816 75201, rowP 188347 99220, rowP 160462 189648, rowP 71300 157947]⟩
def rowsW_row201 : TRow := ⟨2, [rowP 127777 196525, rowP 65867 124490, rowP 140923 66280, rowP 195286 144168, rowP 114763 194546, rowP 68497 111593, rowP 153672 69556, rowP 191373 156736, rowP 102408 190007, rowP 73652 99481, rowP 165509 75313, rowP 185028 168269, rowP 91209 183090, rowP 81123 88644, rowP 175957 83319, rowP 176507 178301, rowP 81618 174075, rowP 90609 79518, rowP 184594 93252, rowP 166152 186428, rowP 74021 163325, rowP 101727 72472, rowP 191072 104711, rowP 154382 192322, rowP 68727 151273, rowP 114030 67790, rowP 195130 117233, rowP 141672 195744, rowP 65947 138407, rowP 127019 65661, rowP 196603 130313, rowP 128535 196558, rowP 65795 125245, rowP 140172 66170, rowP 195433 143424, rowP 115499 194730, rowP 68276 112318, rowP 152958 69298, rowP 191666 156036, rowP 103092 190335, rowP 73290 100148, rowP 164861 74918, rowP 185455 167642, rowP 91813 183548, rowP 80635 89225, rowP 175401 82803, rowP 177050 177772, rowP 82119 174644, rowP 90015 79990, rowP 184153 92635, rowP 166791 186018, rowP 74399 163983, rowP 101051 72816, rowP 190763 104018, rowP 155090 192048, rowP 68965 151994, rowP 113298 67992, rowP 194965 116492, rowP 142420 195617, rowP 66037 139161, rowP 126262 65712, rowP 196590 129554, rowP 129293 196583, rowP 65732 126001]⟩
def rowsW_row202 : TRow := ⟨3, [rowP 127265 196497, rowP 65978 123472, rowP 142439 66529, rowP 194845 146168, rowP 112297 193861, rowP 69479 108682, rowP 157000 70883, rowP 189653 160452, rowP 98338 187847, rowP 76293 95096, rowP 170168 78474, rowP 181309 173156, rowP 86140 178780, rowP 86053 83445, rowP 181232 88895, rowP 170264 183597, rowP 76358 167147, rowP 98234 74356, rowP 189599 101584, rowP 157110 191212, rowP 69520 153574, rowP 112182 68317, rowP 194817 115859, rowP 142557 195593, rowP 65992 138790, rowP 127146 65653, rowP 196607 130952, rowP 127385 196504, rowP 65964 123591, rowP 142321 66508, rowP 194873 146051, rowP 112412 193895, rowP 69438 108795, rowP 156890 70836, rowP 189706 160345, rowP 98442 187907, rowP 76227 95196, rowP 170071 78403, rowP 181386 173064, rowP 86227 178862, rowP 85966 83527, rowP 181155 88803, rowP 170360 183525, rowP 76425 167247, rowP 98131 74416, rowP 189545 101477, rowP 157220 191165, rowP 69561 153686, rowP 112067 68351, rowP 194789 115742, rowP 142675 195572, rowP 66006 138909, rowP 127026 65660, rowP 196607 130832, rowP 127505 196510, rowP 65950 123710, rowP 142202 66488, rowP 194900 145935, rowP 112527 193929, rowP 69397 108907, rowP 156780 70789, rowP 189760 160238, rowP 98546 187967, rowP 76161 95297]⟩
def rowsW_row203 : TRow := ⟨2, [rowP 126754 196465, rowP 66104 122456, rowP 143948 66813, rowP 194342 148153, rowP 109859 193080, rowP 70595 105820, rowP 160252 72390, rowP 187703 164054, rowP 94430 185407, rowP 79267 90930, rowP 174538 82024, rowP 177149 177674, rowP 81534 173979, rowP 91521 78815, rowP 185819 95049, rowP 163409 188073, rowP 72063 159584, rowP 106508 70313, rowP 193316 110564, rowP 147434 194532, rowP 66671 143218, rowP 123193 66011, rowP 196510 127496, rowP 130328 196603, rowP 65731 126013, rowP 140423 66206, rowP 195180 144676, rowP 113273 194144, rowP 69308 109157, rowP 157007 70886, rowP 189418 160915, rowP 97449 187325, rowP 77155 93816, rowP 171798 79726, rowP 179623 175091, rowP 83949 176617, rowP 88729 81051, rowP 183773 92116, rowP 166471 186224, rowP 73706 162761, rowP 103230 71743, rowP 192105 107199, rowP 150872 193545, rowP 67430 146714, rowP 119656 66537, rowP 196217 123932, rowP 133904 196546, rowP 65552 129585, rowP 136871 65793, rowP 195827 141158, rowP 116741 195021, rowP 68204 112559, rowP 153685 69561, rowP 190959 157688, rowP 100568 189076, rowP 75203 96813, rowP 168936 77581, rowP 181952 172377, rowP 86504 179120, rowP 86063 83435, rowP 181569 89299, rowP 169427 184211, rowP 75521 165843, rowP 100035 73351]⟩
def rowsW_row204 : TRow := ⟨2, [rowP 126244 196429, rowP 66247 121442, rowP 145450 67132, rowP 193778 150122, rowP 107454 192204, rowP 71845 103014, rowP 163416 74073, rowP 185532 167527, rowP 90703 182699, rowP 82558 87010, rowP 178587 85936, rowP 172584 181783, rowP 77439 168735, rowP 97461 74810, rowP 189656 101697, rowP 156050 191660, rowP 68807 151519, rowP 115266 67470, rowP 195665 119995, rowP 137360 196305, rowP 65552 132537, rowP 134437 65622, rowP 196095 139249, rowP 118126 195316, rowP 67955 113428, rowP 153316 69426, rowP 190910 157797, rowP 100010 188779, rowP 75809 95843, rowP 170275 78554, rowP 180558 174037, rowP 84577 177258, rowP 88435 81301, rowP 183848 92218, rowP 165932 186567, rowP 73159 161749, rowP 104744 71056, rowP 192863 109237, rowP 148295 194304, rowP 66742 143590, rowP 123326 65995, rowP 196542 128141, rowP 129171 196580, rowP 65881 124350, rowP 142577 66553, rowP 194567 147299, rowP 110211 193199, rowP 70650 105690, rowP 160835 72684, rowP 187108 165055, rowP 93052 184452, rowP 80637 89223, rowP 176522 83857, rowP 174810 179877, rowP 79177 171096, rowP 94979 76369, rowP 188284 99107, rowP 158734 190483, rowP 69784 154283, rowP 112439 68240, rowP 195105 117118, rowP 140270 195959, rowP 65683 135465, rowP 131507 65537]⟩
def rowsW_row205 : TRow := ⟨2, [rowP 125733 196390, rowP 66405 120430, rowP 146945 67487, rowP 193152 152072, rowP 105084 191235, rowP 73225 100270, rowP 166483 75926, rowP 183149 170857, rowP 87176 179735, rowP 86145 83358, rowP 182286 90181, rowP 167654 185447, rowP 73897 163104, rowP 103803 71478, rowP 192688 108748, rowP 148302 194302, rowP 66648 143094, rowP 124337 65882, rowP 196593 129669, rowP 127132 196489, rowP 66192 121816, rowP 145581 67162, rowP 193587 150739, rowP 106377 191777, rowP 72579 101515, rowP 165295 75181, rowP 183988 169734, rowP 88227 180663, rowP 85135 84330, rowP 181400 89095, rowP 168809 184652, rowP 74595 164319, rowP 102534 72075, rowP 192197 107435, rowP 149650 193919, rowP 66920 144469, rowP 122944 66041, rowP 196548 128268, rowP 128532 196558, rowP 66009 123206, rowP 144210 66866, rowP 193993 149397, rowP 107682 192291, rowP 71960 102773, rowP 164091 74462, rowP 184803 168593, rowP 89298 181568, rowP 84145 85323, rowP 180490 88028, rowP 169947 183832, rowP 75320 165520, rowP 101279 72699, rowP 191677 106133, rowP 150991 193507, rowP 67221 145839, rowP 121554 66230, rowP 196473 126868, rowP 129934 196598, rowP 65856 124600, rowP 142834 66600, rowP 194371 148046, rowP 108997 192778, rowP 71368 104044, rowP 162873 73768]⟩
def rowsW_row206 : TRow := ⟨2, [rowP 125223 196346, rowP 66579 119421, rowP 148431 67876, rowP 192465 154001, rowP 102755 190174, rowP 74732 97593, rowP 169444 77944, rowP 180562 174032, rowP 83866 176531, rowP 90006 79997, rowP 185607 94728, rowP 162404 188633, rowP 70944 157142, rowP 110471 68857, rowP 194876 116105, rowP 140284 195957, rowP 65623 134457, rowP 133540 65582, rowP 196079 139375, rowP 117000 195079, rowP 68575 111344, rowP 156298 70585, rowP 189065 161595, rowP 95494 186110, rowP 79427 90725, rowP 175866 83234, rowP 174720 179956, rowP 78486 170184, rowP 96808 75206, rowP 189772 101930, rowP 154858 192138, rowP 68125 149313, rowP 118520 66749, rowP 196258 124310, rowP 131989 196601, rowP 65722 126137, rowP 141818 66423, rowP 194503 147545, rowP 109003 192780, rowP 71578 103585, rowP 163758 74269, rowP 184731 168697, rowP 88808 181159, rowP 84956 84507, rowP 181566 89295, rowP 168175 185093, rowP 73955 163206, rowP 104162 71315, rowP 192991 109602, rowP 146929 194660, rowP 66322 141191, rowP 126771 65677, rowP 196589 132624, rowP 123679 196189, rowP 66873 117897, rowP 149923 68305, rowP 191905 155449, rowP 101363 189487, rowP 75540 96268, rowP 170692 78868, rowP 179531 175192, rowP 82802 175400, rowP 91227 79039, rowP 186452 96030]⟩
def rowsW_row207 : TRow := ⟨2, [rowP 124713 196298, rowP 66769 118415, rowP 149907 68301, rowP 191719 155908, rowP 100468 189023, rowP 76362 94990, rowP 172291 80121, rowP 177783 177039, rowP 80789 173102, rowP 94117 76948, rowP 188525 99543, rowP 156877 191313, rowP 68611 150911, rowP 117385 66980, rowP 196188 123668, rowP 132122 196599, rowP 65751 125760, rowP 142695 66575, rowP 194136 148898, rowP 107211 192109, rowP 72636 101401, rowP 166271 75791, rowP 182676 171468, rowP 85859 178514, rowP 88240 81469, rowP 184595 93254, rowP 163518 188012, rowP 71252 157840, rowP 110233 68937, rowP 194935 116359, rowP 139518 196061, rowP 65569 133173, rowP 135335 65674, rowP 195747 141659, rowP 114259 194414, rowP 69659 108193, rowP 159801 72168, rowP 186910 165380, rowP 91508 183318, rowP 82910 86625, rowP 179981 87450, rowP 169742 183982, rowP 74659 164427, rowP 103347 71689, rowP 192864 109239, rowP 146806 194691, rowP 66226 140559, rowP 127920 65611, rowP 196529 134285, rowP 121522 195908, rowP 67467 115277, rowP 152963 69300, rowP 190428 158852, rowP 97663 187453, rowP 78198 92350, rowP 174740 82204, rowP 175472 179275, rowP 78788 170586, rowP 96816 75201, rowP 190002 102398, rowP 153892 192506, rowP 67713 147824, rowP 120545 66386, rowP 196473 126870]⟩
def rowsW_row208 : TRow := ⟨2, [rowP 124204 196247, rowP 66975 117412, rowP 151373 68759, rowP 190913 157791, rowP 98228 187784, rowP 78113 92466, rowP 175014 82450, rowP 174820 179867, rowP 77960 169466, rowP 98454 74229, rowP 191019 104590, rowP 151125 193464, rowP 66921 144476, rowP 124463 65870, rowP 196607 131332, rowP 123945 196219, rowP 67030 117157, rowP 151621 68840, rowP 190807 158029, rowP 98003 187653, rowP 78267 92256, rowP 175207 82625, rowP 174626 180041, rowP 77808 169254, rowP 98680 74100, rowP 191124 104829, rowP 150876 193543, rowP 66868 144221, rowP 124723 65844, rowP 196605 131593, rowP 123686 196190, rowP 67086 116902, rowP 151868 68923, rowP 190699 158266, rowP 97778 187521, rowP 78422 92046, rowP 175399 82801, rowP 174431 180214, rowP 77656 169042, rowP 98907 73971, rowP 191228 105068, rowP 150628 193622, rowP 66816 143965, rowP 124982 65819, rowP 196603 131853, rowP 123427 196160, rowP 67142 116648, rowP 152115 69006, rowP 190590 158503, rowP 97554 187388, rowP 78578 91837, rowP 175591 82978, rowP 174235 180386, rowP 77506 168829, rowP 99135 73844, rowP 191331 105308, rowP 150379 193699, rowP 66766 143710, rowP 125242 65795, rowP 196599 132114, rowP 123168 196129, rowP 67200 116394, rowP 152362 69090, rowP 190481 158740]⟩
def rowsW_row209 : TRow := ⟨2, [rowP 123695 196191, rowP 67196 116412, rowP 152828 69252, rowP 190049 159648, rowP 96039 186458, rowP 79980 90027, rowP 177606 84925, rowP 171687 182504, rowP 75394 165640, rowP 102990 71857, rowP 193071 109833, rowP 145196 195067, rowP 65893 137903, rowP 131620 65538, rowP 196127 138993, rowP 115878 194822, rowP 69436 108799, rowP 160140 72335, rowP 186163 166567, rowP 89601 181818, rowP 85316 84153, rowP 182842 90888, rowP 165173 187036, rowP 71624 158657, rowP 110353 68897, rowP 195183 117483, rowP 137357 196305, rowP 65545 129975, rowP 139537 66085, rowP 194693 146798, rowP 108284 192518, rowP 72580 101512, rowP 167026 76279, rowP 181469 172965, rowP 83771 176433, rowP 91322 78966, rowP 187320 97440, rowP 158158 190748, rowP 68725 151269, rowP 118020 66848, rowP 196356 125332, rowP 129427 196587, rowP 66158 122063, rowP 147330 67584, rowP 192325 154372, rowP 101024 189313, rowP 76582 94659, rowP 173385 81027, rowP 176036 178750, rowP 78635 170383, rowP 97912 74544, rowP 190972 104485, rowP 150747 193584, rowP 66741 143585, rowP 125878 65742, rowP 196571 133265, rowP 121520 195908, rowP 67722 114283, rowP 154884 70015, rowP 189060 161605, rowP 94205 185255, rowP 81382 88340, rowP 179124 86508, rowP 169943 183835]⟩
def rowsW_row210 : TRow := ⟨2, [rowP 123186 196131, rowP 67433 115416, rowP 154270 69779, rowP 189128 161476, rowP 93902 185048, rowP 81960 87678, rowP 180059 87537, rowP 168395 184941, rowP 73103 161643, rowP 107697 69846, rowP 194665 115233, rowP 139143 196109, rowP 65536 131259, rowP 138770 65989, rowP 194755 146545, rowP 108049 192430, rowP 72928 100833, rowP 168086 76989, rowP 180308 174324, rowP 82209 174746, rowP 93593 77309, rowP 188952 100334, rowP 154621 192230, rowP 67524 147092, rowP 122813 66058, rowP 196606 130696, rowP 123560 196176, rowP 67344 115781, rowP 153918 69647, rowP 189301 161143, rowP 94212 185260, rowP 81712 87960, rowP 179808 87257, rowP 168704 184726, rowP 73279 161975, rowP 107346 69981, rowP 194573 114869, rowP 139516 196061, rowP 65538 131635, rowP 138397 65946, rowP 194842 146179, rowP 108401 192561, rowP 72756 101167, rowP 167775 76778, rowP 180555 174041, rowP 82461 175025, rowP 93286 77525, rowP 188775 100003, rowP 154972 192094, rowP 67617 147456, rowP 122441 66106, rowP 196603 130320, rowP 123933 196218, rowP 67258 116147, rowP 153566 69517, rowP 189472 160809, rowP 94524 185470, rowP 81465 88244, rowP 179556 86978, rowP 169011 184509, rowP 73457 162306, rowP 106996 70118, rowP 194479 114505, rowP 139889 196012]⟩
def rowsW_row211 : TRow := ⟨2, [rowP 122678 196068, rowP 67685 114423, rowP 155700 70339, rowP 188149 163276, rowP 91823 183555, rowP 84047 85424, rowP 182365 90280, rowP 164958 187167, rowP 71098 157495, rowP 112547 68208, rowP 195790 120750, rowP 133019 196579, rowP 65854 124614, rowP 145828 67218, rowP 192509 153884, rowP 100578 189081, rowP 77445 93400, rowP 175301 82711, rowP 173369 181130, rowP 76008 166610, rowP 102877 71910, rowP 193356 110686, rowP 143312 195454, rowP 65651 134966, rowP 135588 65691, rowP 195335 143924, rowP 110095 193160, rowP 72181 102316, rowP 167132 76349, rowP 180725 173844, rowP 82292 174839, rowP 93912 77089, rowP 189369 101131, rowP 153299 192723, rowP 67081 145220, rowP 125235 65796, rowP 196557 133643, rowP 120135 195689, rowP 68387 111950, rowP 158064 71352, rowP 186842 165490, rowP 89794 181975, rowP 85874 83615, rowP 183926 92324, rowP 162731 188453, rowP 70108 155122, rowP 115027 67530, rowP 196145 123297, rowP 130448 196605, rowP 66158 122060, rowP 148322 67847, rowP 191567 156277, rowP 98326 187840, rowP 78964 91325, rowP 177164 84483, rowP 171373 182751, rowP 74656 164423, rowP 105220 70850, rowP 194108 113146, rowP 140777 195885, rowP 65549 132396, rowP 138149 65919, rowP 194781 146435, rowP 107675 192289]⟩
def rowsW_row212 : TRow := ⟨2, [rowP 122171 196000, rowP 67953 113435, rowP 157117 70933, rowP 187115 165043, rowP 89803 181982, rowP 86237 83271, rowP 184518 93145, rowP 161388 189174, rowP 69390 153216, rowP 117509 66954, rowP 196437 126343, rowP 126879 196473, rowP 66845 118035, rowP 152710 69211, rowP 189420 160911, rowP 93584 184827, rowP 82906 86630, rowP 181642 89388, rowP 165501 186835, rowP 71149 157609, rowP 112919 68100, rowP 195925 121639, rowP 131608 196605, rowP 66072 122703, rowP 148190 67811, rowP 191421 156624, rowP 97560 187391, rowP 79825 90221, rowP 178503 85848, rowP 169435 184206, rowP 73219 161863, rowP 108423 69574, rowP 195076 116985, rowP 136335 196396, rowP 65638 127414, rowP 143582 66741, rowP 193107 152203, rowP 101711 189663, rowP 77011 94025, rowP 175117 82543, rowP 173168 181299, rowP 75592 165957, rowP 104045 71368, rowP 193893 112404, rowP 141034 195846, rowP 65544 132145, rowP 138908 66006, rowP 194470 147672, rowP 106015 191628, rowP 74479 98022, rowP 171501 79492, rowP 176682 178131, rowP 78253 169868, rowP 99808 73473, rowP 192382 107920, rowP 145682 194958, rowP 65793 136870, rowP 134193 65610, rowP 195503 143054, rowP 110449 193278, rowP 72242 102192, rowP 167674 76709, rowP 179959 174718, rowP 81190 173578]⟩
def rowsW_row213 : TRow := ⟨2, [rowP 121664 195929, rowP 68236 112451, rowP 158519 71560, rowP 186026 166778, rowP 87846 180332, rowP 88527 81223, rowP 186511 96123, rowP 157700 190954, rowP 67987 148828, rowP 122555 66091, rowP 196601 131971, rowP 120775 195794, rowP 68498 111590, rowP 159333 71943, rowP 185531 167529, rowP 87174 179734, rowP 89215 80644, rowP 186986 96887, rowP 156875 191314, rowP 67749 147960, rowP 123448 65980, rowP 196583 132870, rowP 119887 195646, rowP 68771 110733, rowP 160142 72336, rowP 185026 168273, rowP 86511 179127, rowP 89911 80074, rowP 187450 97658, rowP 156046 191662, rowP 67523 147090, rowP 124342 65882, rowP 196552 133769, rowP 119002 195487, rowP 69056 109880, rowP 160946 72740, rowP 184510 169010, rowP 85855 178511, rowP 90615 79514, rowP 187903 98435, rowP 155212 191999, rowP 67309 146216, rowP 125237 65796, rowP 196509 134668, rowP 118119 195315, rowP 69353 109031, rowP 161743 73156, rowP 183984 169739, rowP 85208 177885, rowP 91326 78963, rowP 188345 99218, rowP 154374 192325, rowP 67107 145339, rowP 126133 65722, rowP 196453 135565, rowP 117239 195131, rowP 69661 108186, rowP 162535 73582, rowP 183449 170462, rowP 84570 177252, rowP 92045 78423, rowP 188777 100007, rowP 153531 192639, rowP 66918 144460]⟩
def rowsW_row214 : TRow := ⟨2, [rowP 121157 195853, rowP 68535 111472, rowP 159906 72220, rowP 184884 168477, rowP 85956 178606, rowP 90909 79284, rowP 188339 99206, rowP 153908 192500, rowP 66895 144352, rowP 127652 65625, rowP 196282 137592, rowP 114761 194545, rowP 70796 105347, rowP 165619 75381, rowP 180895 173646, rowP 81450 173881, rowP 96261 75545, rowP 191225 105062, rowP 147682 194467, rowP 65892 137901, rowP 134181 65609, rowP 195310 144048, rowP 108526 192608, rowP 73654 99477, rowP 170988 79095, rowP 176412 178392, rowP 77437 168731, rowP 101959 72357, rowP 193515 111176, rowP 141292 195806, rowP 65536 131382, rowP 140679 66244, rowP 193700 150375, rowP 102516 190059, rowP 77083 93921, rowP 175962 83324, rowP 171478 182668, rowP 73956 163208, rowP 107945 69752, rowP 195184 117488, rowP 134800 196501, rowP 65831 124859, rowP 147082 67521, rowP 191469 156511, rowP 96788 186925, rowP 81047 88733, rowP 180490 88028, rowP 166144 186433, rowP 71042 157366, rowP 114161 67755, rowP 196218 123934, rowP 128272 196548, rowP 66772 118399, rowP 153325 69429, rowP 188638 162394, rowP 91401 183237, rowP 85508 83966, rowP 184528 93158, rowP 160462 189648, rowP 68723 151262, rowP 120545 66386, rowP 196605 130451, rowP 121771 195944, rowP 68352 112064]⟩
def rowsW_row215 : TRow := ⟨2, [rowP 120652 195774, rowP 68849 110497, rowP 161278 72912, rowP 183689 170140, rowP 84134 176808, rowP 93380 77459, rowP 189995 102383, rowP 150026 193807, rowP 66121 139810, rowP 132771 65558, rowP 195482 143165, rowP 108891 192740, rowP 73714 99368, rowP 171491 79485, rowP 175576 179179, rowP 76500 167361, rowP 103921 71424, rowP 194277 113750, rowP 138124 196227, rowP 65624 127675, rowP 144831 66996, rowP 192144 154844, rowP 97892 187587, rowP 80550 89328, rowP 180317 87830, rowP 165934 186566, rowP 70740 156667, rowP 115394 67438, rowP 196388 125711, rowP 125979 196409, rowP 67374 115655, rowP 156419 70636, rowP 186708 165706, rowP 88032 180494, rowP 89121 80722, rowP 187451 97660, rowP 155094 192046, rowP 67053 145094, rowP 127406 65638, rowP 196255 137856, rowP 114009 194347, rowP 71313 104166, rowP 167136 76351, rowP 179362 175378, rowP 79651 171703, rowP 99133 73845, rowP 192648 108638, rowP 143430 195432, rowP 65565 133039, rowP 139544 66085, rowP 193884 149768, rowP 102626 190112, rowP 77305 93600, rowP 176615 83946, rowP 170356 183528, rowP 73036 161516, rowP 110242 68934, rowP 195731 120386, rowP 131341 196607, rowP 66327 120917, rowP 151391 68765, rowP 189355 161039, rowP 92219 183849, rowP 85143 84322]⟩
def rowsW_row216 : TRow := ⟨3, [rowP 120146 195690, rowP 69178 109527, rowP 162632 73636, rowP 182442 171765, rowP 82383 174940, rowP 95933 75752, rowP 191475 105647, rowP 146071 194868, rowP 65667 135226, rowP 137878 65890, rowP 194206 148649, rowP 103215 190393, rowP 77224 93716, rowP 176881 84205, rowP 169646 184053, rowP 72401 160274, rowP 112058 68354, rowP 196081 122780, rowP 128410 196553, rowP 66950 117531, rowP 155112 70104, rowP 187178 164939, rowP 88325 180748, rowP 89217 80642, rowP 187773 98209, rowP 154022 192458, rowP 66719 143468, rowP 129577 65553, rowP 195923 140520, rowP 110944 193440, rowP 72931 100829, rowP 170583 78786, rowP 176039 178746, rowP 76568 167462, rowP 104276 71264, rowP 194509 114621, rowP 136717 196364, rowP 65752 125753, rowP 147204 67552, rowP 191013 157568, rowP 94954 185757, rowP 83172 86343, rowP 183159 91299, rowP 161604 189060, rowP 68804 151510, rowP 121299 66268, rowP 196597 132239, rowP 118997 195486, rowP 69571 108428, rowP 163650 74207, rowP 181710 172674, rowP 81610 174066, rowP 96924 75135, rowP 191918 106727, rowP 144932 195125, rowP 65604 134060, rowP 139038 66022, rowP 193883 149771, rowP 102163 189887, rowP 77898 92763, rowP 177708 85028, rowP 168696 184731, rowP 71891 159224, rowP 113178 68025]⟩
def tableRot : Iz × Iz := rot z0c z0s z0c z0s
def tableSeed0 : Iz × Iz := zpow z0c z0s 13
def rowsBlock0 : List TRow := [rowsW_row0, rowsW_row1, rowsW_row2, rowsW_row3, rowsW_row4, rowsW_row5, rowsW_row6, rowsW_row7, rowsW_row8, rowsW_row9, rowsW_row10, rowsW_row11, rowsW_row12, rowsW_row13, rowsW_row14, rowsW_row15]
def tableSeed1 : Iz × Iz := (⟨18162483739807329763, 18162483739809927443⟩, ⟨3225918678775994053, 3225918678791161906⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep0 : advanceRows tableRot.1 tableRot.2 rowsBlock0.length tableSeed0.1 tableSeed0.2 = tableSeed1 := by rfl
def rowsBlock1 : List TRow := [rowsW_row16, rowsW_row17, rowsW_row18, rowsW_row19, rowsW_row20, rowsW_row21, rowsW_row22, rowsW_row23, rowsW_row24, rowsW_row25, rowsW_row26, rowsW_row27, rowsW_row28, rowsW_row29, rowsW_row30, rowsW_row31]
def tableSeed2 : Iz × Iz := (⟨17618583446526447864, 17618583446534117708⟩, ⟨5465151805617381615, 5465151805643581089⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep1 : advanceRows tableRot.1 tableRot.2 rowsBlock1.length tableSeed1.1 tableSeed1.2 = tableSeed2 := by rfl
def rowsBlock2 : List TRow := [rowsW_row32, rowsW_row33, rowsW_row34, rowsW_row35, rowsW_row36, rowsW_row37, rowsW_row38, rowsW_row39, rowsW_row40, rowsW_row41, rowsW_row42, rowsW_row43, rowsW_row44, rowsW_row45, rowsW_row46, rowsW_row47]
def tableSeed3 : Iz × Iz := (⟨16799751051249966067, 16799751051265385645⟩, ⟨7619103066399372050, 7619103066437001800⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep2 : advanceRows tableRot.1 tableRot.2 rowsBlock2.length tableSeed2.1 tableSeed2.2 = tableSeed3 := by rfl
def rowsBlock3 : List TRow := [rowsW_row48, rowsW_row49, rowsW_row50, rowsW_row51, rowsW_row52, rowsW_row53, rowsW_row54, rowsW_row55, rowsW_row56, rowsW_row57, rowsW_row58, rowsW_row59, rowsW_row60, rowsW_row61, rowsW_row62, rowsW_row63]
def tableSeed4 : Iz × Iz := (⟨15718764159640480575, 15718764159666326755⟩, ⟨9654160772105063259, 9654160772154699339⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep3 : advanceRows tableRot.1 tableRot.2 rowsBlock3.length tableSeed3.1 tableSeed3.2 = tableSeed4 := by rfl
def rowsBlock4 : List TRow := [rowsW_row64, rowsW_row65, rowsW_row66, rowsW_row67, rowsW_row68, rowsW_row69, rowsW_row70, rowsW_row71, rowsW_row72, rowsW_row73, rowsW_row74, rowsW_row75, rowsW_row76, rowsW_row77, rowsW_row78, rowsW_row79]
def tableSeed5 : Iz × Iz := (⟨14392491210595984485, 14392491210634937042⟩, ⟨11538568527879524032, 11538568527941928396⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep4 : advanceRows tableRot.1 tableRot.2 rowsBlock4.length tableSeed4.1 tableSeed4.2 = tableSeed5 := by rfl
def rowsBlock5 : List TRow := [rowsW_row80, rowsW_row81, rowsW_row82, rowsW_row83, rowsW_row84, rowsW_row85, rowsW_row86, rowsW_row87, rowsW_row88, rowsW_row89, rowsW_row90, rowsW_row91, rowsW_row92, rowsW_row93, rowsW_row94, rowsW_row95]
def tableSeed6 : Iz × Iz := (⟨12841628249902659818, 12841628249957407470⟩, ⟨13242920780950299221, 13242920781026431109⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep5 : advanceRows tableRot.1 tableRot.2 rowsBlock5.length tableSeed5.1 tableSeed5.2 = tableSeed6 := by rfl
def rowsBlock6 : List TRow := [rowsW_row96, rowsW_row97, rowsW_row98, rowsW_row99, rowsW_row100, rowsW_row101, rowsW_row102, rowsW_row103, rowsW_row104, rowsW_row105, rowsW_row106, rowsW_row107, rowsW_row108, rowsW_row109, rowsW_row110, rowsW_row111]
def tableSeed7 : Iz × Iz := (⟨11090375975362355464, 11090375975435605033⟩, ⟨14740621684443477298, 14740621684534507722⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep6 : advanceRows tableRot.1 tableRot.2 rowsBlock6.length tableSeed6.1 tableSeed6.2 = tableSeed7 := by rfl
def rowsBlock7 : List TRow := [rowsW_row112, rowsW_row113, rowsW_row114, rowsW_row115, rowsW_row116, rowsW_row117, rowsW_row118, rowsW_row119, rowsW_row120, rowsW_row121, rowsW_row122, rowsW_row123, rowsW_row124, rowsW_row125, rowsW_row126, rowsW_row127]
def tableSeed8 : Iz × Iz := (⟨9166062092997521683, 9166062093092011004⟩, ⟨16008300116678941598, 16008300116786271108⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep7 : advanceRows tableRot.1 tableRot.2 rowsBlock7.length tableSeed7.1 tableSeed7.2 = tableSeed8 := by rfl
def rowsBlock8 : List TRow := [rowsW_row128, rowsW_row129, rowsW_row130, rowsW_row131, rowsW_row132, rowsW_row133, rowsW_row134, rowsW_row135, rowsW_row136, rowsW_row137, rowsW_row138, rowsW_row139, rowsW_row140, rowsW_row141, rowsW_row142, rowsW_row143]
def tableSeed9 : Iz × Iz := (⟨7098714877338716863, 7098714877457232094⟩, ⟨17026174379707509540, 17026174379832789549⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep8 : advanceRows tableRot.1 tableRot.2 rowsBlock8.length tableSeed8.1 tableSeed8.2 = tableSeed9 := by rfl
def rowsBlock9 : List TRow := [rowsW_row144, rowsW_row145, rowsW_row146, rowsW_row147, rowsW_row148, rowsW_row149, rowsW_row150, rowsW_row151, rowsW_row152, rowsW_row153, rowsW_row154, rowsW_row155, rowsW_row156, rowsW_row157, rowsW_row158, rowsW_row159]
def tableSeed10 : Iz × Iz := (⟨4920594590243773464, 4920594590389171462⟩, ⟨17778360886091264358, 17778360886236422389⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep9 : advanceRows tableRot.1 tableRot.2 rowsBlock9.length tableSeed9.1 tableSeed9.2 = tableSeed10 := by rfl
def rowsBlock10 : List TRow := [rowsW_row160, rowsW_row161, rowsW_row162, rowsW_row163, rowsW_row164, rowsW_row165, rowsW_row166, rowsW_row167, rowsW_row168, rowsW_row169, rowsW_row170, rowsW_row171, rowsW_row172, rowsW_row173, rowsW_row174, rowsW_row175]
def tableSeed11 : Iz × Iz := (⟨2665690070301228947, 2665690070476465385⟩, ⟨18253122016973115192, 18253122017140384396⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep10 : advanceRows tableRot.1 tableRot.2 rowsBlock10.length tableSeed10.1 tableSeed10.2 = tableSeed11 := by rfl
def rowsBlock11 : List TRow := [rowsW_row176, rowsW_row177, rowsW_row178, rowsW_row179, rowsW_row180, rowsW_row181, rowsW_row182, rowsW_row183, rowsW_row184, rowsW_row185, rowsW_row186, rowsW_row187, rowsW_row188, rowsW_row189, rowsW_row190, rowsW_row191]
def tableSeed12 : Iz × Iz := (⟨369188348372011082, 369188348580174977⟩, ⟨18443049283693308261, 18443049283885261679⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep11 : advanceRows tableRot.1 tableRot.2 rowsBlock11.length tableSeed11.1 tableSeed11.2 = tableSeed12 := by rfl
def rowsBlock12 : List TRow := [rowsW_row192, rowsW_row193, rowsW_row194, rowsW_row195, rowsW_row196, rowsW_row197, rowsW_row198, rowsW_row199, rowsW_row200, rowsW_row201, rowsW_row202, rowsW_row203, rowsW_row204, rowsW_row205, rowsW_row206, rowsW_row207]
def tableSeed13 : Iz × Iz := (⟨-1933074434258557116, -1933074434014171897⟩, ⟨18345178934776684710, 18345178934997152203⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep12 : advanceRows tableRot.1 tableRot.2 rowsBlock12.length tableSeed12.1 tableSeed12.2 = tableSeed13 := by rfl
def rowsBlock13 : List TRow := [rowsW_row208, rowsW_row209, rowsW_row210, rowsW_row211, rowsW_row212, rowsW_row213, rowsW_row214, rowsW_row215, rowsW_row216]
def rowsTail13 : List TRow := rowsBlock13
def rowsTail12 : List TRow := rowsBlock12 ++ rowsTail13
def rowsTail11 : List TRow := rowsBlock11 ++ rowsTail12
def rowsTail10 : List TRow := rowsBlock10 ++ rowsTail11
def rowsTail9 : List TRow := rowsBlock9 ++ rowsTail10
def rowsTail8 : List TRow := rowsBlock8 ++ rowsTail9
def rowsTail7 : List TRow := rowsBlock7 ++ rowsTail8
def rowsTail6 : List TRow := rowsBlock6 ++ rowsTail7
def rowsTail5 : List TRow := rowsBlock5 ++ rowsTail6
def rowsTail4 : List TRow := rowsBlock4 ++ rowsTail5
def rowsTail3 : List TRow := rowsBlock3 ++ rowsTail4
def rowsTail2 : List TRow := rowsBlock2 ++ rowsTail3
def rowsTail1 : List TRow := rowsBlock1 ++ rowsTail2
def rowsTail0 : List TRow := rowsBlock0 ++ rowsTail1
def rowsW : List TRow := rowsTail0
set_option maxRecDepth 100000 in
theorem rowsBlockOK0 : rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 rowsBlock0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK1 : rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsBlock1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK2 : rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsBlock2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK3 : rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsBlock3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK4 : rowsOK 64 tableRot.1 tableRot.2 tableSeed4.1 tableSeed4.2 rowsBlock4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK5 : rowsOK 64 tableRot.1 tableRot.2 tableSeed5.1 tableSeed5.2 rowsBlock5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK6 : rowsOK 64 tableRot.1 tableRot.2 tableSeed6.1 tableSeed6.2 rowsBlock6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK7 : rowsOK 64 tableRot.1 tableRot.2 tableSeed7.1 tableSeed7.2 rowsBlock7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK8 : rowsOK 64 tableRot.1 tableRot.2 tableSeed8.1 tableSeed8.2 rowsBlock8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK9 : rowsOK 64 tableRot.1 tableRot.2 tableSeed9.1 tableSeed9.2 rowsBlock9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK10 : rowsOK 64 tableRot.1 tableRot.2 tableSeed10.1 tableSeed10.2 rowsBlock10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK11 : rowsOK 64 tableRot.1 tableRot.2 tableSeed11.1 tableSeed11.2 rowsBlock11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK12 : rowsOK 64 tableRot.1 tableRot.2 tableSeed12.1 tableSeed12.2 rowsBlock12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK13 : rowsOK 64 tableRot.1 tableRot.2 tableSeed13.1 tableSeed13.2 rowsBlock13 = true := by decide +kernel
theorem rowsTailOK13 : rowsOK 64 tableRot.1 tableRot.2 tableSeed13.1 tableSeed13.2 rowsTail13 = true := rowsBlockOK13
theorem rowsTailOK12 : rowsOK 64 tableRot.1 tableRot.2 tableSeed12.1 tableSeed12.2 rowsTail12 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed12.1 tableSeed12.2 (rowsBlock12 ++ rowsTail13) = true
  rw [rowsOK_append, tableSeedStep12]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed12.1 tableSeed12.2 rowsBlock12 && rowsOK 64 tableRot.1 tableRot.2 tableSeed13.1 tableSeed13.2 rowsTail13) = true
  rw [rowsBlockOK12, rowsTailOK13] <;> rfl
theorem rowsTailOK11 : rowsOK 64 tableRot.1 tableRot.2 tableSeed11.1 tableSeed11.2 rowsTail11 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed11.1 tableSeed11.2 (rowsBlock11 ++ rowsTail12) = true
  rw [rowsOK_append, tableSeedStep11]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed11.1 tableSeed11.2 rowsBlock11 && rowsOK 64 tableRot.1 tableRot.2 tableSeed12.1 tableSeed12.2 rowsTail12) = true
  rw [rowsBlockOK11, rowsTailOK12] <;> rfl
theorem rowsTailOK10 : rowsOK 64 tableRot.1 tableRot.2 tableSeed10.1 tableSeed10.2 rowsTail10 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed10.1 tableSeed10.2 (rowsBlock10 ++ rowsTail11) = true
  rw [rowsOK_append, tableSeedStep10]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed10.1 tableSeed10.2 rowsBlock10 && rowsOK 64 tableRot.1 tableRot.2 tableSeed11.1 tableSeed11.2 rowsTail11) = true
  rw [rowsBlockOK10, rowsTailOK11] <;> rfl
theorem rowsTailOK9 : rowsOK 64 tableRot.1 tableRot.2 tableSeed9.1 tableSeed9.2 rowsTail9 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed9.1 tableSeed9.2 (rowsBlock9 ++ rowsTail10) = true
  rw [rowsOK_append, tableSeedStep9]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed9.1 tableSeed9.2 rowsBlock9 && rowsOK 64 tableRot.1 tableRot.2 tableSeed10.1 tableSeed10.2 rowsTail10) = true
  rw [rowsBlockOK9, rowsTailOK10] <;> rfl
theorem rowsTailOK8 : rowsOK 64 tableRot.1 tableRot.2 tableSeed8.1 tableSeed8.2 rowsTail8 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed8.1 tableSeed8.2 (rowsBlock8 ++ rowsTail9) = true
  rw [rowsOK_append, tableSeedStep8]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed8.1 tableSeed8.2 rowsBlock8 && rowsOK 64 tableRot.1 tableRot.2 tableSeed9.1 tableSeed9.2 rowsTail9) = true
  rw [rowsBlockOK8, rowsTailOK9] <;> rfl
theorem rowsTailOK7 : rowsOK 64 tableRot.1 tableRot.2 tableSeed7.1 tableSeed7.2 rowsTail7 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed7.1 tableSeed7.2 (rowsBlock7 ++ rowsTail8) = true
  rw [rowsOK_append, tableSeedStep7]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed7.1 tableSeed7.2 rowsBlock7 && rowsOK 64 tableRot.1 tableRot.2 tableSeed8.1 tableSeed8.2 rowsTail8) = true
  rw [rowsBlockOK7, rowsTailOK8] <;> rfl
theorem rowsTailOK6 : rowsOK 64 tableRot.1 tableRot.2 tableSeed6.1 tableSeed6.2 rowsTail6 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed6.1 tableSeed6.2 (rowsBlock6 ++ rowsTail7) = true
  rw [rowsOK_append, tableSeedStep6]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed6.1 tableSeed6.2 rowsBlock6 && rowsOK 64 tableRot.1 tableRot.2 tableSeed7.1 tableSeed7.2 rowsTail7) = true
  rw [rowsBlockOK6, rowsTailOK7] <;> rfl
theorem rowsTailOK5 : rowsOK 64 tableRot.1 tableRot.2 tableSeed5.1 tableSeed5.2 rowsTail5 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed5.1 tableSeed5.2 (rowsBlock5 ++ rowsTail6) = true
  rw [rowsOK_append, tableSeedStep5]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed5.1 tableSeed5.2 rowsBlock5 && rowsOK 64 tableRot.1 tableRot.2 tableSeed6.1 tableSeed6.2 rowsTail6) = true
  rw [rowsBlockOK5, rowsTailOK6] <;> rfl
theorem rowsTailOK4 : rowsOK 64 tableRot.1 tableRot.2 tableSeed4.1 tableSeed4.2 rowsTail4 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed4.1 tableSeed4.2 (rowsBlock4 ++ rowsTail5) = true
  rw [rowsOK_append, tableSeedStep4]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed4.1 tableSeed4.2 rowsBlock4 && rowsOK 64 tableRot.1 tableRot.2 tableSeed5.1 tableSeed5.2 rowsTail5) = true
  rw [rowsBlockOK4, rowsTailOK5] <;> rfl
theorem rowsTailOK3 : rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsTail3 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 (rowsBlock3 ++ rowsTail4) = true
  rw [rowsOK_append, tableSeedStep3]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsBlock3 && rowsOK 64 tableRot.1 tableRot.2 tableSeed4.1 tableSeed4.2 rowsTail4) = true
  rw [rowsBlockOK3, rowsTailOK4] <;> rfl
theorem rowsTailOK2 : rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsTail2 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 (rowsBlock2 ++ rowsTail3) = true
  rw [rowsOK_append, tableSeedStep2]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsBlock2 && rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsTail3) = true
  rw [rowsBlockOK2, rowsTailOK3] <;> rfl
theorem rowsTailOK1 : rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsTail1 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 (rowsBlock1 ++ rowsTail2) = true
  rw [rowsOK_append, tableSeedStep1]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsBlock1 && rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsTail2) = true
  rw [rowsBlockOK1, rowsTailOK2] <;> rfl
theorem rowsTailOK0 : rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 rowsTail0 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 (rowsBlock0 ++ rowsTail1) = true
  rw [rowsOK_append, tableSeedStep0]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 rowsBlock0 && rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsTail1) = true
  rw [rowsBlockOK0, rowsTailOK1] <;> rfl
theorem rows_ok : rowsOK 64 (rot z0c z0s z0c z0s).1 (rot z0c z0s z0c z0s).2 (zpow z0c z0s 13).1 (zpow z0c z0s 13).2 rowsW = true := rowsTailOK0
-- cell [115/512, 239/1024] (0.2246, 0.2334), G = 217
def cw0 : Cell := ⟨⟨4143311657180856320, 4305441243766194176⟩, [-164261207041804075008, -156513857118713937920, -146053688007423164416, -133386208343310204928, -119132860587883626496, -103951880456864006144, -88466319165697818624, -73211553829950062592, -58606883357002301440, -44949088422420545536, -32421975082584244224, -21114997247474401280, -11045093525141061632, -2177722952223555584, 5555094849744535552, 12240542016520323072, 17974501505502281728, 22854282420591525888, 26973907730116378624, 30421314672963616768, 33276910845324951552, 35569384022889988096, 37365212215325491200, 38768933726705418240, 39829687054210433024, 40590348321811333120, 41088227144352399360, 41355734849735884800, 41421003527673610240, 41308445957133697024, 41039253720289771520, 40631835140682678272, 40102197082122616832, 39464275802194968576, 38730222438075858944, 37910648624781459456, 37014837410488385536, 36050924170385555456, 35026051710231511040, 33946503241704407040, 32817816430717173760, 31644881280881917952, 30432024222528176128, 29183080433588371456, 27901456119741022208, 26590182223779987456, 25251960813636288512, 23889205210491387904, 22504074758601048064, 21098505002837606400, 19674233925162500096, 18232824793973915648, 16775686098073419776, 15304088967342718976, 13819182423328423936, 12322006753040400384, 10813505256936177664, 9294534586202587136, 7765873853958455296, 6228232679063552000, 4682258299176878080, 3128541870863417344, 1567624058502119424, 0], 217⟩
-- cell [239/1024, 497/2048] (0.2334, 0.2427), G = 201
def cw1 : Cell := ⟨⟨4305441243766194176, 4476578029606273024⟩, [-156168073097575923712, -148885992050772672512, -139188629298861834240, -127506821533923278848, -114370250919147208704, -100344564232404074496, -85972866938485866496, -71731286436291280896, -58002849926769278976, -45068877835225006080, -33113888445201121280, -22238899967105171456, -12478462879884902400, -3817976362497474560, 3790801708233261056, 10417015271309967360, 16140930899751469056, 21046863406377730048, 25218351124154679296, 28735082274363539456, 31671114668263342080, 34085365579394318336, 35969987468368805888, 37462541873545478144, 38610419662152794112, 39455311540293468160, 40033762760446705664, 40377731322542555136, 40515122365031514112, 40470283658487398400, 40264455155499401216, 39916170664735670272, 39441612825073549312, 38854924318938234880, 38168479147488182272, 37393118114574499840, 36538352648752988160, 35612540877425082368, 34623039548733521920, 33576335034889011200, 32478156281994018816, 31333572217726304256, 30147075800977899520, 28922656602090110976, 27663863540008091648, 26373859172593696768, 25055466736330997760, 23711210958884962304, 22343353519450357760, 20953923904630423552, 19544746298827603968, 18117463055428222976, 16673555216030760960, 15214360477651959808, 13741088950592733184, 12254837000813674496, 10756599429178851328, 9247280204443811840, 7727701936727654400, 6198614252376293376, 4660701209131220992, 3114587871636357120, 1560846151219937280, 0], 201⟩
-- cell [497/2048, 1033/4096] (0.2427, 0.2522), G = 180
def cw2 : Cell := ⟨⟨4476578029606273024, 4652218415073722368⟩, [-147998350538519347200, -141158944949488582656, -132177217935000993792, -121419521253276909568, -109335802686680858624, -96409947228591882240, -83112612966862684160, -69864077301771141120, -57010824068787601408, -44815884458915790848, -33460367786214686720, -23052496426931060736, -13640526548861714432, -5226687899260420096, 2219755763743588352, 8751343353438666752, 14433510230815932416, 19337881360056451072, 23537485911295000576, 27103532584698642432, 30103384959158845440, 32599418328024350720, 34587045321322266624, 36159933639749009408, 37388256741784813568, 38312214670867431424, 38967323239741652992, 39384860471148412928, 39592313057805598720, 39613803477282586624, 39470486894595276800, 39180912660181942272, 38761348881296916480, 38226070821238996992, 37587615207634501632, 36857003225129156608, 36043935251390529536, 35156960421324259328, 34203623976546074624, 33190595144509816832, 32123778039086579712, 31008407810328231936, 29849134012890611712, 28650092919936516096, 27414970287395962880, 26147055874159411200, 24849290847062065152, 23524309044492763136, 22174472937262809088, 20801905008264085504, 19408515171227795456, 17996024761861275648, 16565987559762558976, 15119808235374116864, 13658758561185923072, 12183991679268683776, 10696554676872019968, 9197399687221477376, 7687393703007092736, 6167327264692240384, 4637922163914964992, 3099838283591450624, 1553679680210468864, 0], 180⟩
def grp0 : List Cell := [cw0, cw1, cw2]
set_option maxRecDepth 100000 in
theorem grp0_mid : groupMid grp0 rowsW = true := by decide +kernel

theorem grp0_ok : groupT grp0 rowsW = true := by
  rw [← groupMid_eq]
  exact grp0_mid
theorem grp0_sound : ∀ cl ∈ grp0, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ →
    WDG234LC.LemmaCcos m a ξ :=
  groupT_sound z0c z0s base_cos base_sin rowsW rows_ok grp0 grp0_ok (by
    intro cl hcl
    simp only [grp0, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;> (simp only [cw0, cw1, cw2, vz, D]; norm_num))
def allW : List Cell := grp0
set_option maxRecDepth 100000 in
theorem cover_ok : coverOK 4143311657180856320 4652218415073722368 allW = true := by decide +kernel
theorem allW_sound : ∀ cl ∈ allW, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ →
    WDG234LC.LemmaCcos m a ξ := by
  intro cl hcl
  simp only [allW, List.mem_append] at hcl
  exact grp0_sound cl hcl

/-- *** LEMMA C on the a-range [115/512, 1033/4096], every m ≥ 30, ξ ≥ 157/50 (quadrature certificate, kernel-checked) -/
theorem winPart_proof : WinPart (115 / 512 : ℝ) (1033 / 4096 : ℝ) := by
  intro m hm a ha1 ha2 ξ hξ
  have h1 : vz 4143311657180856320 ≤ a := by simp only [vz, D]; norm_num; linarith
  have h2 : a ≤ vz 4652218415073722368 := by simp only [vz, D]; norm_num; linarith
  obtain ⟨cl, hcl, hmem⟩ := coverOK_sound allW 4143311657180856320 4652218415073722368 cover_ok a h1 h2
  exact allW_sound cl hcl m hm a hmem ξ (by linarith)

end WDJ234

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H1_R1_H2_R1.H3 :=
  fun m hm a h1 h2 ξ hξ => WDJ234.winPart_proof m hm a h1 h2 ξ hξ

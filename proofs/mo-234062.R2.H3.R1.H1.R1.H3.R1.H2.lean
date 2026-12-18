import OMAReductions.R_mo_234062_R2_H3_R1_H1_R1_H3_R1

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

def T32 : ℤ := 1099511627776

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
def rowP (A B : ℕ) : ℤ × ℤ := ((A : ℤ) - 16777216, (B : ℤ) - 16777216)
def rowsW_row0 : TRow := ⟨2, [rowP 33532804 17628817, rowP 33467978 18478224, rowP 33360120 19323244, rowP 33209508 20161701, rowP 33016531 20991432, rowP 32781685 21810298, rowP 32505578 22616187, rowP 32188920 23407023, rowP 31832527 24180766, rowP 31437320 24935421, rowP 31004316 25669043, rowP 30534632 26379740, rowP 30029478 27065680, rowP 29490158 27725095, rowP 28918062 28356284, rowP 28314665 28957620, rowP 27681522 29527552, rowP 27020265 30064612, rowP 26332600 30567415, rowP 25620300 31034664, rowP 24885200 31465155, rowP 24129197 31857777, rowP 23354239 32211519, rowP 22562324 32525469, rowP 21755494 32798817, rowP 20935830 33030858, rowP 20105443 33220995, rowP 19266476 33368736, rowP 18421091 33473702, rowP 17571468 33535621, rowP 16719797 33554333, rowP 15868274 33529791, rowP 15019095 33462059, rowP 14174448 33351309, rowP 13336512 33197829, rowP 12507446 33002013, rowP 11689389 32764366, rowP 10884449 32485502, rowP 10094701 32166140, rowP 9322183 31807101, rowP 8568885 31409313, rowP 7836749 30973801, rowP 7127664 30501687, rowP 6443456 29994189, rowP 5785891 29452616, rowP 5156664 28878363, rowP 4557397 28272911, rowP 3989634 27637821, rowP 3454841 26974730, rowP 2954394 26285348, rowP 2489586 25571453, rowP 2061613 24834885, rowP 1671581 24077542, rowP 1320493 23301378, rowP 1009255 22508393, rowP 738670 21700633, rowP 509435 20880179, rowP 322142 20049146, rowP 177273 19209678, rowP 75201 18363939, rowP 16190 17514109, rowP 393 16662379, rowP 27848 15810945, rowP 98487 14962002]⟩
def rowsW_row1 : TRow := ⟨2, [rowP 33525640 17759693, rowP 33439363 18738799, rowP 33295898 19711171, rowP 33095737 20673474, rowP 32839567 21622404, rowP 32528266 22554704, rowP 32162905 23467174, rowP 31744735 24356683, rowP 31275194 25220177, rowP 30755892 26054693, rowP 30188611 26857366, rowP 29575300 27625442, rowP 28918062 28356284, rowP 28219154 29047383, rowP 27480975 29696369, rowP 26706057 30301012, rowP 25897061 30859239, rowP 25056764 31369133, rowP 24188049 31828944, rowP 23293899 32237093, rowP 22377381 32592181, rowP 21441643 32892987, rowP 20489895 33138480, rowP 19525404 33327818, rowP 18551481 33460349, rowP 17571468 33535621, rowP 16588729 33553373, rowP 15606637 33513545, rowP 14628562 33416274, rowP 13657862 33261894, rowP 12697869 33050934, rowP 11751877 32784119, rowP 10823133 32462364, rowP 9914825 32086774, rowP 9030071 31658638, rowP 8171906 31179425, rowP 7343278 30650780, rowP 6547028 30074518, rowP 5785891 29452616, rowP 5062480 28787209, rowP 4379276 28080581, rowP 3738624 27335156, rowP 3142725 26553495, rowP 2593622 25738279, rowP 2093201 24892306, rowP 1643179 24018480, rowP 1245101 23119801, rowP 900332 22199352, rowP 610058 21260293, rowP 375272 20305847, rowP 196783 19339290, rowP 75201 18363939, rowP 10945 17383142, rowP 4235 16400266, rowP 55093 15418683, rowP 163347 14441763, rowP 328623 13472859, rowP 550354 12515296, rowP 827781 11572362, rowP 1159949 10647291, rowP 1545720 9743260, rowP 1983769 8863372, rowP 2472593 8010645, rowP 3010514 7188008]⟩
def rowsW_row2 : TRow := ⟨2, [rowP 33517453 17890509, rowP 33406681 18998895, rowP 33222603 20097487, rowP 32966031 21181443, rowP 32638097 22245984, rowP 32240244 23286418, rowP 31774228 24298159, rowP 31242103 25276745, rowP 30646214 26217865, rowP 29989188 27117368, rowP 29273922 27971290, rowP 28503567 28775867, rowP 27681522 29527552, rowP 26811408 30223031, rowP 25897061 30859239, rowP 24942513 31433371, rowP 23951971 31942896, rowP 22929801 32385568, rowP 21880510 32759436, rowP 20808722 33062851, rowP 19719163 33294477, rowP 18616636 33453291, rowP 17505999 33538595, rowP 16392151 33550012, rowP 15279999 33487491, rowP 14174448 33351309, rowP 13080370 33142065, rowP 12002588 32860683, rowP 10945854 32508401, rowP 9914825 32086774, rowP 8914047 31597660, rowP 7947932 31043214, rowP 7020737 30425882, rowP 6136550 29748384, rowP 5299269 29013707, rowP 4512585 28225089, rowP 3779966 27386008, rowP 3104640 26500161, rowP 2489586 25571453, rowP 1937514 24603979, rowP 1450858 23602004, rowP 1031763 22569943, rowP 682076 21512347, rowP 403340 20433878, rowP 196783 19339290, rowP 63315 18233407, rowP 3524 17121106, rowP 17675 16007289, rowP 105705 14896865, rowP 267226 13794731, rowP 501525 12705743, rowP 807571 11634704, rowP 1184013 10586333, rowP 1629193 9565253, rowP 2141148 8575965, rowP 2717621 7622829, rowP 3356072 6710047, rowP 4053685 5841643, rowP 4807385 5021445, rowP 5613851 4253068, rowP 6469526 3539900, rowP 7370640 2885084, rowP 8313219 2291507, rowP 9293109 1761786]⟩
def rowsW_row3 : TRow := ⟨2, [rowP 33508245 18021257, rowP 33369939 19258448, rowP 33140275 20481978, rowP 32820518 21685111, rowP 32412428 22861220, rowP 31918252 24003832, rowP 31340711 25106655, rowP 30682986 26163617, rowP 29948696 27168898, rowP 29141886 28116964, rowP 28266997 29002595, rowP 27328847 29820913, rowP 26332600 30567415, rowP 25283743 31237989, rowP 24188049 31828944, rowP 23051553 32337025, rowP 21880510 32759436, rowP 20681369 33093850, rowP 19460732 33338427, rowP 18225321 33491819, rowP 16981936 33553182, rowP 15737424 33522179, rowP 14498636 33398980, rowP 13272395 33184263, rowP 12065451 32879211, rowP 10884449 32485502, rowP 9735892 32005306, rowP 8626104 31441265, rowP 7561195 30796486, rowP 6547028 30074518, rowP 5589188 29279336, rowP 4692948 28415319, rowP 3863243 27487224, rowP 3104640 26500161, rowP 2421318 25459564, rowP 1817037 24371163, rowP 1295126 23240950, rowP 858457 22075149, rowP 509435 20880179, rowP 249982 19662617, rowP 81527 18429169, rowP 4996 17186625, rowP 20811 15941828, rowP 128885 14701629, rowP 328623 13472859, rowP 618925 12262282, rowP 998193 11076564, rowP 1464339 9922233, rowP 2014795 8805645, rowP 2646533 7732948, rowP 3356072 6710047, rowP 4139506 5742575, rowP 4992523 4835859, rowP 5910425 3994891, rowP 6888158 3224300, rowP 7920339 2528331, rowP 9001285 1910814, rowP 10125045 1375151, rowP 11285431 924289, rowP 12476054 560712, rowP 13690359 286421, rowP 14921660 102927, rowP 16163177 11240, rowP 17408075 11865]⟩
def rowsW_row4 : TRow := ⟨2, [rowP 33498015 18151929, rowP 33329146 19517396, rowP 33048958 20864435, rowP 32659338 22183986, rowP 32162905 23467174, rowP 31562997 24705371, rowP 30863650 25890247, rowP 30069567 27013835, rowP 29186087 28068578, rowP 28219154 29047383, rowP 27175270 29943667, rowP 26061455 30751401, rowP 24885200 31465155, rowP 23654417 32080126, rowP 22377381 32592181, rowP 21062683 32997873, rowP 19719163 33294477, rowP 18355858 33479996, rowP 16981936 33553182, rowP 15606637 33513545, rowP 14239210 33361350, rowP 12888853 33097620, rowP 11564646 32724130, rowP 10275495 32243392, rowP 9030071 31658638, rowP 7836749 30973801, rowP 6703555 30193487, rowP 5638110 29322944, rowP 4647579 28368026, rowP 3738624 27335156, rowP 2917359 26231281, rowP 2189306 25063823, rowP 1559361 23840635, rowP 1031763 22569943, rowP 610058 21260293, rowP 297082 19920492, rowP 94942 18559552, rowP 4996 17186625, rowP 27848 15810945, rowP 163347 14441763, rowP 410579 13088288, rowP 767883 11759622, rowP 1232855 10464702, rowP 1802368 9212235, rowP 2472593 8010645, rowP 3239021 6868014, rowP 4096499 5792025, rowP 5039259 4789916, rowP 6060960 3868426, rowP 7154732 3033752, rowP 8313219 2291507, rowP 9528629 1646684, rowP 10792789 1103619, rowP 12097196 665965, rowP 13433078 336664, rowP 14791450 117932, rowP 16163177 11240, rowP 17539034 17305, rowP 18909767 136086, rowP 20266158 366784, rowP 21599085 707849, rowP 22899583 1156985, rowP 24158906 1711173, rowP 25368584 2366686]⟩
def rowsW_row5 : TRow := ⟨3, [rowP 33486765 18282516, rowP 33284311 19775675, rowP 32948704 21244647, rowP 32482649 22677582, rowP 31889908 24062922, rowP 31175260 25389492, rowP 30344470 26646591, rowP 29404241 27824079, rowP 28362156 28912459, rowP 27226622 29902949, rowP 26006798 30787561, rowP 24712523 31559159, rowP 23354239 32211519, rowP 21942901 32739379, rowP 20489895 33138480, rowP 19006940 33405604, rowP 17505999 33538595, rowP 15999180 33536381, rowP 14498636 33398980, rowP 13016473 33127500, rowP 11564646 32724130, rowP 10154865 32192126, rowP 8798504 31535777, rowP 7506502 30760379, rowP 6289283 29872186, rowP 5156664 28878363, rowP 4117782 27786926, rowP 3181017 26606680, rowP 2353926 25347145, rowP 1643179 24018480, rowP 1054511 22631404, rowP 592669 21197106, rowP 261380 19727154, rowP 63315 18233407, rowP 72 16727914, rowP 72162 15222818, rowP 279002 13730261, rowP 618925 12262282, rowP 1089188 10830723, rowP 1685998 9447131, rowP 2404541 8122666, rowP 3239021 6868014, rowP 4182707 5693294, rowP 5227985 4607981, rowP 6366425 3620832, rowP 7588844 2739808, rowP 8885380 1972017, rowP 10245575 1323651, rowP 11658458 799941, rowP 13112631 405111, rowP 14596365 142347, rowP 16097690 13767, rowP 17604496 20408, rowP 19104629 162219, rowP 20585989 438053, rowP 22036624 845687, rowP 23444835 1381832, rowP 24799262 2042164, rowP 26088979 2821355, rowP 27303583 3713121, rowP 28433277 4710269, rowP 29468947 5804753, rowP 30402240 6987747, rowP 31225627 8249708]⟩
def rowsW_row6 : TRow := ⟨2, [rowP 33474495 18413013, rowP 33235447 20033222, rowP 32839567 21622404, rowP 32290625 23165416, rowP 31593853 24647553, rowP 30755892 26054693, rowP 29784725 27373426, rowP 28689607 28591186, rowP 27480975 29696369, rowP 26170344 30678443, rowP 24770205 31528049, rowP 23293899 32237093, rowP 21755494 32798817, rowP 20169651 33207868, rowP 18551481 33460349, rowP 16916403 33553854, rowP 15279999 33487491, rowP 13657862 33261894, rowP 12065451 32879211, rowP 10517938 32343089, rowP 9030071 31658638, rowP 7616028 30832379, rowP 6289283 29872186, rowP 5062480 28787209, rowP 3947308 27587787, rowP 2954394 26285348, rowP 2093201 24892306, rowP 1371934 23421933, rowP 797466 21888242, rowP 375272 20305847, rowP 109375 18689827, rowP 2309 17055581, rowP 55093 15418683, rowP 267226 13794731, rowP 636685 12199199, rowP 1159949 10647291, rowP 1832033 9153797, rowP 2646533 7732948, rowP 3595685 6398283, rowP 4670447 5162520, rowP 5860577 4037436, rowP 7154732 3033752, rowP 8540582 2161031, rowP 10004921 1427590, rowP 11533793 840418, rowP 13112631 405111, rowP 14726390 125816, rowP 16359691 5196, rowP 17996971 44398, rowP 19622627 243051, rowP 21221169 599260, rowP 22777364 1109631, rowP 24276383 1769302, rowP 25703940 2571986, rowP 27046434 3510033, rowP 28291070 4574506, rowP 29425989 5755260, rowP 30440376 7041045, rowP 31324564 8419607, rowP 32070128 9877810, rowP 32669963 11401758, rowP 33118354 12976931, rowP 33411027 14588316, rowP 33545194 16220561]⟩
def rowsW_row7 : TRow := ⟨2, [rowP 33461206 18543409, rowP 33182565 20289974, rowP 32721606 21997500, rowP 32083452 23647012, rowP 31275194 25220177, rowP 30305815 26699513, rowP 29186087 28068578, rowP 27928456 29312159, rowP 26546897 30416435, rowP 25056764 31369133, rowP 23474618 32159666, rowP 21818041 32779248, rowP 20105443 33220995, rowP 18355858 33479996, rowP 16588729 33553373, rowP 14823694 33440310, rowP 13080370 33142065, rowP 11378130 32661952, rowP 9735892 32005306, rowP 8171906 31179425, rowP 6703555 30193487, rowP 5347155 29058449, rowP 4117782 27786926, rowP 3029098 26393048, rowP 2093201 24892306, rowP 1320493 23301378, rowP 719560 21637945, rowP 297082 19920492, rowP 57754 18168108, rowP 4235 16400266, rowP 137119 14636613, rowP 454931 12896749, rowP 954139 11200011, rowP 1629193 9565253, rowP 2472593 8010645, rowP 3474965 6553463, rowP 4625170 5209901, rowP 5910425 3994891, rowP 7316446 2921935, rowP 8827608 2002957, rowP 10427116 1248171, rowP 12097196 665965, rowP 13819286 262809, rowP 15574249 43183, rowP 17342581 9528, rowP 19104629 162219, rowP 20840813 499557, rowP 22531836 1017795, rowP 24158906 1711173, rowP 25703940 2571986, rowP 27149769 3590665, rowP 28480324 4755892, rowP 29680819 6054716, rowP 30737911 7472702, rowP 31639853 8994093, rowP 32376621 10601981, rowP 32940028 12278496, rowP 33323811 14005007, rowP 33523707 15762326, rowP 33537493 17530925, rowP 33365016 19291147, rowP 33008193 21023431, rowP 32470990 22708525, rowP 31759376 24327702]⟩
def rowsW_row8 : TRow := ⟨3, [rowP 33446899 18673697, rowP 33125678 20545868, rowP 32594888 22369729, rowP 31861333 24121900, rowP 30934415 25779920, rowP 29826017 27322535, rowP 28550348 28729970, rowP 27123759 29984184, rowP 25564539 31069098, rowP 23892675 31970806, rowP 22129599 32677749, rowP 20297911 33180864, rowP 18421091 33473702, rowP 16523198 33552508, rowP 14628562 33416274, rowP 12761469 33066745, rowP 10945854 32508401, rowP 9204991 31748401, rowP 7561195 30796486, rowP 6035538 29664859, rowP 4647579 28368026, rowP 3415108 26922612, rowP 2353926 25347145, rowP 1477634 23661820, rowP 797466 21888242, rowP 322142 20049146, rowP 57754 18168108, rowP 7691 16269240, rowP 172596 14376883, rowP 550354 12515296, rowP 1136123 10708343, rowP 1922394 8979186, rowP 2899088 7349991, rowP 4053685 5841643, rowP 5371383 4473478, rowP 6835292 3263033, rowP 8426646 2225825, rowP 10125045 1375151, rowP 11908718 721914, rowP 13754799 274489, rowP 15639625 38611, rowP 17539034 17305, rowP 19428676 210842, rowP 21284330 616742, rowP 23082208 1229803, rowP 24799262 2042164, rowP 26413482 3043413, rowP 27904176 4220714, rowP 29252234 5558977, rowP 30440376 7041045, rowP 31453371 8647920, rowP 32278233 10359004, rowP 32904389 12152363, rowP 33323811 14005007, rowP 33531125 15893188, rowP 33523671 17792701, rowP 33301545 19679197, rowP 32867596 21528493, rowP 32227385 23316882, rowP 31389119 25021440, rowP 30363545 26620316, rowP 29163809 28093014, rowP 27805289 29420655, rowP 26305402 30586221]⟩
def rowsW_row9 : TRow := ⟨2, [rowP 33431574 18803870, rowP 33064800 20800842, rowP 32459481 22738886, rowP 31624484 24589616, rowP 30572036 26325927, rowP 29317553 27922390, rowP 27879406 29355623, rowP 26278660 30604635, rowP 24538757 31651134, rowP 22685180 32479793, rowP 20745076 33078475, rowP 18746860 33438412, rowP 16719797 33554333, rowP 14693575 33424540, rowP 12697869 33050934, rowP 10761909 32438986, rowP 8914047 31597660, rowP 7181348 30539276, rowP 5589188 29279336, rowP 4160885 27836293, rowP 2917359 26231281, rowP 1876821 24487806, rowP 1054511 22631404, rowP 462472 20689263, rowP 109375 18689827, rowP 393 16662379, rowP 137119 14636613, rowP 517554 12642198, rowP 1136123 10708343, rowP 1983769 8863372, rowP 3048077 7134305, rowP 4313458 5546466, rowP 5761381 4123111, rowP 7370640 2885084, rowP 9117665 1850519, rowP 10976871 1034567, rowP 12921027 449179, rowP 14921660 102927, rowP 16949469 884, rowP 18974755 144543, rowP 20967857 531801, rowP 22899583 1156985, rowP 24741642 2010940, rowP 26467056 3081159, rowP 28050555 4351968, rowP 29468947 5804753, rowP 30701459 7418240, rowP 31730039 9168795, rowP 32539623 11030782, rowP 33118354 12976931, rowP 33457757 14978737, rowP 33552859 17006883, rowP 33402270 19031666, rowP 33008193 21023431, rowP 32376401 22953006, rowP 31516147 24792132, rowP 30440029 26513873, rowP 29163809 28093014, rowP 27706177 29506425, rowP 26088482 30733407, rowP 24334416 31755990, rowP 22469669 32559197, rowP 20521552 33131265, rowP 18518596 33463814]⟩
def rowsW_row10 : TRow := ⟨3, [rowP 33415232 18933919, rowP 32999945 21054834, rowP 32315460 23104768, rowP 31373137 25049703, rowP 30188611 26857366, rowP 28781540 28497761, rowP 27175270 29943667, rowP 25396457 31171091, rowP 23474618 32159666, rowP 21441643 32892987, rowP 19331267 33358886, rowP 17178510 33549632, rowP 15019095 33462059, rowP 12888853 33097620, rowP 10823133 32462364, rowP 8856215 31566831, rowP 7020737 30425882, rowP 5347155 29058449, rowP 3863243 27487224, rowP 2593622 25738279, rowP 1559361 23840635, rowP 777623 21825782, rowP 261380 19727154, rowP 19197 17579576, rowP 55093 15418683, rowP 368474 13280334, rowP 954139 11200011, rowP 1802368 9212235, rowP 2899088 7349991, rowP 4226099 5644181, rowP 5761381 4123111, rowP 7479458 2812020, rowP 9351820 1732666, rowP 11347398 902958, rowP 13433078 336664, rowP 15574249 43183, rowP 17735382 27383, rowP 19880616 289527, rowP 21974352 825264, rowP 23981848 1625706, rowP 25869791 2677569, rowP 27606854 3963399, rowP 29164212 5461859, rowP 30516022 7148084, rowP 31639853 8994093, rowP 32517056 10969255, rowP 33133074 13040792, rowP 33477687 15174331, rowP 33545174 17334468, rowP 33334418 19485358, rowP 32848913 21591309, rowP 32096718 23617377, rowP 31090314 25529940, rowP 29846401 27297261, rowP 28385620 28890015, rowP 26732211 30281772, rowP 24913611 31449436, rowP 22959997 32373632, rowP 20903787 33039023, rowP 18779101 33434569, rowP 16621196 33553706, rowP 14465880 33394457, rowP 12348918 32959464, rowP 10305439 32255946]⟩
def rowsW_row11 : TRow := ⟨3, [rowP 33397876 19063836, rowP 32931130 21307782, rowP 32162905 23467174, rowP 31107538 25501712, rowP 29784725 27373426, rowP 28219154 29047383, rowP 26440043 30492343, rowP 24480596 31681339, rowP 22377381 32592181, rowP 20169651 33207868, rowP 17898608 33516912, rowP 15606637 33513545, rowP 13336512 33197829, rowP 11130600 32575656, rowP 9030071 31658638, rowP 7074126 30463889, rowP 5299269 29013707, rowP 3738624 27335156, rowP 2421318 25459564, rowP 1371934 23421933, rowP 610058 21260293, rowP 149908 19014985, rowP 72 16727914, rowP 163347 14441763, rowP 636685 12199199, rowP 1411252 10042073, rowP 2472593 8010645, rowP 3800900 6142827, rowP 5371383 4473478, rowP 7154732 3033752, rowP 9117665 1850519, rowP 11223548 945862, rowP 13433078 336664, rowP 15705019 34295, rowP 17996971 44398, rowP 20266158 366784, rowP 22470232 995437, rowP 24568057 1918623, rowP 26520483 3119114, rowP 28291070 4574506, rowP 29846776 6257635, rowP 31158565 8137091, rowP 32201957 10177796, rowP 32957478 12341666, rowP 33411027 14588316, rowP 33554142 16875818, rowP 33384150 19161479, rowP 32904224 21402643, rowP 32123321 23557483, rowP 31056015 25585783, rowP 29722225 27449690, rowP 28146843 29114417, rowP 26359271 30548896, rowP 24392869 31726356, rowP 22284338 32624820, rowP 20073027 33227523, rowP 17800207 33523214, rowP 15508295 33506376, rowP 13240064 33177323, rowP 11037848 32542197, rowP 8942744 31612850, rowP 6993855 30406626, rowP 5227552 28946038, rowP 3676799 27258344]⟩
def rowsW_row12 : TRow := ⟨3, [rowP 33379504 19193614, rowP 32858371 21559624, rowP 32001897 23825906, rowP 30827945 25945202, rowP 29360993 27873319, rowP 27631632 29570050, rowP 25675925 31000012, rowP 23534654 32133387, rowP 21252470 32946541, rowP 18876964 33422516, rowP 16457672 33551388, rowP 14045043 33330469, rowP 11689389 32764366, rowP 9439830 31864884, rowP 7343278 30650780, rowP 5443450 29147371, rowP 3779966 27386008, rowP 2387512 25403420, rowP 1295126 23240950, rowP 525587 20943693, rowP 94942 18559552, rowP 12172 16138245, rowP 279002 13730261, rowP 889869 11385816, rowP 1832033 9153797, rowP 3085849 7080749, rowP 4625170 5209901, rowP 6417897 3580265, rowP 8426646 2225825, rowP 10609529 1174824, rowP 12921027 449179, rowP 15312937 64021, rowP 17735382 27383, rowP 20137846 340028, rowP 22470232 995437, rowP 24683901 1979942, rowP 26732692 3273014, rowP 28573883 4847688, rowP 30169078 6671129, rowP 31485014 8705310, rowP 32494248 10907815, rowP 33175736 13232714, rowP 33515267 15631527, rowP 33505760 18054230, rowP 33147414 20450304, rowP 32447701 22769783, rowP 31421212 24964300, rowP 30089353 26988091, rowP 28479896 28798956, rowP 26626404 30359132, rowP 24567528 31636085, rowP 22346200 32603187, rowP 20008743 33240271, rowP 17603899 33534052, rowP 15181816 33478403, rowP 12793002 33074486, rowP 10487271 32330722, rowP 8312703 31262622, rowP 6314645 29892459, rowP 4534763 28248804, rowP 3010172 26365933, rowP 1772665 24283108, rowP 848046 22043764, rowP 255597 19694597]⟩
def rowsW_row13 : TRow := ⟨3, [rowP 33360120 19323244, rowP 32781685 21810298, rowP 31832527 24180766, rowP 30534632 26379740, rowP 28918062 28356284, rowP 27020265 30064612, rowP 24885200 31465155, rowP 22562324 32525469, rowP 20105443 33220995, rowP 17571468 33535621, rowP 15019095 33462059, rowP 12507446 33002013, rowP 10094701 32166140, rowP 7836749 30973801, rowP 5785891 29452616, rowP 3989634 27637821, rowP 2489586 25571453, rowP 1320493 23301378, rowP 509435 20880179, rowP 75201 18363939, rowP 27848 15810945, rowP 368474 13280334, rowP 1089188 10830723, rowP 2173296 8518856, rowP 3595685 6398283, rowP 5323409 4518125, rowP 7316446 2921935, rowP 9528629 1646684, rowP 11908718 721914, rowP 14401579 169045, rowP 16949469 884, rowP 19493368 221326, rowP 21974352 825264, rowP 24334950 1798710, rowP 26520483 3119114, rowP 28480324 4755892, rowP 30169078 6671129, rowP 31547626 8820460, rowP 32584035 11154100, rowP 33254299 13617993, rowP 33542892 16155065, rowP 33443128 18706549, rowP 32957319 21213341, rowP 32096718 23617377, rowP 30881260 25862968, rowP 29339099 27898100, rowP 27505957 29675629, rowP 25424297 31154383, rowP 23142338 32300108, rowP 20712939 33086264, rowP 18192374 33494641, rowP 15639029 33515779, rowP 13112048 33149189, rowP 10669966 32403363, rowP 8369351 31295576, rowP 6263494 29851489, rowP 4401174 28104553, rowP 2825530 26095233, rowP 1573060 23870073, rowP 672775 21480615, rowP 145530 18982209, rowP 3537 16432727, rowP 250085 13891225, rowP 879464 11416573]⟩
def rowsW_row14 : TRow := ⟨3, [rowP 33339723 19452719, rowP 32701093 22059743, rowP 31654888 24531559, rowP 30227885 26804901, rowP 28456608 28821582, rowP 26386395 30529984, rowP 24070233 31886381, rowP 21567404 32856055, rowP 18941969 33414187, rowP 16261126 33546492, rowP 13593493 33249583, rowP 11007348 32531060, rowP 8568885 31409313, rowP 6340515 29913054, rowP 4379276 28080581, rowP 2735364 25958794, rowP 1450858 23602004, rowP 558633 21070530, rowP 81527 18429169, rowP 31751 15745525, rowP 410579 13088288, rowP 1208315 10525470, rowP 2404541 8122666, rowP 3968640 5941378, rowP 5860577 4037436, rowP 8031928 2459572, rowP 10427116 1248171, rowP 12984837 434240, rowP 15639625 38611, rowP 18323530 71411, rowP 20967857 531801, rowP 23504923 1407995, rowP 25869791 2677569, rowP 28001933 4308026, rowP 29846776 6257635, rowP 31357100 8476496, rowP 32494248 10907815, rowP 33229115 13489364, rowP 33542892 16155065, rowP 33427547 18836691, rowP 32886033 21465604, rowP 31932209 23974516, rowP 30590490 26299212, rowP 28895217 28380190, rowP 26889781 30164187, rowP 24625510 31605541, rowP 22160361 32667361, rowP 19557429 33322468, rowP 16883337 33554096, rowP 14206529 33356315, rowP 11595518 32734188, rowP 9117133 31703639, rowP 6834811 30291044, rowP 4806966 28532559, rowP 3085503 26473194, rowP 1714483 24165657, rowP 728997 21669012, rowP 154270 19047160, rowP 5010 16367208, rowP 285039 13697750, rowP 987190 11107112, rowP 2093490 8661602, rowP 3575624 6423813, rowP 5395655 4451021]⟩
def rowsW_row15 : TRow := ⟨3, [rowP 33318315 19582031, rowP 32616613 22307899, rowP 31469076 24878093, rowP 29908003 27220270, rowP 27977335 29268504, rowP 25731415 30965143, rowP 23233459 32262431, rowP 20553778 33123853, rowP 17767796 33525162, rowP 14953933 33455064, rowP 12191390 32915530, rowP 9557925 31921747, rowP 7127664 30501687, rowP 4969010 28695322, rowP 3142725 26553495, rowP 1700213 24136493, rowP 682076 21512347, rowP 116974 18754921, rowP 20811 15941828, rowP 396294 13152248, rowP 1232855 10464702, rowP 2506947 7954835, rowP 4182707 5693294, rowP 6212967 3743734, rowP 8540582 2161031, rowP 11100036 989733, rowP 13819286 262809, rowP 16621794 719, rowP 19428676 210842, rowP 22160928 887262, rowP 24741642 2010940, rowP 27098180 3550248, rowP 29164212 5461859, rowP 30881584 7691965, rowP 32201957 10177796, rowP 33088166 12849383, rowP 33515267 15631527, rowP 33471239 18445919, rowP 32957319 21213341, rowP 31987975 23855899, rowP 30590490 26299212, rowP 28804200 28474507, rowP 26679383 30320555, rowP 24275848 31785396, rowP 21661247 32827798, rowP 18909174 33418421, rowP 16097092 33540640, rowP 13304154 33191015, rowP 10608973 32379387, rowP 8087411 31128601, rowP 5810443 29473864, rowP 3842159 27461750, rowP 2237961 25148897, rowP 1043003 22600404, rowP 290919 19888005, rowP 2879 17088045, rowP 186990 14279337, rowP 838070 11540936, rowP 1937793 8949923, rowP 3455204 6579226, rowP 5347593 4495574, rowP 7561694 2757617, rowP 10035187 1414272, rowP 12698449 503352]⟩
def rowsW_row16 : TRow := ⟨3, [rowP 33295898 19711171, rowP 32528266 22554704, rowP 31275194 25220177, rowP 29575300 27625442, rowP 27480975 29696369, rowP 25056764 31369133, rowP 22377381 32592181, rowP 19525404 33327818, rowP 16588729 33553373, rowP 13657862 33261894, rowP 10823133 32462364, rowP 8171906 31179425, rowP 5785891 29452616, rowP 3738624 27335156, rowP 2093201 24892306, rowP 900332 22199352, rowP 196783 19339290, rowP 4235 16400266, rowP 328623 13472859, rowP 1159949 10647291, rowP 2472593 8010645, rowP 4226099 5644181, rowP 6366425 3620832, rowP 8827608 2002957, rowP 11533793 840418, rowP 14401579 169045, rowP 17342581 9528, rowP 20266158 366784, rowP 23082208 1229803, rowP 25703940 2571986, rowP 28050555 4351968, rowP 30049731 6514890, rowP 31639853 8994093, rowP 32771915 11713169, rowP 33411027 14588316, rowP 33537493 17530925, rowP 33147414 20450304, rowP 32252813 23256480, rowP 30881260 25862968, rowP 29075027 28189438, rowP 26889781 30164187, rowP 24392869 31726356, rowP 21661247 32827798, rowP 18779101 33434569, rowP 15835257 33527967, rowP 12920445 33105115, rowP 10124496 32179043, rowP 7533582 30778294, rowP 5227552 28946038, rowP 3277477 26738744, rowP 1743459 24224440, rowP 672775 21480615, rowP 98423 18591834, rowP 38103 15647127, rowP 493676 12737249, rowP 1451101 9951881, rowP 2880870 7376867, rowP 4738918 5091568, rowP 6967981 3166415, rowP 9499361 1660741, rowP 12255041 620950, rowP 15150092 79088, rowP 18095291 51856, rowP 20999867 540092]⟩
def rowsW_row17 : TRow := ⟨3, [rowP 33272473 19840133, rowP 32436074 22800099, rowP 31073348 25557624, rowP 29230099 28020020, rowP 26968283 30104523, rowP 24363924 31741066, rowP 21504559 32874644, rowP 18486299 33467153, rowP 15410593 33498678, rowP 12380821 32968160, rowP 9498822 31893431, rowP 6861465 30310614, rowP 4557397 28272911, rowP 2664062 25848813, rowP 1245101 23119801, rowP 348206 20177600, rowP 3524 17121106, rowP 222642 14053053, rowP 998193 11076564, rowP 2304110 8291687, rowP 4096499 5792025, rowP 6315113 3661599, rowP 8885380 1972017, rowP 11720908 780068, rowP 14726390 125816, rowP 17800804 31253, rowP 20840813 499557, rowP 23744236 1514987, rowP 26413482 3043413, rowP 28758834 5033460, rowP 30701459 7418240, rowP 32176060 10117594, rowP 33133074 13040792, rowP 33540334 16089579, rowP 33384150 19161479, rowP 32669772 22153239, rowP 31421212 24964300, rowP 29680437 27500175, rowP 27505957 29675629, rowP 24970862 31417541, rowP 22160361 32667361, rowP 19168922 33383079, rowP 16097092 33540640, rowP 13048123 33134747, rowP 10124496 32179043, rowP 7424481 30705652, rowP 5038831 28764096, rowP 3047733 26419637, rowP 1518111 23751075, rowP 501380 20848108, rowP 31714 17808309, rowP 124899 14733853, rowP 777803 11728079, rowP 1968481 8892016, rowP 3656912 6320992, rowP 5786343 4101424, rowP 8285201 2307915, rowP 11069493 1000750, rowP 14045633 223864, rowP 17113588 3372, rowP 20170237 346683, rowP 23112839 1242260, rowP 25842487 2659998, rowP 28267433 4552246]⟩
def rowsW_row18 : TRow := ⟨3, [rowP 33248041 19968907, rowP 32340059 23044024, rowP 30863650 25890247, rowP 28872739 28403620, rowP 26440043 30492343, rowP 23654417 32080126, rowP 20617603 33108976, rowP 17440520 33541314, rowP 14239210 33361350, rowP 11130600 32575656, rowP 8228231 31212929, rowP 5638110 29322944, rowP 3454841 26974730, rowP 1758166 24254056, rowP 610058 21260293, rowP 52448 18102787, rowP 105705 14896865, rowP 767883 11759622, rowP 2014795 8805645, rowP 3800900 6142827, rowP 6060960 3868426, rowP 8712427 2065514, rowP 11658458 799941, rowP 14791450 117932, rowP 17996971 44398, rowP 21157940 582024, rowP 24158906 1711173, rowP 26890258 3390604, rowP 29252234 5558977, rowP 31158565 8137091, rowP 32539623 11030782, rowP 33344964 14134361, rowP 33545174 17334468, rowP 33132941 20514222, rowP 32123321 23557483, rowP 30553190 26353097, rowP 28479896 28798956, rowP 25979166 30805725, rowP 23142338 32300108, rowP 20073027 33227523, rowP 16883337 33554096, rowP 13689771 33267900, rowP 10608973 32379387, rowP 7753468 30921011, rowP 5227552 28946038, rowP 3123483 26526603, rowP 1518111 23751075, rowP 470073 20720830, rowP 17648 17546545, rowP 177359 14344161, rowP 943375 11230644, rowP 2287715 8319712, rowP 4161280 5717689, rowP 6495636 3519610, rowP 9205524 1805760, rowP 12191965 638738, rowP 15345881 61168, rowP 18552075 94145, rowP 21693444 736465, rowP 24655249 1964668, rowP 27329312 3733894, rowP 29617963 5979522, rowP 31437610 8619532, rowP 32721792 11557499]⟩
def rowsW_row19 : TRow := ⟨3, [rowP 33222603 20097487, rowP 32240244 23286418, rowP 30646214 26217865, rowP 28503567 28775867, rowP 25897061 30859239, rowP 22929801 32385568, rowP 19719163 33294477, rowP 16392151 33550012, rowP 13080370 33142065, rowP 9914825 32086774, rowP 7020737 30425882, rowP 4512585 28225089, rowP 2489586 25571453, rowP 1031763 22569943, rowP 196783 19339290, rowP 17675 16007289, rowP 501525 12705743, rowP 1629193 9565253, rowP 3356072 6710047, rowP 5613851 4253068, rowP 8313219 2291507, rowP 11347398 902958, rowP 14596365 142347, rowP 17931599 39761, rowP 21221169 599260, rowP 24334950 1798710, rowP 27149769 3590665, rowP 29554281 5904241, rowP 31453371 8647920, rowP 32771915 11713169, rowP 33457757 14978737, rowP 33483766 18315447, rowP 32848913 21591309, rowP 31578313 24676741, rowP 29722225 27449690, rowP 27354071 29800468, rowP 24567528 31636085, rowP 21472823 32883930, rowP 18192374 33494641, rowP 14855946 33444060, rowP 11595518 32734188, rowP 8540062 31393107, rowP 5810443 29473864, rowP 3514637 27052379, rowP 1743459 24224440, rowP 566972 21101910, rowP 31714 17808309, rowP 158858 14473920, rowP 943375 11230644, rowP 2354231 8206772, rowP 4335618 5521923, rowP 6809157 3282299, rowP 9677003 1576493, rowP 12825712 471983, rowP 16130731 12460, rowP 19461323 216100, rowP 22685739 1074849, rowP 25676432 2554736, rowP 28315099 4597223, rowP 30497361 7121513, rowP 32136895 10027755, rowP 33168846 13200985, rowP 33552393 16515680, rowP 33272364 19840721]⟩
def rowsW_row20 : TRow := ⟨4, [rowP 33196162 20225864, rowP 32136655 23527224, rowP 30421160 26540297, rowP 28122945 29136398, rowP 25340165 31204650, rowP 22191669 32656720, rowP 18811928 33430591, rowP 15345285 33493212, rowP 11939799 32841909, rowP 8740914 31504498, rowP 5885252 29538098, rowP 3494776 27026693, rowP 1671581 24077542, rowP 493532 20816601, rowP 10945 17383142, rowP 244429 13923805, rowP 1184013 10586333, rowP 2789568 7513269, rowP 4992523 4835859, rowP 7698790 2668453, rowP 10792789 1103619, rowP 14142377 208190, rowP 17604496 20408, rowP 21031283 548294, rowP 24276383 1769302, rowP 27201200 3631284, rowP 29680819 6054716, rowP 31609337 8936096, rowP 32904389 12152363, rowP 33510664 15566153, rowP 33402270 19031666, rowP 32583835 22400894, rowP 31090314 25529940, rowP 28985494 28285165, rowP 26359271 30548896, rowP 23323806 32224452, rowP 20008743 33240271, rowP 16555664 33552969, rowP 13112048 33149189, rowP 9824967 32046178, rowP 6834811 30291044, rowP 4269285 27958747, rowP 2237961 25148897, rowP 827595 21981501, rowP 98423 18591834, rowP 81586 15124667, rowP 777803 11728079, rowP 2157341 8547134, rowP 4161280 5717689, rowP 6704033 3360585, rowP 9677003 1576493, rowP 12953216 441610, rowP 16392748 4405, rowP 19848701 283551, rowP 23173474 1267127, rowP 26225068 2913123, rowP 28873153 5151242, rowP 31004633 7885895, rowP 32528472 11000288, rowP 33379590 14361408, rowP 33521637 17825706, rowP 32948545 21245223, rowP 31684790 24473916, rowP 29784347 27373889]⟩
def rowsW_row21 : TRow := ⟨5, [rowP 33168719 20354030, rowP 32029315 23766381, rowP 30188611 26857366, rowP 27731244 29484860, rowP 24770205 31528049, rowP 21441643 32892987, rowP 17898608 33516912, rowP 14304011 33371137, rowP 10823133 32462364, rowP 7616028 30832379, rowP 4830159 28556129, rowP 2593622 25738279, rowP 1009255 22508393, rowP 149908 19014985, rowP 55093 15418683, rowP 729172 11884847, rowP 2141148 8575965, rowP 4226099 5644181, rowP 6888158 3224300, rowP 10004921 1427590, rowP 13433078 336664, rowP 17015000 1685, rowP 20585989 438053, rowP 23981848 1625706, rowP 27046434 3510033, rowP 29638836 6004393, rowP 31639853 8994093, rowP 32957478 12341666, rowP 33531125 15893188, rowP 33334418 19485358, rowP 32376401 22953006, rowP 30701125 26136688, rowP 28385620 28890015, rowP 25536354 31086390, rowP 22284338 32624820, rowP 18779101 33434569, rowP 15181816 33478403, rowP 11657889 32754308, rowP 8369351 31295576, rowP 5467412 29169282, rowP 3085503 26473194, rowP 1333148 23331279, rowP 290919 19888005, rowP 6740 16301695, rowP 493676 12737249, rowP 1729339 9358564, rowP 3656912 6320992, rowP 6187763 3764204, rowP 9205524 1805760, rowP 12571435 535713, rowP 16130731 12460, rowP 19719752 260059, rowP 23173474 1267127, rowP 26333092 2987357, rowP 29053325 5341652, rowP 31209096 8221762, rowP 32701281 11495255, rowP 33461269 15011617, rowP 33454114 18609161, rowP 32680146 22122472, rowP 31174953 25390005, rowP 29007743 28261517, rowP 26278167 30604974, rowP 23111731 32312623]⟩
def rowsW_row22 : TRow := ⟨5, [rowP 33140275 20481978, rowP 31918252 24003832, rowP 29948696 27168898, rowP 27328847 29820913, rowP 24188049 31828944, rowP 20681369 33093850, rowP 16981936 33553182, rowP 13272395 33184263, rowP 9735892 32005306, rowP 6547028 30074518, rowP 3863243 27487224, rowP 1817037 24371163, rowP 509435 20880179, rowP 4996 17186625, rowP 328623 13472859, rowP 1464339 9922233, rowP 3356072 6710047, rowP 5910425 3994891, rowP 9001285 1910814, rowP 12476054 560712, rowP 16163177 11240, rowP 19880616 289527, rowP 23444835 1381832, rowP 26679866 3234229, rowP 29425989 5755260, rowP 31547626 8820460, rowP 32940028 12278496, rowP 33534450 15958640, rowP 33301545 19679197, rowP 32252813 23256480, rowP 30440029 26513873, rowP 27952694 29290555, rowP 24913611 31449436, rowP 21472823 32883930, rowP 17800207 33523214, rowP 14077084 33335726, rowP 10487271 32330722, rowP 7208000 30557821, rowP 4401174 28104553, rowP 2205370 25092040, rowP 728997 21669012, rowP 44947 18004470, rowP 186990 14279337, rowP 1148115 10677527, rowP 2880870 7376867, rowP 5299705 4540315, rowP 8285201 2307915, rowP 11689958 789883, rowP 15345881 61168, rowP 19072470 157745, rowP 22685739 1074849, rowP 26007297 2767199, rowP 28873153 5151242, rowP 31141817 8109275, rowP 32701281 11495255, rowP 33474553 15142013, rowP 33423456 18869504, rowP 32550511 22493695, rowP 30898817 25835656, rowP 28549922 28730389, rowP 25619792 31034979, rowP 22253092 32635644, rowP 18616041 33453357, rowP 14888205 33447747]⟩
def rowsW_row23 : TRow := ⟨7, [rowP 33110832 20609700, rowP 31803492 24239519, rowP 29701546 27474723, rowP 26916146 30144230, rowP 23594587 32106874, rowP 19912519 33258867, rowP 16064651 33539293, rowP 12254465 32933320, rowP 8683447 31472994, rowP 5540437 29235538, rowP 2991641 26339271, rowP 1171842 22937352, rowP 177273 19209678, rowP 60528 15353373, rowP 827781 11572362, rowP 2438458 8066589, rowP 4807385 5021445, rowP 7809291 2597959, rowP 11285431 924289, rowP 15051983 88940, rowP 18909767 136086, rowP 22654779 1063234, rowP 26088979 2821355, rowP 29030763 5317479, rowP 31324564 8419607, rowP 32849085 11963694, rowP 33523707 15762326, rowP 33312755 19614627, rowP 32227385 23316882, rowP 30324992 26673312, rowP 27706177 29506425, rowP 24509426 31666403, rowP 20903787 33039023, rowP 17079929 33551700, rowP 13240064 33177323, rowP 9587248 31935690, rowP 6314645 29892459, rowP 3595316 27155678, rowP 1573060 23870073, rowP 354817 20209389, rowP 5010 16367208, rowP 542137 12546708, rowP 1937793 8949923, rowP 4118175 5767054, rowP 6967981 3166415, rowP 10336511 1285530, rowP 14045633 223864, rowP 17899205 37558, rowP 21693444 736465, rowP 25227707 2283625, rowP 28315099 4597223, rowP 30792354 7554912, rowP 32528472 11000288, rowP 33431646 14751155, rowP 33454114 18609161, rowP 32594689 22370293, rowP 30898817 25835656, rowP 28456179 28821998, rowP 25395944 31171398, rowP 21879940 32759618, rowP 18094099 33502669, rowP 14238619 33361259, rowP 10517383 32342866, rowP 7127174 30501343]⟩
def rowsW_row24 : TRow := ⟨8, [rowP 33080393 20737189, rowP 31685065 24473384, rowP 29447296 27774671, rowP 26493544 30454493, rowP 22990724 32361415, rowP 19136780 33387677, rowP 15149497 33475285, rowP 11254196 32619287, rowP 7671000 30868057, rowP 4602395 28320557, rowP 2221786 25120744, rowP 663703 21449440, rowP 16190 17514109, rowP 315841 13537137, rowP 1545720 9743260, rowP 3636329 6346872, rowP 6469526 3539900, rowP 9885210 1480967, rowP 13690359 286421, rowP 17669946 23768, rowP 21599085 707849, rowP 25255741 2300006, rowP 28433277 4710269, rowP 30952131 7802432, rowP 32669963 11401758, rowP 33489699 15304851, rowP 33365016 19291147, rowP 32302959 23135381, rowP 30363545 26620316, rowP 27656370 29549019, rowP 24334416 31755990, rowP 20585406 33116514, rowP 16621196 33553706, rowP 12665803 33042862, rowP 8942744 31612850, rowP 5662410 29344478, rowP 3010172 26365933, rowP 1135907 22845531, rowP 145530 18982209, rowP 95005 14994284, rowP 987190 11107112, rowP 2771666 7540357, rowP 5347593 4495574, rowP 8569406 2144825, rowP 12255041 620950, rowP 16196223 10062, rowP 20170237 346683, rowP 23952511 1611791, rowP 27329312 3733894, rowP 30109815 6593072, rowP 32136895 10027755, rowP 33296003 13843848, rowP 33521637 17825706, rowP 32801047 21748313, rowP 31174953 25390005, rowP 28735245 28544989, rowP 25619792 31034979, rowP 22004646 32719265, rowP 18094099 33502669, rowP 14109135 33340921, rowP 10274944 32243160, rowP 6808195 30271422, rowP 3904794 27537129, rowP 1728810 24194795]⟩
def rowsW_row25 : TRow := ⟨10, [rowP 33048958 20864435, rowP 31562997 24705371, rowP 29186087 28068578, rowP 26061455 30751401, rowP 22377381 32592181, rowP 18355858 33479996, rowP 14239210 33361350, rowP 10275495 32243392, rowP 6703555 30193487, rowP 3738624 27335156, rowP 1559361 23840635, rowP 297082 19920492, rowP 27848 15810945, rowP 767883 11759622, rowP 2472593 8010645, rowP 5039259 4789916, rowP 8313219 2291507, rowP 12097196 665965, rowP 16163177 11240, rowP 20266158 366784, rowP 24158906 1711173, rowP 27606854 3963399, rowP 30402240 6987747, rowP 32376621 10601981, rowP 33411027 14588316, rowP 33443128 18706549, rowP 32470990 22708525, rowP 30553190 26353097, rowP 27805289 29420655, rowP 24392869 31726356, rowP 20521552 33131265, rowP 16424612 33550726, rowP 12348918 32959464, rowP 8540062 31393107, rowP 5227552 28946038, rowP 2610991 25765711, rowP 848046 22043764, rowP 44947 18004470, rowP 250085 13891225, rowP 1451101 9951881, rowP 3575624 6423813, rowP 6495636 3519610, rowP 10035187 1414272, rowP 13980993 234661, rowP 18095291 51856, rowP 22130166 876873, rowP 25842487 2659998, rowP 29008562 5293786, rowP 31437610 8619532, rowP 32983267 12436837, rowP 33552393 16515680, rowP 33110696 20610283, rowP 31684790 24473916, rowP 29360598 27873768, rowP 26278167 30604974, rowP 22623236 32502959, rowP 18616041 33453357, rowP 14498044 33398899, rowP 10517383 32342866, rowP 6913922 30348892, rowP 3904794 27537129, rowP 1671320 24077004, rowP 348085 20177015, rowP 14821 16072164]⟩
def rowsW_row26 : TRow := ⟨14, [rowP 33016531 20991432, rowP 31437320 24935421, rowP 28918062 28356284, rowP 25620300 31034664, rowP 21755494 32798817, rowP 17571468 33535621, rowP 13336512 33197829, rowP 9322183 31807101, rowP 5785891 29452616, rowP 2954394 26285348, rowP 1009255 22508393, rowP 75201 18363939, rowP 212127 14117740, rowP 1411252 10042073, rowP 3595685 6398283, rowP 6625355 3420019, rowP 10305991 1298255, rowP 14401579 169045, rowP 18649500 104797, rowP 22777364 1109631, rowP 26520483 3119114, rowP 29638836 6004393, rowP 31932466 9580455, rowP 33254299 13617993, rowP 33519576 17858109, rowP 32711287 22028916, rowP 30881260 25862968, rowP 28146843 29114417, rowP 24683374 31574771, rowP 20712939 33086264, rowP 16490136 33551975, rowP 12285741 32942042, rowP 8369351 31295576, rowP 4992097 28718152, rowP 2370538 25375042, rowP 672775 21480615, rowP 7673 17284594, rowP 417881 13056038, rowP 1877095 9066094, rowP 4291747 5570608, rowP 7507001 2793722, rowP 11316687 913496, rowP 15476517 50496, rowP 19719752 260059, rowP 23774303 1528749, rowP 27380181 3775212, rowP 30306168 6855400, rowP 32364641 10571803, rowP 33423605 14686114, rowP 33415156 18934512, rowP 32339836 23044578, rowP 30266597 26752764, rowP 27328382 29821289, rowP 23713597 32053393, rowP 19654031 33305945, rowP 15409997 33498630, rowP 11253632 32619090, rowP 7451455 30723726, rowP 4247271 27934073, rowP 1846542 24429011, rowP 403210 20433295, rowP 9824 16203140, rowP 691610 12009797, rowP 2404850 8122154]⟩
def rowsW_row27 : TRow := ⟨18, [rowP 32983112 21118172, rowP 31308063 25163480, rowP 28643368 28637628, rowP 25170510 31304004, rowP 21126012 32981010, rowP 16785333 33554430, rowP 12444101 32985210, rowP 8397982 31312119, rowP 4922545 28649105, rowP 2254489 25177537, rowP 575527 21133851, rowP 7 16793450, rowP 567126 12451943, rowP 2238259 8405016, rowP 4899592 4928290, rowP 8369868 2258555, rowP 12412741 577637, rowP 16752864 17, rowP 21094645 565035, rowP 25142380 2234210, rowP 28620392 4893860, rowP 31291806 8362845, rowP 32974680 12404904, rowP 33554400 16744746, rowP 32991483 21086800, rowP 31324266 25135343, rowP 28666300 28614642, rowP 25198608 31287733, rowP 21157363 32972563, rowP 16817802 33554382, rowP 12475476 32993566, rowP 8426127 31328308, rowP 4945543 28672025, rowP 2270774 25205627, rowP 583989 21165198, rowP 70 16825919, rowP 558786 12483323, rowP 2222084 8433169, rowP 4876682 4951299, rowP 8341786 2274853, rowP 12381398 586114, rowP 16720395 96, rowP 21063261 556710, rowP 25114219 2218048, rowP 28597372 4870962, rowP 31275495 8334771, rowP 32966188 12373565, rowP 33554306 16712278, rowP 32999793 21055413, rowP 31340415 25107174, rowP 28689186 28591610, rowP 25226674 31271408, rowP 21188698 32964056, rowP 16850271 33554272, rowP 12506868 33001861, rowP 8454304 31344443, rowP 4968585 28694901, rowP 2287112 25233686, rowP 592511 21196529, rowP 196 16858388, rowP 550506 12514718, rowP 2205963 8461353, rowP 4853818 4974353, rowP 8313735 2291206]⟩
def rowsW_row28 : TRow := ⟨23, [rowP 32948704 21244647, rowP 31175260 25389492, rowP 28362156 28912459, rowP 24712523 31559159, rowP 20489895 33138480, rowP 15999180 33536381, rowP 11564646 32724130, rowP 7506502 30760379, rowP 4117782 27786926, rowP 1643179 24018480, rowP 261380 19727154, rowP 72162 15222818, rowP 1089188 10830723, rowP 3239021 6868014, rowP 6366425 3620832, rowP 10245575 1323651, rowP 14596365 142347, rowP 19104629 162219, rowP 23444835 1381832, rowP 27303583 3713121, rowP 30402240 6987747, rowP 32517056 10969255, rowP 33495323 15370145, rowP 33266404 19872638, rowP 31846827 24151616, rowP 29339099 27898100, rowP 25924297 30841563, rowP 21849000 32769463, rowP 17407477 33542589, rowP 12920445 33105115, rowP 8711903 31488630, rowP 5085745 28809858, rowP 2303808 25262229, rowP 566972 21101910, rowP 651 16629313, rowP 645739 12167395, rowP 2455654 8038345, rowP 5299705 4540315, rowP 8972529 1925891, rowP 13208916 383857, rowP 17702964 25560, rowP 22130166 876873, rowP 26170839 2876323, rowP 29533215 5879534, rowP 31974501 9669649, rowP 33318415 13972989, rowP 33467917 18478818, rowP 32412211 22861778, rowP 30227527 26805380, rowP 27071619 30024866, rowP 23172368 32287760, rowP 18811334 33430664, rowP 14303420 33371049, rowP 9974134 32113221, rowP 6136088 29748005, rowP 3066420 26446190, rowP 986786 22446193, rowP 47353 18036850, rowP 315956 13536550, rowP 1773200 9270253, rowP 4313858 5546022, rowP 7754476 2632777, rowP 11846611 740878, rowP 16294776 6937]⟩
def rowsW_row29 : TRow := ⟨30, [rowP 32913309 21370849, rowP 31038941 25613401, rowP 28074581 29180623, rowP 24246788 31799880, rowP 19848113 33270989, rowP 15214736 33481515, rowP 10700776 32415370, rowP 6651225 30154034, rowP 3375580 26870339, rowP 1124192 22815249, rowP 69130 18298685, rowP 291030 13665839, rowP 1772932 9270788, rowP 4401578 5449437, rowP 7976066 2493842, rowP 12223207 629894, rowP 16818400 50, rowP 21410445 652447, rowP 25648383 2537224, rowP 29208318 5510332, rowP 31818171 9344542, rowP 33278478 13746815, rowP 33477630 18380695, rowP 32400406 22892025, rowP 30129137 26936013, rowP 26837411 30203587, rowP 22776806 32445013, rowP 18257666 33488985, rowP 13625378 33255714, rowP 9233979 31763027, rowP 5419092 29125009, rowP 2472281 25543276, rowP 618764 21291573, rowP 202 16694847, rowP 663869 12104417, rowP 2559044 7871119, rowP 5540881 4318493, rowP 9381487 1718060, rowP 13787331 268564, rowP 18421686 80788, rowP 22930358 1169082, rowP 26968758 3450272, rowP 30228242 6750009, rowP 32459694 10816104, rowP 33492569 15337793, rowP 33247927 19969494, rowP 31744465 24357216, rowP 29097090 28165616, rowP 25508134 31103626, rowP 21251894 32946700, rowP 16653664 33553977, rowP 12064877 32879043, rowP 7836243 30973482, rowP 4290948 27982933, rowP 1699950 24135955, rowP 261274 19726566, rowP 84875 15091764, rowP 1184234 10585778, rowP 3475330 6552989, rowP 6783059 3301615, rowP 10854619 1080151, rowP 15378830 58379, rowP 20009916 314390, rowP 24393935 1828618]⟩
def rowsW_row30 : TRow := ⟨39, [rowP 32876929 21496770, rowP 30899140 25835152, rowP 27780800 29441974, rowP 23773760 32025932, rowP 19201646 33378333, rowP 14433725 33389952, rowP 9855075 32059851, rowP 5835488 29495454, rowP 2699606 25903874, rowP 700696 21575183, rowP 199 16858986, rowP 654691 12136185, rowP 2611311 7788215, rowP 5712035 4166238, rowP 9706434 1562781, rowP 14271901 188111, rowP 19039709 153254, rowP 23624788 1461024, rowP 27656825 4005800, rowP 30810176 7582053, rowP 32830160 11900950, rowP 33553634 16613677, rowP 32922169 21339612, rowP 30986763 25697067, rowP 27903729 29334113, rowP 23922066 31957007, rowP 19363353 33353912, rowP 14595772 33412007, rowP 10004374 32126600, rowP 5959981 29601506, rowP 2789238 26040664, rowP 748228 21731663, rowP 1793 17022518, rowP 610217 12293562, rowP 2524363 7926726, rowP 5589634 4274696, rowP 9558465 1632427, rowP 14110316 213320, rowP 18877557 131990, rowP 23475166 1395004, rowP 27531817 3900356, rowP 30719878 7445702, rowP 32781865 11744704, rowP 33551243 16450154, rowP 32965874 21182020, rowP 31073035 25558133, rowP 28025600 29225059, rowP 24069694 31886641, rowP 19524814 33327916, rowP 14758026 33432480, rowP 10154316 32191890, rowP 6085502 29706339, rowP 2880200 26176573, rowP 797284 21887673, rowP 4981 17186028, rowP 567280 12451365, rowP 2438768 8066078, rowP 5468295 4384343, rowP 9411182 1703512, rowP 13948983 240103, rowP 18715206 112307, rowP 23324907 1330445, rowP 27405787 3796135, rowP 30628255 7310237]⟩
def rowsW_row31 : TRow := ⟨51, [rowP 32839567 21622404, rowP 30755892 26054693, rowP 27480975 29696369, rowP 23293899 32237093, rowP 18551481 33460349, rowP 13657862 33261894, rowP 9030071 31658638, rowP 5062480 28787209, rowP 2093201 24892306, rowP 375272 20305847, rowP 55093 15418683, rowP 1159949 10647291, rowP 3595685 6398283, rowP 7154732 3033752, rowP 11533793 840418, rowP 16359691 5196, rowP 21221169 599260, rowP 25703940 2571986, rowP 29425989 5755260, rowP 32070128 9877810, rowP 33411027 14588316, rowP 33334418 19485358, rowP 31846827 24151616, rowP 29075027 28189438, rowP 25255225 31254727, rowP 20712939 33086264, rowP 15835257 33527967, rowP 11037848 32542197, rowP 6729538 30212957, rowP 3277477 26738744, rowP 975844 22415623, rowP 20781 17612006, rowP 493676 12737249, rowP 2354231 8206772, rowP 5443891 4406656, rowP 9499361 1660741, rowP 14175038 203029, rowP 19072470 157745, rowP 23774303 1528749, rowP 27879855 4199204, rowP 31039256 7941539, rowP 32983267 12436837, rowP 33546221 17302016, rowP 32680146 22122472, rowP 30458847 26487413, rowP 27071619 30024866, rowP 22807117 32433373, rowP 18028755 33507685, rowP 13143739 33156252, rowP 8568363 31409021, rowP 4692533 28414888, rowP 1846542 24429011, rowP 272921 19791059, rowP 105772 14896271, rowP 1359339 10161775, rowP 3926794 5991037, rowP 7589344 2739481, rowP 12034871 684200, rowP 16884533 343, rowP 21725050 746186, rowP 26143919 2858170, rowP 29764572 6156314, rowP 32278462 10359556, rowP 33471357 15109702]⟩
def rowsW_row32 : TRow := ⟨67, [rowP 32801224 21747742, rowP 30609231 26271968, rowP 27175270 29943667, rowP 22807675 32433158, rowP 17898608 33516912, rowP 12888853 33097620, rowP 8228231 31212929, rowP 4335216 28032065, rowP 1559361 23840635, rowP 149908 19014985, rowP 233409 13988407, rowP 1802368 9212235, rowP 4715909 5115317, rowP 8712427 2065514, rowP 13433078 336664, rowP 18453996 84002, rowP 23324357 1330212, rowP 27606854 3963399, rowP 30916965 7747130, rowP 32957478 12341666, rowP 33545174 17334468, rowP 32627287 22277234, rowP 30286232 26726158, rowP 26732211 30281772, rowP 22284338 32624820, rowP 17341983 33544923, rowP 12348918 32959464, rowP 7753468 30921011, rowP 3968254 27612596, rowP 1333148 23331279, rowP 84755 18461477, rowP 335167 13440446, rowP 2061901 8719022, rowP 5109913 4721137, rowP 9205524 1805760, rowP 13980993 234661, rowP 19007533 148906, rowP 23833814 1556197, rowP 28026487 4330173, rowP 31209096 8221762, rowP 33095876 12881538, rowP 33517413 17891105, rowP 32435859 22800657, rowP 29948326 27169368, rowP 26278167 30604974, rowP 21754923 32798994, rowP 16784735 33554430, rowP 11813871 32803450, rowP 7288663 30613485, rowP 3615426 27181170, rowP 1123977 22814691, rowP 38023 17906111, rowP 455070 12896168, rowP 2337672 8234701, rowP 5516791 4340262, rowP 9706976 1562529, rowP 14531994 150912, rowP 19558609 232161, rowP 24335484 1798979, rowP 28433707 4710684, rowP 31485301 8705835, rowP 33216266 13425709, rowP 33471179 18446514, rowP 32227152 23317433]⟩
def rowsW_row33 : TRow := ⟨87, [rowP 32761903 21872777, rowP 30459193 26486926, rowP 26863854 30183733, rowP 22315562 32613935, rowP 17244025 33547936, rowP 12128385 32897493, rowP 7451952 30724058, rowP 3656539 27232971, rowP 1100726 22754058, rowP 25976 17710472, rowP 533830 12578715, rowP 2576306 7843619, rowP 5960438 3952540, rowP 10366505 1273095, rowP 15378234 58429, rowP 20522135 423300, rowP 25312228 2333236, rowP 29295960 5607793, rowP 32096962 9937600, rowP 33450604 14913592, rowP 33228998 20065654, rowP 31453081 24907034, rowP 28290635 28980336, rowP 24040439 31900726, rowP 19104037 33392295, rowP 13947805 33314126, rowP 9058886 31673603, rowP 4899169 28625717, rowP 1861653 24458424, rowP 233310 19565434, rowP 167982 14409023, rowP 1671841 9476351, rowP 4602806 5233441, rowP 8683971 2081149, rowP 13529759 317294, rowP 18682356 108520, rowP 23654962 1474550, rowP 27977781 4286326, rowP 31242406 8278201, rowP 33140407 13073036, rowP 33492466 18217829, rowP 32265323 23226518, rowP 29574913 27625898, rowP 25675419 31000329, rowP 20935250 33031007, rowP 15802244 33526078, rowP 10761351 32438772, rowP 6288816 29871812, rowP 2807192 26067717, rowP 645410 21385886, rowP 7710 16268642, rowP 954337 11199447, rowP 3395860 6657221, rowP 7101609 3071100, rowP 11721478 779888, rowP 16818998 52, rowP 21912569 805268, rowP 26520969 3119462, rowP 30208811 6723996, rowP 32627679 11278326, rowP 33549047 16352174, rowP 32885866 21466178, rowP 30700792 26137184, rowP 27200263 29923890]⟩
def rowsW_row34 : TRow := ⟨113, [rowP 32721606 21997500, rowP 30305815 26699513, rowP 26546897 30416435, rowP 21818041 32779248, rowP 16588729 33553373, rowP 11378130 32661952, rowP 6703555 30193487, rowP 3029098 26393048, rowP 719560 21637945, rowP 4235 16400266, rowP 954139 11200011, rowP 3474965 6553463, rowP 7316446 2921935, rowP 12097196 665965, rowP 17342581 9528, rowP 22531836 1017795, rowP 27149769 3590665, rowP 30737911 7472702, rowP 32940028 12278496, rowP 33537493 17530925, rowP 32470990 22708525, rowP 29846401 27297261, rowP 25924297 30841563, rowP 21094067 32989549, rowP 15835257 33527967, rowP 10669966 32403363, rowP 6111005 29727387, rowP 2610991 25765711, rowP 517406 20911654, rowP 38103 15647127, rowP 1220667 10494797, rowP 3947693 5966187, rowP 7948440 2510902, rowP 12825712 471983, rowP 18095291 51856, rowP 23234011 1292230, rowP 27731697 4069961, rowP 31141817 8109275, rowP 33125813 13009145, rowP 33486711 18283112, rowP 32188683 23407572, rowP 29360598 27873768, rowP 25283227 31238292, rowP 20361376 33167114, rowP 15083688 33468739, rowP 9974134 32113221, rowP 5539993 29235137, rowP 2221489 25120225, rowP 348085 20177015, rowP 105772 14896271, rowP 1518609 9802268, rowP 4446327 5400742, rowP 8598262 2128677, rowP 13562207 310926, rowP 18845340 127956, rowP 23923148 1597933, rowP 28291505 4574916, rowP 31516718 8763349, rowP 33278586 13747403, rowP 33402189 19032258, rowP 31875258 24093232, rowP 28849385 28427867, rowP 24624982 31605821, rowP 19621449 33311583]⟩
def rowsW_row35 : TRow := ⟨146, [rowP 32680337 22121905, rowP 30149134 26909677, rowP 26224574 30641645, rowP 21315597 32928936, rowP 15933721 33533214, rowP 10639736 32391514, rowP 5985278 29622801, rowP 2455342 25515575, rowP 417749 20497810, rowP 84815 15092359, rowP 1491233 9862470, rowP 4490453 5353099, rowP 8769956 2034123, rowP 13883818 251380, rowP 19299172 190633, rowP 24451738 1858211, rowP 28804617 5080353, rowP 31904238 9521310, rowP 33427620 14718334, rowP 33216027 20129893, rowP 31291506 25192103, rowP 27854594 29377480, rowP 23263416 32249907, rowP 17996374 33510076, rowP 12602296 33026678, rowP 7643246 30850082, rowP 3635957 27207091, rowP 997990 22477304, rowP 4221 17153568, rowP 758202 11790615, rowP 3181368 6947267, rowP 7021223 3128201, rowP 11877655 731366, rowP 17244622 6512, rowP 22562885 1029168, rowP 27278281 3692774, rowP 30899463 7719782, rowP 33049104 12690576, rowP 33503211 18087199, rowP 32214466 23347321, rowP 29317156 27922837, rowP 25113182 31336977, rowP 20040598 33233986, rowP 14627969 33416197, rowP 9439292 31864623, rowP 5015229 28740937, rowP 1816766 24370630, rowP 177186 19209087, rowP 267332 13794142, rowP 2077811 8690035, rowP 5419972 4428613, rowP 9945559 1453918, rowP 15183006 75914, rowP 20586571 438189, rowP 25593199 2502994, rowP 29681201 6055176, rowP 32424604 10724596, rowP 33537547 16024701, rowP 32904059 21403218, rowP 30590151 26299704, rowP 26836932 30203945, rowP 22035489 32709119, rowP 16686132 33554184, rowP 11346267 32651086]⟩
def rowsW_row36 : TRow := ⟨189, [rowP 32638097 22245984, rowP 29989188 27117368, rowP 25897061 30859239, rowP 20808722 33062851, rowP 15279999 33487491, rowP 9914825 32086774, rowP 5299269 29013707, rowP 1937514 24603979, rowP 196783 19339290, rowP 267226 13794731, rowP 2141148 8575965, rowP 5613851 4253068, rowP 10305991 1298255, rowP 15705019 34295, rowP 21221169 599260, rowP 26251881 2931433, rowP 30247622 6776060, rowP 32771915 11713169, rowP 33549016 17203453, rowP 32494039 22647176, rowP 29722225 27449690, rowP 25536354 31086390, rowP 20393673 33160018, rowP 14855946 33444060, rowP 9528090 31907488, rowP 4992097 28718152, rowP 1743459 24224440, rowP 137043 18917225, rowP 348327 13376245, rowP 2354231 8206772, rowP 5935639 3973498, rowP 10701333 1138845, rowP 16130731 12460, rowP 21630747 717383, rowP 26600585 3176613, rowP 30497361 7121513, rowP 32895408 12121160, rowP 33532774 17629414, rowP 32339836 23044578, rowP 29446905 27775122, rowP 25169992 31304303, rowP 19976289 33246608, rowP 14433133 33389869, rowP 9146035 31718436, rowP 4692533 28414888, rowP 1559110 23840093, rowP 88046 18493779, rowP 440034 12959955, rowP 2576625 7843113, rowP 6264426 3702192, rowP 11100598 989531, rowP 16556860 1447, rowP 22037192 845875, rowP 26942947 3430573, rowP 30738242 7473200, rowP 33008496 12532157, rowP 33505715 18054826, rowP 32175585 23437935, rowP 29163405 28093455, rowP 24798212 31512839, rowP 19556840 33322567, rowP 14011834 33324954, rowP 8768906 31519737, rowP 4400771 28104112]⟩
def rowsW_row37 : TRow := ⟨242, [rowP 32594888 22369729, rowP 29826017 27322535, rowP 25564539 31069098, rowP 20297911 33180864, rowP 14628562 33416274, rowP 9204991 31748401, rowP 4647579 28368026, rowP 1477634 23661820, rowP 57754 18168108, rowP 550354 12515296, rowP 2899088 7349991, rowP 6835292 3263033, rowP 11908718 721914, rowP 17539034 17305, rowP 23082208 1229803, rowP 27904176 4220714, rowP 31453371 8647920, rowP 33323811 14005007, rowP 33301545 19679197, rowP 31389119 25021440, rowP 27805289 29420655, rowP 22959997 32373632, rowP 17407477 33542589, rowP 11782865 32793814, rowP 6729538 30212957, rowP 2825530 26095233, rowP 517406 20911654, rowP 69185 15255151, rowP 1532136 9772751, rowP 4738918 5091568, rowP 9322718 1747064, rowP 14759213 121807, rowP 20426539 401703, rowP 25676432 2554736, rowP 29908375 6334629, rowP 32638291 11309012, rowP 33553915 16908884, rowP 32550511 22493695, rowP 29742855 27424618, rowP 25452105 31137622, rowP 20169066 33207989, rowP 14498044 33398899, rowP 9087729 31688512, rowP 4556987 28272475, rowP 1424074 23541536, rowP 47353 18036850, rowP 584302 12388078, rowP 2973501 7241365, rowP 6941658 3185424, rowP 12034871 684200, rowP 17670543 23800, rowP 23204031 1279763, rowP 28002378 4308426, rowP 31516718 8763349, rowP 33345058 14134951, rowP 33278262 19808792, rowP 31323968 25135861, rowP 27705723 29506815, rowP 22837405 32421674, rowP 17275883 33547019, rowP 11657319 32754125, rowP 6624403 30133689, rowP 2752832 25985453, rowP 485460 20783919]⟩
def rowsW_row38 : TRow := ⟨310, [rowP 32550714 22493133, rowP 29659660 27525127, rowP 25227191 31271107, rowP 19783661 33282859, rowP 13980403 33319671, rowP 8511791 31377138, rowP 4032156 27687689, rowP 1077498 22692776, rowP 1350 16990052, rowP 932473 11261862, rowP 3759459 6193597, rowP 8144050 2391687, rowP 13561620 311040, rowP 19363944 200611, rowP 24856760 2073612, rowP 29382838 5705935, rowP 32400624 10662963, rowP 33549031 16351576, rowP 32690651 22091118, rowP 29928189 27194838, rowP 25592182 31052065, rowP 20201443 33201272, rowP 14400987 33385301, rowP 8884852 31582133, rowP 4313058 28007521, rowP 1232630 23089175, rowP 12149 17415589, rowP 797648 11665620, rowP 3495141 6527265, rowP 7781867 2615342, rowP 13144907 397920, rowP 18942562 140321, rowP 24481127 1873366, rowP 29097902 5389693, rowP 32240476 10268564, rowP 33532834 15926211, rowP 32820343 21685682, rowP 30188252 26857844, rowP 25951499 30823834, rowP 20617021 33109113, rowP 14823100 33440241, rowP 9262995 31777598, rowP 4601984 28320123, rowP 1397768 23481511, rowP 33741 17840715, rowP 673110 12072668, rowP 3239374 6867531, rowP 7425474 2848113, rowP 12730532 495344, rowP 18519785 90741, rowP 24100536 1682715, rowP 28805034 5080781, rowP 32070374 9878355, rowP 33505851 15501393, rowP 32939707 21277087, rowP 30439682 26514360, rowP 26304910 30586561, rowP 21030126 33006440, rowP 15246472 33484453, rowP 9645974 31963406, rowP 4898747 28625294, rowP 1572807 23869531, rowP 66111 18265156, rowP 558939 12482745]⟩
def rowsW_row39 : TRow := ⟨395, [rowP 32505578 22616187, rowP 29490158 27725095, rowP 24885200 31465155, rowP 19266476 33368736, rowP 13336512 33197829, rowP 7836749 30973801, rowP 3454841 26974730, rowP 738670 21700633, rowP 27848 15810945, rowP 1411252 10042073, rowP 4715909 5115317, rowP 9528629 1646684, rowP 15247663 69868, rowP 21157940 582024, rowP 26520483 3119114, rowP 30664794 7363920, rowP 33072699 12785698, rowP 33443128 18706549, rowP 31729768 24386168, rowP 28146843 29114417, rowP 23142338 32300108, rowP 17341983 33544923, rowP 11471013 32693220, rowP 6263494 29851489, rowP 2370538 25375042, rowP 278893 19823582, rowP 250085 13891225, rowP 2287715 8319712, rowP 6137012 3805668, rowP 11316687 913496, rowP 17179108 4814, rowP 22991280 1193237, rowP 28026487 4330173, rowP 31655164 9023402, rowP 33423605 14686114, rowP 33110696 20610283, rowP 30755561 26055191, rowP 26652671 30340046, rowP 21315022 32929097, rowP 15409997 33498630, rowP 9675919 31977432, rowP 4829739 28555704, rowP 1477388 23661275, rowP 38023 17906111, rowP 691610 12009797, rowP 3356431 6709569, rowP 7699293 2668130, rowP 13177197 390793, rowP 19105221 162302, rowP 24742168 2011224, rowP 29383233 5706384, rowP 32448128 10785765, rowP 33553640 16614275, rowP 32561544 22463158, rowP 29595885 27601110, rowP 25027468 31385717, rowP 19427496 33343778, rowP 13496151 33230470, rowP 7975048 31059961, rowP 3554507 27103636, rowP 787243 21856167, rowP 19254 15973661, rowP 1346565 10191625, rowP 4603218 5233007]⟩
def rowsW_row40 : TRow := ⟨501, [rowP 32459481 22738886, rowP 29317553 27922390, rowP 24538757 31651134, rowP 18746860 33438412, rowP 12697869 33050934, rowP 7181348 30539276, rowP 2917359 26231281, rowP 462472 20689263, rowP 137119 14636613, rowP 1983769 8863372, rowP 5761381 4123111, rowP 10976871 1034567, rowP 16949469 884, rowP 22899583 1156985, rowP 28050555 4351968, rowP 31730039 9168795, rowP 33457757 14978737, rowP 33008193 21023431, rowP 30440029 26513873, rowP 26088482 30733407, rowP 20521552 33131265, rowP 14465880 33394457, rowP 8711903 31488630, rowP 4010677 27662548, rowP 975844 22415623, rowP 3537 16432727, rowP 1220667 10494797, rowP 4468367 5376899, rowP 9322718 1747064, rowP 15150092 79088, rowP 21189852 590690, rowP 26653637 3215089, rowP 30828271 7609729, rowP 33168846 13200985, rowP 33369850 19259040, rowP 31405047 24993146, rowP 27530899 29654842, rowP 22253092 32635644, rowP 16260529 33546473, rowP 10335407 32268441, rowP 5251124 28968367, rowP 1671320 24077004, rowP 63263 18232812, rowP 636848 12198623, rowP 3317206 6762071, rowP 7754476 2632777, rowP 13369468 349731, rowP 19429267 210936, rowP 25142898 2234508, rowP 29764572 6156314, rowP 32691029 11464447, rowP 33540285 17466047, rowP 32201486 23377734, rowP 28849385 28427867, rowP 23921525 31957262, rowP 18061131 33505232, rowP 12033150 32869724, rowP 6624403 30133689, rowP 2540885 25654257, rowP 315610 20016121, rowP 239038 13955217, rowP 2321166 8262662, rowP 6290216 3681498, rowP 11628116 809694]⟩
def rowsW_row41 : TRow := ⟨632, [rowP 32412428 22861220, rowP 29141886 28116964, rowP 24188049 31828944, rowP 18225321 33491819, rowP 12065451 32879211, rowP 6547028 30074518, rowP 2421318 25459564, rowP 249982 19662617, rowP 328623 13472859, rowP 2646533 7732948, rowP 6888158 3224300, rowP 12476054 560712, rowP 18649500 104797, rowP 24568057 1918623, rowP 29425989 5755260, rowP 32561950 11092398, rowP 33549016 17203453, rowP 32252813 23256480, rowP 28849801 28427437, rowP 23803257 32012363, rowP 17800207 33523214, rowP 11657889 32754308, rowP 6212503 29810320, rowP 2205370 25092040, rowP 182011 19241800, rowP 417881 13056038, rowP 2880870 7376867, rowP 7235671 2977436, rowP 12889434 456672, rowP 19072470 157745, rowP 24943035 2121351, rowP 29701927 6080169, rowP 32701281 11495255, rowP 33532774 17629414, rowP 32083207 23647557, rowP 28549922 28730389, rowP 23413930 32185947, rowP 17374433 33543799, rowP 11253632 32619090, rowP 5884798 29537710, rowP 1998830 24719148, rowP 124753 18819391, rowP 517701 12641618, rowP 3124178 7026855, rowP 7589344 2739481, rowP 13305324 363168, rowP 19493958 221422, rowP 25312742 2333540, rowP 29969521 6411983, rowP 32830333 11901522, rowP 33505715 18054826, rowP 31903721 24034199, rowP 28242443 29025625, rowP 23020318 32349584, rowP 16948273 33553559, rowP 10852941 32473646, rowP 5564124 29256861, rowP 1801829 24341129, rowP 78245 18395664, rowP 628017 12229869, rowP 3376299 6683137, rowP 7948948 2510587, rowP 13723455 280260, rowP 19913693 295787]⟩
def rowsW_row42 : TRow := ⟨794, [rowP 32364420 22983184, rowP 28963200 28308770, rowP 23833271 31998485, rowP 17702367 33528904, rowP 11440221 32682921, rowP 5935183 29580547, rowP 1968200 24661887, rowP 102031 18624704, rowP 601412 12325435, rowP 3395499 6657698, rowP 8087922 2425520, rowP 14013013 229280, rowP 20330235 380538, rowP 26143423 2857836, rowP 30627917 7309743, rowP 33147545 13104710, rowP 33344870 19420661, rowP 31191900 25361611, rowP 26994057 30084775, rowP 21346847 32920122, rowP 15051388 33465430, rowP 9000756 31643340, rowP 4053295 27712334, rowP 910856 22230068, rowP 19225 15974258, rowP 1504891 9832356, rowP 5157095 4675654, rowP 10457735 1235686, rowP 16654860 446, rowP 22869341 1145166, rowP 28219591 4507456, rowP 31946621 9610339, rowP 33521711 15729919, rowP 32721420 21998068, rowP 29659277 27525586, rowP 24769679 31528334, rowP 18746266 33438482, rowP 12443523 32985056, rowP 6755559 30232378, rowP 2489272 25570944, rowP 249880 19662028, rowP 355062 13343871, rowP 2789899 7512771, rowP 7208982 2995928, rowP 12985420 434105, rowP 19299763 190723, rowP 25256257 2300309, rowP 30009910 6463594, rowP 32886367 12089975, rowP 33477572 18381290, rowP 31699658 24445050, rowP 27804839 29421048, rowP 22345636 32603386, rowP 16096495 33540616, rowP 9943921 32099783, rowP 4760721 28485283, rowP 1282187 23209871, rowP 1784 17021921, rowP 1101152 10799256, rowP 4424333 5424627, rowP 9499899 1660481, rowP 15607829 40803, rowP 21881649 795359, rowP 27431351 3817109]⟩
def rowsW_row43 : TRow := ⟨991, [rowP 32315460 23104768, rowP 28781540 28497761, rowP 23474618 32159666, rowP 17178510 33549632, rowP 10823133 32462364, rowP 5347155 29058449, rowP 1559361 23840635, rowP 19197 17579576, rowP 954139 11200011, rowP 4226099 5644181, rowP 9351820 1732666, rowP 15574249 43183, rowP 21974352 825264, rowP 27606854 3963399, rowP 31639853 8994093, rowP 33477687 15174331, rowP 32848913 21591309, rowP 29846401 27297261, rowP 24913611 31449436, rowP 18779101 33434569, rowP 12348918 32959464, rowP 6572782 30094291, rowP 2303808 25262229, rowP 172511 19176956, rowP 493676 12737249, rowP 3219869 6894233, rowP 7948440 2510902, rowP 13980993 234661, rowP 20426539 401703, rowP 26333092 2987357, rowP 30828271 7609729, rowP 33248154 13586111, rowP 33235331 20033808, rowP 30791696 26000517, rowP 26278167 30604974, rowP 20361376 33167114, rowP 13915217 33308517, rowP 7891765 31008300, rowP 3180667 26606195, rowP 477736 20752382, rowP 182187 14311449, rowP 2337672 8234701, rowP 6625831 3419657, rowP 12413319 577482, rowP 18845340 127956, rowP 24971905 2137474, rowP 29888141 6309236, rowP 32867934 12027085, rowP 33471179 18446514, rowP 31608778 24619392, rowP 27555801 29634006, rowP 21910862 32749712, rowP 15507699 33506331, rowP 9292039 31792112, rowP 4181917 27860240, rowP 932080 22291440, rowP 22521 15908206, rowP 1587577 9653323, rowP 5396095 4450616, rowP 10885568 1068509, rowP 17245220 6528, rowP 23535748 1421526, rowP 28828063 5104510, rowP 32340505 10511517]⟩
def rowsW_row44 : TRow := ⟨1232, [rowP 32265553 23225966, rowP 28596948 28683890, rowP 23112285 32312397, rowP 16654262 33553981, rowP 10215130 32217876, rowP 4784239 28509371, rowP 1196024 22998264, rowP 1802 16531315, rowP 1385060 10102148, rowP 5133267 4698580, rowP 10670523 1150851, rowP 17146050 4054, rowP 23564907 1434392, rowP 28940860 5222099, rowP 32447914 10785206, rowP 33547223 17268964, rowP 32069882 23677166, rowP 28242879 29025217, rowP 22654219 32491407, rowP 16162579 33543169, rowP 9765376 32018905, rowP 4445516 28152811, rowP 1020376 22538898, rowP 16217 16039725, rowP 1587323 9653864, rowP 5492300 4362480, rowP 11131163 978574, rowP 17637521 22071, rowP 24011696 1639935, rowP 29274320 5583586, rowP 32616810 11247097, rowP 33525605 17760290, rowP 31861071 24122437, rowP 27878958 29356019, rowP 22191104 32656913, rowP 15671425 33517950, rowP 9321647 31806836, rowP 4117390 27786475, rowP 858268 22074582, rowP 45034 15548769, rowP 1802638 9211701, rowP 5861031 4037047, rowP 11596655 819873, rowP 18128253 54486, rowP 24452269 1858485, rowP 29597042 5954691, rowP 32772095 11713739, rowP 33489594 18250771, rowP 31639298 24561397, rowP 27505497 29676012, rowP 21723336 32808774, rowP 15181221 33478347, rowP 8884325 31581852, rowP 3800142 27410679, rowP 709839 21605714, rowP 88229 15058868, rowP 2030821 8776039, rowP 6239141 3722562, rowP 12066598 674885, rowP 18617824 101271, rowP 24886247 2089854, rowP 29908748 6335097, rowP 32913636 12184732, rowP 33439223 18739986]⟩
def rowsW_row45 : TRow := ⟨1533, [rowP 32214700 23346771, rowP 28409471 28867112, rowP 22746473 32456595, rowP 16130133 33541948, rowP 9617138 31949831, rowP 4247669 27934519, rowP 879273 22137291, rowP 49914 15484014, rowP 1892047 9037272, rowP 6111467 3826664, rowP 12034297 684369, rowP 18714612 112238, rowP 25085508 2201645, rowP 30129499 6618894, rowP 33041018 12658513, rowP 33355069 19355923, rowP 31021497 25641493, rowP 26412993 30511362, rowP 20265573 33187771, rowP 13561033 33243276, rowP 7370145 30669012, rowP 2681645 25876110, rowP 244328 19630037, rowP 447452 12928345, rowP 3258578 6841350, rowP 8228745 2341197, rowP 14564175 146598, rowP 21253046 608050, rowP 27227090 3651854, rowP 31532199 8791890, rowP 33480813 15207250, rowP 32761721 21873346, rowP 29489768 27725548, rowP 24187513 31829208, rowP 17701770 33528937, rowP 11068368 32553275, rowP 5346718 29058042, rowP 1450614 23601457, rowP 2299 17054983, rowP 1233080 10464148, rowP 4946391 4881562, rowP 10549185 1198814, rowP 17146648 4067, rowP 23685109 1488135, rowP 29120322 5413998, rowP 32584236 11154664, rowP 33523635 17793298, rowP 31788489 24269656, rowP 27655915 29549407, rowP 21785921 32789331, rowP 15115995 33471985, rowP 8711379 31488342, rowP 3594946 27155209, rowP 583833 21164621, rowP 158940 14473328, rowP 2388127 8149985, rowP 6915373 3204484, rowP 13017638 426663, rowP 19720340 260164, rowP 25953001 2731578, rowP 30720210 7446199, rowP 33260605 13651062, rowP 33168464 20355198, rowP 30458501 26487901]⟩
def rowsW_row46 : TRow := ⟨1897, [rowP 32162905 23467174, rowP 28219154 29047383, rowP 22377381 32592181, rowP 15606637 33513545, rowP 9030071 31658638, rowP 3738624 27335156, rowP 610058 21260293, rowP 163347 14441763, rowP 2472593 8010645, rowP 7154732 3033752, rowP 13433078 336664, rowP 20266158 366784, rowP 26520483 3119114, rowP 31158565 8137091, rowP 33411027 14588316, rowP 32904224 21402643, rowP 29722225 27449690, rowP 24392869 31726356, rowP 17800207 33523214, rowP 11037848 32542197, rowP 5227552 28946038, rowP 1333148 23331279, rowP 651 16629313, rowP 1451101 9951881, rowP 5443891 4406656, rowP 11316687 913496, rowP 18095291 51856, rowP 24655249 1964668, rowP 29908375 6334629, rowP 32983267 12436837, rowP 33369850 19259040, rowP 31003999 25669550, rowP 26278167 30604974, rowP 19976289 33246608, rowP 13143739 33156252, rowP 6913922 30348892, rowP 2320256 25290223, rowP 124753 18819391, rowP 691610 12009797, rowP 3926794 5991037, rowP 9293644 1761519, rowP 15901891 22849, rowP 22655339 1063443, rowP 28433707 4710684, rowP 32278462 10359556, rowP 33551824 17073009, rowP 32042565 23737394, rowP 28001045 29247205, rowP 22097683 32688457, rowP 15311746 33490305, rowP 8768906 31519737, rowP 3554507 27103636, rowP 533531 20974558, rowP 207105 14149213, rowP 2629377 7759808, rowP 7398534 2866237, rowP 13723455 280260, rowP 20554943 430847, rowP 26759770 3293018, rowP 31308661 8391987, rowP 33447034 14881922, rowP 32820168 21686254, rowP 29532050 27676260, rowP 24128122 31858301]⟩
def rowsW_row47 : TRow := ⟨2335, [rowP 32110170 23587170, rowP 28026044 29224658, rowP 22005214 32719079, rowP 15084283 33468799, rowP 8454823 31344740, rowP 3258224 26712599, rowP 389181 20369890, rowP 341656 13408632, rowP 3123830 7027341, rowP 8256699 2324680, rowP 14856540 110303, rowP 21787062 765457, rowP 27855043 4177345, rowP 32015760 9758546, rowP 33552868 16548146, rowP 32201722 23377184, rowP 28194948 29069911, rowP 22222391 32646212, rowP 15312342 33490358, rowP 8654498 31457013, rowP 3395138 26896256, rowP 439762 20593311, rowP 297194 13633351, rowP 2991982 7214669, rowP 8060164 2442363, rowP 14629155 138081, rowP 21567977 698547, rowP 27681976 4027267, rowP 31918510 9551138, rowP 33548176 16319118, rowP 32290397 23165969, rowP 28361724 28912871, rowP 22438553 32570386, rowP 15540673 33508801, rowP 8855688 31566549, rowP 3534547 27078027, rowP 493388 20816021, rowP 255805 13858657, rowP 2862703 7403778, rowP 7865254 2562719, rowP 14402171 168960, rowP 21347998 634634, rowP 27506876 3879566, rowP 31818436 9345078, rowP 33540358 16090176, rowP 32376181 22953562, rowP 28526340 28753570, rowP 22653659 32491616, rowP 15769235 33524124, rowP 9058355 31673328, rowP 3676425 27257877, rowP 550051 21037978, rowP 217497 14084506, rowP 2736019 7594636, rowP 7672005 2685725, rowP 14175629 202936, rowP 21127167 573731, rowP 27329776 3734270, rowP 31715558 9140404, rowP 33529415 15861363, rowP 32459056 22740004, rowP 28688765 28592035, rowP 22867670 32409916, rowP 15997985 33536326]⟩
def rowsW_row48 : TRow := ⟨2859, [rowP 32056500 23706749, rowP 27830187 29398895, rowP 21630175 32837221, rowP 14563582 33407754, rowP 7892272 31008616, rowP 2807523 26068215, rowP 217305 19468745, rowP 584145 12388655, rowP 3842540 6092220, rowP 9410645 1703775, rowP 16294178 6955, rowP 23263967 1304755, rowP 29075434 5365432, rowP 32690840 11463880, rowP 33464593 18511117, rowP 31258525 25248735, rowP 26466568 30473617, rowP 19944410 33252769, rowP 12856694 33089925, rowP 6469055 30014164, rowP 1922117 24574716, rowP 27814 17742889, rowP 1124408 10738625, rowP 5016081 4812655, rowP 11007910 1023166, rowP 18029948 46835, rowP 24828288 2058004, rowP 30188971 6697543, rowP 33154751 13136983, rowP 33196039 20226449, rowP 30305461 26699995, rowP 24999180 31401656, rowP 18224725 33491871, rowP 11191792 32597393, rowP 5156233 28877949, rowP 1195802 22997708, rowP 17703 16006691, rowP 1832305 9153265, rowP 6315580 3661227, rowP 12666962 511276, rowP 19752301 265891, rowP 26306386 2968889, rowP 31158873 8137603, rowP 33443266 14849070, rowP 32751646 21904841, rowP 29207515 28044985, rowP 23443738 32173074, rowP 16489538 33551965, rowP 9586708 31935434, rowP 3967867 27612140, rowP 636358 21354082, rowP 187079 14278746, rowP 2700256 7649554, rowP 7727119 2650265, rowP 14370033 173588, rowP 21442791 661776, rowP 27682430 4027656, rowP 31974754 9670191, rowP 33553293 16581808, rowP 32136173 23528318, rowP 27976445 29269302, rowP 21816900 32779608, rowP 14757432 33432408, rowP 8058631 31111136]⟩
def rowsW_row49 : TRow := ⟨3485, [rowP 32001897 23825906, rowP 27631632 29570050, rowP 21252470 32946541, rowP 14045043 33330469, rowP 7343278 30650780, rowP 2387512 25403420, rowP 94942 18559552, rowP 889869 11385816, rowP 4625170 5209901, rowP 10609529 1174824, rowP 17735382 27383, rowP 24683901 1979942, rowP 30169078 6671129, rowP 33175736 13232714, rowP 33147414 20450304, rowP 30089353 26988091, rowP 24567528 31636085, rowP 17603899 33534052, rowP 10487271 32330722, rowP 4534763 28248804, rowP 848046 22043764, rowP 109444 14864010, rowP 2455654 8038345, rowP 7452449 2830040, rowP 14175038 203029, rowP 21379230 643510, rowP 27731697 4069961, rowP 32056747 9848226, rowP 33553915 16908884, rowP 31946110 23945173, rowP 27530899 29654842, rowP 21125435 32981165, rowP 13915217 33308517, rowP 7234688 30576315, rowP 2320256 25290223, rowP 81468 18428574, rowP 932670 11261297, rowP 4716325 5114887, rowP 10732167 1126900, rowP 17866806 35418, rowP 24799787 2042450, rowP 30247979 6776540, rowP 33203049 13361520, rowP 33118083 20578665, rowP 30008807 27092251, rowP 24450674 31696767, rowP 17472365 33540024, rowP 10365400 32280879, rowP 4445111 28152371, rowP 807204 21918589, rowP 124972 14733259, rowP 2524678 7926218, rowP 7562194 2757288, rowP 14305194 183118, rowP 21505707 680124, rowP 27831087 4156324, rowP 32110656 9968354, rowP 33552365 17040544, rowP 31889388 24063999, rowP 27429504 29738841, rowP 20998131 33014791, rowP 13785566 33285547, rowP 7126685 30500999, rowP 2253891 25176502]⟩
def rowsW_row50 : TRow := ⟨4228, [rowP 31946365 23944633, rowP 27430428 29738082, rowP 20872307 33046979, rowP 13529172 33237021, rowP 6808676 30271777, rowP 1999113 24719674, rowP 22459 17645031, rowP 1257632 10404030, rowP 5467853 4384746, rowP 11846039 741054, rowP 19169514 171437, rowP 26034393 2785088, rowP 31124705 8080980, rowP 33464655 15043909, rowP 32605682 22339107, rowP 28712449 28568110, rowP 22531274 32536841, rowP 15247067 33484508, rowP 8256184 31229447, rowP 2898752 26203945, rowP 201772 19371373, rowP 682245 12041510, rowP 4248066 5619465, rowP 10215680 1336321, rowP 17441117 13140, rowP 24539287 1903573, rowP 30149495 6645230, rowP 33196285 13329152, rowP 33095598 20674056, rowP 29866736 27271949, rowP 24128660 31858039, rowP 16981338 33553190, rowP 9794887 32032446, rowP 3946923 27587329, rowP 558480 21069953, rowP 279111 13729673, rowP 3162369 6973597, rowP 8655545 2096839, rowP 15705616 34257, rowP 22961108 1181240, rowP 29031171 5317916, rowP 32752194 11651298, rowP 33410871 18967300, rowP 30880936 25863471, rowP 25647368 31017839, rowP 18713424 33442331, rowP 11408315 32672180, rowP 5132406 28855021, rowP 1088764 22722590, rowP 52543 15450452, rowP 2222381 8432650, rowP 7182329 3014471, rowP 13981582 234561, rowP 21316748 625819, rowP 27781702 4113241, rowP 32137136 10028302, rowP 33548127 17237106, rowP 31744195 24357750, rowP 27071147 30025233, rowP 20424788 33153118, rowP 13079204 33141802, rowP 6442514 29993453, rowP 1786950 24311599, rowP 4966 17185430]⟩
def rowsW_row51 : TRow := ⟨5101, [rowP 31889908 24062922, rowP 27226622 29902949, rowP 20489895 33138480, rowP 13016473 33127500, rowP 6289283 29872186, rowP 1643179 24018480, rowP 72 16727914, rowP 1685998 9447131, rowP 6366425 3620832, rowP 13112631 405111, rowP 20585989 438053, rowP 27303583 3713121, rowP 31932466 9580455, rowP 33554142 16875818, rowP 31846827 24151616, rowP 27149299 29964135, rowP 20393673 33160018, rowP 12920445 33105115, rowP 6212503 29810320, rowP 1600882 23929410, rowP 651 16629313, rowP 1729339 9358564, rowP 6443927 3559873, rowP 13208916 383857, rowP 20681951 460720, rowP 27380181 3775212, rowP 31974501 9669649, rowP 33553272 16974417, rowP 31803227 24240055, rowP 27071619 30024866, rowP 20297326 33180989, rowP 12824550 33082166, rowP 6136088 29748005, rowP 1559110 23840093, rowP 1810 16530717, rowP 1773200 9270253, rowP 6521786 3499371, rowP 13305324 363168, rowP 20777778 483951, rowP 27456413 3837752, rowP 32016010 9759089, rowP 33551824 17073009, rowP 31759107 24328236, rowP 26993582 30085139, rowP 20200858 33201394, rowP 12728791 33058654, rowP 6060040 29685241, rowP 1517863 23750532, rowP 3549 16432130, rowP 1817578 9182202, rowP 6599999 3439328, rowP 13401852 343047, rowP 20873467 507744, rowP 27532276 3900739, rowP 32056994 9848771, rowP 33549796 17171591, rowP 31714469 24416157, rowP 26915193 30144952, rowP 20104271 33221232, rowP 12633173 33034580, rowP 5984363 29622032, rowP 1477143 23660729, rowP 5867 16333554, rowP 1862474 9094413]⟩
def rowsW_row52 : TRow := ⟨6144, [rowP 31832527 24180766, rowP 27020265 30064612, rowP 20105443 33220995, rowP 12507446 33002013, rowP 5785891 29452616, rowP 1320493 23301378, rowP 27848 15810945, rowP 2173296 8518856, rowP 7316446 2921935, rowP 14401579 169045, rowP 21974352 825264, rowP 28480324 4755892, rowP 32584035 11154100, rowP 33443128 18706549, rowP 30881260 25862968, rowP 25424297 31154383, rowP 18192374 33494641, rowP 10669966 32403363, rowP 4401174 28104553, rowP 672775 21480615, rowP 250085 13891225, rowP 3219869 6894233, rowP 8972529 1925891, rowP 16327233 6035, rowP 23774303 1528749, rowP 29785102 6181469, rowP 33125813 13009145, rowP 33110696 20610283, rowP 29742855 27424618, rowP 23713597 32053393, rowP 16260529 33546473, rowP 8913519 31597379, rowP 3180667 26606195, rowP 238737 19597446, rowP 691610 12009797, rowP 4446327 5400742, rowP 10732167 1126900, rowP 18258857 65551, rowP 25481414 2434555, rowP 30917287 7747633, rowP 33450670 14914187, rowP 32561544 22463158, rowP 28432417 28844993, rowP 21910862 32749712, rowP 14335539 33375806, rowP 7261411 30594757, rowP 2140564 24977423, rowP 24138 17676858, rowP 1346565 10191625, rowP 5836395 4058197, rowP 12572014 535564, rowP 20170822 346804, rowP 27073035 3530666, rowP 31861856 9433606, rowP 33554299 16843947, rowP 31802961 24240590, rowP 26967333 30105249, rowP 20040012 33234103, rowP 12442945 32984901, rowP 5735562 29408797, rowP 1294665 23239847, rowP 31824 15744332, rowP 2206259 8460834, rowP 7371630 2884414]⟩
def rowsW_row53 : TRow := ⟨7360, [rowP 31774228 24298159, rowP 26811408 30223031, rowP 19719163 33294477, rowP 12002588 32860683, rowP 5299269 29013707, rowP 1031763 22569943, rowP 105705 14896865, rowP 2717621 7622829, rowP 8313219 2291507, rowP 15705019 34295, rowP 23324357 1330212, rowP 29554281 5904241, rowP 33072699 12785698, rowP 33132941 20514222, rowP 29722225 27449690, rowP 23564360 32120280, rowP 15966150 33534815, rowP 8540062 31393107, rowP 2862035 26149661, rowP 137043 18917225, rowP 943375 11230644, rowP 5109913 4721137, rowP 11752448 770133, rowP 19461323 216100, rowP 26600585 3176613, rowP 31655164 9023402, rowP 33552393 16515680, rowP 31889648 24063460, rowP 27019792 30064977, rowP 19976289 33246608, rowP 12253889 32933159, rowP 5491415 29191147, rowP 1123977 22814691, rowP 78419 15156981, rowP 2576625 7843113, rowP 8088434 2425210, rowP 15444148 53044, rowP 23082762 1230027, rowP 29383233 5706384, rowP 33008496 12532157, rowP 33189209 20258803, rowP 29887022 27246597, rowP 23802715 32012613, rowP 16227478 33545422, rowP 8768906 31519737, rowP 3009831 26365442, rowP 172425 19176364, rowP 858835 11478147, rowP 4923391 4904481, rowP 11503528 850408, rowP 19202830 176271, rowP 26387375 3025132, rowP 31532484 8792416, rowP 33546277 16254208, rowP 32001395 23826991, rowP 27225686 29903694, rowP 20232637 33194738, rowP 12506290 33001708, rowP 5686304 29365570, rowP 1219996 23057971, rowP 55190 15417491, rowP 2439079 8065567, rowP 7865760 2562401, rowP 15183602 75857]⟩
def rowsW_row54 : TRow := ⟨8773, [rowP 31715014 24415092, rowP 26600100 30378168, rowP 19331267 33358886, rowP 11502393 32703647, rowP 4830159 28556129, rowP 777623 21825782, rowP 233409 13988407, rowP 3316849 6762550, rowP 9351820 1732666, rowP 17015000 1685, rowP 24626039 1949169, rowP 30516022 7148084, rowP 33393419 14458433, rowP 32627287 22277234, rowP 28385620 28890015, rowP 21598512 32846754, rowP 13754211 33279834, rowP 6572782 30094291, rowP 1628936 23988638, rowP 6740 16301695, rowP 2061901 8719022, rowP 7343772 2903315, rowP 14694168 129817, rowP 22501326 1006688, rowP 29053325 5341652, rowP 32913473 12184157, rowP 33235331 20033808, rowP 29948326 27169368, rowP 23773216 32026181, rowP 16064054 33539267, rowP 8511270 31376843, rowP 2771008 26013076, rowP 101966 18624109, rowP 1089400 10830164, rowP 5516791 4340262, rowP 12413319 577482, rowP 20266743 366909, rowP 27354999 3754717, rowP 32123804 9998042, rowP 33527476 17727875, rowP 31258223 25249251, rowP 25813638 30912917, rowP 18387585 33476967, rowP 10608417 32379167, rowP 4181917 27860240, rowP 517259 20911075, rowP 418014 13055455, rowP 3905944 6015926, rowP 10216231 1336087, rowP 17965182 42111, rowP 25453640 2417737, rowP 31039570 7942047, rowP 33498113 15403694, rowP 32290170 23166521, rowP 27680613 29528329, rowP 20680206 33094128, rowP 12823969 33082025, rowP 5834582 29494674, rowP 1244649 23118694, rowP 60629 15352181, rowP 2542151 7898144, rowP 8145075 2391072, rowP 15640818 38530, rowP 23385745 1356375]⟩
def rowsW_row55 : TRow := ⟨10416, [rowP 31654888 24531559, rowP 26386395 30529984, rowP 18941969 33414187, rowP 11007348 32531060, rowP 4379276 28080581, rowP 558633 21070530, rowP 410579 13088288, rowP 3968640 5941378, rowP 10427116 1248171, rowP 18323530 71411, rowP 25869791 2677569, rowP 31357100 8476496, rowP 33542892 16155065, rowP 31932209 23974516, rowP 26889781 30164187, rowP 19557429 33322468, rowP 11595518 32734188, rowP 4806966 28532559, rowP 728997 21669012, rowP 285039 13697750, rowP 3575624 6423813, rowP 9855620 1494333, rowP 17702964 25560, rowP 25340679 2350086, rowP 31039256 7941539, rowP 33508289 15533771, rowP 32188683 23407572, rowP 27379255 29779974, rowP 20169066 33207989, rowP 12190815 32915366, rowP 5251124 28968367, rowP 921438 22260764, rowP 182187 14311449, rowP 3200768 6920489, rowP 9293644 1761519, rowP 17081125 2752, rowP 24799787 2042450, rowP 30701792 7418736, rowP 33450670 14914187, rowP 32423957 22831508, rowP 27854145 29377875, rowP 20776036 33070908, rowP 12792421 33074344, rowP 5711137 29387405, rowP 1135691 22844973, rowP 102163 14928539, rowP 2844589 7430725, rowP 8741964 2049361, rowP 16458868 3020, rowP 24247859 1755083, rowP 30345174 6908807, rowP 33370115 14297165, rowP 32637707 22247114, rowP 28313797 28958442, rowP 21377505 32911412, rowP 13399509 33210903, rowP 6186372 29789095, rowP 1371460 23420835, rowP 45078 15548172, rowP 2507575 7953818, rowP 8201337 2357462, rowP 15837048 26363, rowP 23685654 1488381, rowP 29969891 6412453]⟩
def rowsW_row56 : TRow := ⟨12308, [rowP 31593853 24647553, rowP 26170344 30678443, rowP 18551481 33460349, rowP 10517938 32343089, rowP 3947308 27587787, rowP 375272 20305847, rowP 636685 12199199, rowP 4670447 5162520, rowP 11533793 840418, rowP 19622627 243051, rowP 27046434 3510033, rowP 32070128 9877810, rowP 33519576 17858109, rowP 31056015 25585783, rowP 25255225 31254727, rowP 17472962 33539999, rowP 9528090 31907488, rowP 3277477 26738744, rowP 182011 19241800, rowP 965162 11168835, rowP 5443891 4406656, rowP 12571435 535713, rowP 20681951 460720, rowP 27879855 4199204, rowP 32482860 10877409, rowP 33415156 18934512, rowP 30458847 26487413, rowP 24304879 31770856, rowP 16391553 33549998, rowP 8568363 31409021, rowP 2663739 25848310, rowP 57704 18167512, rowP 1359339 10161775, rowP 6264426 3702192, rowP 13626553 298493, rowP 21725050 746186, rowP 28667143 4940637, rowP 32830333 11901522, rowP 33241603 20001951, rowP 29804831 27348697, rowP 23323256 32224686, rowP 15311746 33490305, rowP 7642744 30849757, rowP 2108643 24920186, rowP 2868 17087448, rowP 1817578 9182202, rowP 7128642 3052056, rowP 14694761 129742, rowP 22747590 1098261, rowP 29405028 5731252, rowP 33111105 12945895, rowP 32999640 21055991, rowP 29096684 28166055, rowP 22314433 32614330, rowP 14238028 33361169, rowP 6755080 30232020, rowP 1614496 23958227, rowP 17730 16006094, rowP 2337976 8234187, rowP 8032948 2458949, rowP 15771623 30163, rowP 23745323 1515484, rowP 30090444 6567763, rowP 33324009 14006186]⟩
def rowsW_row57 : TRow := ⟨14472, [rowP 31531915 24763067, rowP 25952000 30823507, rowP 18160018 33497348, rowP 10034640 32139919, rowP 3534914 27078499, rowP 227945 19533411, rowP 911050 11323797, rowP 5419532 4429018, rowP 12666382 511422, rowP 20904366 515555, rowP 28147282 4440419, rowP 32648844 11339718, rowP 33323713 19550014, rowP 30009175 27091780, rowP 23504375 32146676, rowP 15377638 33495952, rowP 7588344 30814295, rowP 2014511 24748260, rowP 8 16760383, rowP 2030536 8776565, rowP 7616529 2721726, rowP 15411188 55704, rowP 23535201 1421285, rowP 30029845 6489223, rowP 33329243 14037625, rowP 32637902 22246549, rowP 28122505 29136802, rowP 20871727 33047125, rowP 12633752 33034727, rowP 5394777 29102599, rowP 900139 22198786, rowP 233509 13987818, rowP 3555611 6449381, rowP 10065480 1401014, rowP 18193566 59891, rowP 25980166 2749362, rowP 31547909 8820987, rowP 33554398 16810880, rowP 31515861 24792657, rowP 25923796 30841889, rowP 18126465 33500089, rowP 10003827 32126358, rowP 3514271 27051906, rowP 222448 19500198, rowP 922025 11291972, rowP 5444332 4406252, rowP 12699029 503206, rowP 20936988 523869, rowP 28172014 4463259, rowP 32659723 11371577, rowP 33318115 19583210, rowP 29988451 27118310, rowP 23473521 32160143, rowP 15344094 33493110, rowP 7560196 30795829, rowP 1998547 24718621, rowP 75 16726718, rowP 2046619 8746991, rowP 7644750 2703372, rowP 15444744 52997, rowP 23566001 1434876, rowP 30050462 6515836, rowP 33334707 14070843, rowP 32626895 22278364]⟩
def rowsW_row58 : TRow := ⟨16933, [rowP 31469076 24878093, rowP 25731415 30965143, rowP 17767796 33525162, rowP 9557925 31921747, rowP 3142725 26553495, rowP 116974 18754921, rowP 1232855 10464702, rowP 6212967 3743734, rowP 13819286 262809, rowP 22160928 887262, rowP 29164212 5461859, rowP 33088166 12849383, rowP 32957319 21213341, rowP 28804200 28474507, rowP 21661247 32827798, rowP 13304154 33191015, rowP 5810443 29473864, rowP 1043003 22600404, rowP 186990 14279337, rowP 3455204 6579226, rowP 10035187 1414272, rowP 18291196 68450, rowP 26170839 2876323, rowP 31715286 9139871, rowP 33546221 17302016, rowP 31208487 25333698, rowP 25283227 31238292, rowP 17243427 33547953, rowP 9087729 31688512, rowP 2843590 26122217, rowP 63263 18232812, rowP 1437920 9981555, rowP 6625831 3419657, rowP 14337313 178365, rowP 22655339 1063443, rowP 29512101 5854868, rowP 33203049 13361520, rowP 32810637 21717293, rowP 28432417 28844993, rowP 21156786 32972719, rowP 12792421 33074344, rowP 5418652 29124604, rowP 868550 22105380, rowP 273244 13761608, rowP 3780722 6167497, rowP 10519047 1210896, rowP 18813114 123985, rowP 26601070 3176963, rowP 31946876 9610880, rowP 33521599 17826302, rowP 30933773 25780929, rowP 24826715 31497288, rowP 16718601 33554329, rowP 8625059 31440684, rowP 2558091 25681792, rowP 25910 17709278, rowP 1657999 9505059, rowP 7048630 3108653, rowP 14857728 110166, rowP 23143998 1255004, rowP 29847526 6258567, rowP 33301856 13877000, rowP 32648263 22216409, rowP 28049227 29203669]⟩
def rowsW_row59 : TRow := ⟨19710, [rowP 31405340 24992625, rowP 25508645 31103315, rowP 17375030 33543777, rowP 9088260 31688786, rowP 2771337 26013575, rowP 42603 17972086, rowP 1601137 9624480, rowP 7047656 3109346, rowP 14986808 95806, rowP 23384646 1355904, rowP 30089716 6566814, rowP 33384235 14393544, rowP 32424173 22830950, rowP 27455491 29717440, rowP 19751124 33288752, rowP 11284866 32629946, rowP 4225703 27909803, rowP 382132 20337583, rowP 738845 11853227, rowP 5204456 4630356, rowP 12634911 519409, rowP 21126589 573576, rowP 28503995 4778982, rowP 32877097 12058234, rowP 33125544 20546451, rowP 29185685 28069021, rowP 22066880 32698724, rowP 13592906 33249469, rowP 5934726 29580161, rowP 1054302 22630844, rowP 201957 14181876, rowP 3596055 6397813, rowP 10367057 1272866, rowP 18780288 120005, rowP 26680348 3234582, rowP 32043309 9818669, rowP 33495223 18185477, rowP 30664123 26191501, rowP 24275313 31785663, rowP 15965553 33534786, rowP 7863734 30990759, rowP 2045475 24805340, rowP 1365 16563183, rowP 2255088 8375859, rowP 8229259 2340892, rowP 16393346 4392, rowP 24655777 1964949, rowP 30899786 7720285, rowP 33525710 15795932, rowP 31860809 24122975, rowP 26331617 30568096, rowP 18354668 33480108, rowP 9973588 32112978, rowP 3335540 26816954, rowP 141139 18948832, rowP 1208761 10524360, rowP 6264892 3701818, rowP 14014192 229083, rowP 22471357 995842, rowP 29469729 5805658, rowP 33216385 13426295, rowP 32751463 21905410, rowP 28194072 29070725, rowP 20711777 33086544]⟩
def rowsW_row60 : TRow := ⟨22820, [rowP 31340711 25106655, rowP 25283743 31237989, rowP 16981936 33553182, rowP 8626104 31441265, rowP 2421318 25459564, rowP 4996 17186625, rowP 2014795 8805645, rowP 7920339 2528331, rowP 16163177 11240, rowP 24568057 1918623, rowP 30916965 7747130, rowP 33534450 15958640, rowP 31729768 24386168, rowP 25979166 30805725, rowP 17800207 33523214, rowP 9351284 31821501, rowP 2862035 26149661, rowP 44947 18004470, rowP 1643437 9535412, rowP 7235671 2977436, rowP 15345881 61168, rowP 23833814 1556197, rowP 30459539 7067993, rowP 33474553 15142013, rowP 32083207 23647557, rowP 26652671 30340046, rowP 18616041 33453357, rowP 10094153 32165901, rowP 3335898 26817433, rowP 124753 18819391, rowP 1308127 10282428, rowP 6573731 3459412, rowP 14531994 150912, rowP 23082762 1230027, rowP 29969521 6411983, rowP 33374884 14329282, rowP 32400188 22892581, rowP 27302652 29842060, rowP 19427496 33343778, rowP 10852941 32473646, rowP 3841778 27461290, rowP 244226 19629448, rowP 1009664 11044914, rowP 5936095 3973111, rowP 13723455 280260, rowP 22316690 940890, rowP 29448080 5780663, rowP 33235679 13522382, rowP 32679956 22123039, rowP 27927563 29312954, rowP 20232637 33194738, rowP 11625840 32744003, rowP 4378470 28079697, rowP 403080 20432711, rowP 748758 11821055, rowP 5324283 4517309, rowP 12922190 448904, rowP 21537424 689475, rowP 28896457 5175537, rowP 33057271 12723235, rowP 32921844 21340762, rowP 28525913 28753988, rowP 21029548 33006591, rowP 12411009 32976327]⟩
def rowsW_row61 : TRow := ⟨26423, [rowP 31275194 25220177, rowP 25056764 31369133, rowP 16588729 33553373, rowP 8171906 31179425, rowP 2093201 24892306, rowP 4235 16400266, rowP 2472593 8010645, rowP 8827608 2002957, rowP 17342581 9528, rowP 25703940 2571986, rowP 31639853 8994093, rowP 33537493 17530925, rowP 30881260 25862968, rowP 24392869 31726356, rowP 15835257 33527967, rowP 7533582 30778294, rowP 1743459 24224440, rowP 38103 15647127, rowP 2880870 7376867, rowP 9499361 1660741, rowP 18095291 51856, rowP 26333092 2987357, rowP 31974501 9669649, rowP 33486711 18283112, rowP 30458847 26487413, rowP 23713597 32053393, rowP 15083688 33468739, rowP 6913922 30348892, rowP 1424074 23541536, rowP 105772 14896271, rowP 3317206 6762071, rowP 10185810 1349048, rowP 18845340 127956, rowP 26942947 3430573, rowP 32278462 10359556, rowP 33402189 19032258, rowP 30008807 27092251, rowP 23020318 32349584, rowP 14335539 33375806, rowP 6314178 29892086, rowP 1135691 22844973, rowP 207105 14149213, rowP 3780722 6167497, rowP 10885568 1068509, rowP 19591213 237675, rowP 27532276 3900739, rowP 32551122 11062423, rowP 33284098 19776851, rowP 29532050 27676260, rowP 22314433 32614330, rowP 13592319 33249356, rowP 5735562 29408797, rowP 878891 22136158, rowP 341896 13407461, rowP 4270480 5594347, rowP 11597223 819689, rowP 20331403 380791, rowP 28099888 4396906, rowP 32791931 11776828, rowP 33132675 20515388, rowP 29029537 28238262, rowP 21597367 32847098, rowP 12855531 33089645, rowP 5179241 28900003]⟩
def rowsW_row62 : TRow := ⟨30609, [rowP 31208791 25333184, rowP 24827764 31496714, rowP 16195625 33544348, rowP 7726112 30903521, rowP 1787487 24312667, rowP 40322 15614734, rowP 2973161 7241857, rowP 9765919 1535277, rowP 18519190 90679, rowP 26785367 3312006, rowP 32253043 10298502, rowP 33393337 19096590, rowP 29887395 27246130, rowP 22715558 32468330, rowP 13883229 33302948, rowP 5860123 29516606, rowP 889677 22168049, rowP 361737 13312096, rowP 4423928 5425067, rowP 11940371 712350, rowP 20809303 491724, rowP 28550774 4824881, rowP 33000097 12500175, rowP 32913145 21371424, rowP 28314231 28958031, rowP 20489312 33138613, rowP 11626409 32744187, rowP 4203785 27885043, rowP 296970 19919905, rowP 998396 11076002, rowP 6111928 3826284, rowP 14207710 197933, rowP 23021983 1205515, rowP 30090080 6567289, rowP 33435607 14783983, rowP 32123079 23558030, rowP 26519509 30436011, rowP 18191779 33494691, rowP 9468505 31878796, rowP 2788908 26040165, rowP 20751 17611409, rowP 1938072 8949394, rowP 8004745 2476211, rowP 16524394 1905, rowP 25114738 2218346, rowP 31373727 8505768, rowP 33551208 17106070, rowP 31038311 25614417, rowP 24537696 31651687, rowP 15867080 33529727, rowP 7450958 30723394, rowP 1642663 24017402, rowP 66323 15286893, rowP 3162718 6973112, rowP 10066028 1400775, rowP 18845933 128030, rowP 27047379 3510765, rowP 32377061 10603093, rowP 33344681 19421842, rowP 29679672 27501095, rowP 22406851 32581714, rowP 13559860 33243047, rowP 5612512 29300169, rowP 787062 21855597]⟩
def rowsW_row63 : TRow := ⟨35272, [rowP 31141508 25445668, rowP 24596798 31620702, rowP 15802841 33526113, rowP 7289156 30613823, rowP 1504643 23721531, rowP 113177 14831757, rowP 3515003 6501579, rowP 10731610 1127116, rowP 19687192 254292, rowP 27805740 4134169, rowP 32752012 11650729, rowP 33103247 20641886, rowP 28758416 28521398, rowP 20967278 33022780, rowP 11970898 32851241, rowP 4357021 28056123, rowP 315725 20016708, rowP 1009459 11045476, rowP 6238676 3722938, rowP 14499229 155370, rowP 23415028 1368957, rowP 30421508 7014620, rowP 33503304 15468424, rowP 31773960 24298693, rowP 25730910 30965462, rowP 17112393 33551083, rowP 8397464 31311821, rowP 2092912 24891783, rowP 12195 16137647, rowP 2753816 7567479, rowP 9529169 1646426, rowP 18389370 77637, rowP 26785847 3312362, rowP 32303412 10420157, rowP 33354978 19356514, rowP 29638068 27550955, rowP 22221826 32646406, rowP 13239480 33177197, rowP 5274739 28990651, rowP 618603 21290997, rowP 610377 12292986, rowP 5252427 4584832, rowP 13209500 383729, rowP 22192801 898097, rowP 29618348 5979980, rowP 33350234 14167610, rowP 32315009 23105875, rowP 26810449 30223746, rowP 18419901 33473819, rowP 9556846 31921232, rowP 2770679 26012577, rowP 13392 17447436, rowP 2078100 8689511, rowP 8370903 2257956, rowP 17081723 2763, rowP 25704953 2572622, rowP 31760183 9228331, rowP 33505669 18055422, rowP 30439335 26514847, rowP 23443189 32173311, rowP 14529624 33403198, rowP 6262562 29850740, rowP 1019966 22537775, rowP 309830 13567827]⟩
def rowsW_row64 : TRow := ⟨40439, [rowP 31073348 25557624, rowP 24363924 31741066, rowP 15410593 33498678, rowP 6861465 30310614, rowP 1245101 23119801, rowP 222642 14053053, rowP 4096499 5792025, rowP 11720908 780068, rowP 20840813 499557, rowP 28758834 5033460, rowP 33133074 13040792, rowP 32669772 22153239, rowP 27505957 29675629, rowP 19168922 33383079, rowP 10124496 32179043, rowP 3047733 26419637, rowP 31714 17808309, rowP 1968481 8892016, rowP 8285201 2307915, rowP 17113588 3372, rowP 25842487 2659998, rowP 31890167 9492048, rowP 33467917 18478818, rowP 30109089 26962309, rowP 22807117 32433373, rowP 13721692 33273844, rowP 5539993 29235137, rowP 681908 21511774, rowP 584302 12388078, rowP 5276045 4562550, rowP 13369468 349731, rowP 22470794 995640, rowP 29888141 6309236, rowP 33427694 14718927, rowP 32042565 23737394, rowP 26142431 30697263, rowP 17472365 33540024, rowP 8596696 31424880, rowP 2140564 24977423, rowP 13488 16104606, rowP 2844589 7430725, rowP 9796517 1521239, rowP 18813114 123985, rowP 27227557 3652227, rowP 32551122 11062423, rowP 33209267 20162872, rowP 29007334 28261952, rowP 21188121 32964213, rowP 12064303 32878875, rowP 4334414 28031178, rowP 284710 19854918, rowP 1112964 10768371, rowP 6574206 3459049, rowP 15053172 88817, rowP 24042056 1654482, rowP 30882231 7692970, rowP 33550592 16418290, rowP 31257921 25249767, rowP 24682319 31575334, rowP 15768639 33524088, rowP 7153263 30519650, rowP 1384347 23450638, rowP 168151 14407839, rowP 3864388 6065826]⟩
def rowsW_row65 : TRow := ⟨46136, [rowP 31004316 25669043, rowP 24129197 31857777, rowP 15019095 33462059, rowP 6443456 29994189, rowP 1009255 22508393, rowP 368474 13280334, rowP 4715909 5115317, rowP 12729952 495489, rowP 21974352 825264, rowP 29638836 6004393, rowP 33393419 14458433, rowP 32096718 23617377, rowP 26142927 30696929, rowP 17341983 33544923, rowP 8369351 31295576, rowP 1952689 24632684, rowP 42645 15581749, rowP 3219869 6894233, rowP 10518493 1211119, rowP 19719752 260059, rowP 28026487 4330173, rowP 32913473 12184157, rowP 32895076 21434419, rowP 27976890 29268903, rowP 19654031 33305945, rowP 10456628 32318295, rowP 3180667 26606195, rowP 38023 17906111, rowP 1984051 8862845, rowP 8427165 2225527, rowP 17408672 11887, rowP 26198219 2894864, rowP 32123804 9998042, rowP 33384065 19162071, rowP 29595885 27601110, rowP 21910862 32749712, rowP 12665223 33042716, rowP 4669620 28391048, rowP 354695 20208804, rowP 1032176 10983366, rowP 6496109 3519244, rowP 15085473 85511, rowP 24189122 1726016, rowP 31039570 7942047, rowP 33554299 16843947, rowP 30968836 25725561, rowP 24069156 31886901, rowP 14952744 33454934, rowP 6390967 29952982, rowP 986584 22445631, rowP 382513 13215095, rowP 4762390 5067435, rowP 12794744 479519, rowP 22037760 846062, rowP 29681583 6055635, rowP 33402511 14524542, rowP 32069390 23678256, rowP 26087487 30734071, rowP 17275285 33547037, rowP 8311671 31262019, rowP 1921561 24573657, rowP 47533 15515197, rowP 3259286 6840387, rowP 10580456 1186348]⟩
def rowsW_row66 : TRow := ⟨52394, [rowP 30934415 25779920, rowP 23892675 31970806, rowP 14628562 33416274, rowP 6035538 29664859, rowP 797466 21888242, rowP 550354 12515296, rowP 5371383 4473478, rowP 13754799 274489, rowP 23082208 1229803, rowP 30440376 7041045, rowP 33531125 15893188, rowP 31389119 25021440, rowP 24683374 31574771, rowP 15508295 33506376, rowP 6729538 30212957, rowP 1088976 22723149, rowP 348327 13376245, rowP 4738918 5091568, rowP 12889434 456672, rowP 22254222 919177, rowP 29908375 6334629, rowP 33461269 15011617, rowP 31803227 24240055, rowP 25452105 31137622, rowP 16391553 33549998, rowP 7451455 30723726, rowP 1424074 23541536, rowP 191946 14246643, rowP 4139900 5742125, rowP 12034871 684200, rowP 21411020 652612, rowP 29339891 5657227, rowP 33345058 14134951, rowP 32175585 23437935, rowP 26196735 30660574, rowP 17275883 33547019, rowP 8199281 31195746, rowP 1801829 24341129, rowP 81644 15124072, rowP 3575993 6423342, rowP 11193483 956441, rowP 20554943 430847, rowP 28736503 5010720, rowP 33182816 13265626, rowP 32505162 22617308, rowP 26915193 30144952, rowP 18158827 33497447, rowP 8970941 31627706, rowP 2221192 25119706, rowP 17730 16006094, rowP 3048764 7133326, rowP 10367610 1272638, rowP 19688369 254499, rowP 28099888 4396906, rowP 32974992 12406058, rowP 32791040 21780456, rowP 27605484 29592190, rowP 19037932 33401419, rowP 9764290 32018405, rowP 2680997 25875105, rowP 380 16890259, rowP 2559678 7870105, rowP 9559544 1631913, rowP 18813708 124057]⟩
def rowsW_row67 : TRow := ⟨59238, [rowP 30863650 25890247, rowP 23654417 32080126, rowP 14239210 33361350, rowP 5638110 29322944, rowP 610058 21260293, rowP 767883 11759622, rowP 6060960 3868426, rowP 14791450 117932, rowP 24158906 1711173, rowP 31158565 8137091, rowP 33545174 17334468, rowP 30553190 26353097, rowP 23142338 32300108, rowP 13689771 33267900, rowP 5227552 28946038, rowP 470073 20720830, rowP 943375 11230644, rowP 6495636 3519610, rowP 15345881 61168, rowP 24655249 1964668, rowP 31437610 8619532, rowP 33517413 17891105, rowP 30227527 26805380, rowP 22623236 32502959, rowP 13143739 33156252, rowP 4829739 28555704, rowP 348085 20177015, rowP 1136340 10707786, rowP 6941658 3185424, rowP 15901891 22849, rowP 25142898 2234508, rowP 31700477 9110976, rowP 33471179 18446514, rowP 29887022 27246597, rowP 22097683 32688457, rowP 12601717 33026529, rowP 4445111 28152371, rowP 244226 19629448, rowP 1346565 10191625, rowP 7398534 2866237, rowP 16458868 3020, rowP 25621316 2520397, rowP 31946876 9610880, rowP 33406522 19000080, rowP 29532050 27676260, rowP 21566258 32856396, rowP 12064303 32878875, rowP 4074091 27736486, rowP 158612 19078734, rowP 1573818 9682733, rowP 7865760 2562401, rowP 17016195 1702, rowP 26089974 2822019, rowP 32176535 10118691, rowP 33323515 19551193, rowP 29163002 28093896, rowP 21029548 33006591, rowP 11532090 32713452, rowP 3717090 27308507, rowP 91337 18525480, rowP 1817849 9181669, rowP 8342820 2274252, rowP 17573259 18895, rowP 26548355 3139041]⟩
def rowsW_row68 : TRow := ⟨66691, [rowP 30792025 26000018, rowP 23414479 32185710, rowP 13851252 33297316, rowP 5251558 28968778, rowP 447315 20625504, rowP 1020581 11014971, rowP 6782578 3301971, rowP 15835854 26430, rowP 25199125 2266998, rowP 31789023 9285845, rowP 33435465 18771635, rowP 29596271 27600653, rowP 21535704 32865465, rowP 11908146 32832344, rowP 3883994 27512196, rowP 105638 18656972, rowP 1817308 9182735, rowP 8455342 2209395, rowP 17833807 33303, rowP 26864331 3371058, rowP 32573123 11123520, rowP 33080252 20737770, rowP 28218717 29047791, rowP 19589444 33317057, rowP 10034092 32139678, rowP 2699281 25903372, rowP 397 16661781, rowP 2826194 7458203, rowP 10246126 1323418, rowP 19816775 277638, rowP 28386483 4665243, rowP 33133207 13041375, rowP 32493830 22647736, rowP 26678901 30320908, rowP 17603302 33534081, rowP 8255669 31229144, rowP 1714220 24165121, rowP 133083 14668227, rowP 4032934 5865833, rowP 12129534 656607, rowP 21756636 755969, rowP 29743993 6131200, rowP 33461332 15012211, rowP 31684516 24474447, rowP 24998659 31401949, rowP 15605444 33513461, rowP 6598098 30113652, rowP 942782 22322095, rowP 501816 12704583, rowP 5420412 4428208, rowP 14078854 218417, rowP 23625880 1461512, rowP 30917609 7748137, rowP 33552843 17008079, rowP 30663788 26191996, rowP 23201822 32275584, rowP 13624204 33255489, rowP 5084887 28809025, rowP 395907 20400432, rowP 1101365 10798697, rowP 6968951 3165716, rowP 16066443 15062, rowP 25397996 2384261, rowP 31890686 9493125]⟩
def rowsW_row69 : TRow := ⟨74731, [rowP 30719545 26109226, rowP 23172921 32287532, rowP 13464901 33224208, rowP 4876261 28602707, rowP 309487 19984844, rowP 1307895 10282979, rowP 7534080 2775807, rowP 16883935 339, rowP 26197724 2894529, rowP 32327902 10480300, rowP 33202805 20194082, rowP 28526767 28753151, rowP 19880028 33265015, rowP 10184710 32204913, rowP 2717295 25931101, rowP 1357 16563781, rowP 2954733 7268590, rowP 10579345 1186790, rowP 20298495 373693, rowP 28827647 5104081, rowP 33284418 13779344, rowP 32162666 23467723, rowP 25841481 30895079, rowP 16457074 33551377, rowP 7180858 30538934, rowP 1147680 22875790, rowP 396423 13151664, rowP 5180969 4652775, rowP 13884407 251277, rowP 23565454 1434634, rowP 30952451 7802937, rowP 33549001 17204050, rowP 30477613 26460917, rowP 22776248 32445227, rowP 13047540 33134614, rowP 4579257 28296104, rowP 233211 19564845, rowP 1478125 9891521, rowP 7893287 2545182, rowP 17310727 8484, rowP 26547869 3138693, rowP 32483070 10877969, rowP 33110559 20610865, rowP 28218280 29048199, rowP 19459552 33338618, rowP 9794343 32032197, rowP 2488959 25570435, rowP 12217 16137050, rowP 3201119 6920005, rowP 10977993 1034154, rowP 20714683 468588, rowP 29120727 5414438, rowP 33355345 14200280, rowP 31987471 23856983, rowP 25479370 31121116, rowP 16030421 33537802, rowP 6833848 30290335, rowP 997584 22476180, rowP 493964 12736089, rowP 5493185 4361676, rowP 14305785 183030, rowP 23953592 1612302, rowP 31176180 8166479, rowP 33532713 17630609]⟩
def rowsW_row70 : TRow := ⟨83504, [rowP 30646214 26217865, rowP 22929801 32385568, rowP 13080370 33142065, rowP 4512585 28225089, rowP 196783 19339290, rowP 1629193 9565253, rowP 8313219 2291507, rowP 17931599 39761, rowP 27149769 3590665, rowP 32771915 11713169, rowP 32848913 21591309, rowP 27354071 29800468, rowP 18192374 33494641, rowP 8540062 31393107, rowP 1743459 24224440, rowP 158858 14473920, rowP 4335618 5521923, rowP 12825712 471983, rowP 22685739 1074849, rowP 30497361 7121513, rowP 33552393 16515680, rowP 30791696 26000517, rowP 23172368 32287760, rowP 13335926 33197706, rowP 4692533 28414888, rowP 238737 19597446, rowP 1518609 9802268, rowP 8088434 2425210, rowP 17670543 23800, rowP 26942947 3430573, rowP 32691029 11464447, rowP 32922006 21340187, rowP 27555801 29634006, rowP 18452806 33470549, rowP 8768906 31519737, rowP 1861379 24457892, rowP 124972 14733259, rowP 4161674 5717239, rowP 12572014 535564, rowP 22440241 984650, rowP 30345174 6908807, rowP 33546277 16254208, rowP 30933773 25780929, rowP 23413381 32186183, rowP 13592319 33249356, rowP 4875418 28601859, rowP 284710 19854918, rowP 1411732 10040978, rowP 7865760 2562401, rowP 17409270 11910, rowP 26733655 3273724, rowP 32606276 11217017, rowP 32991175 21087956, rowP 27754913 29464419, rowP 18712830 33442400, rowP 8999696 31642785, rowP 1982923 24689478, rowP 95133 14993095, rowP 3990796 5915243, rowP 12319338 603091, rowP 22193367 898290, rowP 30189689 6698499, rowP 33536087 15992863, rowP 31072409 25559152]⟩
def rowsW_row71 : TRow := ⟨92859, [rowP 30572036 26325927, rowP 22685180 32479793, rowP 12697869 33050934, rowP 4160885 27836293, rowP 109375 18689827, rowP 1983769 8863372, rowP 9117665 1850519, rowP 18974755 144543, rowP 28050555 4351968, rowP 33118354 12976931, rowP 32376401 22953006, rowP 26088482 30733407, rowP 16490136 33551975, rowP 6993855 30406626, rowP 975844 22415623, rowP 575683 12420002, rowP 5935639 3973498, rowP 15150092 79088, rowP 24943035 2121351, rowP 31832791 9374201, rowP 33369850 19259040, rowP 29007743 28261517, rowP 20297326 33180989, rowP 10335407 32268441, rowP 2663739 25848310, rowP 9824 16203140, rowP 3317206 6762071, rowP 11410015 881677, rowP 21411020 652612, rowP 29764572 6156314, rowP 33500740 15436057, rowP 31291207 25192621, rowP 23921525 31957262, rowP 14011834 33324954, rowP 5085316 28809441, rowP 315610 20016121, rowP 1398485 10071276, rowP 7948948 2510587, rowP 17638118 22102, rowP 27021212 3490549, rowP 32762266 11682794, rowP 32820168 21686254, rowP 27174332 29944408, rowP 17832017 33521240, rowP 8114690 31145083, rowP 1477143 23660729, rowP 279219 13729085, rowP 4946815 4881141, rowP 13820463 262598, rowP 23745323 1515484, rowP 31192818 8194361, rowP 33515145 17924694, rowP 29886649 27247064, rowP 21597367 32847098, rowP 11594380 32733819, rowP 3434043 26947502, rowP 17593 17545351, rowP 2559678 7870105, rowP 10156513 1361598, rowP 20107201 333792, rowP 28873982 5152104, rowP 33340009 14103482, rowP 31917479 24005451, rowP 25112144 31337571]⟩
def rowsW_row72 : TRow := ⟨102815, [rowP 30497017 26433407, rowP 22439116 32570184, rowP 12317609 32950863, rowP 3821505 27436697, rowP 47398 18037446, rowP 2370844 8178876, rowP 9945013 1454161, rowP 20009330 314275, rowP 28895630 5174673, rowP 33365106 14263875, rowP 31788756 24269121, rowP 24741116 31543774, rowP 14790856 33436428, rowP 5564569 29257261, rowP 424980 20529464, rowP 1245327 10434077, rowP 7726616 2650588, rowP 17506597 15862, rowP 27020739 3490184, rowP 32801401 11807260, rowP 32741693 21935747, rowP 26863376 30184092, rowP 17308934 33546004, rowP 7560695 30796157, rowP 1171622 22936796, rowP 470355 12832439, rowP 5712485 4165843, rowP 14987402 95742, rowP 24914657 2105575, rowP 31876040 9462813, rowP 33334321 19485948, rowP 28757997 28521825, rowP 19815011 33277118, rowP 9764833 32018655, rowP 2270473 25205110, rowP 63418 15319832, rowP 3948078 5965730, rowP 12508602 552114, rowP 22624917 1052097, rowP 30609907 7283449, rowP 33553265 16975015, rowP 30382219 26594488, rowP 22252527 32635839, rowP 12127236 32897162, rowP 3696733 27283212, rowP 33703 17840118, rowP 2473218 8009626, rowP 10126143 1374676, rowP 20203199 353525, rowP 29031579 5318352, rowP 33393584 14459617, rowP 31699385 24445582, rowP 24566469 31636641, rowP 14594586 33411851, rowP 5418212 29124199, rowP 381878 20336415, rowP 1321190 10251401, rowP 7893794 2544865, rowP 17704158 25626, rowP 27176677 3611876, rowP 32858882 11996526, rowP 32679765 22123605, rowP 26704611 30302074, rowP 17111197 33551107]⟩
def rowsW_row73 : TRow := ⟨113294, [rowP 30421160 26540297, rowP 22191669 32656720, rowP 11939799 32841909, rowP 3494776 27026693, rowP 10945 17383142, rowP 2789568 7513269, rowP 10792789 1103619, rowP 21031283 548294, rowP 29680819 6054716, rowP 33510664 15566153, rowP 31090314 25529940, rowP 23323806 32224452, rowP 13112048 33149189, rowP 4269285 27958747, rowP 98423 18591834, rowP 2157341 8547134, rowP 9677003 1576493, rowP 19848701 283551, rowP 28873153 5151242, rowP 33379590 14361408, rowP 31684790 24473916, rowP 24421786 31711589, rowP 14303420 33371049, rowP 5109053 28832462, rowP 272921 19791059, rowP 1601392 9623939, rowP 8598262 2128677, rowP 18650094 104864, rowP 28002378 4308426, rowP 33161894 13169269, rowP 32201486 23377734, rowP 25479881 31120806, rowP 15507699 33506331, rowP 6009700 29643279, rowP 533531 20974558, rowP 1124623 10738067, rowP 7562194 2757288, rowP 17441715 13164, rowP 27073035 3530666, rowP 32858711 11995953, rowP 32637707 22247114, rowP 26492570 30455186, rowP 16718601 33554329, rowP 6966526 30386968, rowP 878891 22136158, rowP 729520 11883703, rowP 6574206 3459049, rowP 16229869 8930, rowP 26089974 2822019, rowP 32471624 10847584, rowP 32991175 21087956, rowP 27454569 29718201, rowP 17929810 33514793, rowP 7974539 31059648, rowP 1307201 23269798, rowP 418147 13054872, rowP 5639451 4230296, rowP 15020878 92185, rowP 25058324 2186183, rowP 32002651 9730153, rowP 33260048 19906306, rowP 28360859 28913697, rowP 19135004 33387929, rowP 9028480 31657809]⟩
def rowsW_row74 : TRow := ⟨124279, [rowP 30344470 26646591, rowP 21942901 32739379, rowP 11564646 32724130, rowP 3181017 26606680, rowP 72 16727914, rowP 3239021 6868014, rowP 11658458 799941, rowP 22036624 845687, rowP 30402240 6987747, rowP 33554142 16875818, rowP 30286232 26726158, rowP 21849000 32769463, rowP 11471013 32693220, rowP 3123483 26526603, rowP 651 16629313, rowP 3297493 6788619, rowP 11752448 770133, rowP 22130166 876873, rowP 30459539 7067993, rowP 33553272 16974417, rowP 30227527 26805380, rowP 21754923 32798994, rowP 11377564 32661760, rowP 3066420 26446190, rowP 1810 16530717, rowP 3356431 6709569, rowP 11846611 740878, rowP 22223522 908607, rowP 30516365 7148574, rowP 33551824 17073009, rowP 30168358 26884257, rowP 21660675 32827973, rowP 11284301 32629751, rowP 3009831 26365442, rowP 3549 16432130, rowP 3415831 6630867, rowP 11940944 712177, rowP 22316690 940890, rowP 30572717 7229487, rowP 33549796 17171591, rowP 30108726 26962784, rowP 21566258 32856396, rowP 11191228 32597194, rowP 2953717 26284363, rowP 5867 16333554, rowP 3475694 6552515, rowP 12035444 684031, rowP 22409667 973720, rowP 30628592 7310730, rowP 33547188 17270159, rowP 30048633 27040960, rowP 21471675 32884264, rowP 11098348 32564091, rowP 2898080 26202956, rowP 8764 16234994, rowP 3536016 6474516, rowP 12130108 656441, rowP 22502450 1007096, rowP 30683989 7392301, rowP 33544001 17368710, rowP 29988083 27118781, rowP 21376930 32911576, rowP 11005664 32530443, rowP 2842924 26121224]⟩
def rowsW_row75 : TRow := ⟨136317, [rowP 30266953 26752283, rowP 21692872 32818141, rowP 11192356 32597592, rowP 2880535 26177069, rowP 14796 16072761, rowP 3718216 6244528, rowP 12539432 544034, rowP 23021428 1205292, rowP 31056329 7969156, rowP 33495273 18184882, rowP 29382444 27848945, rowP 20329650 33174020, rowP 9884665 32073219, rowP 2140856 24977944, rowP 133008 14668821, rowP 4647992 5185972, rowP 13916395 245710, rowP 24305948 1784112, rowP 31745005 9198281, rowP 33318215 19582620, rowP 28409040 28867527, rowP 18941376 33414264, rowP 8625581 31440975, rowP 1504396 23720987, rowP 368599 13279749, rowP 5663306 4209161, rowP 15313533 63969, rowP 25537374 2468665, rowP 32328126 10480854, rowP 33024507 20960575, rowP 27353606 29800845, rowP 17537839 33537181, rowP 7423985 30705319, rowP 975643 22415060, rowP 719907 11915342, rowP 6756998 3320982, rowP 16720993 94, rowP 26707021 3254126, rowP 32801578 11807831, rowP 32616219 22309028, rowP 26223586 30642318, rowP 16128938 33541902, rowP 6288350 29871438, rowP 558327 21069375, rowP 1184455 10585222, rowP 7921355 2527700, rowP 18128849 54534, rowP 27806641 4134955, rowP 33162023 13169853, rowP 32096231 23618469, rowP 25026947 31386011, rowP 14724610 33428395, rowP 5226684 28945215, rowP 255390 19693419, rowP 1758966 9298769, rowP 9148165 1834908, rowP 19527173 226907, rowP 28828479 5104940, rowP 33406918 14557314, rowP 31468210 24879664, rowP 23772129 32026680, rowP 13334756 33197461, rowP 4246476 27933180, rowP 68968 18296899]⟩
def rowsW_row76 : TRow := ⟨148793, [rowP 30188611 26857366, rowP 21441643 32892987, rowP 10823133 32462364, rowP 2593622 25738279, rowP 55093 15418683, rowP 4226099 5644181, rowP 13433078 336664, rowP 23981848 1625706, rowP 31639853 8994093, rowP 33334418 19485358, rowP 28385620 28890015, rowP 18779101 33434569, rowP 8369351 31295576, rowP 1333148 23331279, rowP 493676 12737249, rowP 6187763 3764204, rowP 16130731 12460, rowP 26333092 2987357, rowP 32701281 11495255, rowP 32680146 22122472, rowP 26278167 30604974, rowP 16064054 33539267, rowP 6136088 29748005, rowP 477736 20752382, rowP 1359339 10161775, rowP 8427165 2225527, rowP 18845340 127956, rowP 28433707 4710684, rowP 33345058 14134951, rowP 31608778 24619392, rowP 23921525 31957262, rowP 13367712 33204335, rowP 4181917 27860240, rowP 49822 18069225, rowP 2629377 7759808, rowP 10885568 1068509, rowP 21505707 680124, rowP 30228599 6750489, rowP 33554299 16843947, rowP 30148411 26910630, rowP 21377505 32911412, rowP 10760793 32438557, rowP 2558091 25681792, rowP 60629 15352181, rowP 4270480 5594347, rowP 13498496 323493, rowP 24042056 1654482, rowP 31670693 9053271, rowP 33323515 19551193, rowP 28337349 28936092, rowP 18712830 33442400, rowP 8311671 31262019, rowP 1307201 23269798, rowP 509874 12672513, rowP 6239607 3722187, rowP 16197418 10021, rowP 26387865 3025474, rowP 32722164 11558635, rowP 32658760 22185684, rowP 26223092 30642655, rowP 15997388 33536298, rowP 6084580 29705577, rowP 462054 20687519, rowP 1385774 10100502]⟩
def rowsW_row77 : TRow := ⟨161652, [rowP 30109452 26961834, rowP 21189275 32963899, rowP 10457182 32318520, rowP 2320559 25290738, rowP 120904 14766678, rowP 4761556 5068292, rowP 14336722 178452, rowP 24914134 2105285, rowP 32149929 10057493, rowP 33072556 20769314, rowP 27303118 29841685, rowP 17210969 33548823, rowP 6940690 30368306, rowP 710011 21606287, rowP 1077709 10861095, rowP 7892780 2545498, rowP 18356453 74492, rowP 28171576 4462852, rowP 33307335 13908397, rowP 31654611 24532089, rowP 23892134 31971060, rowP 13207748 33170320, rowP 3989247 27637365, rowP 22428 17644434, rowP 2936357 7295358, rowP 11534361 840232, rowP 22285467 930003, rowP 30774480 7527806, rowP 33515185 17924097, rowP 29382049 27849394, rowP 20072441 33227640, rowP 9409570 31850131, rowP 1772397 24282574, rowP 297306 13632764, rowP 5590079 4274298, rowP 15477113 50449, rowP 25898065 2695842, rowP 32573325 11124083, rowP 32761540 21873916, rowP 26385415 30530669, rowP 16063457 33539242, rowP 6034620 29664093, rowP 417484 20496644, rowP 1518857 9801724, rowP 8886435 1971454, rowP 19494548 221519, rowP 28986725 5270571, rowP 33464778 15045098, rowP 31089690 25530960, rowP 22836847 32421890, rowP 12095473 32887966, rowP 3276767 26737782, rowP 2339 16497056, rowP 3616909 6371385, rowP 12636069 519113, rowP 23355889 1343615, rowP 31374021 8506288, rowP 33397631 19065613, rowP 28595675 28685154, rowP 18940190 33414418, rowP 8396428 31311223, rowP 1294435 23239295, rowP 550810 12513562, rowP 6470942 3538798]⟩
def rowsW_row78 : TRow := ⟨174884, [rowP 30029478 27065680, rowP 20935830 33030858, rowP 10094701 32166140, rowP 2061613 24834885, rowP 212127 14117740, rowP 5323409 4518125, rowP 15247663 69868, rowP 25814645 2642158, rowP 32584035 11154100, rowP 32711287 22028916, rowP 26142927 30696929, rowP 15639029 33515779, rowP 5613404 29300965, rowP 278893 19823582, rowP 1877095 9066094, rowP 9736435 1548874, rowP 20554360 430713, rowP 29785102 6181469, rowP 33549838 16384633, rowP 30266597 26752764, rowP 21315022 32929097, rowP 10456628 32318295, rowP 2254190 25177020, rowP 154431 14506086, rowP 5039686 4789498, rowP 14857134 110234, rowP 25481414 2434555, rowP 32448128 10785765, rowP 32829812 21654625, rowP 26466080 30473962, rowP 16031018 33537829, rowP 5909514 29558766, rowP 354695 20208804, rowP 1700737 9416864, rowP 9382023 1717796, rowP 20170822 346804, rowP 29533603 5879989, rowP 33536059 15992266, rowP 30496329 26434384, rowP 21691729 32818491, rowP 10822015 32461940, rowP 2454720 25514554, rowP 105839 14895677, rowP 4762390 5067435, rowP 14467657 159727, rowP 25143417 2234807, rowP 32303639 10420710, rowP 32939547 21277663, rowP 26783928 30243495, rowP 16423416 33550701, rowP 6211574 29809567, rowP 439490 20592147, rowP 1532635 9771665, rowP 9031662 1894965, rowP 19785426 271894, rowP 29275118 5584477, rowP 33513102 15600328, rowP 30718547 26110717, rowP 22065745 32699101, rowP 11190664 32596995, rowP 2663093 25847305, rowP 66376 15286298, rowP 4491674 5351785, rowP 14079445 218320]⟩
def rowsW_row79 : TRow := ⟨188345, [rowP 29948696 27168898, rowP 20681369 33093850, rowP 9735892 32005306, rowP 1817037 24371163, rowP 328623 13472859, rowP 5910425 3994891, rowP 16163177 11240, rowP 26679866 3234229, rowP 32940028 12278496, rowP 32252813 23256480, rowP 24913611 31449436, rowP 14077084 33335726, rowP 4401174 28104553, rowP 44947 18004470, rowP 2880870 7376867, rowP 11689958 789883, rowP 22685739 1074849, rowP 31141817 8109275, rowP 33423456 18869504, rowP 28549922 28730389, rowP 18616041 33453357, rowP 7891765 31008300, rowP 986786 22446193, rowP 869120 11447350, rowP 7589344 2739481, rowP 18258857 65551, rowP 28291505 4574916, rowP 33374884 14329282, rowP 31323968 25135861, rowP 23020318 32349584, rowP 12033150 32869724, rowP 3085158 26472706, rowP 22521 15908206, rowP 4161674 5717239, rowP 13723455 280260, rowP 24597856 1934286, rowP 32110656 9968354, rowP 33032573 20929124, rowP 26967333 30105249, rowP 16522003 33552490, rowP 6186372 29789095, rowP 403080 20432711, rowP 1657999 9505059, rowP 9411719 1703250, rowP 20331403 380791, rowP 29723366 6106125, rowP 33550592 16418290, rowP 30167998 26884734, rowP 21029548 33006591, rowP 10063288 32152460, rowP 1982923 24689478, rowP 261695 13825511, rowP 5639451 4230296, rowP 15804632 28214, rowP 26387865 3025474, rowP 32840085 11933744, rowP 32387886 22923918, rowP 25225641 31272010, rowP 14431949 33389702, rowP 4646340 28366729, rowP 75032 18362153, rowP 2682942 7676312, rowP 11349095 902377, rowP 22348456 952038]⟩
def rowsW_row80 : TRow := ⟨202068, [rowP 29867110 27271482, rowP 20425956 33152858, rowP 9380950 31836108, rowP 1587069 23900026, rowP 470214 12833020, rowP 6521313 3499737, rowP 17080527 2741, rowP 27506417 3879184, rowP 33216147 13425124, rowP 31699931 24444519, rowP 23624242 32093651, rowP 12538854 33010246, rowP 3316492 26791401, rowP 10967 16170691, rowP 4075263 5816587, rowP 13722867 280369, rowP 24713050 1995554, rowP 32214934 10208210, rowP 32930968 21308358, rowP 26546411 30416783, rowP 15867677 33529759, rowP 5588743 29278937, rowP 227847 19532822, rowP 2141440 8575443, rowP 10488379 1223261, rowP 21599657 708020, rowP 30591169 7256204, rowP 33510578 17989471, rowP 29074620 28189876, rowP 19233179 33373698, rowP 8312187 31262320, rowP 1112108 22783827, rowP 797831 11665050, rowP 7507499 2793391, rowP 18291792 68504, rowP 28410333 4688148, rowP 33415386 14621698, rowP 31106916 25502734, rowP 22499640 32548355, rowP 11376998 32661567, rowP 2628092 25792606, rowP 98617 14960814, rowP 4900436 4927444, rowP 14922848 102795, rowP 25760371 2607604, rowP 32649232 11340850, rowP 32561342 22463720, rowP 25535334 31087014, rowP 14659582 33420250, rowP 4714663 28437824, rowP 71995 18329827, rowP 2772324 7539359, rowP 11628685 809510, rowP 22748149 1098474, rowP 31243012 8279232, rowP 33379246 19195389, rowP 28217842 29048606, rowP 18027563 33507775, rowP 7287677 30612809, rowP 719041 21636228, rowP 1208984 10523805, rowP 8542145 2160150, rowP 19495138 221616, rowP 29253433 5560310]⟩
def rowsW_row81 : TRow := ⟨216169, [rowP 29784725 27373426, rowP 20169651 33207868, rowP 9030071 31658638, rowP 1371934 23421933, rowP 636685 12199199, rowP 7154732 3033752, rowP 17996971 44398, rowP 28291070 4574506, rowP 33411027 14588316, rowP 31056015 25585783, rowP 22284338 32624820, rowP 11037848 32542197, rowP 2370538 25375042, rowP 177359 14344161, rowP 5443891 4406656, rowP 15803438 28283, rowP 26600585 3176613, rowP 32983267 12436837, rowP 32083207 23647557, rowP 24304879 31770856, rowP 13143739 33156252, rowP 3615426 27181170, rowP 1810 16530717, rowP 3926794 5991037, rowP 13626553 298493, rowP 24742168 2011224, rowP 32278462 10359556, rowP 32848742 21591882, rowP 26196735 30660574, rowP 15311746 33490305, rowP 5085316 28809441, rowP 113039 18721487, rowP 2629377 7759808, rowP 11503528 850408, rowP 22747590 1098261, rowP 31308661 8391987, rowP 33339532 19453900, rowP 27927563 29312954, rowP 17504805 33538647, rowP 6755080 30232020, rowP 509143 20879019, rowP 1573818 9682733, rowP 9470658 1674594, rowP 20650948 453332, rowP 30090444 6567763, rowP 33547188 17270159, rowP 29467774 27751034, rowP 19685425 33300450, rowP 8596174 31424588, rowP 1183352 22966431, rowP 778163 11726938, rowP 7562694 2756960, rowP 18488083 87461, rowP 28644636 4918071, rowP 33468160 15077992, rowP 30791039 26001516, rowP 21816330 32779787, rowP 10577123 32366758, rowP 2124139 24948037, rowP 256013 13857479, rowP 5812253 4079004, rowP 16295971 6903, rowP 26995953 3471113, rowP 33103798 12914873]⟩
def rowsW_row82 : TRow := ⟨230187, [rowP 29701546 27474723, rowP 19912519 33258867, rowP 8683447 31472994, rowP 1171842 22937352, rowP 827781 11572362, rowP 7809291 2597959, rowP 18909767 136086, rowP 29030763 5317479, rowP 33523707 15762326, rowP 30324992 26673312, rowP 20903787 33039023, rowP 9587248 31935690, rowP 1573060 23870073, rowP 542137 12546708, rowP 6967981 3166415, rowP 17899205 37558, rowP 28315099 4597223, rowP 33431646 14751155, rowP 30898817 25835656, rowP 21879940 32759618, rowP 10517383 32342866, rowP 2029965 24776815, rowP 315956 13536550, rowP 6162599 3784722, rowP 16884533 343, rowP 27557176 3921577, rowP 33278586 13747403, rowP 31420920 24964821, rowP 22837405 32421674, rowP 11470446 32693031, rowP 2540885 25654257, rowP 150067 14538261, rowP 5396095 4450616, rowP 15869468 24575, rowP 26759770 3293018, rowP 33065087 12754749, rowP 31889388 24063999, rowP 23772673 32026430, rowP 12442945 32984901, rowP 3103947 26499186, rowP 45078 15548172, rowP 4671275 5161658, rowP 14857728 110166, rowP 25925801 2713846, rowP 32791931 11776828, rowP 32302506 23136487, rowP 24682319 31575334, rowP 13431320 33217409, rowP 3717090 27308507, rowP 1372 16562585, rowP 3990796 5915243, rowP 13853018 256802, rowP 25058324 2186183, rowP 32460119 10817222, rowP 32658760 22185684, rowP 25563011 31070038, rowP 14431949 33389702, rowP 4378067 28079255, rowP 19111 17577784, rowP 3357148 6708612, rowP 12859019 463948, rowP 24160516 1711963, rowP 32070866 9879445, rowP 32956845 21215071]⟩
def rowsW_row83 : TRow := ⟨244033, [rowP 29617578 27575367, rowP 19654620 33305843, rowP 8341269 31279277, rowP 986988 22446756, rowP 1043210 10953466, rowP 8483551 2193317, rowP 19816187 277530, rowP 29722605 6105202, rowP 33553629 16941352, rowP 29511322 27700471, rowP 19492778 33333202, rowP 8199795 31196052, rowP 932277 22292004, rowP 1100939 10799814, rowP 8626626 2112875, rowP 19977463 308051, rowP 29826393 6232361, rowP 33551220 17105472, rowP 29403847 27824529, rowP 19330677 33358977, rowP 8059142 31111446, rowP 879082 22136725, rowP 1160168 10646735, rowP 8770482 2033838, rowP 20138432 340148, rowP 29928932 6360530, rowP 33547206 17269562, rowP 29295164 27947531, rowP 19168330 33383165, rowP 7919323 31025469, rowP 827410 21980932, rowP 1220891 10494242, rowP 8915104 1956211, rowP 20299080 373818, rowP 30030212 6489695, rowP 33541586 17433604, rowP 29185283 28069463, rowP 19005755 33405763, rowP 7780353 30938128, rowP 777264 21824642, rowP 1283104 10342351, rowP 9060478 1880003, rowP 20459390 409058, rowP 30130223 6619846, rowP 33534362 17597583, rowP 29074213 28190314, rowP 18842966 33426770, rowP 7642243 30849431, rowP 728649 21667868, rowP 1346800 10191076, rowP 9206591 1805221, rowP 20619349 445866, rowP 30228957 6750968, rowP 33525535 17761484, rowP 28961967 28310073, rowP 18679980 33446183, rowP 7505008 30759388, rowP 681570 21510626, rowP 1411972 10040431, rowP 9353429 1731872, rowP 20778939 484236, rowP 30326402 6883050, rowP 33515104 17925290, rowP 28848555 28428728]⟩
def rowsW_row84 : TRow := ⟨257853, [rowP 29532827 27675351, rowP 19396020 33348783, rowP 8003725 31077595, rowP 817553 21950624, rowP 1282645 10343455, rowP 9176031 1820713, rowP 20713521 468308, rowP 30363896 6934599, rowP 33500644 18119566, rowP 28619969 28660993, rowP 18061728 33505186, rowP 6887675 30329778, rowP 454793 20657100, rowP 1847088 9124356, rowP 10397075 1260490, rowP 22005782 835538, rowP 31107848 8053229, rowP 33339628 19453310, rowP 27631177 29570437, rowP 16719199 33554331, rowP 5835035 29495064, rowP 196691 19338699, rowP 2507261 7954326, rowP 11659028 799759, rowP 23264518 1304986, rowP 31759914 9227797, rowP 33072414 20769894, rowP 26572789 30397851, rowP 15377042 33495902, rowP 4852556 28578803, rowP 44903 18003874, rowP 3258932 6840868, rowP 12953798 441474, rowP 24481658 1873641, rowP 32315911 10450770, rowP 32700717 22060878, rowP 25451594 31137931, rowP 14043864 33330275, rowP 3946537 27586872, rowP 401 16661183, rowP 4097282 5791122, rowP 14273084 187933, rowP 25649398 2537856, rowP 32772276 11714309, rowP 32226919 23317983, rowP 24274778 31785931, rowP 12728211 33058510, rowP 3122788 26525630, rowP 63470 15319237, rowP 5016934 4811817, rowP 15608426 40761, rowP 26760250 3293373, rowP 33126081 13010311, rowP 31654059 24533150, rowP 23049889 32337696, rowP 11438520 32682350, rowP 2386590 25401882, rowP 233707 13986639, rowP 6011993 3909234, rowP 16951262 902, rowP 27807091 4135348, rowP 33375058 14330465, rowP 30985809 25698586, rowP 21784780 32789688]⟩
def rowsW_row85 : TRow := ⟨271211, [rowP 29447296 27774671, rowP 19136780 33387677, rowP 7671000 30868057, rowP 663703 21449440, rowP 1545720 9743260, rowP 9885210 1480967, rowP 21599085 707849, rowP 30952131 7802432, rowP 33365016 19291147, rowP 27656370 29549019, rowP 16621196 33553706, rowP 5662410 29344478, rowP 145530 18982209, rowP 2771666 7540357, rowP 12255041 620950, rowP 23952511 1611791, rowP 32136895 10027755, rowP 32801047 21748313, rowP 25619792 31034979, rowP 14109135 33340921, rowP 3904794 27537129, rowP 2901 16465190, rowP 4313858 5546022, rowP 14726983 125743, rowP 26143919 2858170, rowP 32974836 12405481, rowP 31875258 24093232, rowP 23383547 32198997, rowP 11657319 32754125, rowP 2437837 25486820, rowP 239038 13955217, rowP 6137474 3805289, rowP 17245220 6528, rowP 28123826 4418842, rowP 33447034 14881922, rowP 30608554 26272954, rowP 20998131 33014791, rowP 9321112 31806570, rowP 1294665 23239847, rowP 848609 11508964, rowP 8201337 2357462, rowP 19752889 265997, rowP 29847526 6258567, rowP 33542825 17401158, rowP 29029537 28238262, rowP 18517407 33463938, rowP 7153263 30519650, rowP 501090 20846948, rowP 1817849 9181669, rowP 10458843 1235235, rowP 22193367 898290, rowP 31276096 8335804, rowP 33260048 19906306, rowP 27173862 29944778, rowP 15997388 33536298, rowP 5202724 28922426, rowP 75032 18362153, rowP 3124873 7025882, rowP 12859019 463948, rowP 24511548 1889130, rowP 32377281 10603649, rowP 32605087 22340799, rowP 25083430 31353970, rowP 13494978 33230236]⟩
def rowsW_row86 : TRow := ⟨284156, [rowP 29360993 27873319, rowP 18876964 33422516, rowP 7343278 30650780, rowP 525587 20943693, rowP 1832033 9153797, rowP 10609529 1174824, rowP 22470232 995437, rowP 31485014 8705310, rowP 33147414 20450304, rowP 26626404 30359132, rowP 15181816 33478403, rowP 4534763 28248804, rowP 7673 17284594, rowP 3863624 6066747, rowP 14175038 203029, rowP 25787273 2624695, rowP 32895408 12121160, rowP 31946110 23945173, rowP 23413930 32185947, rowP 11564077 32723945, rowP 2320256 25290223, rowP 303423 13600876, rowP 6521786 3499371, rowP 17866806 35418, rowP 28667143 4940637, rowP 33523743 15762923, rowP 30008807 27092251, rowP 19879440 33265126, rowP 8199281 31195746, rowP 807204 21918589, rowP 1398485 10071276, rowP 9677544 1576240, rowP 21505707 680124, rowP 30970111 7830893, rowP 33339532 19453900, rowP 27429504 29738841, rowP 16194430 33544306, rowP 5250689 28967957, rowP 69022 18297494, rowP 3239728 6867049, rowP 13177780 390665, rowP 24915179 2105865, rowP 32584436 11155227, rowP 32351713 23015003, rowP 24333349 31756529, rowP 12537697 33009944, rowP 2861367 26148669, rowP 141526 14602635, rowP 5737813 4143666, rowP 16852662 169, rowP 27929796 4243464, rowP 33431790 14752342, rowP 30608216 26273447, rowP 20870568 33047417, rowP 9086666 31687964, rowP 1147246 22874676, rowP 1021198 11013287, rowP 8771533 2033267, rowP 20523883 423700, rowP 30403286 6989204, rowP 33471060 18447703, rowP 28193634 29071131, rowP 17209176 33548870, rowP 6008783 29642511]⟩
def rowsW_row87 : TRow := ⟨296428, [rowP 29273922 27971290, rowP 18616636 33453291, rowP 7020737 30425882, rowP 403340 20433878, rowP 2141148 8575965, rowP 11347398 902958, rowP 23324357 1330212, rowP 31960462 9639710, rowP 32848913 21591309, rowP 25536354 31086390, rowP 13754211 33279834, rowP 3514637 27052379, rowP 42645 15581749, rowP 5109913 4721137, rowP 16130731 12460, rowP 27481435 3858444, rowP 33370027 14296574, rowP 30791696 26000517, rowP 21062105 32998026, rowP 9146035 31718436, rowP 1123977 22814691, rowP 1089400 10830164, rowP 9059947 1880278, rowP 20968435 531950, rowP 30738242 7473200, rowP 33384065 19162071, rowP 27555801 29634006, rowP 16227478 33545422, rowP 5179673 28900416, rowP 49822 18069225, rowP 3455567 6578751, rowP 13659037 292315, rowP 25453640 2417737, rowP 32820867 11870464, rowP 32001395 23826991, rowP 23413381 32186183, rowP 11439087 32682540, rowP 2188715 25062783, rowP 382513 13215095, rowP 6942143 3185074, rowP 18520380 90803, rowP 29209121 5511218, rowP 33554152 16680407, rowP 29338306 27898995, rowP 18712830 33442400, rowP 7099655 30481952, rowP 424713 20528299, rowP 2094069 8660555, rowP 11255890 934553, rowP 23235115 1292690, rowP 31919025 9552217, rowP 32876424 21498492, rowP 25618776 31035609, rowP 13849486 33297003, rowP 3574148 27128737, rowP 36026 15678332, rowP 5040540 4788661, rowP 16034005 16469, rowP 27406712 3796893, rowP 33355437 14200871, rowP 30844684 25919497, rowP 21155632 32973031, rowP 9232376 31762221, rowP 1159076 22904913]⟩
def rowsW_row88 : TRow := ⟨307885, [rowP 29186087 28068578, rowP 18355858 33479996, rowP 6703555 30193487, rowP 297082 19920492, rowP 2472593 8010645, rowP 12097196 665965, rowP 24158906 1711173, rowP 32376621 10601981, rowP 32470990 22708525, rowP 24392869 31726356, rowP 12348918 32959464, rowP 2610991 25765711, rowP 250085 13891225, rowP 6495636 3519610, rowP 18095291 51856, rowP 29008562 5293786, rowP 33552393 16515680, rowP 29360598 27873768, rowP 18616041 33453357, rowP 6913922 30348892, rowP 348085 20177015, rowP 2337672 8234701, rowP 11846611 740878, rowP 23923148 1597933, rowP 32278462 10359556, rowP 32561544 22463158, rowP 24624982 31605821, rowP 12601717 33026529, rowP 2752832 25985453, rowP 207105 14149213, rowP 6290216 3681498, rowP 17834404 33341, rowP 28828063 5104510, rowP 33546277 16254208, rowP 29532050 27676260, rowP 18875778 33422666, rowP 7126685 30500999, rowP 403080 20432711, rowP 2206259 8460834, rowP 11597223 819689, rowP 23685654 1488381, rowP 32176535 10118691, rowP 32648263 22216409, rowP 24855188 31481682, rowP 12855531 33089645, rowP 2898080 26202956, rowP 168151 14407839, rowP 6087345 3846568, rowP 17573259 18895, rowP 28644636 4918071, rowP 33536087 15992863, rowP 29700402 27476104, rowP 19135004 33387929, rowP 7341794 30649771, rowP 462054 20687519, rowP 2078388 8688987, rowP 11349095 902377, rowP 23446481 1382545, rowP 32070866 9879445, rowP 32731125 21968339, rowP 25083430 31353970, rowP 13110298 33148797, rowP 3046702 26418169, rowP 133233 14667041]⟩
def rowsW_row89 : TRow := ⟨318363, [rowP 29097496 28165177, rowP 18094695 33502622, rowP 6391907 29953722, rowP 206917 19404037, rowP 2825862 7458701, rowP 12857275 464367, rowP 24971384 2137182, rowP 32731864 11588366, rowP 32015510 23796428, rowP 23202926 32275126, rowP 10976310 32519657, rowP 1831762 24400101, rowP 627855 12230444, rowP 8004235 2476524, rowP 20041771 320677, rowP 30344822 6908323, rowP 33439293 18739392, rowP 27681067 29527941, rowP 16129536 33541925, rowP 4922122 28648683, rowP 13416 17448033, rowP 4011453 5890973, rowP 14792043 117862, rowP 26627372 3196001, rowP 33229232 13489950, rowP 31090002 25530450, rowP 21346272 32920285, rowP 9174965 31733176, rowP 1042795 22599844, rowP 1270451 10372901, rowP 9736977 1548623, rowP 21944039 815420, rowP 31405925 8562849, rowP 33095459 20674637, rowP 26114977 30715694, rowP 14173267 33351124, rowP 3615055 27180701, rowP 50006 15482822, rowP 5372260 4472665, rowP 16754059 15, rowP 28148162 4441229, rowP 33500788 15436653, rowP 29968044 27144328, rowP 19426905 33343872, rowP 7477965 30741417, rowP 469792 20719668, rowP 2125886 8603261, rowP 11566350 829744, rowP 23775390 1529247, rowP 32266242 10330121, rowP 32527649 22556388, rowP 24420722 31712134, rowP 12252738 32932836, rowP 2488646 25569926, rowP 316187 13535377, rowP 6889607 3223243, rowP 18716393 112445, rowP 29512879 5855776, rowP 33542803 17401756, rowP 28665034 28615913, rowP 17471170 33540073, rowP 5908603 29557991, rowP 120618 18785379, rowP 3182418 6945813]⟩
def rowsW_row90 : TRow := ⟨327687, [rowP 29008152 28261081, rowP 17833210 33521165, rowP 6085963 29706720, rowP 132933 18885017, rowP 3200417 6920973, rowP 13625965 298605, rowP 25759361 2606964, rowP 33024805 12595014, rowP 31484726 24849645, rowP 21973783 32729352, rowP 9646516 31963660, rowP 1183793 22967542, rowP 1172061 10616523, rowP 9617679 1604344, rowP 21943470 815236, rowP 31469364 8676862, rowP 33032721 20928544, rowP 25786264 30930378, rowP 13657275 33261782, rowP 3219165 26659232, rowP 128959 14701036, rowP 6061420 3868044, rowP 17801400 31290, rowP 28986315 5270136, rowP 33554401 16745344, rowP 29029946 28237825, rowP 17865016 33519129, rowP 6110544 29727007, rowP 136967 18916632, rowP 3181718 6946782, rowP 13594667 304621, rowP 25732426 2589926, rowP 33016831 12564156, rowP 31500034 24821691, rowP 22004078 32719451, rowP 9675378 31977179, rowP 1195580 22997153, rowP 1160386 10646178, rowP 9588869 1617973, rowP 21913138 805451, rowP 31453950 8648966, rowP 33040577 20897657, rowP 25813134 30913239, rowP 13688596 33267680, rowP 3237962 26684970, rowP 125045 14732666, rowP 6036916 3888424, rowP 17769587 29375, rowP 28964433 5246964, rowP 33554310 16713473, rowP 29051695 28214529, rowP 17896818 33517032, rowP 6135163 29747246, rowP 141061 18948239, rowP 3163068 6972627, rowP 13563380 310697, rowP 25705459 2572940, rowP 33008798 12533314, rowP 31515290 24793708, rowP 22034353 32709493, rowP 9704265 31990642, rowP 1207424 23026742, rowP 1148767 10675856, rowP 9560084 1631655]⟩
def rowsW_row91 : TRow := ⟨335706, [rowP 28918062 28356284, rowP 17571468 33535621, rowP 5785891 29452616, rowP 75201 18363939, rowP 3595685 6398283, rowP 14401579 169045, rowP 26520483 3119114, rowP 33254299 13617993, rowP 30881260 25862968, rowP 20712939 33086264, rowP 8369351 31295576, rowP 672775 21480615, rowP 1877095 9066094, rowP 11316687 913496, rowP 23774303 1528749, rowP 32364641 10571803, rowP 32339836 23044578, rowP 23713597 32053393, rowP 11253632 32619090, rowP 1846542 24429011, rowP 691610 12009797, rowP 8427165 2225527, rowP 20777778 483951, rowP 30917287 7747633, rowP 33241603 20001951, rowP 26466080 30473962, rowP 14335539 33375806, rowP 3554507 27103636, rowP 81644 15124072, rowP 5836395 4058197, rowP 17638118 22102, rowP 28964022 5246529, rowP 33554299 16843947, rowP 28871910 28404482, rowP 17504805 33538647, rowP 5735562 29408797, rowP 69022 18297494, rowP 3637072 6345935, rowP 14467657 159727, rowP 26574731 3157976, rowP 33266735 13683556, rowP 30845010 25918995, rowP 20648039 33101789, rowP 8311671 31262019, rowP 654194 21416523, rowP 1907884 9006889, rowP 11379828 891902, rowP 23834899 1556700, rowP 32389200 10633851, rowP 32314784 23106429, rowP 23652781 32080861, rowP 11190664 32596995, rowP 1816225 24369563, rowP 710700 11945854, rowP 8485110 2192430, rowP 20842553 499992, rowP 30953091 7803947, rowP 33228646 20067413, rowP 26411525 30512392, rowP 14269537 33365962, rowP 3513539 27050961, rowP 88352 15057678, rowP 5887072 4014781, rowP 17704755 25659]⟩
def rowsW_row92 : TRow := ⟨342295, [rowP 28827231 28450780, rowP 17309531 33545985, rowP 5491858 29191549, rowP 33779 17841311, rowP 4011065 5891428, rowP 15182411 75971, rowP 27252472 3672103, rowP 33419451 14653309, rowP 30208094 26831392, rowP 19428086 33343683, rowP 7154243 30520336, rowP 303196 19952381, rowP 2735691 7595136, rowP 13080953 412234, rowP 25509155 2451427, rowP 33016681 12563578, rowP 31372842 25050223, rowP 21503986 32874812, rowP 8971470 31627984, rowP 837697 22012359, rowP 1686260 9446593, rowP 11038971 1011825, rowP 23625334 1461268, rowP 32352602 10541648, rowP 32302732 23135934, rowP 23503827 32146915, rowP 10914300 32496668, rowP 1628679 23988098, rowP 879655 11416006, rowP 9089323 1865097, rowP 21631320 717556, rowP 31437901 8620055, rowP 32982802 21119327, rowP 25395431 31171705, rowP 12951469 33112412, rowP 2663416 25847807, rowP 328858 13471687, rowP 7263381 2958318, rowP 19559198 232260, rowP 30287296 6829718, rowP 33402109 19032851, rowP 27148360 29964874, rowP 15050199 33465307, rowP 3925257 27561563, rowP 42731 15580556, rowP 5590525 4273899, rowP 17442312 13188, rowP 28919300 5199445, rowP 33553905 16910080, rowP 28734407 28545842, rowP 17176717 33549674, rowP 5393898 29101787, rowP 25877 17708681, rowP 4097673 5790670, rowP 15314724 63865, rowP 27355927 3755470, rowP 33435749 14785171, rowP 30128051 26937440, rowP 19296808 33364157, rowP 7045708 30443698, rowP 278568 19821818, rowP 2808848 7484225, rowP 13210669 383475, rowP 25622332 2521028]⟩
def rowsW_row93 : TRow := ⟨347360, [rowP 28735665 28544563, rowP 17047465 33552255, rowP 5204023 28923663, rowP 8706 17317645, rowP 4445921 5401181, rowP 15966747 19587, rowP 27953140 4264275, rowP 33519615 15696918, rowP 29468556 27750130, rowP 18127061 33500041, rowP 6010159 29643663, rowP 78303 18396260, rowP 3739001 6218810, rowP 14889393 106550, rowP 27124230 3570616, rowP 33415309 14621105, rowP 30148773 26910154, rowP 19201055 33378420, rowP 6860983 30310260, rowP 217209 19468155, rowP 3086195 7080261, rowP 13819875 262703, rowP 26252375 2931771, rowP 33241948 13554240, rowP 30773491 26028121, rowP 20264988 33187895, rowP 7752964 30920690, rowP 424846 20528881, rowP 2490213 7981960, rowP 12762630 487400, rowP 25341193 2350391, rowP 33000250 12500753, rowP 31340118 25107693, rowP 21314446 32929259, rowP 8682400 31472417, rowP 700354 21574037, rowP 1953529 8920162, rowP 11722048 779707, rowP 24394467 1828890, rowP 32691219 11465014, rowP 31846302 24152690, rowP 22345072 32603584, rowP 9645433 31963152, rowP 1042588 22599283, rowP 1478370 9890976, rowP 10702448 1138412, rowP 23416126 1369430, rowP 32316137 10451324, rowP 32289942 23167074, rowP 23352589 32212222, rowP 10638067 32390858, rowP 1450128 23600365, rowP 1066709 10890370, rowP 9708061 1562025, rowP 22410230 973921, rowP 31876561 9463889, rowP 32669197 22154938, rowP 24332815 31756798, rowP 11656181 32753760, rowP 1921283 24573128, rowP 720253 11914197, rowP 8743014 2048788, rowP 21380955 644003, rowP 31374316 8506809]⟩
def rowsW_row94 : TRow := ⟨350828, [rowP 28643368 28637628, rowP 16785333 33554430, rowP 4922545 28649105, rowP 7 16793450, rowP 4899592 4928290, rowP 16752864 17, rowP 28620392 4893860, rowP 33554400 16744746, rowP 28666300 28614642, rowP 16817802 33554382, rowP 4945543 28672025, rowP 70 16825919, rowP 4876682 4951299, rowP 16720395 96, rowP 28597372 4870962, rowP 33554306 16712278, rowP 28689186 28591610, rowP 16850271 33554272, rowP 4968585 28694901, rowP 196 16858388, rowP 4853818 4974353, rowP 16687926 237, rowP 28574308 4848109, rowP 33554149 16679809, rowP 28712028 28568535, rowP 16882739 33554100, rowP 4991672 28717732, rowP 384 16890856, rowP 4830998 4997450, rowP 16655458 441, rowP 28551199 4825300, rowP 33553929 16647341, rowP 28734826 28545415, rowP 16915207 33553864, rowP 5014802 28740518, rowP 636 16923324, rowP 4808223 5020592, rowP 16622990 708, rowP 28528047 4802536, rowP 33553646 16614873, rowP 28757579 28522252, rowP 16947675 33553566, rowP 5037977 28763260, rowP 950 16955792, rowP 4785493 5043778, rowP 16590522 1038, rowP 28504850 4779817, rowP 33553300 16582405, rowP 28780286 28499044, rowP 16980142 33553204, rowP 5061196 28785956, rowP 1327 16988259, rowP 4762808 5067007, rowP 16558056 1431, rowP 28481610 4757143, rowP 33552892 16549939, rowP 28802949 28475793, rowP 17012609 33552780, rowP 5084458 28808608, rowP 1767 17020725, rowP 4740167 5090281, rowP 16525590 1887, rowP 28458325 4734514, rowP 33552421 16517473]⟩
def rowsW_row95 : TRow := ⟨358031, [rowP 28550348 28729970, rowP 16523198 33552508, rowP 4647579 28368026, rowP 7691 16269240, rowP 5371383 4473478, rowP 17539034 17305, rowP 29252234 5558977, rowP 33523671 17792701, rowP 27805289 29420655, rowP 15508295 33506376, rowP 3968254 27612596, rowP 69185 15255151, rowP 6137012 3805668, rowP 18552075 94145, rowP 29908375 6334629, rowP 33431502 18804463, rowP 27019792 30064977, rowP 14498044 33398899, rowP 3335898 26817433, rowP 191946 14246643, rowP 6941658 3185424, rowP 19558609 232161, rowP 30516365 7148574, rowP 33278262 19808792, rowP 26196735 30660574, rowP 13496151 33230470, rowP 2752832 25985453, rowP 375524 13247415, rowP 7782371 2615021, rowP 20554943 430847, rowP 31073974 7997826, rowP 33064513 20802003, rowP 25339137 31205260, rowP 12506290 33001708, rowP 2221192 25119706, rowP 619247 12261131, rowP 8656068 2096550, rowP 21537424 689475, rowP 31579157 8879273, rowP 32791040 21780456, rowP 24450143 31697040, rowP 11532090 32713452, rowP 1742928 24223368, rowP 922220 11291407, rowP 9559544 1631913, rowP 22502450 1007096, rowP 32030062 9789681, rowP 32458844 22740562, rowP 23533012 32134109, rowP 10577123 32366758, rowP 1319795 23299725, rowP 1283333 10341799, rowP 10489488 1222812, rowP 23446481 1382545, rowP 32425036 10725711, rowP 32069144 23678801, rowP 22591109 32514865, rowP 9644892 31962898, rowP 953344 22352165, rowP 1701262 9415789, rowP 11442488 870750, rowP 24366057 1814446, rowP 32762629 11683933, rowP 31623370 24591732]⟩
def rowsW_row96 : TRow := ⟨363828, [rowP 28456608 28821582, rowP 16261126 33546492, rowP 4379276 28080581, rowP 31751 15745525, rowP 5860577 4037436, rowP 18323530 71411, rowP 29846776 6257635, rowP 33427547 18836691, rowP 26889781 30164187, rowP 14206529 33356315, rowP 3085503 26473194, rowP 285039 13697750, rowP 7507001 2793722, rowP 20362545 387573, rowP 31039256 7941539, rowP 33048813 20865015, rowP 25169992 31304303, rowP 12190815 32915366, rowP 1998830 24719148, rowP 787786 11696555, rowP 9293644 1761519, rowP 22347328 951641, rowP 32016010 9759089, rowP 32423957 22831508, rowP 23323256 32224686, rowP 10244474 32230314, rowP 1135691 22844973, rowP 1532385 9772208, rowP 11193483 956441, rowP 24247859 1755083, rowP 32762266 11682794, rowP 31562432 24706424, rowP 21377505 32911412, rowP 8396946 31311522, rowP 509143 20879019, rowP 2507575 7953818, rowP 13177780 390665, rowP 26035391 2785748, rowP 33266735 13683556, rowP 30477268 26461405, rowP 19362172 33354096, rowP 6676177 30172886, rowP 128663 18851022, rowP 3698605 6268889, rowP 15216522 72749, rowP 27682885 4028045, rowP 33521786 15731112, rowP 29184880 28069905, rowP 17307739 33546041, rowP 5108194 28831630, rowP 6 16791656, rowP 5087460 4742907, rowP 17278871 7501, rowP 29165422 5463183, rowP 33523562 17794492, rowP 27704816 29507593, rowP 15245281 33484344, rowP 3716715 27308041, rowP 125118 14732073, rowP 6653131 3398953, rowP 19333631 195909, rowP 30460577 7069456, rowP 33272036 19842484, rowP 26059463 30752725]⟩
def rowsW_row97 : TRow := ⟨367969, [rowP 28362156 28912459, rowP 15999180 33536381, rowP 4117782 27786926, rowP 72162 15222818, rowP 6366425 3620832, rowP 19104629 162219, rowP 30402240 6987747, rowP 33266404 19872638, rowP 25924297 30841563, rowP 12920445 33105115, rowP 2303808 25262229, rowP 645739 12167395, rowP 8972529 1925891, rowP 22130166 876873, rowP 31974501 9669649, rowP 32412211 22861778, rowP 23172368 32287760, rowP 9974134 32113221, rowP 986786 22446193, rowP 1773200 9270253, rowP 11846611 740878, rowP 24971905 2137474, rowP 33024954 12595593, rowP 31021182 25642000, rowP 20200858 33201394, rowP 7261411 30594757, rowP 211937 19435511, rowP 3415831 6630867, rowP 14889987 106482, rowP 27532276 3900739, rowP 33517532 15665115, rowP 29141078 28117845, rowP 17111795 33551095, rowP 4875418 28601859, rowP 5867 16333554, rowP 5517234 4339861, rowP 17998163 44485, rowP 29723366 6106125, rowP 33435323 18772822, rowP 26836454 30204304, rowP 14011244 33324855, rowP 2898080 26202956, rowP 375650 13246831, rowP 8005254 2475898, rowP 21064417 557016, rowP 31469942 8677909, rowP 32781147 21812009, rowP 24186440 31829736, rowP 11005664 32530443, rowP 1397291 23480415, rowP 1308590 10281325, rowP 10794465 1102980, rowP 23983467 1626476, rowP 32712035 11527787, rowP 31577468 24678323, rowP 21282027 32938331, rowP 8198254 31195135, rowP 424579 20527716, rowP 2772654 7538859, rowP 13789096 268245, rowP 26655087 3216145, rowP 33406997 14557907, rowP 29865614 27273348, rowP 18222938 33492025]⟩
def rowsW_row98 : TRow := ⟨370402, [rowP 28266997 29002595, rowP 15737424 33522179, rowP 3863243 27487224, rowP 128885 14701629, rowP 6888158 3224300, rowP 19880616 289527, rowP 30916965 7747130, rowP 33040871 20896498, rowP 24913611 31449436, rowP 11657889 32754308, rowP 1628936 23988638, rowP 1148115 10677527, rowP 10518493 1211119, rowP 23833814 1556197, rowP 32701281 11495255, rowP 31531630 24763593, rowP 21062105 32998026, rowP 7891765 31008300, rowP 322025 20048560, rowP 3124178 7026855, rowP 14531994 150912, rowP 27354999 3754717, rowP 33510707 15566749, rowP 29119107 28141752, rowP 16948273 33553559, rowP 4669620 28391048, rowP 22521 15908206, rowP 5936095 3973111, rowP 18682950 108588, rowP 30228599 6750489, rowP 33295689 19712349, rowP 25950998 30824161, rowP 12823969 33082025, rowP 2188715 25062783, rowP 748758 11821055, rowP 9411719 1703250, rowP 22717235 1086736, rowP 32278690 10360109, rowP 32069390 23678256, rowP 22221260 32646600, rowP 8941687 31612291, rowP 600936 21227267, rowP 2456277 8037325, rowP 13338267 356235, rowP 26387865 3025474, rowP 33379763 14362592, rowP 29906887 27221674, rowP 18158231 33497496, rowP 5539105 29234336, rowP 3488 17119313, rowP 5040540 4788661, rowP 17475352 14531, rowP 29470120 5806110, rowP 33464407 18512901, rowP 26940569 30125669, rowP 14010654 33324757, rowP 2824534 26093742, rowP 432947 12990415, rowP 8343337 2273952, rowP 21569696 699059, rowP 31775300 9258410, rowP 32527443 22556949, rowP 23352039 32212457, rowP 10032450 32138957]⟩
def rowsW_row99 : TRow := ⟨371110, [rowP 28171137 29091985, rowP 15475921 33503889, rowP 3615797 27181639, rowP 201865 14182467, rowP 7424978 2848446, rowP 20649784 453056, rowP 31389413 8533512, rowP 32751829 21904272, rowP 23862716 31984801, rowP 10426563 32306033, rowP 1065870 22661822, rowP 1787756 9241230, rowP 12128959 656772, rowP 25453129 2417428, rowP 33209629 13393315, rowP 30420812 26540783, rowP 18876371 33422591, rowP 5984820 29622416, rowP 19168 17578979, rowP 4807804 5021018, rowP 17277675 7465, rowP 29426382 5755711, rowP 33457628 18576883, rowP 26784407 30243139, rowP 13689184 33267790, rowP 2575670 25709800, rowP 575838 12419425, rowP 8973058 1925613, rowP 22378509 962650, rowP 32189392 10148506, rowP 32109685 23588262, rowP 22190538 32657106, rowP 8797452 31535208, rowP 525290 20942535, rowP 2682618 7676814, rowP 13884996 251174, rowP 26943423 3430935, rowP 33477801 15175521, rowP 29294766 27947977, rowP 17078734 33551722, rowP 4669206 28390616, rowP 29857 15776741, rowP 6137937 3804909, rowP 19073654 157909, rowP 30535658 7176162, rowP 33168336 20355783, rowP 25282197 31238898, rowP 11938081 32841392, rowP 1699426 24134881, rowP 1136772 10706671, rowP 10611197 1174165, rowP 24042595 1654741, rowP 32811517 11839995, rowP 31290607 25193655, rowP 20455891 33146159, rowP 7260426 30594078, rowP 172254 19175181, rowP 3740129 6217416, rowP 15674408 36284, rowP 28316401 4598456, rowP 33553251 16976210, rowP 28024270 29226262, rowP 15277617 33487278, rowP 3493315 27024799]⟩
def rowsW_row100 : TRow := ⟨370118, [rowP 28074581 29180623, rowP 15214736 33481515, rowP 3375580 26870339, rowP 291030 13665839, rowP 7976066 2493842, rowP 21410445 652447, rowP 31818171 9344542, rowP 32400406 22892025, rowP 22776806 32445013, rowP 9233979 31763027, rowP 618764 21291573, rowP 2559044 7871119, rowP 13787331 268564, rowP 26968758 3450272, rowP 33492569 15337793, rowP 29097090 28165616, rowP 16653664 33553977, rowP 4290948 27982933, rowP 84875 15091764, rowP 6783059 3301615, rowP 20009916 314390, rowP 31125015 8081491, rowP 32867427 21529066, rowP 24098922 31872499, rowP 10547519 32354952, rowP 1065660 22661262, rowP 1847360 9123824, rowP 12381975 585957, rowP 25787777 2625016, rowP 33307437 13908986, rowP 30028745 27066625, rowP 18093503 33502716, rowP 5298397 29012889, rowP 1819 16530119, rowP 5663754 4208765, rowP 18585548 97740, rowP 30326050 6882567, rowP 33215788 20131065, rowP 25367044 31188663, rowP 11907001 32831996, rowP 1628422 23987558, rowP 1245779 10432970, rowP 11009033 1022754, rowP 24540347 1904127, rowP 33000402 12501331, rowP 30862676 25891753, rowP 19523635 33328112, rowP 6390498 29952612, rowP 42475 17970297, rowP 4626407 5208602, rowP 17147843 4094, rowP 29427167 5756612, rowP 33442922 18708330, rowP 26571819 30398549, rowP 13302399 33190644, rowP 2302901 25260681, rowP 758735 11788902, rowP 9678628 1575734, rowP 23235666 1292921, rowP 32573728 11125209, rowP 31592731 24649665, rowP 20933513 33031451, rowP 7559197 30795172, rowP 206543 19401675]⟩
def rowsW_row101 : TRow := ⟨367495, [rowP 27977335 29268504, rowP 14953933 33455064, rowP 3142725 26553495, rowP 396294 13152248, rowP 8540582 2161031, rowP 22160928 887262, rowP 32201957 10177796, rowP 31987975 23855899, rowP 21661247 32827798, rowP 8087411 31128601, rowP 290919 19888005, rowP 3455204 6579226, rowP 15476517 50496, rowP 28362589 4642385, rowP 33546221 17302016, rowP 27581120 29612737, rowP 14433133 33389869, rowP 2843590 26122217, rowP 517701 12641618, rowP 9001815 1910537, rowP 22655339 1063443, rowP 32400842 10663520, rowP 31759107 24328236, rowP 21156786 32972719, rowP 7642744 30849757, rowP 201680 19370783, rowP 3780722 6167497, rowP 16000374 17994, rowP 28736503 5010720, rowP 33521599 17826302, rowP 27174332 29944408, rowP 13914628 33308415, rowP 2558091 25681792, rowP 655021 12135036, rowP 9470658 1674594, rowP 23143998 1255004, rowP 32584436 11155227, rowP 31515575 24793182, rowP 20648039 33101789, rowP 7207018 30557139, rowP 128663 18851022, rowP 4118959 5766152, rowP 16524992 1896, rowP 29098713 5390571, rowP 33480589 18349562, rowP 26757367 30263192, rowP 13398924 33210782, rowP 2286510 25232653, rowP 808121 11632997, rowP 9946651 1453431, rowP 23626425 1461756, rowP 32752560 11652436, rowP 31257619 25250284, rowP 20135503 33214882, rowP 6780658 30251035, rowP 71940 18329231, rowP 4469586 5375583, rowP 17049856 2215, rowP 29448864 5781566, rowP 33423232 18871283, rowP 26330634 30568777, rowP 12886526 33097066, rowP 2029110 24775238, rowP 976849 11135992]⟩
def rowsW_row102 : TRow := ⟨363309, [rowP 27879406 29355623, rowP 14693575 33424540, rowP 2917359 26231281, rowP 517554 12642198, rowP 9117665 1850519, rowP 22899583 1156985, rowP 32539623 11030782, rowP 31516147 24792132, rowP 20521552 33131265, rowP 6993855 30406626, rowP 84755 18461477, rowP 4468367 5376899, rowP 17179108 4814, rowP 29617963 5979522, rowP 33369850 19259040, rowP 25896560 30859564, rowP 12253889 32933159, rowP 1671320 24077004, rowP 1308127 10282428, rowP 11410015 881677, rowP 25142898 2234508, rowP 33216266 13425709, rowP 30168358 26884257, rowP 18061131 33505232, rowP 5085316 28809441, rowP 19254 15973661, rowP 6290216 3681498, rowP 19655798 248793, rowP 31073974 7997826, rowP 32820168 21686254, rowP 23713052 32053640, rowP 9913734 32086285, rowP 757669 21762104, rowP 2439079 8065567, rowP 13820463 262598, rowP 27202137 3632027, rowP 33531188 15894382, rowP 28525913 28753988, rowP 15572460 33511119, rowP 3434043 26947502, rowP 322492 13503526, rowP 8342820 2274252, rowP 22069149 856461, rowP 32215402 10209311, rowP 31917479 24005451, rowP 21376930 32911576, rowP 7724602 30902553, rowP 196509 19337517, rowP 3885524 6040397, rowP 16295971 6903, rowP 29031988 5318789, rowP 33477458 18382481, rowP 26624952 30360185, rowP 13110298 33148797, rowP 2076371 24861777, rowP 987796 11105424, rowP 10581012 1186127, rowP 24366057 1814446, rowP 33017131 12565314, rowP 30681648 26165599, rowP 18939597 33414495, rowP 5734662 29408010, rowP 187 16856594, rowP 5615636 4251477]⟩
def rowsW_row103 : TRow := ⟨357639, [rowP 27780800 29441974, rowP 14433725 33389952, rowP 2699606 25903874, rowP 654691 12136185, rowP 9706434 1562781, rowP 23624788 1461024, rowP 32830160 11900950, rowP 30986763 25697067, rowP 19363353 33353912, rowP 5959981 29601506, rowP 1793 17022518, rowP 5589634 4274696, rowP 18877557 131990, rowP 30719878 7445702, rowP 32965874 21182020, rowP 24069694 31886641, rowP 10154316 32191890, rowP 797284 21887673, rowP 2438768 8066078, rowP 13948983 240103, rowP 27405787 3796135, rowP 33547258 16286662, rowP 28146403 29114823, rowP 14920471 33451371, rowP 2972482 26311590, rowP 525884 12609580, rowP 9264598 1776030, rowP 23174026 1267354, rowP 32680718 11433659, rowP 31241497 25277776, rowP 19846938 33271208, rowP 6339579 29912310, rowP 16138 17512914, rowP 5228853 4607158, rowP 18389965 77694, rowP 30441070 7042018, rowP 33087746 20706792, rowP 24508365 31666954, rowP 10607861 32378948, rowP 953542 22352729, rowP 2190192 8489048, rowP 13466660 329869, rowP 27021686 3490914, rowP 33525745 15796528, rowP 28502285 28777121, rowP 15408805 33498532, rowP 3257162 26711154, rowP 410973 13086538, rowP 8829187 2002107, rowP 22717794 1086948, rowP 32517676 10970937, rowP 31483863 24851217, rowP 20327897 33174399, rowP 6728102 30211883, rowP 44815 18002681, rowP 4877947 4950027, rowP 17900994 37679, rowP 30150578 6646660, rowP 33195670 20228204, rowP 24940424 31434535, rowP 11066682 32552664, rowP 1123332 22813017, rowP 1954089 8919106, rowP 12987167 433700]⟩
def rowsW_row104 : TRow := ⟨350687, [rowP 27681522 29527552, rowP 14174448 33351309, rowP 2489586 25571453, rowP 807571 11634704, rowP 10305991 1298255, rowP 24334950 1798710, rowP 33072699 12785698, rowP 30401891 26567169, rowP 18192374 33494641, rowP 4992097 28718152, rowP 42645 15581749, rowP 6809157 3282299, rowP 20554360 430713, rowP 31655164 9023402, rowP 32339836 23044578, rowP 22129032 32677940, rowP 8171393 31179118, rowP 238737 19597446, rowP 3884759 6041316, rowP 16556860 1447, rowP 29383233 5706384, rowP 33384065 19162071, rowP 25758351 30948107, rowP 11844896 32813026, rowP 1384584 23451186, rowP 1700737 9416864, rowP 12572014 535564, rowP 26387375 3025132, rowP 33474612 15142608, rowP 28871910 28404482, rowP 15801648 33526044, rowP 3414385 26921660, rowP 382513 13215095, rowP 8828661 2002391, rowP 22839635 1133621, rowP 32606276 11217017, rowP 31290907 25193138, rowP 19814423 33277226, rowP 6211574 29809567, rowP 5788 17217889, rowP 5541769 4317692, rowP 18943747 140476, rowP 30828925 7610731, rowP 32876424 21498492, rowP 23652781 32080861, rowP 9615516 31949066, rowP 592197 21195376, rowP 2900096 7348507, rowP 14923442 102729, rowP 28244625 4530849, rowP 33537412 17532716, rowP 27096295 30005654, rowP 13430734 33217290, rowP 2108063 24919141, rowP 1055345 10920786, rowP 11009594 1022549, rowP 25001786 2154240, rowP 33235911 13523555, rowP 29947215 27170776, rowP 17438130 33541409, rowP 4466336 28175339, rowP 113455 14829381, rowP 7426963 2847113, rowP 21286634 617385]⟩
def rowsW_row105 : TRow := ⟨342332, [rowP 27581578 29612352, rowP 13915806 33308619, rowP 2287414 25234202, rowP 976045 11138244, rowP 10915420 1057345, rowP 25028509 2169302, rowP 33266514 13682381, rowP 29763815 27399042, rowP 17014402 33552755, rowP 4096107 27761954, rowP 207011 14149803, rowP 8116226 2408422, rowP 22192235 897904, rowP 32412645 10693768, rowP 31500321 24821166, rowP 20104857 33221113, rowP 6340047 29912682, rowP 6706 17251541, rowP 5614297 4252670, rowP 19170105 171522, rowP 31022129 7913954, rowP 32731495 21967202, rowP 23081100 32325078, rowP 8942216 31612570, rowP 382005 20336999, rowP 3495507 6526792, rowP 16065846 15088, rowP 29142694 5438348, rowP 33415079 18935105, rowP 25840978 30895402, rowP 11813300 32803273, rowP 1320028 23300276, rowP 1832577 9152732, rowP 12986002 433970, rowP 26838846 3351920, rowP 33527611 15828944, rowP 28289766 28981156, rowP 14854758 33443923, rowP 2788578 26039667, rowP 682583 12040363, rowP 10036282 1413792, rowP 24189658 1726280, rowP 33065230 12755330, rowP 30343415 26648041, rowP 17962200 33512531, rowP 4737252 28461147, rowP 84995 15090574, rowP 7317927 2920923, rowP 21286058 617224, rowP 32043805 9819757, rowP 31931440 23976136, rowP 21028970 33006743, rowP 7099167 30481607, rowP 60325 18198675, rowP 4924237 4903636, rowP 18227703 62819, rowP 30498393 7122980, rowP 32999335 21057147, rowP 23949809 31943918, rowP 9793256 32031699, rowP 609419 21257988, rowP 2937371 7293879, rowP 15119564 82091, rowP 28482038 4757560]⟩
def rowsW_row106 : TRow := ⟨333049, [rowP 27480975 29696369, rowP 13657862 33261894, rowP 2093201 24892306, rowP 1159949 10647291, rowP 11533793 840418, rowP 25703940 2571986, rowP 33411027 14588316, rowP 29075027 28189438, rowP 15835257 33527967, rowP 3277477 26738744, rowP 493676 12737249, rowP 9499361 1660741, rowP 23774303 1528749, rowP 32983267 12436837, rowP 30458847 26487413, rowP 18028755 33507685, rowP 4692533 28414888, rowP 105772 14896271, rowP 7589344 2739481, rowP 21725050 746186, rowP 32278462 10359556, rowP 31608778 24619392, rowP 20200858 33201394, rowP 6314178 29892086, rowP 2868 17087448, rowP 5836395 4058197, rowP 19591213 237675, rowP 31308661 8391987, rowP 32505162 22617308, rowP 22314433 32614330, rowP 8114690 31145083, rowP 186723 19273321, rowP 4270480 5594347, rowP 17409270 11910, rowP 30090444 6567763, rowP 33132675 20515388, rowP 24333349 31756529, rowP 10063288 32152460, rowP 654194 21416523, rowP 2918370 7321669, rowP 15216522 72749, rowP 28644636 4918071, rowP 33480589 18349562, rowP 26223092 30642655, rowP 12126661 32896996, rowP 1397291 23480415, rowP 1803177 9210634, rowP 13050455 419152, rowP 26995953 3471113, rowP 33542958 16156857, rowP 27951356 29291749, rowP 14269537 33365962, rowP 2403308 25429716, rowP 943968 11228951, rowP 10948096 1045199, rowP 25172580 2251623, rowP 33318715 13974758, rowP 29488598 27726907, rowP 16455281 33551342, rowP 3655049 27231101, rowP 355429 13342116, rowP 8945388 1940186, rowP 23205687 1280450, rowP 32811693 11840566]⟩
def rowsW_row107 : TRow := ⟨322636, [rowP 27379718 29779597, rowP 13400681 33211143, rowP 1907054 24545952, rowP 1359103 10162324, rowP 12160166 647807, rowP 26359761 3005876, rowP 33505806 15500797, rowP 28338216 28935268, rowP 14660768 33420401, rowP 2541201 25654765, rowP 900526 11354513, rowP 10946415 1045822, rowP 25284258 2316745, rowP 33360210 14231777, rowP 29229699 28020464, rowP 15933123 33533184, rowP 3257870 26712117, rowP 533980 12578136, rowP 9766462 1535027, rowP 24159443 1711436, rowP 33118490 12977513, rowP 30048999 27040487, rowP 17210372 33548839, rowP 4052905 27711881, rowP 261590 13826099, rowP 8627149 2112585, rowP 22991835 1193459, rowP 32782044 11745274, rowP 30791368 26001017, rowP 18485109 33467275, rowP 4921699 28648260, rowP 84935 15091169, rowP 7535078 2775149, rowP 21788204 765814, rowP 32352825 10542203, rowP 31452501 24908080, rowP 19749947 33288964, rowP 5859215 29515828, rowP 5039 16366013, rowP 6496581 3518877, rowP 20555525 430982, rowP 31833319 9375275, rowP 32028568 23768012, rowP 20997553 33014941, rowP 6860018 30309554, rowP 22366 17643239, rowP 5517677 4339460, rowP 19300945 190903, rowP 31226538 8251252, rowP 32516228 22587420, rowP 22220695 32646794, rowP 7918308 31024838, rowP 136814 18915446, rowP 4604041 5232139, rowP 18031736 46969, rowP 30536000 7176652, rowP 32912654 21373149, rowP 23412283 32186656, rowP 9027950 31657533, rowP 347721 20175258, rowP 3760967 6191741, rowP 16755255 14, rowP 29765707 6157703, rowP 33215549 20132236]⟩
def rowsW_row108 : TRow := ⟨311126, [rowP 27277814 29862031, rowP 13144323 33156381, rowP 1729075 24195331, rowP 1573313 9683816, rowP 12793583 479803, rowP 26994531 3470020, rowP 33550566 16417094, rowP 27556260 29633622, rowP 13496737 33230587, rowP 1891771 24516629, rowP 1424556 10011801, rowP 12444678 569066, rowP 26706539 3253772, rowP 33538972 16057139, rowP 27829738 29399289, rowP 13850663 33297212, rowP 2061326 24834360, rowP 1282875 10342903, rowP 12097770 665798, rowP 26413972 3043756, rowP 33519653 15697515, rowP 28098123 29159139, rowP 14205938 33356224, rowP 2237663 25148379, rowP 1148333 10676970, rowP 11753018 769954, rowP 26116964 2840068, rowP 33492620 15338389, rowP 28361291 28913284, rowP 14562397 33407596, rowP 2420699 25458541, rowP 1020992 11013848, rowP 11410581 881486, rowP 25815653 2642803, rowP 33457885 14979926, rowP 28619122 28661837, rowP 14919877 33451305, rowP 2610350 25764702, rowP 900912 11353382, rowP 11070617 1000343, rowP 25510176 2452050, rowP 33415463 14622291, rowP 28871496 28404913, rowP 15278213 33487331, rowP 2806530 26066722, rowP 788148 11695415, rowP 10733283 1126469, rowP 25200676 2267898, rowP 33365374 14265649, rowP 29118297 28142632, rowP 15637239 33515657, rowP 3009147 26364461, rowP 682751 12039790, rowP 10398734 1259808, rowP 24887294 2090432, rowP 33307642 13910164, rowP 29359411 27875113, rowP 15996791 33536270, rowP 3218109 26657782, rowP 584771 12386347, rowP 10067123 1400296, rowP 24570175 1919734, rowP 33242292 13556001, rowP 29594728 27602480]⟩
def rowsW_row109 : TRow := ⟨299134, [rowP 27175270 29943667, rowP 12888853 33097620, rowP 1559361 23840635, rowP 1802368 9212235, rowP 13433078 336664, rowP 27606854 3963399, rowP 33545174 17334468, rowP 26732211 30281772, rowP 12348918 32959464, rowP 1333148 23331279, rowP 2061901 8719022, rowP 13980993 234661, rowP 28026487 4330173, rowP 33517413 17891105, rowP 26278167 30604974, rowP 11813871 32803450, rowP 1123977 22814691, rowP 2337672 8234701, rowP 14531994 150912, rowP 28433707 4710684, rowP 33471179 18446514, rowP 25813638 30912917, rowP 11284301 32629751, rowP 932080 22291440, rowP 2629377 7759808, rowP 15085473 85511, rowP 28828063 5104510, rowP 33406522 19000080, rowP 25339137 31205260, rowP 10760793 32438557, rowP 757669 21762104, rowP 2936695 7294865, rowP 15640818 38530, rowP 29209121 5511218, rowP 33323515 19551193, rowP 24855188 31481682, rowP 10243923 32230082, rowP 600936 21227267, rowP 3259286 6840387, rowP 16197418 10021, rowP 29576460 5930358, rowP 33222248 20099245, rowP 24362324 31741877, rowP 9734264 32004553, rowP 462054 20687519, rowP 3596795 6396874, rowP 16754657 15, rowP 29929674 6361467, rowP 33102834 20643631, rowP 23861090 31985558, rowP 9232376 31762221, rowP 341176 20143456, rowP 3948849 5964816, rowP 17311922 8522, rowP 30268374 6804071, rowP 32965403 21183750, rowP 23352039 32212457, rowP 8738815 31503352, rowP 238435 19595678, rowP 4315059 5544690, rowP 17868596 35535, rowP 30592187 7257680, rowP 32810109 21719007, rowP 22835732 32422322]⟩
def rowsW_row110 : TRow := ⟨286572, [rowP 27072091 30024499, rowP 12634331 33034875, rowP 1398007 23482059, rowP 2046047 8748041, rowP 14077674 218609, rowP 28195386 4484927, rowP 33489647 18250176, rowP 25869289 30877186, rowP 11222983 32608371, rowP 868740 22105947, rowP 2807854 7485718, rowP 15541866 45542, rowP 29230500 5534855, rowP 33295794 19711760, rowP 24596269 31620981, rowP 9854530 32059604, rowP 462332 20688682, rowP 3677546 6295153, rowP 17015598 1693, rowP 30169438 6671606, rowP 32974369 21150681, rowP 23262864 32250138, rowP 8539541 31392813, rowP 181924 19241208, rowP 4648405 5185540, rowP 18487488 87400, rowP 31004949 7886402, rowP 32527855 22555827, rowP 21879371 32759799, rowP 7288170 30613147, rowP 29679 17774706, rowP 5712934 4165449, rowP 19946171 302001, rowP 31730581 9169861, rowP 31959699 23916344, rowP 20456474 33146028, rowP 6110082 29726627, rowP 6774 16300500, rowP 6862912 3242757, rowP 21380380 643839, rowP 32340729 10512071, rowP 31274291 25221727, rowP 19005162 33405842, rowP 5014376 28740099, rowP 113385 14829975, rowP 8089457 2424591, rowP 22779039 1110273, rowP 32830681 11902667, rowP 30476923 26461893, rowP 17536645 33537235, rowP 4009513 27661183, rowP 348691 13374489, rowP 9383097 1717269, rowP 24131347 1697702, rowP 33196653 13330908, rowP 29573753 27627266, rowP 16062262 33539191, rowP 3103254 26498212, rowP 710872 11945282, rowP 10733841 1126254, rowP 25426859 2401589, rowP 33435820 14785764, rowP 28571757 28708844, rowP 14593401 33411696]⟩
def rowsW_row111 : TRow := ⟨273309, [rowP 26968283 30104523, rowP 12380821 32968160, rowP 1245101 23119801, rowP 2304110 8291687, rowP 14726390 125816, rowP 28758834 5033460, rowP 33384150 19161479, rowP 24970862 31417541, rowP 10124496 32179043, rowP 501380 20848108, rowP 3656912 6320992, rowP 17113588 3372, rowP 30306168 6855400, rowP 32876761 21497344, rowP 22807117 32433373, rowP 8003216 31077282, rowP 88046 18493779, rowP 5276045 4562550, rowP 19493958 221422, rowP 31578876 8878745, rowP 32042565 23737394, rowP 20520969 33131398, rowP 6060040 29685241, rowP 13488 16104606, rowP 7128642 3052056, rowP 21819181 775542, rowP 32551122 11062423, rowP 30898494 25836159, rowP 18158827 33497447, rowP 4334414 28031178, rowP 279219 13729085, rowP 9177097 1820171, rowP 24042056 1654482, rowP 33203171 13362105, rowP 29467774 27751034, rowP 15768639 33524088, rowP 2861367 26148669, rowP 879847 11415440, rowP 11379828 891902, rowP 26117461 2840401, rowP 33521786 15731112, rowP 27779446 29443150, rowP 13398924 33210782, rowP 1670800 24075927, rowP 1803177 9210634, rowP 13692122 286091, rowP 28003266 4309226, rowP 33500501 18121354, rowP 25867781 30878158, rowP 11097785 32563889, rowP 786881 21855027, rowP 3030469 7159423, rowP 16067040 15037, rowP 29661192 6031141, rowP 33139747 20484311, rowP 23771586 32026929, rowP 8911935 31596539, rowP 227552 19531052, rowP 4536807 5303446, rowP 18456375 84241, rowP 31057584 7971192, rowP 32446846 22772017, rowP 21533411 32866143, rowP 6885743 30328369]⟩
def rowsW_row112 : TRow := ⟨259593, [rowP 26863854 30183733, rowP 12128385 32897493, rowP 1100726 22754058, rowP 2576306 7843619, rowP 15378234 58429, rowP 29295960 5607793, rowP 33228998 20065654, rowP 24040439 31900726, rowP 9058886 31673603, rowP 233310 19565434, rowP 4602806 5233441, rowP 18682356 108520, rowP 31242406 8278201, rowP 32265323 23226518, rowP 20935250 33031007, rowP 6288816 29871812, rowP 7710 16268642, rowP 7101609 3071100, rowP 21912569 805268, rowP 32627679 11278326, rowP 30700792 26137184, rowP 17668752 33530727, rowP 3925641 27562021, rowP 432677 12991580, rowP 9975774 1440483, rowP 24943558 2121642, rowP 33398039 14491779, rowP 28596099 28684732, rowP 14367666 33380500, rowP 2061039 24833836, rowP 1491726 9861380, rowP 13113798 404850, rowP 27657736 4006575, rowP 33523598 17793895, rowP 26032897 30770333, rowP 11160059 32586154, rowP 767346 21793097, rowP 3143770 6999479, rowP 16393944 4378, rowP 29949807 6386941, rowP 32999488 21056569, rowP 23110624 32313074, rowP 8170367 31178505, rowP 94751 18557769, rowP 5324720 4516901, rowP 19688958 254603, rowP 31730852 9170394, rowP 31846039 24153227, rowP 19942648 33253107, rowP 5514575 29212162, rowP 69347 15253365, rowP 7949965 2509958, rowP 22871013 1145817, rowP 32931775 12248951, rowP 30108000 26963734, rowP 16651870 33553963, rowP 3295714 26763410, rowP 692120 12008078, rowP 10917661 1056509, rowP 25816660 2643447, rowP 33505988 15503182, rowP 27852797 29379059, rowP 13365955 33203971, rowP 1599863 23927247]⟩
def rowsW_row113 : TRow := ⟨245436, [rowP 26758809 30262125, rowP 11877083 32822890, rowP 964962 22385032, rowP 2862369 7404274, rowP 16032213 16549, rowP 29805584 6206663, rowP 33024656 20959996, rowP 23081654 32324853, rowP 8031417 31094547, rowP 66164 18265751, rowP 5638557 4231090, rowP 20234392 360063, rowP 32029564 9788593, rowP 31468787 24878617, rowP 19006348 33405683, rowP 4738085 28462005, rowP 222739 14052463, rowP 9118197 1850246, rowP 24218237 1740388, rowP 33290295 13811885, rowP 28985084 28285600, rowP 14790262 33436357, rowP 2205074 25091520, rowP 1424797 10011254, rowP 13081536 412102, rowP 27732150 4070352, rowP 33508156 18022449, rowP 25730404 30965781, rowP 10699662 32414936, rowP 592354 21195952, rowP 3596425 6397343, rowP 17278273 7483, rowP 30554213 7202806, rowP 32669389 22154372, rowP 21910292 32749895, rowP 6992884 30405929, rowP 1775 17021323, rowP 6600475 3438965, rowP 21443366 661943, rowP 32506202 10939925, rowP 30826965 25946705, rowP 17766006 33525268, rowP 3904027 27536211, rowP 470636 12831277, rowP 10247228 1322953, rowP 25313772 2334149, rowP 33464840 15045693, rowP 28097240 29159946, rowP 13559273 33242932, rowP 1628165 23987018, rowP 1969324 8890433, rowP 14306376 182941, rowP 28645059 4918494, rowP 33369585 19260813, rowP 24652609 31591167, rowP 9555767 31920717, rowP 309029 19982496, rowP 4403193 5447673, rowP 18521569 90927, rowP 31226842 8251767, rowP 32226453 23319084, rowP 20710615 33086825, rowP 6008325 29642128, rowP 29928 15775548]⟩
def rowsW_row114 : TRow := ⟨230942, [rowP 26653154 30339694, rowP 11626978 32744370, rowP 837883 22012927, rowP 3162020 6974082, rowP 16687328 240, rowP 30286587 6828755, rowP 32771734 21841832, rowP 22098250 32688267, rowP 7047169 30444738, rowP 963 16956988, rowP 6756518 3321339, rowP 21756065 755791, rowP 32659531 11371011, rowP 30496673 26433896, rowP 17046867 33552264, rowP 3375220 26869861, rowP 729346 11884275, rowP 11285996 924093, rowP 26360252 3006218, rowP 33550579 16417692, rowP 26941520 30124945, rowP 11970325 32851069, rowP 953741 22353293, rowP 2955072 7268097, rowP 16327830 6019, rowP 30070296 6541543, rowP 32876593 21497918, rowP 22437990 32570588, rowP 7342289 30650108, rowP 8667 17316449, rowP 6470470 3539165, rowP 21411594 652777, rowP 32540032 11031906, rowP 30700458 26137680, rowP 17406283 33542634, rowP 3594576 27154739, rowP 628179 12229293, rowP 10947536 1045407, rowP 26062949 2804022, rowP 33539023 16058333, rowP 27225219 29904066, rowP 12315880 32950387, rowP 1076866 22691098, rowP 2754473 7566480, rowP 15968539 19500, rowP 29847900 6259033, rowP 32974057 21151836, rowP 22775131 32445655, rowP 7641741 30849106, rowP 24073 17675664, rowP 6189155 3763072, rowP 21064995 557169, rowP 32413295 10695439, rowP 30897849 25837165, rowP 17765409 33525303, rowP 3819986 27434850, rowP 534429 12576400, rowP 10611753 1173945, rowP 25761381 2608244, rowP 33519769 15699305, rowP 27504118 29677159, rowP 12663484 33042276, rowP 1207202 23026187, rowP 2560313 7869092]⟩
def rowsW_row115 : TRow := ⟨217232, [rowP 26546897 30416435, rowP 11378130 32661952, rowP 719560 21637945, rowP 3474965 6553463, rowP 17342581 9528, rowP 30737911 7472702, rowP 32470990 22708525, rowP 21094067 32989549, rowP 6111005 29727387, rowP 38103 15647127, rowP 7948440 2510902, rowP 23234011 1292230, rowP 33125813 13009145, rowP 29360598 27873768, rowP 15083688 33468739, rowP 2221489 25120225, rowP 1518609 9802268, rowP 13562207 310926, rowP 28291505 4574916, rowP 33402189 19032258, rowP 24624982 31605821, rowP 9292039 31792112, rowP 211937 19435511, rowP 4969859 4858268, rowP 19591213 237675, rowP 31861856 9433606, rowP 31531346 24764118, rowP 18875778 33422666, rowP 4467148 28176216, rowP 341896 13407461, rowP 9946105 1453675, rowP 25256773 2300611, rowP 33483930 15240770, rowP 27754913 29464419, rowP 12855531 33089645, rowP 1232180 23088068, rowP 2594580 7814636, rowP 15804632 28214, rowP 29827144 6233291, rowP 32948226 21246375, rowP 22560641 32526088, rowP 7341794 30649771, rowP 4952 17184832, rowP 6679041 3379385, rowP 21788774 765993, rowP 32712035 11527787, rowP 30323934 26674760, rowP 16619403 33553689, rowP 3046702 26418169, rowP 943968 11228951, rowP 12067746 674549, rowP 27125642 3571722, rowP 33538843 17500279, rowP 25949997 30824815, rowP 10698547 32414503, rowP 524993 20941376, rowP 3927948 5989663, rowP 18064708 49474, rowP 31125945 8083025, rowP 32200781 23379383, rowP 20391338 33160533, rowP 5562790 29255662, rowP 102361 14926756, rowP 8571492 2143656]⟩
def rowsW_row116 : TRow := ⟨203503, [rowP 26440043 30492343, rowP 11130600 32575656, rowP 610058 21260293, rowP 3800900 6142827, rowP 17996971 44398, rowP 31158565 8137091, rowP 32123321 23557483, rowP 20073027 33227523, rowP 5227552 28946038, rowP 177359 14344161, rowP 9205524 1805760, rowP 24655249 1964668, rowP 33423605 14686114, rowP 28074139 29181025, rowP 13143739 33156252, rowP 1294895 23240399, rowP 2576625 7843113, rowP 15901891 22849, rowP 29969521 6411983, rowP 32848742 21591882, rowP 22097683 32688457, rowP 6834329 30290690, rowP 3549 16432130, rowP 7398534 2866237, rowP 22747590 1098261, rowP 33033164 12627624, rowP 29532050 27676260, rowP 15213546 33481404, rowP 2221192 25119706, rowP 1573818 9682733, rowP 13820463 262598, rowP 28574733 4848529, rowP 33323515 19551193, rowP 24039361 31901243, rowP 8596174 31424588, rowP 91337 18525480, rowP 5737813 4143666, rowP 20746819 476380, rowP 32389200 10633851, rowP 30791039 26001516, rowP 17307739 33546041, rowP 3374501 26868906, rowP 808121 11632997, rowP 11785148 759905, rowP 26995953 3471113, rowP 33540236 17467241, rowP 25867781 30878158, rowP 10485608 32330050, rowP 439354 20591565, rowP 4249259 5618126, rowP 18684138 108724, rowP 31501754 8735888, rowP 31831472 24182912, rowP 19393658 33349156, rowP 4736836 28460718, rowP 291474 13663489, rowP 9827688 1507014, rowP 25257804 2301215, rowP 33495524 15372528, rowP 27554427 29635158, rowP 12473165 32992952, rowP 1042173 22598162, rowP 2956089 7266620, rowP 16591718 1025]⟩
def rowsW_row117 : TRow := ⟨189751, [rowP 26332600 30567415, rowP 10884449 32485502, rowP 509435 20880179, rowP 4139506 5742575, rowP 18649500 104797, rowP 31547626 8820460, rowP 31729768 24386168, rowP 19039117 33401258, rowP 4401174 28104553, rowP 417881 13056038, rowP 10518493 1211119, rowP 26007297 2767199, rowP 33549838 16384633, rowP 26652671 30340046, rowP 11253632 32619090, rowP 609898 21259717, rowP 3884759 6041316, rowP 18258857 65551, rowP 31357396 8477015, rowP 31903721 24034199, rowP 19427496 33343778, rowP 4669620 28391048, rowP 335286 13439860, rowP 10155964 1361833, rowP 25676939 2555053, rowP 33536059 15992266, rowP 26967333 30105249, rowP 11625840 32744003, rowP 719214 21636800, rowP 3637072 6345935, rowP 17867403 35457, rowP 31159181 8138116, rowP 32069390 23678256, rowP 19814423 33277226, rowP 4944695 28671182, rowP 261695 13825511, rowP 9797061 1520990, rowP 25341708 2350696, rowP 33513102 15600328, rowP 27276416 29863154, rowP 12000869 32860172, rowP 837324 22011222, rowP 3396581 6656267, rowP 17475352 14531, rowP 30953091 7803947, rowP 32226686 23318534, rowP 20199687 33201638, rowP 5226251 28944803, rowP 197148 14212778, rowP 9441981 1688501, rowP 25001786 2154240, rowP 33480981 15209035, rowP 27579748 29613892, rowP 12378514 32967534, rowP 964163 22382778, rowP 3163417 6972142, rowP 17082918 2785, rowP 30739237 7474693, rowP 32375521 22955229, rowP 20583077 33117056, rowP 5514132 29211761, rowP 141681 14601449, rowP 9090917 1864275, rowP 24657360 1965791]⟩
def rowsW_row118 : TRow := ⟨176171, [rowP 26224574 30641645, rowP 10639736 32391514, rowP 417749 20497810, rowP 4490453 5353099, rowP 19299172 190633, rowP 31904238 9521310, rowP 31291506 25192103, rowP 17996374 33510076, rowP 3635957 27207091, rowP 758202 11790615, rowP 11877655 731366, rowP 27278281 3692774, rowP 33503211 18087199, rowP 25113182 31336977, rowP 9439292 31864623, rowP 177186 19209087, rowP 5419972 4428613, rowP 20586571 438189, rowP 32424604 10724596, rowP 30590151 26299704, rowP 16686132 33554184, rowP 2861701 26149165, rowP 1196467 10555057, rowP 13145491 397791, rowP 28267868 4552655, rowP 33349862 19389183, rowP 23950890 31943407, rowP 8283654 31245608, rowP 37983 17905514, rowP 6418837 3579527, rowP 21850710 785510, rowP 32849428 11964840, rowP 29804454 27349161, rowP 15376447 33495853, rowP 2172413 25034014, rowP 1729868 9357491, rowP 14435501 164228, rowP 29187294 5487179, rowP 33095320 20675219, rowP 22744796 32457233, rowP 7179877 30538250, rowP 988 16595052, rowP 7480951 2811026, rowP 23083870 1230477, rowP 33176115 13234468, rowP 28939213 28334066, rowP 14075314 33335437, rowP 1572302 23868448, rowP 2355147 8205231, rowP 15739810 32104, rowP 30030945 6490640, rowP 32741141 21937453, rowP 21502265 32875317, rowP 6134701 29746867, rowP 66430 15285702, rowP 8599828 2127802, rowP 24278522 1770371, rowP 33402671 14525727, rowP 27999711 29248405, rowP 12790679 33073918, rowP 1065031 22659582, rowP 3068487 7105310, rowP 17050454 2225, rowP 30793668 7556910]⟩
def rowsW_row119 : TRow := ⟨162805, [rowP 26115971 30715028, rowP 10396522 32293714, rowP 335048 20113399, rowP 4853397 4974778, rowP 19944997 301775, rowP 32227618 10238099, rowP 30809848 25972878, rowP 16948871 33553553, rowP 2935681 26258086, rowP 1196245 10555612, rowP 13272980 370043, rowP 28457038 4733265, rowP 33284205 19776263, rowP 23474069 32159905, rowP 7725609 30903198, rowP 3512 17120508, rowP 7155222 3033409, rowP 22839077 1133405, rowP 33147676 13105294, rowP 28940037 28333199, rowP 13947215 33314025, rowP 1463850 23631106, rowP 2559361 7870612, rowP 16262321 7902, rowP 30421856 7015107, rowP 32482229 22678701, rowP 20616439 33109250, rowP 5346280 29057635, rowP 212316 14116559, rowP 9767006 1534777, rowP 25537884 2468978, rowP 33540383 16090774, rowP 26678418 30321261, rowP 11036724 32541788, rowP 485317 20783338, rowP 4380484 5472525, rowP 19268250 185961, rowP 31947132 9611420, rowP 31174339 25391031, rowP 17635133 33532482, rowP 3335183 26816475, rowP 954735 11198319, rowP 12604613 527158, rowP 27954478 4265469, rowP 33393088 19098367, rowP 24097846 31873021, rowP 8311154 31261717, rowP 31604 17806519, rowP 6600950 3438603, rowP 22193933 898483, rowP 32983730 12438569, rowP 29402666 27825879, rowP 14626190 33415967, rowP 1757101 24251915, rowP 2206852 8459795, rowP 15576634 43012, rowP 30011012 6465009, rowP 32710538 22031187, rowP 21281451 32938491, rowP 5858307 29515049, rowP 117326 14796542, rowP 9149230 1834364, rowP 24945124 2122515, rowP 33498260 15405482]⟩
def rowsW_row120 : TRow := ⟨150024, [rowP 26006798 30787561, rowP 10154865 32192126, rowP 261380 19727154, rowP 5227985 4607981, rowP 20585989 438053, rowP 32517056 10969255, rowP 30286232 26726158, rowP 15900697 33531519, rowP 2303808 25262229, rowP 1729339 9358564, rowP 14694168 129817, rowP 29533215 5879534, rowP 32895076 21434419, rowP 21754923 32798994, rowP 6136088 29748005, rowP 91586 15026573, rowP 9059947 1880278, rowP 24971905 2137474, rowP 33510707 15566749, rowP 26993582 30085139, rowP 11284301 32629751, rowP 517259 20911075, rowP 4380081 5472967, rowP 19397201 205835, rowP 32056994 9848771, rowP 30968836 25725561, rowP 17111795 33551095, rowP 2953717 26284363, rowP 1233305 10463594, rowP 13498496 323493, rowP 28713709 4987597, rowP 33189085 20259388, rowP 22897913 32398100, rowP 7099655 30481952, rowP 8764 16234994, rowP 8005254 2475898, rowP 23894300 1584385, rowP 33379763 14362592, rowP 27927116 29313351, rowP 12442368 32984747, rowP 857891 22073448, rowP 3596795 6396874, rowP 18194757 59992, rowP 31517289 8764400, rowP 31577468 24678323, rowP 18321149 33483240, rowP 3675678 27256944, rowP 818291 11601532, rowP 12319915 602932, rowP 27831986 4157112, rowP 33397549 19066205, rowP 24008999 31915785, rowP 8113666 31144466, rowP 13344 17446241, rowP 6996283 3146062, rowP 22779597 1110487, rowP 33162280 13171020, rowP 28802532 28476221, rowP 13623029 33255264, rowP 1281499 23208215, rowP 2882210 7374886, rowP 16984925 1285, rowP 30900754 7721795, rowP 32108957 23589902]⟩
def rowsW_row121 : TRow := ⟨137639, [rowP 25897061 30859239, rowP 9914825 32086774, rowP 196783 19339290, rowP 5613851 4253068, rowP 21221169 599260, rowP 32771915 11713169, rowP 29722225 27449690, rowP 14855946 33444060, rowP 1743459 24224440, rowP 2354231 8206772, rowP 16130731 12460, rowP 30497361 7121513, rowP 32339836 23044578, rowP 19976289 33246608, rowP 4692533 28414888, rowP 440034 12959955, rowP 11100598 989531, rowP 26942947 3430573, rowP 33505715 18054826, rowP 24798212 31512839, rowP 8768906 31519737, rowP 49822 18069225, rowP 6599999 3439328, rowP 22440241 984650, rowP 33111105 12945895, rowP 28871910 28404482, rowP 13592319 33249356, rowP 1219996 23057971, rowP 3048764 7133326, rowP 17409270 11910, rowP 31192818 8194361, rowP 31817376 24211497, rowP 18712830 33442400, rowP 3841397 27460829, rowP 778163 11726938, rowP 12319338 603091, rowP 27929796 4243464, rowP 33359847 19325017, rowP 23652781 32080861, rowP 7669494 30867084, rowP 6 16791656, rowP 7645252 2703047, rowP 23626425 1461756, rowP 33355437 14200871, rowP 27951356 29291749, rowP 12347189 32958990, rowP 786881 21855027, rowP 3823025 6115887, rowP 18684138 108724, rowP 31804556 9317054, rowP 31207572 25335241, rowP 17438130 33541409, rowP 3065386 26444724, rowP 1209207 10523251, rowP 13563967 310582, rowP 28851876 5129145, rowP 33117677 20580412, rowP 22467420 32560008, rowP 6622976 30132603, rowP 47623 15514004, rowP 8743538 2048502, rowP 24772833 2027806, rowP 33503491 15470809, rowP 26965908 30106338]⟩
def rowsW_row122 : TRow := ⟨125745, [rowP 25786768 30930057, rowP 9676461 31977685, rowP 141293 18950018, rowP 6010617 3910385, rowP 21849570 785149, rowP 32991636 12468209, rowP 29119512 28141312, rowP 13818698 33291517, rowP 1257405 23149848, rowP 3067109 7107264, rowP 17572065 18839, rowP 31341008 8448295, rowP 31624205 24590145, rowP 18159422 33497397, rowP 3414747 26922136, rowP 1043418 10952905, rowP 13241233 376856, rowP 28713289 4987172, rowP 33132808 20514805, rowP 22407415 32581514, rowP 6468583 30013796, rowP 75314 15189302, rowP 9147632 1835180, rowP 25284773 2317048, rowP 33544107 16188708, rowP 26277674 30605312, rowP 10214030 32217409, rowP 227748 19532232, rowP 5565903 4295972, rowP 21285482 617064, rowP 32830507 11902095, rowP 29510544 27701378, rowP 14399803 33385132, rowP 1490494 23690327, rowP 2736346 7594135, rowP 16983729 1271, rowP 31039885 7942555, rowP 31889129 24064537, rowP 18745079 33438623, rowP 3778832 27384618, rowP 848797 11508396, rowP 12668121 510983, rowP 28292375 4575737, rowP 33253849 19938787, rowP 22958329 32374292, rowP 6939237 30367254, rowP 29892 15776144, rowP 8628194 2112004, rowP 24772307 2027521, rowP 33513144 15600925, rowP 26756886 30263547, rowP 10759676 32438129, rowP 334573 20111055, rowP 5134988 4696921, rowP 20715845 468869, rowP 32649619 11341981, rowP 29885903 27247998, rowP 14983835 33458306, rowP 1742398 24222297, rowP 2422865 8092309, rowP 16395139 4351, rowP 30721208 7447689, rowP 32135452 23529960, rowP 19328313 33359341]⟩
def rowsW_row123 : TRow := ⟨114391, [rowP 25675925 31000012, rowP 9439830 31864884, rowP 94942 18559552, rowP 6417897 3580265, rowP 22470232 995437, rowP 33175736 13232714, rowP 28479896 28798956, rowP 12793002 33074486, rowP 848046 22043764, rowP 3863624 6066747, rowP 19007533 148906, rowP 32056747 9848226, rowP 30755561 26055191, rowP 16326037 33548364, rowP 2320256 25290223, rowP 1892323 9036741, rowP 15444148 53044, rowP 30247979 6776540, rowP 32400188 22892581, rowP 19879440 33265126, rowP 4445111 28152371, rowP 592984 12356172, rowP 11940944 712177, rowP 27831087 4156324, rowP 33339532 19453900, rowP 23292797 32237558, rowP 7126685 30500999, rowP 24266 15875185, rowP 8656068 2096550, rowP 24915179 2105865, rowP 33531188 15894382, rowP 26412014 30512048, rowP 10243923 32230082, rowP 211843 19434920, rowP 5737813 4143666, rowP 21631892 717729, rowP 32966502 12374719, rowP 29096278 28166494, rowP 13656100 33261560, rowP 1147246 22874676, rowP 3317920 6761111, rowP 18129445 54583, rowP 31670968 9053802, rowP 31224411 25306783, rowP 17209176 33548870, rowP 2788248 26039168, rowP 1505633 9830723, rowP 14565953 146362, rowP 29703071 6081551, rowP 32700340 22062013, rowP 20742752 33079040, rowP 5060768 28785539, rowP 382767 13213927, rowP 11102286 988924, rowP 27151649 3592144, rowP 33457436 18578666, rowP 24097308 31873282, rowP 7862214 30989806, rowP 11 16757992, rowP 7894808 2544232, rowP 24131884 1697964, rowP 33461520 15013995, rowP 27121406 29986027, rowP 11066120 32552461]⟩
def rowsW_row124 : TRow := ⟨103604, [rowP 25564539 31069098, rowP 9204991 31748401, rowP 57754 18168108, rowP 6835292 3263033, rowP 23082208 1229803, rowP 33323811 14005007, rowP 27805289 29420655, rowP 11782865 32793814, rowP 517406 20911654, rowP 4738918 5091568, rowP 20426539 401703, rowP 32638291 11309012, rowP 29742855 27424618, rowP 14498044 33398899, rowP 1424074 23541536, rowP 2973501 7241365, rowP 17670543 23800, rowP 31516718 8763349, rowP 31323968 25135861, rowP 17275883 33547019, rowP 2752832 25985453, rowP 1587577 9653323, rowP 14889987 106482, rowP 29989925 6438004, rowP 32505162 22617308, rowP 20040012 33234103, rowP 4467148 28176216, rowP 619247 12261131, rowP 12161316 647478, rowP 28099888 4396906, rowP 33253961 19938199, rowP 22714440 32468753, rowP 6519894 30053598, rowP 95133 14993095, rowP 9559544 1631913, rowP 25898567 2696167, rowP 33549782 17172189, rowP 25225641 31272010, rowP 8854634 31565984, rowP 29643 17774109, rowP 7156202 3032723, rowP 23446481 1382545, rowP 33384489 14395319, rowP 27504578 29676776, rowP 11407183 32671797, rowP 424579 20527716, rowP 5017361 4811398, rowP 20811044 492155, rowP 32762629 11683933, rowP 29488598 27726907, rowP 14107364 33340635, rowP 1269082 23178214, rowP 3201822 6919038, rowP 18064708 49474, rowP 31701297 9112571, rowP 31123155 25476008, rowP 16880946 33554111, rowP 2539936 25652735, rowP 1759499 9297699, rowP 15282977 66673, rowP 30229671 6751927, rowP 32363314 22985961, rowP 19651675 33306355, rowP 4202202 27883250]⟩
def rowsW_row125 : TRow := ⟨93392, [rowP 25452617 31137312, rowP 8972000 31628262, rowP 29750 17775899, rowP 7262396 2958996, rowP 23684564 1487889, rowP 33435536 14783390, rowP 27097709 30004550, rowP 10792230 32450598, rowP 267120 19759112, rowP 5687650 4187676, rowP 21818611 775362, rowP 33080534 12817823, rowP 28596524 28684311, rowP 12697289 33050789, rowP 738495 21700061, rowP 4270082 5594793, rowP 19881203 289637, rowP 32494457 10908375, rowP 29927818 27195307, rowP 14660175 33420326, rowP 1437194 23571236, rowP 3029783 7160403, rowP 17899801 37598, rowP 31685613 9082109, rowP 31072722 25558642, rowP 16653066 33553972, rowP 2353315 25346117, rowP 1984333 8862317, rowP 15902488 22818, rowP 30665465 7364909, rowP 32015010 23797515, rowP 18647717 33449834, rowP 3473872 26999546, rowP 1148550 10676413, rowP 13917573 245506, rowP 29448472 5781115, rowP 32741325 21936885, rowP 20615857 33109387, rowP 4782984 28508089, rowP 534279 12576979, rowP 11973189 702505, rowP 28051884 4353173, rowP 33241373 20003124, rowP 22529589 32537456, rowP 6262096 29850365, rowP 150227 14537076, rowP 10096895 1387339, rowP 26495494 3101323, rowP 33508067 18023642, rowP 24361791 31742148, rowP 7890244 31007350, rowP 1837 16528924, rowP 8315284 2290301, rowP 24801362 2043308, rowP 33537627 16026493, rowP 26086493 30734735, rowP 9644351 31962643, rowP 91212 18524291, rowP 6653608 3398593, rowP 22993501 1194123, rowP 33329633 14039984, rowP 27679250 29529495, rowP 11499555 32702707, rowP 417086 20494895]⟩
def rowsW_row126 : TRow := ⟨83770, [rowP 25340165 31204650, rowP 8740914 31504498, rowP 10945 17383142, rowP 7698790 2668453, rowP 24276383 1769302, rowP 33510664 15566153, rowP 26359271 30548896, rowP 9824967 32046178, rowP 98423 18591834, rowP 6704033 3360585, rowP 23173474 1267127, rowP 33379590 14361408, rowP 27328382 29821289, rowP 10945293 32508193, rowP 272921 19791059, rowP 5761832 4122718, rowP 22037192 845875, rowP 33161894 13169269, rowP 28242443 29025625, rowP 12096048 32888132, rowP 533531 20974558, rowP 4877104 4950875, rowP 20873467 507744, rowP 32858711 11995953, rowP 29096684 28166055, rowP 13271226 33184013, rowP 878891 22136158, rowP 4054464 5840736, rowP 19688369 254499, rowP 32471624 10847584, rowP 29886649 27247064, rowP 14464696 33394292, rowP 1307201 23269798, rowP 3298205 6787658, rowP 18488083 87461, rowP 32002651 9730153, rowP 30608216 26273447, rowP 15670232 33517872, rowP 1816225 24369563, rowP 2612272 7786700, rowP 17278871 7501, rowP 31454240 8649489, rowP 31257619 25250284, rowP 16881544 33554107, rowP 2403308 25429716, rowP 2000245 8832650, rowP 16067040 15037, rowP 30829251 7611231, rowP 31831472 24182912, rowP 18092311 33502810, rowP 3065386 26444724, rowP 1465316 9920051, rowP 14858916 110029, rowP 30130947 6620797, rowP 32326779 23076901, rowP 19296217 33364247, rowP 3799006 27409292, rowP 1010276 11043228, rowP 13660800 291982, rowP 29362970 5683354, rowP 32740957 21938022, rowP 20486980 33139142, rowP 4600338 28318387, rowP 637501 12196323]⟩
def rowsW_row127 : TRow := ⟨74758, [rowP 25227191 31271107, rowP 8511791 31377138, rowP 1350 16990052, rowP 8144050 2391687, rowP 24856760 2073612, rowP 33549031 16351576, rowP 25592182 31052065, rowP 8884852 31582133, rowP 12149 17415589, rowP 7781867 2615342, rowP 24481127 1873366, rowP 33532834 15926211, rowP 25951499 30823834, rowP 9262995 31777598, rowP 33741 17840715, rowP 7425474 2848113, rowP 24100536 1682715, rowP 33505851 15501393, rowP 26304910 30586561, rowP 9645974 31963406, rowP 66111 18265156, rowP 7075102 3089850, rowP 23715230 1501780, rowP 33468099 15077397, rowP 26652187 30340397, rowP 10033545 32139438, rowP 109239 18688639, rowP 6730975 3340400, rowP 23325458 1330679, rowP 33419602 14654495, rowP 26993108 30085503, rowP 10425456 32305581, rowP 163097 19110892, rowP 6393315 3599598, rowP 22931470 1169521, rowP 33360392 14232959, rowP 27327452 29822041, rowP 10821457 32461727, rowP 227650 19531642, rowP 6062340 3867280, rowP 22533520 1018411, rowP 33290506 13813062, rowP 27655005 29550182, rowP 11221291 32607777, rowP 302857 19950619, rowP 5738263 4143273, rowP 22131865 877445, rowP 33209990 13395072, rowP 27975555 29270100, rowP 11624702 32743636, rowP 388669 20367554, rowP 5421292 4427399, rowP 21726763 746715, rowP 33118896 12979260, rowP 28288896 28981977, rowP 12031430 32869216, rowP 485031 20782177, rowP 5111631 4719475, rowP 21318475 626304, rowP 33017281 12565893, rowP 28594826 28685996, rowP 12441213 32984438, rowP 591882 21194222, rowP 4809480 5019312]⟩
def rowsW_row128 : TRow := ⟨66711, [rowP 25113700 31336680, rowP 8284685 31246214, rowP 969 16596846, rowP 8597740 2128968, rowP 25424810 2400356, rowP 33550553 17137935, rowP 24798737 31512553, rowP 7975557 31060275, rowP 8725 16236189, rowP 8914576 1956491, rowP 25731921 2589607, rowP 33538920 17498487, rowP 24480065 31681614, rowP 7670498 30867733, rowP 24234 15875782, rowP 9235047 1790866, rowP 26034892 2785418, rowP 33519538 17858706, rowP 24157832 31843784, rowP 7369650 30668676, rowP 47488 15515793, rowP 9559005 1632170, rowP 26333583 2987697, rowP 33492415 18218425, rowP 23832187 31998988, rowP 7073151 30463197, rowP 78476 15156386, rowP 9886300 1480475, rowP 26627856 3196352, rowP 33457564 18577477, rowP 23503279 32147155, rowP 6781138 30251391, rowP 117185 14797729, rowP 10216781 1335853, rowP 26917575 3411285, rowP 33415002 18935698, rowP 23171263 32288216, rowP 6493747 30033355, rowP 163596 14439987, rowP 10550295 1198370, rowP 27202605 3632398, rowP 33364747 19292920, rowP 22836290 32422106, rowP 6211110 29809191, rowP 217689 14083326, rowP 10886688 1068089, rowP 27482816 3859588, rowP 33306824 19648979, rowP 22498516 32548763, rowP 5933358 29579002, rowP 279437 13727910, rowP 11225804 945071, rowP 27758077 4092750, rowP 33241258 20003711, rowP 22158096 32668128, rowP 5660619 29342893, rowP 348812 13373903, rowP 11567487 829372, rowP 28028262 4331777, rowP 33168081 20356951, rowP 21815189 32780146, rowP 5393020 29100976, rowP 425783 13021471, rowP 11911579 721047]⟩
def rowsW_row129 : TRow := ⟨59587, [rowP 24999701 31401363, rowP 8059653 31111757, rowP 9804 16203738, rowP 9059416 1880553, rowP 25979666 2749034, rowP 33515226 17923501, rowP 23981308 31928982, rowP 7100632 30482642, rowP 88168 15059463, rowP 10095250 1388053, rowP 26916622 3410563, rowP 33397794 19064429, rowP 22929245 32385787, rowP 6186836 29789473, rowP 244531 13923215, rowP 11162312 967477, rowP 27806190 4134562, rowP 33202684 20194667, rowP 21848430 32769644, rowP 5322535 29035489, rowP 478161 12800307, rowP 12255617 620789, rowP 28644214 4917648, rowP 32930807 21308933, rowP 20743914 33078758, rowP 4511769 28224215, rowP 787967 11695985, rowP 13370053 349610, rowP 29426775 5756162, rowP 32583434 22402020, rowP 19620859 33311685, rowP 3758327 27359442, rowP 1172500 10615410, rowP 14500413 155208, rowP 30150217 6646183, rowP 32162189 23468819, rowP 18484515 33467336, rowP 3065731 26445212, rowP 1629964 9563634, rowP 15641415 38490, rowP 30811158 7583554, rowP 31669041 24504344, rowP 17340191 33544983, rowP 2437216 25485798, rowP 2158221 8545571, rowP 16787724 3, rowP 31406511 8563891, rowP 31106294 25503755, rowP 16193235 33544265, rowP 1875722 24485682, rowP 2754801 7565980, rowP 17933985 39926, rowP 31933492 9582615, rowP 30476578 26462382, rowP 15049009 33465184, rowP 1383871 23449541, rowP 3416916 6629438, rowP 19074839 158073, rowP 32389638 10634964, rowP 29782837 27375743, rowP 13912860 33308109, rowP 963963 22382215, rowP 4141473 5740324, rowP 20204955 353891]⟩
def rowsW_row130 : TRow := ⟨52954, [rowP 24885200 31465155, rowP 7836749 30973801, rowP 27848 15810945, rowP 9528629 1646684, rowP 26520483 3119114, rowP 33443128 18706549, rowP 23142338 32300108, rowP 6263494 29851489, rowP 250085 13891225, rowP 11316687 913496, rowP 28026487 4330173, rowP 33110696 20610283, rowP 21315022 32929097, rowP 4829739 28555704, rowP 691610 12009797, rowP 13177197 390793, rowP 29383233 5706384, rowP 32561544 22463158, rowP 19427496 33343778, rowP 3554507 27103636, rowP 1346565 10191625, rowP 15085473 85511, rowP 30572717 7229487, rowP 31802961 24240590, rowP 17504805 33538647, rowP 2454720 25514554, rowP 2206259 8460834, rowP 17016195 1702, rowP 31579157 8879273, rowP 30845010 25918995, rowP 15572460 33511119, rowP 1544968 23809542, rowP 3259286 6840387, rowP 18943747 140476, rowP 32389200 10633851, rowP 29700402 27476104, rowP 13656100 33261560, rowP 837324 22011222, rowP 4491674 5351785, rowP 20842553 499992, rowP 32992097 12469942, rowP 28384325 28891256, rowP 11781153 32793280, rowP 341176 20143456, rowP 5887072 4014781, rowP 22687418 1075480, rowP 33379849 14363183, rowP 26914240 30145675, rowP 9972495 32112493, rowP 63107 18231025, rowP 7426963 2847113, rowP 24453864 1859305, rowP 33547311 16288455, rowP 25309654 31222716, rowP 8254124 31228232, rowP 6808 16299304, rowP 9090917 1864275, rowP 26118454 2841067, rowP 33492261 18220212, rowP 23591856 32108088, rowP 6648841 30152230, rowP 173024 14373925, rowP 10856856 1079307, rowP 27659101 4007738]⟩
def rowsW_row131 : TRow := ⟨46821, [rowP 24770205 31528049, rowP 7616028 30832379, rowP 55093 15418683, rowP 10004921 1427590, rowP 27046434 3510033, rowP 33334418 19485358, rowP 22284338 32624820, rowP 5467412 29169282, rowP 493676 12737249, rowP 12571435 535713, rowP 29053325 5341652, rowP 32680146 22122472, rowP 19654031 33305945, rowP 3615426 27181170, rowP 1359339 10161775, rowP 15248258 69814, rowP 30738242 7473200, rowP 31608778 24619392, rowP 16948273 33553559, rowP 2108643 24920186, rowP 2629377 7759808, rowP 17965182 42111, rowP 32056994 9848771, rowP 30148411 26910630, rowP 14238028 33361169, rowP 986584 22445631, rowP 4270480 5594347, rowP 20650948 453332, rowP 32974992 12406058, rowP 28337349 28936092, rowP 11594380 32733819, rowP 278676 19822406, rowP 6239607 3722187, rowP 23235115 1292690, rowP 33468160 15077992, rowP 26223092 30642655, rowP 9086666 31687964, rowP 3488 17119313, rowP 8485110 2192430, rowP 25649906 2538172, rowP 33523562 17794492, rowP 23861090 31985558, rowP 6780658 30251035, rowP 168235 14407247, rowP 10948096 1045199, rowP 27831986 4157112, rowP 33139747 20484311, rowP 21313295 32929582, rowP 4736836 28460718, rowP 768598 11757340, rowP 13563967 310582, rowP 29724126 6107048, rowP 32326779 23076901, rowP 18646529 33449967, rowP 3008806 26363970, rowP 1788830 9239093, rowP 16264114 7847, rowP 31276698 8336837, rowP 31105983 25504266, rowP 15930735 33533064, rowP 1641889 24015783, rowP 3202173 6918554, rowP 18977718 144935, rowP 32448982 10787999]⟩
def rowsW_row132 : TRow := ⟨41200, [rowP 24654721 31590044, rowP 7397543 30687525, rowP 91524 15027167, rowP 10487825 1223485, rowP 27556718 3921193, rowP 33189333 20258218, rowP 21409871 32902149, rowP 4715494 28438684, rowP 817737 11603239, rowP 13851841 257011, rowP 29989557 6437534, rowP 32109928 23587716, rowP 17963392 33512447, rowP 2558409 25682299, rowP 2238558 8404498, rowP 17343178 9548, rowP 31847353 9403890, rowP 30363194 26620800, rowP 14465288 33394374, rowP 1020171 22538337, rowP 4292146 5570163, rowP 20809883 491867, rowP 33049250 12691156, rowP 28025157 29225460, rowP 11067806 32553071, rowP 167729 19143633, rowP 6889124 3223595, rowP 24101074 1682976, rowP 33542936 16156260, rowP 25197573 31288334, rowP 7918816 31025153, rowP 38184 15645934, rowP 9916462 1466924, rowP 27073507 3531033, rowP 33306926 19648390, rowP 22003510 32719638, rowP 5155371 28877120, rowP 637174 12197473, rowP 13242402 376604, rowP 29597813 5955605, rowP 32351491 23015558, rowP 18581981 33457078, rowP 2897745 26202462, rowP 1938630 8948337, rowP 16722188 90, rowP 31564127 8851168, rowP 30718215 26111213, rowP 15081904 33468557, rowP 1244197 23117587, rowP 3885907 6039937, rowP 20204369 353769, rowP 32886868 12091698, rowP 28478182 28800624, rowP 11655611 32753578, rowP 266695 19756759, rowP 6394254 3598858, rowP 23537390 1422248, rowP 33508466 15536155, rowP 25728887 30966738, rowP 8452228 31343257, rowP 7782 16266252, rowP 9354501 1731343, rowP 26576187 3159024, rowP 33401868 19034628]⟩
def rowsW_row133 : TRow := ⟨36088, [rowP 24538757 31651134, rowP 7181348 30539276, rowP 137119 14636613, rowP 10976871 1034567, rowP 28050555 4351968, rowP 33008193 21023431, rowP 20521552 33131265, rowP 4010677 27662548, rowP 1220667 10494797, rowP 15150092 79088, rowP 30828271 7609729, rowP 31405047 24993146, rowP 16260529 33546473, rowP 1671320 24077004, rowP 3317206 6762071, rowP 19429267 210936, rowP 32691029 11464447, rowP 28849385 28427867, rowP 12033150 32869724, rowP 315610 20016121, rowP 6290216 3681498, rowP 23535748 1421526, rowP 33517532 15665115, rowP 25507624 31103937, rowP 8114690 31145083, rowP 31824 15744332, rowP 9946105 1453675, rowP 27202137 3632027, rowP 33253961 19938199, rowP 21597367 32847098, rowP 4760304 28484855, rowP 838443 11539800, rowP 14046813 223670, rowP 30189689 6698499, rowP 31917479 24005451, rowP 17373238 33543841, rowP 2188420 25062263, rowP 2682942 7676312, rowP 18325316 71577, rowP 32303865 10421264, rowP 29595113 27602024, rowP 13110298 33148797, rowP 566510 21100177, rowP 5445214 4405445, rowP 22503012 1007300, rowP 33406997 14557907, rowP 26438088 30493721, rowP 9086135 31687690, rowP 187 16856594, rowP 8945388 1940186, rowP 26307862 2969908, rowP 33427253 18839064, rowP 22651979 32492244, rowP 5562790 29255662, rowP 526329 12607842, rowP 12955544 441065, rowP 29492109 5831602, rowP 32363314 22985961, rowP 18483325 33467457, rowP 2769691 26011080, rowP 2110675 8630586, rowP 17214555 5701, rowP 31848404 9406038, rowP 30284459 26728564]⟩
def rowsW_row134 : TRow := ⟨31465, [rowP 24422318 31711317, rowP 6967496 30387667, rowP 191855 14247234, rowP 11471580 861022, rowP 28527193 4801699, rowP 32791396 21779315, rowP 19622038 33311482, rowP 3355713 26843905, rowP 1700475 9417401, rowP 16458270 3031, rowP 31563280 8849587, rowP 30571696 26326419, rowP 14562990 33407675, rowP 964762 22384469, rowP 4580488 5257023, rowP 21473971 670836, rowP 33254412 13618580, rowP 27097238 30004918, rowP 9705350 31991146, rowP 12126 17414992, rowP 8569927 2144533, rowP 26062451 2803691, rowP 33446763 18674885, rowP 22684061 32480214, rowP 5490973 29190745, rowP 584458 12387501, rowP 13305909 363045, rowP 29806337 6207591, rowP 32122838 23558577, rowP 17733591 33527150, rowP 2303203 25261197, rowP 2629698 7759304, rowP 18357644 74604, rowP 32365083 10572914, rowP 29403060 27825429, rowP 12696129 33050498, rowP 432003 20559939, rowP 5961809 3951383, rowP 23265621 1305449, rowP 33505942 15502585, rowP 25534824 31087326, rowP 8029887 31093612, rowP 47578 15514600, rowP 10277700 1310113, rowP 27583407 3943619, rowP 33125141 20548199, rowP 20869988 33047562, rowP 4159309 27834494, rowP 1184896 10584111, rowP 15184792 75744, rowP 30918252 7749145, rowP 31257317 25250800, rowP 15832870 33527833, rowP 1436468 23569596, rowP 3740506 6216952, rowP 20236732 360556, rowP 32966816 12375873, rowP 28072371 29182636, rowP 10881650 32484452, rowP 109035 18686857, rowP 7481947 2810364, rowP 24973992 2138642, rowP 33542759 17402951, rowP 23860006 31986063]⟩
def rowsW_row135 : TRow := ⟨27330, [rowP 24305414 31770588, rowP 6756039 30232735, rowP 255701 13859245, rowP 11971471 703019, rowP 28985905 5269701, rowP 32539418 22524210, rowP 18714018 33442262, rowP 2753160 25985953, rowP 2254789 8376376, rowP 17768393 29304, rowP 32189156 10147957, rowP 29617193 27575824, rowP 12888271 33097482, rowP 447178 20624922, rowP 6011076 3910001, rowP 23445384 1382070, rowP 33527577 15828347, rowP 25141344 31320817, rowP 7533083 30777965, rowP 117115 14798323, rowP 11070055 1000546, rowP 28315533 4597634, rowP 32839221 21623549, rowP 19653442 33306048, rowP 3296425 26764371, rowP 1802908 9211168, rowP 16819595 53, rowP 31789556 9286915, rowP 30207378 26832349, rowP 13817521 33291306, rowP 690931 21542341, rowP 5300577 4539497, rowP 22564008 1029580, rowP 33447101 14882516, rowP 25950498 30824488, rowP 8339719 31278375, rowP 31861 15743735, rowP 10186909 1348578, rowP 27608224 3964556, rowP 33087606 20707373, rowP 20583659 33116921, rowP 3882846 27510818, rowP 1398963 10070180, rowP 15870662 24510, rowP 31341899 8449852, rowP 30754569 26056685, rowP 14756245 33432264, rowP 986180 22444505, rowP 4626819 5208169, rowP 21664107 727503, rowP 33313260 13942750, rowP 26730286 30283191, rowP 9173366 31732363, rowP 214 16692456, rowP 9324861 1746002, rowP 26866242 3372496, rowP 33283777 19778616, rowP 21501691 32875486, rowP 4510546 28222904, rowP 1044248 10950663, rowP 14924631 102597, rowP 30847615 7639446, rowP 31257015 25251316, rowP 15701439 33519906]⟩
def rowsW_row136 : TRow := ⟨23630, [rowP 24188049 31828944, rowP 6547028 30074518, rowP 328623 13472859, rowP 12476054 560712, rowP 29425989 5755260, rowP 32252813 23256480, rowP 17800207 33523214, rowP 2205370 25092040, rowP 2880870 7376867, rowP 19072470 157745, rowP 32701281 11495255, rowP 28549922 28730389, rowP 11253632 32619090, rowP 124753 18819391, rowP 7589344 2739481, rowP 25312742 2333540, rowP 33505715 18054826, rowP 23020318 32349584, rowP 5564124 29256861, rowP 628017 12229869, rowP 13723455 280260, rowP 30228599 6750489, rowP 31714469 24416157, rowP 16522003 33552490, rowP 1614496 23958227, rowP 3637072 6345935, rowP 20331403 380791, rowP 33057271 12723235, rowP 27605484 29592190, rowP 10063288 32152460, rowP 17593 17545351, rowP 8685018 2080572, rowP 26387865 3025474, rowP 33359847 19325017, rowP 21816330 32779787, rowP 4646340 28366729, rowP 1021198 11013287, rowP 14988591 95615, rowP 30953091 7803947, rowP 31089378 25531470, rowP 15245281 33484344, rowP 1111680 22782711, rowP 4469586 5375583, rowP 21569696 699059, rowP 33318715 13974758, rowP 26598162 30379568, rowP 8911935 31596539, rowP 7764 16266849, rowP 9827688 1507014, rowP 27407175 3797272, rowP 33117677 20580412, rowP 20583077 33117056, rowP 3799006 27409292, rowP 1505881 9830179, rowP 16264114 7847, rowP 31595256 8909518, rowP 30381170 26595943, rowP 13977456 33319172, rowP 699841 21572318, rowP 5373576 4471445, rowP 22780156 1110701, rowP 33484094 15242556, rowP 25533804 31087950, rowP 7806259 30954554]⟩
def rowsW_row137 : TRow := ⟨20326, [rowP 24070233 31886381, rowP 6340515 29913054, rowP 410579 13088288, rowP 12984837 434240, rowP 29846776 6257635, rowP 31932209 23974516, rowP 16883337 33554096, rowP 1714483 24165657, rowP 3575624 6423813, rowP 20362545 387573, rowP 33095876 12881538, rowP 27379255 29779974, rowP 9675919 31977432, rowP 1342 16989455, rowP 9293644 1761519, rowP 27046907 3510399, rowP 33189209 20258803, rowP 20776036 33070908, rowP 3841778 27461290, rowP 1532385 9772208, rowP 16458868 3020, rowP 31745275 9198815, rowP 30108726 26962784, rowP 13399509 33210903, rowP 509143 20879019, rowP 6011534 3909617, rowP 23685654 1488381, rowP 33549062 16352771, rowP 24450143 31697040, rowP 6676177 30172886, rowP 322492 13503526, rowP 12572593 535414, rowP 29576460 5930358, rowP 32109442 23588809, rowP 17307739 33546041, rowP 1906223 24544362, rowP 3317920 6761111, rowP 19946758 302114, rowP 32992097 12469942, rowP 27704816 29507593, rowP 10062740 32152221, rowP 12081 17413797, rowP 8916160 1955651, rowP 26707985 3254834, rowP 33272036 19842484, rowP 21186967 32964527, rowP 4116213 27785121, rowP 1360046 10160126, rowP 16034602 16443, rowP 31548760 8822566, rowP 30362142 26622252, rowP 13816344 33291095, rowP 618121 21289270, rowP 5689445 4186095, rowP 23296653 1318499, rowP 33532956 15928599, rowP 24825141 31498149, rowP 7018305 30424143, rowP 244938 13920859, rowP 12163040 646984, rowP 29297950 5610023, rowP 32276860 23198741, rowP 17731801 33527253, rowP 2107483 24918095]⟩
def rowsW_row138 : TRow := ⟨17451, [rowP 23951971 31942896, rowP 6136550 29748384, rowP 501525 12705743, rowP 13497324 323727, rowP 30247622 6776060, rowP 31578313 24676741, rowP 15966150 33534815, rowP 1282416 23210424, rowP 4335618 5521923, rowP 21630747 717383, rowP 33370027 14296574, rowP 26115474 30715361, rowP 8171393 31179118, rowP 78419 15156981, rowP 11100598 989531, rowP 28620816 4894282, rowP 32583635 22401457, rowP 18452806 33470549, rowP 2403925 25430740, rowP 2808185 7485220, rowP 19202830 176271, rowP 32820867 11870464, rowP 28073697 29181428, rowP 10395416 32293259, rowP 22397 17643836, rowP 8828661 2002391, rowP 26733655 3273724, rowP 33241488 20002537, rowP 20902628 33039317, rowP 3841397 27460829, rowP 1587831 9652781, rowP 16721590 92, rowP 31919025 9552217, rowP 29783592 27374816, rowP 12759728 33066315, rowP 334692 20111641, rowP 6731454 3340042, rowP 24627624 1950009, rowP 33537412 17532716, rowP 23261761 32250600, rowP 5563235 29256062, rowP 701380 11976957, rowP 14241574 192720, rowP 30684323 7392796, rowP 31207572 25335241, rowP 15212355 33481293, rowP 1008438 22506146, rowP 4855080 4973078, rowP 22349020 952236, rowP 33464902 15046287, rowP 25478347 31121736, rowP 7531586 30776977, rowP 168320 14406655, rowP 11817298 749920, rowP 29143906 5439670, rowP 32314333 23107536, rowP 17699382 33529069, rowP 2028825 24774713, rowP 3240787 6865602, rowP 19947932 302340, rowP 33025550 12597909, rowP 27503659 29677541, rowP 9703181 31990138, rowP 368 16888465]⟩
def rowsW_row139 : TRow := ⟨14911, [rowP 23833271 31998485, rowP 5935183 29580547, rowP 601412 12325435, rowP 14013013 229280, rowP 30627917 7309743, rowP 31191900 25361611, rowP 15051388 33465430, rowP 910856 22230068, rowP 5157095 4675654, rowP 22869341 1145166, rowP 33521711 15729919, rowP 24769679 31528334, rowP 6755559 30232378, rowP 355062 13343871, rowP 12985420 434105, rowP 30009910 6463594, rowP 31699658 24445050, rowP 16096495 33540616, rowP 1282187 23209871, rowP 4424333 5424627, rowP 21881649 795359, rowP 33423679 14686707, rowP 25674912 31000646, rowP 7615026 30831726, rowP 172767 14375700, rowP 11972616 702676, rowP 29340288 5657674, rowP 32149210 23498581, rowP 17144257 33550416, rowP 1713957 24164584, rowP 3739753 6217881, rowP 20874047 507890, rowP 33260717 13651649, rowP 26545439 30417479, rowP 8510230 31376254, rowP 55239 15416895, rowP 10978554 1033947, rowP 28621663 4895126, rowP 32538804 22525895, rowP 18190587 33494792, rowP 2204481 25090482, rowP 3106026 7052322, rowP 19850464 283880, rowP 33033460 12628783, rowP 27377865 29781108, rowP 9437680 31863838, rowP 2935 16463397, rowP 10007109 1426625, rowP 27856838 4178925, rowP 32866918 21530786, rowP 19231404 33373960, rowP 2751847 25983953, rowP 2525624 7924695, rowP 18814895 124203, rowP 32742795 11622098, rowP 28168942 29094015, rowP 10393757 32292577, rowP 16059 17511122, rowP 9062071 1879178, rowP 27048798 3511863, rowP 33132275 20517136, rowP 20262649 33188392, rowP 3353920 26841514, rowP 2000811 8831597]⟩
def rowsW_row140 : TRow := ⟨12680, [rowP 23714141 32053146, rowP 5736462 29409584, rowP 710183 11947572, rowP 14531401 150992, rowP 30987081 7857871, rowP 30773820 26027623, rowP 14141786 33346147, rowP 601253 21228420, rowP 6035998 3889189, rowP 24070771 1668310, rowP 33549810 17170993, rowP 23353689 32211754, rowP 5443010 29146967, rowP 827966 11571793, rowP 14922254 102861, rowP 31192512 8193847, rowP 30552848 26353588, rowP 13753623 33279726, rowP 501235 20847528, rowP 6341451 3640633, rowP 24423383 1843659, rowP 33535947 17564554, rowP 22989614 32361858, rowP 5155802 28877534, rowP 954536 11198883, rowP 15314128 63917, rowP 31390001 8534553, rowP 30324287 26674278, rowP 13367126 33204214, rowP 410185 20464393, rowP 6652655 3399314, rowP 24771782 2027236, rowP 33512850 17957681, rowP 22622115 32503376, rowP 4874997 28601435, rowP 1089824 10829046, rowP 15706809 34181, rowP 31579439 8879800, rowP 30088261 26989514, rowP 12982508 33119650, rowP 328152 20079227, rowP 6969436 3165366, rowP 25115776 2218940, rowP 33480533 18350157, rowP 22251397 32636229, rowP 4600750 28318821, rowP 1233755 10462486, rowP 16100079 13670, rowP 31760721 9229398, rowP 29844901 27299124, rowP 12599980 33026083, rowP 255182 19692242, rowP 7291622 2938918, rowP 25455176 2418665, rowP 33439013 18741767, rowP 21877662 32760345, rowP 4333211 28029848, rowP 1386250 10099405, rowP 16493723 2395, rowP 31933748 9583155, rowP 29594342 27602937, rowP 12219754 32923563, rowP 191315 19303651, rowP 7619033 2720094]⟩
def rowsW_row141 : TRow := ⟨10739, [rowP 23594587 32106874, rowP 5540437 29235538, rowP 827781 11572362, rowP 15051983 88940, rowP 31324564 8419607, rowP 30324992 26673312, rowP 13240064 33177323, rowP 354817 20209389, rowP 6967981 3166415, rowP 25227707 2283625, rowP 33454114 18609161, rowP 21879940 32759618, rowP 4247271 27934073, rowP 1491479 9861925, rowP 16884533 343, rowP 32150168 10058041, rowP 29163405 28093455, rowP 11470446 32693031, rowP 78245 18395664, rowP 8512831 2176704, rowP 26759770 3293018, rowP 33154362 20419199, rowP 20104271 33221232, rowP 3103947 26499186, rowP 2337976 8234187, rowP 18715799 112376, rowP 32791931 11776828, rowP 27853695 29378270, rowP 9764290 32018405, rowP 1372 16562585, rowP 10156513 1361598, rowP 28172453 4463665, rowP 32658760 22185684, rowP 18288815 33486196, rowP 2124139 24948037, rowP 3357148 6708612, rowP 20523883 423700, rowP 33242177 13555414, rowP 26411525 30512392, rowP 8141999 31161513, rowP 125118 14732073, rowP 11879370 730842, rowP 29448864 5781566, rowP 31973234 23887490, rowP 16455281 33551342, rowP 1319563 23299175, rowP 4536807 5303446, rowP 22287161 930592, rowP 33495524 15372528, rowP 24854140 31482258, rowP 6622976 30132603, rowP 448001 12926017, rowP 13660800 291982, rowP 30573738 7230962, rowP 31105983 25504266, rowP 14625598 33415891, rowP 699841 21572318, rowP 5862847 4035491, rowP 23984547 1626990, rowP 33548940 17206441, rowP 23200165 32276270, rowP 5225384 28943980, rowP 966161 11166018, rowP 15479498 50264]⟩
def rowsW_row142 : TRow := ⟨9052, [rowP 23474618 32159666, rowP 5347155 29058449, rowP 954139 11200011, rowP 15574249 43183, rowP 31639853 8994093, rowP 29846401 27297261, rowP 12348918 32959464, rowP 172511 19176956, rowP 7948440 2510902, rowP 26333092 2987357, rowP 33235331 20033808, rowP 20361376 33167114, rowP 3180667 26606195, rowP 2337672 8234701, rowP 18845340 127956, rowP 32867934 12027085, rowP 27555801 29634006, rowP 9292039 31792112, rowP 22521 15908206, rowP 10885568 1068509, rowP 28828063 5104510, rowP 32290170 23166521, rowP 17111795 33551095, rowP 1531387 23780050, rowP 4270480 5594347, rowP 22037760 846062, rowP 33483930 15240770, rowP 24855188 31481682, rowP 6519894 30053598, rowP 509874 12672513, rowP 14046813 223670, rowP 30864624 7665690, rowP 30754900 26056187, rowP 13849486 33297003, rowP 462054 20687519, rowP 6679041 3379385, rowP 25030070 2170184, rowP 33464407 18512901, rowP 21847290 32770005, rowP 4137934 27810054, rowP 1616032 9592962, rowP 17311922 8522, rowP 32365304 10573469, rowP 28687923 28592884, rowP 10698547 32414503, rowP 13344 17446241, rowP 9471734 1674073, rowP 27708445 4049953, rowP 32810109 21719007, rowP 18646529 33449967, rowP 2236768 25146825, rowP 3298917 6786698, rowP 20556690 431251, rowP 33273018 13717237, rowP 26167867 30680116, rowP 7778839 30937166, rowP 202327 14179514, rowP 12542325 543279, rowP 29970999 6413864, rowP 31545924 24737129, rowP 15374659 33495703, rowP 888716 22165218, rowP 5494512 4360469, rowP 23657689 1475775]⟩
def rowsW_row143 : TRow := ⟨7590, [rowP 23354239 32211519, rowP 5156664 28878363, rowP 1089188 10830723, rowP 16097690 13767, rowP 31932466 9580455, rowP 29339099 27898100, rowP 11471013 32693220, rowP 55045 18135152, rowP 8972529 1925891, rowP 27380181 3775212, rowP 32895076 21434419, rowP 18811334 33430664, rowP 2254190 25177020, rowP 3356431 6709569, rowP 20777778 483951, rowP 33334611 14070253, rowP 25758351 30948107, rowP 7261411 30594757, rowP 335286 13439860, rowP 13401852 343047, rowP 30572717 7229487, rowP 30968836 25725561, rowP 14108545 33340825, rowP 493244 20815441, rowP 6678564 3379745, rowP 25143417 2234807, rowP 33435323 18772822, rowP 21471675 32884264, rowP 3799763 27410217, rowP 1907884 9006889, rowP 18096483 51950, rowP 32680908 11434226, rowP 27927116 29313351, rowP 9615516 31949066, rowP 12240 16136452, rowP 10794465 1102980, rowP 28851461 5128715, rowP 32226686 23318534, rowP 16816008 33554387, rowP 1358160 23389909, rowP 4649231 5184676, rowP 22687418 1075480, rowP 33539048 16058931, rowP 24008999 31915785, rowP 5685407 29364779, rowP 848985 11507829, rowP 15380617 58230, rowP 31610454 8938210, rowP 29803701 27350090, rowP 12157292 32905801, rowP 128515 18849835, rowP 8343853 2273651, rowP 26813803 3333188, rowP 33079687 20740093, rowP 19522455 33328307, rowP 2627128 25791094, rowP 2937709 7293386, rowP 20076544 327613, rowP 33203536 13363861, rowP 26356817 30550604, rowP 7861708 30989488, rowP 207479 14146851, rowP 12701349 502625, rowP 30151300 6647613]⟩
def rowsW_row144 : TRow := ⟨6328, [rowP 23233459 32262431, rowP 4969010 28695322, rowP 1232855 10464702, rowP 16621794 719, rowP 32201957 10177796, rowP 28804200 28474507, rowP 10608973 32379387, rowP 2879 17088045, rowP 10035187 1414272, rowP 28362589 4642385, rowP 32435859 22800657, rowP 17243427 33547953, rowP 1477388 23661275, rowP 4535581 5304755, rowP 22655339 1063443, rowP 33542914 16155663, rowP 23802715 32012613, rowP 5418652 29124604, rowP 1009664 11044914, rowP 16000374 17994, rowP 31946876 9610880, rowP 29229298 28020908, rowP 11191228 32597194, rowP 25910 17709278, rowP 9470658 1674594, rowP 27905071 4221507, rowP 32648263 22216409, rowP 17864420 33519168, rowP 1742928 24223368, rowP 4118959 5766152, rowP 22069149 856461, rowP 33508378 15534963, rowP 24362324 31741877, rowP 5883888 29536933, rowP 808121 11632997, rowP 15380021 58279, rowP 31670968 9053802, rowP 29637300 27551871, rowP 11781153 32793280, rowP 71940 18329231, rowP 8916160 1955651, rowP 27432275 3817868, rowP 32838876 21624694, rowP 18483920 33467396, rowP 2029110 24775238, rowP 3719717 6242667, rowP 21475693 671338, rowP 33450870 14915969, rowP 24911519 31450595, rowP 6364081 29931744, rowP 628503 12228142, rowP 14761587 121519, rowP 31374611 8507329, rowP 30027645 27068041, rowP 12377937 32967377, rowP 140906 18947054, rowP 8372456 2257058, rowP 26944850 3432022, rowP 33007436 21026322, rowP 19101077 33392710, rowP 2335541 25316127, rowP 3338403 6733645, rowP 20875786 508328, rowP 33370469 14299531]⟩
def rowsW_row145 : TRow := ⟨5281, [rowP 23112285 32312397, rowP 4784239 28509371, rowP 1385060 10102148, rowP 17146050 4054, rowP 32447914 10785206, rowP 28242879 29025217, rowP 9765376 32018905, rowP 16217 16039725, rowP 11131163 978574, rowP 29274320 5583586, rowP 31861071 24122437, rowP 15671425 33517950, rowP 858268 22074582, rowP 5861031 4037047, rowP 24452269 1858485, rowP 33489594 18250771, rowP 21723336 32808774, rowP 3800142 27410679, rowP 2030821 8776039, rowP 18617824 101271, rowP 32913636 12184732, rowP 27122818 29984921, rowP 8453785 31344146, rowP 145765 14570444, rowP 12540589 543732, rowP 30209169 6724475, rowP 31157642 25418878, rowP 14205347 33356132, rowP 454517 20655937, rowP 7022196 3127506, rowP 25732932 2590245, rowP 33295584 19712937, rowP 20296157 33181240, rowP 2916348 26229799, rowP 2790559 7511774, rowP 20075372 327378, rowP 33254637 13619755, rowP 25922794 30842541, rowP 7206527 30556798, rowP 403861 13118219, rowP 13982761 234362, rowP 31040200 7943063, rowP 30343063 26648525, rowP 12759147 33066172, rowP 176926 19207312, rowP 8258759 2323466, rowP 26944374 3431660, rowP 32973901 21152413, rowP 18841780 33426917, rowP 2139687 24975858, rowP 3658402 6319122, rowP 21507427 680630, rowP 33468281 15079181, rowP 24652082 31591447, rowP 6033242 29662945, rowP 788510 11694275, rowP 15446532 52854, rowP 31760990 9229932, rowP 29423632 27801875, rowP 11344004 32650312, rowP 27642 17739905, rowP 9561163 1631141, rowP 28077233 4376224, rowP 32527031 22558072]⟩
def rowsW_row146 : TRow := ⟨4396, [rowP 22990724 32361415, rowP 4602395 28320557, rowP 1545720 9743260, rowP 17669946 23768, rowP 32669963 11401758, rowP 27656370 29549019, rowP 8942744 31612850, rowP 95005 14994284, rowP 12255041 620950, rowP 30109815 6593072, rowP 31174953 25390005, rowP 14109135 33340921, rowP 403210 20433295, rowP 7316939 2921597, rowP 26143919 2858170, rowP 33175484 20322885, rowP 19556840 33322567, rowP 2437837 25486820, rowP 3376299 6683137, rowP 21190428 590847, rowP 33447034 14881922, rowP 24711470 31559725, rowP 5984363 29622032, rowP 848609 11508964, rowP 15771623 30163, rowP 31960971 9640792, rowP 29029537 28238262, rowP 10668852 32402928, rowP 380 16890259, rowP 10458843 1235235, rowP 28873982 5152104, rowP 32055759 23708383, rowP 15997388 33536298, rowP 921048 22259634, rowP 5812253 4079004, rowP 24511548 1889130, rowP 33471060 18447703, rowP 21408147 32902644, rowP 3513539 27050961, rowP 2321773 8261632, rowP 19333631 195909, rowP 33126215 13010893, rowP 26330634 30568777, rowP 7504509 30759057, rowP 355429 13342116, rowP 13886174 250968, rowP 31057584 7971192, rowP 30245840 26780771, rowP 12473165 32992952, rowP 120546 18784786, rowP 8743538 2048502, rowP 27483276 3859970, rowP 32740957 21938022, rowP 17895625 33517112, rowP 1641889 24015783, rowP 4447949 5398984, rowP 22780156 1110701, rowP 33552908 16551135, rowP 23200165 32276270, rowP 4759052 28483570, rowP 1452317 9949151, rowP 17444104 13259, rowP 32596084 11188084, rowP 27827488 29401258]⟩
def rowsW_row147 : TRow := ⟨3638, [rowP 22868784 32409482, rowP 4423524 28128924, rowP 1714747 9388237, rowP 18192970 59841, rowP 32867765 12026512, rowP 27045961 30044764, rowP 8143537 31162436, rowP 238938 13955806, rowP 13401266 343167, rowP 30863975 7664686, rowP 30382569 26594004, rowP 12570278 33018418, rowP 116903 18754327, rowP 8885908 1971736, rowP 27707084 4048785, rowP 32605484 22339671, rowP 17341386 33544943, rowP 1358632 23391008, rowP 5016508 4812236, rowP 23655507 1474795, rowP 33532743 17630012, rowP 22066312 32698912, rowP 3862479 27486304, rowP 2109804 8632154, rowP 19040894 153415, rowP 33088446 12850545, rowP 26358289 30549579, rowP 7423489 30704985, rowP 403731 13118802, rowP 14240983 192810, rowP 31308960 8392504, rowP 29865988 27272882, rowP 11750166 32783581, rowP 37942 17904918, rowP 9648680 1589755, rowP 28339949 4620811, rowP 32302279 23137040, rowP 16488343 33551944, rowP 1042380 22598722, rowP 5639898 4229900, rowP 24424447 1844204, rowP 33467735 18480603, rowP 21250165 32947178, rowP 3334825 26815996, rowP 2542783 7897130, rowP 19882966 289969, rowP 33266955 13684731, rowP 25645846 31018787, rowP 6727623 30211525, rowP 610857 12291258, rowP 15087257 85331, rowP 31716375 9142001, rowP 29315567 27924624, rowP 10943051 32507362, rowP 2260 17052592, rowP 10429883 1247040, rowP 28942919 5224266, rowP 31958936 23917967, rowP 15636046 33515576, rowP 766810 21791386, rowP 6292083 3680003, rowP 25173615 2252222, rowP 33359575 19326790, rowP 20422454 33153638]⟩
def rowsW_row148 : TRow := ⟨2995, [rowP 22746473 32456595, rowP 4247669 27934519, rowP 1892047 9037272, rowP 18714612 112238, rowP 33041018 12658513, rowP 26412993 30511362, rowP 7370145 30669012, rowP 447452 12928345, rowP 14564175 146598, rowP 31532199 8791890, rowP 29489768 27725548, rowP 11068368 32553275, rowP 2299 17054983, rowP 10549185 1198814, rowP 29120322 5413998, rowP 31788489 24269656, rowP 15115995 33471985, rowP 583833 21164621, rowP 6915373 3204484, rowP 25953001 2731578, rowP 33168464 20355198, rowP 19265293 33368914, rowP 2156461 25005734, rowP 3885142 6040856, rowP 22224088 908802, rowP 33545234 16221756, rowP 23262313 32250369, rowP 4623933 28343231, rowP 1643953 9534333, rowP 18161806 57231, rowP 32895740 12122309, rowP 26862420 30184811, rowP 7835231 30972845, rowP 328976 13471101, rowP 14014782 228985, rowP 31259732 8307760, rowP 29845276 27298659, rowP 11593812 32733634, rowP 20692 17610215, rowP 10036829 1413551, rowP 28737342 5011573, rowP 32028319 23768555, rowP 15669635 33517832, rowP 737968 21698346, rowP 6471413 3538431, rowP 25482947 2435486, rowP 33277937 19810556, rowP 19813247 33277442, rowP 2436906 25485287, rowP 3536750 6473573, rowP 21695730 737166, rowP 33517651 15666905, rowP 23771043 32027178, rowP 5013523 28739261, rowP 1412452 10039335, rowP 17607482 20556, rowP 32732789 11591209, rowP 27300790 29843560, rowP 8310122 31261114, rowP 228534 14017481, rowP 13468418 329515, rowP 30971386 7832916, rowP 30186456 26860233, rowP 12124938 32896499]⟩
def rowsW_row149 : TRow := ⟨2455, [rowP 22623797 32502751, rowP 4074872 27737391, rowP 2077523 8690558, rowP 19234362 180908, rowP 33189457 13296798, rowP 25758856 30947787, rowP 6624879 30134051, rowP 719734 11915914, rowP 15738020 32215, rowP 32110413 9967808, rowP 28503140 28776285, rowP 9616598 31949576, rowP 60579 15352777, rowP 12286893 612069, rowP 30364247 6935084, rowP 30737248 26082724, rowP 12919863 33104977, rowP 128737 18851615, rowP 9031132 1895241, rowP 28026931 4330574, rowP 32363977 22984294, rowP 16390955 33549984, rowP 921243 22260199, rowP 6112390 3825904, rowP 25200159 2267598, rowP 33312553 19615806, rowP 19878853 33265236, rowP 2403616 25430228, rowP 3657657 6320057, rowP 22006918 835911, rowP 33541703 16123814, rowP 23231804 32263121, rowP 4511361 28223778, rowP 1773735 9269184, rowP 18586142 97804, rowP 33041458 12660252, rowP 26303926 30587240, rowP 7152773 30519307, rowP 542589 12544973, rowP 15086662 85391, rowP 31833583 9375811, rowP 28961556 28310507, rowP 10212929 32216941, rowP 17785 16004900, rowP 11660736 799212, rowP 29970629 6413393, rowP 31089066 25531980, rowP 13558686 33242817, rowP 222157 19498429, rowP 8457419 2208209, rowP 27533653 3901889, rowP 32593891 22372547, rowP 17044476 33552303, rowP 1146811 22873562, rowP 5616082 4251079, rowP 24628681 1950568, rowP 33410559 18969671, rowP 20518638 33131931, rowP 2751519 25983454, rowP 3260349 6838942, rowP 21382105 644331, rowP 33503537 15471405, rowP 23830017 31999994, rowP 4966462 28692797]⟩
def rowsW_row150 : TRow := ⟨2003, [rowP 22500764 32547947, rowP 3905177 27537587, rowP 2271074 8348287, rowP 19751712 265785, rowP 33312856 13940393, rowP 25084988 31353082, rowP 5909969 29559153, rowP 1054719 10922466, rowP 16917001 582, rowP 32595087 11185266, rowP 27429966 29738461, rowP 8227716 31212625, rowP 291141 13665251, rowP 14078264 218513, rowP 31421795 8591175, rowP 29468165 27750582, rowP 10791672 32450385, rowP 2329 16497654, rowP 11317252 913301, rowP 29826769 6232826, rowP 31140890 25446692, rowP 13527999 33236789, rowP 196600 19338108, rowP 8713476 2064939, rowP 27855941 4178135, rowP 32399970 22893138, rowP 16357898 33549191, rowP 868360 22104813, rowP 6341920 3640261, rowP 25566067 2486272, rowP 33209146 20163458, rowP 19199872 33378592, rowP 1998264 24718094, rowP 4270879 5593901, rowP 23023093 1205960, rowP 33545115 17336261, rowP 21972078 32729907, rowP 3553771 27102694, rowP 2559996 7869599, rowP 20300249 374069, rowP 33398201 14492964, rowP 24594683 31621817, rowP 5490088 29189940, rowP 1258540 10401818, rowP 17475949 14556, rowP 32772637 11715449, rowP 26992160 30086231, rowP 7751452 30919725, rowP 403992 13117636, rowP 14631527 137774, rowP 31686436 9083703, rowP 29095467 28167372, rowP 10272739 32242233, rowP 20960 15938842, rowP 11848896 740176, rowP 30170879 6673515, rowP 30844032 25920499, rowP 12981343 33119380, rowP 120474 18784192, rowP 9208192 1804412, rowP 28269611 4554293, rowP 32187502 23410318, rowP 15799260 33525904, rowP 699670 21571745]⟩
def rowsW_row151 : TRow := ⟨1628, [rowP 22377381 32592181, rowP 3738624 27335156, rowP 2472593 8010645, rowP 20266158 366784, rowP 33411027 14588316, rowP 24392869 31726356, rowP 5227552 28946038, rowP 1451101 9951881, rowP 18095291 51856, rowP 32983267 12436837, rowP 26278167 30604974, rowP 6913922 30348892, rowP 691610 12009797, rowP 15901891 22849, rowP 32278462 10359556, rowP 28001045 29247205, rowP 8768906 31519737, rowP 207105 14149213, rowP 13723455 280260, rowP 31308661 8391987, rowP 29532050 27676260, rowP 10760793 32438557, rowP 5867 16333554, rowP 11597223 819689, rowP 30090444 6567763, rowP 30845010 25918995, rowP 12855531 33089645, rowP 91337 18525480, rowP 9559544 1631913, rowP 28644636 4918071, rowP 31917479 24005451, rowP 15017311 33461870, rowP 462054 20687519, rowP 7645252 2703047, rowP 26995953 3471113, rowP 32731125 21968339, rowP 17209176 33548870, rowP 1111680 22782711, rowP 5887072 4014781, rowP 25172580 2251623, rowP 33272036 19842484, rowP 19393658 33349156, rowP 2029110 24775238, rowP 4315059 5544690, rowP 23205687 1280450, rowP 33530967 17664228, rowP 21533411 32866143, rowP 3198661 26631039, rowP 2956089 7266620, rowP 21128899 574196, rowP 33503491 15470809, rowP 23591856 32108088, rowP 4600338 28318387, rowP 1833392 9151134, rowP 18977718 144935, rowP 33190077 13299722, rowP 25533804 31087950, rowP 6210181 29808438, rowP 966161 11166018, rowP 16788920 4, rowP 32596084 11188084, rowP 27326058 29823169, rowP 8000668 31075719, rowP 369222 13276825]⟩
def rowsW_row152 : TRow := ⟨1317, [rowP 22253657 32635449, rowP 3575255 27130148, rowP 2681969 7677819, rowP 20777197 483808, rowP 33483821 15239579, rowP 23684020 32066788, rowP 4579667 28296538, rowP 1907331 9007949, rowP 19267067 185784, rowP 33272582 13714886, rowP 25056244 31369428, rowP 5686753 29365965, rowP 1257859 10403477, rowP 17735979 27417, rowP 32922494 12215970, rowP 26358780 30549238, rowP 6887192 30329426, rowP 739021 11852655, rowP 16196820 10042, rowP 32436503 10755448, rowP 27580663 29613122, rowP 8170880 31178811, rowP 355184 13343286, rowP 14662547 133804, rowP 31818701 9345614, rowP 28711608 28568960, rowP 9527012 31906972, rowP 109580 14862822, rowP 13146074 397661, rowP 31074287 7998336, rowP 29742096 27425542, rowP 10944172 32507778, rowP 4275 16398473, rowP 11660166 799394, rowP 30209528 6724954, rowP 30663452 26192491, rowP 12410432 32976172, rowP 40156 17937311, rowP 10217331 1335619, rowP 29231702 5536186, rowP 31467921 24880187, rowP 13913449 33308211, rowP 216921 19466384, rowP 8829714 2001824, rowP 28149041 4442040, rowP 32148731 23499677, rowP 15440572 33501101, rowP 533082 20972822, rowP 7508994 2792401, rowP 26970658 3451724, rowP 32700152 22062580, rowP 16978947 33553219, rowP 985978 22443943, rowP 6266290 3700694, rowP 25706471 2573576, rowP 33117541 20580994, rowP 18515623 33464124, rowP 1571796 23867364, rowP 5112061 4719059, rowP 24367123 1814987, rowP 33397386 19067390, rowP 20037666 33234568, rowP 2285606 25231104, rowP 4056023 5838923]⟩
def rowsW_row153 : TRow := ⟨1061, [rowP 22129599 32677749, rowP 3415108 26922612, rowP 2899088 7349991, rowP 21284330 616742, rowP 33531125 15893188, rowP 22959997 32373632, rowP 3968254 27612596, rowP 2421627 8094356, rowP 20426539 401703, rowP 33461269 15011617, rowP 23773216 32026181, rowP 4556987 28272475, rowP 1984051 8862845, rowP 19558609 232161, rowP 33345058 14134951, rowP 24566998 31636363, rowP 5179673 28900416, rowP 1587577 9653323, rowP 18682950 108588, rowP 33182816 13265626, rowP 25339137 31205260, rowP 5834582 29494674, rowP 1233305 10463594, rowP 17801997 31326, rowP 32974992 12406058, rowP 26087487 30734071, rowP 6519894 30053598, rowP 922220 11291407, rowP 16918197 592, rowP 32722164 11558635, rowP 26809970 30224104, rowP 7233704 30575635, rowP 655187 12134461, rowP 16034005 16469, rowP 32425036 10725711, rowP 27504578 29676776, rowP 7974030 31059334, rowP 432947 12990415, rowP 15151877 78915, rowP 32084431 9909601, rowP 28169381 29093609, rowP 8738815 31503352, rowP 256118 13856890, rowP 14274266 187754, rowP 31701297 9112571, rowP 28802532 28476221, rowP 9525934 31906455, rowP 125190 14731479, rowP 13403609 342686, rowP 31276698 8336837, rowP 29402273 27826329, rowP 10333199 32267523, rowP 40529 15611752, rowP 12542325 543279, rowP 30811814 7584554, rowP 29966935 27145738, rowP 11158369 32585553, rowP 2369 16495263, rowP 11692807 788977, rowP 30307936 6857811, rowP 30494952 26436340, rowP 11999150 32859661, rowP 10816 17379557, rowP 10857416 1079096]⟩
def rowsW_row154 : TRow := ⟨848, [rowP 22005214 32719079, rowP 3258224 26712599, rowP 3123830 7027341, rowP 21787062 765457, rowP 33552868 16548146, rowP 22222391 32646212, rowP 3395138 26896256, rowP 2991982 7214669, rowP 21567977 698547, rowP 33548176 16319118, rowP 22438553 32570386, rowP 3534547 27078027, rowP 2862703 7403778, rowP 21347998 634634, rowP 33540358 16090176, rowP 22653659 32491616, rowP 3676425 27257877, rowP 2736019 7594636, rowP 21127167 573731, rowP 33529415 15861363, rowP 22867670 32409916, rowP 3820746 27435774, rowP 2611952 7787205, rowP 20905525 515849, rowP 33515349 15632720, rowP 23080546 32325302, rowP 3967481 27611683, rowP 2490526 7981450, rowP 20683113 460998, rowP 33498162 15404290, rowP 23292246 32237790, rowP 4116605 27785573, rowP 2371764 8177336, rowP 20459974 409190, rowP 33477858 15176116, rowP 23502732 32147395, rowP 4268090 27957410, rowP 2255687 8374824, rowP 20236147 360432, rowP 33454440 14948241, rowP 23711964 32054134, rowP 4421906 28127163, rowP 2142317 8573879, rowP 20011676 314736, rowP 33427914 14720707, rowP 23919903 31958026, rowP 4578026 28294800, rowP 2031676 8774463, rowP 19786602 272108, rowP 33398283 14493556, rowP 24126510 31859087, rowP 4736420 28460289, rowP 1923784 8976539, rowP 19560967 232558, rowP 33365553 14266831, rowP 24331747 31757337, rowP 4897058 28623601, rowP 1818661 9180070, rowP 19334813 196092, rowP 33329731 14040574, rowP 24535576 31652793, rowP 5059912 28784704, rowP 1716327 9385016, rowP 19108182 162717]⟩
def rowsW_row155 : TRow := ⟨679, [rowP 21880510 32759436, rowP 3104640 26500161, rowP 3356072 6710047, rowP 22284902 929807, rowP 33549016 17203453, rowP 21472823 32883930, rowP 2862035 26149661, rowP 3616167 6372323, rowP 22685739 1074849, rowP 33532774 17629414, rowP 21062105 32998026, rowP 2628413 25793111, rowP 3884759 6041316, rowP 23082762 1230027, rowP 33505715 18054826, rowP 20648621 33101651, rowP 2403925 25430740, rowP 4161674 5717239, rowP 23475714 1395242, rowP 33467857 18479413, rowP 20232637 33194738, rowP 2188715 25062783, rowP 4446732 5400302, rowP 23864342 1570387, rowP 33419224 18902901, rowP 19814423 33277226, rowP 1982923 24689478, rowP 4739751 5090710, rowP 24248394 1755349, rowP 33359847 19325017, rowP 19394248 33349063, rowP 1786682 24311064, rowP 5040540 4788661, rowP 24627624 1950009, rowP 33289766 19745488, rowP 18972384 33410201, rowP 1600118 23927787, rowP 5348906 4494353, rowP 25001786 2154240, rowP 33209025 20164043, rowP 18549103 33460602, rowP 1423351 23539894, rowP 5664650 4207973, rowP 25370638 2367911, rowP 33117677 20580412, rowP 18124678 33500233, rowP 1256496 23147636, rowP 5987567 3929707, rowP 25733943 2590884, rowP 33015780 20994325, rowP 17699382 33529069, rowP 1099661 22751265, rowP 6317450 3659736, rowP 26091466 2823015, rowP 32903399 21405516, rowP 17273492 33547090, rowP 952946 22351037, rowP 6654085 3398232, rowP 26442976 3064154, rowP 32780609 21813720, rowP 16847281 33554285, rowP 816447 21947211, rowP 6997255 3145365, rowP 26788246 3314146]⟩
def rowsW_row156 : TRow := ⟨541, [rowP 21755494 32798817, rowP 2954394 26285348, rowP 3595685 6398283, rowP 22777364 1109631, rowP 33519576 17858109, rowP 20712939 33086264, rowP 2370538 25375042, rowP 4291747 5570608, rowP 23774303 1528749, rowP 33415156 18934512, rowP 19654031 33305945, rowP 1846542 24429011, rowP 5039686 4789498, rowP 24742168 2011224, rowP 33241603 20001951, rowP 18583170 33456949, rowP 1384584 23451186, rowP 5836395 4058197, rowP 25676939 2555053, rowP 32999640 21055991, rowP 17504805 33538647, rowP 986584 22445631, rowP 6678564 3379745, rowP 26574731 3157976, rowP 32690272 22092252, rowP 16423416 33550701, rowP 654194 21416523, rowP 7562694 2756960, rowP 27431813 3817488, rowP 32314784 23106429, rowP 15343498 33493059, rowP 388797 20368138, rowP 8485110 2192430, rowP 28244625 4530849, rowP 31874736 24094308, rowP 14269537 33365962, rowP 191495 19304833, rowP 9441981 1688501, rowP 29009789 5295094, rowP 31371958 25051784, rowP 13205995 33169938, rowP 63107 18231025, rowP 10429330 1247266, rowP 29724126 6107048, rowP 30808537 25974878, rowP 12157292 32905801, rowP 4168 17151177, rowP 11443055 870559, rowP 30384668 6963337, rowP 30186815 26859756, rowP 11127785 32574649, rowP 14921 16069775, rowP 12478944 559946, rowP 30988670 7860403, rowP 29509376 27702739, rowP 10121752 32177858, rowP 95323 14991312, rowP 13532692 316716, rowP 31533622 8794519, rowP 28779033 28500327, rowP 9143373 31717076, rowP 245040 13920270, rowP 14599921 141881, rowP 32017261 9761804]⟩
def rowsW_row157 : TRow := ⟨429, [rowP 21630175 32837221, rowP 2807523 26068215, rowP 3842540 6092220, rowP 23263967 1304755, rowP 33464593 18511117, rowP 19944410 33252769, rowP 1922117 24574716, rowP 5016081 4812655, rowP 24828288 2058004, rowP 33196039 20226449, rowP 18224725 33491871, rowP 1195802 22997708, rowP 6315580 3661227, rowP 26306386 2968889, rowP 32751646 21904841, rowP 16489538 33551965, rowP 636358 21354082, rowP 7727119 2650265, rowP 27682430 4027656, rowP 32136173 23528318, rowP 14757432 33432408, rowP 249777 19661439, rowP 9235581 1790597, rowP 28941684 5222966, rowP 31356212 25079494, rowP 13046957 33134481, rowP 40198 17937907, rowP 10824810 1091431, rowP 30070661 6542017, rowP 30420116 26541755, rowP 11376432 32661375, rowP 9865 16201945, rowP 12477788 560252, rowP 31057270 7970683, rowP 29337910 27899443, rowP 9763747 32018155, rowP 159104 14472144, rowP 14176810 202751, rowP 31890946 9493664, rowP 28121183 29138015, rowP 8226173 31211711, rowP 486317 12767029, rowP 15903682 22756, rowP 32562760 11094648, rowP 26782968 30244208, rowP 6780178 30250679, rowP 987998 11104862, rowP 17639909 22194, rowP 33065516 12756491, rowP 25337594 31206176, rowP 5441247 29145351, rowP 1658776 9503443, rowP 19366898 201072, rowP 33393832 14461394, rowP 23800543 32013614, rowP 4223719 27907566, rowP 2491467 7979923, rowP 21066151 557474, rowP 33544190 16191098, rowP 22188274 32657877, rowP 3140635 26550579, rowP 3477152 6550619, rowP 22719472 1087583, rowP 33514981 17927080]⟩
def rowsW_row158 : TRow := ⟨339, [rowP 21504559 32874644, rowP 2664062 25848813, rowP 4096499 5792025, rowP 23744236 1514987, rowP 33384150 19161479, rowP 19168922 33383079, rowP 1518111 23751075, rowP 5786343 4101424, rowP 25842487 2659998, rowP 32876761 21497344, rowP 16784735 33554430, rowP 681908 21511774, rowP 7699293 2668130, rowP 27756721 4091577, rowP 32042565 23737394, rowP 14400395 33385217, rowP 172425 19176364, rowP 9796517 1521239, rowP 29448080 5780663, rowP 30898494 25836159, rowP 12064303 32878875, rowP 6 16792254, rowP 12035444 684031, rowP 30882231 7692970, rowP 29467774 27751034, rowP 9823879 32045683, rowP 168151 14407839, rowP 14370625 173502, rowP 32030062 9789681, rowP 27779446 29443150, rowP 7724602 30902553, rowP 673446 12071520, rowP 16754657 15, rowP 32868273 12028232, rowP 25867781 30878158, rowP 5809086 29472691, rowP 1505633 9830723, rowP 19139148 167090, rowP 33379849 14363183, rowP 23771586 32026929, rowP 4116213 27785121, rowP 2647822 7730934, rowP 21475693 671338, rowP 33554405 16747138, rowP 21533411 32866143, rowP 2680348 25874100, rowP 4076825 5814777, rowP 23716863 1502522, rowP 33388397 19131703, rowP 19198689 33378765, rowP 1530638 23778420, rowP 5763636 4121148, rowP 25817164 2643769, rowP 32885197 21468474, rowP 16814812 33554389, rowP 690421 21540621, rowP 7674013 2684427, rowP 27733961 4071913, rowP 32055018 23710016, rowP 14430173 33389451, rowP 176753 19206129, rowP 9769178 1533778, rowP 29428346 5757965, rowP 30914712 25810828]⟩
def rowsW_row159 : TRow := ⟨266, [rowP 21378655 32911085, rowP 2524047 25627197, rowP 4357423 5497865, rowP 24217701 1740123, rowP 33278370 19808204, rowP 18388180 33476909, rowP 1159731 22906583, rowP 6599524 3439690, rowP 26811887 3331757, rowP 32459269 22739445, rowP 15344689 33493161, rowP 309372 19984257, rowP 9176564 1820442, rowP 29075840 5365870, rowP 31124085 25474474, rowP 12348342 32959306, rowP 956 16956390, rowP 12003735 693408, rowP 30935056 7775520, rowP 29316759 27923284, rowP 9497745 31892912, rowP 244633 13922626, rowP 14987996 95679, rowP 32328350 10481409, rowP 27096766 30005286, rowP 6886709 30329074, rowP 1032382 10982805, rowP 18031140 46924, rowP 33209870 13394487, rowP 24537166 31651964, rowP 4601161 28319255, rowP 2338280 8233672, rowP 21033018 548749, rowP 33550604 16418887, rowP 21722193 32809127, rowP 2716317 25929598, rowP 4119352 5765701, rowP 23894841 1584639, rowP 33339341 19455080, rowP 18744485 33438693, rowP 1294204 23238744, rowP 6316982 3660108, rowP 26522429 3120503, rowP 32583033 22403147, rowP 15702036 33519944, rowP 381625 20335246, rowP 8858850 1986189, rowP 28829311 5105799, rowP 31306569 25166069, rowP 12694970 33050207, rowP 8610 17314657, rowP 11661305 799029, rowP 30739568 7475190, rowP 29551956 27652921, rowP 9822247 32044939, rowP 187435 14276381, rowP 14632120 137698, rowP 32190337 10150703, rowP 27376938 29781863, rowP 7178406 30537224, rowP 912216 11320405, rowP 17673528 23959, rowP 33133873 13044289, rowP 24853092 31482834]⟩
def rowsW_row160 : TRow := ⟨208, [rowP 21252470 32946541, rowP 2387512 25403420, rowP 4625170 5209901, rowP 24683901 1979942, rowP 33147414 20450304, rowP 17603899 33534052, rowP 848046 22043764, rowP 7452449 2830040, rowP 27731697 4069961, rowP 31946110 23945173, rowP 13915217 33308517, rowP 81468 18428574, rowP 10732167 1126900, rowP 30247979 6776540, rowP 30008807 27092251, rowP 10365400 32280879, rowP 124972 14733259, rowP 14305194 183118, rowP 32110656 9968354, rowP 27429504 29738841, rowP 7126685 30500999, rowP 976447 11137118, rowP 17998163 44485, rowP 33229350 13490536, rowP 24333349 31756529, rowP 4356218 28055238, rowP 2594580 7814636, rowP 21631892 717729, rowP 33549782 17172189, rowP 20870568 33047417, rowP 2188420 25062263, rowP 4900858 4927021, rowP 25030070 2170184, rowP 33056404 20834677, rowP 17209176 33548870, rowP 728475 21667296, rowP 7783381 2614380, rowP 28027818 4331376, rowP 31773156 24300296, rowP 13526826 33236558, rowP 47218 18035061, rowP 11102286 988924, rowP 30479684 7096444, rowP 29762301 27400893, rowP 10002186 32125634, rowP 177706 14341795, rowP 14696541 129520, rowP 32266702 10331225, rowP 27121406 29986027, rowP 6806272 30270001, rowP 1113607 10766696, rowP 18391751 77867, rowP 33302166 13878767, rowP 23978608 31930265, rowP 4094150 27759694, rowP 2809510 7483229, rowP 22008622 836470, rowP 33535834 17566943, rowP 20486397 33139274, rowP 1997415 24716514, rowP 5183130 4650709, rowP 25371665 2368523, rowP 32956371 21216801, rowP 16814215 33554391]⟩
def rowsW_row161 : TRow := ⟨163, [rowP 21126012 32981010, rowP 2254489 25177537, rowP 4899592 4928290, rowP 25142380 2234210, rowP 32991483 21086800, rowP 16817802 33554382, rowP 583989 21165198, rowP 8341786 2274853, rowP 28597372 4870962, rowP 31340415 25107174, rowP 12506868 33001861, rowP 196 16858388, rowP 12350072 594652, rowP 31259129 8306728, rowP 28712028 28568535, rowP 8482512 31360523, rowP 542287 12546130, rowP 16655458 441, rowP 32949022 12310937, rowP 25282712 31238595, rowP 5014802 28740518, rowP 2173885 8517815, rowP 20969014 532099, rowP 33553646 16614873, rowP 21282603 32938170, rowP 2336454 25317671, rowP 4785493 5043778, rowP 25001265 2153947, rowP 33032425 20929703, rowP 16980142 33553204, rowP 627207 21321685, rowP 8201851 2357157, rowP 28481610 4757143, rowP 31420337 24965865, rowP 12664064 33042422, rowP 1767 17020725, rowP 12193690 638248, rowP 31176487 8166992, rowP 28825567 28452497, rowP 8624014 31440103, rowP 502106 12703423, rowP 16493125 2405, rowP 32905048 12154662, rowP 25422248 31155616, rowP 5131115 28853776, rowP 2094647 8659509, rowP 20811624 492298, rowP 33551290 16452545, rowP 21438771 32893818, rowP 2419771 25457006, rowP 4672517 5160363, rowP 24859379 2075052, rowP 33071845 20772217, rowP 17142464 33550455, rowP 671937 21477746, rowP 8062718 2440810, rowP 28364751 4644450, rowP 31498888 24823789, rowP 12821645 33081461, rowP 4908 17183039, rowP 12037738 683355, rowP 31092497 8028062, rowP 28937978 28335366, rowP 8766279 31518310]⟩
def rowsW_row162 : TRow := ⟨127, [rowP 20999289 33014490, rowP 2125012 24949603, rowP 5180537 4653188, rowP 25592691 2502680, rowP 32810813 21716721, rowP 16031615 33537856, rowP 368350 20273513, rowP 9264064 1776298, rowP 29404635 5730802, rowP 30645878 26218359, rowP 11130037 32575454, rowP 66270 15287489, rowP 14013603 229182, rowP 32097206 9938146, rowP 27251538 29883075, rowP 6729060 30212599, rowP 1245553 10433523, rowP 19008125 148986, rowP 33431718 14751748, rowP 22928689 32386006, rowP 3218813 26658749, rowP 3801658 6141902, rowP 23804886 1542819, rowP 33289872 19744900, rowP 18060535 33505278, rowP 910467 22228937, rowP 7507997 2793061, rowP 27978671 4287124, rowP 31684242 24474978, rowP 13078620 33141670, rowP 8648 17315852, rowP 12036018 683862, rowP 31159489 8138628, rowP 28757160 28522679, rowP 8424572 31327416, rowP 593299 12355018, rowP 16984327 1278, rowP 33065373 12755910, rowP 24768102 31529189, rowP 4510953 28223341, rowP 2612593 7786196, rowP 21914277 805817, rowP 33527374 17729666, rowP 20070682 33227992, rowP 1684693 24104611, rowP 5887526 4014393, rowP 26388845 3026159, rowP 32504537 22618990, rowP 15081309 33468497, rowP 196326 19336335, rowP 10127789 1373966, rowP 30011380 6465481, rowP 30087533 26990463, rowP 10242271 32229383, rowP 177793 14341203, rowP 14957499 98978, rowP 32460756 10818898, rowP 26490620 30456571, rowP 5982532 29620493, rowP 1630736 9562015, rowP 19948519 302453, rowP 33519845 15700498, rowP 22032650 32710055, rowP 2679700 25873096]⟩
def rowsW_row163 : TRow := ⟨99, [rowP 20872307 33046979, rowP 1999113 24719674, rowP 5467853 4384746, rowP 26034393 2785088, rowP 32605682 22339107, rowP 15247067 33484508, rowP 201772 19371373, rowP 10215680 1336321, rowP 30149495 6645230, rowP 29866736 27271949, rowP 9794887 32032446, rowP 279111 13729673, rowP 15705616 34257, rowP 32752194 11651298, rowP 25647368 31017839, rowP 5132406 28855021, rowP 2222381 8432650, rowP 21316748 625819, rowP 33548127 17237106, rowP 20424788 33153118, rowP 1786950 24311599, rowP 5811800 4079395, rowP 26414461 3044100, rowP 32447274 22770900, rowP 14789669 33436286, rowP 136891 18916039, rowP 10641405 1162261, rowP 30422204 7015593, rowP 29574140 27626810, rowP 9379340 31835317, rowP 368848 13278579, rowP 16164969 11174, rowP 32886701 12091124, rowP 25253677 31255633, rowP 4805710 28531280, rowP 2456588 8036814, rowP 21757778 756324, rowP 33529219 17696650, rowP 19974528 33246950, rowP 1586054 23897860, rowP 6163988 3783587, rowP 26787286 3313432, rowP 32277089 23198189, rowP 14333764 33375544, rowP 84515 18459098, rowP 11071742 999936, rowP 30684658 7393292, rowP 29271927 27973517, rowP 8969354 31626871, rowP 470917 12830115, rowP 16624783 692, rowP 33009101 12534471, rowP 24853616 31482546, rowP 4488011 28198705, rowP 2701558 7647548, rowP 22195065 898869, rowP 33497721 18155504, rowP 19521865 33328405, rowP 1396574 23478771, rowP 6524152 3497544, rowP 27152589 3592883, rowP 32095256 23620652, rowP 13879696 33302328, rowP 44685 18000892]⟩
def rowsW_row164 : TRow := ⟨76, [rowP 20745076 33078475, rowP 1876821 24487806, rowP 5761381 4123111, rowP 26467056 3081159, rowP 32376401 22953006, rowP 14465880 33394457, rowP 84755 18461477, rowP 11192919 956640, rowP 30828271 7609729, rowP 29007743 28261517, rowP 8511270 31376843, rowP 636848 12198623, rowP 17408672 11887, rowP 33216266 13425709, rowP 23921525 31957262, rowP 3717465 27308972, rowP 3455567 6578751, rowP 23535748 1421526, rowP 33295689 19712349, rowP 17832017 33521240, rowP 757669 21762104, rowP 8145075 2391072, rowP 28713709 4987597, rowP 31055387 25586801, rowP 11594380 32733819, rowP 47533 15515197, rowP 14046813 223670, rowP 32215402 10209311, rowP 26809970 30224104, rowP 6084580 29705577, rowP 1686782 9445517, rowP 20331987 380918, rowP 33549077 16353369, rowP 21155632 32973031, rowP 2076371 24861777, rowP 5445214 4405445, rowP 26117957 2840734, rowP 32527443 22556949, rowP 14886423 33447545, rowP 132632 18882645, rowP 10795023 1102766, rowP 30592187 7257680, rowP 29293970 27948869, rowP 8882742 31581008, rowP 526329 12607842, rowP 16984925 1285, rowP 33126349 13011476, rowP 24302742 31771929, rowP 3987699 27635542, rowP 3202173 6918554, rowP 23145657 1255684, rowP 33364568 19294102, rowP 18254688 33489249, rowP 888716 22165218, rowP 7784390 2613739, rowP 28412056 4689806, rowP 31273388 25223277, rowP 11999150 32859661, rowP 20990 15938245, rowP 13629489 297932, rowP 32044548 9821389, rowP 27146480 29966353, rowP 6414605 29971581, rowP 1506376 9829090]⟩
def rowsW_row165 : TRow := ⟨58, [rowP 20617603 33108976, rowP 1758166 24254056, rowP 6060960 3868426, rowP 26890258 3390604, rowP 32123321 23557483, rowP 13689771 33267900, rowP 17648 17546545, rowP 12191965 638738, rowP 31437610 8619532, rowP 28074139 29181025, rowP 7288663 30613485, rowP 1136340 10707786, rowP 19105221 162302, rowP 33483875 15240175, rowP 22097683 32688457, rowP 2506318 25598579, rowP 4923391 4904481, rowP 25621316 2520397, rowP 32679956 22123039, rowP 15213546 33481404, rowP 158612 19078734, rowP 10732725 1126685, rowP 30628592 7310730, rowP 29163002 28093896, rowP 8596174 31424588, rowP 646068 12166246, rowP 17573259 18895, rowP 33272800 13716062, rowP 23533012 32134109, rowP 3374501 26868906, rowP 3885524 6040397, rowP 24277987 1770104, rowP 33102834 20643631, rowP 16750472 33554410, rowP 439354 20591565, rowP 9324325 1746267, rowP 29703071 6081551, rowP 30147689 26911583, rowP 9972495 32112493, rowP 291474 13663489, rowP 16034602 16443, rowP 32922981 12217696, rowP 24911519 31450595, rowP 4355414 28054352, rowP 2956089 7266620, rowP 22871570 1146034, rowP 33388397 19131703, rowP 18287624 33486304, rowP 857513 22072313, rowP 7978611 2492274, rowP 28668830 4942332, rowP 31019918 25644030, rowP 11406050 32671414, rowP 75541 15186921, rowP 14502190 154964, rowP 32437361 10757680, rowP 26221609 30643664, rowP 5440806 29144947, rowP 2142902 8572836, rowP 21413893 653438, rowP 33534245 17599971, rowP 19812071 33277659, rowP 1409572 23508525, rowP 6706902 3358432]⟩
def rowsW_row166 : TRow := ⟨45, [rowP 20489895 33138480, rowP 1643179 24018480, rowP 6366425 3620832, rowP 27303583 3713121, rowP 31846827 24151616, rowP 12920445 33105115, rowP 651 16629313, rowP 13208916 383857, rowP 31974501 9669649, rowP 27071619 30024866, rowP 6136088 29748005, rowP 1773200 9270253, rowP 20777778 483951, rowP 33551824 17073009, rowP 20200858 33201394, rowP 1517863 23750532, rowP 6599999 3439328, rowP 27532276 3900739, rowP 31714469 24416157, rowP 12633173 33034580, rowP 5867 16333554, rowP 13498496 323493, rowP 32097450 9938692, rowP 26836454 30204304, rowP 5909058 29558379, rowP 1907884 9006889, rowP 21064417 557016, rowP 33544001 17368710, rowP 19910756 33259203, rowP 1397291 23480415, rowP 6836737 3261970, rowP 27757625 4092359, rowP 31577468 24678323, rowP 12347189 32958990, rowP 16296 16037933, rowP 13789096 268245, rowP 32215636 10209861, rowP 26598162 30379568, rowP 5685407 29364779, rowP 2047192 8745941, rowP 21349724 635123, rowP 33530967 17664228, rowP 19619681 33311887, rowP 1281499 23208215, rowP 7076565 3088813, rowP 27979561 4287923, rowP 31435866 24938033, rowP 12062582 32878371, rowP 31935 15742542, rowP 14080625 218128, rowP 32329023 10483071, rowP 26356817 30550604, rowP 5465204 29167267, rowP 2191078 8487489, rowP 21633609 718248, rowP 33512724 17959470, rowP 19327722 33359432, rowP 1170525 22934016, rowP 7319408 2919912, rowP 28198014 4487369, rowP 31289707 25195206, rowP 11779440 32792746, rowP 52780 15447472, rowP 14372992 173159]⟩
def rowsW_row167 : TRow := ⟨35, [rowP 20361960 33166986, rowP 1531886 23781137, rowP 6677609 3380465, rowP 27706631 4048395, rowP 31547342 24734497, rowP 12159591 32906460, rowP 33817 15712523, rowP 14239801 192991, rowP 32436289 10754890, rowP 26006298 30787890, rowP 5062052 28786791, rowP 2541834 7898652, rowP 22409104 973519, rowP 33419299 18902308, rowP 18257070 33489038, rowP 767525 21793668, rowP 8455861 2209098, rowP 29230901 5535298, rowP 30420464 26541269, rowP 10153767 32191654, rowP 303536 13600289, rowP 16360886 5166, rowP 33072983 12786860, rowP 24157295 31844047, rowP 3635214 27206154, rowP 3781100 6167034, rowP 24365524 1814176, rowP 33016080 20993168, rowP 16128341 33541879, rowP 261064 19725389, rowP 10368162 1272409, rowP 30554554 7203297, rowP 29073807 28190752, rowP 8254639 31228536, rowP 838630 11539233, rowP 18488678 87522, rowP 33447169 14883110, rowP 22189406 32657492, rowP 2420080 25457517, rowP 5229720 4606335, rowP 26199703 2895872, rowP 32351269 23016113, rowP 14010065 33324658, rowP 20662 17609618, rowP 12383706 585488, rowP 31656269 9025523, rowP 27529064 29656375, rowP 6492802 30032622, rowP 1630478 9562554, rowP 20588900 438732, rowP 33552818 17009872, rowP 20134332 33215121, rowP 1436226 23569050, rowP 6864359 3241697, rowP 27882096 4201182, rowP 31435575 24938556, rowP 11936364 32840874, rowP 50191 15480438, rowP 14470026 159398, rowP 32518297 10972620, rowP 25811119 30914527, rowP 4896636 28623177, rowP 2666326 7702097, rowP 22627719 1053139]⟩
def rowsW_row168 : TRow := ⟨27, [rowP 20233807 33194491, rowP 1424315 23542083, rowP 6994341 3147456, rowP 28099005 4396099, rowP 31225323 25305238, rowP 11408882 32672371, rowP 117044 14798916, rowP 15280595 66886, rowP 32820692 11869892, rowP 24884677 31465444, rowP 4074482 27736939, rowP 3435493 6605027, rowP 23982388 1625962, rowP 33087886 20706211, rowP 16292983 33547442, rowP 267013 19758524, rowP 10458289 1235461, rowP 30683655 7391805, rowP 28826399 28451638, rowP 7835737 30973164, rowP 1043625 10952345, rowP 19235544 181084, rowP 33523779 15763520, rowP 21219440 32955646, rowP 1861105 24457360, rowP 6188691 3763449, rowP 27330241 3734646, rowP 31714197 24416689, rowP 12379090 32967690, rowP 27952 15809154, rowP 14273675 187844, rowP 32494876 10909496, rowP 25757341 30948747, rowP 4759887 28484426, rowP 2845255 7429732, rowP 23053770 1218301, rowP 33295480 19713526, rowP 17307141 33546060, rowP 477311 20750639, rowP 9530786 1645651, rowP 30091172 6568712, rowP 29509765 27702286, rowP 8709806 31487480, rowP 720427 11913625, rowP 18228299 62870, rowP 33431935 14753529, rowP 22188840 32657685, rowP 2352399 25344574, rowP 5421732 4426994, rowP 26522916 3120851, rowP 32148491 23500225, rowP 13365370 33203849, rowP 62 16822930, rowP 13275903 369419, rowP 32111626 9970540, rowP 26597192 30380268, rowP 5489204 29189136, rowP 2305925 8288592, rowP 22102218 867491, rowP 33442715 18710112, rowP 18319363 33483405, rowP 747169 21728236, rowP 8629762 2111133, rowP 29450039 5782921]⟩
def rowsW_row169 : TRow := ⟨21, [rowP 20105443 33220995, rowP 1320493 23301378, rowP 7316446 2921935, rowP 28480324 4755892, rowP 30881260 25862968, rowP 10669966 32403363, rowP 250085 13891225, rowP 16327233 6035, rowP 33125813 13009145, rowP 23713597 32053393, rowP 3180667 26606195, rowP 4446327 5400742, rowP 25481414 2434555, rowP 32561544 22463158, rowP 14335539 33375806, rowP 24138 17676858, rowP 12572014 535564, rowP 31861856 9433606, rowP 26967333 30105249, rowP 5735562 29408797, rowP 2206259 8460834, rowP 22037760 846062, rowP 33435323 18772822, rowP 18125869 33500137, rowP 654194 21416523, rowP 9031662 1894965, rowP 29827144 6233291, rowP 29700402 27476104, rowP 8854634 31565984, rowP 710700 11945854, rowP 18325316 71577, rowP 33457949 14980520, rowP 21847290 32770005, rowP 2108063 24919141, rowP 5887072 4014781, rowP 27125642 3571722, rowP 31773156 24300296, rowP 12378514 32967534, rowP 36065 15677735, rowP 14533771 150672, rowP 32628267 11280021, rowP 25309654 31222716, rowP 4311457 28005744, rowP 3298917 6786698, rowP 23895383 1584893, rowP 33079687 20740093, rowP 16127146 33541833, rowP 216825 19465794, rowP 10856856 1079307, rowP 30988670 7860403, rowP 28336049 28937328, rowP 7151794 30518622, rowP 1399441 10069084, rowP 20301418 374320, rowP 33553237 16977406, rowP 19908994 33259537, rowP 1243745 23116479, rowP 7482444 2810032, rowP 28622933 4896393, rowP 30771842 26030615, rowP 10483945 32329377, rowP 285698 13694224, rowP 16527383 1860, rowP 33169610 13204490]⟩
def rowsW_row170 : TRow := ⟨16, [rowP 19976876 33246494, rowP 1220444 23059080, rowP 7643747 2704023, rowP 28850216 5127424, rowP 30515679 26406837, rowP 9944467 32100026, rowP 432542 12992162, rowP 17375628 10675, rowP 33350141 14167020, rowP 22500202 32548151, rowP 2387204 25402907, rowP 5565458 4296371, rowP 26890735 3390965, rowP 31846565 24152153, rowP 12411587 32976483, rowP 42688 15581153, rowP 14759806 121735, rowP 32742244 11620391, rowP 24884154 31465733, rowP 3904410 27536670, rowP 3760213 6192669, rowP 24684956 1980506, rowP 32810461 21717864, rowP 14985024 33458433, rowP 60376 18199271, rowP 12193115 638411, rowP 31745545 9199348, rowP 27070674 30025600, rowP 5735112 29408404, rowP 2271975 8346736, rowP 22286597 930396, rowP 33383895 19163254, rowP 17602108 33534140, rowP 485174 20782758, rowP 9738063 1548122, rowP 30384318 6962852, rowP 29006515 28262824, rowP 7834725 30972526, rowP 1136989 10706113, rowP 19754066 266209, rowP 33552900 16550537, rowP 20199102 33201760, rowP 1306738 23268696, rowP 7454437 2828711, rowP 28691712 4965368, rowP 30644532 26220336, rowP 10152119 32190945, rowP 382894 13213343, rowP 17149039 4120, rowP 33313361 13943339, rowP 22712762 32469388, rowP 2505061 25596545, rowP 5397852 4448993, rowP 26708948 3255542, rowP 31944833 23947876, rowP 12630855 33033989, rowP 28055 15807364, rowP 14534956 150513, rowP 32671112 11405157, rowP 25081872 31354858, rowP 4050957 27709614, rowP 3618392 6369509, rowP 24484314 1875014, rowP 32875751 21500786]⟩
def rowsW_row171 : TRow := ⟨13, [rowP 19848113 33270989, rowP 1124192 22815249, rowP 7976066 2493842, rowP 29208318 5510332, rowP 30129137 26936013, rowP 9233979 31763027, rowP 663869 12104417, rowP 18421686 80788, rowP 33492569 15337793, rowP 21251894 32946700, rowP 1699950 24135955, rowP 6783059 3301615, rowP 28195824 4485334, rowP 30951491 25753009, rowP 10547519 32354952, rowP 322375 13504112, rowP 16983131 1263, rowP 33307437 13908986, rowP 22622676 32503168, rowP 2386897 25402394, rowP 5663754 4208765, rowP 27099123 3550984, rowP 31669316 24503813, rowP 11907001 32831996, rowP 102229 14927945, rowP 15543058 45454, rowP 33000402 12501331, rowP 23950350 31943663, rowP 3179966 26605226, rowP 4626407 5208602, rowP 25926302 2714172, rowP 32277318 23197637, rowP 13302399 33190644, rowP 5054 16365415, rowP 14112086 213035, rowP 32573728 11125209, rowP 25225125 31272312, rowP 4073310 27735581, rowP 3678667 6293753, rowP 24686010 1981069, rowP 32771012 21844112, rowP 14723423 33428249, rowP 31567 17805922, rowP 12700769 502771, rowP 32030560 9790768, rowP 26437600 30494065, rowP 5060340 28785121, rowP 2827523 7456215, rowP 23387394 1357082, rowP 33146759 20453221, rowP 16159592 33543059, rowP 181572 19238843, rowP 11319513 912523, rowP 31374905 8507849, rowP 27578833 29614662, rowP 6133777 29746109, rowP 2079253 8687416, rowP 22040031 846812, rowP 33401787 19035221, rowP 17600316 33534228, rowP 453964 20653610, rowP 9978506 1439271, rowP 30611599 7285913, rowP 28640409 28640588]⟩
def rowsW_row172 : TRow := ⟨9, [rowP 19719163 33294477, rowP 1031763 22569943, rowP 8313219 2291507, rowP 29554281 5904241, rowP 29722225 27449690, rowP 8540062 31393107, rowP 943375 11230644, rowP 19461323 216100, rowP 33552393 16515680, rowP 19976289 33246608, rowP 1123977 22814691, rowP 8088434 2425210, rowP 29383233 5706384, rowP 29887022 27246597, rowP 8768906 31519737, rowP 858835 11478147, rowP 19202830 176271, rowP 33546277 16254208, rowP 20232637 33194738, rowP 1219996 23057971, rowP 7865760 2562401, rowP 29209121 5511218, rowP 30048633 27040960, rowP 8999696 31642785, rowP 778163 11726938, rowP 18943747 140476, rowP 33536087 15992863, rowP 20488146 33138877, rowP 1319795 23299725, rowP 7645252 2703047, rowP 29031988 5318789, rowP 30207020 26832828, rowP 9232376 31762221, rowP 701380 11976957, rowP 18684138 108724, rowP 33521823 15731709, rowP 20742752 33079040, rowP 1423351 23539894, rowP 7426963 2847113, rowP 28851876 5129145, rowP 30362142 26622252, rowP 9466891 31878014, rowP 628503 12228142, rowP 18424066 81023, rowP 33503491 15470809, rowP 20996395 33015242, rowP 1530638 23778420, rowP 7210947 2994564, rowP 28668830 4942332, rowP 30513963 26409284, rowP 9703181 31990138, rowP 559551 12480433, rowP 18163593 57379, rowP 33481093 15210226, rowP 21249013 32947497, rowP 1641631 24015244, rowP 6997255 3145365, rowP 28482894 4758395, rowP 30662445 26193975, rowP 9941191 32098565, rowP 494540 12733768, rowP 17902784 37799, rowP 33454636 14950024, rowP 21500544 32875823]⟩
def rowsW_row173 : TRow := ⟨8, [rowP 19590034 33316956, rowP 943177 22323223, rowP 8655022 2097129, rowP 29887768 6308768, rowP 29295562 27947085, rowP 7864240 30991077, rowP 1270223 10373454, rowP 20490478 416083, rowP 33529317 17694859, rowP 18681168 33446047, rowP 663536 21448865, rowP 9470119 1674854, rowP 30440723 7041531, rowP 28665878 28615065, rowP 7100144 30482297, rowP 1643695 9534872, rowP 21379805 643674, rowP 33454049 18609756, rowP 17766603 33525233, rowP 432137 20560521, rowP 10307094 1297794, rowP 30952771 7803442, rowP 28000600 29247605, rowP 6365019 29932486, rowP 2062475 8717973, rowP 22255353 919568, rowP 33328852 19519166, rowP 16849075 33554278, rowP 249674 19660850, rowP 11163439 967077, rowP 31422379 8592219, rowP 27301721 29842810, rowP 5661067 29343290, rowP 2525309 7925202, rowP 23114499 1242937, rowP 33154102 20420367, rowP 15931332 33533094, rowP 116692 18752546, rowP 12036591 683693, rowP 31848141 9405501, rowP 26571333 30398898, rowP 4990395 28716472, rowP 3030811 7158934, rowP 23954673 1612814, rowP 32930322 21310660, rowP 15016122 33461745, rowP 33589 17838328, rowP 12923936 448492, rowP 32228783 10240852, rowP 25811623 30914205, rowP 4355012 28053910, rowP 3577469 6421461, rowP 24773358 2028091, rowP 32658181 22187382, rowP 14106184 33340445, rowP 615 16920933, rowP 13822817 262177, rowP 32563165 11095773, rowP 25024865 31387187, rowP 3756819 27357587, rowP 4163644 5714991, rowP 25568104 2487525, rowP 32338495 23047906, rowP 13204243 33169556]⟩
def rowsW_row174 : TRow := ⟨6, [rowP 19460732 33338427, rowP 858457 22075149, rowP 9001285 1910814, rowP 30208453 6723518, rowP 28849801 28427437, rowP 7208000 30557821, rowP 1643437 9535412, rowP 21505133 679956, rowP 33423456 18869504, rowP 17374433 33543799, rowP 322025 20048560, rowP 10915980 1057136, rowP 31357396 8477015, rowP 27302652 29842060, rowP 5564124 29256861, rowP 2664709 7704612, rowP 23475714 1395242, rowP 33032573 20929124, rowP 15278808 33487385, rowP 42518 17970893, rowP 12922190 448904, rowP 32278690 10360109, rowP 25591165 31052694, rowP 4095324 27761050, rowP 3906327 6015468, rowP 25341708 2350696, rowP 32387886 22923918, rowP 13206579 33170066, rowP 24298 15874588, rowP 14988591 95615, rowP 32957952 12343396, rowP 23742060 32040437, rowP 2824534 26093742, rowP 5348906 4494353, rowP 27073979 3531400, rowP 31499461 24822740, rowP 11190101 32596796, rowP 267651 13792377, rowP 17082918 2785, rowP 33384574 14395911, rowP 21784209 32789866, rowP 1771595 24280970, rowP 6969921 3165017, rowP 28645481 4918917, rowP 30381170 26595943, rowP 9260857 31776526, rowP 768777 11756770, rowP 19172472 171863, rowP 33551897 16485606, rowP 19748182 33289282, rowP 952946 22351037, rowP 8744063 2048215, rowP 30031678 6491585, rowP 29050472 28215841, rowP 7448970 30722064, rowP 1519852 9799550, rowP 21224628 600210, rowP 33457307 18579855, rowP 17665767 33530885, rowP 381371 20334077, rowP 10643631 1161386, rowP 31210925 8224847, rowP 27528146 29657141, rowP 5782730 29449874]⟩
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
def rowsBlock10 : List TRow := [rowsW_row160, rowsW_row161, rowsW_row162, rowsW_row163, rowsW_row164, rowsW_row165, rowsW_row166, rowsW_row167, rowsW_row168, rowsW_row169, rowsW_row170, rowsW_row171, rowsW_row172, rowsW_row173, rowsW_row174]
def rowsTail10 : List TRow := rowsBlock10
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
theorem rowsTailOK10 : rowsOK 64 tableRot.1 tableRot.2 tableSeed10.1 tableSeed10.2 rowsTail10 = true := rowsBlockOK10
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
-- cell [1001/2048, 1/2] (0.4888, 0.5000), G = 54
def cw0 : Cell := ⟨⟨9016206453995732992, 9223372036854775808⟩, [-53184372494995292160, -50865752172617793536, -48289926181848875008, -45483434561488551936, -42475986039981735936, -39299692875768397824, -35988247885311377408, -32576085200949215232, -29097564692177485824, -25586215443554631680, -22074066916048109568, -18591088298149543936, -15164747980987170816, -11819696882310971392, -8577572138769186816, -5456911906947203072, -2473167861135179776, 361200548027826176, 3036567054402453504, 5545931550365843456, 7884680745525968896, 10050330424651022336, 12042261101995360256, 13861456621464453120, 15510253050476363776, 16992103183861940224, 18311360188411543552, 19473082415630516224, 20482860196294557696, 21297093163925635072, 21970235427271999488, 22510721387416518656, 22925011731440730112, 23219525639585398784, 23400580915389267968, 23474346758299975680, 23446807460846764032, 23323735433871884288, 23110672104838660096, 22812915384554881024, 22435512548601102336, 21983257525622931456, 21460691721614524416, 20872107635235618816, 20221554632894185472, 19512846353531142144, 18749569302030974976, 17935092267587993600, 17072576270084079616, 16164984794538573824, 15215094122011426816, 14225503606024437760, 13198645777527734272, 12136796189635903488, 11042082936568414208, 9916495800180932608, 8761894992894492672, 7580019478146056192, 6372494859342708736, 5140840836029743104, 3886478231944036352, 2610735604216889344, 1314855446342795264, 0], 54⟩
-- cell [1/2, 2195/4096] (0.5000, 0.5359), G = 175
def cw1 : Cell := ⟨⟨9223372036854775808, 9885401182078238720⟩, [-56608990484774256640, -54372363524045275136, -51879933377683390464, -49156410806870474752, -46229576427500470272, -43129593075794444288, -39888260626498191360, -36538249668037967872, -33112349496052809728, -29642762397641867264, -26160470713584058368, -22694696387459678208, -19272465387161124864, -15918282210558345216, -12653913231061942272, -9498272298059169792, -6467397997488504832, -3574509347765485568, -830125369660014592, 1757766254665400320, 4183505560709103616, 6443534555822424064, 8536160498720178176, 10461317476159324160, 12220333643572183040, 13815709686147579904, 15250912422242811904, 16530186057850814464, 17658382427163197440, 18640810617165840384, 19461516798192517120, 20118269907718635520, 20647426718001266688, 21055037502842208256, 21347110683071741952, 21529560435768950784, 21608165180473081856, 21588535484205760512, 21476090032065347584, 21276038429916790784, 20993369731819896832, 20632845710801240064, 20198998013189816320, 19696128450902360064, 19128311791210201088, 18499400498674663424, 17813030968925093888, 17072630868959297536, 16281427264158040064, 15442455269002444800, 14558567007150669824, 13632440708161863680, 12666589803259625472, 11663371912162050048, 10624997637687869440, 9553539105327939584, 8450938201920503808, 7319014481321787392, 6159472716220989440, 4973910084261249024, 3763822983789936640, 2530613480239661056, 1275595388504506368, 0], 175⟩
-- cell [2195/4096, 2353/4096] (0.5359, 0.5745), G = 166
def cw2 : Cell := ⟨⟨9885401182078238720, 10596969923202777088⟩, [-50990087821214089216, -48985378246610649088, -46771733483920293888, -44368763605548531712, -41798279482515128320, -39083828956711878656, -36250195117706575872, -33322878049402748928, -30327581148305162240, -27289721501314449408, -24233981084565504000, -21183912025424658432, -18161605214288740352, -15187427511642357760, -12279828976921214976, -9455218189099073536, -6727900994728886272, -4110075986433802240, -1611878690776416256, 758534221600915456, 2994869488684367872, 5092559000764940288, 7048606471016153088, 8861425856753434624, 10530677325213728768, 12057105494326640640, 13442383647186354176, 14688966664618246144, 15799954572518096896, 16778967874207219712, 17630035236703174656, 18324006945721155584, 18884157533088382976, 19330454594057666560, 19667734310203424768, 19900846688602947584, 20034610509327106048, 20073776367965044736, 20022996882871549952, 19886803177726541824, 19669586806181986304, 19375586350862434304, 19008877999152955392, 18573369469573267456, 18072796732514631680, 17510723035953364992, 16890539809299234816, 16215469076073414656, 15488567058362269696, 14712728702905483264, 13890692900287676416, 13025048205455261696, 12118238899800637440, 11172571262910201856, 10190219946058842112, 9173234360048943104, 8123545007551414272, 7042969704837677056, 5933219650346156032, 4795905307874164736, 3632542080918618112, 2444555761806737408, 1233287745164541952, 0], 166⟩
-- cell [2353/4096, 1261/2048] (0.5745, 0.6157), G = 157
def cw3 : Cell := ⟨⟨10596969923202777088, 11358078260228390912⟩, [-45815711518698766336, -44021185413156700160, -42055877594877788160, -39935419722228563968, -37677019476257669120, -35299146376753971200, -32821192913071374336, -30263123539018121216, -27645124060099117056, -24987263209843982336, -22309176871242170368, -19629783593085042688, -16967037946416857088, -14337726035477397504, -11757305280818315264, -9239788564911226880, -6797671074561523712, -4441896755010732032, -2181860237390118912, -25439412339867648, 2020946528670056448, 3952258820483317760, 5764745674675453952, 7455838345524936704, 9024040916572176384, 10468817452002181120, 11790479566256996352, 12990076879297839104, 14069292269831192576, 15030343332524982272, 15875890998532898816, 16608955896467292160, 17188025833773596672, 17660873052493185024, 18032041203877281792, 18305369820866019328, 18484748723271237632, 18574079965713661952, 18577245722197884928, 18498081534597136384, 18340354358888103936, 18107744862695587840, 17803833456740794368, 17432089577866133504, 16995863779880206336, 16498382228648099840, 15942743237947555840, 15331915521718222848, 14668737875513704448, 13955920034812395520, 13196044490033332224, 12391569067450826752, 11544830111754747904, 10658046129760894976, 9733321775920447488, 8772652078915911680, 7777926824998207488, 6750935027979124736, 5693369428142456832, 4606830973053566976, 3492833242324664320, 2352806786272067584, 1188103354993082368, 0], 157⟩
-- cell [1261/2048, 2703/4096] (0.6157, 0.6599), G = 150
def cw4 : Cell := ⟨⟨11358078260228390912, 12173229792782450688⟩, [-41121215630938210304, -39516210223104655360, -37771266725096980480, -35898914469328191488, -33912813184438239232, -31827538777744605184, -29658353125911691264, -27420965279033720832, -25131291531429281792, -22805221487346188288, -20458396594374443008, -18106006695883833344, -15762609043659554816, -13441972996319215616, -11156952389282430976, -8919386370833645568, -6740028415928172544, -4628502298877755392, -2593283055132082176, -641700402575704064, 1220038278346964992, 2986808502284976128, 4654515912937832448, 6220033246105698304, 7681129889083162624, 9036396646371426304, 10285168018222743552, 11427443971602776064, 12463812851406995456, 13395376758012772352, 14223680416208912384, 14950644287627329536, 15566004032817332224, 16054525709778944000, 16449197087969509376, 16752936915348488192, 16968772572547121152, 17099803817448308736, 17149171135416369152, 17120028380896428032, 17015519373264158720, 16838758100016037888, 16592812180999503872, 16280689255745847296, 15905325970226151424, 15469579257573801984, 14976219628187942912, 14427926206944903168, 13827283278102528000, 13176778121216524288, 12478799943461502976, 11735639734793273344, 10949490892186058752, 10122450477571375104, 9256520990969561088, 8353612555715870720, 7415545426580865024, 6444052744060796928, 5440783469256900608, 4407305443613868032, 3345108526509850624, 2255607771321860096, 1140146607248900096, 0], 150⟩
-- cell [2703/4096, 2897/4096] (0.6599, 0.7073), G = 145
def cw5 : Cell := ⟨⟨12173229792782450688, 13046928120492326912⟩, [-36857078985058680832, -35423175316901724160, -33874348602414858240, -32220692413421715456, -30473112186268942336, -28643178275362832384, -26742968693415739392, -24784905927591460864, -22781592275916947456, -20745648007654932480, -18689556332887932928, -16625518698822631424, -14565323348881965056, -12520229425220943872, -10500868206145568768, -8517162384848060416, -6578263648288899072, -4692508231410384896, -2867389621689384960, -1109547184108339200, 575230828495241216, 2181991621334138880, 3706591416278843392, 5145660112632807424, 6496558903402168320, 7757332608663420928, 8926658354078547968, 10003792060211003392, 10988514028795461632, 11881074725579915264, 12682141674030235648, 13392748196515545088, 14014244574250139648, 14523470869255159808, 14931854586720288768, 15256571087721332736, 15499873089874821120, 15664126666410557440, 15751782067717799936, 15765347756709773312, 15707367497202139136, 15580400309533409280, 15387003091770408960, 15129715696574922752, 14811048251555315712, 14433470513567236096, 13999403053681213440, 13511210078553767936, 12971193704818671616, 12381589515273240576, 11744563238411436032, 11062208405927100416, 10336544855793074176, 9569517961122676736, 8762998477117456384, 7918782909867098112, 7038594321433493504, 6124083495567360000, 5176830397538893824, 4198345869823574016, 3190073512962293760, 2153391707683553280, 1089615740441460736, 0], 145⟩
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
def grp1 : List Cell := [cw3, cw4, cw5]
set_option maxRecDepth 100000 in
theorem grp1_mid : groupMid grp1 rowsW = true := by decide +kernel

theorem grp1_ok : groupT grp1 rowsW = true := by
  rw [← groupMid_eq]
  exact grp1_mid
theorem grp1_sound : ∀ cl ∈ grp1, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ →
    WDG234LC.LemmaCcos m a ξ :=
  groupT_sound z0c z0s base_cos base_sin rowsW rows_ok grp1 grp1_ok (by
    intro cl hcl
    simp only [grp1, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;> (simp only [cw3, cw4, cw5, vz, D]; norm_num))
def allW : List Cell := grp0 ++ grp1
set_option maxRecDepth 100000 in
theorem cover_ok : coverOK 9016206453995732992 13046928120492326912 allW = true := by decide +kernel
theorem allW_sound : ∀ cl ∈ allW, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ →
    WDG234LC.LemmaCcos m a ξ := by
  intro cl hcl
  simp only [allW, List.mem_append] at hcl
  rcases hcl with h0 | h1
  · exact grp0_sound cl h0
  · exact grp1_sound cl h1

/-- *** LEMMA C on the a-range [1001/2048, 2897/4096], every m ≥ 30, ξ ≥ 157/50 (quadrature certificate, kernel-checked) -/
theorem winPart_proof : WinPart (1001 / 2048 : ℝ) (2897 / 4096 : ℝ) := by
  intro m hm a ha1 ha2 ξ hξ
  have h1 : vz 9016206453995732992 ≤ a := by simp only [vz, D]; norm_num; linarith
  have h2 : a ≤ vz 13046928120492326912 := by simp only [vz, D]; norm_num; linarith
  obtain ⟨cl, hcl, hmem⟩ := coverOK_sound allW 9016206453995732992 13046928120492326912 cover_ok a h1 h2
  exact allW_sound cl hcl m hm a hmem ξ (by linarith)

end WDJ234

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H1_R1_H3_R1.H2 :=
  fun m hm a h1 h2 ξ hξ => WDJ234.winPart_proof m hm a h1 h2 ξ hξ

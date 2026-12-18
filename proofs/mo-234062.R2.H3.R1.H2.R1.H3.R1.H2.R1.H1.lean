import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H2_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1 — the Huber lemma on a ∈ [2129 / 3000, 1509 / 2000] (R1 data, wDB run 15), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
Quadrature route (wDG runs 12-14; R1 data by wDB run 15 in the same checker format): per a-subcell, kernel-checked one-sided enclosures
of G1'' = (1 - b t) g'' - 2 b g' and F2 = 2 G2'' on 64 t-pieces, block configurations for t_z, scaled last pieces, xi-steps at the centres
(13 + 2g)/4 and an Abel / total-variation tail; soundness: interval arithmetic (wDJ, verbatim), trig rotations, Taylor xi-step, the
two-IBP Huber identity, IVT for t_z, concavity in z. Kit = S2.lean of wDJ (credit wDJ) + wDG soundness parts 1-4. -/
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

lemma s3L_nonneg : ∀ (i : ℕ) (ls : List ℤ), 0 ≤ s3L i ls
  | _, [] => le_refl 0
  | i, l :: ls => by
    simp only [s3L]
    have h1 : (0 : ℤ) ≤ ((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3 := by
      have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      nlinarith [sq_nonneg (i : ℤ)]
    exact add_nonneg (mul_nonneg (abs_nonneg l) h1) (s3L_nonneg (i + 1) ls)

/-- Lemma C on the `a`-range `[lo, hi]` (piece of the window), `ξ ≥ 157/50` -/
def WinPart (lo hi : ℝ) : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, lo ≤ a → a ≤ hi → ∀ ξ : ℝ, 157 / 50 ≤ ξ → WDG234LC.LemmaCcos m a ξ

end WDJ234

/-! ===== wDG run 12: Huber band quadrature route (namespace WDG234HQ) on top of wDJ's compiled S2.lean (verbatim above, credit wDJ) ===== -/

namespace WDG234HQ
open WDJ234

/-! ## Huber band, QUADRATURE route (wDG run 12, manager decision 18:20): new kernel functions on top of wDJ's `Iz` kit

For an `a`-subcell `A` (with the fixed `ε`- and `β`-boxes): `lo1_i ≤ G₁''` and `lo2_i ≤ F₂ = 2G₂''` on the `N = 64` `t`-pieces
(`G₁ = (1 − βt) g`, `G₂ = (1 − βt) g²/2`), checked by `G1iv` / wDJ's `F2iv`; `z`-enclosures of `g` per piece by `gIv`.
For a split boundary `k` and `z` at an end of the `z`-hull of the pieces `k−1, k`:
`Φ = z Σ_{i<k} lo1_i w_i + ½ Σ_{i≥k} lo2_i w_i`, `w_i = ∫_{piece i} (1 − cos ξt) ≥ 0`; for `t_z` in piece `j` the Huber
integral `I = ∫₀¹ F''(1 − cos ξt)` is `≥ min(Φ_j, Φ_{j+1})` (`Φ` affine in `z`, so the two `z`-ends suffice).
Last pieces `j ≥ N − KS` (scaled form, `0 ≤ g ≤ z` on `[t_z, 1]`): `I/z ≥ Σ_{i<j} lo1_i w_i + min(lo1_j, −M_j) w_j − M_j Σ_{i>j} w_i`,
`M_j ≥ sup_{[j/N,1]} |(1 − βt) g''|`.
Checks: second-order `ξ`-steps at the centres `x = (13 + 2g)/4` (half-width `1/4`) and the total-variation tail beyond. -/

/-- `g`, `g'`, `g''` and `1 − B T` on a box (the straight-line program of `F2iv`) -/
def profIv (T A E B : Iz) : Option (Iz × Iz × Iz × Iz) := do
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
  pure (g, g1, g2, bt)

/-- enclosure of `G₁'' = (1 − βt) g'' − 2β g'` -/
def G1iv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (_, g1, g2, bt) => some ((bt.mul g2).sub ((Iz.c 2).mul (B.mul g1)))
  | none => none

/-- enclosure of `g` -/
def gIv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (g, _, _, _) => some g
  | none => none

/-- enclosure of `(1 − βt) g''` -/
def MIv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (_, _, g2, bt) => some (bt.mul g2)
  | none => none

/-- `lo_i ≤ (G₁''-enclosure on piece i).lo` for every piece -/
def los1OK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match G1iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && los1OK N A E B (i + 1) ls

/-- `z`-enclosures `0 ≤ zlo_i ≤ g ≤ zhi_i` on the pieces `i, i+1, …` -/
def zsOK (N : ℕ) (A E B : Iz) : ℕ → List (ℤ × ℤ) → Bool
  | i, [] => i == N
  | i, (zl, zh) :: zs =>
    (match gIv (tpiece N i) A E B with
     | some J => decide (0 ≤ zl) && decide (zl ≤ J.lo) && decide (J.hi ≤ zh)
     | none => false) && zsOK N A E B (i + 1) zs

/-- `M ≥ sup_{[j/N, 1]} |(1 − βt) g''|` -/
def MOK (N : ℕ) (A E B : Iz) (j : ℕ) (M : ℤ) : Bool :=
  match MIv ⟨(j : ℤ) * (D / N), D⟩ A E B with
  | some J => decide (J.absUp ≤ M)
  | none => false

/-- per-piece weights at `x`: `W_i ∋ ∫(1 − cos xt)`, `U_i ∋ ∫ t sin xt` over `[i/N, (i+1)/N]` from the trig row
`(C_{i+1}, S_{i+1}) ∋ (cos, sin)(x (i+1)/N)` (`(C_0, S_0) = (1, 0)`); `ix ∋ 1/x`, `ix2 ∋ 1/x²` -/
def wuRow (N : ℕ) (ix ix2 : Iz) : ℕ → Iz × Iz → List (Iz × Iz) → List (Iz × Iz)
  | _, _, [] => []
  | i, (C0, S0), (C1, S1) :: rs =>
    ((Iz.pt (D / N)).sub ((S1.sub S0).mul ix),
     ((((Iz.pt (((i : ℤ) + 1) * (D / N))).mul C1).sub ((Iz.pt ((i : ℤ) * (D / N))).mul C0)).neg.mul ix).add
       ((S1.sub S0).mul ix2)) :: wuRow N ix ix2 (i + 1) (C1, S1) rs

/-- prefix sums, element `k` = `(Σ_{m<k} l_m W_m, Σ_{m<k} l_m U_m, Σ_{m<k} |l_m| ((m+1)³ − m³))` (scale `D²`; exact) -/
def prefWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ → List (Iz × Iz × ℤ)
  | l :: ls, (W, U) :: ws, i, (P, Q, L) =>
    (P, Q, L) :: prefWU ls ws (i + 1) ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _, acc => [acc]

/-- suffix sums, element `k − i` = `(Σ_{m≥k} l_m W_m, Σ_{m≥k} l_m U_m, Σ_{m≥k} |l_m| ((m+1)³ − m³))` -/
def sufWU : List ℤ → List (Iz × Iz) → ℕ → List (Iz × Iz × ℤ)
  | l :: ls, (W, U) :: ws, i =>
    match sufWU ls ws (i + 1) with
    | (P, Q, L) :: rest =>
      ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L) :: (P, Q, L) :: rest
    | [] => []
  | _, _, _ => [(Iz.pt 0, Iz.pt 0, 0)]

/-- the `ξ`-step check of one configuration at the centre `x`: `Φ = (z/D)·P + ½·S` (values at scale `2D³`);
`Φ(x) − |Φ'(x)|/4 − L/32 > 0` multiplied by `96 N³ · 2D³` (`L = Σ|c_i|((i+1)³ − i³)/(3N³)`) -/
def cfgOK (N : ℕ) (z : ℤ) (P1 S2 : Iz × Iz × ℤ) : Bool :=
  decide (0 < 96 * (N : ℤ) ^ 3 * ((smul (2 * z) P1.1).add (smul D S2.1)).lo
    - 24 * (N : ℤ) ^ 3 * ((smul (2 * z) P1.2.1).add (smul D S2.2.1)).absUp
    - D * (2 * z * P1.2.2 + D * S2.2.2))

/-- all split boundaries (`K` of them, from the current one), both `z`-ends of the hull of the pieces `k−1, k` -/
def splitsOK (N : ℕ) : ℕ → List (Iz × Iz × ℤ) → List (Iz × Iz × ℤ) → ℤ × ℤ → List (ℤ × ℤ) → Bool
  | 0, _, _, _, _ => true
  | K + 1, P :: ps, S :: ss, (zl0, zh0), (zl, zh) :: zs =>
    cfgOK N (min zl0 zl) P S && cfgOK N (max zh0 zh) P S && splitsOK N K ps ss (zl, zh) zs
  | _, _, _, _, _ => false

/-- the scaled list of a last piece `j`: `2·min(lo1_j, −M), −2M, …` (positions `j..N−1`) -/
def sclQ (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ :=
  2 * min (lo1.getD j 0) (-M) :: List.replicate (N - 1 - j) (-2 * M)

/-- one centre, one cell: all splits `k = 0..N−KS` and the scaled last pieces -/
def cellCentreOK (N KS : ℕ) (lo1 lo2 : List ℤ) (zs : List (ℤ × ℤ)) (Ms : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  let pre := prefWU lo1 wu 0 (Iz.pt 0, Iz.pt 0, 0)
  (match zs with
   | z0 :: _ => splitsOK N (N - KS + 1) pre (sufWU lo2 wu 0) z0 zs
   | [] => false) &&
  (List.range KS).all (fun r =>
    cfgOK N D (pre.getD (N - KS + r) (Iz.pt 0, Iz.pt 0, 0))
      ((sufWU (sclQ N (N - KS + r) lo1 (Ms.getD r 0)) (wu.drop (N - KS + r)) (N - KS + r)).headD (Iz.pt 0, Iz.pt 0, 0)))

/-- total variation `Σ |l_{m+1} − l_m|` -/
def tvL : List ℤ → ℤ
  | l :: l' :: ls => |l' - l| + tvL (l' :: ls)
  | _ => 0

/-- TAIL beyond the last centre (`X = (6 + G)/2`) for the split `k` at one `z`: `(6 + G)·Σc − 2N·TV(c) > 0` (scale `2D²`),
`TV(c) = Σ_{i≥1} |c_i − c_{i−1}| + |c_{N−1}|`, `c = (z·lo1/D on i < k, lo2/2 on i ≥ k)` -/
def tailCfg (N G : ℕ) (lo1 lo2 : List ℤ) (k : ℕ) (z : ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * (2 * z * (lo1.take k).sum + D * (lo2.drop k).sum)
    - 2 * (N : ℤ) * (2 * z * tvL (lo1.take k) + (if k = 0 then 0 else |D * lo2.getD k 0 - 2 * z * lo1.getD (k - 1) 0|)
      + D * tvL (lo2.drop k) + D * |lo2.getD (N - 1) 0|))

/-- the `z`-hull of the pieces `k − 1, k` -/
def zhull (zs : List (ℤ × ℤ)) (k : ℕ) : ℤ × ℤ :=
  if k = 0 then zs.getD 0 (0, 0)
  else (min (zs.getD (k - 1) (0, 0)).1 (zs.getD k (0, 0)).1, max (zs.getD (k - 1) (0, 0)).2 (zs.getD k (0, 0)).2)

/-- an `a`-subcell of the band: box, lower bounds of `G₁''` and `F₂`, piece `z`-enclosures, `M`'s of the last pieces -/
structure BCell where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ

/-- the scaled list of a last piece `j` at scale `D`: `lo1_0 … lo1_{j−1}, min(lo1_j, −M), −M, …` -/
def sclC (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ :=
  lo1.take j ++ (min (lo1.getD j 0) (-M) :: List.replicate (N - 1 - j) (-M))

def tailOK (N KS G : ℕ) (cl : BCell) : Bool :=
  (List.range (N - KS + 1)).all (fun k =>
    tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).1 && tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).2) &&
  (List.range KS).all (fun r =>
    decide (0 < (6 + (G : ℤ)) * (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).sum
      - 2 * (N : ℤ) * (tvL (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0))
        + |(sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).getLastD 0|)))

/-- per-cell checks: the three enclosure lists, the `M`'s, the tails -/
def bcellPre (N KS G : ℕ) (cl : BCell) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (List.range KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) && tailOK N KS G cl

/-- one centre, all cells (the weights `wu` are an argument: computed once per centre) -/
def wuCells (N KS : ℕ) (cells : List BCell) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cellCentreOK N KS cl.lo1 cl.lo2 cl.zs cl.Ms wu

/-- centres `g, g+1, …` (`k` of them), `x = (13 + 2g)/4`; `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)`, `(zc, zs) ∋ (cos, sin)(2θ₀)`, `θ₀ = 1/(4N)` -/
def bandCentres (N KS : ℕ) (cells : List BCell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells N KS cells (wuRow N ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩
      ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩
      0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres N KS cells zc zs k (g + 1) c' s')

/-- the whole check of a group of `a`-subcells; `(z0c, z0s) ∋ (cos, sin)(1/(4N))`, `G` centres -/
def bandOK (N KS G : ℕ) (z0c z0s : Iz) (cells : List BCell) : Bool :=
  (cells.all fun cl => bcellPre N KS G cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => bandCentres N KS cells zc zs G 0 c s)

/-! ## Soundness, part 1 (wDG run 12): the new interval programs and the per-cell enclosure checks -/

/-- `G₁'' = (1 − βt) g'' − 2β g'` for `g = ggf` -/
noncomputable def G1f (a e b t : ℝ) : ℝ := (1 - b * t) * g2f a e t - 2 * (b * g1f a e t)

theorem profIv_sound {T A E B g g1 g2 bt : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : profIv T A E B = some (g, g1, g2, bt)) :
    g.mem (ggf a e t) ∧ g1.mem (g1f a e t) ∧ g2.mem (g2f a e t) ∧ bt.mem (1 - b * t) := by
  unfold profIv at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨R, hR, c, hc, icR, hicR, iRv, hiR, rfl, rfl, rfl, rfl⟩ := h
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
  exact ⟨mem_mul mn mq, mem_add (mem_mul mn1 mq) (mem_mul mn mq1),
    mem_add (mem_add (mem_mul mn2 mq) (mem_mul mem_two (mem_mul mn1 mq1))) (mem_mul mn mq2),
    mem_sub mem_one (mem_mul hb ht)⟩

theorem G1iv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : G1iv T A E B = some J) :
    J.mem (G1f a e b t) := by
  unfold G1iv at h
  rcases hp : profIv T A E B with _ | ⟨g, g1, g2, bt⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    cases h
    obtain ⟨_, m1, m2, mb⟩ := profIv_sound ha0 ht ha he hb hp
    exact mem_sub (mem_mul mb m2) (mem_mul mem_two (mem_mul hb m1))

theorem gIv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : gIv T A E B = some J) :
    J.mem (ggf a e t) := by
  unfold gIv at h
  rcases hp : profIv T A E B with _ | ⟨g, g1, g2, bt⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    cases h
    exact (profIv_sound ha0 ht ha he hb hp).1

theorem MIv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : MIv T A E B = some J) :
    J.mem ((1 - b * t) * g2f a e t) := by
  unfold MIv at h
  rcases hp : profIv T A E B with _ | ⟨g, g1, g2, bt⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    cases h
    obtain ⟨_, _, m2, mb⟩ := profIv_sound ha0 ht ha he hb hp
    exact mem_mul mb m2

theorem los1OK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), los1OK 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (G1f a e b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [los1OK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [los1OK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : G1iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := G1iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

/-- the `z`-enclosures hold piecewise: `0 ≤ zlo ≤ g ≤ zhi` on piece `i` -/
def zsBound (f : ℝ → ℝ) (N : ℕ) : ℕ → List (ℤ × ℤ) → Prop
  | _, [] => True
  | i, (zl, zh) :: zs => (0 ≤ zl ∧ ∀ t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N), vz zl ≤ f t ∧ f t ≤ vz zh) ∧
      zsBound f N (i + 1) zs

theorem zsOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (zs : List (ℤ × ℤ)) (i : ℕ), zsOK 64 A E B i zs = true → i + zs.length = 64 ∧ zsBound (ggf a e) 64 i zs := by
  intro zs
  induction zs with
  | nil =>
    intro i h
    simp only [zsOK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons p zs ih =>
    obtain ⟨zl, zh⟩ := p
    intro i h
    simp only [zsOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    cases hJ : gIv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨h0, hlo⟩, hhi⟩ := h1
      refine ⟨h0, fun t ht => ?_⟩
      have hm := gIv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact ⟨le_trans (vz_le hlo) hm.1, le_trans hm.2 (vz_le hhi)⟩

theorem MOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b)
    (j : ℕ) (M : ℤ) (h : MOK 64 A E B j M = true) :
    ∀ t ∈ Set.Icc ((j : ℝ) / 64) 1, |(1 - b * t) * g2f a e t| ≤ vz M := by
  intro t ht
  unfold MOK at h
  split at h
  · rename_i J hJ
    simp only [decide_eq_true_eq] at h
    have hm := MIv_sound (t := t) ha0 ?_ ha he hb hJ
    · exact le_trans (abs_le_absUp hm) (vz_le h)
    · unfold Iz.mem
      try simp only [Nat.cast_ofNat]
      rw [vz_piece j, vz_D]; exact ht
  · simp at h

/-! ## Soundness, part 2 (wDG run 12, DRAFT — not compiled yet): prefix quadrature and the `t_z`-split lower bound -/

lemma w_nonneg (ξ s u : ℝ) (h : s ≤ u) : 0 ≤ ∫ t in s..u, (1 - Real.cos (ξ * t)) :=
  intervalIntegral.integral_nonneg h (fun t _ => by linarith [Real.cos_le_one (ξ * t)])

/-! ## Soundness, part 3 (wDG run 12, DRAFT): real-coefficient sums over the 64 pieces — ξ-step and Abel/total-variation tail
(design-independent: whatever the kernel layout, a configuration is a real coefficient vector `c` on the pieces) -/

/-- `w_i(ξ) = ∫_{i/64}^{(i+1)/64} (1 − cos ξt)` -/
noncomputable def wP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))
/-- `u_i(ξ) = ∫_{i/64}^{(i+1)/64} t sin ξt` -/
noncomputable def uP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), t * Real.sin (ξ * t)

lemma wP_closed (ξ : ℝ) (hξ : ξ ≠ 0) (i : ℕ) :
    wP ξ i = 1 / 64 - (Real.sin (ξ * (((i : ℝ) + 1) / 64)) - Real.sin (ξ * ((i : ℝ) / 64))) / ξ := by
  unfold wP; rw [w_closed ξ _ _ hξ]; ring

end WDG234HQ

/-!
# S1 for the Huber band (wDG run 12): the two-integration-by-parts identity for the Huber profile

`F_z(t) = (1 − b t) h_z(g t)`, `h_z(y) = y²/2` (`y ≤ z`), `z y − z²/2` (`y ≥ z`), with `g` decreasing through `z` at `t = T`:
`ξ² ∫₀¹ F_z cos ξt = z ∫₀^T G₁''(1 − cos ξt) + ∫_T^1 G₂''(1 − cos ξt)`,
`G₁'' = (1 − bt) g'' − 2b g'`, `G₂'' = (1 − bt)(g'² + g g'') − 2b g g'`  (boundary terms vanish: `C¹` matching at `T`, `g(1) = 0`, `cos 0 − 1 = 0`).
-/

namespace WDG234S1

/-- generic: `ξ² ∫ₐᵇ f cos ξt = [ξ f sin ξt + f'(cos ξt − 1)]ₐᵇ + ∫ₐᵇ f''(1 − cos ξt)` -/
lemma ibp_gen (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) (hc2 : Continuous f2) (a b : ℝ) :
    ξ ^ 2 * ∫ t in a..b, f t * Real.cos (ξ * t) =
      (ξ * f b * Real.sin (ξ * b) + f1 b * (Real.cos (ξ * b) - 1)) - (ξ * f a * Real.sin (ξ * a) + f1 a * (Real.cos (ξ * a) - 1))
        + ∫ t in a..b, f2 t * (1 - Real.cos (ξ * t)) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  -- antiderivative of  ξ² f cos − f2 (1 − cos)  is  ξ f sin + f1 (cos − 1)
  have hG : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => ξ * f t * Real.sin (ξ * t) + f1 t * (Real.cos (ξ * t) - 1))
      (ξ ^ 2 * (f t * Real.cos (ξ * t)) - f2 t * (1 - Real.cos (ξ * t))) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).const_mul ξ).fun_mul hs).fun_add ((hf1 t).fun_mul (hc.sub_const 1))
    refine h.congr_deriv ?_
    try simp only [id_eq]
    ring
  have hint : IntervalIntegrable (fun t => ξ ^ 2 * (f t * Real.cos (ξ * t)) - f2 t * (1 - Real.cos (ξ * t)))
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have i1 : IntervalIntegrable (fun t => ξ ^ 2 * (f t * Real.cos (ξ * t))) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun t => f2 t * (1 - Real.cos (ξ * t))) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hF
  linarith

/-- the Huber profile -/
noncomputable def hub (z y : ℝ) : ℝ := if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2

/-- S1: two IBPs on `[0,T]` and `[T,1]` -/
theorem huber_I (g g1 g2 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (b z T ξ : ℝ) (hξ : ξ ≠ 0) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hgT : g T = z)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t) (hge : ∀ t ∈ Set.Icc T 1, g t ≤ z) (hg1z : g 1 = 0) :
    ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * Real.cos (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - Real.cos (ξ * t))) +
        ∫ t in T..1, ((1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) * (1 - Real.cos (ξ * t)) := by
  have hcg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hcg1 : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  -- the two smooth pieces
  set F1 : ℝ → ℝ := fun t => (1 - b * t) * (z * g t - z ^ 2 / 2) with hF1
  set F2 : ℝ → ℝ := fun t => (1 - b * t) * (g t ^ 2 / 2) with hF2
  have hbt : ∀ t, HasDerivAt (fun t : ℝ => 1 - b * t) (-b) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul b).const_sub 1
  have dF1 : ∀ t, HasDerivAt F1 (-b * (z * g t - z ^ 2 / 2) + (1 - b * t) * (z * g1 t)) t := fun t => by
    exact (hbt t).fun_mul (((hg t).const_mul z).sub_const (z ^ 2 / 2))
  have dF1' : ∀ t, HasDerivAt (fun t => -b * (z * g t - z ^ 2 / 2) + (1 - b * t) * (z * g1 t))
      (z * ((1 - b * t) * g2 t - 2 * (b * g1 t))) t := fun t => by
    have h := ((((hg t).const_mul z).sub_const (z ^ 2 / 2)).const_mul (-b)).fun_add ((hbt t).fun_mul ((hg1 t).const_mul z))
    refine h.congr_deriv ?_; ring
  have hsq : ∀ t, HasDerivAt (fun t => g t ^ 2 / 2) (g t * g1 t) t := fun t => by
    have := ((hg t).pow 2).div_const 2
    refine this.congr_deriv ?_
    norm_num
    try ring
  have dF2 : ∀ t, HasDerivAt F2 (-b * (g t ^ 2 / 2) + (1 - b * t) * (g t * g1 t)) t := fun t => by
    exact (hbt t).fun_mul (hsq t)
  have dF2' : ∀ t, HasDerivAt (fun t => -b * (g t ^ 2 / 2) + (1 - b * t) * (g t * g1 t))
      ((1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) t := fun t => by
    have h := ((hsq t).const_mul (-b)).fun_add ((hbt t).fun_mul ((hg t).fun_mul (hg1 t)))
    refine h.congr_deriv ?_; ring
  have c1 : Continuous (fun t => z * ((1 - b * t) * g2 t - 2 * (b * g1 t))) := by fun_prop
  have c2 : Continuous (fun t => (1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) := by fun_prop
  have I1 := ibp_gen F1 _ _ hξ dF1 dF1' c1 0 T
  have I2 := ibp_gen F2 _ _ hξ dF2 dF2' c2 T 1
  -- the integrand agrees with F1 on [0,T] and with F2 on [T,1]
  have hhub : ∀ y, hub z y = y ^ 2 / 2 - (max (y - z) 0) ^ 2 / 2 := by
    intro y; unfold hub
    split_ifs with h
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  have hcF : Continuous (fun t => (1 - b * t) * hub z (g t) * Real.cos (ξ * t)) := by
    simp only [hhub]
    fun_prop
  have split : (∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * Real.cos (ξ * t)) =
      (∫ t in (0 : ℝ)..T, F1 t * Real.cos (ξ * t)) + ∫ t in T..1, F2 t * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcF.intervalIntegrable 0 T) (hcF.intervalIntegrable T 1)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT0] at ht
      have hz := hle t ht
      simp only [hF1, hub]
      split_ifs with h
      · have : g t = z := le_antisymm h hz
        rw [this]; ring
      · ring
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT1] at ht
      have hz := hge t ht
      simp only [hF2, hub, if_pos hz]
  -- boundary terms
  have m0 : F1 T = F2 T := by simp only [hF1, hF2, hgT]; ring
  have m1 : (-b * (z * g T - z ^ 2 / 2) + (1 - b * T) * (z * g1 T)) = (-b * (g T ^ 2 / 2) + (1 - b * T) * (g T * g1 T)) := by
    rw [hgT]; ring
  have e1 : F2 1 = 0 := by simp only [hF2, hg1z]; ring
  have e1' : (-b * (g 1 ^ 2 / 2) + (1 - b * 1) * (g 1 * g1 1)) = 0 := by rw [hg1z]; ring
  rw [split, mul_add, I1, I2]
  have hz_int : (∫ t in (0 : ℝ)..T, z * ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - Real.cos (ξ * t))) =
      z * ∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [hz_int]
  have s0 : Real.sin (ξ * 0) = 0 := by simp
  have c0 : Real.cos (ξ * 0) - 1 = 0 := by simp
  rw [s0, c0, m0, m1, e1, e1']
  ring

end WDG234S1

/-! ===== wDG run 13: v3 kernel defs + soundness part 4 (glue g1–g8) ===== -/

namespace WDG234HQ
open WDJ234

/-! ## v3 (wDG run 13; = v2 of run 12 with proof-friendly generators mkVec/zminB/zmaxB/ixIv, SAME values): BLOCK configurations + per-block number of centres
For `t_z` in block `[s, s+len)` and `z` at an end of the block's `z`-hull: coefficients at scale `2D²`
`c_i = 2 z lo1_i` (`i < s`), `min(2 z lo1_i, D lo2_i)` (block), `D lo2_i` (`i ≥ s + len`); `Φ = Σ c_i w_i`. Per centre only the
blocks with `G_k > g` are evaluated; each block has its own tail `X_k = (6 + G_k)/2`. -/

/-- `(Σ l_i W_i, Σ l_i U_i, Σ |l_i| ((i+1)³ − i³))` over a list, piece indices from `i` -/
def sumWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ
  | l :: ls, (W, U) :: ws, i =>
    match sumWU ls ws (i + 1) with
    | (P, Q, L) => ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _ => (Iz.pt 0, Iz.pt 0, 0)

/-- `[f i, f (i+1), …]` (`n` entries) -/
def mkVec (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | i, n + 1 => f i :: mkVec f (i + 1) n

/-- the block coefficient of piece `i` (scale `2D²`): `2 z lo1_i` (`i < s`), `min(2 z lo1_i, D lo2_i)` (block), `D lo2_i` (after) -/
def blkCoef (s len : ℕ) (z : ℤ) (lo1 lo2 : List ℤ) (i : ℕ) : ℤ :=
  if i < s then 2 * z * lo1.getD i 0
  else if i < s + len then min (2 * z * lo1.getD i 0) (D * lo2.getD i 0) else D * lo2.getD i 0

/-- the coefficient vector of a block configuration (scale `2D²`) -/
def blkC (s len : ℕ) (z : ℤ) (lo1 lo2 : List ℤ) : List ℤ := mkVec (blkCoef s len z lo1 lo2) 0 lo1.length

/-- min / max of the `z`-enclosures of the pieces `i, …, i + n` -/
def zminB (zs : List (ℤ × ℤ)) : ℕ → ℕ → ℤ
  | i, 0 => (zs.getD i (0, 0)).1
  | i, n + 1 => min (zs.getD i (0, 0)).1 (zminB zs (i + 1) n)
def zmaxB (zs : List (ℤ × ℤ)) : ℕ → ℕ → ℤ
  | i, 0 => (zs.getD i (0, 0)).2
  | i, n + 1 => max (zs.getD i (0, 0)).2 (zmaxB zs (i + 1) n)

/-- the `z`-hull of the pieces `[s, s+len)` -/
def zhullB (zs : List (ℤ × ℤ)) (s len : ℕ) : ℤ × ℤ := (zminB zs s (len - 1), zmaxB zs s (len - 1))

/-- centre check of one coefficient vector (scale `2D²`): `96N³·Φ.lo − 24N³·|Φ'| − D·L > 0` (values `Φ` at scale `2D³`) -/
def vecOK (N : ℕ) (c : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  match sumWU c wu 0 with
  | (P, Q, L) => decide (0 < 96 * (N : ℤ) ^ 3 * P.lo - 24 * (N : ℤ) ^ 3 * Q.absUp - D * L)

/-- tail of one coefficient vector with `G` centres: `(6 + G)·Σc − 2N·(Σ|c_i − c_{i−1}| + |c_{N−1}|) > 0` -/
def vecTail (N G : ℕ) (c : List ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * c.sum - 2 * (N : ℤ) * (tvL c + |c.getLastD 0|))

/-- a band cell, v2: blocks `(s, len, G)` tiling `[0, N − KS)`, scaled last pieces with their `G` -/
structure BCell2 where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ
  blocks : List (ℕ × ℕ × ℕ)
  Gs : List ℕ
  vecs : List (List ℤ × ℕ)

/-- the scaled coefficient of piece `i` for the last piece `j` (scale `2D²`): `2D·lo1_i` (`i < j`), `2D·min(lo1_j, −M)`, `2D·(−M)` -/
def sclCoef (j : ℕ) (lo1 : List ℤ) (M : ℤ) (i : ℕ) : ℤ :=
  if i < j then 2 * D * lo1.getD i 0 else if i = j then 2 * D * min (lo1.getD j 0) (-M) else 2 * D * (-M)

/-- the scaled vector of last piece `j` at scale `2D²` -/
def sclC2 (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ := mkVec (sclCoef j lo1 M) 0 N

/-- blocks tile `[s, stop)` -/
def blocksCover : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | s, stop, [] => s == stop
  | s, stop, (s', len, _) :: bs => (s == s') && (0 < len) && blocksCover (s + len) stop bs

/-- the expected coefficient vectors with their numbers of centres: both `z`-ends of every block, then the scaled last pieces -/
def expVecs (N KS : ℕ) (cl : BCell2) : List (List ℤ × ℕ) :=
  cl.blocks.flatMap (fun (s, len, G) =>
    [(blkC s len (zhullB cl.zs s len).1 cl.lo1 cl.lo2, G), (blkC s len (zhullB cl.zs s len).2 cl.lo1 cl.lo2, G)]) ++
  (List.range KS).map (fun r => (sclC2 N (N - KS + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0))

/-- per-cell checks: enclosures, `M`'s, block coverage, the data vectors are the expected ones, every tail -/
def bcell2Pre (N KS : ℕ) (cl : BCell2) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (List.range KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) &&
  blocksCover 0 (N - KS) cl.blocks && decide (cl.vecs = expVecs N KS cl) &&
  cl.vecs.all (fun (c, G) => vecTail N G c)

/-- one centre `g`, one cell: the active vectors (`g < G`) -/
def cell2CentreOK (g N : ℕ) (cl : BCell2) (wu : List (Iz × Iz)) : Bool :=
  cl.vecs.all (fun (c, G) => decide (G ≤ g) || vecOK N c wu)

def wuCells2 (N g : ℕ) (cells : List BCell2) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cell2CentreOK g N cl wu

/-- `1/x` and `1/x²` at the centre `x = (13 + 2g)/4` (outward) -/
def ixIv (g : ℕ) : Iz := ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩
def ix2Iv (g : ℕ) : Iz :=
  ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩

/-- centres `g, g+1, …` (`k` of them) -/
def bandCentres2 (N KS : ℕ) (cells : List BCell2) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells2 N g cells (wuRow N (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres2 N KS cells zc zs k (g + 1) c' s')

/-- the whole v2 check of a group of cells, `GM` = max centres -/
def band2OK (N KS GM : ℕ) (z0c z0s : Iz) (cells : List BCell2) : Bool :=
  (cells.all fun cl => bcell2Pre N KS cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => bandCentres2 N KS cells zc zs GM 0 c s)

/-! ## Soundness, part 4 (wDG run 13): the glue g1–g8.
g1 weight rows (`wuRow` ⇒ `W_i ∋ w_i(x)`, `U_i ∋ u_i(x)`); g2+g4 one coefficient vector: centre checks (second-order ξ-step) and the
Abel/total-variation tail ⇒ `Σ c_i w_i(ξ) ≥ 0` for every `ξ ≥ 3`; g3 the MASTER quadrature bound (`t_z` in piece `j`: `G₁''`-bounds before,
`G₂''`-bounds after, the middle piece split at `t_z`) for any real coefficients below the bounds; block configurations as convex combinations
of the two `z`-end vectors (concavity in `z`); g5 scaled last pieces (`G₂'' ≥ (1 − βt) g g'' ≥ −zM` on `[t_z, 1]`); g6 `t_z` by the IVT and
the Huber identity (`WDG234S1.huber_I`); g7 one `a`-subcell ⇒ the Huber inequality; g8 centre ranges and the `a`-covering. -/

/-! ### g1: the weight rows -/

/-- the weight row encloses the piece integrals from index `i` on -/
def wuGood (x : ℝ) : ℕ → List (Iz × Iz) → Prop
  | _, [] => True
  | i, (W, U) :: ws => W.mem (wP x i) ∧ U.mem (uP x i) ∧ wuGood x (i + 1) ws

lemma mem_of_eq {I : Iz} {y y' : ℝ} (h : I.mem y) (e : y = y') : I.mem y' := e ▸ h

lemma vz_pc (i : ℕ) : vz ((i : ℤ) * (D / ((64 : ℕ) : ℤ))) = (i : ℝ) / 64 := by
  simpa using vz_piece i

lemma vz_pc1 (i : ℕ) : vz (((i : ℤ) + 1) * (D / ((64 : ℕ) : ℤ))) = ((i : ℝ) + 1) / 64 := by
  have h := vz_piece (i + 1)
  push_cast at h
  simpa using h

lemma vz_pc0 : vz (D / ((64 : ℕ) : ℤ)) = 1 / 64 := by
  have h := vz_pc 1
  simpa using h

lemma wuRow_sound {x : ℝ} (hx : 0 < x) {ix ix2 : Iz} (hix : ix.mem x⁻¹) (hix2 : ix2.mem (x⁻¹ ^ 2)) :
    ∀ (row : List (Iz × Iz)) (i : ℕ) (C0 S0 : Iz),
      C0.mem (Real.cos (x * ((i : ℝ) / 64))) → S0.mem (Real.sin (x * ((i : ℝ) / 64))) →
      rowGood x 64 (i + 1) row → wuGood x i (wuRow 64 ix ix2 i (C0, S0) row)
  | [], _, _, _, _, _, _ => trivial
  | (C1, S1) :: rs, i, C0, S0, hC0, hS0, hg => by
    obtain ⟨hC1, hS1, hrest⟩ := hg
    have e1 : (((i + 1 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)) = ((i : ℝ) + 1) / 64 := by push_cast; ring
    rw [e1] at hC1 hS1
    have hdS := mem_sub hS1 hS0
    have hW := mem_sub (mem_pt (D / ((64 : ℕ) : ℤ))) (mem_mul hdS hix)
    have hU := mem_add (mem_mul (mem_neg (mem_sub (mem_mul (mem_pt (((i : ℤ) + 1) * (D / ((64 : ℕ) : ℤ)))) hC1)
      (mem_mul (mem_pt ((i : ℤ) * (D / ((64 : ℕ) : ℤ)))) hC0))) hix) (mem_mul hdS hix2)
    rw [vz_pc0] at hW
    rw [vz_pc, vz_pc1] at hU
    simp only [wuRow, wuGood]
    refine ⟨mem_of_eq hW ?_, mem_of_eq hU ?_, ?_⟩
    · rw [wP_closed x hx.ne' i]; ring
    · unfold uP; rw [u_closed x _ _ hx.ne']; ring
    · have hC1' : C1.mem (Real.cos (x * (((i + 1 : ℕ) : ℝ) / 64))) := by push_cast; exact hC1
      have hS1' : S1.mem (Real.sin (x * (((i + 1 : ℕ) : ℝ) / 64))) := by push_cast; exact hS1
      exact wuRow_sound hx hix hix2 rs (i + 1) C1 S1 hC1' hS1' hrest

lemma wuRow_length (ix ix2 : Iz) : ∀ (row : List (Iz × Iz)) (i : ℕ) (C0 S0 : Iz),
    (wuRow 64 ix ix2 i (C0, S0) row).length = row.length
  | [], _, _, _ => rfl
  | (C1, S1) :: rs, i, C0, S0 => by
    simp only [wuRow, List.length_cons, wuRow_length ix ix2 rs (i + 1) C1 S1]

/-! ### g2 + g4: one coefficient vector -/

lemma sumZ_wP (ξ : ℝ) : ∀ (c : List ℤ) (i : ℕ), wsum ξ 64 i c = sumZ (wP ξ) i c / D
  | [], i => by simp [wsum, sumZ]
  | l :: ls, i => by
    simp only [wsum, sumZ]
    rw [sumZ_wP ξ ls (i + 1)]
    unfold wP vz
    push_cast
    ring

lemma sumL_eq : ∀ c : List ℤ, sumL c = c.sum
  | [] => rfl
  | l :: ls => by rw [List.sum_cons, ← sumL_eq ls]; rfl

lemma absL_nonneg : ∀ l : List ℤ, 0 ≤ absL l
  | [] => le_refl 0
  | x :: xs => by
    show 0 ≤ |x| + absL xs
    exact add_nonneg (abs_nonneg x) (absL_nonneg xs)

lemma absL_diffs : ∀ c : List ℤ, absL (diffs c) = tvL c + |c.getLastD 0|
  | [] => by simp [absL, diffs, tvL]
  | [l] => by simp [absL, diffs, tvL]
  | l :: l' :: ls => by
    have ih := absL_diffs (l' :: ls)
    have e : (l :: l' :: ls).getLastD 0 = (l' :: ls).getLastD 0 := by simp [List.getLastD_cons]
    show |l - l'| + absL (diffs (l' :: ls)) = (|l' - l| + tvL (l' :: ls)) + |(l :: l' :: ls).getLastD 0|
    rw [ih, e, abs_sub_comm l l']
    ring

/-- `sumWU` computes enclosures of `Σ c_i w_i(x)`, `Σ c_i u_i(x)` and the exact `Σ |c_i| ((i+1)³ − i³)` -/
lemma sumWU_sound {x : ℝ} : ∀ (c : List ℤ) (wu : List (Iz × Iz)) (i : ℕ), wuGood x i wu → c.length ≤ wu.length →
    ∀ P Q L, sumWU c wu i = (P, Q, L) → P.mem (sumZ (wP x) i c) ∧ Q.mem (sumZ (uP x) i c) ∧ L = s3L i c
  | [], wu, i, _, _, P, Q, L, h => by
    have h' : (Iz.pt 0, Iz.pt 0, (0 : ℤ)) = (P, Q, L) := by
      rw [← h]; cases wu <;> rfl
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨mem_zero, mem_zero, rfl⟩
  | l :: ls, [], i, _, hlen, _, _, _, _ => by simp at hlen
  | l :: ls, (W, U) :: ws, i, hg, hlen, P, Q, L, h => by
    obtain ⟨hW, hU, hg'⟩ := hg
    rcases hs : sumWU ls ws (i + 1) with ⟨P', Q', L'⟩
    obtain ⟨ih1, ih2, ih3⟩ := sumWU_sound ls ws (i + 1) hg' (by simp at hlen; omega) P' Q' L' hs
    have h' : ((smul l W).add P', (smul l U).add Q', |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L') = (P, Q, L) := by
      rw [← h]; simp only [sumWU, hs]
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    refine ⟨mem_add (mem_smul hW) ih1, mem_add (mem_smul hU) ih2, ?_⟩
    rw [ih3]; rfl

/-- ξ-STEP in the raw integer coefficients -/
lemma sumZ_step (x d : ℝ) : ∀ (c : List ℤ) (i : ℕ),
    sumZ (wP x) i c + d * sumZ (uP x) i c - d ^ 2 / 2 * ((s3L i c : ℝ) / (3 * 64 ^ 3)) ≤ sumZ (wP (x + d)) i c
  | [], i => by simp [sumZ, s3L]
  | l :: ls, i => by
    have ih := sumZ_step x d ls (i + 1)
    have hp := piece_step x d ((i : ℝ) / 64) (((i : ℝ) + 1) / 64) (by linarith)
    have e3 : ((s3L i (l :: ls) : ℤ) : ℝ) / (3 * 64 ^ 3) =
        |(l : ℝ)| * (((((i : ℝ) + 1) / 64) ^ 3 - ((i : ℝ) / 64) ^ 3) / 3) + (s3L (i + 1) ls : ℝ) / (3 * 64 ^ 3) := by
      simp only [s3L]; push_cast; ring
    rw [e3]
    simp only [sumZ]
    have key : (l : ℝ) * (wP x i + d * uP x i) - |(l : ℝ)| * (d ^ 2 / 2 * (((((i : ℝ) + 1) / 64) ^ 3 - ((i : ℝ) / 64) ^ 3) / 3))
        ≤ (l : ℝ) * wP (x + d) i := by
      have h1 : |(l : ℝ) * (wP (x + d) i - (wP x i + d * uP x i))| ≤
          |(l : ℝ)| * (d ^ 2 / 2 * (((((i : ℝ) + 1) / 64) ^ 3 - ((i : ℝ) / 64) ^ 3) / 3)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have h2 := neg_abs_le ((l : ℝ) * (wP (x + d) i - (wP x i + d * uP x i)))
      linarith
    linarith

/-- one coefficient vector: centre checks + tail ⇒ `Σ c_i w_i(ξ) ≥ 0` for every `ξ ≥ 3` -/
theorem vec_pos (c : List ℤ) (G : ℕ) (htail : vecTail 64 G c = true)
    (hcen : ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      c.length ≤ wu.length ∧ vecOK 64 c wu = true) :
    ∀ ξ : ℝ, 3 ≤ ξ → 0 ≤ sumZ (wP ξ) 0 c := by
  intro ξ hξ
  have hξ0 : 0 < ξ := by linarith
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
  rcases le_or_gt ((6 + (G : ℝ)) / 2) ξ with hT | hT
  · -- TAIL: Abel summation, total variation
    have hw := sumZ_wP ξ c 0
    rw [eq_div_iff hD0] at hw
    rw [← hw]
    refine mul_nonneg ?_ hD.le
    unfold vecTail at htail
    simp only [decide_eq_true_eq] at htail
    rw [← absL_diffs, ← sumL_eq] at htail
    push_cast at htail
    have hA0 := absL_nonneg (diffs c)
    have hS : 0 < sumL c := by
      by_contra hneg
      push_neg at hneg
      have h6 : (0 : ℤ) ≤ 6 + (G : ℤ) := by positivity
      have := mul_le_mul_of_nonneg_left hneg h6
      linarith
    have htail' : (2 * 64 * absL (diffs c) : ℝ) ≤ (sumL c : ℝ) * (6 + (G : ℝ)) := by
      have : 2 * 64 * absL (diffs c) ≤ sumL c * (6 + (G : ℤ)) := by linarith
      exact_mod_cast this
    have hsumpos : (0 : ℝ) < sumL c := by exact_mod_cast hS
    rw [wsum_closed ξ hξ0.ne' c 0, abel0 (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (by simp) c]
    have hab := sumZ_abs (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (fun j => Real.abs_sin_le_one _) (diffs c) 1
    have h1 : sumZ (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) 1 (diffs c) / D / ξ ≤
        (absL (diffs c) : ℝ) / D / ξ := by
      apply div_le_div_of_nonneg_right _ hξ0.le
      exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hD.le
    have key : (absL (diffs c) : ℝ) * 64 ≤ (sumL c : ℝ) * ξ := by
      nlinarith [mul_le_mul_of_nonneg_left (show (6 + (G : ℝ)) ≤ 2 * ξ by linarith) hsumpos.le]
    have h2 : (absL (diffs c) : ℝ) / D / ξ ≤ vz (sumL c) / 64 := by
      unfold vz
      rw [div_div, div_div, div_le_div_iff₀ (mul_pos hD hξ0) (mul_pos hD (by norm_num))]
      nlinarith [mul_le_mul_of_nonneg_right key hD.le]
    linarith
  · -- CENTRE cell [x − 1/4, x + 1/4], second-order step
    set g := ⌊2 * ξ - 6⌋₊ with hg
    have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
    have hgl : (g : ℝ) ≤ 2 * ξ - 6 := Nat.floor_le h2ξ
    have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgG : g < G := by
      have : 2 * ξ - 6 < (G : ℝ) := by linarith
      exact (Nat.floor_lt h2ξ).2 this
    obtain ⟨wu, hwu, hlen, hok⟩ := hcen g hgG
    have hxg : (((13 + 2 * g : ℕ) : ℝ) / 4) = (13 + 2 * (g : ℝ)) / 4 := by push_cast; ring
    set x : ℝ := ((13 + 2 * g : ℕ) : ℝ) / 4 with hxdef
    have hd : |ξ - x| ≤ 1 / 4 := by rw [abs_le, hxg]; constructor <;> linarith
    unfold vecOK at hok
    rcases hs : sumWU c wu 0 with ⟨P, Q, L⟩
    obtain ⟨hP, hQ, hL⟩ := sumWU_sound c wu 0 hwu hlen P Q L hs
    rw [hs] at hok
    simp only [decide_eq_true_eq] at hok
    push_cast at hok
    have hint : (0 : ℝ) < 96 * 64 ^ 3 * (P.lo : ℝ) - 24 * 64 ^ 3 * (Q.absUp : ℝ) - (D : ℝ) * (L : ℝ) := by
      exact_mod_cast hok
    have e1 : vz P.lo * D = P.lo := div_mul_cancel₀ _ hD0
    have e2 : vz Q.absUp * D = Q.absUp := div_mul_cancel₀ _ hD0
    have hX : 0 < (D : ℝ) * (96 * 64 ^ 3 * vz P.lo - 24 * 64 ^ 3 * vz Q.absUp - (L : ℝ)) := by
      have e : (D : ℝ) * (96 * 64 ^ 3 * vz P.lo - 24 * 64 ^ 3 * vz Q.absUp - (L : ℝ)) =
          96 * 64 ^ 3 * (vz P.lo * D) - 24 * 64 ^ 3 * (vz Q.absUp * D) - (D : ℝ) * (L : ℝ) := by ring
      rw [e, e1, e2]; exact hint
    have hint' : 0 < 96 * 64 ^ 3 * vz P.lo - 24 * 64 ^ 3 * vz Q.absUp - (L : ℝ) := by
      by_contra hneg
      push_neg at hneg
      have := mul_le_mul_of_nonneg_left hneg hD.le
      linarith
    have hSW : vz P.lo ≤ sumZ (wP x) 0 c := hP.1
    have hSU := abs_le_absUp hQ
    rw [hL] at hint'
    have hs3 : (0 : ℝ) ≤ (s3L 0 c : ℝ) := by exact_mod_cast s3L_nonneg 0 c
    have hstep := sumZ_step x (ξ - x) c 0
    rw [show x + (ξ - x) = ξ by ring] at hstep
    have hdu : -(vz Q.absUp / 4) ≤ (ξ - x) * sumZ (uP x) 0 c := by
      have h3 : |(ξ - x) * sumZ (uP x) 0 c| ≤ 1 / 4 * vz Q.absUp := by
        rw [abs_mul]; exact mul_le_mul hd hSU (abs_nonneg _) (by norm_num)
      linarith [neg_abs_le ((ξ - x) * sumZ (uP x) 0 c)]
    have hdd : (ξ - x) ^ 2 ≤ 1 / 16 := by
      have := sq_abs (ξ - x); nlinarith [abs_nonneg (ξ - x)]
    have h16 : (ξ - x) ^ 2 * (s3L 0 c : ℝ) ≤ 1 / 16 * (s3L 0 c : ℝ) := mul_le_mul_of_nonneg_right hdd hs3
    have hstep' : sumZ (wP x) 0 c + (ξ - x) * sumZ (uP x) 0 c - (ξ - x) ^ 2 * (s3L 0 c : ℝ) / (6 * 64 ^ 3)
        ≤ sumZ (wP ξ) 0 c := by
      have e : (ξ - x) ^ 2 / 2 * ((s3L 0 c : ℝ) / (3 * 64 ^ 3)) = (ξ - x) ^ 2 * (s3L 0 c : ℝ) / (6 * 64 ^ 3) := by ring
      rw [← e]; exact hstep
    linarith

/-! ### g3: the master quadrature bound -/

lemma wP_nonneg (ξ : ℝ) (i : ℕ) : 0 ≤ wP ξ i := w_nonneg ξ _ _ (by linarith)

/-- piecewise quadrature over the pieces `p, …, p + n − 1` -/
lemma pquad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) (κ : ℕ → ℝ) (p : ℕ) : ∀ n : ℕ,
    (∀ i, p ≤ i → i < p + n → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), κ i ≤ f t) →
    ∑ i ∈ Finset.Ico p (p + n), κ i * wP ξ i ≤
      ∫ t in ((p : ℝ) / 64)..(((p + n : ℕ) : ℝ) / 64), f t * (1 - Real.cos (ξ * t))
  | 0, _ => by simp
  | n + 1, h => by
    have ih := pquad f hf ξ κ p n (fun i h1 h2 => h i h1 (by omega))
    have hc : Continuous (fun t => f t * (1 - Real.cos (ξ * t))) := by fun_prop
    rw [show p + (n + 1) = (p + n) + 1 by ring, Finset.sum_Ico_succ_top (Nat.le_add_right p n),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((p + n : ℕ) : ℝ) / 64))
        (hc.intervalIntegrable _ _)]
    have hp : κ (p + n) * wP ξ (p + n) ≤
        ∫ t in (((p + n : ℕ) : ℝ) / 64)..(((p + n + 1 : ℕ) : ℝ) / 64), f t * (1 - Real.cos (ξ * t)) := by
      unfold wP
      rw [← intervalIntegral.integral_const_mul]
      have e : (((p + n + 1 : ℕ) : ℝ) / 64) = (((p + n : ℕ) : ℝ) + 1) / 64 := by push_cast; ring
      rw [e]
      have h01 : (((p + n : ℕ) : ℝ) / 64) ≤ (((p + n : ℕ) : ℝ) + 1) / 64 := by linarith
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_right (h (p + n) (by omega) (by omega) t ht)
        (by linarith [Real.cos_le_one (ξ * t)])
    linarith

/-- the middle piece, split at `T` -/
lemma mid_piece (G1 G2 : ℝ → ℝ) (h1c : Continuous G1) (h2c : Continuous G2) (ξ z κ p q T : ℝ)
    (hpT : p ≤ T) (hTq : T ≤ q) (h1 : ∀ t ∈ Set.Icc p T, κ ≤ z * G1 t) (h2 : ∀ t ∈ Set.Icc T q, κ ≤ G2 t) :
    κ * ∫ t in p..q, (1 - Real.cos (ξ * t)) ≤
      z * (∫ t in p..T, G1 t * (1 - Real.cos (ξ * t))) + ∫ t in T..q, G2 t * (1 - Real.cos (ξ * t)) := by
  have hcw : Continuous (fun t : ℝ => 1 - Real.cos (ξ * t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable p T) (hcw.intervalIntegrable T q),
    mul_add]
  have a1 : κ * ∫ t in p..T, (1 - Real.cos (ξ * t)) ≤ z * ∫ t in p..T, G1 t * (1 - Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpT (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have hw : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
    calc κ * (1 - Real.cos (ξ * t)) ≤ (z * G1 t) * (1 - Real.cos (ξ * t)) := mul_le_mul_of_nonneg_right (h1 t ht) hw
      _ = z * (G1 t * (1 - Real.cos (ξ * t))) := by ring
  have a2 : κ * ∫ t in T..q, (1 - Real.cos (ξ * t)) ≤ ∫ t in T..q, G2 t * (1 - Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hTq (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    exact mul_le_mul_of_nonneg_right (h2 t ht) (by linarith [Real.cos_le_one (ξ * t)])
  linarith

/-- MASTER: `t_z = T` in piece `j`; `A_i ≤ G₁''` before (and on `[j/64, T]`), `B_i ≤ G₂''` after (and on `[T, (j+1)/64]`); then every real
coefficient vector below `(z A_i | min(z A_j, B_j) | B_i)` gives a lower bound of `z ∫₀^T G₁''(1 − cos) + ∫_T^1 G₂''(1 − cos)` -/
theorem master (G1 G2 : ℝ → ℝ) (h1c : Continuous G1) (h2c : Continuous G2) (ξ z T : ℝ) (hz : 0 ≤ z) (j : ℕ)
    (hj : j < 64) (hT1 : (j : ℝ) / 64 ≤ T) (hT2 : T ≤ ((j : ℝ) + 1) / 64) (A B c : ℕ → ℝ)
    (hA : ∀ i, i < j → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), A i ≤ G1 t)
    (hAj : ∀ t ∈ Set.Icc ((j : ℝ) / 64) T, A j ≤ G1 t)
    (hBj : ∀ t ∈ Set.Icc T (((j : ℝ) + 1) / 64), B j ≤ G2 t)
    (hB : ∀ i, j < i → i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), B i ≤ G2 t)
    (hc1 : ∀ i, i < j → c i ≤ z * A i) (hcj1 : c j ≤ z * A j) (hcj2 : c j ≤ B j)
    (hc2 : ∀ i, j < i → i < 64 → c i ≤ B i) :
    ∑ i ∈ Finset.range 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1 t * (1 - Real.cos (ξ * t))) + ∫ t in T..1, G2 t * (1 - Real.cos (ξ * t)) := by
  have hc1' : Continuous (fun t => G1 t * (1 - Real.cos (ξ * t))) := by fun_prop
  have hc2' : Continuous (fun t => G2 t * (1 - Real.cos (ξ * t))) := by fun_prop
  -- split the sum at j and j + 1
  have hsplit : ∑ i ∈ Finset.range 64, c i * wP ξ i =
      ∑ i ∈ Finset.Ico 0 j, c i * wP ξ i + c j * wP ξ j + ∑ i ∈ Finset.Ico (j + 1) 64, c i * wP ξ i := by
    have s1 := Finset.sum_Ico_consecutive (fun i => c i * wP ξ i) (Nat.zero_le j) (show j ≤ 64 by omega)
    have s2 := Finset.sum_Ico_consecutive (fun i => c i * wP ξ i) (Nat.le_succ j) (show j + 1 ≤ 64 by omega)
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at s2
    rw [Finset.range_eq_Ico, ← s1, ← s2]
    ring
  -- before j
  have P1 : ∑ i ∈ Finset.Ico 0 j, c i * wP ξ i ≤ z * ∑ i ∈ Finset.Ico 0 j, A i * wP ξ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    calc c i * wP ξ i ≤ (z * A i) * wP ξ i := mul_le_mul_of_nonneg_right (hc1 i hi.2) (wP_nonneg ξ i)
      _ = z * (A i * wP ξ i) := by ring
  have Q1 := pquad G1 h1c ξ A 0 j (fun i _ h2 t ht => hA i (by omega) t ht)
  simp only [zero_add, Nat.cast_zero, zero_div] at Q1
  -- the middle piece
  have M := mid_piece G1 G2 h1c h2c ξ z (c j) ((j : ℝ) / 64) (((j : ℝ) + 1) / 64) T hT1 hT2
    (fun t ht => le_trans hcj1 (mul_le_mul_of_nonneg_left (hAj t ht) hz)) (fun t ht => le_trans hcj2 (hBj t ht))
  -- after j
  have P3 : ∑ i ∈ Finset.Ico (j + 1) 64, c i * wP ξ i ≤ ∑ i ∈ Finset.Ico (j + 1) 64, B i * wP ξ i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact mul_le_mul_of_nonneg_right (hc2 i (by omega) hi.2) (wP_nonneg ξ i)
  have Q3 := pquad G2 h2c ξ B (j + 1) (63 - j) (fun i h1 h2 t ht => hB i (by omega) (by omega) t ht)
  rw [show j + 1 + (63 - j) = 64 by omega] at Q3
  have e64 : ((64 : ℕ) : ℝ) / 64 = 1 := by norm_num
  have ej : ((j + 1 : ℕ) : ℝ) / 64 = ((j : ℝ) + 1) / 64 := by push_cast; ring
  rw [e64, ej] at Q3
  -- glue the integrals
  have I1 : (∫ t in (0 : ℝ)..T, G1 t * (1 - Real.cos (ξ * t))) =
      (∫ t in (0 : ℝ)..((j : ℝ) / 64), G1 t * (1 - Real.cos (ξ * t))) + ∫ t in ((j : ℝ) / 64)..T, G1 t * (1 - Real.cos (ξ * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc1'.intervalIntegrable _ _) (hc1'.intervalIntegrable _ _)).symm
  have I2 : (∫ t in T..1, G2 t * (1 - Real.cos (ξ * t))) =
      (∫ t in T..(((j : ℝ) + 1) / 64), G2 t * (1 - Real.cos (ξ * t))) +
        ∫ t in (((j : ℝ) + 1) / 64)..1, G2 t * (1 - Real.cos (ξ * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc2'.intervalIntegrable _ _) (hc2'.intervalIntegrable _ _)).symm
  have hwj : c j * wP ξ j = c j * ∫ t in ((j : ℝ) / 64)..(((j : ℝ) + 1) / 64), (1 - Real.cos (ξ * t)) := rfl
  rw [I1, I2]
  have hzQ := mul_le_mul_of_nonneg_left Q1 hz
  linarith

/-! ### profile facts on `[0, 1]` -/

/-- `gprof = ggf` at `e = 1/m` -/
lemma gprof_eq (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    WDG234LC.gprof m a t = ggf a (1 / (m : ℝ)) t := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have hii : (Real.sqrt (a * a + t * t))⁻¹ * (Real.sqrt (a * a + t * t))⁻¹ = (a * a + t * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hu.le]
  unfold WDG234LC.gprof ggf nnf qf iR Rr cc
  rw [hii]
  simp only [sq]
  field_simp
  try ring

lemma nnf_nonneg (a : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ nnf a t := by
  unfold nnf cc Rr
  exact sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith))

lemma qf_nonneg {a e : ℝ} (he : 0 ≤ e) (t : ℝ) : 0 ≤ qf a e t := by
  unfold qf
  have : 0 ≤ e * (a * a) * (iR a t * iR a t) * (1 / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg he (mul_self_nonneg a)) (mul_self_nonneg _)) (by norm_num)
  linarith

lemma g1f_nonpos {a : ℝ} (ha : 0 < a) {e : ℝ} (he : 0 ≤ e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : g1f a e t ≤ 0 := by
  have hiR : 0 < iR a t := inv_pos.2 (Rr_pos ha t)
  have hn := nnf_nonneg a ht0 ht1
  have hq := qf_nonneg (a := a) he t
  have hn1 : n1f a t ≤ 0 := by
    unfold n1f; have := mul_nonneg ht0 hiR.le; linarith
  have hq1 : q1f a e t ≤ 0 := by
    unfold q1f
    have : 0 ≤ (e * (a * a) * t) * ((iR a t * iR a t) * (iR a t * iR a t)) :=
      mul_nonneg (mul_nonneg (mul_nonneg he (mul_self_nonneg a)) ht0)
        (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    linarith
  unfold g1f
  nlinarith [mul_nonneg (neg_nonneg.2 hn1) hq, mul_nonneg hn (neg_nonneg.2 hq1)]

lemma cont_gg {a : ℝ} (ha : 0 < a) (e : ℝ) : Continuous (fun t => ggf a e t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold ggf nnf qf
  fun_prop

lemma cont_g2 {a : ℝ} (ha : 0 < a) (e : ℝ) : Continuous (fun t => g2f a e t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold g2f nnf n1f n2f qf q1f q2f
  fun_prop

/-! ### per-piece readings of the enclosure lists -/

lemma losBound_get (f : ℝ → ℝ) : ∀ (ls : List ℤ) (i k : ℕ), losBound f 64 i ls → k < ls.length →
    ∀ t ∈ Set.Icc (((i + k : ℕ) : ℝ) / 64) ((((i + k : ℕ) : ℝ) + 1) / 64), vz (ls.getD k 0) ≤ f t
  | [], _, k, _, hk => absurd hk (Nat.not_lt_zero k)
  | l :: ls, i, 0, h, _ => by
    intro t ht
    obtain ⟨h1, _⟩ := h
    have := h1 t (by simpa using ht)
    simpa using this
  | l :: ls, i, k + 1, h, hk => by
    intro t ht
    obtain ⟨_, h2⟩ := h
    have := losBound_get f ls (i + 1) k h2 (by simpa using hk) t
      (by rw [show i + 1 + k = i + (k + 1) by ring]; exact ht)
    simpa using this

lemma zsBound_get (f : ℝ → ℝ) : ∀ (zs : List (ℤ × ℤ)) (i k : ℕ), zsBound f 64 i zs → k < zs.length →
    0 ≤ (zs.getD k (0, 0)).1 ∧ ∀ t ∈ Set.Icc (((i + k : ℕ) : ℝ) / 64) ((((i + k : ℕ) : ℝ) + 1) / 64),
      vz (zs.getD k (0, 0)).1 ≤ f t ∧ f t ≤ vz (zs.getD k (0, 0)).2
  | [], _, k, _, hk => absurd hk (Nat.not_lt_zero k)
  | (zl, zh) :: zs, i, 0, h, _ => by
    obtain ⟨⟨h0, h1⟩, _⟩ := h
    refine ⟨by simpa using h0, fun t ht => ?_⟩
    have := h1 t (by simpa using ht)
    simpa using this
  | (zl, zh) :: zs, i, k + 1, h, hk => by
    obtain ⟨_, h2⟩ := h
    have ih := zsBound_get f zs (i + 1) k h2 (by simpa using hk)
    refine ⟨by simpa using ih.1, fun t ht => ?_⟩
    have := ih.2 t (by rw [show i + 1 + k = i + (k + 1) by ring]; exact ht)
    simpa using this

lemma zminB_le (zs : List (ℤ × ℤ)) : ∀ (n i k : ℕ), k ≤ n → zminB zs i n ≤ (zs.getD (i + k) (0, 0)).1
  | 0, i, k, hk => by
    have : k = 0 := by omega
    subst this; simp [zminB]
  | n + 1, i, 0, _ => by simp only [zminB, add_zero]; exact min_le_left _ _
  | n + 1, i, k + 1, hk => by
    simp only [zminB]
    have := zminB_le zs n (i + 1) k (by omega)
    rw [show i + (k + 1) = i + 1 + k by ring]
    exact le_trans (min_le_right _ _) this

lemma le_zmaxB (zs : List (ℤ × ℤ)) : ∀ (n i k : ℕ), k ≤ n → (zs.getD (i + k) (0, 0)).2 ≤ zmaxB zs i n
  | 0, i, k, hk => by
    have : k = 0 := by omega
    subst this; simp [zmaxB]
  | n + 1, i, 0, _ => by simp only [zmaxB, add_zero]; exact le_max_left _ _
  | n + 1, i, k + 1, hk => by
    simp only [zmaxB]
    have := le_zmaxB zs n (i + 1) k (by omega)
    rw [show i + (k + 1) = i + 1 + k by ring]
    exact le_trans this (le_max_right _ _)

lemma blocksCover_le : ∀ (bs : List (ℕ × ℕ × ℕ)) (s stop : ℕ), blocksCover s stop bs = true → s ≤ stop
  | [], s, stop, h => by simp [blocksCover] at h; omega
  | (s', len, G) :: bs, s, stop, h => by
    simp only [blocksCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have := blocksCover_le bs (s + len) stop h.2
    omega

lemma blocksCover_sound : ∀ (bs : List (ℕ × ℕ × ℕ)) (s stop : ℕ), blocksCover s stop bs = true →
    ∀ j, s ≤ j → j < stop → ∃ s' len G, (s', len, G) ∈ bs ∧ s' ≤ j ∧ j < s' + len ∧ s' + len ≤ stop
  | [], s, stop, h, j, h1, h2 => by simp [blocksCover] at h; omega
  | (s', len, G) :: bs, s, stop, h, j, h1, h2 => by
    simp only [blocksCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hs, _⟩, hrest⟩ := h
    have hle := blocksCover_le bs (s + len) stop hrest
    rcases lt_or_ge j (s + len) with hj | hj
    · exact ⟨s', len, G, List.mem_cons_self .., by omega, by omega, by omega⟩
    · obtain ⟨s'', len', G', hm, ha, hb, hc⟩ := blocksCover_sound bs (s + len) stop hrest j hj h2
      exact ⟨s'', len', G', List.mem_cons_of_mem _ hm, ha, hb, hc⟩

/-! ### the configuration vectors -/

lemma mkVec_length (f : ℕ → ℤ) : ∀ (n i : ℕ), (mkVec f i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp only [mkVec, List.length_cons, mkVec_length f n (i + 1)]

lemma sumZ_mkVec (g : ℕ → ℝ) (f : ℕ → ℤ) : ∀ (n i : ℕ),
    sumZ g i (mkVec f i n) = ∑ k ∈ Finset.range n, ((f (i + k) : ℤ) : ℝ) * g (i + k)
  | 0, i => by simp [mkVec, sumZ]
  | n + 1, i => by
    show ((f i : ℤ) : ℝ) * g i + sumZ g (i + 1) (mkVec f (i + 1) n) = _
    rw [sumZ_mkVec g f n (i + 1), Finset.sum_range_succ']
    have hs : ∑ k ∈ Finset.range n, ((f (i + 1 + k) : ℤ) : ℝ) * g (i + 1 + k) =
        ∑ k ∈ Finset.range n, ((f (i + (k + 1)) : ℤ) : ℝ) * g (i + (k + 1)) :=
      Finset.sum_congr rfl (fun k _ => by rw [show i + 1 + k = i + (k + 1) by ring])
    rw [hs, add_zero]
    ring

lemma sumZ_vec64 (ξ : ℝ) (f : ℕ → ℤ) :
    sumZ (wP ξ) 0 (mkVec f 0 64) = ∑ k ∈ Finset.range 64, ((f k : ℤ) : ℝ) * wP ξ k := by
  rw [sumZ_mkVec]; simp only [zero_add]

lemma blk_int (s len : ℕ) (zE : ℤ) (lo1 lo2 : List ℤ) (i : ℕ) :
    (i < s + len → blkCoef s len zE lo1 lo2 i ≤ 2 * zE * lo1.getD i 0) ∧
    (s ≤ i → blkCoef s len zE lo1 lo2 i ≤ D * lo2.getD i 0) := by
  unfold blkCoef
  constructor
  · intro hi
    split_ifs with h1 h2 <;> first | exact le_refl _ | exact min_le_left _ _ | omega
  · intro hi
    split_ifs with h1 h2 <;> first | exact le_refl _ | exact min_le_right _ _ | omega

lemma scl_int (j : ℕ) (lo1 : List ℤ) (M : ℤ) (i : ℕ) :
    (i ≤ j → sclCoef j lo1 M i ≤ 2 * D * lo1.getD i 0) ∧ (j ≤ i → sclCoef j lo1 M i ≤ 2 * D * (-M)) := by
  have hD : (0 : ℤ) ≤ 2 * D := by norm_num [D]
  unfold sclCoef
  constructor
  · intro hi
    split_ifs with h1 h2 <;>
      first | exact le_refl _ | (subst h2; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hD) | omega
  · intro hi
    split_ifs with h1 h2 <;>
      first | exact le_refl _ | (subst h2; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hD) | omega

lemma vz_mul_vz (u v : ℤ) : ((2 * u * v : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * (vz u * vz v) := by
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  unfold vz; push_cast; field_simp
  try ring

lemma vz_half (v : ℤ) : ((D * v : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * (vz v / 2) := by
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  unfold vz; push_cast; field_simp
  try ring

lemma vz_2D (v : ℤ) : ((2 * D * v : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * vz v := by
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  unfold vz; push_cast; field_simp
  try ring

lemma mem_expVecs_blk (cl : BCell2) {s len G : ℕ} (hb : (s, len, G) ∈ cl.blocks) :
    (blkC s len (zhullB cl.zs s len).1 cl.lo1 cl.lo2, G) ∈ expVecs 64 2 cl ∧
    (blkC s len (zhullB cl.zs s len).2 cl.lo1 cl.lo2, G) ∈ expVecs 64 2 cl := by
  unfold expVecs
  constructor
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨(s, len, G), hb, by simp⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨(s, len, G), hb, by simp⟩)

lemma mem_expVecs_scl (cl : BCell2) {r : ℕ} (hr : r < 2) :
    (sclC2 64 (64 - 2 + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0) ∈ expVecs 64 2 cl := by
  unfold expVecs
  exact List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)

/-! ### g6 + g7: the PROFILE-GENERIC core (any `C²` profile `g` that is `≥ 0`, decreasing, `g(1) = 0`, `g' ≤ 0` on `[0,1]`; any
`b ∈ [0,1]`), then its instance for the outer profile in the `a`-form. The same core serves the hat form of wDH (`b = 1/a`,
`ĝ = a·g`, `h_z(g) = h_{az}(ĝ)/a²`) and, at `z = g(0)` (`t_z = 0`), Lemma C (`lemmaC_of_hub`). -/

/-- `G₁'' = (1 − bt) g'' − 2b g'` for a profile `(g, g', g'')` -/
noncomputable def G1g (g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ := (1 - b * t) * g2 t - 2 * (b * g1 t)

/-- `G₂'' = (1 − bt)(g'² + g g'') − 2b g g'` -/
noncomputable def G2g (g g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ :=
  (1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))

/-- on `[t_z, 1]`: `G₂'' ≥ (1 − bt) g g'' ≥ −z M` (`0 ≤ g ≤ z`, `g' ≤ 0`, `0 ≤ b ≤ 1`) -/
lemma G2_lower_g (g g1 g2 : ℝ → ℝ) {b z M t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg0 : 0 ≤ g t) (hgz : g t ≤ z) (hg1 : g1 t ≤ 0) (hM : |(1 - b * t) * g2 t| ≤ M) : -(z * M) ≤ G2g g g1 g2 b t := by
  have hbt : b * t ≤ 1 := by nlinarith
  have h1bt : 0 ≤ 1 - b * t := by linarith
  have k1 : 0 ≤ (1 - b * t) * (g1 t * g1 t) := mul_nonneg h1bt (mul_self_nonneg _)
  have k2 : 0 ≤ -(2 * (b * (g t * g1 t))) := by
    have := mul_nonneg (mul_nonneg hb0 hg0) (neg_nonneg.2 hg1); linarith
  have k3 : -M ≤ (1 - b * t) * g2 t := (abs_le.1 hM).1
  have k4 : g t * (-M) ≤ g t * ((1 - b * t) * g2 t) := mul_le_mul_of_nonneg_left k3 hg0
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM
  have k5 : z * (-M) ≤ g t * (-M) := by
    have := mul_le_mul_of_nonneg_right hgz hM0; linarith
  have hG : G2g g g1 g2 b t = (1 - b * t) * (g1 t * g1 t) + g t * ((1 - b * t) * g2 t) - 2 * (b * (g t * g1 t)) := by
    unfold G2g; ring
  rw [hG]
  linarith

/-- THE CORE: one `a`-subcell (kernel structure facts + per-piece real bounds) ⇒ the Huber inequality for `ξ ≥ 3` -/
theorem hub_core (g g1 g2 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (hanti : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ g u ∧ g u ≤ g s) (hgone : g 1 = 0)
    (hg1np : ∀ t ∈ Set.Icc (0 : ℝ) 1, g1 t ≤ 0) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (cl : BCell2)
    (h5 : blocksCover 0 (64 - 2) cl.blocks = true) (h6 : cl.vecs = expVecs 64 2 cl)
    (h7 : cl.vecs.all (fun (c, G) => vecTail 64 G c) = true) (hl1 : cl.lo1.length = 64)
    (hA1 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), vz (cl.lo1.getD i 0) ≤ G1g g1 g2 b t)
    (hB2 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), vz (cl.lo2.getD i 0) / 2 ≤ G2g g g1 g2 b t)
    (hZ : ∀ k : ℕ, k < 64 → ∀ t ∈ Set.Icc ((k : ℝ) / 64) (((k : ℝ) + 1) / 64),
      vz (cl.zs.getD k (0, 0)).1 ≤ g t ∧ g t ≤ vz (cl.zs.getD k (0, 0)).2)
    (hM : ∀ r : ℕ, r < 2 → ∀ t ∈ Set.Icc (((64 - 2 + r : ℕ) : ℝ) / 64) 1, |(1 - b * t) * g2 t| ≤ vz (cl.Ms.getD r 0))
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g' : ℕ, g' < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g' : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (z : ℝ) (hz : 0 < z) (hzg : z ≤ g 0) (ξ : ℝ) (hξ : 3 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) := by
  have hξ0 : 0 < ξ := by linarith
  have hD := D_pos
  have hK : (0 : ℝ) < 2 * (D : ℝ) ^ 2 := mul_pos two_pos (pow_pos hD 2)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hc1 : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have cG1 : Continuous (G1g g1 g2 b) := by unfold G1g; fun_prop
  have cG2 : Continuous (G2g g g1 g2 b) := by unfold G2g; fun_prop
  -- vector positivity (g2 + g4)
  have vpos : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → v.length = 64 → 0 ≤ sumZ (wP ξ) 0 v := by
    intro v G hv hlen
    have ht : vecTail 64 G v = true := List.all_eq_true.1 h7 (v, G) hv
    refine vec_pos v G ht (fun g' hg' => ?_) ξ hξ
    obtain ⟨wu, w1, w2, w3⟩ := hcen v G hv g' hg'
    exact ⟨wu, w1, by rw [hlen, w2], w3⟩
  -- t_z by the intermediate value theorem
  have hzI : z ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hgone]; exact hz.le, hzg⟩
  obtain ⟨T, ⟨hT0, hT1⟩, hgT⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hgc.continuousOn hzI
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t := fun t ht => by
    rw [← hgT]; exact (hanti t T ht.1 ht.2 hT1).2
  have hge : ∀ t ∈ Set.Icc T 1, g t ≤ z := fun t ht => by
    rw [← hgT]; exact (hanti T t hT0 ht.1 ht.2).2
  -- S1: the Huber identity
  have hI := WDG234S1.huber_I g g1 g2 hg hg1 hc2 b z T ξ hξ0.ne' hT0 hT1 hgT hle hge hgone
  have hI' : ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - Real.cos (ξ * t))) +
        ∫ t in T..1, G2g g g1 g2 b t * (1 - Real.cos (ξ * t)) := hI
  -- the piece of t_z
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = min ⌊T * 64⌋₊ 63 := ⟨_, rfl⟩
  have hj : j < 64 := by rw [hjdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hjT : (j : ℝ) / 64 ≤ T := by
    have h1' : (j : ℝ) ≤ ⌊T * 64⌋₊ := by rw [hjdef]; exact_mod_cast min_le_left _ _
    have h2' : (⌊T * 64⌋₊ : ℝ) ≤ T * 64 := Nat.floor_le (mul_nonneg hT0 (by norm_num))
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hTj : T ≤ ((j : ℝ) + 1) / 64 := by
    rcases le_or_gt ⌊T * 64⌋₊ 63 with h | h
    · have hj' : j = ⌊T * 64⌋₊ := by rw [hjdef]; exact min_eq_left h
      have := Nat.lt_floor_add_one (T * 64)
      rw [le_div_iff₀ (by norm_num), hj']; linarith
    · have hj' : j = 63 := by rw [hjdef]; exact min_eq_right h.le
      rw [hj']; norm_num; linarith
  have hzT := hZ j hj T ⟨hjT, hTj⟩
  rw [hgT] at hzT
  have hz0 : 0 ≤ z := hz.le
  -- final step: ξ² ∫ ≥ Σ c_i w_i ≥ 0
  suffices hS : ∃ c : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range 64, c i * wP ξ i ∧ ∑ i ∈ Finset.range 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - Real.cos (ξ * t))) + ∫ t in T..1, G2g g g1 g2 b t * (1 - Real.cos (ξ * t)) by
    obtain ⟨c, hc0, hc1'⟩ := hS
    have hpos : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) := by
      rw [hI']; linarith
    have hξ2 : 0 < ξ ^ 2 := pow_pos hξ0 2
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpos) hξ2
  rcases lt_or_ge j 62 with hj62 | hj62
  · -- BLOCK configurations (concavity in z: convex combination of the two z-end vectors)
    obtain ⟨s, len, G, hbm, hsj, hjs, hse⟩ := blocksCover_sound cl.blocks 0 (64 - 2) h5 j (Nat.zero_le j) (by omega)
    obtain ⟨zl, hzl⟩ : ∃ zl : ℤ, zl = (zhullB cl.zs s len).1 := ⟨_, rfl⟩
    obtain ⟨zh, hzh⟩ : ∃ zh : ℤ, zh = (zhullB cl.zs s len).2 := ⟨_, rfl⟩
    have hzl1 : zl ≤ (cl.zs.getD j (0, 0)).1 := by
      have := zminB_le cl.zs (len - 1) s (j - s) (by omega)
      rw [show s + (j - s) = j by omega] at this; rw [hzl]; exact this
    have hzh1 : (cl.zs.getD j (0, 0)).2 ≤ zh := by
      have := le_zmaxB cl.zs (len - 1) s (j - s) (by omega)
      rw [show s + (j - s) = j by omega] at this; rw [hzh]; exact this
    have hzlz : vz zl ≤ z := le_trans (vz_le hzl1) hzT.1
    have hzzh : z ≤ vz zh := le_trans hzT.2 (vz_le hzh1)
    obtain ⟨lam, hl0, hl1', hzlam⟩ : ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ z = (1 - lam) * vz zl + lam * vz zh := by
      rcases eq_or_lt_of_le (le_trans hzlz hzzh) with h | h
      · exact ⟨0, le_refl _, zero_le_one, by linarith⟩
      · have hne : vz zh - vz zl ≠ 0 := by linarith
        obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (z - vz zl) / (vz zh - vz zl) := ⟨_, rfl⟩
        have hw2 : w * (vz zh - vz zl) = z - vz zl := by rw [hw]; exact div_mul_cancel₀ _ hne
        refine ⟨w, by rw [hw]; exact div_nonneg (by linarith) (by linarith),
          by rw [hw]; exact (div_le_one (by linarith)).2 (by linarith), by linarith⟩
    obtain ⟨hml, hmh⟩ := mem_expVecs_blk cl hbm
    rw [← h6, ← hzl] at hml
    rw [← h6, ← hzh] at hmh
    have hlenl : (blkC s len zl cl.lo1 cl.lo2).length = 64 := by
      unfold blkC; rw [mkVec_length, hl1]
    have hlenh : (blkC s len zh cl.lo1 cl.lo2).length = 64 := by
      unfold blkC; rw [mkVec_length, hl1]
    have Vl := vpos _ _ hml hlenl
    have Vh := vpos _ _ hmh hlenh
    have el : blkC s len zl cl.lo1 cl.lo2 = mkVec (blkCoef s len zl cl.lo1 cl.lo2) 0 64 := by
      unfold blkC; rw [hl1]
    have eh : blkC s len zh cl.lo1 cl.lo2 = mkVec (blkCoef s len zh cl.lo1 cl.lo2) 0 64 := by
      unfold blkC; rw [hl1]
    rw [el, sumZ_vec64] at Vl
    rw [eh, sumZ_vec64] at Vh
    obtain ⟨vl, hvl⟩ : ∃ f : ℕ → ℝ, f = fun i => ((blkCoef s len zl cl.lo1 cl.lo2 i : ℤ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨vh, hvh⟩ : ∃ f : ℕ → ℝ, f = fun i => ((blkCoef s len zh cl.lo1 cl.lo2 i : ℤ) : ℝ) := ⟨_, rfl⟩
    have Vl' : 0 ≤ ∑ i ∈ Finset.range 64, vl i * wP ξ i := by rw [hvl]; exact Vl
    have Vh' : 0 ≤ ∑ i ∈ Finset.range 64, vh i * wP ξ i := by rw [hvh]; exact Vh
    refine ⟨fun i => ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2), ?_, ?_⟩
    · have hsum : ∑ i ∈ Finset.range 64, (((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2)) * wP ξ i =
          (1 - lam) / (2 * (D : ℝ) ^ 2) * (∑ i ∈ Finset.range 64, vl i * wP ξ i) +
            lam / (2 * (D : ℝ) ^ 2) * (∑ i ∈ Finset.range 64, vh i * wP ξ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]
      exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hK.le) Vl') (mul_nonneg (div_nonneg hl0 hK.le) Vh')
    · have bl1 : ∀ i, i < s + len → vl i ≤ 2 * (D : ℝ) ^ 2 * (vz zl * vz (cl.lo1.getD i 0)) := by
        intro i hi; simp only [hvl]; rw [← vz_mul_vz]; exact_mod_cast (blk_int s len zl cl.lo1 cl.lo2 i).1 hi
      have bh1 : ∀ i, i < s + len → vh i ≤ 2 * (D : ℝ) ^ 2 * (vz zh * vz (cl.lo1.getD i 0)) := by
        intro i hi; simp only [hvh]; rw [← vz_mul_vz]; exact_mod_cast (blk_int s len zh cl.lo1 cl.lo2 i).1 hi
      have bl2 : ∀ i, s ≤ i → vl i ≤ 2 * (D : ℝ) ^ 2 * (vz (cl.lo2.getD i 0) / 2) := by
        intro i hi; simp only [hvl]; rw [← vz_half]; exact_mod_cast (blk_int s len zl cl.lo1 cl.lo2 i).2 hi
      have bh2 : ∀ i, s ≤ i → vh i ≤ 2 * (D : ℝ) ^ 2 * (vz (cl.lo2.getD i 0) / 2) := by
        intro i hi; simp only [hvh]; rw [← vz_half]; exact_mod_cast (blk_int s len zh cl.lo1 cl.lo2 i).2 hi
      have cA : ∀ i, i < s + len → ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2) ≤ z * vz (cl.lo1.getD i 0) := by
        intro i hi
        rw [div_le_iff₀ hK, hzlam]
        have := add_le_add (mul_le_mul_of_nonneg_left (bl1 i hi) (by linarith : (0 : ℝ) ≤ 1 - lam))
          (mul_le_mul_of_nonneg_left (bh1 i hi) hl0)
        linarith
      have cB : ∀ i, s ≤ i → ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2) ≤ vz (cl.lo2.getD i 0) / 2 := by
        intro i hi
        rw [div_le_iff₀ hK]
        have := add_le_add (mul_le_mul_of_nonneg_left (bl2 i hi) (by linarith : (0 : ℝ) ≤ 1 - lam))
          (mul_le_mul_of_nonneg_left (bh2 i hi) hl0)
        linarith
      exact master (G1g g1 g2 b) (G2g g g1 g2 b) cG1 cG2 ξ z T hz0 j hj hjT hTj
        (fun i => vz (cl.lo1.getD i 0)) (fun i => vz (cl.lo2.getD i 0) / 2)
        (fun i => ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2))
        (fun i hi t ht => hA1 i (by omega) t ht)
        (fun t ht => hA1 j hj t ⟨ht.1, le_trans ht.2 hTj⟩)
        (fun t ht => hB2 j hj t ⟨le_trans hjT ht.1, ht.2⟩)
        (fun i _ hi t ht => hB2 i hi t ht)
        (fun i hi => cA i (by omega)) (cA j (by omega)) (cB j hsj) (fun i hi _ => cB i (by omega))
  · -- SCALED last pieces j ∈ {62, 63}
    obtain ⟨r, hr, hjr⟩ : ∃ r, r < 2 ∧ j = 64 - 2 + r := ⟨j - 62, by omega, by omega⟩
    obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = cl.Ms.getD r 0 := ⟨_, rfl⟩
    have hMj : ∀ t ∈ Set.Icc ((j : ℝ) / 64) 1, |(1 - b * t) * g2 t| ≤ vz M := by
      have := hM r hr
      rw [← hjr, ← hMdef] at this; exact this
    have hmem := mem_expVecs_scl cl hr
    rw [← h6, ← hjr, ← hMdef] at hmem
    have hlen : (sclC2 64 j cl.lo1 M).length = 64 := mkVec_length _ 64 0
    have Vs := vpos _ _ hmem hlen
    unfold sclC2 at Vs
    rw [sumZ_vec64] at Vs
    obtain ⟨sv, hsv⟩ : ∃ f : ℕ → ℝ, f = fun i => ((sclCoef j cl.lo1 M i : ℤ) : ℝ) := ⟨_, rfl⟩
    have Vs' : 0 ≤ ∑ i ∈ Finset.range 64, sv i * wP ξ i := by rw [hsv]; exact Vs
    -- G₂'' ≥ −zM on [T, 1]
    have hG2 : ∀ t ∈ Set.Icc T 1, -(z * vz M) ≤ G2g g g1 g2 b t := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans hT0 ht.1
      exact G2_lower_g g g1 g2 hb0 hb1 ht0 ht.2 (hanti 0 t le_rfl ht0 ht.2).1 (hge t ht) (hg1np t ⟨ht0, ht.2⟩)
        (hMj t ⟨le_trans hjT ht.1, ht.2⟩)
    refine ⟨fun i => z * sv i / (2 * (D : ℝ) ^ 2), ?_, ?_⟩
    · have hsum : ∑ i ∈ Finset.range 64, (z * sv i / (2 * (D : ℝ) ^ 2)) * wP ξ i =
          z / (2 * (D : ℝ) ^ 2) * (∑ i ∈ Finset.range 64, sv i * wP ξ i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]
      exact mul_nonneg (div_nonneg hz0 hK.le) Vs'
    · have s1 : ∀ i, i ≤ j → sv i ≤ 2 * (D : ℝ) ^ 2 * vz (cl.lo1.getD i 0) := by
        intro i hi; simp only [hsv]; rw [← vz_2D]; exact_mod_cast (scl_int j cl.lo1 M i).1 hi
      have s2 : ∀ i, j ≤ i → sv i ≤ 2 * (D : ℝ) ^ 2 * (-vz M) := by
        intro i hi
        have h' := (scl_int j cl.lo1 M i).2 hi
        have e' : ((2 * D * (-M) : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * (-vz M) := by
          rw [vz_2D, vz_neg]
        simp only [hsv]; rw [← e']; exact_mod_cast h'
      have cA : ∀ i, i ≤ j → z * sv i / (2 * (D : ℝ) ^ 2) ≤ z * vz (cl.lo1.getD i 0) := by
        intro i hi
        rw [div_le_iff₀ hK]
        have := mul_le_mul_of_nonneg_left (s1 i hi) hz0
        linarith
      have cB : ∀ i, j ≤ i → z * sv i / (2 * (D : ℝ) ^ 2) ≤ -(z * vz M) := by
        intro i hi
        rw [div_le_iff₀ hK]
        have := mul_le_mul_of_nonneg_left (s2 i hi) hz0
        linarith
      exact master (G1g g1 g2 b) (G2g g g1 g2 b) cG1 cG2 ξ z T hz0 j hj hjT hTj
        (fun i => vz (cl.lo1.getD i 0)) (fun _ => -(z * vz M)) (fun i => z * sv i / (2 * (D : ℝ) ^ 2))
        (fun i hi t ht => hA1 i (by omega) t ht)
        (fun t ht => hA1 j hj t ⟨ht.1, le_trans ht.2 hTj⟩)
        (fun t ht => hG2 t ⟨ht.1, le_trans ht.2 (by
          have : (j : ℝ) + 1 ≤ 64 := by exact_mod_cast Nat.succ_le_of_lt hj
          linarith)⟩)
        (fun i hij hi t ht => hG2 t ⟨by
            have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hij
            have h1' : ((j : ℝ) + 1) / 64 ≤ (i : ℝ) / 64 := by linarith
            linarith [ht.1],
          by
            have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast Nat.succ_le_of_lt hi
            linarith [ht.2]⟩)
        (fun i hi => cA i hi.le) (cA j le_rfl) (cB j le_rfl) (fun i hi _ => cB i hi.le)

/-- the Huber inequality at one `(m, a, z, ξ)` (= `WDG234HB.HcosP`, written out with `WDG234LC.gprof`) -/
def HubCos (m : ℕ) (a z ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
    (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
      Real.cos (ξ * t)

/-- `t_z = 0` slice: the Huber inequality at the top level `z = g(0)` IS Lemma C (`I_{g(0)} = ½ I_LemmaC`) -/
theorem lemmaC_of_hub (m : ℕ) (hm : 0 < m) (a ξ : ℝ) (ha : 0 < a) (h : HubCos m a (WDG234LC.gprof m a 0) ξ) :
    WDG234LC.LemmaCcos m a ξ := by
  unfold HubCos at h
  unfold WDG234LC.LemmaCcos
  have e : ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ WDG234LC.gprof m a 0 then WDG234LC.gprof m a t ^ 2 / 2
        else WDG234LC.gprof m a 0 * WDG234LC.gprof m a t - WDG234LC.gprof m a 0 ^ 2 / 2) * Real.cos (ξ * t) =
      ∫ t in (0 : ℝ)..1, (1 / 2) * (WDG234LC.Fprof m a t * Real.cos (ξ * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hle := (WDG234LC.gprof_anti hm ha le_rfl ht.1 ht.2).2
    simp only [if_pos hle, WDG234LC.Fprof]
    ring
  rw [e, intervalIntegral.integral_const_mul] at h
  linarith

/-- the `a`-form instance: per-subcell kernel checks ⇒ the Huber inequality on the subcell, every `ξ ≥ 3` -/
theorem bcell2_sound (cl : BCell2) (hpre : bcell2Pre 64 2 cl = true)
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (hA : 0 < vz cl.A.lo) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 → ∀ ξ : ℝ, 3 ≤ ξ →
      HubCos m a z ξ := by
  intro m hm a ha z hz hzg ξ hξ
  have ha0 : 0 < a := lt_of_lt_of_le hA ha.1
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (m : ℝ) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; linarith
  have hE : Ebox.mem e := by rw [he]; exact memE m hm
  have hB : Bbox.mem b := by rw [hb]; exact memB m hm
  unfold bcell2Pre at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hpre
  obtain ⟨hl1, hb1'⟩ := los1OK_sound ha0 ha hE hB cl.lo1 0 h1
  obtain ⟨hl2, hb2'⟩ := losOK_sound ha0 ha hE hB cl.lo2 0 h2
  obtain ⟨hl3, hb3'⟩ := zsOK_sound ha0 ha hE hB cl.zs 0 h3
  simp only [zero_add] at hl1 hl2 hl3
  have hg_eq : ∀ t, WDG234LC.gprof m a t = ggf a e t := fun t => by rw [he]; exact gprof_eq m hm0 ha0 t
  have hanti : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ ggf a e u ∧ ggf a e u ≤ ggf a e s := by
    intro s u hs hsu hu
    have := WDG234LC.gprof_anti hm0 ha0 hs hsu hu
    rw [hg_eq, hg_eq] at this
    exact this
  have hg1 : ggf a e 1 = 0 := by simp [ggf, nnf, Rr_one]
  have hA1 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo1.getD i 0) ≤ G1g (g1f a e) (g2f a e) b t := by
    intro i hi t ht
    exact losBound_get _ cl.lo1 0 i hb1' (by omega) t (by simpa using ht)
  have hB2 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo2.getD i 0) / 2 ≤ G2g (ggf a e) (g1f a e) (g2f a e) b t := by
    intro i hi t ht
    have := losBound_get _ cl.lo2 0 i hb2' (by omega) t (by simpa using ht)
    have hF : F2f a e b t = 2 * G2g (ggf a e) (g1f a e) (g2f a e) b t := by unfold F2f G2g; ring
    rw [hF] at this; linarith
  have hZ : ∀ k : ℕ, k < 64 → ∀ t ∈ Set.Icc ((k : ℝ) / 64) (((k : ℝ) + 1) / 64),
      vz (cl.zs.getD k (0, 0)).1 ≤ ggf a e t ∧ ggf a e t ≤ vz (cl.zs.getD k (0, 0)).2 := by
    intro k hk t ht
    exact (zsBound_get _ cl.zs 0 k hb3' (by omega)).2 t (by simpa using ht)
  have hM : ∀ r : ℕ, r < 2 → ∀ t ∈ Set.Icc (((64 - 2 + r : ℕ) : ℝ) / 64) 1,
      |(1 - b * t) * g2f a e t| ≤ vz (cl.Ms.getD r 0) := by
    intro r hr
    exact MOK_sound ha0 ha hE hB (64 - 2 + r) (cl.Ms.getD r 0) (List.all_eq_true.1 h4 r (List.mem_range.2 hr))
  have hcore := hub_core (ggf a e) (g1f a e) (g2f a e) (hd_g ha0 e) (hd_g1 ha0 e) (cont_g2 ha0 e) hanti hg1
    (fun t ht => g1f_nonpos ha0 he0 ht.1 ht.2) b hb0 hb1 cl h5 h6 h7 hl1 hA1 hB2 hZ hM hcen z hz
    (by rw [← hg_eq 0]; exact hzg) ξ hξ
  have hgoal : (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
        Real.cos (ξ * t)) = (fun t => (1 - b * t) * WDG234S1.hub z (ggf a e t) * Real.cos (ξ * t)) := by
    funext t; rw [hg_eq t, hb]; rfl
  unfold HubCos
  rw [hgoal]
  exact hcore

/-! ### g8: centre ranges, the cell list, the `a`-covering -/

lemma ixIv_mem (g : ℕ) : (ixIv g).mem ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹) := by
  have hq : (0 : ℤ) < 13 + 2 * (g : ℤ) := by positivity
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  have hq0 : (13 + 2 * (g : ℝ)) ≠ 0 := by positivity
  have e : (((4 * D : ℤ)) : ℝ) / (((13 + 2 * (g : ℤ) : ℤ) : ℝ) * D) = ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹) := by
    push_cast; field_simp
    try ring
  unfold ixIv Iz.mem
  exact ⟨by rw [← e]; exact ediv_le _ _ hq, by rw [← e]; exact le_cdiv _ _ hq⟩

lemma ix2Iv_mem (g : ℕ) : (ix2Iv g).mem ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹ ^ 2) := by
  have hq : (0 : ℤ) < (13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ)) := by positivity
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  have hq0 : (13 + 2 * (g : ℝ)) ≠ 0 := by positivity
  have e : (((16 * D : ℤ)) : ℝ) / ((((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ)) : ℤ) : ℝ) * D) =
      ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹ ^ 2) := by
    push_cast; field_simp
    try ring
  unfold ix2Iv Iz.mem
  exact ⟨by rw [← e]; exact ediv_le _ _ hq, by rw [← e]; exact le_cdiv _ _ hq⟩

lemma bandCentres2_sound (cells : List BCell2) (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256)))
    (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → bandCentres2 64 2 cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * (g + j) : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        wuCells2 64 (g + j) cells wu = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [bandCentres2, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · simp only [Nat.add_zero]
      have hx : (0 : ℝ) < ((13 + 2 * g : ℕ) : ℝ) / 4 := by positivity
      have ex : ((13 + 2 * g : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by push_cast; ring
      have hc' := hc
      have hs' := hs
      rw [ex] at hc' hs'
      have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_one
      have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_zero
      obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
      have h0c' : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_one
      have h0s' : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_zero
      refine ⟨wuRow 64 (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s 64 (Iz.c 1) (Iz.pt 0)), ?_, ?_, h1⟩
      · exact wuRow_sound hx (ixIv_mem g) (ix2Iv_mem g) _ 0 _ _ h0c' h0s' hrow
      · rw [wuRow_length, hlen]
    · have hr := rot_sound hc hs hz1 hz2
      have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
      rw [e] at hr
      rcases hrr : rot c s zc zs with ⟨c', s'⟩
      rw [hrr] at hr h2
      simp only at h2
      have ih := bandCentres2_sound cells zc zs hz1 hz2 K (g + 1) c' s' hr.1 hr.2 h2 j (by omega)
      rw [show g + 1 + j = g + (j + 1) by ring] at ih
      exact ih

lemma range_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (cells : List BCell2) (k g0 : ℕ)
    (h : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * g0) with
      | (zc, zs), (c, s) => bandCentres2 64 2 cells zc zs k g0 c s) = true) :
    ∀ g, g0 ≤ g → g < g0 + k → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g cells wu = true := by
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 (13 + 2 * g0)
  rw [show (((13 + 2 * g0 : ℕ) : ℝ)) * (1 / 256) = ((13 + 2 * g0 : ℕ) : ℝ) / 256 by ring] at h13
  rcases hrz : rot z0c z0s z0c z0s with ⟨zc, zs⟩
  rcases hzp : zpow z0c z0s (13 + 2 * g0) with ⟨c0, s0⟩
  rw [hrz] at hz
  rw [hzp] at h13
  rw [hrz, hzp] at h
  simp only at h
  intro g hg1 hg2
  obtain ⟨wu, hw1, hw2, hw3⟩ := bandCentres2_sound cells zc zs hz.1 hz.2 k g0 c0 s0 h13.1 h13.2 h (g - g0) (by omega)
  rw [show g0 + (g - g0) = g by omega] at hw1 hw3
  exact ⟨wu, hw1, hw2, hw3⟩

lemma centre_of_wuCells (cells : List BCell2) (cl : BCell2) (hcl : cl ∈ cells) (g : ℕ) (wu : List (Iz × Iz))
    (h : wuCells2 64 g cells wu = true) : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → g < G → vecOK 64 v wu = true := by
  intro v G hv hg
  unfold wuCells2 at h
  have h1 := List.all_eq_true.1 h cl hcl
  unfold cell2CentreOK at h1
  have h2 := List.all_eq_true.1 h1 (v, G) hv
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h3 | h3
  · omega
  · exact h3

/-- covering of `[vz p, vz q]` by consecutive subcells -/
def coverOK2 : ℤ → ℤ → List BCell2 → Bool
  | p, q, [] => decide (q < p)
  | p, q, cl :: cls => decide (cl.A.lo ≤ p) && (decide (q ≤ cl.A.hi) || coverOK2 cl.A.hi q cls)

lemma coverOK2_sound : ∀ (cls : List BCell2) (p q : ℤ), coverOK2 p q cls = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ cl ∈ cls, cl.A.mem a
  | [], p, q, h, a, h1, h2 => by
    simp only [coverOK2, decide_eq_true_eq] at h
    have : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | cl :: cls, p, q, h, a, h1, h2 => by
    simp only [coverOK2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    rcases le_or_gt a (vz cl.A.hi) with ha | ha
    · exact ⟨cl, List.mem_cons_self .., le_trans (vz_le hlo) h1, ha⟩
    · rcases hrest with hq | hc
      · exact absurd (le_trans h2 (vz_le hq)) (not_le.2 ha)
      · obtain ⟨cl', hm, hmem⟩ := coverOK2_sound cls cl.A.hi q hc a ha.le h2
        exact ⟨cl', List.mem_cons_of_mem _ hm, hmem⟩

/-- LEAF ASSEMBLY: per-cell checks + centre facts + covering ⇒ the Huber inequality on `[vz p, vz q]`, `ξ ≥ 3` -/
theorem leaf_sound (cells : List BCell2) (hpre : ∀ cl ∈ cells, bcell2Pre 64 2 cl = true)
    (hcen : ∀ cl ∈ cells, ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (hA : ∀ cl ∈ cells, 0 < vz cl.A.lo) (p q : ℤ) (hcov : coverOK2 p q cells = true) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
      ∀ ξ : ℝ, 3 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  obtain ⟨cl, hcl, hmem⟩ := coverOK2_sound cells p q hcov a h1 h2
  exact bcell2_sound cl (hpre cl hcl) (hcen cl hcl) (hA cl hcl) m hm a hmem z hz hzg ξ hξ

end WDG234HQ

/-! ## Leaf data and kernel checks: a ∈ [2129 / 3000, 1509 / 2000] (2 subcells, centres 0..60 shared by all subcells; data wDB run 15) -/

namespace WDG234HQ
open WDJ234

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

lemma vz_pos_of {u : ℤ} (h : 0 < u) : 0 < vz u := div_pos (by exact_mod_cast h) D_pos

-- subcell a ∈ [2129/3000, 1757/2400]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 13091039377642545130), (Int.ofNat 13504553890628200913)⟩, [(Int.negSucc 28823380047276539903), (Int.negSucc 27604968423037075455), (Int.negSucc 26347258369944846335), (Int.negSucc 25053678378359455743), (Int.negSucc 23727899712589660159), (Int.negSucc 22373794091892735999), (Int.negSucc 20995388634187169791), (Int.negSucc 19596819139575939071), (Int.negSucc 18182282809803014143), (Int.negSucc 16755991475623297023), (Int.negSucc 15322126342779043839), (Int.negSucc 13884795170655830015), (Int.negSucc 12447992674747678719), (Int.negSucc 11015564801035206655), (Int.negSucc 9591177365594046463), (Int.negSucc 8178289393887346687), (Int.negSucc 6780131338100932607), (Int.negSucc 5399688205370916863), (Int.negSucc 4039687496676671487), (Int.negSucc 2702591743513067519), (Int.negSucc 1390595335000162303), (Int.negSucc 105625256684683263), (Int.ofNat 1150654689285505024), (Int.ofNat 2376836643366633472), (Int.ofNat 3571758900925431808), (Int.ofNat 4734494048113393664), (Int.ofNat 5864335475602358272), (Int.ofNat 6960782697698426880), (Int.ofNat 8023525869488177152), (Int.ofNat 9052429855815106560), (Int.ofNat 10047518162078924800), (Int.ofNat 11008956993833533440), (Int.ofNat 11937039668555546624), (Int.ofNat 12832171561632923648), (Int.ofNat 13694855729549148160), (Int.ofNat 14525679318190784512), (Int.ofNat 15325300832161759232), (Int.ofNat 16094438313473081344), (Int.ofNat 16833858453901410304), (Int.ofNat 17544366645529542656), (Int.ofNat 18226797957053677568), (Int.ofNat 18882009010792300544), (Int.ofNat 19510870724694769664), (Int.ofNat 20114261876131495936), (Int.ofNat 20693063438912454656), (Int.ofNat 21248153641742761984), (Int.ofNat 21780403694109458432), (Int.ofNat 22290674125425868800), (Int.ofNat 22779811683998105600), (Int.ofNat 23248646743183589376), (Int.ofNat 23697991164896477184), (Int.ofNat 24128636572611379200), (Int.ofNat 24541352989086973952), (Int.ofNat 24936887796832927744), (Int.ofNat 25315964982816407552), (Int.ofNat 25679284631437836288), (Int.ofNat 26027522633630744576), (Int.ofNat 26361330582088056832), (Int.ofNat 26681335826291359744), (Int.ofNat 26988141662982635520), (Int.ofNat 27282327640855281664), (Int.ofNat 27564449960120287232), (Int.ofNat 27835041950120017920), (Int.ofNat 28094614610024333312)], [(Int.negSucc 30306038571708973055), (Int.negSucc 29027387272046051327), (Int.negSucc 27658367896769265663), (Int.negSucc 26207150527217663999), (Int.negSucc 24682453042945064959), (Int.negSucc 23093441238078062591), (Int.negSucc 21449622947637493759), (Int.negSucc 19760738706680446975), (Int.negSucc 18036651495201439743), (Int.negSucc 16287238054219874303), (Int.negSucc 14522284101781684223), (Int.negSucc 12751385543191822335), (Int.negSucc 10983857474934669311), (Int.negSucc 9228652441195511807), (Int.negSucc 7494289038266859519), (Int.negSucc 5788791589702729727), (Int.negSucc 4119641253669240831), (Int.negSucc 2493738585644072959), (Int.negSucc 917377276838936575), (Int.ofNat 603771470321025024), (Int.ofNat 2064664679552122880), (Int.ofNat 3460884361182707712), (Int.ofNat 4788626317639680000), (Int.ofNat 6044682080527319040), (Int.ofNat 7226415088943497216), (Int.ofNat 8331732205172686848), (Int.ofNat 9359051621515919360), (Int.ofNat 10307268144741220352), (Int.ofNat 11175716762110918656), (Int.ofNat 11964135297060438016), (Int.ofNat 12672626862728413184), (Int.ofNat 13301622718005772288), (Int.ofNat 13843228392339537920), (Int.ofNat 14279464939323129856), (Int.ofNat 14638814986365829120), (Int.ofNat 14922740908964184064), (Int.ofNat 15132863064950439936), (Int.ofNat 15270932652094390272), (Int.ofNat 15338806785465122816), (Int.ofNat 15338425789569826816), (Int.ofNat 15271792663930601472), (Int.ofNat 15140954652339601408), (Int.ofNat 14947986823685603328), (Int.ofNat 14694977556508049408), (Int.ofNat 14384015808546209792), (Int.ofNat 14017180045840220160), (Int.ofNat 13596528703055069184), (Int.ofNat 13124092046497284096), (Int.ofNat 12601865313760313344), (Int.ofNat 12031803007659147264), (Int.ofNat 11415814227852525568), (Int.ofNat 10755758929255333888), (Int.ofNat 10053445004061310976), (Int.ofNat 9310626090823188480), (Int.ofNat 8529000021587132416), (Int.ofNat 7710207825862983680), (Int.ofNat 6855833216922681344), (Int.ofNat 5967402493083123712), (Int.ofNat 5046384793491603456), (Int.ofNat 4094192653703315456), (Int.ofNat 3112182812749332480), (Int.ofNat 2101657228275613696), (Int.ofNat 1063864261735874560), (Int.ofNat 0)], [((Int.ofNat 9354027185062543360), (Int.ofNat 9697817128031223808)), ((Int.ofNat 9344804797158522880), (Int.ofNat 9694506342106005504)), ((Int.ofNat 9329448117684142080), (Int.ofNat 9684579476821770240)), ((Int.ofNat 9307977997615104000), (Int.ofNat 9668052962961784832)), ((Int.ofNat 9280423430514016256), (Int.ofNat 9644954030031503360)), ((Int.ofNat 9246821358585774080), (Int.ofNat 9615320477031464960)), ((Int.ofNat 9207216428501958656), (Int.ofNat 9579200357632835584)), ((Int.ofNat 9161660700634906624), (Int.ofNat 9536651586198044672)), ((Int.ofNat 9110213316197744640), (Int.ofNat 9487741471877496832)), ((Int.ofNat 9052940126988009472), (Int.ofNat 9432546189489733632)), ((Int.ofNat 8989913292969345024), (Int.ofNat 9371150196479623168)), ((Int.ofNat 8921210853194203136), (Int.ofNat 9303645606138347520)), ((Int.ofNat 8846916275536920576), (Int.ofNat 9230131527134740480)), ((Int.ofNat 8767117990874316800), (Int.ofNat 9150713379608854528)), ((Int.ofNat 8681908917267070976), (Int.ofNat 9065502198028304384)), ((Int.ofNat 8591385979342815232), (Int.ofNat 8974613929967747072)), ((Int.ofNat 8495649627729559552), (Int.ofNat 8878168739871195136)), ((Int.ofNat 8394803363471949824), (Int.ofNat 8776290325548236800)), ((Int.ofNat 8288953271289118720), (Int.ofNat 8669105254651920384)), ((Int.ofNat 8178207565616775168), (Int.ofNat 8556742326993551360)), ((Int.ofNat 8062676152570871808), (Int.ofNat 8439331967744344064)), ((Int.ofNat 7942470210617868288), (Int.ofNat 8317005655617568768)), ((Int.ofNat 7817701792233291776), (Int.ofNat 8189895388782657536)), ((Int.ofNat 7688483448209539072), (Int.ofNat 8058133190860079104)), ((Int.ofNat 7554927875988652032), (Int.ofNat 7921850657902952448)), ((Int.ofNat 7417147593060253696), (Int.ofNat 7781178547120373760)), ((Int.ofNat 7275254635458199552), (Int.ofNat 7636246406788808704)), ((Int.ofNat 7129360282094141440), (Int.ofNat 7487182246831456256)), ((Int.ofNat 6979574804206583808), (Int.ofNat 7334112248622743552)), ((Int.ofNat 6826007239875100672), (Int.ofNat 7177160512440893440)), ((Int.ofNat 6668765192542748672), (Int.ofNat 7016448840572076032)), ((Int.ofNat 6507954653177577472), (Int.ofNat 6852096553885106176)), ((Int.ofNat 6343679844445847552), (Int.ofNat 6684220339745980416)), ((Int.ofNat 6176043086326530048), (Int.ofNat 6512934128688562176)), ((Int.ofNat 6005144681522921472), (Int.ofNat 6338348997408718848)), ((Int.ofNat 5831082819664740352), (Int.ofNat 6160573096035090432)), ((Int.ofNat 5653953498857865216), (Int.ofNat 5979711596925026304)), ((Int.ofNat 5473850463356977152), (Int.ofNat 5795866662955646976)), ((Int.ofNat 5290865155867934720), (Int.ofNat 5609137433162547200)), ((Int.ofNat 5105086683456471040), (Int.ofNat 5419620023696097280)), ((Int.ofNat 4916601795737812992), (Int.ofNat 5227407542048522240)), ((Int.ofNat 4725494873921159168), (Int.ofNat 5032590113041809408)), ((Int.ofNat 4531847929970819072), (Int.ofNat 4835254914730950656)), ((Int.ofNat 4335740614407618560), (Int.ofNat 4635486222930673664)), ((Int.ofNat 4137250232096260096), (Int.ofNat 4433365462771826688)), ((Int.ofNat 3936451764793901056), (Int.ofNat 4228971266364669952)), ((Int.ofNat 3733417899637866496), (Int.ofNat 4022379535226896384)), ((Int.ofNat 3528219062901407744), (Int.ofNat 3813663506570412032)), ((Int.ofNat 3320923458077982720), (Int.ofNat 3602893822675124224)), ((Int.ofNat 3111597107790741504), (Int.ofNat 3390138602376658944)), ((Int.ofNat 2900303898671579136), (Int.ofNat 3175463514231799808)), ((Int.ofNat 2687105628840656896), (Int.ofNat 2958931850539565056)), ((Int.ofNat 2472062057483075584), (Int.ofNat 2740604601882378240)), ((Int.ofNat 2255230955834834944), (Int.ofNat 2520540531600130048)), ((Int.ofNat 2036668159494193152), (Int.ofNat 2298796249911918592)), ((Int.ofNat 1816427621286674432), (Int.ofNat 2075426287417032704)), ((Int.ofNat 1594561464918605824), (Int.ofNat 1850483167471861760)), ((Int.ofNat 1371120038479659008), (Int.ofNat 1624017477459509248)), ((Int.ofNat 1146151968079609856), (Int.ofNat 1396077938666897408)), ((Int.ofNat 919704211115999232), (Int.ofNat 1166711474584813568)), ((Int.ofNat 691822109139140608), (Int.ofNat 935963277563789312)), ((Int.ofNat 462549439945375744), (Int.ofNat 703876873691594752)), ((Int.ofNat 231928469016018944), (Int.ofNat 470494185942679552)), ((Int.ofNat 0), (Int.ofNat 235855595280793600))], [(Int.ofNat 359262203905310720), (Int.ofNat 263795568940154880)], [(0, 8, 56), (8, 8, 60), (16, 8, 61), (24, 8, 58), (32, 8, 52), (40, 8, 42), (48, 8, 34), (56, 6, 28)], [26, 24], [([(Int.negSucc 559047737420285582844799130801585258495), (Int.negSucc 535460784135887565464975886290201346047), (Int.negSucc 510206834088206966873029563103024513023), (Int.negSucc 483436598676766594580248017474945023999), (Int.negSucc 455310894394561165958945770321592975359), (Int.negSucc 425998800300076271579778347262302748671), (Int.negSucc 395675704992636341994941351559597916159), (Int.negSucc 364521289629580484842197634395423113215), (Int.negSucc 332717494078671681754347635127881826303), (Int.negSucc 300446512053777155037665407623720075263), (Int.negSucc 267888858191267722351459906872340905983), (Int.negSucc 235221545700459400397087809864493694975), (Int.negSucc 202616407782221471014604561880755208191), (Int.negSucc 170238589727948493731578134359313481727), (Int.negSucc 138245231903315645940756960971660984319), (Int.negSucc 106784356951288523869065682982113640447), (Int.negSucc 75993967881932455928986864497838784511), (Int.negSucc 46001357476110642005784872449589903359), (Int.negSucc 16922623844884459988213660867222306815), (Int.ofNat 11137617792019270791217662096555638784), (Int.ofNat 38086340941725553191082021185734574080), (Int.ofNat 63842048079441180847693708904305262592), (Int.ofNat 88334564146129359931718004249722880000), (Int.ofNat 111504703346425645154144451276979568640), (Int.ofNat 133303829716133739605386642950304301056), (Int.ofNat 153693331679504275105088575416060346368), (Int.ofNat 172644030034740554931499994231613685760), (Int.ofNat 190135537565140351415689428498573688832), (Int.ofNat 206155586950926087574667215791609348096), (Int.ofNat 220699341888108900828503753011920633856), (Int.ofNat 233768704478367823380061014175822905344), (Int.ofNat 245371630044093318228434957048278417408), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 56), ([(Int.negSucc 559047737420463708236187738633733668863), (Int.negSucc 535460784135887565464975886290201346047), (Int.negSucc 511021786993430305898516787721169534975), (Int.negSucc 485931982595679731396601660466270306303), (Int.negSucc 460217664489918317840432750423242178559), (Int.negSucc 433953927126802352341078002290917375999), (Int.negSucc 407218879012584835100602079603297615871), (Int.negSucc 380092736613419303814701739078007652351), (Int.negSucc 332717494078671681754347635127881826303), (Int.negSucc 300446512053777155037665407623720075263), (Int.negSucc 267888858191267722351459906872340905983), (Int.negSucc 235221545700459400397087809864493694975), (Int.negSucc 202616407782221471014604561880755208191), (Int.negSucc 170238589727948493731578134359313481727), (Int.negSucc 138245231903315645940756960971660984319), (Int.negSucc 106784356951288523869065682982113640447), (Int.negSucc 75993967881932455928986864497838784511), (Int.negSucc 46001357476110642005784872449589903359), (Int.negSucc 16922623844884459988213660867222306815), (Int.ofNat 11137617792019270791217662096555638784), (Int.ofNat 38086340941725553191082021185734574080), (Int.ofNat 63842048079441180847693708904305262592), (Int.ofNat 88334564146129359931718004249722880000), (Int.ofNat 111504703346425645154144451276979568640), (Int.ofNat 133303829716133739605386642950304301056), (Int.ofNat 153693331679504275105088575416060346368), (Int.ofNat 172644030034740554931499994231613685760), (Int.ofNat 190135537565140351415689428498573688832), (Int.ofNat 206155586950926087574667215791609348096), (Int.ofNat 220699341888108900828503753011920633856), (Int.ofNat 233768704478367823380061014175822905344), (Int.ofNat 245371630044093318228434957048278417408), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 56), ([(Int.negSucc 495265566430882231569581768022694035455), (Int.negSucc 474329877339763748648279121182100291583), (Int.negSucc 452718932307333578610153014535760379903), (Int.negSucc 430491642301603335333606587952546185215), (Int.negSucc 407711089819990443047686108617103114239), (Int.negSucc 384443801731580734109361963221909503999), (Int.negSucc 360758975085218299276480368223335743487), (Int.negSucc 336727674390939310097469674845171089407), (Int.negSucc 332717494078671681754347635127881826303), (Int.negSucc 300446512053777155037665407623720075263), (Int.negSucc 267888858191267722351459906872340905983), (Int.negSucc 238579269110438659023541207246175207423), (Int.negSucc 213891019473578551629065185803716526079), (Int.negSucc 189277937972312205105207588867889168383), (Int.negSucc 164803013488309698980846800224749879295), (Int.negSucc 140525681667303601633447835377422303231), (Int.negSucc 75993967881932455928986864497838784511), (Int.negSucc 46001357476110642005784872449589903359), (Int.negSucc 16922623844884459988213660867222306815), (Int.ofNat 11137617792019270791217662096555638784), (Int.ofNat 38086340941725553191082021185734574080), (Int.ofNat 63842048079441180847693708904305262592), (Int.ofNat 88334564146129359931718004249722880000), (Int.ofNat 111504703346425645154144451276979568640), (Int.ofNat 133303829716133739605386642950304301056), (Int.ofNat 153693331679504275105088575416060346368), (Int.ofNat 172644030034740554931499994231613685760), (Int.ofNat 190135537565140351415689428498573688832), (Int.ofNat 206155586950926087574667215791609348096), (Int.ofNat 220699341888108900828503753011920633856), (Int.ofNat 233768704478367823380061014175822905344), (Int.ofNat 245371630044093318228434957048278417408), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 60), ([(Int.negSucc 546937556468463985863168665555363168255), (Int.negSucc 523817607474235209826245010614369910783), (Int.negSucc 499951951813594428632603373861133615103), (Int.negSucc 475405646746883121228590558393208406015), (Int.negSucc 450248356287374112667279265332713226239), (Int.negSucc 424553548177796859332621697447624703999), (Int.negSucc 398397638925526092449569784839052197887), (Int.negSucc 371859107334874642398877014542210039807), (Int.negSucc 345017597335946716397917138558822383615), (Int.negSucc 317953030451393940370468261335910055935), (Int.negSucc 290744747079462825911574891371178229759), (Int.negSucc 263470693938311408971898367474741018623), (Int.negSucc 236206672683661679979156983192307630079), (Int.negSucc 209025661997871434273571070274210627583), (Int.negSucc 181997222511358781881305180228441604095), (Int.negSucc 155186990902801712216414889863211384831), (Int.negSucc 75993967881932455928986864497838784511), (Int.negSucc 46001357476110642005784872449589903359), (Int.negSucc 16922623844884459988213660867222306815), (Int.ofNat 11137617792019270791217662096555638784), (Int.ofNat 38086340941725553191082021185734574080), (Int.ofNat 63842048079441180847693708904305262592), (Int.ofNat 88334564146129359931718004249722880000), (Int.ofNat 111504703346425645154144451276979568640), (Int.ofNat 133303829716133739605386642950304301056), (Int.ofNat 153693331679504275105088575416060346368), (Int.ofNat 172644030034740554931499994231613685760), (Int.ofNat 190135537565140351415689428498573688832), (Int.ofNat 206155586950926087574667215791609348096), (Int.ofNat 220699341888108900828503753011920633856), (Int.ofNat 233768704478367823380061014175822905344), (Int.ofNat 245371630044093318228434957048278417408), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 60), ([(Int.negSucc 443216160829877517675250302581710258175), (Int.negSucc 424480685617735071999471089001288433663), (Int.negSucc 405140919766042383591643844640856080383), (Int.negSucc 385249583057563762799240861102045659135), (Int.negSucc 364863128402042962884780271573443543039), (Int.negSucc 344041091098331351557136029249961983999), (Int.negSucc 322845396005349472260889059697044226047), (Int.negSucc 301339639184371017181574122005350842367), (Int.negSucc 279588360867670610106923129197073268735), (Int.negSucc 257656326237339699112907350063978643455), (Int.negSucc 235607829555664074040078070134561832959), (Int.negSucc 213506035702734182955373758841884770303), (Int.negSucc 191412371286462232496942505986285895679), (Int.negSucc 169385975290877581731760423460052926463), (Int.negSucc 147483216848423594660761818193582882815), (Int.negSucc 125757285279140977114936434643091587071), (Int.negSucc 104257855139351629077190520090029719551), (Int.negSucc 83030826784973129330181668814943420415), (Int.negSucc 62118140908275232224890326903288758271), (Int.negSucc 41557663774535959130313998296028282879), (Int.negSucc 21383138432612294015282014642059083775), (Int.negSucc 1624196075466142497304169199504982015), (Int.ofNat 17693579066352590878260351635560595456), (Int.ofNat 36548538383244561179002821578974035968), (Int.ofNat 133303829716133739605386642950304301056), (Int.ofNat 153693331679504275105088575416060346368), (Int.ofNat 172644030034740554931499994231613685760), (Int.ofNat 190135537565140351415689428498573688832), (Int.ofNat 206155586950926087574667215791609348096), (Int.ofNat 220699341888108900828503753011920633856), (Int.ofNat 233768704478367823380061014175822905344), (Int.ofNat 245371630044093318228434957048278417408), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 61), ([(Int.negSucc 511797663426315414328091265334549413887), (Int.negSucc 490163135437078409942053720937864364031), (Int.negSucc 467830811282708070466530258040381243391), (Int.negSucc 444861568395075553667139824639560122367), (Int.negSucc 421320594982224472768499296270569963519), (Int.negSucc 397276638597913845366204785273864191999), (Int.negSucc 372801206106975035957506155848793063423), (Int.negSucc 347967734171785267002138666860317507583), (Int.negSucc 322850749722981038533024886912784007167), (Int.negSucc 297525039448853948902018023343184150527), (Int.negSucc 272064846249635734695210178952277524479), (Int.negSucc 246543108887262252386361437727964004351), (Int.negSucc 221030758878180933191846683616309411839), (Int.negSucc 195596086137152466093317213174924050431), (Int.negSucc 170304182131554449101234231851989598207), (Int.negSucc 145216466484861569987623661997062619135), (Int.negSucc 120390300196297513900572090554306789375), (Int.negSucc 95878686059950536204336852687554347007), (Int.negSucc 71730054503686694586797891994030964735), (Int.negSucc 47988131067783413751205202511727165439), (Int.negSucc 24691880066018306838590893228910706687), (Int.negSucc 1875517704077651888847463282594807807), (Int.ofNat 20431412985601547436850736056424726528), (Int.ofNat 42203913573836051059098019107002384384), (Int.ofNat 133303829716133739605386642950304301056), (Int.ofNat 153693331679504275105088575416060346368), (Int.ofNat 172644030034740554931499994231613685760), (Int.ofNat 190135537565140351415689428498573688832), (Int.ofNat 206155586950926087574667215791609348096), (Int.ofNat 220699341888108900828503753011920633856), (Int.ofNat 233768704478367823380061014175822905344), (Int.ofNat 245371630044093318228434957048278417408), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 61), ([(Int.negSucc 375162500597958201618535163506118885375), (Int.negSucc 359303765399048456225180094379499454463), (Int.negSucc 342933525414308875202413695999550685183), (Int.negSucc 326096405563317766772885016980630798335), (Int.negSucc 308840190689357563929583845809103831039), (Int.negSucc 291215274739140645243974911508086783999), (Int.negSucc 273274074314260029116127865124996251647), (Int.negSucc 255070420613765285465028024856863571967), (Int.negSucc 236658944034896407456846976203343527935), (Int.negSucc 218094465384772917099273174763654086655), (Int.negSucc 199431406858127231542068591159368744959), (Int.negSucc 180723234678574329679694270648605999103), (Int.negSucc 162021943700689108794858590369931591679), (Int.negSucc 143377592408552417047503570697940107263), (Int.negSucc 124837894731738467649145615082655318015), (Int.negSucc 106447873031963975183689333083285225471), (Int.negSucc 88249574581898158265441931834742013951), (Int.negSucc 70281851963703481954085904862062575615), (Int.negSucc 52580206082760447480423770776427036671), (Int.negSucc 35176689025670339485496586978333818879), (Int.negSucc 18099862762202676852472644907068030975), (Int.negSucc 1374808761468320935682889094283657215), (Int.ofNat 14976817078672404034527884280810438656), (Int.ofNat 30936690186081713063067915114216685568), (Int.ofNat 46489689918612187714255278529946058752), (Int.ofNat 61623745141722211303025082816387874816), (Int.ofNat 76329658692481418725505648150360096768), (Int.ofNat 90600916294488895598149799007454494720), (Int.ofNat 104433485034452501330554001377080639488), (Int.ofNat 117825606005431098908191589604670832640), (Int.ofNat 130777585151575519360986312260924211200), (Int.ofNat 143291585789301558021201549554205327360), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 58), ([(Int.negSucc 456669024381008980545023648734572969983), (Int.negSucc 437364874526852967902032402939511832575), (Int.negSucc 417438092103773302887671662752150061055), (Int.negSucc 396942997088991658581826329191984922623), (Int.negSucc 375937755897667351282568110361920143359), (Int.negSucc 354483710893291322402900069849235455999), (Int.negSucc 332644666529327602483352869595756101631), (Int.negSucc 310486149187309646908017036341922496511), (Int.negSucc 288074658078031100821133285254206849023), (Int.negSucc 265476924189965357071323466283303829503), (Int.negSucc 242759193298032654279026855276854640639), (Int.negSucc 219986547515015247844904359980838158335), (Int.negSucc 197222277920042062871212806645083013119), (Int.negSucc 174527318532506714662323491552442187775), (Int.negSucc 151959749447390206515184524153789087743), (Int.negSucc 129574374430974431145965179888308584447), (Int.negSucc 107422375802806596604994552450953248767), (Int.negSucc 85551047124376820742494351556706566143), (Int.negSucc 64003602106540842116130320001162805247), (Int.negSucc 42819056362784162504294146154346577919), (Int.negSucc 22032177138895624609929620721588240383), (Int.negSucc 1673495018317452681698735130666860543), (Int.ofNat 18230629214670990606888453800674197504), (Int.ofNat 37657889853963621055330791518122278912), (Int.ofNat 56589881198333716638939811944981331968), (Int.ofNat 75011909579769400396886911676992978944), (Int.ofNat 92912779691128330842761956760550899712), (Int.ofNat 110284561986563542288154597354090004480), (Int.ofNat 127122347375812549501498533860912136192), (Int.ofNat 143423994817818461743035094847465717760), (Int.ofNat 159189876725113588067014439034735820800), (Int.ofNat 174422626408850972995608360008275722240), (Int.ofNat 255362491307397174805760349311829278720), (Int.ofNat 263409635245202267726289412223502647296), (Int.ofNat 270038473595874428958991697779275857920), (Int.ofNat 275275982425938149878977898360732647424), (Int.ofNat 279152052061632689370592796944499736576), (Int.ofNat 281698986400039879727685598258032279552), (Int.ofNat 282951043167554611996403612773731270656), (Int.ofNat 282944015033780952843569808130132934656), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 58), ([(Int.negSucc 294291707303112825097448139539160760319), (Int.negSucc 281851513387365905941845292479917588479), (Int.negSucc 269010075699984965807344744475268218879), (Int.negSucc 255802399721928343062035022818595307519), (Int.negSucc 242265969698264201170266305092963532799), (Int.negSucc 228440316553837347751813641540730879999), (Int.negSucc 214366557860764531839301353771221647359), (Int.negSucc 200086920855108050474041424486344949759), (Int.negSucc 185644259694329749807119896826892779519), (Int.negSucc 171081577900629275233769664865548369919), (Int.negSucc 156441566309517793731513858703700787199), (Int.negSucc 141766165856471594165459042274933473279), (Int.negSucc 127096163279236146361577880805808537599), (Int.negSucc 112470826353033328869228991813758484479), (Int.negSucc 97927583695526567388693627038460805119), (Int.negSucc 83501752556375174888323365379023831039), (Int.negSucc 69226316412449950340441567193087344639), (Int.negSucc 55131752704112076097375836237327237119), (Int.negSucc 41245909689219365446075182163731415039), (Int.negSucc 27593930241255934993377318688889241599), (Int.negSucc 14198219453572037759551340238151352319), (Int.negSucc 1078452182675296263776995267177349119), (Int.ofNat 11748383863056350051302053454461009920), (Int.ofNat 24267914193604755837913859316525301760), (Int.ofNat 36468277603263085598360203367693680640), (Int.ofNat 48340005035855213380078214711470981120), (Int.ofNat 59875881887637939862478389765744885760), (Int.ofNat 71070798112908899064739291128555110400), (Int.ofNat 81921590141385192805464478616555356160), (Int.ofNat 92426878219690965360985824438308044800), (Int.ofNat 102586902342032311312602987531075584000), (Int.ofNat 112403359495929109463339292232463155200), (Int.ofNat 121879244503669135655989627714451537920), (Int.ofNat 131018696318242133895915168679686307840), (Int.ofNat 139826851233557821806254423343418572800), (Int.ofNat 148309704110909691221229784041217064960), (Int.ofNat 156473978396466742332610502281721282560), (Int.ofNat 164327005423646104086794090810200555520), (Int.ofNat 171876613248406456027069100901867192320), (Int.ofNat 179131025063541489970104463469817364480), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 52), ([(Int.negSucc 385323646344468613244110720721253040127), (Int.negSucc 369035382822619883483913922232180539391), (Int.negSucc 352221760585855733893183532541570711551), (Int.negSucc 334928613204168729912067938818885419007), (Int.negSucc 317205019756689218601947818726910853119), (Int.negSucc 299102739092635746403451978857316351999), (Int.negSucc 280675607499010919607890832462597586943), (Int.negSucc 261978914174153630148209613001042427903), (Int.negSucc 243068769160598005238231952370390007807), (Int.negSucc 224001478067943012323073784218510163967), (Int.negSucc 204832937097122753602983062959690874879), (Int.negSucc 185618060585808920478709044984321933311), (Int.negSucc 166410251651114809094269424293159895039), (Int.negSucc 147260924593738824395709154151777697791), (Int.negSucc 128219085658429989346190924328676098047), (Int.negSucc 109330976621901257461788715942900924415), (Int.negSucc 90639783592566769138786168937807609855), (Int.negSucc 72185411461253506390279573785016270847), (Int.negSucc 54004322663007460452383712892227158015), (Int.negSucc 36129437404039195485136665380011376639), (Int.negSucc 18590091245127920654377962983210876927), (Int.negSucc 1412044978245299911846906596213915647), (Int.ofNat 15382458956292527846186069833147219968), (Int.ofNat 31774599671689628950966543771924168704), (Int.ofNat 47748846988469038808310398634222944256), (Int.ofNat 63292802829611660693567371033284968448), (Int.ofNat 78397020930230401711441398564655202304), (Int.ofNat 93054810577015442024229974092975964160), (Int.ofNat 107262029626621852810682093253861310464), (Int.ofNat 121016871532726216162912194101426257920), (Int.ofNat 134319650525870198899453397894273433600), (Int.ofNat 147172588515141736235741369740642222080), (Int.ofNat 159579606697827202626322308651357831168), (Int.ofNat 171546124310753457959451949388462555136), (Int.ofNat 183078866434678387210770966553684869120), (Int.ofNat 194185682294556733635886294731256233984), (Int.ofNat 204875375070123261373313189958358401024), (Int.ofNat 215157543863407527673874486483597918208), (Int.ofNat 225042438147945258774214927875129212928), (Int.ofNat 234540824760019052750583866309625249792), (Int.ofNat 281714850818282828750849978642309578752), (Int.ofNat 279301315503350606697556737143842275328), (Int.ofNat 275741687353710867412905901861317378048), (Int.ofNat 271074490153809728066119176558454243328), (Int.ofNat 265338258372444299888714072584588623872), (Int.ofNat 258571332940722862294783993972323778560), (Int.ofNat 250811685276102913375800054908499001344), (Int.ofNat 242096767181542436528610058077927899136), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 52), ([(Int.negSucc 203390397880106334515133218453981233151), (Int.negSucc 194792751641901643731985260174301462527), (Int.negSucc 185917798472056154918346316344320851967), (Int.negSucc 176789731300657319499729535102533763071), (Int.negSucc 167434456177143345820795327765104558079), (Int.negSucc 157879293648893684143254383695495167999), (Int.negSucc 148152660824325446478221746199903338495), (Int.negSucc 138283741720965982721124317639145947135), (Int.negSucc 128302153633223130992541857983886262271), (Int.negSucc 118237617084215210731778997304491507711), (Int.negSucc 108119636493553703740698213356582993919), (Int.negSucc 97977198011178608789131863454340087807), (Int.negSucc 87838490099803686188857182968464015359), (Int.negSucc 77730651439276337745990862336717488127), (Int.negSucc 67679549633914838478844978821890834431), (Int.negSucc 57709593082875472515054574448351903743), (Int.negSucc 47843577272125880402048473204946632703), (Int.negSucc 38102565719827120846977736843179589631), (Int.negSucc 28505804867878199175035660398854406143), (Int.negSucc 19070671417405513593260414135445749759), (Int.negSucc 9812649939458683635612118780164964351), (Int.negSucc 745338088317507679629479256713592831), (Int.ofNat 8119523619108030067130871087169011712), (Int.ofNat 16772000709057502054462585813740814336), (Int.ofNat 25203895684665778157123674188550242304), (Int.ofNat 33408664307493860523452289613700268032), (Int.ofNat 41381320432538467597091339350086516736), (Int.ofNat 49118332413467753346871519052499517440), (Int.ofNat 56617513848821558328520495250513330176), (Int.ofNat 63877911165729401773203574410738401280), (Int.ofNat 70899690228589957414206255107827302400), (Int.ofNat 77684023856610496450853881139397918720), (Int.ofNat 84232981826415963204595419418053312512), (Int.ofNat 90549424644349215759313337675335860224), (Int.ofNat 96636902097359740423105195400054702080), (Int.ofNat 102499557344066898184501161945104121856), (Int.ofNat 108142037081463852878074268832776585216), (Int.ofNat 113569408128573016705744628774047055872), (Int.ofNat 118787080598477948950005226217093988352), (Int.ofNat 123800737690577914881793882805793456128), (Int.ofNat 128616272015458438758861931198948573184), (Int.ofNat 133239728275507095293559458027874025472), (Int.ofNat 137677252049346180847293785158851756032), (Int.ofNat 141935044375116356399919262462029856768), (Int.ofNat 146019321789998165394857620473934512128), (Int.ofNat 149936281460509563941692932632652808192), (Int.ofNat 153692071022490465823191007596501794816), (Int.ofNat 157292762748501430887420742068495974400), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 42), ([(Int.negSucc 301343108492928552436197439167182929919), (Int.negSucc 288604840265190619374665031312348282879), (Int.negSucc 275455714230701487709611877465357025279), (Int.negSucc 261931574622188418276716779131759493119), (Int.negSucc 248070803829124305432302266463603916799), (Int.negSucc 233913879960401511656104626780897279999), (Int.negSucc 219502905789179667393073346643136348159), (Int.negSucc 204881120340760192296464756475753922559), (Int.negSucc 190092404583246945521846820506037125119), (Int.negSucc 175180792428347940507963805551579627519), (Int.negSucc 160189997608927029800958576624350003199), (Int.negSucc 145162965989770368551059567626871111679), (Int.negSucc 130141461582681546352006510092589465599), (Int.negSucc 115165693041711337120228764195624058879), (Int.negSucc 100273985796062790412455907106194718719), (Int.negSucc 85502503317324307391959154529916682239), (Int.negSucc 70885019385736708464623568264458403839), (Int.negSucc 56452741698932761378709530410190110719), (Int.negSucc 42234185775293494316132614304683786239), (Int.negSucc 28255096926236549069607990690683289599), (Int.negSucc 14538417084234679599482910086707281919), (Int.negSucc 1104292526848648768339385787319582719), (Int.ofNat 12029882002129095793454255422591467520), (Int.ofNat 24849387591504067041465352042640834560), (Int.ofNat 37342078834153085510717471920582819840), (Int.ofNat 49498259789783586333779487045158174720), (Int.ofNat 61310542988532950634853158393279938560), (Int.ofNat 72773695945019230965386198953387622400), (Int.ofNat 83884479287967848744164788785863720960), (Int.ofNat 94641480204306209526649403032259788800), (Int.ofNat 105044944438641755972871188176175104000), (Int.ofNat 115096609639306478900339347419247411200), (Int.ofNat 124799542386279313143834821789241835520), (Int.ofNat 134157980804281017242600161458299863040), (Int.ofNat 143177184255823268855467963157630156800), (Int.ofNat 151863291242577486501931758231759093760), (Int.ofNat 160223186308409748596790560688554639360), (Int.ofNat 168264376449767767660233265069026181120), (Int.ofNat 175994877287403016135184691870218321920), (Int.ofNat 183423109046611327665614981895689338880), (Int.ofNat 190557802216193982565406172183674224640), (Int.ofNat 197407912624087657264280258890296197120), (Int.ofNat 203982545556406311482918038856762654720), (Int.ofNat 210290888468057681363530504058731233280), (Int.ofNat 216342151777318991074051102031615098880), (Int.ofNat 222145517202903776059267999286501048320), (Int.ofNat 227710093078898555912629519744615055360), (Int.ofNat 233044876081194067933396387416244224000), (Int.ofNat 232463384294294019419047787481901563904), (Int.ofNat 221947590827577133663904374590353178624), (Int.ofNat 210584603454207756972913510190455717888), (Int.ofNat 198408732286489422831659597660849963008), (Int.ofNat 185453327049032887324136675014099337216), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 42), ([(Int.negSucc 104711167313432638020614847215809069055), (Int.negSucc 100284854256701990416783318994579881983), (Int.negSucc 95715775696688680918544462701400162303), (Int.negSucc 91016386842569706197111166182480674815), (Int.negSucc 86200024866136004652573766870882058239), (Int.negSucc 81280755162989145105278723795451903999), (Int.negSucc 76273207669571762410660975027618316287), (Int.negSucc 71192407148970193906477137532664414207), (Int.negSucc 66053601427544160114357829071238332415), (Int.negSucc 60872091476732438488703700848644980735), (Int.negSucc 55663067011736061994588648668670197759), (Int.negSucc 50441450927774148189454750146650701823), (Int.negSucc 45221755447971748124430753320748974079), (Int.negSucc 40017952337347199091794812512222838783), (Int.negSucc 34843358975049172787719823513297616895), (Int.negSucc 29710541499865663106420697263538962431), (Int.negSucc 24631235676955827950532500764137357311), (Int.negSucc 19616285605143212982232214970612842495), (Int.negSucc 14675599900659853831427313468945989631), (Int.negSucc 9818124583956894741530936471747297279), (Int.negSucc 5051831553053381952543240064814022655), (Int.negSucc 383721267495107257661941443614212095), (Int.ofNat 4180161920362454720013853085176692736), (Int.ofNat 8634703460594915526035692660675575808), (Int.ofNat 12975683048434977503133822411826266112), (Int.ofNat 17199731523621059166772562288439197696), (Int.ofNat 21304281876750900439048773654972203008), (Int.ofNat 25287515915747588278437953426235064320), (Int.ofNat 29148308018893011666213489415529955328), (Int.ofNat 32886167259725414423555862660214947840), (Int.ofNat 36501179029959360701651121012421427200), (Int.ofNat 39993947130312686619125603882930012160), (Int.ofNat 43365537140718048254663062185769435136), (Int.ofNat 46617421731278803741937905574579535872), (Int.ofNat 49751428433378287164871550049703690240), (Int.ofNat 52769690263028659206424592739223994368), (Int.ofNat 55674599472132553040491293463908712448), (Int.ofNat 58468764603374050710190672331161993216), (Int.ofNat 61154970936993427395360383533796294656), (Int.ofNat 63736144345840997589526056712257142784), (Int.ofNat 66215318513607657331320858276635082752), (Int.ofNat 68595605425174022020885380904848982016), (Int.ofNat 70880168999378268389499581621596061696), (Int.ofNat 73072201707197548889277798421526216704), (Int.ofNat 75174903998956002091517296024469110784), (Int.ofNat 77191466352409187641723395691748786176), (Int.ofNat 79125053745509480301951362027642421248), (Int.ofNat 80978792357047465640091364992693043200), (Int.ofNat 82755758301046144598183796023912038400), (Int.ofNat 84458968203710315632718719704172068864), (Int.ofNat 86091371441851069838703230399048318976), (Int.ofNat 87655843868958288924345354177793228800), (Int.ofNat 89155182866247738972756677296576790528), (Int.ofNat 90592103566187868843007255967816482816), (Int.ofNat 91969236108627905862853154374500220928), (Int.ofNat 93289123798852170227766163818342776832), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 34), ([(Int.negSucc 207695155841900151266265460808186068991), (Int.negSucc 198915540413004289045035284244922892287), (Int.negSucc 189852748850999499412500510994782486527), (Int.negSucc 180531486129361213537751039040460685311), (Int.negSucc 170978206599088284184310897731887431679), (Int.negSucc 161220809046971058390603720166473727999), (Int.negSucc 151288312029552934988991715801160482815), (Int.negSucc 141210517244119587793663533478110560255), (Int.negSucc 131017668835142760537826035769658048511), (Int.negSucc 120740116360640432378742758095299018751), (Int.negSucc 110407988701292820038803632911883960319), (Int.negSucc 100050885498930574435833051925255815167), (Int.negSucc 89697591825107216928051157663282626559), (Int.negSucc 79375820749854559807232575044623269887), (Int.negSucc 69111987365360523082639180652055887871), (Int.negSucc 58931016674572414453725973624309940223), (Int.negSucc 48856186629939748428110043073304592383), (Int.negSucc 38909006559005207794548414175953027071), (Int.negSucc 29109130254628632244070175106477850623), (Int.negSucc 19474302195832049395409856366599208959), (Int.negSucc 10020334684625859461037781006724104191), (Int.negSucc 761113169655439406692885218587574271), (Int.ofNat 8291373344117820998630798843552202752), (Int.ofNat 17126980119787042023269746308552851456), (Int.ofNat 25737336160458258600055730414481833984), (Int.ofNat 34115758718879776815489434738829033472), (Int.ofNat 42257156118284646568122217289907961856), (Int.ofNat 50157921965043097684574024786761482240), (Int.ofNat 57815823582506016878728971641837060096), (Int.ofNat 65229887215432225762034556047594618880), (Int.ofNat 72400282238740551481244051864708710400), (Int.ofNat 79328206294357886549835289457716101120), (Int.ofNat 86015772965733382477066675086847639552), (Int.ofNat 92465903301829325421918396813414498304), (Int.ofNat 98682222220839315196460980082762055680), (Int.ofNat 104668960571338775426768974683230437376), (Int.ofNat 110430863397667086147008053295957671936), (Int.ofNat 115973104758076018629400879110513754112), (Int.ofNat 121301209270697617213969542583987208192), (Int.ofNat 126420980419851760141844973573413797888), (Int.ofNat 131338435533232538117775668580884414464), (Int.ofNat 136059747249359225272233997395885555712), (Int.ofNat 140591191218031419831424979628533481472), (Int.ofNat 144939099722367842815777135415502307328), (Int.ofNat 149109820872564291350672155171134373888), (Int.ofNat 153109682998173883408368838080129400832), (Int.ofNat 156944963849754847437621977197928513536), (Int.ofNat 160621864219522179779735143886251622400), (Int.ofNat 164146485595958787223937914921340108800), (Int.ofNat 167524811473144598732234366278013288448), (Int.ofNat 170762691955630377622714294894363410432), (Int.ofNat 173865831314069239137683158871939481600), (Int.ofNat 176839778168942307530006296603704426496), (Int.ofNat 171750736663418181573117235196256583680), (Int.ofNat 157332280602881072696095355058578784256), (Int.ofNat 142228230518807000731672655304725626880), (Int.ofNat 126467800764609562919793641206688251904), (Int.ofNat 110079146574720715912951318228177518592), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 34), ([(Int.negSucc 26664476596400962734490255882979377151), (Int.negSucc 25537325367571162978797302265600278527), (Int.negSucc 24373819206228204235009683695723347967), (Int.negSucc 23177129804963471663221623178838147071), (Int.negSucc 21950653446276778777110972760934318079), (Int.negSucc 20697971853316283441402007328391167999), (Int.negSucc 19422810508357565517802372330732650495), (Int.negSucc 18128995435443341579523647705381339135), (Int.negSucc 16820409461205634063504400411653046271), (Int.negSucc 15500948945558092243013203647593971711), (Int.negSucc 14174481917249470040230286715697233919), (Int.negSucc 12844808459886224001453046586627063807), (Int.negSucc 11515624080297357189368749724385935359), (Int.negSucc 10190486658801658454681472893219504127), (Int.negSucc 8872787437744581062995130747749138431), (Int.negSucc 7565726357707597320252934918707871743), (Int.negSucc 6272291906389354822764183246763720703), (Int.negSucc 4995245510547937273758789244532293631), (Int.negSucc 3737110378284262667719802134823174143), (Int.negSucc 2500164594725931901594089320884469759), (Int.negSucc 1286438186789954476105710268529508351), (Int.negSucc 97713806647173598558724620216696831), (Int.ofNat 1064469364199061385306509352959475712), (Int.ofNat 2198808916461766187762831982734606336), (Int.ofNat 3304230158485938583948316192018530304), (Int.ofNat 4379875140759130161736251654937772032), (Int.ofNat 5425090179783339038207565415093108736), (Int.ofNat 6439412276803738132370995438619197440), (Int.ofNat 7422554794637980594321700204551602176), (Int.ofNat 8374392719904152074004477861198561280), (Int.ofNat 9294947797421195395584126639040102400), (Int.ofNat 10184373783760856521538240495977758720), (Int.ofNat 11042942026592203578175514461981376512), (Int.ofNat 11871027538232572989053201041246388224), (Int.ofNat 12669095695671357257262141932652462080), (Int.ofNat 13437689666910549527071028819951353856), (Int.ofNat 14177418633821645132486826220601737216), (Int.ofNat 14888946856264743024260571031113039872), (Int.ofNat 15572983599943652315343509849586532352), (Int.ofNat 16230273932172040967971291292791472128), (Int.ofNat 16861590374065394662705169661568221184), (Int.ofNat 17467725385971033757878139944511209472), (Int.ofNat 18049484653108386163527111080025260032), (Int.ofNat 18607681131438492443172457432657952768), (Int.ofNat 19143129808846173830893596710564528128), (Int.ofNat 19656643133722821191397200086477832192), (Int.ofNat 20149027060989045898508994661178146816), (Int.ofNat 20621077665441227770227266467292774400), (Int.ofNat 21073578272988900882564720752381132800), (Int.ofNat 21507297061094906103411045597852991488), (Int.ofNat 21922985082306656086709867153606049792), (Int.ofNat 22321374666613807931028722868132249600), (Int.ofNat 22703178161207905529059869617161240576), (Int.ofNat 23069086968811491117380371051364483072), (Int.ofNat 23419770848956946367761943665758437376), (Int.ofNat 23755877448938931504443105405036396544), (Int.ofNat 24078032034702984022053194877619929088), (Int.ofNat 24386837393919473296226334098132566016), (Int.ofNat 24682873886891115215656865189511299072), (Int.ofNat 24966699622758159260674159187601653760), (Int.ofNat 25238850741367709610791026390867116032), (Int.ofNat 25499841782911947241359899438891401216), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 28), ([(Int.negSucc 106674359214259104249225174587623342079), (Int.negSucc 102165058810844744266151096243841925119), (Int.negSucc 97510316245230121137573064814069022719), (Int.negSucc 92722820244815805407280199896011898879), (Int.negSucc 87816158035215185247633155841798963199), (Int.negSucc 82804658719057793991306040280350719999), (Int.negSucc 77703226524186798920556890742943907839), (Int.negSucc 72527167907551376681111178576333373439), (Int.negSucc 67292016571506928453572619110585466879), (Int.negSucc 62013360359885827208371602077494804479), (Int.negSucc 56706673774379636258642248394919116799), (Int.negSucc 51387159494186419362973001955221176319), (Int.negSucc 46069601826867234351315306953467494399), (Int.negSucc 40768234489022355771409763973327749119), (Int.negSucc 35496624542537795538498483396049633279), (Int.negSucc 30267573724204379535252435091859701759), (Int.negSucc 25093037828808492488665741308104540159), (Int.negSucc 19984064267270454056451981144521441279), (Int.negSucc 14950747428893446164329381710538997759), (Int.negSucc 10002201059838725173899960925972070399), (Int.negSucc 5146546520365390096081805906102190079), (Int.negSucc 390915519109802252556606995987169279), (Int.ofNat 4258534268190784501688885102226964480), (Int.ofNat 8796592400760551542332475638745661440), (Int.ofNat 13218959448860617448393431635365724160), (Int.ofNat 17522203085059099553457529003735777280), (Int.ofNat 21703708172020517653174746516752957440), (Int.ofNat 25761622429040631517067713233656217600), (Int.ofNat 29694799130525811526944443908269015040), (Int.ofNat 33502738145811174475265475871978291200), (Int.ofNat 37185526467589735342898736630071296000), (Int.ofNat 40743779217021164507452409432034508800), (Int.ofNat 44178581952211861558780230191525396480), (Int.ofNat 47491434953825678602628586084981800960), (Int.ofNat 50684200016972563793520335554556723200), (Int.ofNat 53759050148812392484514826199226122240), (Int.ofNat 56718422452715702206232320119815536640), (Int.ofNat 59564974377992312647001152647206010880), (Int.ofNat 62301543425096918645522302201055150080), (Int.ofNat 64931110323014380419162675363310469120), (Int.ofNat 67456765632876696436418501135417999360), (Int.ofNat 69881679685046342988090513554281594880), (Int.ofNat 72209075717534392550922390728899297280), (Int.ofNat 74442206055804646636138437951587614720), (Int.ofNat 76584331154269790923311317783800709120), (Int.ofNat 78638701307801841539245344930062663680), (Int.ofNat 80608540833383019009030409664740720640), (Int.ofNat 82497034521402267290320801602994176000), (Int.ofNat 84307316158834679412736690290163712000), (Int.ofNat 86042458929521503001569820556153323520), (Int.ofNat 87705467507075656292248127339684167680), (Int.ofNat 89299271663326622723613399170678784000), (Int.ofNat 90826721226581412022710612612129751040), (Int.ofNat 92290582234347624932670785918473338880), (Int.ofNat 93693534138017684438555594016728023040), (Int.ofNat 95038167926389174999153945714895093760), (Int.ofNat 96326985049053187139818781035483627520), (Int.ofNat 97562397028630329447522483831455088640), (Int.ofNat 93089368782999235512414109802635984896), (Int.ofNat 75524524071326816902067808154362576896), (Int.ofNat 57409639857384472104220105304105287680), (Int.ofNat 38768733020662019239726666399388532736), (Int.ofNat 19624831765407631337270819639221288960), (Int.ofNat 0)], 28), ([(Int.negSucc 1063395030142753296314374428559543369727), (Int.negSucc 1018443575325196956562833401611437473791), (Int.negSucc 972042264388548950478135316153160957951), (Int.negSucc 924317586301254839378494033128071364607), (Int.negSucc 875404986809575773245836321182837637119), (Int.negSucc 825447307142040213827414942654922751999), (Int.negSucc 774593121725842102934312363976759967743), (Int.negSucc 722995014653060736997541914758510280703), (Int.negSucc 670807835336489611217263835679092113407), (Int.negSucc 618186972904163638374802547525254381567), (Int.negSucc 565286686620576665622404401615213690879), (Int.negSucc 512258526057932869443422670271348211711), (Int.negSucc 459249870204963305033983208776049623039), (Int.negSucc 406402609424119468903250798487317512191), (Int.negSucc 353851988457338332265956972681020571647), (Int.negSucc 301725622819546186804217215176845295615), (Int.negSucc 250142695160171581620076382974226989055), (Int.negSucc 199213332804610649839169642024505704447), (Int.negSucc 149038162777917927520068035015623049215), (Int.negSucc 99708036456612085623213527071866224639), (Int.negSucc 51303912509684785205002901430130966527), (Int.negSucc 3896884155564462403290652168838709247), (Int.ofNat 42451665140926990601048461454310637568), (Int.ofNat 87689794530398298093696443833074581504), (Int.ofNat 131774644676731101438607396037728403456), (Int.ofNat 174672000048097778612177987395070722048), (Int.ofNat 216355791361624974544636607482617135104), (Int.ofNat 256807553954296882803681281026723676160), (Int.ofNat 296015856566472618337886322574191755264), (Int.ofNat 333975713590857455504927349473720401920), (Int.ofNat 370687992223636984322610322822764953600), (Int.ofNat 406158824367444107516832773614684078080), (Int.ofNat 440399031527125719889253704089645088768), (Int.ofNat 473423569414752753147502845754486030336), (Int.ofNat 505250997538736093592934625416702853120), (Int.ofNat 535902977758882509027352493445594742784), (Int.ofNat 565403804606991983722591105944937037824), (Int.ofNat 593779969157487028082832027104269303808), (Int.ofNat 621059757344342551442268270755764502528), (Int.ofNat 647272882890819233282001328110611464192), (Int.ofNat 672450154393962578330579979962234699776), (Int.ofNat 696623175639126446202001828006705758208), (Int.ofNat 719824077827352853771532932787677954048), (Int.ofNat 742085282121141279689775764195772465152), (Int.ofNat 763439290717308234189040206743383048192), (Int.ofNat 783918504536176643545033165308101132288), (Int.ofNat 803555065534630555964047218894620852224), (Int.ofNat 822380721644380975469401868590487961600), (Int.ofNat 840426712364023311225169291938837299200), (Int.ofNat 857723673063177490678065642548842463232), (Int.ofNat 874301556159750808159075496581228658688), (Int.ofNat 890189567405021012923857174102697574400), (Int.ofNat 905416115624508654205588958456383012864), (Int.ofNat 920008774365975694134245489749532868608), (Int.ofNat 933994254034014193442330467011672408064), (Int.ofNat 947398383184153347843138004331387682816), (Int.ofNat 960246097790538317446148337618368069632), (Int.ofNat 972561437380462454088427916230890881024), (Int.ofNat 984367547064588965762653053810385092608), (Int.ofNat 995686684564117549620571058746310000640), (Int.ofNat 1006540231451898918703895820397652738048), (Int.ofNat 1016948707893824789754616122591699533824), (Int.negSucc 13254435861596246109464194584716247039), (Int.negSucc 13254435861596246109464194584716247039)], 26), ([(Int.negSucc 1063395030142753296314374428559543369727), (Int.negSucc 1018443575325196956562833401611437473791), (Int.negSucc 972042264388548950478135316153160957951), (Int.negSucc 924317586301254839378494033128071364607), (Int.negSucc 875404986809575773245836321182837637119), (Int.negSucc 825447307142040213827414942654922751999), (Int.negSucc 774593121725842102934312363976759967743), (Int.negSucc 722995014653060736997541914758510280703), (Int.negSucc 670807835336489611217263835679092113407), (Int.negSucc 618186972904163638374802547525254381567), (Int.negSucc 565286686620576665622404401615213690879), (Int.negSucc 512258526057932869443422670271348211711), (Int.negSucc 459249870204963305033983208776049623039), (Int.negSucc 406402609424119468903250798487317512191), (Int.negSucc 353851988457338332265956972681020571647), (Int.negSucc 301725622819546186804217215176845295615), (Int.negSucc 250142695160171581620076382974226989055), (Int.negSucc 199213332804610649839169642024505704447), (Int.negSucc 149038162777917927520068035015623049215), (Int.negSucc 99708036456612085623213527071866224639), (Int.negSucc 51303912509684785205002901430130966527), (Int.negSucc 3896884155564462403290652168838709247), (Int.ofNat 42451665140926990601048461454310637568), (Int.ofNat 87689794530398298093696443833074581504), (Int.ofNat 131774644676731101438607396037728403456), (Int.ofNat 174672000048097778612177987395070722048), (Int.ofNat 216355791361624974544636607482617135104), (Int.ofNat 256807553954296882803681281026723676160), (Int.ofNat 296015856566472618337886322574191755264), (Int.ofNat 333975713590857455504927349473720401920), (Int.ofNat 370687992223636984322610322822764953600), (Int.ofNat 406158824367444107516832773614684078080), (Int.ofNat 440399031527125719889253704089645088768), (Int.ofNat 473423569414752753147502845754486030336), (Int.ofNat 505250997538736093592934625416702853120), (Int.ofNat 535902977758882509027352493445594742784), (Int.ofNat 565403804606991983722591105944937037824), (Int.ofNat 593779969157487028082832027104269303808), (Int.ofNat 621059757344342551442268270755764502528), (Int.ofNat 647272882890819233282001328110611464192), (Int.ofNat 672450154393962578330579979962234699776), (Int.ofNat 696623175639126446202001828006705758208), (Int.ofNat 719824077827352853771532932787677954048), (Int.ofNat 742085282121141279689775764195772465152), (Int.ofNat 763439290717308234189040206743383048192), (Int.ofNat 783918504536176643545033165308101132288), (Int.ofNat 803555065534630555964047218894620852224), (Int.ofNat 822380721644380975469401868590487961600), (Int.ofNat 840426712364023311225169291938837299200), (Int.ofNat 857723673063177490678065642548842463232), (Int.ofNat 874301556159750808159075496581228658688), (Int.ofNat 890189567405021012923857174102697574400), (Int.ofNat 905416115624508654205588958456383012864), (Int.ofNat 920008774365975694134245489749532868608), (Int.ofNat 933994254034014193442330467011672408064), (Int.ofNat 947398383184153347843138004331387682816), (Int.ofNat 960246097790538317446148337618368069632), (Int.ofNat 972561437380462454088427916230890881024), (Int.ofNat 984367547064588965762653053810385092608), (Int.ofNat 995686684564117549620571058746310000640), (Int.ofNat 1006540231451898918703895820397652738048), (Int.ofNat 1016948707893824789754616122591699533824), (Int.ofNat 1026931790269666402403098476538169917440), (Int.negSucc 9732338696035282993154305084788572159)], 24)]⟩
-- subcell a ∈ [1757/2400, 1509/2000]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(Int.ofNat 13504553890628200912), (Int.ofNat 13918068403613856695)⟩, [(Int.negSucc 27856309282033106943), (Int.negSucc 26677057827303849983), (Int.negSucc 25462129493566029823), (Int.negSucc 24214619182730313727), (Int.negSucc 22937829247620743167), (Int.negSucc 21635233893020860415), (Int.negSucc 20310441357161267199), (Int.negSucc 18967154721938210815), (Int.negSucc 17609132215319396351), (Int.negSucc 16240147854377615359), (Int.negSucc 14863953232496951295), (Int.negSucc 13484241184318554111), (Int.negSucc 12104611971127574527), (Int.negSucc 10728542521991888895), (Int.negSucc 9359359149529366527), (Int.negSucc 8000214037293957119), (Int.negSucc 6654065675830558719), (Int.negSucc 5323663309021380607), (Int.negSucc 4011535347488915455), (Int.negSucc 2719981612841304063), (Int.negSucc 1451069198515044351), (Int.negSucc 206631670055436287), (Int.ofNat 1011728718244085760), (Int.ofNat 2202636145433509888), (Int.ofNat 3364934056008482816), (Int.ofNat 4497676077967081472), (Int.ofNat 5600115395517218816), (Int.ofNat 6671692929595080704), (Int.ofNat 7712024655984328704), (Int.ofNat 8720888363361501184), (Int.ofNat 9698210121682780160), (Int.ofNat 10644050698360061952), (Int.ofNat 11558592125834625024), (Int.ofNat 12442124591139127296), (Int.ofNat 13295033786564608000), (Int.ofNat 14117788830601838592), (Int.ofNat 14910930841751257088), (Int.ofNat 15675062223770746880), (Int.ofNat 16410836699086585856), (Int.ofNat 17118950109460037632), (Int.ofNat 17800131987348914176), (Int.ofNat 18455137888367542272), (Int.ofNat 19084742465316454400), (Int.ofNat 19689733255981957120), (Int.ofNat 20270905150815600640), (Int.ofNat 20829055502358937600), (Int.ofNat 21364979835292614656), (Int.ofNat 21879468114445336576), (Int.ofNat 22373301527460708352), (Int.ofNat 22847249739239391232), (Int.ofNat 23302068575928320000), (Int.ofNat 23738498097906450432), (Int.ofNat 24157261023179440128), (Int.ofNat 24559061464172724224), (Int.ofNat 24944583943882014720), (Int.ofNat 25314492659017973760), (Int.ofNat 25669430960986259456), (Int.ofNat 26010021027104423936), (Int.ofNat 26336863697594482688), (Int.ofNat 26650538455332814848), (Int.ofNat 26951603528526725120), (Int.ofNat 27240596097392967680), (Int.ofNat 27518032588732104704), (Int.ofNat 27784409043651526656)], [(Int.negSucc 28760490512759128063), (Int.negSucc 27545464408033460223), (Int.negSucc 26247525591813193727), (Int.negSucc 24874127947997380607), (Int.negSucc 23433198263446011903), (Int.negSucc 21933051312634593279), (Int.negSucc 20382300034771714047), (Int.negSucc 18789762811075493887), (Int.negSucc 17164369875691372543), (Int.negSucc 15515070847730581503), (Int.negSucc 13850745257756459007), (Int.negSucc 12180117768502247423), (Int.negSucc 10511679568597745663), (Int.negSucc 8853617160786804735), (Int.negSucc 7213749487515205631), (Int.negSucc 5599474049760624639), (Int.negSucc 4017722390720020479), (Int.negSucc 2474925048104747007), (Int.negSucc 976985833779232767), (Int.ofNat 470734914950529024), (Int.ofNat 1863428646501351424), (Int.ofNat 3196839144986771456), (Int.ofNat 4467256098889400320), (Int.ofNat 5671502536620638208), (Int.ofNat 6806917011214434304), (Int.ofNat 7871331421267165184), (Int.ofNat 8863045335220486144), (Int.ofNat 9780797644526845952), (Int.ofNat 10623736314899464192), (Int.ofNat 11391386936246534144), (Int.ofNat 12083620697046253568), (Int.ofNat 12700622328824856576), (Int.ofNat 13242576864561594368), (Int.ofNat 13675879139482009600), (Int.ofNat 14035710950623936512), (Int.ofNat 14323269804612386816), (Int.ofNat 14539915392094044160), (Int.ofNat 14687144630454059008), (Int.ofNat 14766568519663353856), (Int.ofNat 14779890842025852928), (Int.ofNat 14728888701413228544), (Int.ofNat 14615394869892349952), (Int.ofNat 14441281886313512960), (Int.ofNat 14208447834113441792), (Int.ofNat 13918803712786038784), (Int.ofNat 13574262308330274816), (Int.ofNat 13176728461978370048), (Int.ofNat 12728090634460594176), (Int.ofNat 12230213661687283712), (Int.ofNat 11684932599590944768), (Int.ofNat 11094047558471778304), (Int.ofNat 10459319431115833344), (Int.ofNat 9782466423719723008), (Int.ofNat 9065161303672225792), (Int.ofNat 8309029284400332800), (Int.ofNat 7515646472570798080), (Int.ofNat 6686538809212928000), (Int.ofNat 5823181442082930688), (Int.ofNat 4926998471723974656), (Int.ofNat 3999363019598462976), (Int.ofNat 3041597571215654912), (Int.ofNat 2054974552395481088), (Int.ofNat 1040717100869484544), (Int.ofNat 0)], [((Int.ofNat 9187279146256957440), (Int.ofNat 9522751247338176512)), ((Int.ofNat 9178330463347933184), (Int.ofNat 9519545873382506496)), ((Int.ofNat 9163428753013997568), (Int.ofNat 9509934732905807872)), ((Int.ofNat 9142593071186182144), (Int.ofNat 9493932730300235776)), ((Int.ofNat 9115849926033539072), (Int.ofNat 9471564574445535232)), ((Int.ofNat 9083233110677520384), (Int.ofNat 9442864583539687424)), ((Int.ofNat 9044783492486922240), (Int.ofNat 9407876417032552448)), ((Int.ofNat 9000548761872629760), (Int.ofNat 9366652739343351808)), ((Int.ofNat 8950583144088600576), (Int.ofNat 9319254821552783360)), ((Int.ofNat 8894947077931401216), (Int.ofNat 9265752087814209536)), ((Int.ofNat 8833706865817812992), (Int.ofNat 9206221614218215424)), ((Int.ofNat 8766934299552251904), (Int.ofNat 9140747588130045952)), ((Int.ofNat 8694706266481623040), (Int.ofNat 9069420736556302336)), ((Int.ofNat 8617104340768784384), (Int.ofNat 8992337731795288064)), ((Int.ofNat 8534214364280913920), (Int.ofNat 8909600582793166848)), ((Int.ofNat 8446126021672960000), (Int.ofNat 8821316020158332928)), ((Int.ofNat 8352932413961142272), (Int.ofNat 8727594882283077632)), ((Int.ofNat 8254729634277490688), (Int.ofNat 8628551509451210752)), ((Int.ofNat 8151616349949394944), (Int.ofNat 8524303151988211712)), ((Int.ofNat 8043693393789845504), (Int.ofNat 8414969397973614592)), ((Int.ofNat 7931063367685373952), (Int.ofNat 8300671625028698112)), ((Int.ofNat 7813830261098938368), (Int.ofNat 8181532479803359232)), ((Int.ofNat 7692099086383579136), (Int.ofNat 8057675388215623680)), ((Int.ofNat 7565975532769116160), (Int.ofNat 7929224098641608704)), ((Int.ofNat 7435565640364064768), (Int.ofNat 7796302259297452032)), ((Int.ofNat 7300975495028408320), (Int.ofNat 7659033030836617216)), ((Int.ofNat 7162310944956088320), (Int.ofNat 7517538734263238656)), ((Int.ofNat 7019677338950434816), (Int.ofNat 7371940533725298688)), ((Int.ofNat 6873179286862299136), (Int.ofNat 7222358153751429120)), ((Int.ofNat 6722920441654018048), (Int.ofNat 7068909629438164992)), ((Int.ofNat 6569003302736887808), (Int.ofNat 6911711088463577088)), ((Int.ofNat 6411529040246603776), (Int.ofNat 6750876563249561600)), ((Int.ofNat 6250597339065483264), (Int.ofNat 6586517831410515968)), ((Int.ofNat 6086306262088155136), (Int.ofNat 6418744282575798272)), ((Int.ofNat 5918752131757637632), (Int.ofNat 6247662809841139712)), ((Int.ofNat 5748029428529627136), (Int.ofNat 6073377723584086016)), ((Int.ofNat 5574230705661018112), (Int.ofNat 5895990685865082880)), ((Int.ofNat 5397446518795927552), (Int.ofNat 5715600663484825600)), ((Int.ofNat 5217765369577472000), (Int.ofNat 5532303897751715840)), ((Int.ofNat 5035273662027005952), (Int.ofNat 5346193889214595072)), ((Int.ofNat 4850055670633857024), (Int.ofNat 5157361395850805248)), ((Int.ofNat 4662193519232811008), (Int.ofNat 4965894442729865216)), ((Int.ofNat 4471767169411055616), (Int.ofNat 4771878342196461568)), ((Int.ofNat 4278854417790271488), (Int.ofNat 4575395722744037376)), ((Int.ofNat 4083530901076574208), (Int.ofNat 4376526565572345856)), ((Int.ofNat 3885870108005892096), (Int.ofNat 4175348247772004352)), ((Int.ofNat 3685943397513691136), (Int.ofNat 3971935590676430848)), ((Int.ofNat 3483820022306963456), (Int.ofNat 3766360913028841472)), ((Int.ofNat 3279567156966064128), (Int.ofNat 3558694087555022848)), ((Int.ofNat 3073249930324738048), (Int.ofNat 3349002600606334976)), ((Int.ofNat 2864931461104926720), (Int.ofNat 3137351613899866112)), ((Int.ofNat 2654672896621805568), (Int.ofNat 2923804028003418112)), ((Int.ofNat 2442533453669859328), (Int.ofNat 2708420546877456384)), ((Int.ofNat 2228570461673881600), (Int.ofNat 2491259742970707968)), ((Int.ofNat 2012839407064711168), (Int.ofNat 2272378122718412800)), ((Int.ofNat 1795393979164917760), (Int.ofNat 2051830191839248384)), ((Int.ofNat 1576286116678467584), (Int.ofNat 1829668520196046848)), ((Int.ofNat 1355566054868254720), (Int.ofNat 1605943806119641088)), ((Int.ofNat 1133282373069176832), (Int.ofNat 1380704939742855168)), ((Int.ofNat 909482042201210880), (Int.ofNat 1153999065344638976)), ((Int.ofNat 684210472232157184), (Int.ofNat 925871642452688896)), ((Int.ofNat 457511559338393600), (Int.ofNat 696366505671000064)), ((Int.ofNat 229427732562313216), (Int.ofNat 465525923114909696)), ((Int.ofNat 0), (Int.ofNat 233390653185196032))], [(Int.ofNat 369205289905291264), (Int.ofNat 271282866174820352)], [(0, 8, 55), (8, 8, 58), (16, 8, 59), (24, 8, 56), (32, 8, 51), (40, 8, 41), (48, 8, 33), (56, 6, 27)], [26, 24], [([(Int.negSucc 530537407923219229011520872608562151423), (Int.negSucc 508124132326468614756943877436010921983), (Int.negSucc 484181387160319822924857182123823464447), (Int.negSucc 458846672313413810632241441758173462527), (Int.negSucc 432266211194283676341475956467238436863), (Int.negSucc 404593384319709685605296426319326740479), (Int.negSucc 375987072374995103950463963397848301567), (Int.negSucc 346609945781614992200867045210228523007), (Int.negSucc 316626738283368579636185464217853231103), (Int.negSucc 286202541213557933452117149830782910463), (Int.negSucc 255501152999979636163736891607564156927), (Int.negSucc 224683515263203241001562601511331037183), (Int.negSucc 193906262786764240973326162761848193023), (Int.negSucc 163320409891637176644297938859905253375), (Int.negSucc 133070190608046434595757805116757901311), (Int.negSucc 103292064743312225507455474346481418239), (Int.negSucc 74113896700824709406853388975137095679), (Int.negSucc 45654308964001568820350084560797564927), (Int.negSucc 18022207639365247130758546061774553087), (Int.ofNat 8683526502651841081297245181034102784), (Int.ofNat 34374191341629415374587836601083101184), (Int.ofNat 58971273552387436400791002273227472896), (Int.ofNat 82406329967930896019537133162326917120), (Int.ofNat 104620755806435447102908614203437744128), (Int.ofNat 125565456036852599494644972174929035264), (Int.ofNat 145200436247463861437495648256046137344), (Int.ofNat 163494329012497589065297582171780808704), (Int.ofNat 180423870985327937228883059596624658432), (Int.ofNat 195973344907524641944846533710967734272), (Int.ofNat 210133999457538159596719145788274376704), (Int.ofNat 222903458482192059205079318109920165888), (Int.ofNat 234285129676673127196026434412469026816), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 55), ([(Int.negSucc 530537407923437586712903079085689798655), (Int.negSucc 508124132326468614756943877436010921983), (Int.negSucc 484939050789484166247123353871136587775), (Int.negSucc 461179590052328062745274493898401513471), (Int.negSucc 436862484158021077747901395438804140031), (Int.negSucc 412053901082435182115445828941443497983), (Int.negSucc 386822561535792687648491083926392012799), (Int.negSucc 361238992573586563062884563130551107583), (Int.negSucc 316626738283368579636185464217853231103), (Int.negSucc 286202541213557933452117149830782910463), (Int.negSucc 255501152999979636163736891607564156927), (Int.negSucc 224683515263203241001562601511331037183), (Int.negSucc 193906262786764240973326162761848193023), (Int.negSucc 163320409891637176644297938859905253375), (Int.negSucc 133070190608046434595757805116757901311), (Int.negSucc 103292064743312225507455474346481418239), (Int.negSucc 74113896700824709406853388975137095679), (Int.negSucc 45654308964001568820350084560797564927), (Int.negSucc 18022207639365247130758546061774553087), (Int.ofNat 8683526502651841081297245181034102784), (Int.ofNat 34374191341629415374587836601083101184), (Int.ofNat 58971273552387436400791002273227472896), (Int.ofNat 82406329967930896019537133162326917120), (Int.ofNat 104620755806435447102908614203437744128), (Int.ofNat 125565456036852599494644972174929035264), (Int.ofNat 145200436247463861437495648256046137344), (Int.ofNat 163494329012497589065297582171780808704), (Int.ofNat 180423870985327937228883059596624658432), (Int.ofNat 195973344907524641944846533710967734272), (Int.ofNat 210133999457538159596719145788274376704), (Int.ofNat 222903458482192059205079318109920165888), (Int.ofNat 234285129676673127196026434412469026816), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 55), ([(Int.negSucc 470555797389499668475262378946068479999), (Int.negSucc 450635584593730728917610465098465279999), (Int.negSucc 430112708965629182484277291468718079999), (Int.negSucc 409039450368319453457529016428789759999), (Int.negSucc 387471592978041305562163259700674559999), (Int.negSucc 365467823937648532912067605923102719999), (Int.negSucc 343089094516764896413938115149823999999), (Int.negSucc 320397958108118956737753562973470719999), (Int.negSucc 316626738283368579636185464217853231103), (Int.negSucc 286202541213557933452117149830782910463), (Int.negSucc 255501152999979636163736891607564156927), (Int.negSucc 227779200698774303971717525054423039999), (Int.negSucc 204474156303189255207295211284725759999), (Int.negSucc 181229244339241075062092448734904319999), (Int.negSucc 158100653718045773738109015173365759999), (Int.negSucc 135141631918683559391655121806950399999), (Int.negSucc 74113896700824709406853388975137095679), (Int.negSucc 45654308964001568820350084560797564927), (Int.negSucc 18022207639365247130758546061774553087), (Int.ofNat 8683526502651841081297245181034102784), (Int.ofNat 34374191341629415374587836601083101184), (Int.ofNat 58971273552387436400791002273227472896), (Int.ofNat 82406329967930896019537133162326917120), (Int.ofNat 104620755806435447102908614203437744128), (Int.ofNat 125565456036852599494644972174929035264), (Int.ofNat 145200436247463861437495648256046137344), (Int.ofNat 163494329012497589065297582171780808704), (Int.ofNat 180423870985327937228883059596624658432), (Int.ofNat 195973344907524641944846533710967734272), (Int.ofNat 210133999457538159596719145788274376704), (Int.ofNat 222903458482192059205079318109920165888), (Int.ofNat 234285129676673127196026434412469026816), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 58), ([(Int.negSucc 519200089174505169623204051023487303679), (Int.negSucc 497220599563887646111888189598182932479), (Int.negSucc 474576146099833106826700619703941857279), (Int.negSucc 451324413141447989410913198968835932159), (Int.negSucc 427526951623688127741185758684208168959), (Int.negSucc 403248515545913697942292034613694955519), (Int.negSucc 378556357091180392489127473089347583999), (Int.negSucc 353519496187120626255910427646513643519), (Int.negSucc 328207980601951459561708624761260605439), (Int.negSucc 302692152389277362792006598974976819199), (Int.negSucc 277041935658564586487585447886318469119), (Int.negSucc 251326159343882598313846727208746352639), (Int.negSucc 225611926949912379605993846248476508159), (Int.negSucc 199964043252613937800307835705355141119), (Int.negSucc 174444505761791413790527234272038748159), (Int.negSucc 149112066481011937761963588888979046399), (Int.negSucc 74113896700824709406853388975137095679), (Int.negSucc 45654308964001568820350084560797564927), (Int.negSucc 18022207639365247130758546061774553087), (Int.ofNat 8683526502651841081297245181034102784), (Int.ofNat 34374191341629415374587836601083101184), (Int.ofNat 58971273552387436400791002273227472896), (Int.ofNat 82406329967930896019537133162326917120), (Int.ofNat 104620755806435447102908614203437744128), (Int.ofNat 125565456036852599494644972174929035264), (Int.ofNat 145200436247463861437495648256046137344), (Int.ofNat 163494329012497589065297582171780808704), (Int.ofNat 180423870985327937228883059596624658432), (Int.ofNat 195973344907524641944846533710967734272), (Int.ofNat 210133999457538159596719145788274376704), (Int.ofNat 222903458482192059205079318109920165888), (Int.ofNat 234285129676673127196026434412469026816), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 58), ([(Int.negSucc 421520308922223423958025908827277230079), (Int.negSucc 403675933615295533569152943481820282879), (Int.negSucc 385291697521038936672561031865360711679), (Int.negSucc 366414432543718491084831161012149288959), (Int.negSucc 347094109724668734348819840995436789759), (Int.negSucc 327383300560665886971090792550099845119), (Int.negSucc 307336604736048218555678425459195903999), (Int.negSucc 287010057104861423711153477144144773119), (Int.negSucc 266460526988805953029241613119536496639), (Int.negSucc 245745122629547794115717044471280435199), (Int.negSucc 224920612954592694805458663728973086719), (Int.negSucc 204042877757023660610413852278747299839), (Int.negSucc 183166396014430744013756239774178344959), (Int.negSucc 162343780447327397433019219621676318719), (Int.negSucc 141625364655475901670909370174495784959), (Int.negSucc 121058847326164217921837625862678118399), (Int.negSucc 100688996193545600988783686346761830399), (Int.negSucc 80557412681512872052709402134246850559), (Int.negSucc 60702356575879177286955125780166737919), (Int.negSucc 41158628664678370721070545038192148479), (Int.negSucc 21957508104639434141965927756479856639), (Int.negSucc 3126740319869303590400658721902428159), (Int.ofNat 15309429456069223541214475004883763200), (Int.ofNat 33330182367885624799082166152761180160), (Int.ofNat 125565456036852599494644972174929035264), (Int.ofNat 145200436247463861437495648256046137344), (Int.ofNat 163494329012497589065297582171780808704), (Int.ofNat 180423870985327937228883059596624658432), (Int.ofNat 195973344907524641944846533710967734272), (Int.ofNat 210133999457538159596719145788274376704), (Int.ofNat 222903458482192059205079318109920165888), (Int.ofNat 234285129676673127196026434412469026816), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 59), ([(Int.negSucc 486237164658333473573661225334620553215), (Int.negSucc 465653106735893598675468841371907915775), (Int.negSucc 444446302120151786287435583452438593535), (Int.negSucc 422670772911261451873552425201478664191), (Int.negSucc 400384162304435790273420175572155236351), (Int.negSucc 377647113203452495328240954810327629823), (Int.negSucc 354522608091342482615229096322190540799), (Int.negSucc 331075284965318478164845061760220135423), (Int.negSucc 307370744407735274092264398613987196927), (Int.negSucc 283474862602773159418495367419831255039), (Int.negSucc 259453124324870801789573698984182022143), (Int.negSucc 235369988703458637178610053231377645567), (Int.negSucc 211288298982470992225424023726579515391), (Int.negSucc 187268745618585584772358004207773548543), (Int.negSucc 163369390029763594487122433374412603391), (Int.negSucc 139645254178111957870419585818878279679), (Int.negSucc 116147979077508545077118130471389102079), (Int.negSucc 92925553301626391652075809831766720511), (Int.negSucc 70022110737683852024735511051065360383), (Int.negSucc 47477795208275673562437715188458192895), (Int.negSucc 25328688221597016638203966271078268927), (Int.negSucc 3606795012186862414562752458267820031), (Int.ofNat 17659916767211801351064022629891440640), (Int.ofNat 38447431900834451188024237617087250432), (Int.ofNat 125565456036852599494644972174929035264), (Int.ofNat 145200436247463861437495648256046137344), (Int.ofNat 163494329012497589065297582171780808704), (Int.ofNat 180423870985327937228883059596624658432), (Int.ofNat 195973344907524641944846533710967734272), (Int.ofNat 210133999457538159596719145788274376704), (Int.ofNat 222903458482192059205079318109920165888), (Int.ofNat 234285129676673127196026434412469026816), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 59), ([(Int.negSucc 357203071831692572934509733778804441087), (Int.negSucc 342081461936193204538006041330783879167), (Int.negSucc 326502365349036301304392879239854030847), (Int.negSucc 310505468177175778960491980949978873855), (Int.negSucc 294133116682676602067440226002310004735), (Int.negSucc 277429860795261660511265209730709061631), (Int.negSucc 260441969163330216293804042264929894399), (Int.negSucc 243216926621114671413664578931819282431), (Int.negSucc 225802925144124642164998140532887650303), (Int.negSucc 208248359172481307580555744955303198719), (Int.negSucc 190601335606043163878381579876163387391), (Int.negSucc 172909207877895334184894159821759053823), (Int.negSucc 155218142347602257300262311952652435455), (Int.negSucc 137572723878543066796114605366252142591), (Int.negSucc 120015605970610578268580127057385619455), (Int.negSucc 102587209256597464163599318895548170239), (Int.negSucc 85325470632591542148234073033083453439), (Int.negSucc 68265643812571822446484367285331951615), (Int.negSucc 51440150752801864576994161819188723711), (Int.negSucc 34878482199337631308366508461893091327), (Int.negSucc 18607144611373141766654171220021346303), (Int.negSucc 2649649906390168640917320475896446975), (Int.ofNat 12973456115746859561394204076167659520), (Int.ofNat 28244531223087580853314272430628274176), (Int.ofNat 43148744837226359010655327980913426432), (Int.ofNat 57673961575016781851650999149389676544), (Int.ofNat 71810604974181487722777392546087698432), (Int.ofNat 85551505931413600087180586425262276608), (Int.ofNat 98891740081882695342744801230463172608), (Int.ofNat 111828457996881881719379579210005741568), (Int.ofNat 124360711667165387800448478923267768320), (Int.ofNat 136489280316785361351196228729914261504), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 56), ([(Int.negSucc 434352413982406591160513990495532220415), (Int.negSucc 415964812420835565136338698230327934975), (Int.negSucc 397020915394426252878841837826642804735), (Int.negSucc 377568980484695532770788845356782190591), (Int.negSucc 357660499973209548510622075465343434751), (Int.negSucc 337349645761174685359317610586255130623), (Int.negSucc 316692679680329590702334122960669900799), (Int.negSucc 295747342422182417112995898259327156223), (Int.negSucc 274572234549124312689634750283831574527), (Int.negSucc 253226202816817741298932320048292823039), (Int.negSucc 231767744337215293384353928521600466943), (Int.negSucc 210254440020428987478505958927832711167), (Int.negSucc 188742427316841786994441362253170081791), (Int.negSucc 167285920606348294706253416207266873343), (Int.negSucc 145936785766104158892661377338852769791), (Int.negSucc 124744173547636136127066290813329735679), (Int.negSucc 103754214523982824012610802917918638079), (Int.negSucc 83009776567724678364802894130589990911), (Int.negSucc 62550284185758841775246438207726813183), (Int.negSucc 42411597586884372680822727526733316095), (Int.negSucc 22625948141559566417307404986145046527), (Int.negSucc 3221925912191207194997035337024274431), (Int.ofNat 15775485783684962174304381242588528640), (Int.ofNat 34344834314107008542658164058155384832), (Int.ofNat 52468085966491747148098412733712564224), (Int.ofNat 70130484336485720592919488121911902208), (Int.ofNat 87320384620794674464818371543615668224), (Int.ofNat 104029069320681928533341200057217581056), (Int.ofNat 120250550498416554296700763738321453056), (Int.ofNat 135981363300712260957954815067502411776), (Int.ofNat 151220354965633752300531783316002570240), (Int.ofNat 165968473015402346201391538126536572928), (Int.ofNat 244282426296994806465588073279350898688), (Int.ofNat 252275442469007843022569250114607513600), (Int.ofNat 258913167798722357891388403736371003392), (Int.ofNat 264217692384376513796698064886909894656), (Int.ofNat 268214098091349100630043866337703362560), (Int.ofNat 270929998171543475511580659966885756928), (Int.ofNat 272395110329125999254371555992504631296), (Int.ofNat 272640863800214477243616740402840731648), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 56), ([(Int.negSucc 280528280898199438717040498953081061375), (Int.negSucc 268652573316388919277639426940166209535), (Int.negSucc 256417580036148114955229447996515024895), (Int.negSucc 243854468413631705613885052034966618111), (Int.negSucc 230996494949234924308684566240398671871), (Int.negSucc 217878646786643888314573715766786392063), (Int.negSucc 204537260859716333246189596876524748799), (Int.negSucc 191009629229933265166411129720525553663), (Int.negSucc 177333599309898041496666100613102174207), (Int.negSucc 163547177517143997356005746380573245439), (Int.negSucc 149688144450386153127145246917692227583), (Int.negSucc 135793688975638115416511056338116149247), (Int.negSucc 121900067694550954065302756399159181311), (Int.negSucc 108042295185845096880075858095829417983), (Int.negSucc 94253869238153394755851472862091149311), (Int.negSucc 80566534065130002868748520511745556479), (Int.negSucc 67010083285815083351613520537851002879), (Int.negSucc 53612203290829790732255078135346757631), (Int.negSucc 40398356559002578327164217686673588223), (Int.negSucc 27391703552675110064140074418339577855), (Int.negSucc 14613061034122879683022465566095966207), (Int.negSucc 2080894011941585411697287211465572351), (Int.ofNat 10188661936181573223598348848636887040), (Int.ofNat 22181751540260076394560024486453706752), (Int.ofNat 33886727653354439239168245181043441664), (Int.ofNat 45294059791433135726485835447625842688), (Int.ofNat 56396227110719602438522846437036785664), (Int.ofNat 67187599379043811225262004353856700416), (Int.ofNat 77664309262361543151368246683464892416), (Int.ofNat 87824118971023937178230630135246094336), (Int.ofNat 97666283989026054911232450480455024640), (Int.ofNat 107191416277465158523678773071585476608), (Int.ofNat 116401349002655655870262371462672285696), (Int.ofNat 125299004506842755341400801698155331584), (Int.ofNat 133888266922495890336065676097093632000), (Int.ofNat 142173860529576963597156266576254599168), (Int.ofNat 150161234687552557306369740601716375552), (Int.ofNat 157856455931974624137889681218490859520), (Int.ofNat 165266107605473790972787790906942029824), (Int.ofNat 172397197215436916149769841812415971328), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 51), ([(Int.negSucc 366952155606794653177614248738327363583), (Int.negSucc 351417834138212569583865363020617089023), (Int.negSucc 335413539870112531896092800498232459263), (Int.negSucc 318980042055736692934491975181987217407), (Int.negSucc 302160842706607368757818339372981813247), (Int.negSucc 285001707646238105138891889307734245375), (Int.negSucc 267550168325520572899195469073429299199), (Int.negSucc 249855005574336384601406591090636619775), (Int.negSucc 231965726663733130779232357869233897471), (Int.negSucc 213932046855202789985604867934084136959), (Int.negSucc 195803386022186297027575547988652589055), (Int.negSucc 177628390007108421130704737467296120831), (Int.negSucc 159454485180273926610090466153708126207), (Int.negSucc 141327473252291047739039132268579782655), (Int.negSucc 123291171857900668551870530825337438207), (Int.negSucc 105387104823474726338312647255334584319), (Int.negSucc 87654244450469281912043384673843281919), (Int.negSucc 70128806626590470662877232881979097087), (Int.negSucc 52844098195138644084272248867380002815), (Int.negSucc 35830414788175967351133028704430587903), (Int.negSucc 19114986301259810845734456213448425471), (Int.negSucc 2721966358708530938897430738861293567), (Int.ofNat 13327538486529553325313113372082831360), (Int.ofNat 29015404496014278823242478038619783168), (Int.ofNat 44326396322840767832199161270843211776), (Int.ofNat 59248047374877392390509654309225889792), (Int.ofNat 73770519821061431983230324077836107776), (Int.ofNat 87886448892946926295943026854481362944), (Int.ofNat 101590775825836662264704789429505490944), (Int.ofNat 114880573422041997151297788592965812224), (Int.ofNat 127754867798459162730926074492627189760), (Int.ofNat 140214459446372206561982045913530499072), (Int.ofNat 152261746285621880226057963687288766464), (Int.ofNat 163900550960338274714781796081185325056), (Int.ofNat 175135954208826124980019046895321088000), (Int.ofNat 185974135745694452190812071488349274112), (Int.ofNat 196422223744247338570119416493394362368), (Int.ofNat 206488153690670799447118196091052359680), (Int.ofNat 216180537093799779333343705688981897216), (Int.ofNat 225508540301971084040855418995633815552), (Int.ofNat 271700040365122047147798317509172527104), (Int.ofNat 269606448701111689673508061150479122432), (Int.ofNat 266394631053122889914233967483404943360), (Int.ofNat 262099600880543446707753391366835535872), (Int.ofNat 256756609901962364923094260913425874944), (Int.ofNat 250400942791170435245392802325416902656), (Int.ofNat 243067737666879472510934672528604397568), (Int.ofNat 234791830480874012446462298733900988416), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 51), ([(Int.negSucc 194092736048644503613984387963895676927), (Int.negSucc 185876136390003705437049241202388369407), (Int.negSucc 177410953080515996292729788813948223487), (Int.negSucc 168718750282668293564005309267822247935), (Int.negSucc 159822537602238832500371305592275337215), (Int.negSucc 150746522047600611496196133490777915391), (Int.negSucc 141515844523939678052262862658102886399), (Int.negSucc 132156306772964809703141260325071880191), (Int.negSucc 122694094774360576436053475584087425023), (Int.negSucc 113155504520612417302226950919888568319), (Int.negSucc 103566675764014380866066568382567677951), (Int.negSucc 93953338847090281033903973678285062143), (Int.negSucc 84340579094541607162279784220024897535), (Int.negSucc 74752622496573976695755723862968369151), (Int.negSucc 65212645602184560435415557477851201535), (Int.negSucc 55742611691731831727785845210942013439), (Int.negSucc 46363134462408033888973231630204272639), (Int.negSucc 37093369655979258152301064690646122495), (Int.negSucc 27950934327548011685618836884131151871), (Int.negSucc 18951852806246644725774780166064570367), (Int.negSucc 10110527855079258795573887652566401023), (Int.negSucc 1439735098763710323278053541104582655), (Int.ofNat 7049361531523412795319483072899973120), (Int.ofNat 15347175810636588842124332698861305856), (Int.ofNat 23445649276129867246536406805031944192), (Int.ofNat 31338187948545547363840266333757374464), (Int.ofNat 39019588284264733465485412694535176192), (Int.ofNat 46485954821614288856680652282997506048), (Int.ofNat 53734611818086352396765344217639682048), (Int.ofNat 60764010985165206160407072457577463808), (Int.ofNat 67573637204917043899996580507203665920), (Int.ofNat 74163913882794401963491642186320052224), (Int.ofNat 80536109355324551009828027819662245888), (Int.ofNat 86692245541296666051780348007208189952), (Int.ofNat 92635009805762690931484028877930496000), (Int.ofNat 98367670797504593694683255916308987904), (Int.ofNat 103893998835454907700409541808153952256), (Int.ofNat 109218191252160087183323490347972034560), (Int.ofNat 114344802950175528131516118539196956672), (Int.ofNat 119278682304421725599852998698817552384), (Int.ofNat 124024912434465575876802405690624704512), (Int.ofNat 128588757779861395138589625916078424064), (Int.ofNat 132975615842482845817586991552580812800), (Int.ofNat 137190973902146444106751621742398013440), (Int.ofNat 141240370469393492481861144142340423680), (Int.ofNat 145129361209722187807497085676368691200), (Int.ofNat 148863489052753882429830348396164022272), (Int.ofNat 152448258189062896271699337420904333312), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 41), ([(Int.negSucc 287330108244076013983913812755400884223), (Int.negSucc 275166456386832867286045121873983832063), (Int.negSucc 262634807412543312992195609777567432703), (Int.negSucc 249767084376483391592028304896937689087), (Int.negSucc 236597350132593483834913638321989091327), (Int.negSucc 223161440140137431954103317870816526335), (Int.negSucc 209496572376230312684857585032180531199), (Int.negSucc 195640943104106885629725717627966324735), (Int.negSucc 181633317403442048884056478904947310591), (Int.negSucc 167512623214152796465246884244026818559), (Int.negSucc 153317557182023130970841176453274402815), (Int.negSucc 139086209872692107048726534764523159551), (Int.negSucc 124855716983293749761463022891867045887), (Int.negSucc 110661942073329613152922848812299452415), (Int.negSucc 96539195135371558465297576664275877887), (Int.negSucc 82519990068967137611052697672765931519), (Int.negSucc 68634842883968844202683841035496325119), (Int.negSucc 54912111268908448518402529050983661567), (Int.negSucc 41377875078460556178748588023586226175), (Int.negSucc 28055856334983504943598189937629855743), (Int.negSucc 14967376534259316714050689163268718591), (Int.negSucc 2131348396608175861798942809520078847), (Int.ofNat 10435701269091328377455233419140136960), (Int.ofNat 22719581251128807655382590415540584448), (Int.ofNat 34708362000083641243570462864741236736), (Int.ofNat 46392281951098164950902047055242330112), (Int.ofNat 57763637906300535894635307526034292736), (Int.ofNat 68816663120128867124526022515893469184), (Int.ofNat 79547396489246327266033687094240477184), (Int.ofNat 89953545965450232444756975617010827264), (Int.ofNat 100034348980832621802380702302716559360), (Int.ofNat 109790432334401975030391897484733448192), (Int.ofNat 119223673640329176186460247661062651904), (Int.ofNat 128337066097413838177584323443153698816), (Int.ofNat 137134588014720926980909280754925568000), (Int.ofNat 145621078219439211595267566225045061632), (Int.ofNat 153802118198898171422196689602135195648), (Int.ofNat 161683921580869052983878798788767252480), (Int.ofNat 169273231330961631287482586345374744576), (Int.ofNat 176577224864050229943805582207166185472), (Int.ofNat 183603427105204728152799522616084791296), (Int.ofNat 190359631401140620505260265115758886912), (Int.ofNat 196853828080755214854115170768545382400), (Int.ofNat 203094140378002253706285917822013931520), (Int.ofNat 209088767367539247976994874609568317440), (Int.ofNat 214845933519799571887488424979569049600), (Int.ofNat 220373844451338052645493474569933029376), (Int.ofNat 225680648430377973980125280975974301696), (Int.ofNat 225607621383931495861480928420500078592), (Int.ofNat 215548961183199805432465195863101145088), (Int.ofNat 204649056052691196740176496977996939264), (Int.ofNat 192940388730971157519496210344421883904), (Int.ofNat 180454654528014471870441801775398780928), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 41), ([(Int.negSucc 100026099933436106429161596838089850879), (Int.negSucc 95791658009951349370124528229474631679), (Int.negSucc 91429107978931853091705747493334548479), (Int.negSucc 86949562976890653605802315472238018559), (Int.negSucc 82364881052582475556225367529603727359), (Int.negSucc 77687537338708834445997830394158776319), (Int.negSucc 72930488253658960312249169890770943999), (Int.negSucc 68107030779314607158789098900364984319), (Int.negSucc 63230659915406868825579354277848023039), (Int.negSucc 58314927356995256431869359918625587199), (Int.negSucc 53373304280427886729085606397130833919), (Int.negSucc 48419050871866304244176109437179658239), (Int.negSucc 43465094906180069280785022354781634559), (Int.negSucc 38523921298398079223014020477794385919), (Int.negSucc 33607474131814219788062446188033474559), (Int.negSucc 28727072229176458889766512699532902399), (Int.negSucc 23893338902708249112489617527301734399), (Int.negSucc 19116146104236339507577106227957596159), (Int.negSucc 14404572820177690005222265971665797119), (Int.negSucc 9766877222269119347689611515427553279), (Int.negSucc 5210481804731146904645706097664983039), (Int.negSucc 741970512644644279727823160879349759), (Int.ofNat 3632903298567342119608249593574195200), (Int.ofNat 7909199347604691633904186063333621760), (Int.ofNat 12082764688889232415671996782026424320), (Int.ofNat 16150201101232358598030347036199485440), (Int.ofNat 20108826927480753479684245265129144320), (Int.ofNat 23956634633264318914674679265445806080), (Int.ofNat 27692245269051319809696358601934766080), (Int.ofNat 31314860921097265600501231963005255680), (Int.ofNat 34824216122291055873043816349119283200), (Int.ofNat 38220529075523586802375528197170135040), (Int.ofNat 41504453420693026479917229970796052480), (Int.ofNat 44677031157901906431529063012022353920), (Int.ofNat 47739647226384510977799570493276160000), (Int.ofNat 50693986131168532129005024480948387840), (Int.ofNat 53541990914049372210825609896274165760), (Int.ofNat 56285824679186891548979851697953177600), (Int.ofNat 58927834805197458947336229618838405120), (Int.ofNat 61470519912298322822420243887570288640), (Int.ofNat 63916499596854205157672155136676331520), (Int.ofNat 66268486898866879070434970832407101440), (Int.ofNat 68529263432284383073889849901580288000), (Int.ofNat 70701657078306516498916462897292902400), (Int.ofNat 72788522119994897197939035181206732800), (Int.ofNat 74792721681254276080482842209943552000), (Int.ofNat 76717112322528473346862366355221381120), (Int.ofNat 78564530640011906169209248909119979520), (Int.ofNat 80337781712888427411938422234850263040), (Int.ofNat 82039629244615280613428273267490160640), (Int.ofNat 83672787246619470032987536909926400000), (Int.ofNat 85239913118798187085891482845592944640), (Int.ofNat 86743601988263415236160501311927746560), (Int.ofNat 88186382173433717384341466456239636480), (Int.ofNat 89570711651239296045668716903818854400), (Int.ofNat 90898975411230759132691358144475955200), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 33), ([(Int.negSucc 198264166286150642264668580748694913023), (Int.negSucc 189870975926779309403933439174968868863), (Int.negSucc 181223859370627597012796532473938837503), (Int.negSucc 172344844235957613763045874954496114687), (Int.negSucc 163257434649709233692918819425959804927), (Int.negSucc 153986357875926751325044250926997569535), (Int.negSucc 144557295146725631392511356233265971199), (Int.negSucc 134996602733405688484970877678241447935), (Int.negSucc 125331029403263634654453782433855700991), (Int.negSucc 115587436300786019921740259329111490559), (Int.negSucc 105792524972362540956482901623246422015), (Int.negSucc 95972578755600755176006625172968701951), (Int.negSucc 86153222107598900811191072243725631487), (Int.negSucc 76359201682190377403202397519914991615), (Int.negSucc 66614192137468327333351933612012863487), (Int.negSucc 56940628787385408526728039467864555519), (Int.negSucc 47359568357562053225897620212411269119), (Int.negSucc 37890578283895991395664431307888263167), (Int.negSucc 28551654246253575009452152353640677375), (Int.negSucc 19359164967753447966385367043270508543), (Int.negSucc 10327822754777388150420087822186708991), (Int.negSucc 1470677805055802756623987244896616447), (Int.ofNat 7200866015649699142872246315342888960), (Int.ofNat 15677016455578434153255762217347842048), (Int.ofNat 23949541860259859804476657273390759936), (Int.ofNat 32011706532798233602456831345674944512), (Int.ofNat 39858195095305969806265908424591015936), (Int.ofNat 47485028365065326032755844854247849984), (Int.ofNat 54889473092659979223999631217324457984), (Int.ofNat 62069947713843948006934516497398104064), (Int.ofNat 69025926039797576894703434233922191360), (Int.ofNat 75757840575779728796792536676110958592), (Int.ofNat 82266986917335445466644282091665096704), (Int.ofNat 88555430438219536656720745496120918016), (Int.ofNat 94625916260183476099096417736327168000), (Int.ofNat 100481783281626206025804055026736300032), (Int.ofNat 106126882852964077252004517345123893248), (Int.ofNat 111565502515580090886888303584849428480), (Int.ofNat 116802295065740841419109978704787275776), (Int.ofNat 121842213079369694256636607625399631872), (Int.ofNat 126690448922155239268791943255342186496), (Int.ofNat 131352380176692523914246810093131661312), (Int.ofNat 135833520347663873947063225084700262400), (Int.ofNat 140139474647197000019453936634712555520), (Int.ofNat 144275900619192273466529919740086845440), (Int.ofNat 148248473331200334989582598930012569600), (Int.ofNat 152062854841176227293446833943479320576), (Int.ofNat 155724667635450526526681333517460176896), (Int.ofNat 159239471729720368940055814363248852992), (Int.ofNat 162612745127848518148075898918741737472), (Int.ofNat 165849867337915606770293760820510720000), (Int.ofNat 168956105656911682106119233080678940672), (Int.ofNat 171936603949424150672897140021776089088), (Int.ofNat 167222710555736784115615025361030479872), (Int.ofNat 153274536710290955593765074129177804800), (Int.ofNat 138639207027991465655017089292073697280), (Int.ofNat 123344870152477501796499492750491648000), (Int.ofNat 107418737756878742245824966099686391808), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 33), ([(Int.negSucc 25489166994071068456447528147930316799), (Int.negSucc 24410124650260565616942986291891404799), (Int.negSucc 23298437137354992874425442571701452799), (Int.negSucc 22156936362152647736259101287094681599), (Int.negSucc 20988644053833555725635907254589849599), (Int.negSucc 19796739190093675504693784750535475199), (Int.negSucc 18584523392331701079052503576739839999), (Int.negSucc 17355385066093052200424984559170355199), (Int.negSucc 16112763076853436702320676898760294399), (Int.negSucc 14860110737484739750062126522171391999), (Int.negSucc 13600860842665272589512621604156211199), (Int.negSucc 12338392421465137924073599361508966399), (Int.negSucc 11075999796193525663413850311596441599), (Int.negSucc 9816864437329542001867326636634931199), (Int.negSucc 8564029997818483665619755594258841599), (Int.negSucc 7320380798486527384201572976164863999), (Int.negSucc 6088623926578641557017960470544383999), (Int.negSucc 4871275003805928397252210665822617599), (Int.negSucc 3670647584341476666515561930502963199), (Int.negSucc 2488846058125567623633701773823180799), (Int.negSucc 1327761863441061912744570560865894399), (Int.negSucc 189072755151518214504248554133913599), (Int.ofNat 925755167022571883554603398070272000), (Int.ofNat 2015462995104787628888328727271833600), (Int.ofNat 3078992454070612878696364549288755200), (Int.ofNat 4115477591659419589183792457606758400), (Int.ofNat 5124235054156055201913579362267955200), (Int.ofNat 6104753271291961600316166875434188800), (Int.ofNat 7056680852031057383125576139459788800), (Int.ofNat 7979814467875143391496384686116044800), (Int.ofNat 8874086471124961382177086952701952000), (Int.ofNat 9739552465367258642793357256320614400), (Int.ofNat 10576379014494154142606968365042892800), (Int.ofNat 11384831646349270094273023701103411200), (Int.ofNat 12165263278295602810922202667417600000), (Int.ofNat 12918103164597606937838862511531622400), (Int.ofNat 13643846441193126974863836765067673600), (Int.ofNat 14343044321447403999577949062823936000), (Int.ofNat 15016294976493679761163872007041843200), (Int.ofNat 15664235117630451241951128956855910400), (Int.ofNat 16287532283922441490586227816215347200), (Int.ofNat 16886877826224205556804425601148518400), (Int.ofNat 17462980569757178377615439487303680000), (Int.ofNat 18016561129802661994747612169764864000), (Int.ofNat 18548346849500640279141663593463808000), (Int.ofNat 19059067324860369590005535573278720000), (Int.ofNat 19549450479356119585689767261713203200), (Int.ofNat 20020219149069096676995702862328627200), (Int.ofNat 20472088138753224074261537451566694400), (Int.ofNat 20905761709586240892247059097609830400), (Int.ofNat 21321931459966292856612275093504000000), (Int.ofNat 21721274562249341206488519425812070400), (Int.ofNat 22104452320118846626963627485796761600), (Int.ofNat 22472109012722229852963968775933132800), (Int.ofNat 22824870994425833255761162832707584000), (Int.ofNat 23163346020575261774034712890703872000), (Int.ofNat 23488122772580125788265303583699763200), (Int.ofNat 23799770557069901804387679631258419200), (Int.ofNat 24098839156738364887447397857859993600), (Int.ofNat 24385858811814279269610676893096345600), (Int.ofNat 24661340314012826253213046579134464000), (Int.ofNat 24925775195651231716912340135837696000), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 27), ([(Int.negSucc 101935624364361838009771873056036225023), (Int.negSucc 97620345836134807782967903615256100863), (Int.negSucc 93174513583066155081870793813738389503), (Int.negSucc 88609452894353964888280113200851058687), (Int.negSucc 83937248192007695594905859115007868927), (Int.negSucc 79170612762277670833877626405609537535), (Int.negSucc 74322750364971690337417705324491571199), (Int.negSucc 69407211824836297227846030002472615935), (Int.negSucc 64437749764679952234971728016144596991), (Int.negSucc 59428174584968193629530323386168770559), (Int.negSucc 54392214630331887924629680782380630015), (Int.negSucc 49343383227357438185000787603150077951), (Int.negSucc 44294854945520686082076173104198975487), (Int.negSucc 39259353040146527506838468839253999615), (Int.negSucc 34249049610205455224776983102502207487), (Int.negSucc 29275479557734552148061394285646315519), (Int.negSucc 24349468996768413492254130438269829119), (Int.negSucc 19481078337278279033885903585613447167), (Int.negSucc 14679559885908357038600863420174565375), (Int.negSucc 9953329465055611246928718531913580543), (Int.negSucc 5309951266298169879713919531579604991), (Int.negSucc 756134923951935837261196059054440447), (Int.ofNat 3702256373498999234990216615779368960), (Int.ofNat 8060188033491309337570869934238466048), (Int.ofNat 12313427829628645153608941674677927936), (Int.ofNat 16458512667790379568008220020689600512), (Int.ofNat 20492709697286178714628592797206183936), (Int.ofNat 24413973059389319761278479136649641984), (Int.ofNat 28220897480060547937090420119630249984), (Int.ofNat 31912669813173125543408857343342936064), (Int.ofNat 35489019523779311620860337412489871360), (Int.ofNat 38950168980320307136379679909548654592), (Int.ofNat 42296784300851035372009084170434248704), (Int.ofNat 45529927377528742924560073111703126016), (Int.ofNat 48651009588440223343299312293511168000), (Int.ofNat 51661747596255089453745240477932716032), (Int.ofNat 54564121535945235513223581024280117248), (Int.ofNat 57360335805895155608796686400859668480), (Int.ofNat 60052782596793463405798205512300363776), (Int.ofNat 62644008228171402526629279999429967872), (Int.ofNat 65136682305174012588225340040854634496), (Int.ofNat 67533569660446875794535019935864717312), (Int.ofNat 69837505009676424117825056415311462400), (Int.ofNat 72051370219054797546499804476494315520), (Int.ofNat 74178074060654407753648431869397565440), (Int.ofNat 76220534316164809090837756562217369600), (Int.ofNat 78181662078516437957733010761974808576), (Int.ofNat 80064348095267580707330598048047824896), (Int.ofNat 81871450995297977704735472712513748992), (Int.ofNat 83605787241887308356002242416944873472), (Int.ofNat 85270122657651147953353991619870720000), (Int.ofNat 86867165372946335977438711292123676672), (Int.ofNat 88399560056540733586667909470998233088), (Int.ofNat 89869883293113335890367111983376891904), (Int.ofNat 91280639983017351968460184539491205120), (Int.ofNat 92634260645878214394755295461989416960), (Int.ofNat 93933099521324636218100984515317989376), (Int.ofNat 95179433365860427734422479199017107456), (Int.ofNat 90887079859450247305211490411107844096), (Int.ofNat 73775226080391084235964670323736969216), (Int.ofNat 56107571971431748124627079603307937792), (Int.ofNat 37907589646025279226538681701087838208), (Int.ofNat 19197842012872349659317885475282223104), (Int.ofNat 0)], 27), ([(Int.negSucc 1027716416327529180351739067419232043007), (Int.negSucc 984209716759648603507844081022337548287), (Int.negSucc 939386772678928694837948542432646791167), (Int.negSucc 893361765812328081782690855083778768895), (Int.negSucc 846256531474619134392681211467950718975), (Int.negSucc 798199245198805176231078473995766464511), (Int.negSucc 749323027479279976626832631828735590399), (Int.negSucc 699764497924091657452291563409282957311), (Int.negSucc 649662310672222045355862718667412209663), (Int.negSucc 599155702377814332800212661865828843519), (Int.negSucc 548383082406918138692648608230300188671), (Int.negSucc 497480692310597107464665524209906089983), (Int.negSucc 446581358285902559072832576785005674495), (Int.negSucc 395813356374189606660333147426098511871), (Int.negSucc 345299405850600222298203072406797418495), (Int.negSucc 295155801761720538521167922603061411839), (Int.negSucc 245491693143403002947388343283917783039), (Int.negSucc 196408509192230268129714328745914925055), (Int.negSucc 147999531795535076019235947583784353791), (Int.negSucc 100349609394558547562129292644317134847), (Int.negSucc 53535004276499726592644600432546545663), (Int.negSucc 7623363070071653524995469303470882815), (Int.ofNat 37326201474941699415134800426901176320), (Int.ofNat 81262930524628097157006503571164758016), (Int.ofNat 124144154712195849641889206119602061312), (Int.ofNat 165934959073408958724180400218522517504), (Int.ofNat 206607790968693755784335598669436813312), (Int.ofNat 246142024021235943532237262262347235328), (Int.ofNat 284523490238161718117362591789196771328), (Int.ofNat 321743991468642725507026461578586226688), (Int.ofNat 357800800175483628733579129963801477120), (Int.ofNat 392696158280474974013552242007803428864), (Int.ofNat 426436781595331514122440632573066477568), (Int.ofNat 459033376131903148751993247323413020672), (Int.ofNat 490500171424157884727199801389613056000), (Int.ofNat 520854474889574733897957900083049529344), (Int.ofNat 550116250277135955406384168321643708416), (Int.ofNat 578307722362742980902400658604461916160), (Int.ofNat 605453009246981395705445248412095086592), (Int.ofNat 631577782959622858265687403450412826624), (Int.ofNat 656708958497752811951500784914852216832), (Int.ofNat 680874410943473137927573942154091823104), (Int.ofNat 704102719940698646259567770741820620800), (Int.ofNat 726422940505414082697382178202677411840), (Int.ofNat 747864398919072211458797879744245268480), (Int.ofNat 768456512298214119365658641572246323200), (Int.ofNat 788228630323216223188360444900060168192), (Int.ofNat 807209897552123220247286551118329413632), (Int.ofNat 825429134722005361573405223367332593664), (Int.ofNat 842914737455752677421314113191043661824), (Int.ofNat 859694590816358615694080236312330240000), (Int.ofNat 875795998212642555803493475313698996224), (Int.ofNat 891245623232780152787546293089595293696), (Int.ofNat 906069443040193648353365213856523091968), (Int.ofNat 920292712075911978990575782835823575040), (Int.ofNat 933939934873407513264351729468907192320), (Int.ofNat 947034846910139524149152875277600161792), (Int.ofNat 959600402477598714090926510265075761152), (Int.ofNat 971658768667394504158730017455908847616), (Int.ofNat 983231324624158220336003876994454388736), (Int.ofNat 994338665333639613733835307336167587840), (Int.ofNat 1005000609247798532569258068488759541760), (Int.negSucc 13621270987085297131237452350643765247), (Int.negSucc 13621270987085297131237452350643765247)], 26), ([(Int.negSucc 1027716416327529180351739067419232043007), (Int.negSucc 984209716759648603507844081022337548287), (Int.negSucc 939386772678928694837948542432646791167), (Int.negSucc 893361765812328081782690855083778768895), (Int.negSucc 846256531474619134392681211467950718975), (Int.negSucc 798199245198805176231078473995766464511), (Int.negSucc 749323027479279976626832631828735590399), (Int.negSucc 699764497924091657452291563409282957311), (Int.negSucc 649662310672222045355862718667412209663), (Int.negSucc 599155702377814332800212661865828843519), (Int.negSucc 548383082406918138692648608230300188671), (Int.negSucc 497480692310597107464665524209906089983), (Int.negSucc 446581358285902559072832576785005674495), (Int.negSucc 395813356374189606660333147426098511871), (Int.negSucc 345299405850600222298203072406797418495), (Int.negSucc 295155801761720538521167922603061411839), (Int.negSucc 245491693143403002947388343283917783039), (Int.negSucc 196408509192230268129714328745914925055), (Int.negSucc 147999531795535076019235947583784353791), (Int.negSucc 100349609394558547562129292644317134847), (Int.negSucc 53535004276499726592644600432546545663), (Int.negSucc 7623363070071653524995469303470882815), (Int.ofNat 37326201474941699415134800426901176320), (Int.ofNat 81262930524628097157006503571164758016), (Int.ofNat 124144154712195849641889206119602061312), (Int.ofNat 165934959073408958724180400218522517504), (Int.ofNat 206607790968693755784335598669436813312), (Int.ofNat 246142024021235943532237262262347235328), (Int.ofNat 284523490238161718117362591789196771328), (Int.ofNat 321743991468642725507026461578586226688), (Int.ofNat 357800800175483628733579129963801477120), (Int.ofNat 392696158280474974013552242007803428864), (Int.ofNat 426436781595331514122440632573066477568), (Int.ofNat 459033376131903148751993247323413020672), (Int.ofNat 490500171424157884727199801389613056000), (Int.ofNat 520854474889574733897957900083049529344), (Int.ofNat 550116250277135955406384168321643708416), (Int.ofNat 578307722362742980902400658604461916160), (Int.ofNat 605453009246981395705445248412095086592), (Int.ofNat 631577782959622858265687403450412826624), (Int.ofNat 656708958497752811951500784914852216832), (Int.ofNat 680874410943473137927573942154091823104), (Int.ofNat 704102719940698646259567770741820620800), (Int.ofNat 726422940505414082697382178202677411840), (Int.ofNat 747864398919072211458797879744245268480), (Int.ofNat 768456512298214119365658641572246323200), (Int.ofNat 788228630323216223188360444900060168192), (Int.ofNat 807209897552123220247286551118329413632), (Int.ofNat 825429134722005361573405223367332593664), (Int.ofNat 842914737455752677421314113191043661824), (Int.ofNat 859694590816358615694080236312330240000), (Int.ofNat 875795998212642555803493475313698996224), (Int.ofNat 891245623232780152787546293089595293696), (Int.ofNat 906069443040193648353365213856523091968), (Int.ofNat 920292712075911978990575782835823575040), (Int.ofNat 933939934873407513264351729468907192320), (Int.ofNat 947034846910139524149152875277600161792), (Int.ofNat 959600402477598714090926510265075761152), (Int.ofNat 971658768667394504158730017455908847616), (Int.ofNat 983231324624158220336003876994454388736), (Int.ofNat 994338665333639613733835307336167587840), (Int.ofNat 1005000609247798532569258068488759541760), (Int.ofNat 1015236209152680527051605895351608803328), (Int.negSucc 10008571207818617412366458430542577663)], 24)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0 : bcell2Pre 64 2 hd0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1 : bcell2Pre 64 2 hd1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c40 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c50 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 50) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c60 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 60) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 1 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 61)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_apos : ([hd0, hd1].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 13091039377642545130 13918068403613856695 [hd0, hd1] = true := by decide +kernel

theorem lf_prec : ∀ cl ∈ [hd0, hd1], bcell2Pre 64 2 cl = true := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact lf_pre0
  · exact lf_pre1

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0, hd1], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 61 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 61) by omega) with h | h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 50 lf_c50 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 1 60 lf_c60 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [2129 / 3000, 1509 / 2000], every m ≥ 30, every level z ∈ (0, g(0)], every ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (2129 / 3000 : ℝ) ≤ a → a ≤ 1509 / 2000 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 13091039377642545130 ≤ (2129 / 3000 : ℝ) := by norm_num [vz, D]
  have hq : (1509 / 2000 : ℝ) ≤ vz 13918068403613856695 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0, hd1], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := List.all_eq_true.1 lf_apos cl hcl
    simpa using h)
  exact leaf_sound [hd0, hd1] lf_prec lf_cen hA 13091039377642545130 13918068403613856695 lf_cover m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)

end WDG234HQ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

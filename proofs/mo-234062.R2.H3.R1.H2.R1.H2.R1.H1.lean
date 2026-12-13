import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H2_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H2.R1.H1 — the Huber band on a ∈ [49 / 100, 111 / 200] (cell A), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
Quadrature route (wDG runs 12-13; port of wDH10.7 to a Lean kernel check): per a-subcell, kernel-checked one-sided enclosures of
G1'' = (1 - b t) g'' - 2 b g' and F2 = 2 G2'' on 64 t-pieces, block configurations for t_z, scaled last pieces, xi-steps at the centres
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

/-! ## Leaf data and kernel checks: cell A, a ∈ [49 / 100, 111 / 200] (3 subcells, centres 0..100 shared by all subcells) -/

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

-- subcell a ∈ [49/100, 307/600]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 9038904596117680291), (Int.ofNat 9438584051048053911)⟩, [(Int.negSucc 43536671547188051967), (Int.negSucc 41722476729443811327), (Int.negSucc 39783281298809815039), (Int.negSucc 37731235810259238911), (Int.negSucc 35580057389396656127), (Int.negSucc 33344676079800942591), (Int.negSucc 31040850829932232703), (Int.negSucc 28684774533190647807), (Int.negSucc 26292687002625114111), (Int.negSucc 23880512835950739455), (Int.negSucc 21463538116801331199), (Int.negSucc 19056136200579448831), (Int.negSucc 16671548863206653951), (Int.negSucc 14321725233189355519), (Int.negSucc 12017217488908451839), (Int.negSucc 9767129495742971903), (Int.negSucc 7579112489879601151), (Int.negSucc 5459400602222067711), (Int.negSucc 3412878400711294975), (Int.negSucc 1443172604939599871), (Int.ofNat 447239439115091968), (Int.ofNat 2256911181031669760), (Int.ofNat 3985303895982211072), (Int.ofNat 5632664004544430080), (Int.ofNat 7199904340176273408), (Int.ofNat 8688492063286624256), (Int.ofNat 10100345067832082432), (Int.ofNat 11437737999262023680), (Int.ofNat 12703218408401928192), (Int.ofNat 13899533099441586176), (Int.ofNat 15029564380188508160), (Int.ofNat 16096275675903688704), (Int.ofNat 17102665804861669376), (Int.ofNat 18051731121133060096), (Int.ofNat 18946434689637810176), (Int.ofNat 19789681659842920448), (Int.ofNat 20584300032848560128), (Int.ofNat 21333026066082562048), (Int.ofNat 22038493619617267712), (Int.ofNat 22703226815214780416), (Int.ofNat 23329635447741612032), (Int.ofNat 23920012655702573056), (Int.ofNat 24476534422286368768), (Int.ofNat 25001260537488605184), (Int.ofNat 25496136706437414912), (Int.ofNat 25962997538019606528), (Int.ofNat 26403570190603255808), (Int.ofNat 26819478490139590656), (Int.ofNat 27212247368206385152), (Int.ofNat 27583307496059568128), (Int.ofNat 27934000014952497152), (Int.ofNat 28265581282829795328), (Int.ofNat 28579227575286497280), (Int.ofNat 28876039692490899456), (Int.ofNat 29157047435849105408), (Int.ofNat 29423213927618052096), (Int.ofNat 29675439755263737856), (Int.ofNat 29914566927998517248), (Int.ofNat 30141382638652358656), (Int.ofNat 30356622828042715136), (Int.ofNat 30560975551926894592), (Int.ofNat 30755084153691045888), (Int.ofNat 30939550247070728192), (Int.ofNat 31114936515261628416)], [(Int.negSucc 55285523466629939199), (Int.negSucc 52978074240914817023), (Int.negSucc 50408484545293713407), (Int.negSucc 47603093178511523839), (Int.negSucc 44591476684554764287), (Int.negSucc 41405689054470602751), (Int.negSucc 38079440973887176703), (Int.negSucc 34647260043174477823), (Int.negSucc 31143671975517356031), (Int.negSucc 27602438411415191551), (Int.negSucc 24055880366306623487), (Int.negSucc 20534308309649326079), (Int.negSucc 17065571355790934015), (Int.negSucc 13674729844166885375), (Int.negSucc 10383848345314525183), (Int.negSucc 7211900281762611199), (Int.negSucc 4174771110719520767), (Int.negSucc 1285344392063746047), (Int.ofNat 1446346079283970048), (Int.ofNat 4012914801662492672), (Int.ofNat 6409389437041508352), (Int.ofNat 8632956008949350400), (Int.ofNat 10682696340804206592), (Int.ofNat 12559327427702030336), (Int.ofNat 14264950247418494976), (Int.ofNat 15802813487144501248), (Int.ofNat 17177095870600970240), (Int.ofNat 18392709254608846848), (Int.ofNat 19455123434336419840), (Int.ofNat 20351400903773782016), (Int.ofNat 21073683906067169280), (Int.ofNat 21661830047799967744), (Int.ofNat 22122263739224817664), (Int.ofNat 22461382634642604032), (Int.ofNat 22685495813025562624), (Int.ofNat 22800774741872345088), (Int.ofNat 22813215316206682112), (Int.ofNat 22728609379873980416), (Int.ofNat 22552524272890281984), (Int.ofNat 22290289095012777984), (Int.ofNat 21946986524582084608), (Int.ofNat 21527449175450451968), (Int.ofNat 21036259611091402752), (Int.ofNat 20477753260446318592), (Int.ofNat 19856023593460695040), (Int.ofNat 19174929016217927680), (Int.ofNat 18438101034413850624), (Int.ofNat 17648953312499728384), (Int.ofNat 16810691322930266112), (Int.ofNat 15926322337633271808), (Int.ofNat 14998665563008401408), (Int.ofNat 14030362261218918400), (Int.ofNat 13023885734933692416), (Int.ofNat 11981551081684467712), (Int.ofNat 10905524647843856384), (Int.ofNat 9797833131623972864), (Int.ofNat 8660372300467535872), (Int.ofNat 7494915300920393728), (Int.ofNat 6303120549459525632), (Int.ofNat 5086539200551976960), (Int.ofNat 3846622194964627456), (Int.ofNat 2584726895589326848), (Int.ofNat 1302123322410008576), (Int.ofNat 0)], [((Int.ofNat 11278242759321845760), (Int.ofNat 11712400903968391168)), ((Int.ofNat 11265055384227807232), (Int.ofNat 11707510798204010496)), ((Int.ofNat 11243117199579152384), (Int.ofNat 11692858311283048448)), ((Int.ofNat 11212488773742886912), (Int.ofNat 11668496602217054208)), ((Int.ofNat 11173253737198125056), (Int.ofNat 11634513176904597504)), ((Int.ofNat 11125517661801283584), (Int.ofNat 11591028298355834880)), ((Int.ofNat 11069406680306417664), (Int.ofNat 11538192855247880192)), ((Int.ofNat 11005065887261655040), (Int.ofNat 11476185774693548032)), ((Int.ofNat 10932657566311776256), (Int.ofNat 11405211078527811584)), ((Int.ofNat 10852359291285798912), (Int.ofNat 11325494689580187648)), ((Int.ofNat 10764361948700082176), (Int.ofNat 11237281095156236288)), ((Int.ofNat 10668867727076098048), (Int.ofNat 11140829969817534464)), ((Int.ofNat 10566088115787661312), (Int.ofNat 11036412849533485056)), ((Int.ofNat 10456241950464933888), (Int.ofNat 10924309936426975232)), ((Int.ofNat 10339553537586888704), (Int.ofNat 10804807097884082176)), ((Int.ofNat 10216250884032036864), (Int.ofNat 10678193107910000640)), ((Int.ofNat 10086564052022067200), (Int.ofNat 10544757163228659712)), ((Int.ofNat 9950723653349933056), (Int.ofNat 10404786691792437248)), ((Int.ofNat 9808959491985637376), (Int.ofNat 10258565459557220352)), ((Int.ofNat 9661499358884921344), (Int.ofNat 10106371970556755968)), ((Int.ofNat 9508567978715643904), (Int.ofNat 9948478147341058048)), ((Int.ofNat 9350386104861196288), (Int.ofNat 9785148273021943808)), ((Int.ofNat 9187169756359163904), (Int.ofNat 9616638172159016960)), ((Int.ofNat 9019129588034306048), (Int.ofNat 9443194605672595456)), ((Int.ofNat 8846470384346726400), (Int.ofNat 9265054853946671104)), ((Int.ofNat 8669390665848717312), (Int.ofNat 9082446462704418816)), ((Int.ofNat 8488082397277978624), (Int.ofNat 8895587127413178368)), ((Int.ofNat 8302730785912258560), (Int.ofNat 8704684693452226560)), ((Int.ofNat 8113514159481552896), (Int.ofNat 8509937251457695744)), ((Int.ofNat 7920603912799780864), (Int.ofNat 8311533309255483392)), ((Int.ofNat 7724164513653587968), (Int.ofNat 8109652024125030400)), ((Int.ofNat 7524353558603366400), (Int.ofNat 7904463481351438336)), ((Int.ofNat 7321321870307885056), (Int.ofNat 7696129006801780736)), ((Int.ofNat 7115213629359652864), (Int.ofNat 7484801503442501632)), ((Int.ofNat 6906166533215485952), (Int.ofNat 7270625803157635072)), ((Int.ofNat 6694311977071673344), (Int.ofNat 7053739027005964288)), ((Int.ofNat 6479775250912378880), (Int.ofNat 6834270948095426560)), ((Int.ofNat 6262675748805410816), (Int.ofNat 6612344352477806592)), ((Int.ofNat 6043127186116837376), (Int.ofNat 6388075394657943552)), ((Int.ofNat 5821237821809098752), (Int.ofNat 6161573944697552896)), ((Int.ofNat 5597110682836271104), (Int.ofNat 5932943925084946432)), ((Int.ofNat 5370843788472221696), (Int.ofNat 5702283635692929024)), ((Int.ofNat 5142530372659052544), (Int.ofNat 5469686065868570624)), ((Int.ofNat 4912259102832328704), (Int.ofNat 5235239192899878912)), ((Int.ofNat 4680114294182903808), (Int.ofNat 4999026266691600384)), ((Int.ofNat 4446176118080274432), (Int.ofNat 4761126080297828352)), ((Int.ofNat 4210520804389027840), (Int.ofNat 4521613226663739392)), ((Int.ofNat 3973220836688527360), (Int.ofNat 4280558341559681024)), ((Int.ofNat 3734345140278394880), (Int.ofNat 4038028333244481536)), ((Int.ofNat 3493959262902681600), (Int.ofNat 3794086599109640192)), ((Int.ofNat 3252125547555192832), (Int.ofNat 3548793230025818112)), ((Int.ofNat 3008903297936392192), (Int.ofNat 3302205202576179200)), ((Int.ofNat 2764348936226340864), (Int.ofNat 3054376560132882432)), ((Int.ofNat 2518516153307889664), (Int.ofNat 2805358582927720448)), ((Int.ofNat 2271456051842777088), (Int.ofNat 2555199947989319680)), ((Int.ofNat 2023217282099970048), (Int.ofNat 2303946879332777984)), ((Int.ofNat 1773846170922123264), (Int.ofNat 2051643288972165120)), ((Int.ofNat 1523386844031483904), (Int.ofNat 1798330909359865856)), ((Int.ofNat 1271881341960454144), (Int.ofNat 1544049417638641664)), ((Int.ofNat 1019369729741029376), (Int.ofNat 1288836552243281920)), ((Int.ofNat 765890200789319680), (Int.ofNat 1032728222422269952)), ((Int.ofNat 511479175203258368), (Int.ofNat 775758610914344960)), ((Int.ofNat 256171392607715328), (Int.ofNat 517960270367162368)), ((Int.ofNat 0), (Int.ofNat 259364213917483008))], [(Int.ofNat 236981088960905216), (Int.ofNat 172797790152294400)], [(0, 8, 90), (8, 8, 101), (16, 8, 100), (24, 8, 87), (32, 8, 70), (40, 8, 52), (48, 8, 40), (56, 6, 32)], [29, 27], [([(Int.negSucc 1019837902369986176739103557033341747199), (Int.negSucc 977272977040140053225560580489723510783), (Int.negSucc 929872413550576329522408810327287267327), (Int.negSucc 878122076980951035049129628535294525439), (Int.negSucc 822567558268768243114928220265049489407), (Int.negSucc 763800149183416039048386617103175647231), (Int.negSucc 702441702115225953514613935424000753663), (Int.negSucc 639129138871702542258348617661975363583), (Int.negSucc 574499346447929031270329050744552947711), (Int.negSucc 509175117185706075084375793308671148031), (Int.negSucc 443752668585032664516122123271413956607), (Int.negSucc 378791130118748506219238231553374945279), (Int.negSucc 314804227271903890020246855357202169855), (Int.negSucc 252254241712464633091890418140227567615), (Int.negSucc 191548192926229451132478081804579897343), (Int.negSucc 133036078782788693645958933705339699199), (Int.negSucc 77010934245759162080545558947679961087), (Int.negSucc 23710419046977713839626542087372013567), (Int.ofNat 26680375966564619764704730574453997568), (Int.ofNat 74025212335868927426011874218005757952), (Int.ofNat 118232366613842043479862130206239096832), (Int.ofNat 159249930096681692335407101238470246400), (Int.ofNat 197060965415968710456298440742951452672), (Int.ofNat 231678698796740255182873297319389822976), (Int.ofNat 263141886438328724249323670186508681216), (Int.ofNat 291510456041920201938235079190032416768), (Int.ofNat 316861491454549258855941232844959907840), (Int.ofNat 339285600441918570100934594632894906368), (Int.ofNat 358883682915633171643872484905126461440), (Int.ofNat 375417084013376226135578538695884537856), (Int.ofNat 388740853705472910126350829607169556480), (Int.ofNat 399590235059957548187157005669503074304), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 90), ([(Int.negSucc 1019837902370120550382455863729872437247), (Int.negSucc 977340748323475720915415483252587102207), (Int.negSucc 931915479694017737487171949832899133439), (Int.negSucc 883846720823849684026763816577565458431), (Int.negSucc 833455792661633262383185084454176555007), (Int.negSucc 781092428519187499780584113160335654911), (Int.negSucc 727125778640892535084095151802148716543), (Int.negSucc 671935158345343258343174633642931519487), (Int.negSucc 574499346447929031270329050744552947711), (Int.negSucc 509175117185706075084375793308671148031), (Int.negSucc 443752668585032664516122123271413956607), (Int.negSucc 378791130118748506219238231553374945279), (Int.negSucc 314804227271903890020246855357202169855), (Int.negSucc 252254241712464633091890418140227567615), (Int.negSucc 191548192926229451132478081804579897343), (Int.negSucc 133036078782788693645958933705339699199), (Int.negSucc 77010934245759162080545558947679961087), (Int.negSucc 23710419046977713839626542087372013567), (Int.ofNat 26680375966564619764704730574453997568), (Int.ofNat 74025212335868927426011874218005757952), (Int.ofNat 118232366613842043479862130206239096832), (Int.ofNat 159249930096681692335407101238470246400), (Int.ofNat 197060965415968710456298440742951452672), (Int.ofNat 231678698796740255182873297319389822976), (Int.ofNat 263141886438328724249323670186508681216), (Int.ofNat 291510456041920201938235079190032416768), (Int.ofNat 316861491454549258855941232844959907840), (Int.ofNat 339285600441918570100934594632894906368), (Int.ofNat 358883682915633171643872484905126461440), (Int.ofNat 375417084013376226135578538695884537856), (Int.ofNat 388740853705472910126350829607169556480), (Int.ofNat 399590235059957548187157005669503074304), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 90), ([(Int.negSucc 889563118363544724115375745830647496703), (Int.negSucc 852494579542372847241467140262313590783), (Int.negSucc 812871965477321945245440417532603269119), (Int.negSucc 770943542404364392548184806499534503935), (Int.negSucc 726989585516668387708040625732855005183), (Int.negSucc 681315152956056586304491774545783422975), (Int.negSucc 634242239464803515077633072808708800511), (Int.negSucc 586101706365937226459206309083793588223), (Int.negSucc 574499346447929031270329050744552947711), (Int.negSucc 509175117185706075084375793308671148031), (Int.negSucc 443752668585032664516122123271413956607), (Int.negSucc 389364536610809388571952416022851485695), (Int.negSucc 340641451623836555310803999489110573055), (Int.negSucc 292628676148869365268262670698083778559), (Int.negSucc 245541817589332450535644016280097259519), (Int.negSucc 199566890690679038300705338611688538111), (Int.negSucc 77010934245759162080545558947679961087), (Int.negSucc 23710419046977713839626542087372013567), (Int.ofNat 26680375966564619764704730574453997568), (Int.ofNat 74025212335868927426011874218005757952), (Int.ofNat 118232366613842043479862130206239096832), (Int.ofNat 159249930096681692335407101238470246400), (Int.ofNat 197060965415968710456298440742951452672), (Int.ofNat 231678698796740255182873297319389822976), (Int.ofNat 263141886438328724249323670186508681216), (Int.ofNat 291510456041920201938235079190032416768), (Int.ofNat 316861491454549258855941232844959907840), (Int.ofNat 339285600441918570100934594632894906368), (Int.ofNat 358883682915633171643872484905126461440), (Int.ofNat 375417084013376226135578538695884537856), (Int.ofNat 388740853705472910126350829607169556480), (Int.ofNat 399590235059957548187157005669503074304), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 101), ([(Int.negSucc 993089857304431459252164715918208794623), (Int.negSucc 951707307636542744535236738160057647103), (Int.negSucc 907473441218748014856762797822018846719), (Int.negSucc 860665417339427922060563038953554313215), (Int.negSucc 811596129424404137313461079718445973503), (Int.negSucc 760606138070534057569534160180353171455), (Int.negSucc 708054911544944630140377882536309686271), (Int.negSucc 654311816582036822697688466835053215743), (Int.negSucc 599747290173208302651336612747270946815), (Int.negSucc 544724579115021963225076771012485316607), (Int.negSucc 489592365428293009158120642467961241599), (Int.negSucc 434678511417567218541616283003729739775), (Int.negSucc 380285067581724545739770767195489959935), (Int.negSucc 326684598586405086658653787337900687359), (Int.negSucc 274117804075153687302981511833316229119), (Int.negSucc 222792347060527002180849543539035471871), (Int.negSucc 77010934245759162080545558947679961087), (Int.negSucc 23710419046977713839626542087372013567), (Int.ofNat 26680375966564619764704730574453997568), (Int.ofNat 74025212335868927426011874218005757952), (Int.ofNat 118232366613842043479862130206239096832), (Int.ofNat 159249930096681692335407101238470246400), (Int.ofNat 197060965415968710456298440742951452672), (Int.ofNat 231678698796740255182873297319389822976), (Int.ofNat 263141886438328724249323670186508681216), (Int.ofNat 291510456041920201938235079190032416768), (Int.ofNat 316861491454549258855941232844959907840), (Int.ofNat 339285600441918570100934594632894906368), (Int.ofNat 358883682915633171643872484905126461440), (Int.ofNat 375417084013376226135578538695884537856), (Int.ofNat 388740853705472910126350829607169556480), (Int.ofNat 399590235059957548187157005669503074304), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 101), ([(Int.negSucc 785325765031550137697056993519681404927), (Int.negSucc 752600848713198965642427110537442623487), (Int.negSucc 717621138942374958339811750755266723839), (Int.negSucc 680605810578817330416772401197117079551), (Int.negSucc 641802296689332059817899423280333324287), (Int.negSucc 601479909269504909079869430126012792831), (Int.negSucc 559922912316002089868160281927781187583), (Int.negSucc 517423397436785441884049918121704685567), (Int.negSucc 474274302588602397083553158293463498751), (Int.negSucc 430762879792312700715406732642826059775), (Int.negSucc 387164863386290030625184723349222195199), (Int.negSucc 343739523680515500857229714830888271871), (Int.negSucc 300725719261013664344991689360793403391), (Int.negSucc 258338991604711275540751461967116369919), (Int.negSucc 216769683640115086106835949472857456639), (Int.negSucc 176182013250436059111444539483602550783), (Int.negSucc 136713995417026941409034588974682734591), (Int.negSucc 98478083008866719813899443635174244351), (Int.negSucc 61562385128436886268140629615177629695), (Int.negSucc 26032321483702579414187111372619251711), (Int.ofNat 8067420916517587047191449213157244928), (Int.ofNat 40710748820816365601538136064613416960), (Int.ofNat 71887944571123108455773102152364326912), (Int.ofNat 101603453165684940473665960952914247680), (Int.ofNat 263141886438328724249323670186508681216), (Int.ofNat 291510456041920201938235079190032416768), (Int.ofNat 316861491454549258855941232844959907840), (Int.ofNat 339285600441918570100934594632894906368), (Int.ofNat 358883682915633171643872484905126461440), (Int.ofNat 375417084013376226135578538695884537856), (Int.ofNat 388740853705472910126350829607169556480), (Int.ofNat 399590235059957548187157005669503074304), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 100), ([(Int.negSucc 918167258320689172550005722313687826431), (Int.negSucc 879906770720887384039659732564885635071), (Int.negSucc 839010080904731148323891939539639336959), (Int.negSucc 795733438175401663836036581741914226687), (Int.negSucc 750366130049854391259157512215983030271), (Int.negSucc 703223023896040666080568718092830507007), (Int.negSucc 654636468283280395242188248123227242495), (Int.negSucc 604947963468922234003125113345741422591), (Int.negSucc 554499999222920500147861572185634111487), (Int.negSucc 503628417576931029962567045316391993343), (Int.negSucc 452655594610744428526848400706817228799), (Int.negSucc 401884657409042236874562509238087712767), (Int.negSucc 351594868594829965942538038130295963647), (Int.negSucc 302038229484932207044075601269337620479), (Int.negSucc 253437280396488248162271399424200540159), (Int.negSucc 205984017428835260018350083067185463295), (Int.negSucc 159839801437147453868573048580182376447), (Int.negSucc 115136107214432014384359491238140837887), (Int.negSucc 71975947926257599570759156784718413823), (Int.negSucc 30435809327424420729675323640253513727), (Int.ofNat 9432062558574468104629730496512786432), (Int.ofNat 47597160685909108184549544700401418240), (Int.ofNat 84048123609603011126275358153693462528), (Int.ofNat 118790148219960213933809118226593873920), (Int.ofNat 263141886438328724249323670186508681216), (Int.ofNat 291510456041920201938235079190032416768), (Int.ofNat 316861491454549258855941232844959907840), (Int.ofNat 339285600441918570100934594632894906368), (Int.ofNat 358883682915633171643872484905126461440), (Int.ofNat 375417084013376226135578538695884537856), (Int.ofNat 388740853705472910126350829607169556480), (Int.ofNat 399590235059957548187157005669503074304), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 100), ([(Int.negSucc 655170618971660696999837974365890150399), (Int.negSucc 627869332505873371420491582934509158399), (Int.negSucc 598686948427236776357992229410701311999), (Int.negSucc 567806316878853754256532897890146713599), (Int.negSucc 535433862866437464297705924007978598399), (Int.negSucc 501794264243053542978609099568683417599), (Int.negSucc 467124672808553708926839168645149491199), (Int.negSucc 431668770673096538142705245091161702399), (Int.negSucc 395670946026893513223767832294693273599), (Int.negSucc 359370843476918631596931945381809356799), (Int.negSucc 322998498818746187437307216642703359999), (Int.negSucc 286770212468120819555982888423496089599), (Int.negSucc 250885256032597788746046104934128025599), (Int.negSucc 215523448447375909380755124236845055999), (Int.negSucc 180843586354357840785750758472548351999), (Int.negSucc 146982671157267068523073373430035251199), (Int.negSucc 114055844068561595475771580393036185599), (Int.negSucc 82156920698341953564849360583891353599), (Int.negSucc 51359407478945196475456112194014412799), (Int.negSucc 21717881851312337062401146336418201599), (Int.ofNat 6730375330506831742469828740802150400), (Int.ofNat 33963595352894741687511665898160128000), (Int.ofNat 59973671103699220497869910669105561600), (Int.ofNat 84764310894021941688723562114842624000), (Int.ofNat 108349251687218331053484238231201382400), (Int.ofNat 130750572350575633144193050986990796800), (Int.ofNat 151997134708528579272208184874998169600), (Int.ofNat 172123169234240312103292366649032704000), (Int.ofNat 191167013273949681290053816604531097600), (Int.ofNat 209170002679417156008880252138605772800), (Int.ofNat 226175512456659600476101209539739648000), (Int.ofNat 242228138324493453746488768464106291200), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 87), ([(Int.negSucc 806739300085913176615593003912311865343), (Int.negSucc 773122071081620830484759313919690932223), (Int.negSucc 737188567006927405576542461219905208319), (Int.negSucc 699163938978497638658988976326045597695), (Int.negSucc 659302366838661223619804159069204250623), (Int.negSucc 617880505932878359505943098799618523135), (Int.negSucc 575190371304996373599183550982161170431), (Int.negSucc 531532019046207736446101774853749080063), (Int.negSucc 487206374673944728549931906421066039295), (Int.negSucc 442508522730922365832494074756855758847), (Int.negSucc 397721716023879131592397421511547289599), (Int.negSucc 353112294405294994615927387923001901055), (Int.negSucc 308925629435723831815182034265771606015), (Int.negSucc 265383139777303116932412726382333788159), (Int.negSucc 222680358453088155880283702756607262719), (Int.negSucc 180985981087318247884887625249201324031), (Int.negSucc 140441785925933677654353003011287023615), (Int.negSucc 101163292098513895668088072060163588095), (Int.negSucc 63241011184879871065444869056399147007), (Int.negSucc 26742146696957002738265011360288997375), (Int.ofNat 8287395872499339034478291200816185344), (Int.ofNat 41820811785487972111917079901325230080), (Int.ofNat 73848118411845127866577826671782526976), (Int.ofNat 104373881951910132436932629761768816640), (Int.ofNat 133415017309803772409308626651514404864), (Int.ofNat 160998711128861731133374201641721397248), (Int.ofNat 187160502194507908683686389717040889856), (Int.ofNat 211942539936465797948018100364839485440), (Int.ofNat 235392030751017981129764184026498727936), (Int.ofNat 257559873221147371868598840593490116608), (Int.ofNat 278499476826739057774140462455880417280), (Int.ofNat 298265754162990410503985143390176018432), (Int.ofNat 408083737528585110843642877432796545024), (Int.ofNat 414339377002916090746586899609353715712), (Int.ofNat 418473535448092143745655849361168400384), (Int.ofNat 420600056345620113238822168746900062208), (Int.ofNat 420829544436495587886301524458567892992), (Int.ofNat 419268840381849675240688415048525152256), (Int.ofNat 416020643478129623810359205404442886144), (Int.ofNat 411183258264699606784090382991196422144), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 87), ([(Int.negSucc 506874638092342281860997687369239887871), (Int.negSucc 485752919113976605298167731375216525311), (Int.negSucc 463175883544604601692389176548429660159), (Int.negSucc 439284993924557914349415499504338075647), (Int.negSucc 414239951554588238106188459188275904511), (Int.negSucc 388214579103420793940022734183221690367), (Int.negSucc 361392349744671731102028463418759970815), (Int.negSucc 333961788845351668199252564175048671231), (Int.negSucc 306111968033339641587531661007753576447), (Int.negSucc 278028289049668212293743778806653517823), (Int.negSucc 249888719750730293256791405011717324799), (Int.negSucc 221860601576717251348007057597638115327), (Int.negSucc 194098101581274117406738082045318135807), (Int.negSucc 166740337201999221640599076901832622079), (Int.negSucc 139910161918679287060706885731992207359), (Int.negSucc 113713567262252437656266418128594927615), (Int.negSucc 88239632563665728838493535428681924607), (Int.negSucc 63560938540124942839686517929277390847), (Int.negSucc 39734353654911878541843503946770939903), (Int.negSucc 16802101902546318698140756407629119487), (Int.ofNat 5206974276762922016096245247348047872), (Int.ofNat 26276033454970795651283126070584279040), (Int.ofNat 46398803541389602888222597809111564288), (Int.ofNat 65578153481593467346196552772558520320), (Int.ofNat 83824710916883212371284340484847173632), (Int.ofNat 101155557226584541535220597759645057024), (Int.ofNat 117593021444374210639000707826584649728), (Int.ofNat 133163586074494443751838963120964894720), (Int.ofNat 147896910915381773442435952093081632768), (Int.ofNat 161824975567913620624205683535804104704), (Int.ofNat 174981337230536337187346589673995632640), (Int.ofNat 187400497509672735196713809973205794816), (Int.ofNat 199117370074043802006710643841516437504), (Int.ofNat 210166839902936269851698821131229200384), (Int.ofNat 220583404407511108100770652082829000704), (Int.ofNat 230400886719678944328896118517024161792), (Int.ofNat 239652211773368624099755060185123520512), (Int.ofNat 248369236379038360537695375779998728192), (Int.ofNat 256582625188429088066737659150858190848), (Int.ofNat 264321765227677620956785053965079281664), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 70), ([(Int.negSucc 670127681507831458087309757690618576895), (Int.negSucc 642203126786169617416977023770417954815), (Int.negSucc 612354530379050078734187639333590138879), (Int.negSucc 580768916763628437976532580795326398463), (Int.negSucc 547657423476415293333402276628493500415), (Int.negSucc 513249857600331047834752836073815015423), (Int.negSucc 477788784936097170704170977183072780287), (Int.negSucc 441523450676915107920589545751630053375), (Int.negSucc 404703822215326617595611061193606692863), (Int.negSucc 367575015068125481344272583753551839231), (Int.negSucc 330372316578620784752371624990631526399), (Int.negSucc 293316965141689946143329710205990600703), (Int.negSucc 256612781588875964739987052075463737343), (Int.negSucc 220443689989187192612349092432382525439), (Int.negSucc 184972112194867985934614322785791508479), (Int.negSucc 150338177250753471733443112608032882687), (Int.negSucc 116659654958352132527961348150074015743), (Int.negSucc 84032502669024731209175413915138392063), (Int.negSucc 52531904912802936905232957730740764671), (Int.negSucc 22213685093394682892593193705835331583), (Int.ofNat 6884024840718836467888698869621456896), (Int.ofNat 34738959212226197104726519958963486720), (Int.ofNat 61342825829577682764275678136431017984), (Int.ofNat 86699417661885331291262481948485877760), (Int.ofNat 110822785277257307058582798621606936576), (Int.ofNat 133735511587254484379313755421862264832), (Int.ofNat 155467117310499578489277199137483259904), (Int.ofNat 176052614376638850058260669765999656960), (Int.ofNat 195531215345280858939675167443201818624), (Int.ofNat 213945199735227703300577714418401411072), (Int.ofNat 231338932771927209177101229702533611520), (Int.ofNat 247758028261600635311067810436416012288), (Int.ofNat 263248644788865634957599083812955881472), (Int.ofNat 277856903008677147309485829307406221312), (Int.ofNat 291628411180794089759738600144683139072), (Int.ofNat 304607886115380621980075746178373779456), (Int.ofNat 316838857135033303273636030967936188416), (Int.ofNat 328363441420072975817556851047222214656), (Int.ofNat 339222180024304848582916982432872792064), (Int.ofNat 349453924881148967169952378272037732352), (Int.ofNat 404850443608117957799455970242255126528), (Int.ofNat 397111345499324198296673921385824780288), (Int.ofNat 388050497313915930778357325242388447232), (Int.ofNat 377747873600024575739644659454204444672), (Int.ofNat 366278985550108111415654661118115184640), (Int.ofNat 353715008193719380177525361433515130880), (Int.ofNat 340122930987031652412318970875041808384), (Int.ofNat 325565724924530924725254603306428268544), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 70), ([(Int.negSucc 345961621102704229626161820186139688959), (Int.negSucc 331545227799356705229695623780011868159), (Int.negSucc 316135524416544353526082133063158988799), (Int.negSucc 299829064630660677577271250231377264639), (Int.negSucc 282734850780248805158932909289279324159), (Int.negSucc 264971523585789251260509478480762634239), (Int.negSucc 246664310612054229043240939413181562879), (Int.negSucc 227941887741971015025232633199864053759), (Int.negSucc 208933303702719448911799641042468208639), (Int.negSucc 189765102381214628669139561887375032319), (Int.negSucc 170558753749466968064394950831243263999), (Int.negSucc 151428474837833625045367323853104087039), (Int.negSucc 132479490646327217563645644904008253439), (Int.negSucc 113806754227671611501857732112574054399), (Int.negSucc 95494117851897685558749007734164684799), (Int.negSucc 77613924854242170312034862855230586879), (Int.negSucc 60226975336791793484591663142079037439), (Int.negSucc 43382808457157228032303235294969200639), (Int.negSucc 27120239149580669148856179976013086719), (Int.negSucc 11468086929768157113273437302648995839), (Int.ofNat 3553962116961946799231280513768488960), (Int.ofNat 17934413062060686727066674032489267200), (Int.ofNat 31668984960104976973837285176733859840), (Int.ofNat 44759635977842743116834302651373977600), (Int.ofNat 57213619893105065090184881104496885760), (Int.ofNat 69042595410506621273515780676591288320), (Int.ofNat 80261802962509254385470795584414679040), (Int.ofNat 90889317886504041315809919185295769600), (Int.ofNat 100945384146535623978541179897894666240), (Int.ofNat 110451829061886357979127791879947550720), (Int.ofNat 119431556723433345027418503171486515200), (Int.ofNat 127908115817166490569905637883253882880), (Int.ofNat 135905336277593496396099997433300254720), (Int.ofNat 143447028457569250148261892665240453120), (Int.ofNat 150556738179654558685929535865324830720), (Int.ofNat 157257551044641386559152237117502914560), (Int.ofNat 163571939598324474584467118785466204160), (Int.ofNat 169521647350757441086934888233891266560), (Int.ofNat 175127604117380984498000737560313200640), (Int.ofNat 180409867684554160373153976737616363520), (Int.ofNat 185387587346628508748733297693074391040), (Int.ofNat 190078985394981481299817752774909624320), (Int.ofNat 194501353153104373551046417399634984960), (Int.ofNat 198671058622056674288391248362843668480), (Int.ofNat 202603563234152679910035909453167984640), (Int.ofNat 206313445601904873972220713437925212160), (Int.ofNat 209814430488545855727388744033773813760), (Int.ofNat 213119421532284773728645413603712696320), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 52), ([(Int.negSucc 516601261948615977330438878095424356351), (Int.negSucc 495074229702903409159346127033589563391), (Int.negSucc 472063954203438499343055703268455874559), (Int.negSucc 447714612572850276070212321881219923967), (Int.negSucc 422188970685189298631032205941609070591), (Int.negSucc 395664186763160657639309981886854463487), (Int.negSucc 368327254721828915414260210339997024255), (Int.negSucc 340370317618249668057214355014116442111), (Int.negSucc 311986075252769199543575895354814496767), (Int.negSucc 283363487115934051228954442889097641983), (Int.negSucc 254683936161811298712142464676580556799), (Int.negSucc 226117975013638346411216012221609934847), (Int.negSucc 197822729099437524351877405863762198527), (Int.negSucc 169939985437973149331386039463607009279), (Int.negSucc 142594954994487947947067689116903669759), (Int.negSucc 115895663214572522641655615704642093055), (Int.negSucc 89932898808733244399846619654890979327), (Int.negSucc 64780635275117029469732931047593607167), (Int.negSucc 40496832349107410099465023140621451263), (Int.negSucc 17124524278650832832125884369268113407), (Int.ofNat 5306893026712567323928805400066916352), (Int.ofNat 26780254961916273774735508850228592640), (Int.ofNat 47289169078570056868179051132074590208), (Int.ofNat 66836559375613047091128290241538949120), (Int.ofNat 85433257432483121859143870154132160512), (Int.ofNat 103096672410050298627258723447743709184), (Int.ofNat 119849561822912109321029517955456565248), (Int.ofNat 135718916358869745817300543089431019520), (Int.ofNat 150734964970310963807446192443661221888), (Int.ofNat 164930300927698190677053289476143448064), (Int.ofNat 178339125372225015422592466511189770240), (Int.ofNat 190996601975690759937288659862087008256), (Int.ofNat 202938314379424174455018295734109732864), (Int.ofNat 214199816984786516326773460104793554944), (Int.ofNat 224816269187810676720016280293488984064), (Int.ofNat 234822143166260068347278744345034883072), (Int.ofNat 244250995664029456198845580758422126592), (Int.ofNat 253135294804886698998387736526792425472), (Int.ofNat 261506293677063241393300603395446407168), (Int.ofNat 269393943226308374304310783420005351424), (Int.ofNat 276826837808250042732215356000093339648), (Int.ofNat 283832187547211234295921325668653072384), (Int.ofNat 290435812415672980918627485418155671552), (Int.ofNat 296662153650718045522596732902075006976), (Int.ofNat 302534298771186350075701798856155987968), (Int.ofNat 308074017040377690172134984641195016192), (Int.ofNat 313301802725787135422095745816945754112), (Int.ofNat 318236923964040151580680140416335478784), (Int.ofNat 310102520536224468588111102351079636992), (Int.ofNat 293788792197724609323426579610733641728), (Int.ofNat 276676545087976764110305015824623075328), (Int.ofNat 258814501894138226966183940880492134400), (Int.ofNat 240248286997558458792674599474619744256), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 52), ([(Int.negSucc 176168292558761816779808669592534908927), (Int.negSucc 168827271942049110656156702655526207487), (Int.negSucc 160980444524793120722382081664839843839), (Int.negSucc 152676976732611517043952424380952215551), (Int.negSucc 143972374016672116552483085000311308287), (Int.negSucc 134927049821357494080532854010734968831), (Int.negSucc 125604771700412182886015111336332099583), (Int.negSucc 116071063137384839065746529021033709567), (Int.negSucc 106391637473112782840643784735564234751), (Int.negSucc 96630932550211405965066180282103627775), (Int.negSucc 86850802505847797560464514173055795199), (Int.negSucc 77109408182126404283207159503097167871), (Int.negSucc 67460331558827623506338226187001659391), (Int.negSucc 57951924002551855251021695408846929919), (Int.negSucc 48626884212627169775490632556100976639), (Int.negSucc 39522050384591093181449771249811062783), (Int.negSucc 30668382745008286778808344210772590591), (Int.negSucc 22091107296645343073895935599655780351), (Int.negSucc 13809989124049597411160493249785757695), (Int.negSucc 5839703510734062123566969480609267711), (Int.ofNat 1809725124908702809745639595130748928), (Int.ofNat 9132443411255856733696530070854696960), (Int.ofNat 16126271433543101654436149904027942912), (Int.ofNat 22792206316513430331197642906460487680), (Int.ofNat 29133941781022436135810934874117767168), (Int.ofNat 35157414595659849765587950113260568576), (Int.ofNat 40870385392822126863437452721333993472), (Int.ofNat 46282058376476921544933772463733473280), (Int.ofNat 51402742044338512948439677017293586432), (Int.ofNat 56243551159821557383808515550421712896), (Int.ofNat 60816148792863028799233113059607183360), (Int.ofNat 65132526249867438810844613462231875584), (Int.ofNat 69204818052752646844666671505757700096), (Int.ofNat 73045148752196550068869089808368009216), (Int.ofNat 76665508196507199708141237235819216896), (Int.ofNat 80077651882902034962367997531293483008), (Int.ofNat 83293023132780376004232008457454092288), (Int.ofNat 86322694032774754428324876871803076608), (Int.ofNat 89177322325319159051079661557594980352), (Int.ofNat 91867121703956013907916516080993959936), (Int.ofNat 94401843245925804218429534940872835072), (Int.ofNat 96790765986134892944235894988263653376), (Int.ofNat 99042694898169175131024538262965321728), (Int.ofNat 101165964787461864204673663095395057664), (Int.ofNat 103168448822495177023440038923497111552), (Int.ofNat 105057570628080484184778637571090546688), (Int.ofNat 106840319037536214671076900976164077568), (Int.ofNat 108523264756317661919238278793161342976), (Int.ofNat 110112578320269170915724125723103854592), (Int.ofNat 111614048847010739424811645865230860288), (Int.ofNat 113033103176865427938617965444010606592), (Int.ofNat 114374825080045366579449709421540671488), (Int.ofNat 115643974278775328301292615413666938880), (Int.ofNat 116845005088904584962423638100358987776), (Int.ofNat 117982084534437055674810746088789639168), (Int.ofNat 119059109826562760408923536531407241216), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 40), ([(Int.negSucc 351604626485408425316088881539968925695), (Int.negSucc 336953086333255321341018071286327279615), (Int.negSucc 321292034148058700058125253745710202879), (Int.negSucc 304719598500311218575484953966793457663), (Int.negSucc 287346559673696756603699838454874505215), (Int.negSucc 269293493546191465624029304310279962623), (Int.negSucc 250687670278563670036699818918766706687), (Int.negSucc 231659864595507164954032953241869746175), (Int.negSucc 212341230147458265331166318452554072063), (Int.negSucc 192860374887955222748459919301077368831), (Int.negSucc 173340750094633354969014052917241446399), (Int.negSucc 153898435800211317699365249592961531903), (Int.negSucc 134640373337396591531756477319210860543), (Int.negSucc 115663064545122093853900079952759357439), (Int.negSucc 97051729413946859126440767978450452479), (Int.negSucc 78879891276556012510810206528589529087), (Int.negSucc 61209341949961916547115977921416658943), (Int.negSucc 44090428628609389647542120446651531263), (Int.negSucc 27562599359980644439591351792563126271), (Int.negSucc 11655143737016698183975855879863926783), (Int.ofNat 3611931053782223199438731018235805696), (Int.ofNat 18226942589244295546667013535139102720), (Int.ofNat 32185540097131572781277636335117533184), (Int.ofNat 45489713683993463535960779772406005760), (Int.ofNat 58146835444563411815995661395087589376), (Int.ofNat 70168754249442387461618336708723474432), (Int.ofNat 81570959118904207246242315118107951104), (Int.ofNat 92371820218494200930364143711509544960), (Int.ofNat 102591911713039707279514085291483725824), (Int.ofNat 112253416948829221317966888677169692672), (Int.ofNat 121379613607046461632322143449010667520), (Int.ofNat 129994434478026125134176844868839538688), (Int.ofNat 138122098188085912183267374809137283072), (Int.ofNat 145786803462492933365186625121300774912), (Int.ofNat 153012480181447184906820103447009820672), (Int.ofNat 159822590496668785735276959787705696256), (Int.ofNat 166239973505295595569267546118963593216), (Int.ofNat 172286727377368893694436816512620691456), (Int.ofNat 177984123316084512816704626876705931264), (Int.ofNat 183352546271826317128243248428012797952), (Int.ofNat 188411457884490870713787239393398882304), (Int.ofNat 193179377670587130912671999735766188032), (Int.ofNat 197673878993652408912775495624526135296), (Int.ofNat 201911596834412285951568156099763765248), (Int.ofNat 205908244817737839139977003963110129664), (Int.ofNat 209678639348959778773670019252162134016), (Int.ofNat 213236729056930685421666609621081522176), (Int.ofNat 216595628052049190979876688851980255232), (Int.ofNat 219767651768149917339755132445937106944), (Int.ofNat 222764354387366862682409455574860169216), (Int.ofNat 225596567042459908758314834173513170944), (Int.ofNat 228274436151383225358028214024710127616), (Int.ofNat 230807461382497720128534065470148444160), (Int.ofNat 221020606409911222554691633043149422592), (Int.ofNat 201171422168307102618220651244939116544), (Int.ofNat 180738120255979618625546965721991348224), (Int.ofNat 159755671409767873636689264289515569152), (Int.ofNat 138256784410208313710361565801058664448), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 40), ([(Int.negSucc 44536201708101822394566489664229736447), (Int.negSucc 42680355970026122711691642076458385407), (Int.negSucc 40696639811188915018085590694824509439), (Int.negSucc 38597482743262082936508216316350431231), (Int.negSucc 36396916814426399644846478458468958207), (Int.negSucc 34110214837432809445294997912223219711), (Int.negSucc 31753497560202232740746820740022534143), (Int.negSucc 29343329638255566233231382612633714687), (Int.negSucc 26896323723960249701550020020437778431), (Int.negSucc 24428770017525817247266455660439535615), (Int.negSucc 21956305545850484500409183919878963199), (Int.negSucc 19493633652866660310123146047863652351), (Int.negSucc 17054300123827518063694178658048540671), (Int.negSucc 14650528419518769355987567675933982719), (Int.negSucc 12293112978930133224694044044809994239), (Int.negSucc 9991366677172064165710957233353785343), (Int.negSucc 7753116410192664564270707693292879871), (Int.negSucc 5584739434257430433587544513453228031), (Int.negSucc 3491232458929657322834305311976718335), (Int.negSucc 1476305467300888751565994817111457791), (Int.ofNat 457507318873910256683070715171176448), (Int.ofNat 2308726138762180362189395503465103360), (Int.ofNat 4076799899302626999327623159052500992), (Int.ofNat 5761980678482934882439258883101818880), (Int.ofNat 7365202266911440966477249130463756288), (Int.ofNat 8887965508579798160316921525007548416), (Int.ofNat 10332232329126104431151503946339581952), (Int.ofNat 11700329596107012880036896275148308480), (Int.ofNat 12994863347912533484185470024718221312), (Int.ofNat 14218643450825543743492726634930241536), (Int.ofNat 15374618385686178451651231401912565760), (Int.ofNat 16465819613110977605082039782310150144), (Int.ofNat 17495314799295235163009668366242676736), (Int.ofNat 18466169089656256100767633811917766656), (Int.ofNat 19381413576196699184122905214935105536), (Int.ofNat 20244020105823011955505747093228617728), (Int.ofNat 21056881605875571330612958245534302208), (Int.ofNat 21822797153739040761781504230270435328), (Int.ofNat 22544461078568224302779432439520428032), (Int.ofNat 23224455451797108331552461273669042176), (Int.ofNat 23865245393207157924880685894626967552), (Int.ofNat 24469176687980507693995119385526665216), (Int.ofNat 25038475276290387904344313088859701248), (Int.ofNat 25575248237512887532411559816592359424), (Int.ofNat 26081485946956258611155643298303967232), (Int.ofNat 26559065133100991977463875149766852608), (Int.ofNat 27009752607022185238610530222041202688), (Int.ofNat 27435209475036253784170932177853218816), (Int.ofNat 27836995678634480193902269066349903872), (Int.ofNat 28216574734924803445313937296964190208), (Int.ofNat 28575318575551420324492059537280335872), (Int.ofNat 28914512402364882603807250040286609408), (Int.ofNat 29235359496307510346134949139138478080), (Int.ofNat 29538985930103591301923501756557295616), (Int.ofNat 29826445147700759472162304518980108288), (Int.ofNat 30098722383054210890823232392743878656), (Int.ofNat 30356738899632560000680751132380758016), (Int.ofNat 30601356037790704112884125044496662528), (Int.ofNat 30833379063007439523142001879538466816), (Int.ofNat 31053560812087384833081599425664516096), (Int.ofNat 31262605137413023442801362900155891712), (Int.ofNat 31461170152473395136926571126815981568), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 32), ([(Int.negSucc 178643440007947551226030097976073912319), (Int.negSucc 171199278762521448161213033673884958719), (Int.negSucc 163242204179989995706377302431078809599), (Int.negSucc 154822073469489200886044385767986298879), (Int.negSucc 145995171928400285352449911592551710719), (Int.negSucc 136822761804148574534861870854129582079), (Int.negSucc 127369506578433054387997718701104168959), (Int.negSucc 117701850333400526151774685626284113919), (Int.negSucc 107886429675962973926296729263412346879), (Int.negSucc 97988587794183962660725524530661949439), (Int.negSucc 88071047869867428589779451524415487999), (Int.negSucc 78192787899316717686169807118590279679), (Int.negSucc 68408142683938920077489269000089108479), (Int.negSucc 58766142922352515631168615103646924799), (Int.negSucc 49310087226475918692356067344095641599), (Int.negSucc 40077331364926310996597372244417576959), (Int.negSucc 31099270552453200869670338030972436479), (Int.negSucc 22401485214719003896787211559769210879), (Int.negSucc 14004018133794768206542850507396874239), (Int.negSucc 5921750779505615582912555676629729279), (Int.ofNat 1835151587648307357291933721763512320), (Int.ofNat 9260753356739737015347131672061542400), (Int.ofNat 16352843985413053907084196961352417280), (Int.ofNat 23112434607917321898629838908109619200), (Int.ofNat 29543270841528431882464146325682257920), (Int.ofNat 35651372865859845608648964784458301440), (Int.ofNat 41444610349441599615171801946710343680), (Int.ofNat 46932316814415699541900370004620083200), (Int.ofNat 52124945591890969259530089650014126080), (Int.ofNat 57033767606631616179253176491562762240), (Int.ofNat 61670609793577702400821833475974758400), (Int.ofNat 66047631935827408076042018778733608960), (Int.ofNat 70177139044156353796497579360638730240), (Int.ofNat 74071426018005242104886183104390103040), (Int.ofNat 77742651161889678704464806348576522240), (Int.ofNat 81202735136624530234120289924960747520), (Int.ofNat 84463282041166532837251690525328670720), (Int.ofNat 87535519523893113450238031374602731520), (Int.ofNat 90430255067487294449116744950617210880), (Int.ofNat 93157845866896611480161485273788579840), (Int.ofNat 95728180001052421856725638412165447680), (Int.ofNat 98150666874402881817009317494590013440), (Int.ofNat 100434235169560038241172375103413944320), (Int.ofNat 102587336795166245305628958698671964160), (Int.ofNat 104617955536958406994052089792828538880), (Int.ofNat 106533619320957542325361438813291806720), (Int.ofNat 108341415172913360864412907517950033920), (Int.ofNat 110048006116056453754307781789682237440), (Int.ofNat 111659649381662184848051408764120596480), (Int.ofNat 113182215423892457679787148880610590720), (Int.ofNat 114621207329651301794712423928147476480), (Int.ofNat 115981780295629982901593880757241118720), (Int.ofNat 117268760917689570053555926605181747200), (Int.ofNat 118486666094385632925520859393100349440), (Int.ofNat 119639721396005784420891278729721937920), (Int.ofNat 120731878789179833418242413156148183040), (Int.ofNat 121766833642369275785565305744853565440), (Int.ofNat 122748040960673671466234282608447979520), (Int.ofNat 116272051641619397177199393474779021312), (Int.ofNat 93830086853473501424911561423962767360), (Int.ofNat 70957655178763368963199686762242768896), (Int.ofNat 47679795543370102021087842041350586368), (Int.ofNat 24019935680905817482854480647674658816), (Int.ofNat 0)], 32), ([(Int.negSucc 1606219675704260906217376976387572760575), (Int.negSucc 1539287700698704603976427020105963012095), (Int.negSucc 1467744017063079978157398682116586209279), (Int.negSucc 1392036901153274454672546961849879363583), (Int.negSucc 1312672425580197013386444535929237405695), (Int.negSucc 1230201411729665363152417121980953657343), (Int.negSucc 1145205262179909260985124240555222499327), (Int.negSucc 1058281389251658504711751023544506515455), (Int.negSucc 970028936295149955476359008272708009983), (Int.negSucc 881035417267438361707185668730799521791), (Int.negSucc 791864789113888052375927917807822438399), (Int.negSucc 703047335051681998286280041582269825023), (Int.negSucc 615071590383833112000658541499188772863), (Int.negSucc 528378400141264580216734634006429040639), (Int.negSucc 443357070992001526616408796798260346879), (Int.negSucc 360343476285500856437806431654251593727), (Int.negSucc 279619896813329153098599653477674123263), (Int.negSucc 201416331410092569431677424623822045183), (Int.negSucc 125912988825224825934237744295346962431), (Int.negSucc 53243671395019079831618762655141986303), (Int.ofNat 16500222946051013184633905559766040576), (Int.ofNat 83265325907169558292485644610772664320), (Int.ofNat 147031762050282878850992500058781384704), (Int.ofNat 207808622690054152980424895094126018560), (Int.ofNat 265629585436844702047737998611008454656), (Int.ofNat 320548778955810020957308466400059195392), (Int.ofNat 372636961044905931453562618484541620224), (Int.ofNat 421978051309058558347573248699148533760), (Int.ofNat 468666037784452702855260284284299116544), (Int.ofNat 512802259658907671148402002033568120832), (Int.ofNat 554493055321357066433861860059114373120), (Int.ofNat 593847755866543153873536011944568291328), (Int.ofNat 630976998160933996612722293220397023232), (Int.ofNat 665991328157919112717676531100283830272), (Int.ofNat 699000063658002685464596107026164088832), (Int.ofNat 730110385758611990974043222428075687936), (Int.ofNat 759426629284817010400609340532191133696), (Int.ofNat 787049744317599781813915492389157339136), (Int.ofNat 813076903142321196913590785165108445184), (Int.ofNat 837601229415294056271989310398515904512), (Int.ofNat 860711628874863727038794861407501287424), (Int.ofNat 882492703399277825612423418830485716992), (Int.ofNat 903024732598517833466418462876212658176), (Int.ofNat 922383709310372813598802285643786354688), (Int.ofNat 940641417383925898950374803859344195584), (Int.ofNat 957865541940397711474963883591253098496), (Int.ofNat 974119803876569570535277588314855571456), (Int.ofNat 989464111795926574358339937007086600192), (Int.ofNat 1003954725743558956077027583404240011264), (Int.ofNat 1017644428172490179257155371082968989696), (Int.ofNat 1030582698461655006134317897226873995264), (Int.ofNat 1042815888037992305021996650543863300096), (Int.ofNat 1054387393811225584173693834496007208960), (Int.ofNat 1065337828139316565547787970124596641792), (Int.ofNat 1075705183988235526066543271716801478656), (Int.ofNat 1085524994297553284999896645806977974272), (Int.ofNat 1094830484880272366161703514379850350592), (Int.ofNat 1103652720393288790206067549325844545536), (Int.ofNat 1112020743125944729009536742069152776192), (Int.ofNat 1119961704502066088819551175139552919552), (Int.ofNat 1127500989298579872267355946375230521344), (Int.ofNat 1134662332697077682938204991597121110016), (Int.negSucc 8743058996741628673192869649671258111), (Int.negSucc 8743058996741628673192869649671258111)], 29), ([(Int.negSucc 1606219675704260906217376976387572760575), (Int.negSucc 1539287700698704603976427020105963012095), (Int.negSucc 1467744017063079978157398682116586209279), (Int.negSucc 1392036901153274454672546961849879363583), (Int.negSucc 1312672425580197013386444535929237405695), (Int.negSucc 1230201411729665363152417121980953657343), (Int.negSucc 1145205262179909260985124240555222499327), (Int.negSucc 1058281389251658504711751023544506515455), (Int.negSucc 970028936295149955476359008272708009983), (Int.negSucc 881035417267438361707185668730799521791), (Int.negSucc 791864789113888052375927917807822438399), (Int.negSucc 703047335051681998286280041582269825023), (Int.negSucc 615071590383833112000658541499188772863), (Int.negSucc 528378400141264580216734634006429040639), (Int.negSucc 443357070992001526616408796798260346879), (Int.negSucc 360343476285500856437806431654251593727), (Int.negSucc 279619896813329153098599653477674123263), (Int.negSucc 201416331410092569431677424623822045183), (Int.negSucc 125912988825224825934237744295346962431), (Int.negSucc 53243671395019079831618762655141986303), (Int.ofNat 16500222946051013184633905559766040576), (Int.ofNat 83265325907169558292485644610772664320), (Int.ofNat 147031762050282878850992500058781384704), (Int.ofNat 207808622690054152980424895094126018560), (Int.ofNat 265629585436844702047737998611008454656), (Int.ofNat 320548778955810020957308466400059195392), (Int.ofNat 372636961044905931453562618484541620224), (Int.ofNat 421978051309058558347573248699148533760), (Int.ofNat 468666037784452702855260284284299116544), (Int.ofNat 512802259658907671148402002033568120832), (Int.ofNat 554493055321357066433861860059114373120), (Int.ofNat 593847755866543153873536011944568291328), (Int.ofNat 630976998160933996612722293220397023232), (Int.ofNat 665991328157919112717676531100283830272), (Int.ofNat 699000063658002685464596107026164088832), (Int.ofNat 730110385758611990974043222428075687936), (Int.ofNat 759426629284817010400609340532191133696), (Int.ofNat 787049744317599781813915492389157339136), (Int.ofNat 813076903142321196913590785165108445184), (Int.ofNat 837601229415294056271989310398515904512), (Int.ofNat 860711628874863727038794861407501287424), (Int.ofNat 882492703399277825612423418830485716992), (Int.ofNat 903024732598517833466418462876212658176), (Int.ofNat 922383709310372813598802285643786354688), (Int.ofNat 940641417383925898950374803859344195584), (Int.ofNat 957865541940397711474963883591253098496), (Int.ofNat 974119803876569570535277588314855571456), (Int.ofNat 989464111795926574358339937007086600192), (Int.ofNat 1003954725743558956077027583404240011264), (Int.ofNat 1017644428172490179257155371082968989696), (Int.ofNat 1030582698461655006134317897226873995264), (Int.ofNat 1042815888037992305021996650543863300096), (Int.ofNat 1054387393811225584173693834496007208960), (Int.ofNat 1065337828139316565547787970124596641792), (Int.ofNat 1075705183988235526066543271716801478656), (Int.ofNat 1085524994297553284999896645806977974272), (Int.ofNat 1094830484880272366161703514379850350592), (Int.ofNat 1103652720393288790206067549325844545536), (Int.ofNat 1112020743125944729009536742069152776192), (Int.ofNat 1119961704502066088819551175139552919552), (Int.ofNat 1127500989298579872267355946375230521344), (Int.ofNat 1134662332697077682938204991597121110016), (Int.ofNat 1141467930326781697527384480941860716544), (Int.negSucc 6375113222883886883589761155255500799)], 27)]⟩
-- subcell a ∈ [307/600, 8/15]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(Int.ofNat 9438584051048053910), (Int.ofNat 9838263505978427529)⟩, [(Int.negSucc 41440266324845527039), (Int.negSucc 39710455689188999167), (Int.negSucc 37871576834461663231), (Int.negSucc 35934054980280909823), (Int.negSucc 33909575867642675199), (Int.negSucc 31810811613239312383), (Int.negSucc 29651123378386370559), (Int.negSucc 27444254654116921343), (Int.negSucc 25204028710263455743), (Int.negSucc 22944062568654700543), (Int.negSucc 20677507925671935999), (Int.negSucc 18416827005455564799), (Int.negSucc 16173608633886572543), (Int.negSucc 13958427135690407935), (Int.negSucc 11780744181582921727), (Int.negSucc 9648851607625924607), (Int.negSucc 7569851585799389183), (Int.negSucc 5549669381144838143), (Int.negSucc 3593093267496894463), (Int.negSucc 1703835941791072255), (Int.ofNat 115388102637256704), (Int.ofNat 1862774395290779648), (Int.ofNat 3537334081320648704), (Int.ofNat 5138797196279283712), (Int.ofNat 6667516818959106048), (Int.ofNat 8124376599555473408), (Int.ofNat 9510703510258188288), (Int.ofNat 10828187087098871808), (Int.ofNat 12078805938161582080), (Int.ofNat 13264761885963583488), (Int.ofNat 14388421790529486848), (Int.ofNat 15452266854231310336), (Int.ofNat 16458849033641787392), (Int.ofNat 17410754064479682560), (Int.ofNat 18310570534137495552), (Int.ofNat 19160864402442289152), (Int.ofNat 19964158364941811712), (Int.ofNat 20722915469181321216), (Int.ofNat 21439526423997972480), (Int.ofNat 22116300080950542336), (Int.ofNat 22755456612938285056), (Int.ofNat 23359122961149722624), (Int.ofNat 23929330169783779328), (Int.ofNat 24468012273233821696), (Int.ofNat 24977006444062703616), (Int.ofNat 25458054149791809536), (Int.ofNat 25912803103118196736), (Int.ofNat 26342809822671405056), (Int.ofNat 26749542650597081088), (Int.ofNat 27134385098336501760), (Int.ofNat 27498639414603546624), (Int.ofNat 27843530288317595648), (Int.ofNat 28170208615843495936), (Int.ofNat 28479755275798052864), (Int.ofNat 28773184866678210560), (Int.ofNat 29051449372078768128), (Int.ofNat 29315441727142625280), (Int.ofNat 29565999266312224768), (Int.ofNat 29803907038339661824), (Int.ofNat 30029900978891784192), (Int.ofNat 30244670935482236928), (Int.ofNat 30448863541458894848), (Int.ofNat 30643084939248009216), (Int.ofNat 30827903354163691520)], [(Int.negSucc 51610435069669277695), (Int.negSucc 49453719536787259391), (Int.negSucc 47066401083750350847), (Int.negSucc 44471272872939094015), (Int.negSucc 41693753350796869631), (Int.negSucc 38761291900793126911), (Int.negSucc 35702727905571241983), (Int.negSucc 32547632916922892287), (Int.negSucc 29325664883899891711), (Int.negSucc 26065960655225094143), (Int.negSucc 22796588663741349887), (Int.negSucc 19544078344846835711), (Int.negSucc 16333037008014278655), (Int.negSucc 13185859104465223679), (Int.negSucc 10122527564783157247), (Int.negSucc 7160502440041644031), (Int.negSucc 4314688660508246015), (Int.negSucc 1597472386117009407), (Int.ofNat 981185879462641664), (Int.ofNat 3413613630174789632), (Int.ofNat 5694256019509608448), (Int.ofNat 7819483800504631296), (Int.ofNat 9787389224989753344), (Int.ofNat 11597578104255545344), (Int.ofNat 13250964690105794560), (Int.ofNat 14749574534315114496), (Int.ofNat 16096359099251294208), (Int.ofNat 17295024669346234368), (Int.ofNat 18349877075915046912), (Int.ofNat 19265682899264864256), (Int.ofNat 19998821542799605760), (Int.ofNat 20602666754068447232), (Int.ofNat 21083994300539207680), (Int.ofNat 21448399286708469760), (Int.ofNat 21701464591146418176), (Int.ofNat 21848709205170585600), (Int.ofNat 21895546661790285824), (Int.ofNat 21847252289114341376), (Int.ofNat 21708938095513042944), (Int.ofNat 21485534184959115264), (Int.ofNat 21181775701350547456), (Int.ofNat 20802194404485890048), (Int.ofNat 20351114083475390464), (Int.ofNat 19832649110997958656), (Int.ofNat 19250705534927503360), (Int.ofNat 18608984187721482240), (Int.ofNat 17910985371055816704), (Int.ofNat 17160014741356150784), (Int.ofNat 16359190082223079424), (Int.ofNat 15511448703083741184), (Int.ofNat 14619555248448995328), (Int.ofNat 13686109742722711552), (Int.ofNat 12713555728174940160), (Int.ofNat 11704188383101190144), (Int.ofNat 10660162531114352640), (Int.ofNat 9583500472463917056), (Int.ofNat 8476099585691877376), (Int.ofNat 7339739661406830592), (Int.ofNat 6176089941433384960), (Int.ofNat 4986715846308003840), (Int.ofNat 3773085380987846656), (Int.ofNat 2536575215182282752), (Int.ofNat 1278476439213047808), (Int.ofNat 0)], [((Int.ofNat 11063825225148792832), (Int.ofNat 11486949429815017472)), ((Int.ofNat 11051172416297369600), (Int.ofNat 11482279598461288448)), ((Int.ofNat 11030120423827177472), (Int.ofNat 11468285618979602432)), ((Int.ofNat 11000722799051407360), (Int.ofNat 11445013771555176448)), ((Int.ofNat 10963053564255010816), (Int.ofNat 11412540321788067840)), ((Int.ofNat 10917206296541265920), (Int.ofNat 11370970254164361216)), ((Int.ofNat 10863292995604578304), (Int.ofNat 11320435567658795008)), ((Int.ofNat 10801442766702247936), (Int.ofNat 11261093196500828160)), ((Int.ofNat 10731800353084276736), (Int.ofNat 11193122629907120128)), ((Int.ofNat 10654524555126636544), (Int.ofNat 11116723310556086272)), ((Int.ofNat 10569786572809437184), (Int.ofNat 11032111893476016128)), ((Int.ofNat 10477768308382760960), (Int.ofNat 10939519444400996352)), ((Int.ofNat 10378660662791372800), (Int.ofNat 10839188650726522880)), ((Int.ofNat 10272661857399472128), (Int.ofNat 10731371109338316800)), ((Int.ofNat 10159975807624151040), (Int.ofNat 10616324745269870592)), ((Int.ofNat 10040810571630116864), (Int.ofNat 10494311403651858432)), ((Int.ofNat 9915376892121186304), (Int.ofNat 10365594645806710784)), ((Int.ofNat 9783886845153640448), (Int.ofNat 10230437769738452992)), ((Int.ofNat 9646552605215686656), (Int.ofNat 10089102064698261504)), ((Int.ofNat 9503585332461830144), (Int.ofNat 9941845301956444160)), ((Int.ofNat 9355194183880540160), (Int.ofNat 9788920455841710080)), ((Int.ofNat 9201585447438909440), (Int.ofNat 9630574644528414720)), ((Int.ofNat 9042961796167630848), (Int.ofNat 9467048275505840128)), ((Int.ofNat 8879521656498814976), (Int.ofNat 9298574378398646272)), ((Int.ofNat 8711458684263202816), (Int.ofNat 9125378106280902656)), ((Int.ofNat 8538961340444704768), (Int.ofNat 8947676385753694208)), ((Int.ofNat 8362212558555316224), (Int.ofNat 8765677696911933440)), ((Int.ofNat 8181389494386163712), (Int.ofNat 8579581964544114688)), ((Int.ofNat 7996663350014509056), (Int.ofNat 8389580543284477952)), ((Int.ofNat 7808199262923128832), (Int.ofNat 8195856281097994240)), ((Int.ofNat 7616156252447440896), (Int.ofNat 7998583646384553984)), ((Int.ofNat 7420687215463759872), (Int.ofNat 7797928906505322496)), ((Int.ofNat 7221938964423245824), (Int.ofNat 7594050346154983424)), ((Int.ofNat 7020052300685115392), (Int.ofNat 7387098516117520384)), ((Int.ofNat 6815162117595856896), (Int.ofNat 7177216504285364224)), ((Int.ofNat 6607397527509532672), (Int.ofNat 6964540221694148608)), ((Int.ofNat 6396882008252874752), (Int.ofNat 6749198697969483776)), ((Int.ofNat 6183733564505325568), (Int.ofNat 6531314381286801408)), ((Int.ofNat 5968064900587585536), (Int.ofNat 6311003438918402048)), ((Int.ofNat 5749983601387110400), (Int.ofNat 6088376055263920128)), ((Int.ofNat 5529592318652317696), (Int.ofNat 5863536724847624192)), ((Int.ofNat 5306988960222806016), (Int.ofNat 5636584538218954752)), ((Int.ofNat 5082266880366870528), (Int.ofNat 5407613459581894656)), ((Int.ofNat 4855515069464707072), (Int.ofNat 5176712594844549120)), ((Int.ofNat 4626818341745459200), (Int.ofNat 4943966449317183488)), ((Int.ofNat 4396257519769485312), (Int.ofNat 4709455174907723776)), ((Int.ofNat 4163909615085420544), (Int.ofNat 4473254806093299712)), ((Int.ofNat 3929848004139286528), (Int.ofNat 4235437485036929024)), ((Int.ofNat 3694142598848446464), (Int.ofNat 3996071675497021440)), ((Int.ofNat 3456860011739742208), (Int.ofNat 3755222366066573312)), ((Int.ofNat 3218063714980724736), (Int.ofNat 3512951262674944000)), ((Int.ofNat 2977814193421418496), (Int.ofNat 3269316970889084928)), ((Int.ofNat 2736169091545956352), (Int.ofNat 3024375168198770688)), ((Int.ofNat 2493183354065649664), (Int.ofNat 2778178766822703104)), ((Int.ofNat 2248909360455483392), (Int.ofNat 2530778067303923712)), ((Int.ofNat 2003397053316595712), (Int.ofNat 2282220903414628352)), ((Int.ofNat 1756694060917063680), (Int.ofNat 2032552778773037056)), ((Int.ofNat 1508845813692891136), (Int.ofNat 1781816995507863552)), ((Int.ofNat 1259895655313178624), (Int.ofNat 1530054775440146432)), ((Int.ofNat 1009884948091371520), (Int.ofNat 1277305374319312896)), ((Int.ofNat 758853173145239552), (Int.ofNat 1023606189264470016)), ((Int.ofNat 506838025641132032), (Int.ofNat 768992859847131136)), ((Int.ofNat 253875504887627776), (Int.ofNat 513499363419357184)), ((Int.ofNat 0), (Int.ofNat 257158104670535680))], [(Int.ofNat 250582326298279936), (Int.ofNat 182841100858294272)], [(0, 8, 84), (8, 8, 93), (16, 8, 92), (24, 8, 82), (32, 8, 67), (40, 8, 50), (48, 8, 39), (56, 6, 31)], [29, 27], [([(Int.negSucc 952044487262993358015026004382749556735), (Int.negSucc 912260107788124649265827754965804777471), (Int.negSucc 868221855262508602065293736688765370367), (Int.negSucc 820350189319209578162208663996628729855), (Int.negSucc 769113997534519914778213024871126925311), (Int.negSucc 715019631660281655169528267458102689791), (Int.negSucc 658599084407360940028607130984874246143), (Int.negSucc 600397854623521290244858840994344337407), (Int.negSucc 540963034904672633472323443522474606591), (Int.negSucc 480832105242319846387206392905627336703), (Int.negSucc 420522836833665092377128169243051819007), (Int.negSucc 360524611383918549135957412527936110591), (Int.negSucc 301291353633266181100162742259439108095), (Int.negSucc 243236168292063000389580860917945466879), (Int.negSucc 186727675366625285286367425018900512767), (Int.negSucc 132087955950620980998175313966202355711), (Int.negSucc 79591957478132290674874364509978361855), (Int.negSucc 29468164271518599894593938774533603327), (Int.ofNat 18099684807184979566683956076320129024), (Int.ofNat 62970057002360949665807999481845645312), (Int.ofNat 105040483482073810565255498905805651968), (Int.ofNat 144244016456426649135472191359560974336), (Int.ofNat 180545464183168453825176397180676603904), (Int.ofNat 213937555164059637437375484787796475904), (Int.ofNat 244437154368143590952059148621012008960), (Int.ofNat 272081626630614657889540119151861825536), (Int.ofNat 296925416822414627779593289379377840128), (Int.ofNat 319036893823923146315667387123329138688), (Int.ofNat 338495486203434647608069828791125409792), (Int.ofNat 355389121847981587206034504332865437696), (Int.ofNat 368913142775813539523805733911170908160), (Int.ofNat 380052120848224933102467997244076326912), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 84), ([(Int.negSucc 952044487263133592888828784797296885759), (Int.negSucc 912303992673248181347419821808226926591), (Int.negSucc 870057775849630053594978803552519979007), (Int.negSucc 825545344733358572022269694941232889855), (Int.negSucc 779035166356174208529821601081642188799), (Int.negSucc 730818368645304510986063949692451946495), (Int.negSucc 681201909569460107726773938826132848639), (Int.negSucc 630501530701613018361642640404419444735), (Int.negSucc 540963034904672633472323443522474606591), (Int.negSucc 480832105242319846387206392905627336703), (Int.negSucc 420522836833665092377128169243051819007), (Int.negSucc 360524611383918549135957412527936110591), (Int.negSucc 301291353633266181100162742259439108095), (Int.negSucc 243236168292063000389580860917945466879), (Int.negSucc 186727675366625285286367425018900512767), (Int.negSucc 132087955950620980998175313966202355711), (Int.negSucc 79591957478132290674874364509978361855), (Int.negSucc 29468164271518599894593938774533603327), (Int.ofNat 18099684807184979566683956076320129024), (Int.ofNat 62970057002360949665807999481845645312), (Int.ofNat 105040483482073810565255498905805651968), (Int.ofNat 144244016456426649135472191359560974336), (Int.ofNat 180545464183168453825176397180676603904), (Int.ofNat 213937555164059637437375484787796475904), (Int.ofNat 244437154368143590952059148621012008960), (Int.ofNat 272081626630614657889540119151861825536), (Int.ofNat 296925416822414627779593289379377840128), (Int.ofNat 319036893823923146315667387123329138688), (Int.ofNat 338495486203434647608069828791125409792), (Int.ofNat 355389121847981587206034504332865437696), (Int.ofNat 368913142775813539523805733911170908160), (Int.ofNat 380052120848224933102467997244076326912), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 84), ([(Int.negSucc 832187728411352997010469617245744005119), (Int.negSucc 797450326576516442139694671574077538303), (Int.negSucc 760522658087529809007547311671943888895), (Int.negSucc 721614078255084819890590276482731343871), (Int.negSucc 680959255702640131208337241539189145599), (Int.negSucc 638812667076694760386135095329844887551), (Int.negSucc 595442626156821550636874189915218247679), (Int.negSucc 551125124523132440356560573181231890431), (Int.negSucc 540963034904672633472323443522474606591), (Int.negSucc 480832105242319846387206392905627336703), (Int.negSucc 420522836833665092377128169243051819007), (Int.negSucc 369839742584522525984247344366249574399), (Int.negSucc 324792281105072859933402987694267564031), (Int.negSucc 280307845494737879440409667559026065407), (Int.negSucc 236576441440215579157706527766409641983), (Int.negSucc 193764582451881264267708074534186778623), (Int.negSucc 79591957478132290674874364509978361855), (Int.negSucc 29468164271518599894593938774533603327), (Int.ofNat 18099684807184979566683956076320129024), (Int.ofNat 62970057002360949665807999481845645312), (Int.ofNat 105040483482073810565255498905805651968), (Int.ofNat 144244016456426649135472191359560974336), (Int.ofNat 180545464183168453825176397180676603904), (Int.ofNat 213937555164059637437375484787796475904), (Int.ofNat 244437154368143590952059148621012008960), (Int.ofNat 272081626630614657889540119151861825536), (Int.ofNat 296925416822414627779593289379377840128), (Int.ofNat 319036893823923146315667387123329138688), (Int.ofNat 338495486203434647608069828791125409792), (Int.ofNat 355389121847981587206034504332865437696), (Int.ofNat 368913142775813539523805733911170908160), (Int.ofNat 380052120848224933102467997244076326912), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 93), ([(Int.negSucc 927691965580012866667606704457504522239), (Int.negSucc 888968000437170661785836851626936107007), (Int.negSucc 847802407392158198761430351380209467391), (Int.negSucc 804428567968217810161988527383006674943), (Int.negSucc 759108082029327190937397670771372851199), (Int.negSucc 712124630687722341880271738160812130303), (Int.negSucc 663777320177569089309322078271685263359), (Int.negSucc 614373815659859832204093261585070424063), (Int.negSucc 564223568243357305579352583728439230463), (Int.negSucc 513631411918427631440766141842549899263), (Int.negSucc 462891763785844761016192570140655615999), (Int.negSucc 412283606251698526574797135679376588799), (Int.negSucc 362066369614433954591379181999189131263), (Int.negSucc 312476773300811857633377879918553071615), (Int.negSucc 263726628592044872807090676225034682367), (Int.negSucc 216001558563866866404430777877054619647), (Int.negSucc 79591957478132290674874364509978361855), (Int.negSucc 29468164271518599894593938774533603327), (Int.ofNat 18099684807184979566683956076320129024), (Int.ofNat 62970057002360949665807999481845645312), (Int.ofNat 105040483482073810565255498905805651968), (Int.ofNat 144244016456426649135472191359560974336), (Int.ofNat 180545464183168453825176397180676603904), (Int.ofNat 213937555164059637437375484787796475904), (Int.ofNat 244437154368143590952059148621012008960), (Int.ofNat 272081626630614657889540119151861825536), (Int.ofNat 296925416822414627779593289379377840128), (Int.ofNat 319036893823923146315667387123329138688), (Int.ofNat 338495486203434647608069828791125409792), (Int.ofNat 355389121847981587206034504332865437696), (Int.ofNat 368913142775813539523805733911170908160), (Int.ofNat 380052120848224933102467997244076326912), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 93), ([(Int.negSucc 735939484565088827317350016028329902079), (Int.negSucc 705219702563180586381547712574899879935), (Int.negSucc 672562973334722350920174205419980324863), (Int.negSucc 638154438806446873036325302102233448447), (Int.negSucc 602201626558845456761524982812927590399), (Int.negSucc 564929581261124959711350953586162925567), (Int.negSucc 526575584355800168238247367419227013119), (Int.negSucc 487383707095399195713455692170802495487), (Int.negSucc 447599437527604503440917937389240844287), (Int.negSucc 407464600932866484572337947336285093887), (Int.negSucc 367212758856859689366259745079427071999), (Int.negSucc 327065228477869813816067556449556889599), (Int.negSucc 287227816256664069109217072668515237887), (Int.negSucc 247888312084047400551746843188052099071), (Int.negSucc 209214746180075922939454732623524397055), (Int.negSucc 171354373620515607973689595696634658815), (Int.negSucc 134433322185175147335988505921263239167), (Int.negSucc 98556818912567933142853087510646489087), (Int.negSucc 63809898965117528075653474752269385727), (Int.negSucc 30258496288509760818050454080781811711), (Int.ofNat 2049182312539657858493741127023198208), (Int.ofNat 33081091168311924133640883702276816896), (Int.ofNat 62819669162716080924028550511180382208), (Int.ofNat 91260121985434582690005970532196941824), (Int.ofNat 244437154368143590952059148621012008960), (Int.ofNat 272081626630614657889540119151861825536), (Int.ofNat 296925416822414627779593289379377840128), (Int.ofNat 319036893823923146315667387123329138688), (Int.ofNat 338495486203434647608069828791125409792), (Int.ofNat 355389121847981587206034504332865437696), (Int.ofNat 368913142775813539523805733911170908160), (Int.ofNat 380052120848224933102467997244076326912), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 92), ([(Int.negSucc 859106005475245870548223269194663198719), (Int.negSucc 823244973748804254021506346405985255423), (Int.negSucc 785122828127106554589714798407661387775), (Int.negSucc 744955695811447538265647619568704684031), (Int.negSucc 702985836110426726719775613484898713599), (Int.negSucc 659475957073918704654530348305835098111), (Int.negSucc 614703051466311904809560897698744238079), (Int.negSucc 568952038201740526551141826650169147391), (Int.negSucc 522509490103730990320032064219583086591), (Int.negSucc 475657704229402663031738948362270932991), (Int.negSucc 428669330885941692916535482434715647999), (Int.negSucc 381802726800997282457387853913941606399), (Int.negSucc 335298142117575692801284465568086228991), (Int.negSucc 289374795163191189154613572174660763647), (Int.negSucc 244228837624468988924078287416411029503), (Int.negSucc 200032169124381515849892188358489145343), (Int.negSucc 156932026134627174954970376390691520511), (Int.negSucc 115051246446384752744484572153398689791), (Int.negSucc 74489096670899897793952173461237399551), (Int.negSucc 35322545431125146228022646767676817407), (Int.ofNat 2392132597773086590431047806586191872), (Int.ofNat 38617528596343877860047871435618648064), (Int.ofNat 73333142427533832568241380702784847872), (Int.ofNat 106533377407278160569140770172531900416), (Int.ofNat 244437154368143590952059148621012008960), (Int.ofNat 272081626630614657889540119151861825536), (Int.ofNat 296925416822414627779593289379377840128), (Int.ofNat 319036893823923146315667387123329138688), (Int.ofNat 338495486203434647608069828791125409792), (Int.ofNat 355389121847981587206034504332865437696), (Int.ofNat 368913142775813539523805733911170908160), (Int.ofNat 380052120848224933102467997244076326912), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 92), ([(Int.negSucc 615030509044389143924242131279685877759), (Int.negSucc 589357741706009871384206398315919572991), (Int.negSucc 562066252089886306757052170018758852607), (Int.negSucc 533310764783884794755241474848043565055), (Int.negSucc 503264712245628865217979647984979148799), (Int.negSucc 472116166103782136130623895153143709695), (Int.negSucc 440063424356260697054922122354900336639), (Int.negSucc 407310459299474458716220169351055015935), (Int.negSucc 374062427256867164899550436564230209535), (Int.negSucc 340521423548033063193027280192967540735), (Int.negSucc 306882637423368608376773685106704383999), (Int.negSucc 273331025417583660593320496066671411199), (Int.negSucc 240038581634792750614520313411048308735), (Int.negSucc 207162243587600477501157696912054288383), (Int.negSucc 174842435473842924286061896115926597631), (Int.negSucc 143202219537233290855278159480175460351), (Int.negSucc 112347001771399192550014808611300048895), (Int.negSucc 82364721253424352880534356622244315135), (Int.negSucc 53326442548166224550054998594044297215), (Int.negSucc 25287267180993329659028868320370622463), (Int.ofNat 1712518036113821955510432782956363776), (Int.ofNat 27646132280855049512841459384673370112), (Int.ofNat 52498899588160763508107241987848011776), (Int.ofNat 76266813314581388281953163141057609728), (Int.ofNat 98955113634678869209482197028109811712), (Int.ofNat 120576915131868472107815440649186967552), (Int.ofNat 141151911897278483640743252014789558272), (Int.ofNat 160705178967768736248109120722044977152), (Int.ofNat 179266081606766796482047524841476587520), (Int.ofNat 196867297886681832438663311990112387072), (Int.ofNat 213543955263364687562644427905708326912), (Int.ofNat 229332878190257389122961418759631273984), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 82), ([(Int.negSucc 756316198078390274317686907150511636479), (Int.negSucc 724745845873126412755565832320545980415), (Int.negSucc 691184916191062948946692704248092688383), (Int.negSucc 655823677173899295445001697079316185087), (Int.negSucc 618875402431715424052807006245250662399), (Int.negSucc 580571367676960604878245664632558583807), (Int.negSucc 541155424207521637654798767689008414719), (Int.negSucc 500878401127752641641886998008145379327), (Int.negSucc 459992583565426870289621600084456112127), (Int.negSucc 418746492466281548666338354787388489727), (Int.negSucc 377380156234753054017631026814124031999), (Int.negSucc 336121019885494178405418526884600217599), (Int.negSucc 295180588254448616805523182988692553727), (Int.negSucc 254751850764292998058761914397891756031), (Int.negSucc 215007490060625849380932152331270619135), (Int.negSucc 176098838421965806199563649049685917695), (Int.negSucc 138155515857699035967647331617926545407), (Int.negSucc 101285662935593184166513473238679420927), (Int.negSucc 65576669274082943213747602621378592767), (Int.negSucc 31096294399829506465207601459596623871), (Int.ofNat 2105920131062632022169857273414811648), (Int.ofNat 33997041367454256757391121166867890176), (Int.ofNat 64559021960569435575602329665193115648), (Int.ofNat 93786934855089324055854827168956678144), (Int.ofNat 121687224005978230446243338264537726976), (Int.ofNat 148276016697528810669975572295289143296), (Int.ofNat 173577531175677999374001741727694585856), (Int.ofNat 197622602750651252732909624146941444096), (Int.ofNat 220447342516230919344984201286868008960), (Int.ofNat 242091935398402920639346106898113888256), (Int.ofNat 262599578382465686653524316779840536576), (Int.ofNat 282015555288024951200800487055485304832), (Int.ofNat 388931046913597592202838465120703610880), (Int.ofNat 395653132432645638598676974519095132160), (Int.ofNat 400321363337547867033522191157392572416), (Int.ofNat 403037547048683827794782013368146329600), (Int.ofNat 403901545624010911109924623911521091584), (Int.ofNat 403010671691057412363927444580116463616), (Int.ofNat 400459225159932744928741712881992597504), (Int.ofNat 396338150396878540745076813401501466624), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 82), ([(Int.negSucc 476561703609952554822639105901330431999), (Int.negSucc 456668938032892457183253746223048294399), (Int.negSucc 435521891513653073008407693340809625599), (Int.negSucc 413240453735916112516796662676665139199), (Int.negSucc 389959010337874956811445796507484159999), (Int.negSucc 365823290245881393408883860593390387199), (Int.negSucc 340986946376855213586731371644059647999), (Int.negSucc 315608028426928362522927885624488755199), (Int.negSucc 289845503545809585106461649204884275199), (Int.negSucc 263855967037928699996285455066936115199), (Int.negSucc 237790662980331274540063138827468799999), (Int.negSucc 211792906541905560806011101343907839999), (Int.negSucc 185995968840201554259608271192273715199), (Int.negSucc 160521454262753399513736451256536268799), (Int.negSucc 135478171712476829500193639982589542399), (Int.negSucc 110961477032133447687662136266745446399), (Int.negSucc 87053044966561401118272414901547827199), (Int.negSucc 63821015869405945335604014591718195199), (Int.negSucc 41320454732723146516891429357433651199), (Int.negSucc 19594057449505257306334385106898124799), (Int.ofNat 1326959395918797668388921203176243200), (Int.ofNat 21421844452011547887550648547698278400), (Int.ofNat 40679225920442938563671143904129843200), (Int.ofNat 59095999218919882796393917882931609600), (Int.ofNat 76676224741975221536827811947767398400), (Int.ofNat 93430064437874293321992282682320486400), (Int.ofNat 109372778443278820344215432918885990400), (Int.ofNat 124523796367140350792325799426287206400), (Int.ofNat 138905872137532696892919150767243264000), (Int.ofNat 152544326641190728837548994954946150400), (Int.ofNat 165466378690771028395291531027048038400), (Int.ofNat 177700562032175250191180048345386188800), (Int.ofNat 189276224082292732890562488732064153600), (Int.ofNat 200223100717084310575776108535349248000), (Int.ofNat 210570960606665244773817244620265881600), (Int.ofNat 220349312204890393712150783765092761600), (Int.ofNat 229587166427821447987091411241114009600), (Int.ofNat 238312848241447747967908695488908492800), (Int.ofNat 246553850718987956534107450411843584000), (Int.ofNat 254336725577644081389826057519811788800), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 67), ([(Int.negSucc 629398937657895754762321623783487569919), (Int.negSucc 603126399544915699964909806004379582463), (Int.negSucc 575197322338357290081578056072860532735), (Int.negSucc 545770045323508898610380373980717514751), (Int.negSucc 515022052711281059962561303622031769599), (Int.negSucc 483145809885981933789112154457355845631), (Int.negSucc 450344247511038277798961962128643194879), (Int.negSucc 416826103112124242824561922380463603711), (Int.negSucc 382801325903352673023979643474555174911), (Int.negSucc 348476732583387653596099857576007565311), (Int.negSucc 314052072441142757682795260283977727999), (Int.negSucc 279716622991712557331173181825115750399), (Int.negSucc 245646396489483109594066007328987021311), (Int.negSucc 212001996843137712332811515763756105727), (Int.negSucc 178927128860226187293478233674658873343), (Int.negSucc 146547729781779442135540169349827395583), (Int.negSucc 114971668110963403274565753553689772031), (Int.negSucc 84288937369857341492629971758965850111), (Int.negSucc 54572262343603863711225402314794729471), (Int.negSucc 25878031847099588907161691293732569087), (Int.ofNat 1752526121549252057475210115905748992), (Int.ofNat 28292005082733170220851705426953109504), (Int.ofNat 53725386209437785150621240324094164992), (Int.ofNat 78048569254449905540933455603906379776), (Int.ofNat 101266916814021146459689925958596296704), (Int.ofNat 123393849856295379966961566629425577984), (Int.ofNat 144449522568507221424976361585821876224), (Int.ofNat 164459595794028218200446429894681821184), (Int.ofNat 183454120831669663401318427872030883840), (Int.ofNat 201466539183530363892155241112560205824), (Int.ofNat 218532798957988711992618640105332015104), (Int.ofNat 234690584906508918093529307239759740928), (Int.ofNat 249978656402480059925217866062984380416), (Int.ofNat 264436285860362435868146287483163770880), (Int.ofNat 278102789006124175650026397878867460096), (Int.ofNat 291017137895991131103335733054350032896), (Int.ofNat 303217647483958546244114751783778123776), (Int.ofNat 314741726784153746223556456749799047168), (Int.ofNat 325625686123121433658344319248016343040), (Int.ofNat 335904592570819907896691280963780476928), (Int.ofNat 390734795389533192557916042617889488896), (Int.ofNat 383732756351104087511122806436756717568), (Int.ofNat 375411793112736652168483042071962189824), (Int.ofNat 365847802454262601178936610825065988096), (Int.ofNat 355112838241151586312215539731933429760), (Int.ofNat 343275168782606006688010988601307299840), (Int.ofNat 330399363247822361150871409760522993664), (Int.ofNat 316546400234880118647159382052326866944), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 67), ([(Int.negSucc 325707895815389361724510163515463434239), (Int.negSucc 312112110067241928514734887003811217407), (Int.negSucc 297659081273033612227905569497381076991), (Int.negSucc 282430748489776645172629655380132102143), (Int.negSucc 266518958089330564816993673146479411199), (Int.negSucc 250023309056678698498130128382149525503), (Int.negSucc 233048816058078834225390860075647631359), (Int.negSucc 215703498755143417341326368512109707263), (Int.negSucc 198096003846596235040731299383726833663), (Int.negSucc 180333356984549173422917578091306942463), (Int.negSucc 162518926504552272670150140064956415999), (Int.negSucc 144750661699936128660678403758542028799), (Int.negSucc 127119647219218159332568972022947774463), (Int.negSucc 109708994040233215282613323096618172415), (Int.negSucc 92593068018538314935155835247177760767), (Int.negSucc 75837040464929772078033431586876162047), (Int.negSucc 59496732292168685348045759519920226303), (Int.negSucc 43618714282249903189498075492399448063), (Int.negSucc 28240620811917956543117735073345961983), (Int.negSucc 13391632550456853765750131159870734335), (Int.ofNat 906915409700884804877739891489767424), (Int.ofNat 14640840478990473554527949679165964288), (Int.ofNat 27802370558903655951925619257375719424), (Int.ofNat 40389383810949409083437573589142863872), (Int.ofNat 52404655327103135056903093294819442688), (Int.ofNat 63855130329278001336840811732793294848), (Int.ofNat 74751238415497295278068505164411568128), (Int.ofNat 85106258825364592218434213357706805248), (Int.ofNat 94935742816940111416164955581820436480), (Int.ofNat 104256996045873733629693514860963299328), (Int.ofNat 113088621312453046614718893793359167488), (Int.ofNat 121450120113057132956179061339183906816), (Int.ofNat 129361550050574005940431370659091709952), (Int.ofNat 136843234221710902580945746700649103360), (Int.ofNat 143915518136463733103970390876107046912), (Int.ofNat 150598569459042666050546067568708288512), (Int.ofNat 156912215809574441271283849446788431872), (Int.ofNat 162875815993018723281040420197258756096), (Int.ofNat 168508160254079854096275726771557498880), (Int.ofNat 173827395464138059744657634651396898816), (Int.ofNat 178850971507267297294350883655449051136), (Int.ofNat 183595605494636836266927332496920018944), (Int.ofNat 188077260816229599240864188890630586368), (Int.ofNat 192311138394447002587835242280413822976), (Int.ofNat 196311677847147827927216605329931370496), (Int.ofNat 200092566579658447385516518434213462016), (Int.ofNat 203666755112886711988059749081956745216), (Int.ofNat 207046477210092027250322607838263771136), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 50), ([(Int.negSucc 485973046966396067372074032684188303359), (Int.negSucc 465687430587987938631748148374129344511), (Int.negSucc 444122763193508991690058034040000217087), (Int.negSucc 421401302099141569814201117397185724415), (Int.negSucc 397660086847859132381354732622236876799), (Int.negSucc 373047724282876012509256357356247187455), (Int.negSucc 347720901724312882270259006099465175039), (Int.negSucc 321840790100969800533203063967471108095), (Int.negSucc 295569495913487345881549212876271517695), (Int.negSucc 269066706977017100821840325863219920895), (Int.negSucc 242486654201010430120497869618151423999), (Int.negSucc 215975483003308401329329535811007283199), (Int.negSucc 189669096396213061824512871456514768895), (Int.negSucc 163691500262460677099514996105804775423), (Int.negSucc 138153652309492859542836928765390487551), (Int.negSucc 113152791507839294882210259152217833471), (Int.negSucc 88772205549961489422251038294363078655), (Int.negSucc 65081380454210291290880067445557559295), (Int.negSucc 42136468659541578046517981937114546175), (Int.negSucc 19981009235614582143709491995611234303), (Int.ofNat 1353164754848083363567030957649166336), (Int.ofNat 21844892153786623532652857712372088832), (Int.ofNat 41482576587757512075840965693287694336), (Int.ofNat 60263052163855170054150265501445521408), (Int.ofNat 78190459463011852645950258593956626432), (Int.ofNat 95275161115972357107430702197266972672), (Int.ofNat 111532718623072200253257698141999726592), (Int.ofNat 126982945297450109591406583664735158272), (Int.ofNat 141649044421435995391358637792003358720), (Int.ofNat 155556836929413009968380583814881083392), (Int.ofNat 168734079162734911864951510987421253632), (Int.ofNat 181209868363861916305325950937306497024), (Int.ofNat 193014131514962900894765569327159574528), (Int.ofNat 204177191728733317976875280540672983040), (Int.ofNat 214729405559655966777191909464335187968), (Int.ofNat 224700864207091779881041052434188730368), (Int.ofNat 234121151507020421398898311534800273408), (Int.ofNat 243019151798915223290610909362408914944), (Int.ofNat 251422901100906335600050572705996472320), (Int.ofNat 259359475484807977601995970607027585024), (Int.ofNat 266854911081280726993138534320915349504), (Int.ofNat 273934150685865563188021649612384239616), (Int.ofNat 280621012503062848759008480479204605952), (Int.ofNat 286938177096257829772619730492288139264), (Int.ofNat 292907189123034858633742072667694956544), (Int.ofNat 298548470900927469494717859180339789824), (Int.ofNat 303881345277758048533857174105698074624), (Int.ofNat 308924065661821028442973579072193429504), (Int.ofNat 301773792699936662787772812829795549184), (Int.ofNat 286135724438259713002392175172432953344), (Int.ofNat 269683194139595876061326957072558850048), (Int.ofNat 252464163788708735489046875517623468032), (Int.ofNat 234523708784487200515642257201231298560), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 50), ([(Int.negSucc 166042614887700960349503812086488104959), (Int.negSucc 159111619827160969771907787596320735231), (Int.negSucc 151743610869227087585872703407278522367), (Int.negSucc 143980359722422631150179058555474149375), (Int.negSucc 135868688744901759736301072233057484799), (Int.negSucc 127459372499145961531686746165205794815), (Int.negSucc 118805946407572154385700076157078077439), (Int.negSucc 109963477809056215761063719352303353855), (Int.negSucc 100987353699697371011839645821704339455), (Int.negSucc 91932134682308858139085761265748934655), (Int.negSucc 82850516896443419942636715312676863999), (Int.negSucc 73792433908342363802687133644436275199), (Int.negSucc 64804319757248421023949959187614662655), (Int.negSucc 55928543585153145113548475840136740863), (Int.negSucc 47203016358519710714125939951032860671), (Int.negSucc 38660961757213749461532108909856161791), (Int.negSucc 30330836722068910985932322919747158015), (Int.negSucc 22236382570133808065879478078648877055), (Int.negSucc 14396784928789953954270400705237876735), (Int.negSucc 6826919810238281705005993288263532543), (Int.ofNat 462336369622545974617729351859306496), (Int.ofNat 7463753469038302821696062347387338752), (Int.ofNat 14173369350228309527398891977489514496), (Int.ofNat 20590102321235001421502688627301285888), (Int.ofNat 26715367096083029637296019644300132352), (Int.ofNat 32552704279167478659398941222205652992), (Int.ofNat 38107430774838115269498811377738842112), (Int.ofNat 43386316206109383400562510316900974592), (Int.ofNat 48397288448191823885983408579328081920), (Int.ofNat 53149169750571463917951528768909606912), (Int.ofNat 57651443634046139804428913379274391552), (Int.ofNat 61914051765657418268400403433037758464), (Int.ofNat 65947219309961311494583378816645726208), (Int.ofNat 69761306777597076197160669379234365440), (Int.ofNat 73366686105273485202117777932364546048), (Int.ofNat 76773638565703471195434680257974632448), (Int.ofNat 79992272080540582064662386907061157888), (Int.ofNat 83032455574173514848924101790960451584), (Int.ofNat 85903768124681657355111106847724011520), (Int.ofNat 88615460824883807451256660791304126464), (Int.ofNat 91176429450468403880645289474726559744), (Int.ofNat 93595196216854771924539543689495576576), (Int.ofNat 95879899099969472951406593772798083072), (Int.ofNat 98038287377421873865126124420652335104), (Int.ofNat 100077722221409685820586926943904989184), (Int.ofNat 102005181333734485135295179999636619264), (Int.ofNat 103827266759920265599848267847579992064), (Int.ofNat 105550215149638732216897894387489439744), (Int.ofNat 107179909847545582886482767552354189312), (Int.ofNat 108721894299130185596406696140592906240), (Int.ofNat 110181386346864683588734744226300952576), (Int.ofNat 111563293067093707490944599640613322752), (Int.ofNat 112872225864589272242642765368854052864), (Int.ofNat 114112515597423179460005701413383438336), (Int.ofNat 115288227552873583769182185654258237440), (Int.ofNat 116403176133197737700181514599134134272), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 39), ([(Int.negSucc 331196548971536520395497647253959475199), (Int.negSucc 317371654401295422333080550397276323839), (Int.negSucc 302675070989202803936237862168727388159), (Int.negSucc 287190118584906446084508049210469253119), (Int.negSucc 271010191305608459230939943666712575999), (Int.negSucc 254236566524474653219520098611411025919), (Int.negSucc 236976028558074653280026293544209612799), (Int.negSucc 219338417356887868977754450749523230719), (Int.negSucc 201434210474995039859181873506518302719), (Int.negSucc 183372237102864965433616698654295326719), (Int.negSucc 165257607483285587113683357196615679999), (Int.negSucc 147189921498059221693778905345818623999), (Int.negSucc 129261798704896415918243656564966686719), (Int.negSucc 111557750622842916554721469493076295679), (Int.negSucc 94153396280599705236809639273315696639), (Int.negSucc 77115005220615714884165660859999191039), (Int.negSucc 60499339019458299772488118326704209919), (Int.negSucc 44353753244731942894076975005795614719), (Int.negSucc 28716516467326765015840637764050616319), (Int.negSucc 13617301093370191206785407423642337279), (Int.ofNat 922198257276169350979792649343467520), (Int.ofNat 14887559997725153504763645838743306240), (Int.ofNat 28270881058271443515077850241192427520), (Int.ofNat 41070003844350306826349499665413570560), (Int.ofNat 53287750212284970944634529178179338240), (Int.ofNat 64931182421108868467075766306251735040), (Int.ofNat 76010905822785683417150243829385789440), (Int.ofNat 86540423431476801390048250176775127040), (Int.ofNat 96535548566625450487882408956159590400), (Int.ofNat 106013878509423054223426476905531965440), (Int.ofNat 114994329544478039526468348631308042240), (Int.ofNat 123496731796830402109957297512571207680), (Int.ofNat 131541480869234939081973142427491368960), (Int.ofNat 139149242332223802295242065353428172800), (Int.ofNat 146340704547314425329768553594497269760), (Int.ofNat 153136375033277585838827151342446837760), (Int.ofNat 159556415534561803088875764746614210560), (Int.ofNat 165620511080229092875649865383757742080), (Int.ofNat 171347768558016484761862053678179942400), (Int.ofNat 176756640640557889236968175841239367680), (Int.ofNat 181864871267928138497954995739327201280), (Int.ofNat 186689459259005033886321548788362117120), (Int.ofNat 191246637010178583172585425780489584640), (Int.ofNat 195551861601566324450732816632098324480), (Int.ofNat 199619815979651099107070002403035054080), (Int.ofNat 203464418202504911933863987351576903680), (Int.ofNat 207098837026203897733110654863860039680), (Int.ofNat 210535512370763831696887350375512801280), (Int.ofNat 213786179437101027561952321004309053440), (Int.ofNat 216861895446981910913626795418635468800), (Int.ofNat 219773068158806454757190573944335237120), (Int.ofNat 222529485461978717783318593932613386240), (Int.ofNat 225140345485228695988348307929489735680), (Int.ofNat 215904167693552058429275893070198472704), (Int.ofNat 196645289995614298197926741916505866240), (Int.ofNat 176784380545816449906305144936774762496), (Int.ofNat 156356439800533624748375394518214639616), (Int.ofNat 135394299101627403202461590695991836672), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 39), ([(Int.negSucc 42007005532254795021014161674532290559), (Int.negSucc 40253537917636422675382933337252298751), (Int.negSucc 38389510461389964683289061148063694847), (Int.negSucc 36425490958970927935812954492539764735), (Int.negSucc 34373324966168380368728782801784012799), (Int.negSucc 32245857904192414460459840102073368575), (Int.negSucc 30056633662285921448432205276475555839), (Int.negSucc 27819583688170138572385489093725782015), (Int.negSucc 25548720299424674561122828472985583615), (Int.negSucc 23257846744967097575328226532252450815), (Int.negSucc 20960294584452847026497106586107903999), (Int.negSucc 18668696476038760818983442691863347199), (Int.negSucc 16394799734982874140873255825300258815), (Int.negSucc 14149323301017856245511394725833211903), (Int.negSucc 11941858243153483755919085567939182591), (Int.negSucc 9780809797026772809562589879611686911), (Int.negSucc 7673377264285909578733812663793483775), (Int.negSucc 5625566944200985622222396331147657215), (Int.negSucc 3642232595285139743045994202787741695), (Int.negSucc 1727137689507571648836956549896208383), (Int.ofNat 116966156246286975971637099082285056), (Int.ofNat 1888249793448064781425727973172969472), (Int.ofNat 3585710843619290336548260694307373056), (Int.ofNat 5209075650264753986982377611558125568), (Int.ofNat 6758702120900548943334605970915459072), (Int.ofNat 8235485990567420196113980325586010112), (Int.ofNat 9640772379194888118498832603448082432), (Int.ofNat 10976273928995985513845519734341107712), (Int.ofNat 12243996307600395575139586926570373120), (Int.ofNat 13446171449763043237849031519326175232), (Int.ofNat 14585198584807613836278086917551030272), (Int.ofNat 15663592848157006942239788387484565504), (Int.ofNat 16683941097072914809102352621489881088), (Int.ofNat 17648864429928394186698923804815523840), (Int.ofNat 18560986835769873235305725381289443328), (Int.ofNat 19422909366622597878985790813506633728), (Int.ofNat 20237189218547997015433780209351917568), (Int.ofNat 21006323123855868231456984495317581824), (Int.ofNat 21732734486840024234206131319964958720), (Int.ofNat 22418763735031562822957424198763413504), (Int.ofNat 23066661404528163964022029177097027584), (Int.ofNat 23678583524675118227731512644322983936), (Int.ofNat 24256588916335970935583453282400468992), (Int.ofNat 24802638063857633958684259430164332544), (Int.ofNat 25318593265069145143305627809479655424), (Int.ofNat 25806219803891017788448923249545314304), (Int.ofNat 26267187927223652567107522819054895104), (Int.ofNat 26703075440725188705513863983696707584), (Int.ofNat 27115370767663756568109487622436421632), (Int.ofNat 27505476340454053585228850386320752640), (Int.ofNat 27874712217430152588047279842903719936), (Int.ofNat 28224319836419899805567042318313193472), (Int.ofNat 28555465833505848562074828686862843904), (Int.ofNat 28869245869456197566540959308679479296), (Int.ofNat 29166688418468966062899188452913315840), (Int.ofNat 29448758483515415501788903747922952192), (Int.ofNat 29716361211565251627461625799161937920), (Int.ofNat 29970345388489692444980938023897137152), (Int.ofNat 30211506799407825918147733782827892736), (Int.ofNat 30440591444680420047910359014244876288), (Int.ofNat 30658298606211093442413309323108155392), (Int.ofNat 30865283760738547275738505396745142272), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 31), ([(Int.negSucc 168459056943318975771281285995539988479), (Int.negSucc 161427194114809317168694407296834338815), (Int.negSucc 153951957462803263997784203971457449983), (Int.negSucc 146075726605506109110474367310692876287), (Int.negSucc 137846005313584476976085689793144422399), (Int.negSucc 129314307079030324246756262841583403007), (Int.negSucc 120534946432962759525171979216454942719), (Int.negSucc 111563792117160406872975073575098646527), (Int.negSucc 102457037182642784475737591289456099327), (Int.negSucc 93270036260523075788435877642190716927), (Int.negSucc 84056252384851981771432616454520831999), (Int.negSucc 74866345812242038237915360303618457599), (Int.negSucc 65747426343187473528883170218688380927), (Int.negSucc 56742479723897006035269343372568952831), (Int.negSucc 47889968644581311590445903232983105535), (Int.negSucc 39223600294097517774697945864492548095), (Int.negSucc 30772245751232059241771288746795204607), (Int.negSucc 22559991843835163340242223240868528127), (Int.negSucc 14606303410483008381230481555186515967), (Int.negSucc 6926272956121637059761370063723036671), (Int.ofNat 469064817305409038348908940752846848), (Int.ofNat 7572374546751075851712053414069272576), (Int.ofNat 14379636432873705512779757156300750848), (Int.ofNat 20889753041697100057337087141026463744), (Int.ofNat 27104159675782583277635267335475429376), (Int.ofNat 33026448466450230417782362992013213696), (Int.ofNat 38662013695723516688160639476098400256), (Int.ofNat 44017723505914259443288820134755434496), (Int.ofNat 49101621147741168904021531406851112960), (Int.ofNat 53922657262155906604471251933547462656), (Int.ofNat 58490453384998451610508053876337278976), (Int.ofNat 62815095865820691511076533386327621632), (Int.ofNat 66906958677469061245219734520179195904), (Int.ofNat 70776553108584255953263119315993886720), (Int.ofNat 74434402040161719915140481033462349824), (Int.ofNat 77890936369754886017312101343925633024), (Int.ofNat 81156411121054902823061855346301599744), (Int.ofNat 84240838842326498778647850662013960192), (Int.ofNat 87153938017350066438866299671816437760), (Int.ofNat 89905094371428738419667956674049605632), (Int.ofNat 92503333141753986442260457914758070272), (Int.ofNat 94957300568771844875939666848947109888), (Int.ofNat 97275253061542982557934012224541556736), (Int.ofNat 99465052674028359011268025223009533952), (Int.ofNat 101534167706623402740205412661426388992), (Int.ofNat 103489677408627579650974668929244332032), (Int.ofNat 105338279906082936523298975665652498432), (Int.ofNat 107086302611520839759643661175747510272), (Int.ofNat 108739714490757936448139333340921593856), (Int.ofNat 110304139663843090007756418195778437120), (Int.ofNat 111784871909260399432668821122751397888), (Int.ofNat 113186889716742301326701950953456664576), (Int.ofNat 114514871601497695226492002526226808832), (Int.ofNat 115773211449198789379434902057037856768), (Int.ofNat 116966033709834189253755224141301022720), (Int.ofNat 118097208297205805377018158195551502336), (Int.ofNat 119170365086925567566333836357124751360), (Int.ofNat 120188907931888974596173935430930006016), (Int.ofNat 113928750525833465733712745734718095360), (Int.ofNat 91988670985155681055261892078406205440), (Int.ofNat 69601140391337706015986772159124996096), (Int.ofNat 46791553818182305013104265357250527232), (Int.ofNat 23583727678430579459951185824451657728), (Int.ofNat 0)], 31), ([(Int.negSucc 1528875974481579453007891517163207393279), (Int.negSucc 1465057226297705837170932758706154110975), (Int.negSucc 1397214571066283253827956923144626765823), (Int.negSucc 1325732631503700143903221281703138951167), (Int.negSucc 1251042535356883891164449103797446246399), (Int.negSucc 1173611801212826533673186042257592025087), (Int.negSucc 1093933368918159039882022239166445649919), (Int.negSucc 1012514283796414198182366753409160183807), (Int.negSucc 929864534489315591630415272241799364607), (Int.negSucc 846486500430304499033631858857982558207), (Int.negSucc 762865393573942138227897316149297151999), (Int.negSucc 679460988838842936005161734440065433599), (Int.negSucc 596700838435289538346084603242592862207), (Int.negSucc 514975066087207247774615087109376049151), (Int.negSucc 434632745831006086431463355388207824895), (Int.negSucc 355979792422152809229008042226201133055), (Int.negSucc 279278229758411467645112851358640242687), (Int.negSucc 204746661535361795730066720694267281407), (Int.negSucc 132561743876968053268179307227825307647), (Int.negSucc 62860451123615589377158951883235131391), (Int.ofNat 4257069597000809176369909496260067328), (Int.ofNat 68724245073976166331430043586276622336), (Int.ofNat 130504593002664995213520146188183011328), (Int.ofNat 189588153452920272643875347842344157184), (Int.ofNat 245987952732985301707844133276547547136), (Int.ofNat 299736591780868976137880563644582854656), (Int.ofNat 350883027229327729092765174201965346816), (Int.ofNat 399489591955918811870424262454286483456), (Int.ofNat 445629283714539810046631916947961282560), (Int.ofNat 489383335418134137666290670010122633216), (Int.ofNat 530839068788966373956470525585298292736), (Int.ofNat 570088024037339919657829402429412605952), (Int.ofNat 607224351742823644215645392450244050944), (Int.ofNat 642343448715510145549663187679230033920), (Int.ofNat 675540816973683170306598212862228824064), (Int.ofNat 706911123725809212879835993421081739264), (Int.ofNat 736547440010178674036284726444434653184), (Int.ofNat 764540636242209058925892314867655770112), (Int.ofNat 790978914010047868859759147187815055360), (Int.ofNat 815947454901312987010245925317170429952), (Int.ofNat 839528168838548271968161439515506900992), (Int.ofNat 861799526101282717050584996915621920768), (Int.ofNat 882836458994596219804183115873539588096), (Int.ofNat 902710320793457149125215399076505321472), (Int.ofNat 921488891202037918508061545848123686912), (Int.ofNat 939236419031697840408706329295666020352), (Int.ofNat 956013694151296149550326553722069450752), (Int.ofNat 971878141962443011046014803964950740992), (Int.ofNat 986883934728685193372312947349746876416), (Int.ofNat 1001082115012983265593050104431189688320), (Int.ofNat 1014520727312827734730968800116781088768), (Int.ofNat 1027244954674350021145150580434545934336), (Int.ofNat 1039297257678945519198872926144956465152), (Int.ofNat 1050717513709052136786319418342609256448), (Int.ofNat 1061543154842291271331088559469672529920), (Int.ofNat 1071809303074134181006851961097023389696), (Int.ofNat 1081548901896691850321495692539812904960), (Int.ofNat 1090792843498291966729228907017379250176), (Int.ofNat 1099570091065765101829728100312225415168), (Int.ofNat 1107907795832913365840127482757113708544), (Int.ofNat 1115831408680804949172050761391114551296), (Int.ofNat 1123364786169195397283359755481944948736), (Int.negSucc 9244856085238297068137606309218353151), (Int.negSucc 9244856085238297068137606309218353151)], 29), ([(Int.negSucc 1528875974481579453007891517163207393279), (Int.negSucc 1465057226297705837170932758706154110975), (Int.negSucc 1397214571066283253827956923144626765823), (Int.negSucc 1325732631503700143903221281703138951167), (Int.negSucc 1251042535356883891164449103797446246399), (Int.negSucc 1173611801212826533673186042257592025087), (Int.negSucc 1093933368918159039882022239166445649919), (Int.negSucc 1012514283796414198182366753409160183807), (Int.negSucc 929864534489315591630415272241799364607), (Int.negSucc 846486500430304499033631858857982558207), (Int.negSucc 762865393573942138227897316149297151999), (Int.negSucc 679460988838842936005161734440065433599), (Int.negSucc 596700838435289538346084603242592862207), (Int.negSucc 514975066087207247774615087109376049151), (Int.negSucc 434632745831006086431463355388207824895), (Int.negSucc 355979792422152809229008042226201133055), (Int.negSucc 279278229758411467645112851358640242687), (Int.negSucc 204746661535361795730066720694267281407), (Int.negSucc 132561743876968053268179307227825307647), (Int.negSucc 62860451123615589377158951883235131391), (Int.ofNat 4257069597000809176369909496260067328), (Int.ofNat 68724245073976166331430043586276622336), (Int.ofNat 130504593002664995213520146188183011328), (Int.ofNat 189588153452920272643875347842344157184), (Int.ofNat 245987952732985301707844133276547547136), (Int.ofNat 299736591780868976137880563644582854656), (Int.ofNat 350883027229327729092765174201965346816), (Int.ofNat 399489591955918811870424262454286483456), (Int.ofNat 445629283714539810046631916947961282560), (Int.ofNat 489383335418134137666290670010122633216), (Int.ofNat 530839068788966373956470525585298292736), (Int.ofNat 570088024037339919657829402429412605952), (Int.ofNat 607224351742823644215645392450244050944), (Int.ofNat 642343448715510145549663187679230033920), (Int.ofNat 675540816973683170306598212862228824064), (Int.ofNat 706911123725809212879835993421081739264), (Int.ofNat 736547440010178674036284726444434653184), (Int.ofNat 764540636242209058925892314867655770112), (Int.ofNat 790978914010047868859759147187815055360), (Int.ofNat 815947454901312987010245925317170429952), (Int.ofNat 839528168838548271968161439515506900992), (Int.ofNat 861799526101282717050584996915621920768), (Int.ofNat 882836458994596219804183115873539588096), (Int.ofNat 902710320793457149125215399076505321472), (Int.ofNat 921488891202037918508061545848123686912), (Int.ofNat 939236419031697840408706329295666020352), (Int.ofNat 956013694151296149550326553722069450752), (Int.ofNat 971878141962443011046014803964950740992), (Int.ofNat 986883934728685193372312947349746876416), (Int.ofNat 1001082115012983265593050104431189688320), (Int.ofNat 1014520727312827734730968800116781088768), (Int.ofNat 1027244954674350021145150580434545934336), (Int.ofNat 1039297257678945519198872926144956465152), (Int.ofNat 1050717513709052136786319418342609256448), (Int.ofNat 1061543154842291271331088559469672529920), (Int.ofNat 1071809303074134181006851961097023389696), (Int.ofNat 1081548901896691850321495692539812904960), (Int.ofNat 1090792843498291966729228907017379250176), (Int.ofNat 1099570091065765101829728100312225415168), (Int.ofNat 1107907795832913365840127482757113708544), (Int.ofNat 1115831408680804949172050761391114551296), (Int.ofNat 1123364786169195397283359755481944948736), (Int.ofNat 1130530291006503259040332127063991386112), (Int.negSucc 6745645987376540546982143087402287103)], 27)]⟩
-- subcell a ∈ [8/15, 111/200]
set_option maxRecDepth 100000 in
def hd2 : BCell2 := ⟨⟨(Int.ofNat 9838263505978427528), (Int.ofNat 10237942960908801147)⟩, [(Int.negSucc 39535536079496019967), (Int.negSucc 37882381067947606015), (Int.negSucc 36133497275135557631), (Int.negSucc 34297899844695490559), (Int.negSucc 32385627094702358527), (Int.negSucc 30407525394368430079), (Int.negSucc 28375016204782272511), (Int.negSucc 26299855241201319935), (Int.negSucc 24193893604872159231), (Int.negSucc 22068849990262849535), (Int.negSucc 19936101810871205887), (Int.negSucc 17806501449820012543), (Int.negSucc 15690221998338736127), (Int.negSucc 13596634958448820223), (Int.negSucc 11534220600486658047), (Int.negSucc 9510510094056423423), (Int.negSucc 7532057248369999871), (Int.negSucc 5604436742418464767), (Int.negSucc 3732265101206487039), (Int.negSucc 1919240357543935999), (Int.negSucc 168196290369290239), (Int.ofNat 1518832706497019904), (Int.ofNat 3140539747789701120), (Int.ofNat 4696269769676947456), (Int.ofNat 6185942746532937728), (Int.ofNat 7609978027857936384), (Int.ofNat 8969221527006347264), (Int.ofNat 10264877045532065792), (Int.ofNat 11498442618149273600), (Int.ofNat 12671652422511230976), (Int.ofNat 13786424514625667072), (Int.ofNat 14844814425273139200), (Int.ofNat 15848974479502868480), (Int.ofNat 16801118573371064320), (Int.ofNat 17703492055012999168), (Int.ofNat 18558346302144380928), (Int.ofNat 19367917559247536128), (Int.ofNat 20134409590181724160), (Int.ofNat 20859979708734898176), (Int.ofNat 21546727768726700032), (Int.ofNat 22196687720270528512), (Int.ofNat 22811821370142359552), (Int.ofNat 23394014016500137984), (Int.ofNat 23945071661751992320), (Int.ofNat 24466719540875624448), (Int.ofNat 24960601733159976960), (Int.ofNat 25428281655925145600), (Int.ofNat 25871243265150287872), (Int.ofNat 26290892813356761088), (Int.ofNat 26688561036853772288), (Int.ofNat 27065505664502595584), (Int.ofNat 27422914157536608256), (Int.ofNat 27761906605057114112), (Int.ofNat 28083538713062146048), (Int.ofNat 28388804836408164352), (Int.ofNat 28678641012717912064), (Int.ofNat 28953927965334306816), (Int.ofNat 29215494050037104640), (Int.ofNat 29464118125255458816), (Int.ofNat 29700532331448631296), (Int.ofNat 29925424768397344768), (Int.ofNat 30139442063426453504), (Int.ofNat 30343191825693540352), (Int.ofNat 30537244984211406848)], [(Int.negSucc 48298904244684062719), (Int.negSucc 46277967931517173759), (Int.negSucc 44052915613417340927), (Int.negSucc 41643631623719092223), (Int.negSucc 39072148314145161215), (Int.negSucc 36362175612073279487), (Int.negSucc 33538594408927068159), (Int.negSucc 30626935390875942911), (Int.negSucc 27652864542655905791), (Int.negSucc 24641694817052524543), (Int.negSucc 21617940615745503231), (Int.negSucc 18604928102278627327), (Int.negSucc 15624470329290653695), (Int.negSucc 12696612066555854847), (Int.negSucc 9839445371112128511), (Int.negSucc 7068993587458867199), (Int.negSucc 4399158757293031423), (Int.negSucc 1841725431091298303), (Int.ofNat 593587394175827968), (Int.ofNat 2899035089230888960), (Int.ofNat 5068725872446406656), (Int.ofNat 7098477452594249728), (Int.ofNat 8985659587927474176), (Int.ofNat 10729029359739338752), (Int.ofNat 12328564895690784768), (Int.ofNat 13785302190983741440), (Int.ofNat 15101178629297537024), (Int.ofNat 16278885843769229312), (Int.ofNat 17321733709186990080), (Int.ofNat 18233526534457524224), (Int.ofNat 18989023198730780672), (Int.ofNat 19603675833857736704), (Int.ofNat 20101044302417756160), (Int.ofNat 20485986968101978112), (Int.ofNat 20763411937704804352), (Int.ofNat 20938224670609506304), (Int.ofNat 21015284594904137728), (Int.ofNat 20999369756160032768), (Int.ofNat 20895148550255542272), (Int.ofNat 20707157637798559744), (Int.ofNat 20439785199743533056), (Int.ofNat 20097258761998041088), (Int.ofNat 19683636891388739584), (Int.ofNat 19202804137901162496), (Int.ofNat 18658468670904205312), (Int.ofNat 18054162124430639104), (Int.ofNat 17393241230590083072), (Int.ofNat 16678890877703159808), (Int.ofNat 15914128282711228416), (Int.ofNat 15101808014207746048), (Int.ofNat 14244627643759591424), (Int.ofNat 13345133840146890752), (Int.ofNat 12405728752439394304), (Int.ofNat 11428676555727962112), (Int.ofNat 10416110056348057600), (Int.ofNat 9370037274588217344), (Int.ofNat 8292347938630270976), (Int.ofNat 7184819839221891072), (Int.ofNat 6049125005722124288), (Int.ofNat 4886835674730201088), (Int.ofNat 3699430030594539520), (Int.ofNat 2488297704212398080), (Int.ofNat 1254745021781901312), (Int.ofNat 0)], [((Int.ofNat 10855342629340577792), (Int.ofNat 11267806307861659648)), ((Int.ofNat 10843182777726140416), (Int.ofNat 11263337659906392064)), ((Int.ofNat 10822948339008405504), (Int.ofNat 11249945299226984448)), ((Int.ofNat 10794686888590442496), (Int.ofNat 11227669764140695552)), ((Int.ofNat 10758464252097331200), (Int.ofNat 11196577921869283328)), ((Int.ofNat 10714363750686654464), (Int.ofNat 11156761949709008896)), ((Int.ofNat 10662485265785815040), (Int.ofNat 11108337959533805568)), ((Int.ofNat 10602944146861719552), (Int.ofNat 11051444312473600000)), ((Int.ofNat 10535869989234147328), (Int.ofNat 10986239678998380544)), ((Int.ofNat 10461405310336630784), (Int.ofNat 10912900905107980288)), ((Int.ofNat 10379704154019856384), (Int.ofNat 10831620747089149952)), ((Int.ofNat 10290930651804729344), (Int.ofNat 10742605536496189440)), ((Int.ofNat 10195257568381632512), (Int.ofNat 10646072833353973760)), ((Int.ofNat 10092864857494781952), (Int.ofNat 10542249119861178368)), ((Int.ofNat 9983938250290495488), (Int.ofNat 10431367579741192192)), ((Int.ofNat 9868667896329142272), (Int.ofNat 10313666000016375808)), ((Int.ofNat 9747247073199128576), (Int.ofNat 10189384823508828160)), ((Int.ofNat 9619870977735262208), (Int.ofNat 10058765372519088128)), ((Int.ofNat 9486735608219959296), (Int.ofNat 9922048255644925952)), ((Int.ofNat 9348036743875526656), (Int.ofNat 9779471963310260224)), ((Int.ofNat 9203969025237843968), (Int.ofNat 9631271651584770048)), ((Int.ofNat 9054725136116088832), (Int.ofNat 9477678108791275520)), ((Int.ofNat 8900495086031208448), (Int.ofNat 9318916895925075968)), ((Int.ofNat 8741465590213902336), (Int.ofNat 9155207649342521344)), ((Int.ofNat 8577819542514827264), (Int.ofNat 8986763531693064192)), ((Int.ofNat 8409735575942201344), (Int.ofNat 8813790817236811776)), ((Int.ofNat 8237387704619237376), (Int.ofNat 8636488595877658624)), ((Int.ofNat 8060945040517627904), (Int.ofNat 8455048581936578560)), ((Int.ofNat 7880571577920651264), (Int.ofNat 8269655013001789440)), ((Int.ofNat 7696426039005675520), (Int.ofNat 8080484625819893760)), ((Int.ofNat 7508661773566738432), (Int.ofNat 7887706696762523648)), ((Int.ofNat 7317426706434752512), (Int.ofNat 7691483135879413760)), ((Int.ofNat 7122863326421319680), (Int.ofNat 7491968624421240832)), ((Int.ofNat 6925108711014793216), (Int.ofNat 7289310786923528192)), ((Int.ofNat 6724294581459877888), (Int.ofNat 7083650390352199680)), ((Int.ofNat 6520547383456038912), (Int.ofNat 6875121563348238336)), ((Int.ofNat 6313988388961648640), (Int.ofNat 6663852030068523008)), ((Int.ofNat 6104733815144448000), (Int.ofNat 6449963353556123648)), ((Int.ofNat 5892894957156433920), (Int.ofNat 6233571184865181696)), ((Int.ofNat 5678578331277066240), (Int.ofNat 6014785514350051328)), ((Int.ofNat 5461885826143092736), (Int.ofNat 5793710922434347008)), ((Int.ofNat 5242914859414192128), (Int.ofNat 5570446827662082048)), ((Int.ofNat 5021758537911500800), (Int.ofNat 5345087730302844928)), ((Int.ofNat 4798505819568078848), (Int.ofNat 5117723449950732288)), ((Int.ofNat 4573241675765252096), (Int.ofNat 4888439356412395520)), ((Int.ofNat 4346047252628766720), (Int.ofNat 4657316592676241408)), ((Int.ofNat 4117000030513004544), (Int.ofNat 4424432289828569088)), ((Int.ofNat 3886173980750512128), (Int.ofNat 4189859773312663552)), ((Int.ofNat 3653639718878314496), (Int.ofNat 3953668760430182400)), ((Int.ofNat 3419464654089355264), (Int.ofNat 3715925548967395328)), ((Int.ofNat 3183713134204420096), (Int.ofNat 3476693197147602944)), ((Int.ofNat 2946446586147766272), (Int.ofNat 3236031694708408320)), ((Int.ofNat 2707723651406364672), (Int.ofNat 2993998125657489408)), ((Int.ofNat 2467600316640526336), (Int.ofNat 2750646822639763456)), ((Int.ofNat 2226130039194255360), (Int.ofNat 2506029513335373824)), ((Int.ofNat 1983363867505328128), (Int.ofNat 2260195459073048576)), ((Int.ofNat 1739350556431876096), (Int.ofNat 2013191586145370112)), ((Int.ofNat 1494136677713575936), (Int.ofNat 1765062609859510272)), ((Int.ofNat 1247766725299011584), (Int.ofNat 1515851151927410688)), ((Int.ofNat 1000283216109633536), (Int.ofNat 1265597851363180544)), ((Int.ofNat 751726785904771072), (Int.ofNat 1014341469139369984)), ((Int.ofNat 502136280818122752), (Int.ofNat 762118987189321728)), ((Int.ofNat 251548844280512512), (Int.ofNat 508965701688492032)), ((Int.ofNat 0), (Int.ofNat 254915311235497984))], [(Int.ofNat 263915836396273664), (Int.ofNat 192703499102846976)], [(0, 8, 79), (8, 8, 86), (16, 8, 86), (24, 8, 77), (32, 8, 65), (40, 8, 49), (48, 8, 38), (56, 6, 30)], [28, 26], [([(Int.negSucc 890957525642290841295565094672421355519), (Int.negSucc 853677830684035101885995312453160796159), (Int.negSucc 812632860021433310502016225281885339647), (Int.negSucc 768189414862583836814730974169592233983), (Int.negSucc 720753920361057900699770847567393325055), (Int.negSucc 670763747479198756103758859195130052607), (Int.negSucc 618677867653423696730969781719070146559), (Int.negSucc 564967238917526129689945977524733345791), (Int.negSucc 510105315123330820570292969702657359871), (Int.negSucc 454559037832623030840137470859074863103), (Int.negSucc 398780617939308376919792600798998822911), (Int.negSucc 343200347212500563257895440246844162047), (Int.negSucc 288220605451693092532275779271693172735), (Int.negSucc 234211153394928398550342122265659834367), (Int.negSucc 181505730588151536410766639878889275391), (Int.negSucc 130399915566547681476369182155289395199), (Int.negSucc 81150155735402703150152572184437981183), (Int.negSucc 33973837681383576167046079547141259263), (Int.ofNat 10949754745741650183346321386832396288), (Int.ofNat 53477758351745942083805615538684559360), (Int.ofNat 93501488948809028625571107604157956096), (Int.ofNat 130943796881003850791493675430809960448), (Int.ofNat 165756162751972545891428392240379068416), (Int.ofNat 197915658758427432068709710046253023232), (Int.ofNat 227421881426927600304520947832442585088), (Int.ofNat 254293941495824629894345339488478167040), (Int.ofNat 278567577386023670950892791092199030784), (Int.ofNat 300292440965144344548039847965404168192), (Int.ofNat 319529588646320079052225098697439969280), (Int.ofNat 336349197542330193467229140348498345984), (Int.ofNat 350285651156720221580799871630759165952), (Int.ofNat 361623991011138357137160459984425713664), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 79), ([(Int.negSucc 890957525642474966557156357518055702527), (Int.negSucc 853702664708478299498091082388378484735), (Int.negSucc 814290497043749054217827697530945667071), (Int.negSucc 772924184432934570667493065966233845759), (Int.negSucc 729829946523485419504508266020012556287), (Int.negSucc 685252212890256392729950154410090823679), (Int.negSucc 639448373155845000495026644066659991551), (Int.negSucc 592683349565313526082340241570378285055), (Int.negSucc 510105315123330820570292969702657359871), (Int.negSucc 454559037832623030840137470859074863103), (Int.negSucc 398780617939308376919792600798998822911), (Int.negSucc 343200347212500563257895440246844162047), (Int.negSucc 288220605451693092532275779271693172735), (Int.negSucc 234211153394928398550342122265659834367), (Int.negSucc 181505730588151536410766639878889275391), (Int.negSucc 130399915566547681476369182155289395199), (Int.negSucc 81150155735402703150152572184437981183), (Int.negSucc 33973837681383576167046079547141259263), (Int.ofNat 10949754745741650183346321386832396288), (Int.ofNat 53477758351745942083805615538684559360), (Int.ofNat 93501488948809028625571107604157956096), (Int.ofNat 130943796881003850791493675430809960448), (Int.ofNat 165756162751972545891428392240379068416), (Int.ofNat 197915658758427432068709710046253023232), (Int.ofNat 227421881426927600304520947832442585088), (Int.ofNat 254293941495824629894345339488478167040), (Int.ofNat 278567577386023670950892791092199030784), (Int.ofNat 300292440965144344548039847965404168192), (Int.ofNat 319529588646320079052225098697439969280), (Int.ofNat 336349197542330193467229140348498345984), (Int.ofNat 350285651156720221580799871630759165952), (Int.ofNat 361623991011138357137160459984425713664), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 79), ([(Int.negSucc 780326151343769784575839679910449774591), (Int.negSucc 747697275763522854147259447514134216703), (Int.negSucc 713178969082453636078840217637966839807), (Int.negSucc 676949166217717324530309165342145904639), (Int.negSucc 639205996823952792325701021075328991231), (Int.negSucc 600163539332433734241233665523208683519), (Int.negSucc 560047222955907983421553058383845654527), (Int.negSucc 519089074193894393265176170218267869183), (Int.negSucc 510105315123330820570292969702657359871), (Int.negSucc 454559037832623030840137470859074863103), (Int.negSucc 398780617939308376919792600798998822911), (Int.negSucc 351452898407554170229710280687601319935), (Int.negSucc 309683180242565531752653077045556805631), (Int.negSucc 268361349825100786850885597976493817855), (Int.negSucc 227654785098401847657642019887211610111), (Int.negSucc 187712131285857754314495721611938758655), (Int.negSucc 81150155735402703150152572184437981183), (Int.negSucc 33973837681383576167046079547141259263), (Int.ofNat 10949754745741650183346321386832396288), (Int.ofNat 53477758351745942083805615538684559360), (Int.ofNat 93501488948809028625571107604157956096), (Int.ofNat 130943796881003850791493675430809960448), (Int.ofNat 165756162751972545891428392240379068416), (Int.ofNat 197915658758427432068709710046253023232), (Int.ofNat 227421881426927600304520947832442585088), (Int.ofNat 254293941495824629894345339488478167040), (Int.ofNat 278567577386023670950892791092199030784), (Int.ofNat 300292440965144344548039847965404168192), (Int.ofNat 319529588646320079052225098697439969280), (Int.ofNat 336349197542330193467229140348498345984), (Int.ofNat 350285651156720221580799871630759165952), (Int.ofNat 361623991011138357137160459984425713664), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 86), ([(Int.negSucc 868693750414062493667801507930973405183), (Int.negSucc 832369836047246070913447069411503505407), (Int.negSucc 793942523010148253503012956396759023615), (Int.negSucc 753609896360211984245902078119279329279), (Int.negSucc 711592522834128189714170708418535358463), (Int.negSucc 668128724055522652080776163999392727039), (Int.negSucc 623469457842402079473764943536173613055), (Int.negSucc 577873026405598930499374891238443450367), (Int.negSucc 531599827822623365061685589360997564415), (Int.negSucc 484907350865777483360960215661483655167), (Int.negSucc 438045585518289420091259607424794886143), (Int.negSucc 391252985544309624747117227315531087871), (Int.negSucc 344753078980884570615975762511490187263), (Int.negSucc 298751780962733851767166396806790643711), (Int.negSucc 253435424054774100388571009741408436223), (Int.negSucc 208969486725674598465877921313494925311), (Int.negSucc 81150155735402703150152572184437981183), (Int.negSucc 33973837681383576167046079547141259263), (Int.ofNat 10949754745741650183346321386832396288), (Int.ofNat 53477758351745942083805615538684559360), (Int.ofNat 93501488948809028625571107604157956096), (Int.ofNat 130943796881003850791493675430809960448), (Int.ofNat 165756162751972545891428392240379068416), (Int.ofNat 197915658758427432068709710046253023232), (Int.ofNat 227421881426927600304520947832442585088), (Int.ofNat 254293941495824629894345339488478167040), (Int.ofNat 278567577386023670950892791092199030784), (Int.ofNat 300292440965144344548039847965404168192), (Int.ofNat 319529588646320079052225098697439969280), (Int.ofNat 336349197542330193467229140348498345984), (Int.ofNat 350285651156720221580799871630759165952), (Int.ofNat 361623991011138357137160459984425713664), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 86), ([(Int.negSucc 691197056459149413229282762987715690495), (Int.negSucc 662295061161669159430834314184860106751), (Int.negSucc 631719446169370558201182026748294856703), (Int.negSucc 599627822618016751310168466078899896319), (Int.negSucc 566195689731679399305473558467697442815), (Int.negSucc 531612673836854104080951351277529333759), (Int.negSucc 496078455551732221711783289083410776063), (Int.negSucc 459798559237136177911359616041187540991), (Int.negSucc 422980176880572333269092885442177531903), (Int.negSucc 385828185610950225680084534019533832191), (Int.negSucc 348541495965463425879673150109160308735), (Int.negSucc 311309839411391207205696496845421805567), (Int.negSucc 274311071402590548329610158594133590015), (Int.negSucc 237709033263959587487087115484715286527), (Int.negSucc 201651984978180910622143974426600800255), (Int.negSucc 166271593465152418410072457692397436927), (Int.negSucc 131682438520295124219408959289881001983), (Int.negSucc 97981981872763010522533746046817796095), (Int.negSucc 65250933911505428337320595192419450879), (Int.negSucc 33553947089640286905972726266068991999), (Int.negSucc 2940564169329553210198734169996001279), (Int.ofNat 26553647682270301584548036589008191488), (Int.ofNat 54905840280005439370435057412619632640), (Int.ofNat 82104561187985609354164240132375314432), (Int.ofNat 227421881426927600304520947832442585088), (Int.ofNat 254293941495824629894345339488478167040), (Int.ofNat 278567577386023670950892791092199030784), (Int.ofNat 300292440965144344548039847965404168192), (Int.ofNat 319529588646320079052225098697439969280), (Int.ofNat 336349197542330193467229140348498345984), (Int.ofNat 350285651156720221580799871630759165952), (Int.ofNat 361623991011138357137160459984425713664), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 86), ([(Int.negSucc 805685582635404922857575438463281397759), (Int.negSucc 771996317464246981507673021027052421119), (Int.negSucc 736356217511127694272029717352929034239), (Int.negSucc 698949000311532051676888926203884339199), (Int.negSucc 659979234437153029465102734762925096959), (Int.negSucc 619667955547673952648116876959390105599), (Int.negSucc 578247918967651109677344864597799075839), (Int.negSucc 535958691710351681188185110281212395519), (Int.negSucc 493041784638143344999966007506491146239), (Int.negSucc 449736010326154458353424911547519467519), (Int.negSucc 406273226463235863369787403025944412159), (Int.negSucc 362874591265167962532504938051880878079), (Int.negSucc 319747419814714151810102415009471528959), (Int.negSucc 277082691792815990321560500001497415679), (Int.negSucc 235053224675203272346923453646226063359), (Int.negSucc 193812494432412077387974901638029639679), (Int.negSucc 153494059632681882029943025380139991039), (Int.negSucc 114211525375027920915001194883852533759), (Int.negSucc 76058970759090039237202609001254092799), (Int.negSucc 39111757143647677147620302148075519999), (Int.negSucc 3427633456918660091370918386650316799), (Int.ofNat 30951941858059145911882431350471393280), (Int.ofNat 64000336087509246898217598895679078400), (Int.ofNat 95704199836499176653806410512906321920), (Int.ofNat 227421881426927600304520947832442585088), (Int.ofNat 254293941495824629894345339488478167040), (Int.ofNat 278567577386023670950892791092199030784), (Int.ofNat 300292440965144344548039847965404168192), (Int.ofNat 319529588646320079052225098697439969280), (Int.ofNat 336349197542330193467229140348498345984), (Int.ofNat 350285651156720221580799871630759165952), (Int.ofNat 361623991011138357137160459984425713664), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 86), ([(Int.negSucc 578596775122637778316759983566180319231), (Int.negSucc 554403093859876146400152255391684624383), (Int.negSucc 528808435915928575788618518026065543167), (Int.negSucc 501944736596398266350641339512064573439), (Int.negSucc 473958905214823924292182322060745244671), (Int.negSucc 445009676794688960639182364221552721919), (Int.negSucc 415264202744785350735496609719321100287), (Int.negSucc 384894526234669076306970501111783358463), (Int.negSucc 354074086393865011399800312913951981567), (Int.negSucc 322974384598103406249208115584108068863), (Int.negSucc 291761927626142386866079301192554381311), (Int.negSucc 260595538514164199835922984930751021055), (Int.negSucc 229624098961067837609859319453106307071), (Int.negSucc 198984759525195537288446284719640805375), (Int.negSucc 168801627719821919154297505793706033151), (Int.negSucc 139184921108131525574827895394639282175), (Int.negSucc 110230553727236185683692093963583356927), (Int.negSucc 82020110186994120145989637442142994431), (Int.negSucc 54621152654125505430276689422670888959), (Int.negSucc 28087801296718760842657640652734463999), (Int.negSucc 2461528054142997528376559558994165759), (Int.ofNat 22227894018255738978800988695555997696), (Int.ofNat 45961338846192441983267059459298426880), (Int.ofNat 68729219666512558772979748541976018944), (Int.ofNat 90530365315912923175291075871975145472), (Int.ofNat 111370912912858665468413429852160393216), (Int.ofNat 131263242275291474581308235393936654336), (Int.ofNat 150224970862490794573292090263242539008), (Int.ofNat 168278022192906063494938030177150566400), (Int.ofNat 185447775702284619701188976142056423424), (Int.ofNat 201762301859137253029899028662455369728), (Int.ofNat 217251683055123060976193617506651340800), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 77), ([(Int.negSucc 710593027690300426952585887708675571711), (Int.negSucc 680880001350262601178476414315626758143), (Int.negSucc 649446391169437871003464691065383026687), (Int.negSucc 616454231075941289215847146022020055039), (Int.negSucc 582083945051363914787840879923405258751), (Int.negSucc 546530480606281934477669699647407390719), (Int.negSucc 509999121680674124170199384212906180607), (Int.negSucc 472701159940869437104736423853554663423), (Int.negSucc 434849601475854331651914516986842841087), (Int.negSucc 396655072557798022002271602594570829823), (Int.negSucc 358322065436114821410904119305664724991), (Int.negSucc 320045635712564327568096136806474448895), (Int.negSucc 282008629717677654902643618929707057151), (Int.negSucc 244379486396661797480829472211799638015), (Int.negSucc 207310626117912749357320175909634834431), (Int.negSucc 170937410562130079753884818493528866815), (Int.negSucc 135377634796551846430207130620655566847), (Int.negSucc 100731495464893868681140282436628774911), (Int.negSucc 67081967804266362256787220811072143359), (Int.negSucc 34495518507458803085305990216679423999), (Int.negSucc 3023080576913589754536853923598172159), (Int.ofNat 27298780754980187591919702548347355136), (Int.ofNat 56446576150538039050703215425308590080), (Int.ofNat 84408531802250754924638413651238191104), (Int.ofNat 111183209367366873751337017711685271552), (Int.ofNat 136778146035478416035328652149528723456), (Int.ofNat 161208545853154038936240978858791141376), (Int.ofNat 184496045380201628132358519880446640128), (Int.ofNat 206667569584098419090054144885941862400), (Int.ofNat 227754287753828005041093850326613622784), (Int.ofNat 247790674120954396251990362727433371648), (Int.ofNat 266813673823591562782976775597903052800), (Int.ofNat 370798819860997891482507351270421954560), (Int.ofNat 377899758697926269955683429198166228992), (Int.ofNat 383017346111846257397952740954925432832), (Int.ofNat 386242071856565038861970179094965387264), (Int.ofNat 387663576558367537782173822433988968448), (Int.ofNat 387369999601080676448054661269147353088), (Int.ofNat 385447457688707153461810831088053911552), (Int.ofNat 381979637438430059890235108060827746304), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 77), ([(Int.negSucc 449011276992897509437916833510997360639), (Int.negSucc 430236136539255686101052534023708999679), (Int.negSucc 410373789319687389769497853270803087359), (Int.negSucc 389526621732797736274594837748829388799), (Int.negSucc 367808640529592523921730326328969789439), (Int.negSucc 345343029624435390422997549153936998399), (Int.negSucc 322259504340224460618756463471110389759), (Int.negSucc 298691576176818791602783699227409121279), (Int.negSucc 274773839947699661144157553262183055359), (Int.negSucc 250639386701821423314738337497250529279), (Int.negSucc 226417431506693421512863378135308042239), (Int.negSucc 202231226577603174973525527232637829119), (Int.negSucc 178196309305386191576465284466674237439), (Int.negSucc 154419113306663448842221873991799275519), (Int.negSucc 130995950340186175158173876807050199039), (Int.negSucc 108012353079001238438258969859871211519), (Int.negSucc 85542754161064490249765191250671042559), (Int.negSucc 63650466089021045562782949495684464639), (Int.negSucc 42387919460585527840501662135563059199), (Int.negSucc 21797113413722888119143539964641279999), (Int.negSucc 1910231619784474116936713796530995199), (Int.ofNat 17249620991897754820216506200012881920), (Int.ofNat 35667601920625878928978143040084377600), (Int.ofNat 53336271503838105001954467564622970880), (Int.ofNat 70254720877964962915260652120902205440), (Int.ofNat 86427712660977319790440217584148152320), (Int.ofNat 101864854023364086714052486953141534720), (Int.ofNat 116579816727963480118370862840844124160), (Int.ofNat 130589614189710405300833473190166528000), (Int.ofNat 143913941735893639831483318360583700480), (Int.ofNat 156574583029080516829581150830261698560), (Int.ofNat 168594883054370527867549729702281216000), (Int.ofNat 179999286104536416739525447437936230400), (Int.ofNat 190812935743923164441754669671881113600), (Int.ofNat 201061332743065033954556306877201776640), (Int.ofNat 210770046351385903203407037457697341440), (Int.ofNat 219964473947807326832742268864498237440), (Int.ofNat 228669644023726188653933536379456716800), (Int.ofNat 236910057529802560700200995300814356480), (Int.ofNat 244709562834834578220073805914948239360), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 65), ([(Int.negSucc 592397991714516266889652811248017866751), (Int.negSucc 567627220758865364133977880149176090623), (Int.negSucc 541422055751851995161871147155375259647), (Int.negSucc 513917579040001527952480777340285091839), (Int.negSucc 485264204151432990425577979541394030591), (Int.negSucc 455624452401800791503365391042866053119), (Int.negSucc 425169462247346119690875260679611219967), (Int.negSucc 394075380587801627862361785506677653503), (Int.negSucc 362519783580575852737423528753048322047), (Int.negSucc 330678263408216549935452946202470907903), (Int.negSucc 298721298520629113463176303050208837631), (Int.negSucc 266811500345525739825331615580569993215), (Int.negSucc 235101301843515506727272319392774356991), (Int.negSucc 203731125012815125300643836473152372735), (Int.negSucc 172828037691998331816907250786078031871), (Int.negSucc 142504886453824456726062749268140097535), (Int.negSucc 112859873164265248491766051035842347007), (Int.negSucc 83976528463505451032746326046070013951), (Int.negSucc 55924026072522735810838835529053634559), (Int.negSucc 28757777082884345236967698154389503999), (Int.negSucc 2520242660381533993047806335894159359), (Int.ofNat 22758093965640936846450217131763040256), (Int.ofNat 47057650508376475435331325481640263680), (Int.ofNat 70368611532475315083047572523171446784), (Int.ofNat 92689777938981851819951492151893819392), (Int.ofNat 114027433234493381588545223832398462976), (Int.ofNat 134394252531630249378329417853536567296), (Int.ofNat 153808273517336083293210678969801637888), (Int.ofNat 172291942649764768589529969422919270400), (Int.ofNat 189871244738051102338164686979348824064), (Int.ofNat 206574919813054663482680122187928567808), (Int.ofNat 222433767819004386991544239567719628800), (Int.ofNat 237480039059376913932502253569803550720), (Int.ofNat 251746906413753945922606751717764628480), (Int.ofNat 265268014037696210802706340744687255552), (Int.ofNat 278077096433619318134678850956471304192), (Int.ofNat 290207661348519518854094578569017556992), (Int.ofNat 301692729841775222625079368712705802240), (Int.ofNat 312564626967811182152874871998187044864), (Int.ofNat 322854816804492653205959469340188213248), (Int.ofNat 377047486501265222140018483753434218496), (Int.ofNat 370728988965694724509420340866824798208), (Int.ofNat 363099012175275933025134582288030367744), (Int.ofNat 354229213429433524640677142905315393536), (Int.ofNat 344187996379497483487436566836325384192), (Int.ofNat 333040508174632340302229783648155992064), (Int.ofNat 320848669592988243623636654333311844352), (Int.ofNat 307671231454319065016957753394072649728), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 65), ([(Int.negSucc 307283943254321087255690735507428343807), (Int.negSucc 294435047270267569863365868127147524095), (Int.negSucc 280842113888302665948626008413717921791), (Int.negSucc 266575211941685292471961821864379023359), (Int.negSucc 251712362731442214927208452130936455167), (Int.negSucc 236337868013210096202573616150720020479), (Int.negSucc 220540499356798025590578529759314051071), (Int.negSucc 204411626271723107600208842363152367615), (Int.negSucc 188043359640600794015626757506326331391), (Int.negSucc 171526781234491357592326447529214345215), (Int.negSucc 154950320270001695294539993009858019327), (Int.negSucc 138398325244973607454211815902768267263), (Int.negSucc 121949864964286602934970333512511520767), (Int.negSucc 105677778002573251505022374330807353343), (Int.negSucc 89647975971695596581975741214425612287), (Int.negSucc 73918993742374357062534148032030572543), (Int.negSucc 58541769800277582457723447390588895231), (Int.negSucc 43559632490297595597484412999049412607), (Int.negSucc 29008463051143653530843670311589642239), (Int.negSucc 14917003880587107909738120521711615999), (Int.negSucc 1307280094583787355125434247744061439), (Int.ofNat 11804896290203196130191951507618791424), (Int.ofNat 24409367706746224347406178968110366720), (Int.ofNat 36501042771007507255673421175493492736), (Int.ofNat 48079299495977325731801034312665530368), (Int.ofNat 59147397211889216631433982874488930304), (Int.ofNat 69711910651678887133875867749223235584), (Int.ofNat 79782196179899808103238231499579850752), (Int.ofNat 89369897043609006916508061502380441600), (Int.ofNat 98488491874954681803192927087394553856), (Int.ofNat 107152888472638551230664526155252498432), (Int.ofNat 115379063137132682432069713364464435200), (Int.ofNat 123183744487645876771135081210057850880), (Int.ofNat 130584139694677588597142870432856145920), (Int.ofNat 137597700385229862847364295426475819008), (Int.ofNat 144241925050301950681970327467031789568), (Int.ofNat 150534194560137480604125967716364320768), (Int.ofNat 156491637334275596979360501012061224960), (Int.ofNat 162131020766138415541520218195866157056), (Int.ofNat 167468665650280479809534669702867976192), (Int.ofNat 172520380554719459599348441698451587072), (Int.ofNat 177301413324351470373696549780625293312), (Int.ofNat 181826417152471236283631603981330939904), (Int.ofNat 186109428918214040910235635128645713920), (Int.ofNat 190163857748141935787742421855594610688), (Int.ofNat 194002481998564879924531766545361141760), (Int.ofNat 197637453092903694870806465665931673600), (Int.ofNat 201080304853387942709219162701254623232), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 49), ([(Int.negSucc 458114934416146585899873673834018111487), (Int.negSucc 438959129922376335942861988251624800255), (Int.negSucc 418694075657409191426220277911741530111), (Int.negSucc 397424233893543115199694094631656488959), (Int.negSucc 375265922856925566347242289786360168447), (Int.negSucc 352344824003104296644434562829810401279), (Int.negSucc 328793282619797288550506942842055688191), (Int.negSucc 304747517138780590297736905263704702975), (Int.negSucc 280344851269524653310616176977837555711), (Int.negSucc 255721074468302007941674660043031576575), (Int.negSucc 231008021624815340122703197773609566207), (Int.negSucc 206331443880330484476053580310017736703), (Int.negSucc 181809221134389604680607602047396610047), (Int.negSucc 157549944934235207245747471826848579583), (Int.negSucc 133651879749613606910820287046135840767), (Int.negSucc 110202292419713618559585286050791030783), (Int.negSucc 87277124696564122970918448610727165951), (Int.negSucc 64940972737284460702857045903868428287), (Int.negSucc 43247330164561115041342611432029552639), (Int.negSucc 22239047644558206810002101660286975999), (Int.negSucc 1948961369250991664709203421655203839), (Int.ofNat 17599355281964610039951428488437694464), (Int.ofNat 36390758878216801562034327869372497920), (Int.ofNat 54417658918551131221334691372173623296), (Int.ofNat 71679128112282809342150698183214235648), (Int.ofNat 88180025638971834959415642730889478144), (Int.ofNat 103930153453499893282212031078254772224), (Int.ofNat 118943460512289479025095425537628700672), (Int.ofNat 133237305175512072061078165371066777600), (Int.ofNat 146831782091189943778899249785645039616), (Int.ofNat 159749116583406736591055342233454641152), (Int.ofNat 172013126954431880292397939988575027200), (Int.ofNat 183648753102557977775891933623411015680), (Int.ofNat 194681648375309018585890906602335109120), (Int.ofNat 205137830568716993873730360971454578688), (Int.ofNat 215043387346105947986492742912178126848), (Int.ofNat 224424231015640858418866040129137410048), (Int.ofNat 233305897518805439587850427170354626560), (Int.ofNat 241713384560512456276557585519860514816), (Int.ofNat 249671024032782657493906215265225408512), (Int.ofNat 257202384173591413466993306147531784192), (Int.ofNat 264330197265630079180850442698942840832), (Int.ofNat 271076309053958115291169517625875103744), (Int.ofNat 277461646450331355584543369884461957120), (Int.ofNat 283506200480217954472204564470240903168), (Int.ofNat 289229021783885301534196014995849871360), (Int.ofNat 294648226337340920265985231326648729600), (Int.ofNat 299781009364514523841817432383083773952), (Int.ofNat 293563851587356916593626235351917920256), (Int.ofNat 278579187488386151482636030672076013568), (Int.ofNat 262767000569721497101521520362398941184), (Int.ofNat 246174268578590447710847024906457055232), (Int.ofNat 228845303344109586052972996362464395264), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 49), ([(Int.negSucc 156826707485051328022739758419760119807), (Int.negSucc 150269091650470372661069656844293636095), (Int.negSucc 143331745804212190140684470456829345791), (Int.negSucc 136050430566571282234790116989452943359), (Int.negSucc 128464965212268426675973058656278151167), (Int.negSucc 120618374334882094781673159749250580479), (Int.negSucc 112555963760886651446360828640149635071), (Int.negSucc 104324365212038648498952807972775919615), (Int.negSucc 95970588780343341478800980096048955391), (Int.negSucc 87541119336165296509704919391945097215), (Int.negSucc 79081087981178981113363610832971235327), (Int.negSucc 70633543164508505154246361047592075263), (Int.negSucc 62238838769284587546095239226896416767), (Int.negSucc 53934148992494396983425492631204921343), (Int.negSucc 45753112757681692583941820832743948287), (Int.negSucc 37725604164192419881137313966450540543), (Int.negSucc 29877620388797325564454136221355999231), (Int.negSucc 22231274665264097484008957699694788607), (Int.negSucc 14804879491368126075864376634758922239), (Int.negSucc 7613103956421299328840479713263615999), (Int.negSucc 667188889933769330001231891335741439), (Int.ofNat 6024795821703028618185442547334119424), (Int.ofNat 12457666120460778775595185689298206720), (Int.ofNat 18628823546469654116763630749389684736), (Int.ofNat 24537950659860198166193884176861626368), (Int.ofNat 30186710905925772768297639541739618304), (Int.ofNat 35578459792630707533862657590070083584), (Int.ofNat 40717972472986288366576854469288394752), (Int.ofNat 45611191242841268307363604905695641600), (Int.ofNat 50264995112790270633647619200155385856), (Int.ofNat 54686992488796458386331168772490002432), (Int.ofNat 58885337101817236357943915441238835200), (Int.ofNat 62868566639320108141064342119257210880), (Int.ofNat 66645463024193670305217112044386385920), (Int.ofNat 70224932941160862528669709082461995008), (Int.ofNat 73615906992648568290634941952130285568), (Int.ofNat 76827255751667096777050346992349216768), (Int.ofNat 79867720949438386338593409139170344960), (Int.ofNat 82745860062398231641071195871097389056), (Int.ofNat 85470002638932474099025648029576200192), (Int.ofNat 88048216805367560738357939461079171072), (Int.ofNat 90488284515052487141607082459830157312), (Int.ofNat 92797684232479137574687199934392827904), (Int.ofNat 94983579877489331440816969838671953920), (Int.ofNat 97052814987518529310233438398277746688), (Int.ofNat 99011911177480736361175582003439861760), (Int.ofNat 100867070098220972414398858268350873600), (Int.ofNat 102624178199079296436368247266037727232), (Int.ofNat 104288813700934605141826065545484566528), (Int.ofNat 105866255272412615812864346912066633728), (Int.ofNat 107361491981470467839671712011207573504), (Int.ofNat 108779234163516848840433914586947649536), (Int.ofNat 110123924907055583790961875822598684672), (Int.ofNat 111399751910349086885134542052196876288), (Int.ofNat 112610659508384921687387506239824986112), (Int.ofNat 113760360707562236455923516366739472384), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 38), ([(Int.negSucc 312620827848727564975563976680564326399), (Int.negSucc 299548773198112441655543048780434636799), (Int.negSucc 285719758763585147106058501654944153599), (Int.negSucc 271205070328671531220195277996556287999), (Int.negSucc 256084084262532006399154546314471014399), (Int.negSucc 240442566467403848379501317072093183999), (Int.negSucc 224370830291095732007026509173332377599), (Int.negSucc 207961832141947316698081924106472652799), (Int.negSucc 191309282677509253931185098943207833599), (Int.negSucc 174505845570244326506229889208470732799), (Int.negSucc 157641485868794150453117160639587942399), (Int.negSucc 140802017029416269494615956008416051199), (Int.negSucc 124067881118092580565870229601019494399), (Int.negSucc 107513181764384063273668832002257715199), (Int.negSucc 91204975328108718842453944414135910399), (Int.negSucc 75202813309253594052572904407905075199), (Int.negSucc 59558518889304375758343202705873305599), (Int.negSucc 44316172936613962097808009316427366399), (Int.negSucc 29512279872567761756132239780872191999), (Int.negSucc 15176081290756627027648936987852799999), (Int.negSucc 1329984837706613538246121123479551999), (Int.ofNat 12009922847993783452844765310300979200), (Int.ofNat 24833307783450850587761159046168576000), (Int.ofNat 37134990157848790099031502082591948800), (Int.ofNat 48914337181553915806370216221763174400), (Int.ofNat 60174664792604022822918715545432883200), (Int.ofNat 70922661913405785484015055842521907200), (Int.ofNat 81167847409153991086493902518720921600), (Int.ofNat 90922066745951639381500948151009280000), (Int.ofNat 100199032651824193020074410256420044800), (Int.ofNat 109013911843008680363695150565267865600), (Int.ofNat 117382958095171485638380023353180160000), (Int.ofNat 125323190568931402637791959139221504000), (Int.ofNat 132852115287640980801023967479463936000), (Int.ofNat 139987486976857653810068031386576486400), (Int.ofNat 146747108040066467673722008428242534400), (Int.ofNat 153148661217168339909768417131259494400), (Int.ofNat 159209572412814708348833264270573568000), (Int.ofNat 164946900235265324350574122442214604800), (Int.ofNat 170377248937416563916213794167691673600), (Int.ofNat 175516701649315663444280379449121177600), (Int.ofNat 180380771039290975557618248187484569600), (Int.ofNat 184984364796204826356563697596576563200), (Int.ofNat 189341763590661774597936766921998336000), (Int.ofNat 193466609437933303115541237413078630400), (Int.ofNat 197371902627868137096173376145195008000), (Int.ofNat 201070005628902232575586618709114880000), (Int.ofNat 204572652581828886766638931834935705600), (Int.ofNat 207890963199974032834003548842124902400), (Int.ofNat 211035460064485834845199134183810662400), (Int.ofNat 214016088461980114566688154429109043200), (Int.ofNat 216842238049222123290776717574851788800), (Int.ofNat 219522765748789307384617725211548057600), (Int.ofNat 210821871524718075208762651748956372992), (Int.ofNat 192143316453044995280778220128541081600), (Int.ofNat 172846679565447796896232107462994427904), (Int.ofNat 152966820194065567745201302845538697216), (Int.ofNat 132536532789837232591856369248713572352), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 38), ([(Int.negSucc 39704454094217674641379627338534223871), (Int.negSucc 38044235875988151942803709811243352063), (Int.negSucc 36287879869376683270352985085892886527), (Int.negSucc 34444439735775727142672328277874442239), (Int.negSucc 32523996682592936764879708039636058111), (Int.negSucc 30537443420821569573923775437938360319), (Int.negSucc 28496250210446669749246007416662786047), (Int.negSucc 26412222993743686941772251464145567743), (Int.negSucc 24297263506519741459874696958132092927), (Int.negSucc 22163140512087303551431563491508486143), (Int.negSucc 20021280034644618722753102237298327551), (Int.negSucc 17882580824790263476032469774343602175), (Int.negSucc 15757259438913013479974700138482368511), (Int.negSucc 13654727419354323135627362345624272895), (Int.negSucc 11583501268928289923400037323025416191), (Int.negSucc 9551144334625414518610885389840285695), (Int.negSucc 7564238427211390407169135939040575487), (Int.negSucc 5628382043836886626063785143222403071), (Int.negSucc 3748211433894199819852841794834268159), (Int.negSucc 1927440430266312325322777762463743999), (Int.negSucc 168914919386880878614044054871080959), (Int.ofNat 1525322012850673998694934647318511616), (Int.ofNat 3153957897433211527871459595103764480), (Int.ofNat 4716334871728328690827628167324237824), (Int.ofNat 6212372568195785503435074625351974912), (Int.ofNat 7642492128032433422298158199038017536), (Int.ofNat 9007543078809621901010426130182701056), (Int.ofNat 10308734365397583189884913459992199168), (Int.ofNat 11547570422956148497361153728865894400), (Int.ofNat 12725792838519489865603528633985531904), (Int.ofNat 13845327863107851240396774309560844288), (Int.ofNat 14908239809883745064687869987966156800), (Int.ofNat 15916690199837826490850217505503313920), (Int.ofNat 16872902388033661322420357317294817280), (Int.ofNat 17779131315994824787839970630195740672), (Int.ofNat 18637637980587081622736504532303347712), (Int.ofNat 19450668180785142809120482292517568512), (Int.ofNat 20220435096165188155006378299768176640), (Int.ofNat 20949105257771298564499557228377800704), (Int.ofNat 21638787491177987418979736652116656128), (Int.ofNat 22291524436675878047283892661463810048), (Int.ofNat 22909286282981315146674048776911454208), (Int.ofNat 23493966383304826068556251631699623936), (Int.ofNat 24047378456311143261806245396642529280), (Int.ofNat 24571255108150747852378231606232481792), (Int.ofNat 25067247442542679314177837613543587840), (Int.ofNat 25536925556603896674037930448545382400), (Int.ofNat 25981779746606943861442830734865727488), (Int.ofNat 26403222273373751813155056758242148352), (Int.ofNat 26802589558866430246108380491679793152), (Int.ofNat 27181144705670334750817279460650254336), (Int.ofNat 27540080248520152863817478334289281024), (Int.ofNat 27880521062166911800462973348974952448), (Int.ofNat 28203527363177590806376725423631368192), (Int.ofNat 28510097754851062696190095549853073408), (Int.ofNat 28801172274088507524257854274987360256), (Int.ofNat 29077635407177610018347896344636555264), (Int.ofNat 29340319049099251958312641900377538560), (Int.ofNat 29590005386003231090893042299137163264), (Int.ofNat 29827429686464047953869498525033693184), (Int.ofNat 30053282990211150259942362742177923072), (Int.ofNat 30268214687324493401533067620585046016), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 30), ([(Int.negSucc 159185217177976199655843933148604792831), (Int.negSucc 152528981658289561397856808945355587583), (Int.negSucc 145487305384619124359997270360292589567), (Int.negSucc 138096486779595115738645188457204285439), (Int.negSucc 130396943958192631201744123747759030271), (Int.negSucc 122432348558888401186614979459987537919), (Int.negSucc 114248687760412406533616995845367922687), (Int.negSucc 105893294576855421458492962779288305663), (Int.negSucc 97413886082849817189141942970475347967), (Int.negSucc 88857646232603003618109826884974936063), (Int.negSucc 80270384852366776752970016771027238911), (Int.negSucc 71695797794925967156167504774725369855), (Int.negSucc 63174845823617077759934369785731612671), (Int.negSucc 54745262196478337666632511212461490175), (Int.negSucc 46441191731288676856036473725886922751), (Int.negSucc 38292957802610008328000446542932606975), (Int.negSucc 30326948557567463925834871381665251327), (Int.negSucc 22565609789841640317834658844384428031), (Int.negSucc 15027529398025795906644247592262696959), (Int.negSucc 7727597079196167532507156042481663999), (Int.negSucc 677222713184637315057777767098613759), (Int.ofNat 6115402450964401770920125310221418496), (Int.ofNat 12645016392410658014230833848521850880), (Int.ofNat 18908981573164971637966914542993670144), (Int.ofNat 24906975779394184191521274754416771072), (Int.ofNat 30640687472869468979638624712461910016), (Int.ofNat 36113522624886213636825288860957147136), (Int.ofNat 41330328201763800142856103231548817408), (Int.ofNat 46297135865266916789515725471901286400), (Int.ofNat 51020928079116413446542593808477978624), (Int.ofNat 55509427671745321929516670104662704128), (Int.ofNat 59770910997698603849735886152191180800), (Int.ofNat 63814044142335742963942165950517739520), (Int.ofNat 67647741099482661667250086715515207680), (Int.ofNat 71281042501087155336941900597016133632), (Int.ofNat 74723013256498220643811972607348047872), (Int.ofNat 77982657342868625137830399941302812672), (Int.ofNat 81068847957916993334127018202984611840), (Int.ofNat 83990271273576490598132933324307431424), (Int.ofNat 86755382105930793333883282466084487168), (Int.ofNat 89372369917489769248112502864177266688), (Int.ofNat 91849133694043493799549435472037019648), (Int.ofNat 94193264368369866789871995061499068416), (Int.ofNat 96412033598174093413355065519563079680), (Int.ofNat 98512387840538639942278345264151396352), (Int.ofNat 100500946788646416554725437049185239040), (Int.ofNat 102384005359686324640068610958976614400), (Int.ofNat 104167538529041264200844776073569763328), (Int.ofNat 105857208408199219742862946046639603712), (Int.ofNat 107458373051442338779215675546258112512), (Int.ofNat 108976096557092959789309865936673570816), (Int.ofNat 110415160099078900660809632804549689344), (Int.ofNat 111780073585309117304461908153716441088), (Int.ofNat 113075087692648975774021864323916234752), (Int.ofNat 114304206074759813347532677603129294848), (Int.ofNat 115471197577774473629518579610299662336), (Int.ofNat 116579608331340323820548460950568566784), (Int.ofNat 117632773613229643382477573091345039360), (Int.ofNat 111586660850432853717829487559503249408), (Int.ofNat 90146207022021754944293415969995358208), (Int.ofNat 68242438992972967113211549917191864320), (Int.ofNat 45900990928805137072469576904899297280), (Int.ofNat 23145960294571850283680227051482120192), (Int.ofNat 0)], 30), ([(Int.negSucc 1458603831750746733372852710195725336575), (Int.negSucc 1397613176926338832509754345639968243711), (Int.negSucc 1333090753445014158805899893345693466623), (Int.negSucc 1265369161401640582475434570469521489919), (Int.negSucc 1194818749365136431831448896153107562495), (Int.negSucc 1121839677729477067877380145405294018559), (Int.negSucc 1046853324033959756636672539530083958783), (Int.negSucc 970293397620099077432290411339843633151), (Int.negSucc 892597126951269847080554675984949837823), (Int.negSucc 814196855542932631128302778562067300351), (Int.negSucc 735512335865117354874941784659398230015), (Int.negSucc 656943950185935710383687569043470942207), (Int.negSucc 578867019326084637779629937758039965695), (Int.negSucc 501627290684315780095687971190465363967), (Int.negSucc 425537631013771770257795096216795611135), (Int.negSucc 350875891430980398260944826375358906367), (Int.negSucc 277883864818420734884424410862194786303), (Int.negSucc 206767220529375759584432234976746930175), (Int.negSucc 137696278274387489376345560697830113279), (Int.negSucc 70807471383095604684558091159601151999), (Int.negSucc 6205347845179271331146965293130055679), (Int.ofNat 56035036455060281415207286328134729728), (Int.ofNat 115865465961577918077915753235706019840), (Int.ofNat 173261773084659102825893308306703777792), (Int.ofNat 228221005399826112011096021012259536896), (Int.ofNat 280758634172896578169908287623384793088), (Int.ofNat 330905868098184942908642215230856757248), (Int.ofNat 378707119614051691751441267357063839744), (Int.ofNat 424217656446468907102492921624212275200), (Int.ofNat 467501458458132666472490327930340114432), (Int.ofNat 508629289425630211334603843924031176704), (Int.ofNat 547676985049450688016753257521505894400), (Int.ofNat 584723952108286929147625076493238927360), (Int.ofNat 619851868950048314418009657231791882240), (Int.ofNat 653143574299550347473471131449322110976), (Int.ofNat 684682129333862861365624818993563959296), (Int.ofNat 714550036912289301223512468695281565696), (Int.ofNat 742828601570650964006640487582788485120), (Int.ofNat 769597414139613963136893134328752504832), (Int.ofNat 794933945551184568159914029212105703424), (Int.ofNat 818913235319763898854157637677727350784), (Int.ofNat 841607661340388949898357561332349272064), (Int.ofNat 863086778838304210020336984805540364288), (Int.ofNat 883417217541948178835466901803751178240), (Int.ofNat 902662627387522213809529948172175015936), (Int.ofNat 920883664194786335687585241036981534720), (Int.ofNat 938138007882108966539053743671030579200), (Int.ofNat 954480406761818445447552571796885602304), (Int.ofNat 969962742394643746632682215277032636416), (Int.ofNat 984634110284835940267539757413292834816), (Int.ofNat 998540912437231109728745888329643327488), (Int.ofNat 1011726958438768379365600491310407483392), (Int.ofNat 1024233572283430754533760014532932009984), (Int.ofNat 1036099702647943821136912359081572827136), (Int.ofNat 1047362034751418725434095828695110385664), (Int.ofNat 1058055102286795676125570135458314190848), (Int.ofNat 1068211398210287760197924101899065229312), (Int.ofNat 1077861483456037252926886022354546196480), (Int.ofNat 1087034092828268638309466997567428493312), (Int.ofNat 1095756237542337943150579865130129948672), (Int.ofNat 1104053303999349501623888643548487090176), (Int.ofNat 1111949148536848622135529392745824124928), (Int.negSucc 9736775782002121597761922133338882047), (Int.negSucc 9736775782002121597761922133338882047)], 28), ([(Int.negSucc 1458603831750746733372852710195725336575), (Int.negSucc 1397613176926338832509754345639968243711), (Int.negSucc 1333090753445014158805899893345693466623), (Int.negSucc 1265369161401640582475434570469521489919), (Int.negSucc 1194818749365136431831448896153107562495), (Int.negSucc 1121839677729477067877380145405294018559), (Int.negSucc 1046853324033959756636672539530083958783), (Int.negSucc 970293397620099077432290411339843633151), (Int.negSucc 892597126951269847080554675984949837823), (Int.negSucc 814196855542932631128302778562067300351), (Int.negSucc 735512335865117354874941784659398230015), (Int.negSucc 656943950185935710383687569043470942207), (Int.negSucc 578867019326084637779629937758039965695), (Int.negSucc 501627290684315780095687971190465363967), (Int.negSucc 425537631013771770257795096216795611135), (Int.negSucc 350875891430980398260944826375358906367), (Int.negSucc 277883864818420734884424410862194786303), (Int.negSucc 206767220529375759584432234976746930175), (Int.negSucc 137696278274387489376345560697830113279), (Int.negSucc 70807471383095604684558091159601151999), (Int.negSucc 6205347845179271331146965293130055679), (Int.ofNat 56035036455060281415207286328134729728), (Int.ofNat 115865465961577918077915753235706019840), (Int.ofNat 173261773084659102825893308306703777792), (Int.ofNat 228221005399826112011096021012259536896), (Int.ofNat 280758634172896578169908287623384793088), (Int.ofNat 330905868098184942908642215230856757248), (Int.ofNat 378707119614051691751441267357063839744), (Int.ofNat 424217656446468907102492921624212275200), (Int.ofNat 467501458458132666472490327930340114432), (Int.ofNat 508629289425630211334603843924031176704), (Int.ofNat 547676985049450688016753257521505894400), (Int.ofNat 584723952108286929147625076493238927360), (Int.ofNat 619851868950048314418009657231791882240), (Int.ofNat 653143574299550347473471131449322110976), (Int.ofNat 684682129333862861365624818993563959296), (Int.ofNat 714550036912289301223512468695281565696), (Int.ofNat 742828601570650964006640487582788485120), (Int.ofNat 769597414139613963136893134328752504832), (Int.ofNat 794933945551184568159914029212105703424), (Int.ofNat 818913235319763898854157637677727350784), (Int.ofNat 841607661340388949898357561332349272064), (Int.ofNat 863086778838304210020336984805540364288), (Int.ofNat 883417217541948178835466901803751178240), (Int.ofNat 902662627387522213809529948172175015936), (Int.ofNat 920883664194786335687585241036981534720), (Int.ofNat 938138007882108966539053743671030579200), (Int.ofNat 954480406761818445447552571796885602304), (Int.ofNat 969962742394643746632682215277032636416), (Int.ofNat 984634110284835940267539757413292834816), (Int.ofNat 998540912437231109728745888329643327488), (Int.ofNat 1011726958438768379365600491310407483392), (Int.ofNat 1024233572283430754533760014532932009984), (Int.ofNat 1036099702647943821136912359081572827136), (Int.ofNat 1047362034751418725434095828695110385664), (Int.ofNat 1058055102286795676125570135458314190848), (Int.ofNat 1068211398210287760197924101899065229312), (Int.ofNat 1077861483456037252926886022354546196480), (Int.ofNat 1087034092828268638309466997567428493312), (Int.ofNat 1095756237542337943150579865130129948672), (Int.ofNat 1104053303999349501623888643548487090176), (Int.ofNat 1111949148536848622135529392745824124928), (Int.ofNat 1119466187976088850794322351147045617664), (Int.negSucc 7109504260117072702302505740043026431)], 26)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0 : bcell2Pre 64 2 hd0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1 : bcell2Pre 64 2 hd1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre2 : bcell2Pre 64 2 hd2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c40 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c50 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 50) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c60 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 60) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c70 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 70) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 70 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c80 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 80) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 80 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c90 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 90) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 10 90 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c100 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 100) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1, hd2] zc zs 1 100 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1, hd2].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 101)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_apos : ([hd0, hd1, hd2].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 9038904596117680291 10237942960908801147 [hd0, hd1, hd2] = true := by decide +kernel

theorem lf_prec : ∀ cl ∈ [hd0, hd1, hd2], bcell2Pre 64 2 cl = true := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact lf_pre0
  · exact lf_pre1
  · exact lf_pre2

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0, hd1, hd2], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 101 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1, hd2] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 70) ∨ (70 ≤ g ∧ g < 80) ∨ (80 ≤ g ∧ g < 90) ∨ (90 ≤ g ∧ g < 100) ∨ (100 ≤ g ∧ g < 101) by omega) with h | h | h | h | h | h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 50 lf_c50 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 60 lf_c60 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 70 lf_c70 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 80 lf_c80 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 10 90 lf_c90 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1, hd2] 1 100 lf_c100 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [49 / 100, 111 / 200], every m ≥ 30, every level z ∈ (0, g(0)], every ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (49 / 100 : ℝ) ≤ a → a ≤ 111 / 200 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 9038904596117680291 ≤ (49 / 100 : ℝ) := by norm_num [vz, D]
  have hq : (111 / 200 : ℝ) ≤ vz 10237942960908801147 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0, hd1, hd2], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := List.all_eq_true.1 lf_apos cl hcl
    simpa using h)
  exact leaf_sound [hd0, hd1, hd2] lf_prec lf_cen hA 9038904596117680291 10237942960908801147 lf_cover m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)

end WDG234HQ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

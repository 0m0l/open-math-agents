import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H3_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1 — the Huber lemma on a ∈ [1199 / 1500, 1013 / 1200] (R1 data, wDB run 15), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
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

/-! ## Leaf data and kernel checks: a ∈ [1199 / 1500, 1013 / 1200] (2 subcells, centres 0..53 shared by all subcells; data wDB run 15) -/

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

-- subcell a ∈ [1199/1500, 3287/4000]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 14745097429585168258), (Int.ofNat 15158611942570824041)⟩, [(Int.negSucc 25308924967468924927), (Int.negSucc 24233159024401448959), (Int.negSucc 23130230231859724287), (Int.negSucc 22002462075178188799), (Int.negSucc 20852311057999331327), (Int.negSucc 19682344773445746687), (Int.negSucc 18495218752686129151), (Int.negSucc 17293652524133253119), (Int.negSucc 16080405324783157247), (Int.negSucc 14858251901245325311), (Int.negSucc 13629958820800233471), (Int.negSucc 12398261683561168895), (Int.negSucc 11165843588581949439), (Int.negSucc 9935315159943741439), (Int.negSucc 8709196386190491647), (Int.negSucc 7489900470614360063), (Int.negSucc 6279719832581570559), (Int.negSucc 5080814343382106111), (Int.negSucc 3895201825913044991), (Int.negSucc 2724750797962215423), (Int.negSucc 1571175393946238975), (Int.negSucc 436032361637871615), (Int.ofNat 679280000905510912), (Int.ofNat 1773521128518582272), (Int.ofNat 2845605869394067456), (Int.ofNat 3894600752470949888), (Int.ofNat 4919719036259926016), (Int.ofNat 5920314733990248448), (Int.ofNat 6895875805482582016), (Int.ofNat 7846016698216873984), (Int.ofNat 8770470408504737792), (Int.ofNat 9669080220790947840), (Int.ofNat 10541791267640049664), (Int.ofNat 11388642037780709376), (Int.ofNat 12209755942836764672), (Int.ofNat 13005333037938900992), (Int.ofNat 13775641975556407296), (Int.ofNat 14521012257359396864), (Int.ofNat 15241826835298779136), (Int.ofNat 15938515100575465472), (Int.ofNat 16611546287996665856), (Int.ofNat 17261423313150803968), (Int.ofNat 17888677051527856128), (Int.ofNat 18493861060860182528), (Int.ofNat 19077546742288220160), (Int.ofNat 19640318930301485056), (Int.ofNat 20182771897747898368), (Int.ofNat 20705505758781898752), (Int.ofNat 21209123250407211008), (Int.ofNat 21694226871223320576), (Int.ofNat 22161416355464609792), (Int.ofNat 22611286459297038336), (Int.ofNat 23044425036656017408), (Int.ofNat 23461411381808463872), (Int.ofNat 23862814816426000384), (Int.ofNat 24249193499929346048), (Int.ofNat 24621093442182709248), (Int.ofNat 24979047699294715904), (Int.ofNat 25323575733953495040), (Int.ofNat 25655182922981834752), (Int.ofNat 25974360196006281216), (Int.ofNat 26281583790342012928), (Int.ofNat 26577315108269064192), (Int.ofNat 26862000664049876992)], [(Int.negSucc 24769620690543312895), (Int.negSucc 23719318833231560703), (Int.negSucc 22603808574382538751), (Int.negSucc 21428870430419058687), (Int.negSucc 20200597837118963711), (Int.negSucc 18925343124127481855), (Int.negSucc 17609660699166900223), (Int.negSucc 16260248500619444223), (Int.negSucc 14883888793718358015), (Int.negSucc 13487389369861931007), (Int.negSucc 12077526161941331967), (Int.negSucc 10660988214954688511), (Int.negSucc 9244325852563374079), (Int.negSucc 7833902764919881727), (Int.negSucc 6435852612167270399), (Int.negSucc 5056040601628180479), (Int.negSucc 3700030355839909887), (Int.negSucc 2373056251522187263), (Int.negSucc 1080001279356305407), (Int.ofNat 174619645955801088), (Int.ofNat 1386671101613965312), (Int.ofNat 2552403566270611456), (Int.ofNat 3668455164928327680), (Int.ofNat 4731849148481929216), (Int.ofNat 5739987548206268416), (Int.ofNat 6690641470220664832), (Int.ofNat 7581938506520330240), (Int.ofNat 8412347736698912768), (Int.ofNat 9180662782289248256), (Int.ofNat 9885983353973243904), (Int.ofNat 10527695703390552064), (Int.ofNat 11105452358090358784), (Int.ofNat 11619151480522539008), (Int.ofNat 12056938436276256768), (Int.ofNat 12411397171507625984), (Int.ofNat 12702311359107301376), (Int.ofNat 12930413800087093248), (Int.ofNat 13096580435813597184), (Int.ofNat 13201812412895854592), (Int.ofNat 13247219137979088896), (Int.ofNat 13234002380728565760), (Int.ofNat 13163441459631751168), (Int.ofNat 13036879525298831360), (Int.ofNat 12855710938661126144), (Int.ofNat 12621369726803640320), (Int.ofNat 12335319088363470848), (Int.ofNat 11999041910191685632), (Int.ofNat 11614032250399621120), (Int.ofNat 11181787737910935552), (Int.ofNat 10703802834563891200), (Int.ofNat 10181562903929290752), (Int.ofNat 9616539030405513216), (Int.ofNat 9010183531531337728), (Int.ofNat 8363926108017524736), (Int.ofNat 7679170576836984832), (Int.ofNat 6957292135397720064), (Int.ofNat 6199635106601107456), (Int.ofNat 5407511117524107264), (Int.ofNat 4582197667198664704), (Int.ofNat 3724937041947918336), (Int.ofNat 2836935539356073984), (Int.ofNat 1919362965304246272), (Int.ofNat 973352371021152256), (Int.ofNat 0)], [((Int.ofNat 8714700555055792128), (Int.ofNat 9026832515981115392)), ((Int.ofNat 8706483519708200960), (Int.ofNat 9023906407476363264)), ((Int.ofNat 8692798342989611008), (Int.ofNat 9015131865257869312)), ((Int.ofNat 8673659792121659392), (Int.ofNat 9000520213979987968)), ((Int.ofNat 8649088429897809920), (Int.ofNat 8980090244678287360)), ((Int.ofNat 8619110504977137664), (Int.ofNat 8953868091104690176)), ((Int.ofNat 8583757813254193152), (Int.ofNat 8921887059069632512)), ((Int.ofNat 8543067531898781696), (Int.ofNat 8884187411827916800)), ((Int.ofNat 8497082028028592128), (Int.ofNat 8840816114242945024)), ((Int.ofNat 8445848644480925696), (Int.ofNat 8791826539856527360)), ((Int.ofNat 8389419464780677120), (Int.ofNat 8737278144790134784)), ((Int.ofNat 8327851060240580608), (Int.ofNat 8677236113091330048)), ((Int.ofNat 8261204221676748800), (Int.ofNat 8611770978373992448)), ((Int.ofNat 8189543678792957952), (Int.ofNat 8540958226332516352)), ((Int.ofNat 8112937809666375680), (Int.ofNat 8464877883314143232)), ((Int.ofNat 8031458343555956736), (Int.ofNat 8383614095462498304)), ((Int.ofNat 7945180059231322112), (Int.ofNat 8297254703230615552)), ((Int.ofNat 7854180481892352000), (Int.ofNat 8205890815575195648)), ((Int.ofNat 7758539580659204096), (Int.ofNat 8109616387841851392)), ((Int.ofNat 7658339469333889024), (Int.ofNat 8008527807065882624)), ((Int.ofNat 7553664112127901696), (Int.ofNat 7902723487993692160)), ((Int.ofNat 7444599036503392256), (Int.ofNat 7792303482727301120)), ((Int.ofNat 7331231054553939968), (Int.ofNat 7677369106340773888)), ((Int.ofNat 7213647994669760512), (Int.ofNat 7558022580599259136)), ((Int.ofNat 7091938444242321408), (Int.ofNat 7434366697223487488)), ((Int.ofNat 6966191504901537792), (Int.ofNat 7306504502176120832)), ((Int.ofNat 6836496560671424512), (Int.ofNat 7174539001372606464)), ((Int.ofNat 6702943059799179264), (Int.ofNat 7038572888705728512)), ((Int.ofNat 6565620310693904384), (Int.ofNat 6898708296266416128)), ((Int.ofNat 6424617292109185024), (Int.ofNat 6755046566744031232)), ((Int.ofNat 6280022477603078144), (Int.ofNat 6607688047720923136)), ((Int.ofNat 6131923674309066752), (Int.ofNat 6456731907072720896)), ((Int.ofNat 5980407875783098368), (Int.ofNat 6302275969088487424)), ((Int.ofNat 5825561128607940608), (Int.ofNat 6144416570102775808)), ((Int.ofNat 5667468412251537408), (Int.ofNat 5983248432968499200)), ((Int.ofNat 5506213531944484864), (Int.ofNat 5818864559028436992)), ((Int.ofNat 5341879023871983616), (Int.ofNat 5651356136847179776)), ((Int.ofNat 5174546072076288000), (Int.ofNat 5480812466126454784)), ((Int.ofNat 5004294436599889920), (Int.ofNat 5307320896199852032)), ((Int.ofNat 4831202392080908288), (Int.ofNat 5130966777479561216)), ((Int.ofNat 4655346676280590336), (Int.ofNat 4951833425049812992)), ((Int.ofNat 4476802447720841216), (Int.ofNat 4770002093232619520)), ((Int.ofNat 4295643252012351488), (Int.ofNat 4585551960085626880)), ((Int.ofNat 4111940995917021184), (Int.ofNat 4398560120892555264)), ((Int.ofNat 3925765928809136128), (Int.ofNat 4209101589572485120)), ((Int.ofNat 3737186630763544576), (Int.ofNat 4017249307269791744)), ((Int.ofNat 3546270006700408832), (Int.ofNat 3823074157235535872)), ((Int.ofNat 3353081286016106496), (Int.ofNat 3626644985178226688)), ((Int.ofNat 3157684027196964864), (Int.ofNat 3428028624479977472)), ((Int.ofNat 2960140126895734784), (Int.ofNat 3227289925472747520)), ((Int.ofNat 2760509832984264704), (Int.ofNat 3024491788338462720)), ((Int.ofNat 2558851761028726784), (Int.ofNat 2819695198878040064)), ((Int.ofNat 2355222914019622912), (Int.ofNat 2612959266880880640)), ((Int.ofNat 2149678704752590848), (Int.ofNat 2404341266490851328)), ((Int.ofNat 1942272980440580096), (Int.ofNat 2193896678082215936)), ((Int.ofNat 1733058049540620288), (Int.ofNat 1981679231544852480)), ((Int.ofNat 1522084710056984576), (Int.ofNat 1767740950391554048)), ((Int.ofNat 1309402279505297408), (Int.ofNat 1552132196486086656)), ((Int.ofNat 1095058625866498048), (Int.ofNat 1334901715274563584)), ((Int.ofNat 879100199480328192), (Int.ofNat 1116096680932933632)), ((Int.ofNat 661572065777680384), (Int.ofNat 895762741732573184)), ((Int.ofNat 442517938415599616), (Int.ofNat 673944064919339008)), ((Int.ofNat 221980212831715328), (Int.ofNat 450683381374517248)), ((Int.ofNat 0), (Int.ofNat 226022029789233152))], [(Int.ofNat 396029280452083712), (Int.ofNat 291576560845062144)], [(0, 8, 50), (8, 8, 53), (16, 8, 54), (24, 8, 52), (32, 8, 48), (40, 8, 40), (48, 8, 32), (56, 6, 27)], [25, 23], [([(Int.negSucc 456918853681313348702754508991350439935), (Int.negSucc 437544204119341648861590395791725297663), (Int.negSucc 416966671862756245259856603469664223231), (Int.negSucc 395292888618622619402061614873269239807), (Int.negSucc 372635258437264230089731944462094958591), (Int.negSucc 349110961117918437020662182828935479295), (Int.negSucc 324840904142393015951159936259649961983), (Int.negSucc 299948642665846355167802188002161065983), (Int.negSucc 274559287399276127708887190747119353855), (Int.negSucc 248798419928313779573165670427606908927), (Int.negSucc 222791034152863331859917175459086860287), (Int.negSucc 196660521174102771688375243976466235391), (Int.negSucc 170527713136213419014638747660876513279), (Int.negSucc 144509999402802698952280768334631272447), (Int.negSucc 118720526032764732557089447174628966399), (Int.negSucc 93267487004519514198661182730723655679), (Int.negSucc 68253513039135301181553356922324779007), (Int.negSucc 43775161344346311038314556705025818623), (Int.negSucc 19922507199564660693251180726035939327), (Int.ofNat 3221163919188433792004237950564958208), (Int.ofNat 25579566925881710074174285071297544192), (Int.ofNat 47083535359817526665185375739912912896), (Int.ofNat 67671053573310824391340282069521530880), (Int.ofNat 87287210237446615922827113590010413056), (Int.ofNat 105884081288040601124944734023902560256), (Int.ofNat 123420550890108410459087229344139968512), (Int.ofNat 139862079212384150428436794378645667840), (Int.ofNat 155180425757934628619576680123977433088), (Int.ofNat 169353336771920033751117978967469981696), (Int.ofNat 182364204847697213451256196224845348864), (Int.ofNat 194201708326337175789886939568143335424), (Int.ofNat 204859437472467091164289511981206994944), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 50), ([(Int.negSucc 456918853681749569265442590897106583551), (Int.negSucc 437544204119341648861590395791725297663), (Int.negSucc 417585428718161546045669857207666081791), (Int.negSucc 397225080183719606565004828348724019199), (Int.negSucc 376460638983401876435246957223217201151), (Int.negSucc 355338459583382052399140670545059643391), (Int.negSucc 333906484053861676030860759871854215167), (Int.negSucc 312213809849849880263335965790128046079), (Int.negSucc 274559287399276127708887190747119353855), (Int.negSucc 248798419928313779573165670427606908927), (Int.negSucc 222791034152863331859917175459086860287), (Int.negSucc 196660521174102771688375243976466235391), (Int.negSucc 170527713136213419014638747660876513279), (Int.negSucc 144509999402802698952280768334631272447), (Int.negSucc 118720526032764732557089447174628966399), (Int.negSucc 93267487004519514198661182730723655679), (Int.negSucc 68253513039135301181553356922324779007), (Int.negSucc 43775161344346311038314556705025818623), (Int.negSucc 19922507199564660693251180726035939327), (Int.ofNat 3221163919188433792004237950564958208), (Int.ofNat 25579566925881710074174285071297544192), (Int.ofNat 47083535359817526665185375739912912896), (Int.ofNat 67671053573310824391340282069521530880), (Int.ofNat 87287210237446615922827113590010413056), (Int.ofNat 105884081288040601124944734023902560256), (Int.ofNat 123420550890108410459087229344139968512), (Int.ofNat 139862079212384150428436794378645667840), (Int.ofNat 155180425757934628619576680123977433088), (Int.ofNat 169353336771920033751117978967469981696), (Int.ofNat 182364204847697213451256196224845348864), (Int.ofNat 194201708326337175789886939568143335424), (Int.ofNat 204859437472467091164289511981206994944), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 50), ([(Int.negSucc 406535153192819936045618407976799830015), (Int.negSucc 389255214474494691650511694394944389119), (Int.negSucc 371538961168080028682341180618032807935), (Int.negSucc 353423715224926749297338021727279513599), (Int.negSucc 334948935258385738553097768878594850815), (Int.negSucc 316155864302871638504547549571486580735), (Int.negSucc 297087157934307214175110573463640735743), (Int.negSucc 277786499711015094450380129587314032639), (Int.negSucc 274559287399276127708887190747119353855), (Int.negSucc 248798419928313779573165670427606908927), (Int.negSucc 222791034152863331859917175459086860287), (Int.negSucc 199152244488054945956555663287529766911), (Int.negSucc 179356015304714566650573450798358855679), (Int.negSucc 159590139674376293972752948709220679679), (Int.negSucc 139895095963074021059301760949714681855), (Int.negSucc 120309647254238778180452874975820382207), (Int.negSucc 68253513039135301181553356922324779007), (Int.negSucc 43775161344346311038314556705025818623), (Int.negSucc 19922507199564660693251180726035939327), (Int.ofNat 3221163919188433792004237950564958208), (Int.ofNat 25579566925881710074174285071297544192), (Int.ofNat 47083535359817526665185375739912912896), (Int.ofNat 67671053573310824391340282069521530880), (Int.ofNat 87287210237446615922827113590010413056), (Int.ofNat 105884081288040601124944734023902560256), (Int.ofNat 123420550890108410459087229344139968512), (Int.ofNat 139862079212384150428436794378645667840), (Int.ofNat 155180425757934628619576680123977433088), (Int.ofNat 169353336771920033751117978967469981696), (Int.ofNat 182364204847697213451256196224845348864), (Int.ofNat 194201708326337175789886939568143335424), (Int.ofNat 204859437472467091164289511981206994944), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 53), ([(Int.negSucc 447503103373129749362709253955774316543), (Int.negSucc 428481805603880349142591136086443950079), (Int.negSucc 408980224319949562023504526227563085823), (Int.negSucc 389039442534509199282575156164585062399), (Int.negSucc 368702895241533684432497064666929823743), (Int.negSucc 348015981678329128694787163847628161023), (Int.negSucc 327025655970391665510086674078599479295), (Int.negSucc 305780003818950889788119978876872949759), (Int.negSucc 284327813037801989222946932408822267903), (Int.negSucc 262718145676021094100495537511623294975), (Int.negSucc 240999919158796946254116184456121286655), (Int.negSucc 219221503361256893725406877453813547007), (Int.negSucc 197430339854103142314587127985335173119), (Int.negSucc 175672588732225704072363320525581189119), (Int.negSucc 153992807506278643120569156267990319103), (Int.negSucc 132433665549366503966400576592986243071), (Int.negSucc 68253513039135301181553356922324779007), (Int.negSucc 43775161344346311038314556705025818623), (Int.negSucc 19922507199564660693251180726035939327), (Int.ofNat 3221163919188433792004237950564958208), (Int.ofNat 25579566925881710074174285071297544192), (Int.ofNat 47083535359817526665185375739912912896), (Int.ofNat 67671053573310824391340282069521530880), (Int.ofNat 87287210237446615922827113590010413056), (Int.ofNat 105884081288040601124944734023902560256), (Int.ofNat 123420550890108410459087229344139968512), (Int.ofNat 139862079212384150428436794378645667840), (Int.ofNat 155180425757934628619576680123977433088), (Int.ofNat 169353336771920033751117978967469981696), (Int.ofNat 182364204847697213451256196224845348864), (Int.ofNat 194201708326337175789886939568143335424), (Int.ofNat 204859437472467091164289511981206994944), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 53), ([(Int.negSucc 365139351677659288217170729871733686271), (Int.negSucc 349618958001773844673115842377982935039), (Int.negSucc 333706677856609539684585051846619430911), (Int.negSucc 317436032852813198188810386843841331199), (Int.negSucc 300842463695533897236314899755797839871), (Int.negSucc 283963013810731504753093782355954368511), (Int.negSucc 266835995332585689700601568648283291647), (Int.negSucc 249500643702458967053391642491753594879), (Int.negSucc 231996767249197922541032108398793981951), (Int.negSucc 214364398063432994879178533293143359487), (Int.negSucc 196643450230194035716765071575852515327), (Int.negSucc 178873391062023909752035010174206869503), (Int.negSucc 161092930423140764002531974341785026559), (Int.negSucc 143339732559880482719831907036100034559), (Int.negSucc 125650154092856330418384895055392407551), (Int.negSucc 108059011020246747994590052734033985535), (Int.negSucc 90599376754779941363599687240059453439), (Int.negSucc 73302412398855371492648965058422898687), (Int.negSucc 56197229680663253188478803858641911807), (Int.negSucc 39310786259389930141298082830065074175), (Int.negSucc 22667812459629515538716497722080231423), (Int.negSucc 6290767942280304789934176712244854783), (Int.ofNat 9800173632702623790183491960085413888), (Int.ofNat 25587114264485043234432371664017686528), (Int.ofNat 105884081288040601124944734023902560256), (Int.ofNat 123420550890108410459087229344139968512), (Int.ofNat 139862079212384150428436794378645667840), (Int.ofNat 155180425757934628619576680123977433088), (Int.ofNat 169353336771920033751117978967469981696), (Int.ofNat 182364204847697213451256196224845348864), (Int.ofNat 194201708326337175789886939568143335424), (Int.ofNat 204859437472467091164289511981206994944), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 54), ([(Int.negSucc 419989193440084582134202729098234560511), (Int.negSucc 402137385378700714976981161003020451839), (Int.negSucc 383834823156210137195397489534489853951), (Int.negSucc 365120063871850953041296419816944435199), (Int.negSucc 346033871998425449714438910787675226111), (Int.negSucc 326618855484158492053874358957010583551), (Int.negSucc 306919081566008128142617730026263543807), (Int.negSucc 286979679483801281343117213699649044479), (Int.negSucc 266846437421823370963030288866100641791), (Int.negSucc 246565400938786021931435365040492904447), (Int.negSucc 226182479861448703752492267479748313087), (Int.negSucc 205743070131623676745016452357432541183), (Int.negSucc 185291696461797988549349406974683381759), (Int.negSucc 164871680877843288136720773082261749759), (Int.negSucc 144524841353356274424655891905109819391), (Int.negSucc 124291223813068399743630342834572230655), (Int.negSucc 104208869831716020031364980319442698239), (Int.negSucc 84313621413737503336491253367882907647), (Int.negSucc 64638963340178987896313884301661831167), (Int.negSucc 45215902747046729304835271714297348095), (Int.negSucc 26072884854041293107083266975548309503), (Int.negSucc 7235743126721165785070382869657944063), (Int.ofNat 11272318364647494411162408069625806848), (Int.ofNat 29430713049759351466562802017829388288), (Int.ofNat 105884081288040601124944734023902560256), (Int.ofNat 123420550890108410459087229344139968512), (Int.ofNat 139862079212384150428436794378645667840), (Int.ofNat 155180425757934628619576680123977433088), (Int.ofNat 169353336771920033751117978967469981696), (Int.ofNat 182364204847697213451256196224845348864), (Int.ofNat 194201708326337175789886939568143335424), (Int.ofNat 204859437472467091164289511981206994944), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 54), ([(Int.negSucc 310384792358669055723278543520857587711), (Int.negSucc 297191763050047304616195847228321955839), (Int.negSucc 283665612701919875078946172034615345151), (Int.negSucc 269834836183745066321480307667317555199), (Int.negSucc 255729559681205685793445192047433613311), (Int.negSucc 241381271764410598083254688978149834751), (Int.negSucc 226822539462242167251985075320922308607), (Int.negSucc 212086714656014888306025658073984532479), (Int.negSucc 197207636207046838980100249333889236991), (Int.negSucc 182219333184187824035999907474726453247), (Int.negSucc 167155734346245284708644988656065445887), (Int.negSucc 152050388675415437298958292336020291583), (Int.negSucc 136936201288915525742940179918498037759), (Int.negSucc 121845188481961600461302046459177205759), (Int.negSucc 106808255009376890899361015317860974591), (Int.negSucc 91854996027957630024115613691077984255), (Int.negSucc 77013525418870203330182814456076042239), (Int.negSucc 62310331513907624965554031437910376447), (Int.negSucc 47770160585056209257182709716214611967), (Int.negSucc 33415927849234059190098275831639965695), (Int.negSucc 19268655189261634272050404733856251903), (Int.negSucc 5347434322184314965802687129100222463), (Int.ofNat 8330586238074373323873108008944795648), (Int.ofNat 21750192389700855194776240244903641088), (Int.ofNat 34898075996580632864250227961389645824), (Int.ofNat 47762789112117046440795601936477847552), (Int.ofNat 60334683258782452676576656691050840064), (Int.ofNat 72605836153431178778170136078992801792), (Int.ofNat 84569968213467499191905864400517464064), (Int.ofNat 96222351081640612131639901299656359936), (Int.ofNat 107559710265474626821191920587970183168), (Int.ofNat 118580123829323102567324930559820431360), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 52), ([(Int.negSucc 376311657841358023864152869132438601727), (Int.negSucc 360316380839061900686874591303261224959), (Int.negSucc 343917226669699679347378448170995417087), (Int.negSucc 327148742617255024268990468334603468799), (Int.negSucc 310047453779470589780997752960348848127), (Int.negSucc 292651537013951653809865137135170879487), (Int.negSucc 275000476705666175681035934401248100351), (Int.negSucc 257134708797542321493125489514113925119), (Int.negSucc 239095259648846284766205963628129026047), (Int.negSucc 220923386227151625439888952579443392511), (Int.negSucc 202660223883769543744931136624941596671), (Int.negSucc 184346447527458325524080786085821546495), (Int.negSucc 166021951442720081414173770084977213439), (Int.negSucc 147725552303010796765397937351494205439), (Int.negSucc 129494719146147476457592475047793000447), (Int.negSucc 111365333248507849262632019510861758463), (Int.negSucc 93371479982476565035894152159098306559), (Int.negSucc 75545273898430700918739576766240653311), (Int.negSucc 57916717467064124355427502311386120191), (Int.negSucc 40513593181206835047575811144049229823), (Int.negSucc 23361388048501824987156475255587864575), (Int.negSucc 6483248936544601786282255690252681215), (Int.ofNat 10100033233643741497987816046158938112), (Int.ofNat 26370012829361529541077877394581225472), (Int.ofNat 42310555017693887943693698099687981056), (Int.ofNat 57907780266303129692471444638886002688), (Int.ofNat 73149990725734450116227601864763375616), (Int.ofNat 88027581390917266505272010196278837248), (Int.ofNat 102532938872937799429297600069019631616), (Int.ofNat 116660330494165827585571708187793424384), (Int.ofNat 130405786247943397215474341418465492992), (Int.ofNat 143766975972461096141150277571801251840), (Int.ofNat 214335513714862709098288859661549436928), (Int.ofNat 222411257646459947877202467076165337088), (Int.ofNat 228949867219963791014513858005270790144), (Int.ofNat 234316286786026131780542486456739823616), (Int.ofNat 238524034137368790263742817058861088768), (Int.ofNat 241589267540204930599067012588680249344), (Int.ofNat 243530454889811801792944946081454620672), (Int.ofNat 244368061126647513037087302908364455936), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 52), ([(Int.negSucc 244545077687664188176120788370250006527), (Int.negSucc 234150591692730659986627967560145960959), (Int.negSucc 223493647251085683835503420488588197887), (Int.negSucc 212596694818540662190150408301497548799), (Int.negSucc 201483470127643090069560662357786492927), (Int.negSucc 190178782302464508601473841842815500287), (Int.negSucc 178708290160073800139657323390070423551), (Int.negSucc 167098270884817220038159926467619717119), (Int.negSucc 155375385341445928486048052880340942847), (Int.negSucc 143566444254874238300310101285993971711), (Int.negSucc 131698179318028727875572621408439631871), (Int.negSucc 119797023006531576751328262301308420095), (Int.negSucc 107888900509516774622758004713785917439), (Int.negSucc 95999036733595831141378037552450109439), (Int.negSucc 84151780828131810373872163074235957247), (Int.negSucc 72370450140160034150227750537987620863), (Int.negSucc 60677194953532009210725202028721602559), (Int.negSucc 49092884818933240816922220478712512511), (Int.negSucc 37637016757978049321006238742339387391), (Int.negSucc 26327645145878837608675701893286068223), (Int.negSucc 15181332643223466343053492703174066175), (Int.negSucc 4213121177139146041801645080828706815), (Int.ofNat 6563478330534851731964809683310477312), (Int.ofNat 17136479037010013294350922183629340672), (Int.ofNat 27495395766272182766503960694442950656), (Int.ofNat 37631208943075516977487336842343743488), (Int.ofNat 47536316752689870693814061617922441216), (Int.ofNat 57204477409451069072400428053244674048), (Int.ofNat 66630743373880620911435197993468297216), (Int.ofNat 75811389281464223009871019309514358784), (Int.ofNat 84743835234485820219499954877279240192), (Int.ofNat 93426566983814848127508181751263395840), (Int.ofNat 101859054378080476831267405013098430464), (Int.ofNat 110041669310958706077419391814075416576), (Int.ofNat 117975604235514126398280487834140803072), (Int.ofNat 125662792165398568906742096783728443392), (Int.ofNat 133105828929516568135409317587500138496), (Int.ofNat 140307898306381815949608125777957617664), (Int.ofNat 147272700532756883823518751000767758336), (Int.ofNat 154004384560235734669779035500285263872), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 48), ([(Int.negSucc 319007659251886067805160128397856210943), (Int.negSucc 305448111549170132413679359200675758079), (Int.negSucc 291546188299467146097944449607190708223), (Int.negSucc 277331175994352623715750318935795302399), (Int.negSucc 262834037761574636672984664509874438143), (Int.negSucc 248087136962003037328651636800355303423), (Int.negSucc 233123945376177080436043273874383568895), (Int.negSucc 217978741441222928910763845362657525759), (Int.negSucc 202686304103166891408169036510924898303), (Int.negSucc 187281607799763486646578657113801752575), (Int.negSucc 171799523871989937410907449293071712255), (Int.negSucc 156274533333556254626534582412071927807), (Int.negSucc 140740455445841558957651079757687685119), (Int.negSucc 125230195955667967028786050049895301119), (Int.negSucc 109775518189521266645619425382450069503), (Int.negSucc 94406839493634868192643108870943670271), (Int.negSucc 79153054786974423207985454177457274879), (Int.negSucc 64041388279394299414667513091091070975), (Int.negSucc 49097273724402762624465078094676361215), (Int.negSucc 34344262951503901231659933496405655551), (Int.negSucc 19803961856981038479276911250949275647), (Int.negSucc 5495992548990518292571935168285114367), (Int.ofNat 8562020051978414795639440112013541376), (Int.ofNat 22354439177866711877694407698762694656), (Int.ofNat 35867586976358768504431452668127346688), (Int.ofNat 49089697462983216075680514924844417024), (Int.ofNat 62010854113776209265354225903172845568), (Int.ofNat 74622914554934487348499976876567035904), (Int.ofNat 86919424749423186747518904526929133568), (Int.ofNat 98895524980478407731901374136353554432), (Int.ofNat 110547849786242197085769064774019055616), (Int.ofNat 121874423837359193491903198353759928320), (Int.ofNat 132874555554389496586025773939998851072), (Int.ofNat 143548730070512612777838221987149774848), (Int.ofNat 153898502933950979066208167452638969856), (Int.ofNat 163926395749989818861882337732346249216), (Int.ofNat 173635794762631604355840654544635691008), (Int.ofNat 183030853192790994441694638573378076672), (Int.ofNat 192116397978223053355122088040179171328), (Int.ofNat 200897841402621464517619732450436448256), (Int.ofNat 244124254988162767630464541572370268160), (Int.ofNat 242822635735084615780717935070164287488), (Int.ofNat 240487980122971609878679627954399477760), (Int.ofNat 237146009571070185723693223443855048704), (Int.ofNat 232823177210012194593570824863738757120), (Int.ofNat 227546474290585164728076231439567290368), (Int.ofNat 221343255247021014803803496545949581312), (Int.ofNat 214241080586930818128352789571483729920), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 48), ([(Int.negSucc 169725765355211698122737071554954264575), (Int.negSucc 162511504051545654275908096800136888319), (Int.negSucc 155115084263385658895842004179611549695), (Int.negSucc 147552087661118185096117611994388889599), (Int.negSucc 139838987957528552282153499612074213375), (Int.negSucc 131993003849515713126386811186494570495), (Int.negSucc 124031943760812030116419027200884342783), (Int.negSucc 115974045291072829104356908929688535039), (Int.negSucc 107837812332168311120612119102164566015), (Int.negSucc 99641852785957869546927422918312853503), (Int.negSucc 91404719702390842553242777338431668223), (Int.negSucc 83144758460559003627352222977157496831), (Int.negSucc 74879962358914121119516601308655124479), (Int.negSucc 66627838666958958698338130143456788479), (Int.negSucc 58405286837548882025610981873933090815), (Int.negSucc 50228490204280479410869021223826751487), (Int.negSucc 42112822104106923191178271791796715519), (Int.negSucc 34072766985033504134623693101129007103), (Int.negSucc 26121856695449598157158961735022936063), (Int.negSucc 18272621819409115322286660989755588607), (Int.negSucc 10536557620980235461414593316563976191), (Int.negSucc 2924103903810709155937538217263235071), (Int.ofNat 4555362118002545027826914879764168704), (Int.ofNat 11893521012779648660913923646579277824), (Int.ofNat 19083095576085680971376400971807588352), (Int.ofNat 26117825799229177399075732624974544896), (Int.ofNat 32992435665880705581945561858673999872), (Int.ofNat 39702593083736251406122198257333436416), (Int.ofNat 46244864228109780705774509122620751872), (Int.ofNat 52616663521121763123472853423911600128), (Int.ofNat 58816200392630546158489720874455793664), (Int.ofNat 64842423882645220644811941516442337280), (Int.ofNat 70694966041223718462708134586706034688), (Int.ofNat 76374084980037665395794568760883412992), (Int.ofNat 81880608317499795519446809541685018624), (Int.ofNat 87215877655839854544472532938144088064), (Int.ofNat 92381694622192272127976388055774789632), (Int.ofNat 97380268908324584053529194400304857088), (Int.ofNat 102214168652276865925048562681917734912), (Int.ofNat 106886273421249429469231430648645812224), (Int.ofNat 111399729980143881031980407925246001152), (Int.ofNat 115757910962656199053005826039014752256), (Int.ofNat 119964376506127671991745891633228414976), (Int.ofNat 124022838858704512792764542588893003776), (Int.ofNat 127937129929328336534076808017708318720), (Int.ofNat 131711171713163569195143774327697047552), (Int.ofNat 135348949500540514596821460364145197056), (Int.ofNat 138854487754540616013119505378242985984), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 40), ([(Int.negSucc 250651161211980746768438496435374129151), (Int.negSucc 239997133703157223470353450363665776639), (Int.negSucc 229074094382441337228201025982160699391), (Int.negSucc 217905054274516453196263589034537779199), (Int.negSucc 206514341773073837003107341254894026751), (Int.negSucc 194927385465006274712924682384406740991), (Int.negSucc 183170484846318570105012619459919085567), (Int.negSucc 171270573220400221056873931089201070079), (Int.negSucc 159254977151220464078955190427458732031), (Int.negSucc 147151176804793069976101743559608107007), (Int.negSucc 134986571341782260768308506127077736447), (Int.negSucc 122788253234345127362680575675454193663), (Int.negSucc 110582795001636499332006631877598248959), (Int.negSucc 98396051394827095513458776625601576959), (Int.negSucc 86252979540922232179322940541875781631), (Int.negSucc 74177479001369025604247697105906302975), (Int.negSucc 62192253133851273543573190227305431039), (Int.negSucc 50318692584064062313077543409400414207), (Int.negSucc 38576781197742557984614099005764272127), (Int.negSucc 26985024152560896426629265306435977215), (Int.negSucc 15560397664717587523447627301083152383), (Int.negSucc 4318319245523640981019146411409670143), (Int.ofNat 6727362826903552339989399615630737408), (Int.ofNat 17564362408460761643777537421132955648), (Int.ofNat 28181932517166951735465593054066376704), (Int.ofNat 38570828366619605426048871614006689792), (Int.ofNat 48723258331211509118102696409111199744), (Int.ofNat 58632824773175608958685025548036472832), (Int.ofNat 68294456617161904176928364428204703744), (Int.ofNat 77704335479458576120008517516060000256), (Int.ofNat 86859817044488096483162761671189987328), (Int.ofNat 95759349253601282534458339436852674560), (Int.ofNat 104402388717996473917871685705584869376), (Int.ofNat 112789316617219863686013053947802025984), (Int.ofNat 120921355178879370193542483631824437248), (Int.ofNat 128800485682340955181054887543206576128), (Int.ofNat 136429368772158913129539848624368779264), (Int.ofNat 143811267723100597392806249554222514176), (Int.ofNat 150949975163707410771099088405422669824), (Int.ofNat 157849743641381543568759692913906024448), (Int.ofNat 164515220301328074193297288824623202304), (Int.ofNat 170951385851988472591543249785703104512), (Int.ofNat 177163497907354347640159638170162429952), (Int.ofNat 183157038718789291293650276370771607552), (Int.ofNat 188937667252825958510600154345048637440), (Int.ofNat 194511175515410964154382706465365295104), (Int.ofNat 199883448986848179234491382558843994112), (Int.ofNat 205060430997795193435675084504556371968), (Int.ofNat 206267576687786683354944672080993452032), (Int.ofNat 197450311504646960132027047256208179200), (Int.ofNat 187816685159158657002438393898815455232), (Int.ofNat 177393834368729498513122473805722157056), (Int.ofNat 166208549663311103132999933783544168448), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 40), ([(Int.negSucc 87723672280183203617461172595251478527), (Int.negSucc 83994942626073711876624778808745000959), (Int.negSucc 80172063382104606291387010064358309887), (Int.negSucc 76263088018199561185747122560748748799), (Int.negSucc 72276531061181258808498884556701564927), (Int.negSucc 68221292086907815324778052077683212287), (Int.negSucc 64106575474714653972454640727518871551), (Int.negSucc 59941807425815200952678418264222597119), (Int.negSucc 55736551775982606412240186321926094847), (Int.negSucc 51500426119110873155225663233654259711), (Int.negSucc 47243019698590051005715957476199759871), (Int.negSucc 42973814422013453082254895796344324095), (Int.negSucc 38702110222206947099450339155708477439), (Int.negSucc 34436955825326912865812804242180669439), (Int.negSucc 30187085804235024512769075139206709247), (Int.negSucc 25960864601712593666828452021470756863), (Int.negSucc 21766238009430734505037995799279042559), (Int.negSucc 17610692392039600387134921176632000511), (Int.negSucc 13501221757967849060855953709063995391), (Int.negSucc 9444302606801291599115420983281844223), (Int.negSucc 5445876327437369249216093991443890175), (Int.negSucc 1511338788393440336526846977497890815), (Int.ofNat 2354463346922511048442216516065165312), (Int.ofNat 6147230135618987911664216578480668672), (Int.ofNat 9863200315546847244232128955108294656), (Int.ofNat 13499138367633473045039820304168255488), (Int.ofNat 17052317354536975120870452859257225216), (Int.ofNat 20520498211111472433713218914298626048), (Int.ofNat 23901906146647994912207344504947081216), (Int.ofNat 27195204791349746425265425431379574784), (Int.ofNat 30399468679433896246402793604951048192), (Int.ofNat 33514154616591500468220539938107555840), (Int.ofNat 36539072425921215072204788531371966464), (Int.ofNat 39474355513825102838800962815394840576), (Int.ofNat 42320431639319361364309136363929731072), (Int.ofNat 45077994216713163253812256377397051392), (Int.ofNat 47747974426655368900130638753217642496), (Int.ofNat 50331514360189432099131451176243953664), (Int.ofNat 52829941373237574629726840413105422336), (Int.ofNat 55244743785554079184273282474413391872), (Int.ofNat 57577548019458465570492726764220973056), (Int.ofNat 59830097238768248020818080521223405568), (Int.ofNat 62004231519565841099760709383883849728), (Int.ofNat 64101869557219149373427570556039856128), (Int.ofNat 66124991894420074880642774403813212160), (Int.ofNat 68075625635408027098930913043604832256), (Int.ofNat 69955830598868432390990278798205779968), (Int.ofNat 71767686850133277108309966960986161152), (Int.ofNat 73513283545634683769836891848843460608), (Int.ofNat 75194709015468002759604413412226891776), (Int.ofNat 76814042008118196854498007055117320192), (Int.ofNat 78373344017507126735484063213510721536), (Int.ofNat 79874652613624229426659807360091947008), (Int.ofNat 81319975697654170935630150854636470272), (Int.ofNat 82711286604608518393830364548572381184), (Int.ofNat 84050519979841280146984542784242843648), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 32), ([(Int.negSucc 173519438486598914617229111794998444031), (Int.negSucc 166143925594446903818122449649915658239), (Int.negSucc 158582182651254562090956048068742479871), (Int.negSucc 150850139605491914462992224419525427199), (Int.negSucc 142964638386764143024440194201007685631), (Int.negSucc 134943282560511793689816199072917225471), (Int.negSucc 126804278600453831923636256655684927487), (Int.negSucc 118566271749078412211554409407347425279), (Int.negSucc 110248179493193823871523651032147034111), (Int.negSucc 101869025654406045203253311166142742527), (Int.negSucc 93447777976373120212341399213800685567), (Int.negSucc 85003191890082007060913265816134221823), (Int.negSucc 76553662876250311256871485434086031359), (Int.negSucc 68117089523034022679936102477185679359), (Int.negSucc 59710749016157163501144360487288307711), (Int.negSucc 51351186415544161316503125532832956415), (Int.negSucc 43054118679608471489332949822356848639), (Int.negSucc 34834354009564602291158466219347017727), (Int.negSucc 26705726714713184585814756870164840447), (Int.negSucc 18681047459978268687524366973461856255), (Int.negSucc 10772068449052624641054737823216697343), (Int.negSucc 2989462833788458265468543563416469503), (Int.ofNat 4657182574281752846590259852820348928), (Int.ofNat 12159362389363465864239779903877152768), (Int.ofNat 19509636748542190972909974426656702464), (Int.ofNat 26701605720783351136307796785361846272), (Int.ofNat 33729875361396149185889195216133423104), (Int.ofNat 40590016748098270232161134949445926912), (Int.ofNat 47278519304106424641234238880144687104), (Int.ofNat 53792739659270650074065680197165776896), (Int.ofNat 60130847221017684811030939106854043648), (Int.ofNat 66291767538529099593102826289454120960), (Int.ofNat 72275124437526314999934257559362338816), (Int.ofNat 78081181798936505581520184001318354944), (Int.ofNat 83710785739917889692695476287850938368), (Int.ofNat 89165307849899394875491977593196904448), (Int.ofNat 94446590025590540695790181742672871424), (Int.ofNat 99556891349305251718672423676454895616), (Int.ofNat 104498837361542563967060914476767248384), (Int.ofNat 109275371992958125391095416380947693568), (Int.ofNat 113889712344253372328510171531983192064), (Int.ofNat 118345306433493931911769534550656417792), (Int.ofNat 122645793973431151457509123987794296832), (Int.ofNat 126794970187568696894719180054496018432), (Int.ofNat 130796752634837525247638390495552471040), (Int.ofNat 134655150973978924702232187878049316864), (Int.ofNat 138374239573659745149561128767971131392), (Int.ofNat 141958132850878729211014909620689829888), (Int.ofNat 145410963205039480704997538204380823552), (Int.ofNat 148736861401032490003000812763028127744), (Int.ofNat 151939939251102843568404086002861211648), (Int.ofNat 155024274437573532895269106043200733184), (Int.ofNat 157993897320679763578507898322159665152), (Int.ofNat 154287204366016869489987314960748773376), (Int.ofNat 141655694329272408929221235492113088512), (Int.ofNat 128339387467713963965960723746126823424), (Int.ofNat 114363082161855663247703256350794448896), (Int.ofNat 99750973660706340358785442500128538624), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 32), ([(Int.negSucc 22399306600238890472136512312019255295), (Int.negSucc 21447215145551024925999242595239198719), (Int.negSucc 20471083594561483799053541047917346815), (Int.negSucc 19472968315150535759698625593711001599), (Int.negSucc 18455043401173349946124874984347140095), (Int.negSucc 17419581264660527818135497328732143615), (Int.negSucc 16368932145968407289994165640195211263), (Int.negSucc 15305502925310355512323354579005603839), (Int.negSucc 14231735626420546641237900119072833535), (Int.negSucc 13150085999597489547588547554924560383), (Int.negSucc 12063002556140072955936821159347093503), (Int.negSucc 10972906400293219502966383507377487871), (Int.negSucc 9882172170980649835879549783590830079), (Int.negSucc 8793110364175115646691096488134574079), (Int.negSucc 7707951260147213426097075711520014335), (Int.negSucc 6628830630388591936352750717368270847), (Int.negSucc 5557777348283101944042380586825809919), (Int.negSucc 4496702977411716065712664994836905983), (Int.negSucc 3447393363431440040506053688131846143), (Int.negSucc 2411502211620999113338132049447354367), (Int.negSucc 1390546592436814489814914262139666431), (Int.negSucc 385904283508952264562640765333798911), (Int.ofNat 601187171215306658295098886622019584), (Int.ofNat 1569629827057101443338009154215215104), (Int.ofNat 2518463285735185493339092630783393792), (Int.ofNat 3446861391870575453078657537216086016), (Int.ofNat 4354127851019446069860780672876019712), (Int.ofNat 5239690941713727570724299253466791936), (Int.ofNat 6103097490024329250756909577076211712), (Int.ofNat 6944006268138601758228091408941580288), (Int.ofNat 7762180968213076729720890113071775744), (Int.ofNat 8557482891358921988112534117160058880), (Int.ofNat 9329863477927290612628461397158658048), (Int.ofNat 10079356791823905733815813993746399232), (Int.ofNat 10806072056763481709082727368731131904), (Int.ofNat 11510186328714019306971030359474438144), (Int.ofNat 12191937374749238549017599813114396672), (Int.ofNat 12851616815668665486541609885340008448), (Int.ofNat 13489563577687957474137618844380823552), (Int.ofNat 14106157687425116698938003130368917504), (Int.ofNat 14701814434519181967859529334067822592), (Int.ofNat 15276978917308925911040999726384152576), (Int.ofNat 15832120979649107913372426568200093696), (Int.ofNat 16367730539992764067690063504653418496), (Int.ofNat 16884313308849243374420530679638917120), (Int.ofNat 17382386885723775781739524963006676992), (Int.ofNat 17862477223407398160321086021095653376), (Int.ofNat 18325115444456982939790718250164158464), (Int.ofNat 18770834992745120308313940485111545856), (Int.ofNat 19200169101148095431803571539260997632), (Int.ofNat 19613648555979900568955320454290079744), (Int.ofNat 20011799737785376607407039860757757952), (Int.ofNat 20395142918387698869710582925708230656), (Int.ofNat 20764190793996331409365125813506146304), (Int.ofNat 21119447234716117787801288888012505088), (Int.ofNat 21461406231659385731459482537359835136), (Int.ofNat 21790551023145063391499485578616897536), (Int.ofNat 22107353382953648736012906705062985728), (Int.ofNat 22412273054200811127544036440963809280), (Int.ofNat 22705757313506036994225578947813310464), (Int.ofNat 22988240651201819044116695629915226112), (Int.ofNat 23260144554397976013611735091087671296), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 27), ([(Int.negSucc 89479246150764096938484254939533017087), (Int.negSucc 85675895129570164155518060234706780159), (Int.negSucc 81776510345686329116127694426260635647), (Int.negSucc 77789306439459231960187720291896524799), (Int.negSucc 73722968335056099732076565125543231487), (Int.negSucc 69586573711490441587757597248137986047), (Int.negSucc 65389511151146141540477878285832814591), (Int.negSucc 61141395497505228894938113901089259519), (Int.negSucc 56851981983027169471957011085349879807), (Int.negSucc 52531080674129052456460459533980925951), (Int.negSucc 48188472719358300056745432830613389311), (Int.negSucc 43833829783403219275374323873680982015), (Int.negSucc 39476637914406591424723353765926666239), (Int.negSucc 35126126926557128617463414826194698239), (Int.negSucc 30791206193742135373284887807769182207), (Int.negSucc 26480407552523953583127157059977478143), (Int.negSucc 22201835810080872429959256485931253759), (Int.negSucc 17963127152266647789430824117838282751), (Int.negSucc 13771415555412885628528132925247455231), (Int.negSucc 9633307130339743924919496800630472703), (Int.negSucc 5554862168252697643957823530856349695), (Int.negSucc 1541584522726409925408367482698203135), (Int.ofNat 2401582148765367107788485726203543552), (Int.ofNat 6270251850533880190486835063645274112), (Int.ofNat 10060588048004906452414659239163723776), (Int.ofNat 13769290471137316984778720062103093248), (Int.ofNat 17393577609635083932247576023490625536), (Int.ofNat 20931165588962084563462941144680235008), (Int.ofNat 24380244100331805655117441563713601536), (Int.ofNat 27739450029787799442737712380682174464), (Int.ofNat 31007839390622332910490452219272364032), (Int.ofNat 34184858117826334773938954777017712640), (Int.ofNat 37270312228574813390204107305720479744), (Int.ofNat 40264337799071351950240305784968708096), (Int.ofNat 43167371148878374881435020421089984512), (Int.ofNat 45980119569289579356294273320177631232), (Int.ofNat 48703532876247737182691599058171068416), (Int.ofNat 51338776016943811668442140865875410944), (Int.ofNat 53887202911069112719978170920317485056), (Int.ofNat 56350331663442817973809858070091661312), (Int.ofNat 58729821245233035779444943052840370176), (Int.ofNat 61027449705400259744323717056249724928), (Int.ofNat 63245093944630870512128956503360012288), (Int.ofNat 65384711056268666081499000861714546688), (Int.ofNat 67448321218703748264599434772726415360), (Int.ofNat 69437992103688754720949639068176613376), (Int.ofNat 71355824752121637515951202578965987328), (Int.ofNat 73203940856733818276805316810943496192), (Int.ofNat 74984471383292898274720477437145120768), (Int.ofNat 76699546454692605453661306167068983296), (Int.ofNat 78351286420463878576969914569596076032), (Int.ofNat 79941794030266847247784803589743968256), (Int.ofNat 81473147631050461885939339199321735168), (Int.ofNat 82947395307210634482940671979486707712), (Int.ofNat 84366549885213110523117004285609508864), (Int.ofNat 85732584727587593982805777518174404608), (Int.ofNat 87047430242326642646212398723322871808), (Int.ofNat 88312971039654405327922003114442358784), (Int.ofNat 84526627661962700401618542125765361664), (Int.ofNat 68712960303493950036908427771144830976), (Int.ofNat 52332223848112668197339430726762758144), (Int.ofNat 35405997405523696653470525729959575552), (Int.ofNat 17955182081765581083794068841426845696), (Int.ofNat 0)], 27), ([(Int.negSucc 933734523311234194674312549712890167295), (Int.negSucc 894045765241277136244082091244619038719), (Int.negSucc 853354874906191754033092534155729698815), (Int.negSucc 811747573784624834373392759501986201599), (Int.negSucc 769314490864594630842570628429403652095), (Int.negSucc 726150353612536990089181927349594095615), (Int.negSucc 682353133836149236236420926753172619263), (Int.negSucc 638023164424694631097219973021266083839), (Int.negSucc 593262243255582447117811770357801025535), (Int.negSucc 548172740409961765331113137527150608383), (Int.negSucc 502856724205003870447888943058469781503), (Int.negSucc 457415120471064400956803322866011471871), (Int.negSucc 411946918091283737338774460987164590079), (Int.negSucc 366548432094257756697943730655676334079), (Int.negSucc 321312633647464190453165651473345806335), (Int.negSucc 276328554237959656323766960736434126847), (Int.negSucc 231680769212460848743893587445332049919), (Int.negSucc 187448963756804705447471652946506153983), (Int.negSucc 143707582396128174539562168331108614143), (Int.negSucc 100525561269289738365025122826078650367), (Int.negSucc 57966140774072107901927159461085970431), (Int.negSucc 16086754765977976543222760359866662911), (Int.ofNat 25061008662186304542663622613830467584), (Int.ofNat 65431380734197667158258755186253103104), (Int.ofNat 104984326414716260376915667584435617792), (Int.ofNat 143685406700216510417469184620170838016), (Int.ofNat 181505595952887713831021392537386483712), (Int.ofNat 218421061467459912169345679237039783936), (Int.ofNat 254412912295645801059799717794610675712), (Int.ofNat 289466924060116607320645328171631116288), (Int.ofNat 323573246063459524216859647319939743744), (Int.ofNat 356726096522195319870936012316087418880), (Int.ofNat 388923451185244375732612654434822914048), (Int.ofNat 420166730036061544234832727678734303232), (Int.ofNat 450460486159928135159834438106458619904), (Int.ofNat 479812100288436922167995113848275206144), (Int.ofNat 508231483948279392379710875808061980672), (Int.ofNat 535730793605416424890023910019273064448), (Int.ofNat 562324157693109928145844951013551767552), (Int.ofNat 588027417950541331462171743023219605504), (Int.ofNat 612857886086508792871672614297473646592), (Int.ofNat 636834116411312973716390217342387224576), (Int.ofNat 659975694773551070667188869857275805696), (Int.ofNat 682303043848860826663789946813594730496), (Int.ofNat 703837244618444375629010507664583557120), (Int.ofNat 724599873666608879191233766353369300992), (Int.ofNat 744612855791625449367033561823236325376), (Int.ofNat 763898331297937967148766198694059966464), (Int.ofNat 782478537256049364349107929625558777856), (Int.ofNat 800375701940898593658108154119173701632), (Int.ofNat 817611951640353441259405014249446047744), (Int.ofNat 834209228983973345036189828606645501952), (Int.ofNat 850189221953956811770717918343941062656), (Int.ofNat 865573302736474206623307238397710434304), (Int.ofNat 880382475593869608883903071897767641088), (Int.ofNat 894637332974115689128563073756363227136), (Int.ofNat 908358019085665993286428062036353089536), (Int.ofNat 921564200227746021087012969443888201728), (Int.ofNat 934275041190883287143359972788959969280), (Int.ofNat 946509187088899304399797578565853118464), (Int.ofNat 958284750028152271087323132701926490112), (Int.ofNat 969619300064385083743899912419510583296), (Int.negSucc 14610901564389866381527864368833757183), (Int.negSucc 14610901564389866381527864368833757183)], 25), ([(Int.negSucc 933734523311234194674312549712890167295), (Int.negSucc 894045765241277136244082091244619038719), (Int.negSucc 853354874906191754033092534155729698815), (Int.negSucc 811747573784624834373392759501986201599), (Int.negSucc 769314490864594630842570628429403652095), (Int.negSucc 726150353612536990089181927349594095615), (Int.negSucc 682353133836149236236420926753172619263), (Int.negSucc 638023164424694631097219973021266083839), (Int.negSucc 593262243255582447117811770357801025535), (Int.negSucc 548172740409961765331113137527150608383), (Int.negSucc 502856724205003870447888943058469781503), (Int.negSucc 457415120471064400956803322866011471871), (Int.negSucc 411946918091283737338774460987164590079), (Int.negSucc 366548432094257756697943730655676334079), (Int.negSucc 321312633647464190453165651473345806335), (Int.negSucc 276328554237959656323766960736434126847), (Int.negSucc 231680769212460848743893587445332049919), (Int.negSucc 187448963756804705447471652946506153983), (Int.negSucc 143707582396128174539562168331108614143), (Int.negSucc 100525561269289738365025122826078650367), (Int.negSucc 57966140774072107901927159461085970431), (Int.negSucc 16086754765977976543222760359866662911), (Int.ofNat 25061008662186304542663622613830467584), (Int.ofNat 65431380734197667158258755186253103104), (Int.ofNat 104984326414716260376915667584435617792), (Int.ofNat 143685406700216510417469184620170838016), (Int.ofNat 181505595952887713831021392537386483712), (Int.ofNat 218421061467459912169345679237039783936), (Int.ofNat 254412912295645801059799717794610675712), (Int.ofNat 289466924060116607320645328171631116288), (Int.ofNat 323573246063459524216859647319939743744), (Int.ofNat 356726096522195319870936012316087418880), (Int.ofNat 388923451185244375732612654434822914048), (Int.ofNat 420166730036061544234832727678734303232), (Int.ofNat 450460486159928135159834438106458619904), (Int.ofNat 479812100288436922167995113848275206144), (Int.ofNat 508231483948279392379710875808061980672), (Int.ofNat 535730793605416424890023910019273064448), (Int.ofNat 562324157693109928145844951013551767552), (Int.ofNat 588027417950541331462171743023219605504), (Int.ofNat 612857886086508792871672614297473646592), (Int.ofNat 636834116411312973716390217342387224576), (Int.ofNat 659975694773551070667188869857275805696), (Int.ofNat 682303043848860826663789946813594730496), (Int.ofNat 703837244618444375629010507664583557120), (Int.ofNat 724599873666608879191233766353369300992), (Int.ofNat 744612855791625449367033561823236325376), (Int.ofNat 763898331297937967148766198694059966464), (Int.ofNat 782478537256049364349107929625558777856), (Int.ofNat 800375701940898593658108154119173701632), (Int.ofNat 817611951640353441259405014249446047744), (Int.ofNat 834209228983973345036189828606645501952), (Int.ofNat 850189221953956811770717918343941062656), (Int.ofNat 865573302736474206623307238397710434304), (Int.ofNat 880382475593869608883903071897767641088), (Int.ofNat 894637332974115689128563073756363227136), (Int.ofNat 908358019085665993286428062036353089536), (Int.ofNat 921564200227746021087012969443888201728), (Int.ofNat 934275041190883287143359972788959969280), (Int.ofNat 946509187088899304399797578565853118464), (Int.ofNat 958284750028152271087323132701926490112), (Int.ofNat 969619300064385083743899912419510583296), (Int.ofNat 980529859937147380114092126952482668544), (Int.negSucc 10757276391602525192168017363791249407)], 23)]⟩
-- subcell a ∈ [3287/4000, 1013/1200]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(Int.ofNat 15158611942570824040), (Int.ofNat 15572126455556479823)⟩, [(Int.negSucc 24560334645084815359), (Int.negSucc 23515082078094884863), (Int.negSucc 22444896095469305855), (Int.negSucc 21351901276902785023), (Int.negSucc 20238337857875345407), (Int.negSucc 19106542879443517439), (Int.negSucc 17958930325593653247), (Int.negSucc 16797970599119945727), (Int.negSucc 15626169694136827903), (Int.negSucc 14446048420231643135), (Int.negSucc 13260122021116772351), (Int.negSucc 12070880508041494527), (Int.negSucc 10880769999450931199), (Int.negSucc 9692175322056753151), (Int.negSucc 8507404087816355839), (Int.negSucc 7328672417528676351), (Int.negSucc 6158092436791885823), (Int.negSucc 4997661624652267519), (Int.negSucc 3849254052021927935), (Int.negSucc 2714613506207907839), (Int.negSucc 1595348461253820415), (Int.negSucc 492928821129904127), (Int.ofNat 591315664036167680), (Int.ofNat 1656195430792298496), (Int.ofNat 2700659722704388096), (Int.ofNat 3723793948431351808), (Int.ofNat 4724815934450040832), (Int.ofNat 5703071231494848512), (Int.ofNat 6658027632266838016), (Int.ofNat 7589269053689036800), (Int.ofNat 8496488928679821312), (Int.ofNat 9379483243625054208), (Int.ofNat 10238143346287575040), (Int.ofNat 11072448636829827072), (Int.ofNat 11882459242042490880), (Int.ofNat 12668308760238751744), (Int.ofNat 13430197151019827200), (Int.ofNat 14168383832960532480), (Int.ofNat 14883181039663972352), (Int.ofNat 15574947474685558784), (Int.ofNat 16244082295810555904), (Int.ofNat 16891019450042548224), (Int.ofNat 17516222373597020160), (Int.ofNat 18120179063359275008), (Int.ofNat 18703397521366974464), (Int.ofNat 19266401568391430144), (Int.ofNat 19809727018698801152), (Int.ofNat 20333918204834349056), (Int.ofNat 20839524838638878720), (Int.ofNat 21327099192877776896), (Int.ofNat 21797193586084675584), (Int.ofNat 22250358152752005120), (Int.ofNat 22687138880094732288), (Int.ofNat 23108075892865236992), (Int.ofNat 23513701967093301248), (Int.ofNat 23904541255051247616), (Int.ofNat 24281108203039621120), (Int.ofNat 24643906645367193600), (Int.ofNat 24993429057949401088), (Int.ofNat 25330155956073398272), (Int.ofNat 25654555421918101504), (Int.ofNat 25967082748021571584), (Int.ofNat 26268180184079269888), (Int.ofNat 26558276775463354368)], [(Int.negSucc 23621402766975434751), (Int.negSucc 22618625596517777407), (Int.negSucc 21555329242687864831), (Int.negSucc 20436857697941323775), (Int.negSucc 19268829959929462783), (Int.negSucc 18057093079789207551), (Int.negSucc 16807672874742579199), (Int.negSucc 15526723172689772543), (Int.negSucc 14220474469297684479), (Int.negSucc 12895182868455620607), (Int.negSucc 11557080140764676095), (Int.negSucc 10212325678758494207), (Int.negSucc 8866961051451654143), (Int.negSucc 7526867770349191167), (Int.negSucc 6197728777330491391), (Int.negSucc 4884994055685013503), (Int.negSucc 3593850654143021055), (Int.negSucc 2329197302964551679), (Int.negSucc 1095623694765522943), (Int.ofNat 102605595722383360), (Int.ofNat 1261562668402081792), (Int.ofNat 2377663523321806848), (Int.ofNat 3447671212929449984), (Int.ofNat 4468695230375264256), (Int.ofNat 5438187481973391360), (Int.ofNat 6353935218558107648), (Int.ofNat 7214051314295111680), (Int.ofNat 8016962285903806464), (Int.ofNat 8761394439441612800), (Int.ofNat 9446358519067443200), (Int.ofNat 10071133212169469952), (Int.ofNat 10635247841250902016), (Int.ofNat 11138464544731430912), (Int.ofNat 11574894545665523712), (Int.ofNat 11925857129786769408), (Int.ofNat 12215937251648995328), (Int.ofNat 12445702999261577216), (Int.ofNat 12615864471345168384), (Int.ofNat 12727257440500842496), (Int.ofNat 12780827797559967744), (Int.ofNat 12777616844408225792), (Int.ofNat 12718747481404342272), (Int.ofNat 12605411317294039040), (Int.ofNat 12438856712658616320), (Int.ofNat 12220377754834567168), (Int.ofNat 11951304150127476736), (Int.ofNat 11632992010268311552), (Int.ofNat 11266815501906477056), (Int.ofNat 10854159322615644160), (Int.ofNat 10396411962106839040), (Int.ofNat 9894959704658935808), (Int.ofNat 9351181326662762496), (Int.ofNat 8766443442302615552), (Int.ofNat 8142096450600304640), (Int.ofNat 7479471036744859648), (Int.ofNat 6779875183063728128), (Int.ofNat 6044591645024845824), (Int.ofNat 5274875850611752960), (Int.ofNat 4471954182907101184), (Int.ofNat 3637022608068706304), (Int.ofNat 2771245613331775488), (Int.ofNat 1875755421633871872), (Int.ofNat 951651452445523968), (Int.ofNat 0)], [((Int.ofNat 8565908211985547264), (Int.ofNat 8870766172392390656)), ((Int.ofNat 8557909189026906112), (Int.ofNat 8867922582171549696)), ((Int.ofNat 8544586600946860032), (Int.ofNat 8859395281926488064)), ((Int.ofNat 8525954074032472064), (Int.ofNat 8845194661065654272)), ((Int.ofNat 8502030587677114368), (Int.ofNat 8825337963094212608)), ((Int.ofNat 8472840378364461056), (Int.ofNat 8799849178340524032)), ((Int.ofNat 8438412818268553216), (Int.ofNat 8768758896048209920)), ((Int.ofNat 8398782269594009600), (Int.ofNat 8732104117863841792)), ((Int.ofNat 8353987916585762816), (Int.ofNat 8689928035421388800)), ((Int.ofNat 8304073577120923648), (Int.ofNat 8642279775160762368)), ((Int.ofNat 8249087495577272320), (Int.ofNat 8589214113584906240)), ((Int.ofNat 8189082119545290752), (Int.ofNat 8530791167065849856)), ((Int.ofNat 8124113862564773888), (Int.ofNat 8467076059890712576)), ((Int.ofNat 8054242855184498688), (Int.ofNat 8398138574658076672)), ((Int.ofNat 7979532686727315456), (Int.ofNat 8324052789302919168)), ((Int.ofNat 7900050140344352768), (Int.ofNat 8244896704407535616)), ((Int.ofNat 7815864923304493056), (Int.ofNat 8160751865328304128)), ((Int.ofNat 7727049395069255680), (Int.ofNat 8071702982292406272)), ((Int.ofNat 7633678295216685056), (Int.ofNat 7977837552356818944)), ((Int.ofNat 7535828473059737600), (Int.ofNat 7879245486450802688)), ((Int.ofNat 7433578621005987840), (Int.ofNat 7776018744253349888)), ((Int.ofNat 7327009013151825920), (Int.ofNat 7668250979690610688)), ((Int.ofNat 7216201250738536448), (Int.ofNat 7556037199100116992)), ((Int.ofNat 7101238015845990400), (Int.ofNat 7439473434209288192)), ((Int.ofNat 6982202834196365312), (Int.ofNat 7318656431287173120)), ((Int.ofNat 6859179848326184960), (Int.ofNat 7193683357660610560)), ((Int.ofNat 6732253601747435520), (Int.ofNat 7064651526685327360)), ((Int.ofNat 6601508834668183552), (Int.ofNat 6931658141457186816)), ((Int.ofNat 6467030291859898368), (Int.ofNat 6794800057850789888)), ((Int.ofNat 6328902542805696512), (Int.ofNat 6654173566868652032)), ((Int.ofNat 6187209814381166592), (Int.ofNat 6509874196015742976)), ((Int.ofNat 6042035836017442816), (Int.ofNat 6361996529598726144)), ((Int.ofNat 5893463697413636096), (Int.ofNat 6210634047228477440)), ((Int.ofNat 5741575718362415104), (Int.ofNat 6055878980039344128)), ((Int.ofNat 5586453330655182848), (Int.ofNat 5897822183870169088)), ((Int.ofNat 5428176971563532288), (Int.ofNat 5736553028501110784)), ((Int.ofNat 5266825988544659456), (Int.ofNat 5572159302057066496)), ((Int.ofNat 5102478554734526464), (Int.ofNat 5404727129923387392)), ((Int.ofNat 4935211594708680704), (Int.ofNat 5234340906781376512)), ((Int.ofNat 4765100719940304896), (Int.ofNat 5061083241226698752)), ((Int.ofNat 4592220173536067584), (Int.ofNat 4885034911678857216)), ((Int.ofNat 4416642783528353792), (Int.ofNat 4706274832977756160)), ((Int.ofNat 4238439924270891008), (Int.ofNat 4524880032425836544)), ((Int.ofNat 4057681485484785664), (Int.ofNat 4340925634688581632)), ((Int.ofNat 3874435848049000448), (Int.ofNat 4154484854529982464)), ((Int.ofNat 3688769866417831936), (Int.ofNat 3965628996594434048)), ((Int.ofNat 3500748856843304960), (Int.ofNat 3774427461580750848)), ((Int.ofNat 3310436591066939392), (Int.ofNat 3580947758036549632)), ((Int.ofNat 3117895294876909568), (Int.ofNat 3385255519068356608)), ((Int.ofNat 2923185651111165952), (Int.ofNat 3187414523464122368)), ((Int.ofNat 2726366806737420288), (Int.ofNat 2987486720489947136)), ((Int.ofNat 2527496383439568896), (Int.ofNat 2785532258059026432)), ((Int.ofNat 2326630491509227520), (Int.ofNat 2581609513568174080)), ((Int.ofNat 2123823746455175168), (Int.ofNat 2375775127133487104)), ((Int.ofNat 1919129288230043648), (Int.ofNat 2168084036654727168)), ((Int.ofNat 1712598802503827456), (Int.ofNat 1958589514624532480)), ((Int.ofNat 1504282543950659584), (Int.ofNat 1747343205994594304)), ((Int.ofNat 1294229361028759552), (Int.ofNat 1534395167048466432)), ((Int.ofNat 1082486722236776448), (Int.ofNat 1319793905130012672)), ((Int.ofNat 869100743376764928), (Int.ofNat 1103586418472517632)), ((Int.ofNat 654116215773462528), (Int.ofNat 885818236682108928)), ((Int.ofNat 437576635382759424), (Int.ofNat 666533460919189504)), ((Int.ofNat 219524232118272000), (Int.ofNat 445774804314750976)), ((Int.ofNat 0), (Int.ofNat 223583631833038848))], [(Int.ofNat 403978112573898752), (Int.ofNat 297621510686769152)], [(0, 8, 49), (8, 8, 52), (16, 8, 53), (24, 8, 51), (32, 8, 47), (40, 8, 39), (48, 8, 32), (56, 6, 26)], [25, 23], [([(Int.negSucc 435737971504410505653548516056584159231), (Int.negSucc 417239997678019482183865455716574691327), (Int.negSucc 397625641964410567876282371411135168511), (Int.negSucc 376993483624744544072238285806440022015), (Int.negSucc 355447174870645874545323244796399058943), (Int.negSucc 333094574758023320074249688453881004031), (Int.negSucc 310046839995006455707806044255367987199), (Int.negSucc 286417488669943828662116806887267631103), (Int.negSucc 262321453141855042294041001447842119679), (Int.negSucc 237874138158084655957088857410689302527), (Int.negSucc 213190499596037139351773862407633371135), (Int.negSucc 188384158193430127218310215623013040127), (Int.negSucc 163566561227679215669944468855748296703), (Int.negSucc 138846203436284368508517532741547327487), (Int.negSucc 114327916593680387317038073949267689471), (Int.negSucc 90112235146813910236198657110745022463), (Int.negSucc 66294843256109969098392038773406826495), (Int.negSucc 42966106544961614742443531875259514879), (Int.negSucc 20210689898431673055126278458000277503), (Int.ofNat 1892739164821313365769285080459509760), (Int.ofNat 23271723676959310507487188089277775872), (Int.ofNat 43860150508111912740272053641038266368), (Int.ofNat 63598308515205353140072716162138374144), (Int.ofNat 82432877258139045402301015727271837696), (Int.ofNat 100316852704814126129734599988488437760), (Int.ofNat 117209416837671176864127188775540359168), (Int.ofNat 133075758329409953323878093033444474880), (Int.ofNat 147886851536649021883305187769082445824), (Int.ofNat 161619200953201389930880144899886284800), (Int.ofNat 174254558029743094289383824735548211200), (Int.ofNat 185779616897126610154253712766305042432), (Int.ofNat 196185695088027378961871840154910457856), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 49), ([(Int.negSucc 435737971504510503978636719589498552319), (Int.negSucc 417239997678019482183865455716574691327), (Int.negSucc 398206850053102336708958685569400963071), (Int.negSucc 378815447126822233744757059183588671487), (Int.negSucc 359059125710177785013006559453743415295), (Int.negSucc 338979348492664515171602020806458081279), (Int.negSucc 318618943249256083003548627686838501375), (Int.negSucc 298021738711030308474551403485788635135), (Int.negSucc 262321453141855042294041001447842119679), (Int.negSucc 237874138158084655957088857410689302527), (Int.negSucc 213190499596037139351773862407633371135), (Int.negSucc 188384158193430127218310215623013040127), (Int.negSucc 163566561227679215669944468855748296703), (Int.negSucc 138846203436284368508517532741547327487), (Int.negSucc 114327916593680387317038073949267689471), (Int.negSucc 90112235146813910236198657110745022463), (Int.negSucc 66294843256109969098392038773406826495), (Int.negSucc 42966106544961614742443531875259514879), (Int.negSucc 20210689898431673055126278458000277503), (Int.ofNat 1892739164821313365769285080459509760), (Int.ofNat 23271723676959310507487188089277775872), (Int.ofNat 43860150508111912740272053641038266368), (Int.ofNat 63598308515205353140072716162138374144), (Int.ofNat 82432877258139045402301015727271837696), (Int.ofNat 100316852704814126129734599988488437760), (Int.ofNat 117209416837671176864127188775540359168), (Int.ofNat 133075758329409953323878093033444474880), (Int.ofNat 147886851536649021883305187769082445824), (Int.ofNat 161619200953201389930880144899886284800), (Int.ofNat 174254558029743094289383824735548211200), (Int.ofNat 185779616897126610154253712766305042432), (Int.ofNat 196185695088027378961871840154910457856), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 49), ([(Int.negSucc 388055750319613130229366808327969832959), (Int.negSucc 371540654942524939412932493459119407103), (Int.negSucc 354631609098053410382685735141104418815), (Int.negSucc 337362181358429223804010623699846692863), (Int.negSucc 319767767668889100508194645820401778687), (Int.negSucc 301885293512486308002823014260240547839), (Int.negSucc 283752900078281186585822340918361980927), (Int.negSucc 265409619978155677595736747190893150207), (Int.negSucc 262321453141855042294041001447842119679), (Int.negSucc 237874138158084655957088857410689302527), (Int.negSucc 213190499596037139351773862407633371135), (Int.negSucc 190721122503266242173753937639147307007), (Int.negSucc 171917257122433904433945309277795123199), (Int.negSucc 153137342026513050452989151361967849471), (Int.negSucc 134417837715839444788431789618353930239), (Int.negSucc 115793759121270413402747081402374684671), (Int.negSucc 66294843256109969098392038773406826495), (Int.negSucc 42966106544961614742443531875259514879), (Int.negSucc 20210689898431673055126278458000277503), (Int.ofNat 1892739164821313365769285080459509760), (Int.ofNat 23271723676959310507487188089277775872), (Int.ofNat 43860150508111912740272053641038266368), (Int.ofNat 63598308515205353140072716162138374144), (Int.ofNat 82432877258139045402301015727271837696), (Int.ofNat 100316852704814126129734599988488437760), (Int.ofNat 117209416837671176864127188775540359168), (Int.ofNat 133075758329409953323878093033444474880), (Int.ofNat 147886851536649021883305187769082445824), (Int.ofNat 161619200953201389930880144899886284800), (Int.ofNat 174254558029743094289383824735548211200), (Int.ofNat 185779616897126610154253712766305042432), (Int.ofNat 196185695088027378961871840154910457856), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 52), ([(Int.negSucc 426855081183307523786706667685543935999), (Int.negSucc 408688742011343583177121344117958246399), (Int.negSucc 390089063664277570543677138382985625599), (Int.negSucc 371092971031414523212856560275842662399), (Int.negSucc 351739399082962037000424751262125260799), (Int.negSucc 332068965256114261153969357763641343999), (Int.negSucc 312123624245111314954099053019581644799), (Int.negSucc 291946311294953278765248238932774092799), (Int.negSucc 271580580222663377649897147172546150399), (Int.negSucc 251070242336051639780370051166214553599), (Int.negSucc 230459012208822337953379319362564915199), (Int.negSucc 209790165878102720188786576418720972799), (Int.negSucc 189106216530401232509761641114501119999), (Int.negSucc 168448612110720614409981050125234995199), (Int.negSucc 147857458582747754690464006415581183999), (Int.negSucc 127371271807003781046603672427115315199), (Int.negSucc 66294843256109969098392038773406826495), (Int.negSucc 42966106544961614742443531875259514879), (Int.negSucc 20210689898431673055126278458000277503), (Int.ofNat 1892739164821313365769285080459509760), (Int.ofNat 23271723676959310507487188089277775872), (Int.ofNat 43860150508111912740272053641038266368), (Int.ofNat 63598308515205353140072716162138374144), (Int.ofNat 82432877258139045402301015727271837696), (Int.ofNat 100316852704814126129734599988488437760), (Int.ofNat 117209416837671176864127188775540359168), (Int.ofNat 133075758329409953323878093033444474880), (Int.ofNat 147886851536649021883305187769082445824), (Int.ofNat 161619200953201389930880144899886284800), (Int.ofNat 174254558029743094289383824735548211200), (Int.ofNat 185779616897126610154253712766305042432), (Int.ofNat 196185695088027378961871840154910457856), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 52), ([(Int.negSucc 348817564127151262128434142760665087999), (Int.negSucc 333972389597412257733130455688098611199), (Int.negSucc 318773098829719741272107664177679564799), (Int.negSucc 303249866116265203947617970447135539199), (Int.negSucc 287434508347759018964528783463704166399), (Int.negSucc 271360217293791639886882109392945151999), (Int.negSucc 255061277504070121074293855337473638399), (Int.negSucc 238572774815067612029496344908818022399), (Int.negSucc 221930300548129908946816526506472243199), (Int.negSucc 205169656441001715249456301818563788799), (Int.negSucc 188326565182221985025633495937554841599), (Int.negSucc 171436391096877246337996618184681062399), (Int.negSucc 154533875123555017457466122132520959999), (Int.negSucc 137652887706467541496060789403523481599), (Int.negSucc 120826202649130173233977303207247871999), (Int.negSucc 104085294354073150746855946396998041599), (Int.negSucc 87460160234480422681533883130000179199), (Int.negSucc 70979169438630634051755988920303615999), (Int.negSucc 54668938413734668495770677326695628799), (Int.negSucc 38554233257225141225973536073449471999), (Int.negSucc 22657898283154067169915636550520012799), (Int.negSucc 7000809767427646995236483930416742399), (Int.ofNat 8398146545637699278549156620140544000), (Int.ofNat 23522075909625394167993348723100876800), (Int.ofNat 100316852704814126129734599988488437760), (Int.ofNat 117209416837671176864127188775540359168), (Int.ofNat 133075758329409953323878093033444474880), (Int.ofNat 147886851536649021883305187769082445824), (Int.ofNat 161619200953201389930880144899886284800), (Int.ofNat 174254558029743094289383824735548211200), (Int.ofNat 185779616897126610154253712766305042432), (Int.ofNat 196185695088027378961871840154910457856), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 53), ([(Int.negSucc 400861593535926558562686812385611612159), (Int.negSucc 383801499864322011634691280873071837183), (Int.negSucc 366334455356402215710562153299638747135), (Int.negSucc 348495136347580403276315450276151558143), (Int.negSucc 330320106849601319676908678253744488447), (Int.negSucc 311847510886787824019540677436783984639), (Int.negSucc 293116748307778907872272175863838015487), (Int.negSucc 274168139800996215096376988139276730367), (Int.negSucc 255042586958727467796331317915417575423), (Int.negSucc 235781233184056765567552751595543330815), (Int.negSucc 216425131036619244303361552026395738111), (Int.negSucc 197014921244309387732296109137663623167), (Int.negSucc 177590528138454874946049972892807987199), (Int.negSucc 158190875677127210177119179980157222911), (Int.negSucc 138853627557497931158755651456377815039), (Int.negSucc 119614954203454475275999600969475162111), (Int.negSucc 100509328680827008045358833905847762943), (Int.negSucc 81569352851321350164078901582752645119), (Int.negSucc 62825614370320962839214252655814639615), (Int.negSucc 44306574468863183606081462740231127039), (Int.negSucc 26038485862051509367350306276686954495), (Int.negSucc 8045339593019894173268639738933280767), (Int.ofNat 9651160816562000390933716381288366080), (Int.ofNat 27031599902372928351145089893689982976), (Int.ofNat 100316852704814126129734599988488437760), (Int.ofNat 117209416837671176864127188775540359168), (Int.ofNat 133075758329409953323878093033444474880), (Int.ofNat 147886851536649021883305187769082445824), (Int.ofNat 161619200953201389930880144899886284800), (Int.ofNat 174254558029743094289383824735548211200), (Int.ofNat 185779616897126610154253712766305042432), (Int.ofNat 196185695088027378961871840154910457856), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 53), ([(Int.negSucc 296788844140366394125351761397436907519), (Int.negSucc 284157937205481628412990186022447874047), (Int.negSucc 271225733089027050825458090303387860991), (Int.negSucc 258017905364306446976870600786122375167), (Int.negSucc 244561525197422650758829589777776377855), (Int.negSucc 230884833560003264044426446594197422079), (Int.negSucc 217017001207554510431599891024745332735), (Int.negSucc 202987880664500212122569935166526980095), (Int.negSucc 188827754543328875372184745423906275327), (Int.negSucc 174567084487765510026793225849197821951), (Int.negSucc 160236264883103162319979788493299646463), (Int.negSucc 145865385203742292521667319434833821695), (Int.negSucc 131484004520292035806018451787900518399), (Int.negSucc 117120941249661605201944663517575512063), (Int.negSucc 102804080740135412112698621553415290879), (Int.negSucc 88560202754281699521865956296662974463), (Int.negSucc 74414830369209106991828682717442080767), (Int.negSucc 60392101264876309373295834572668272639), (Int.negSucc 46514661848503677354576374825905815551), (Int.negSucc 32803584170890276279530507268396154879), (Int.negSucc 19278305147661735630091922589626662911), (Int.negSucc 5956587203745425638696793675604688895), (Int.ofNat 7145500865009951465981362340374773760), (Int.ofNat 20013584288590828195600506905765609472), (Int.ofNat 32634965650937685642211103839902236672), (Int.ofNat 44998592964734234125047586092436422656), (Int.ofNat 57095014389066775507171471350850125824), (Int.ofNat 68916321512104008362042268159085379584), (Int.ofNat 80456083102701199915983374988829786112), (Int.ofNat 91709271183134693139201513580239257600), (Int.ofNat 102672181174817862460419072156116189184), (Int.ofNat 113342347762615401345144465763080339456), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 51), ([(Int.negSucc 359497302209630308806369358503110246399), (Int.negSucc 344197613366189745651081504252871311359), (Int.negSucc 328532966317357592211864196725803581439), (Int.negSucc 312534459200826742970656492112062709759), (Int.negSucc 296234883044204134585731396719786065919), (Int.negSucc 279668445848606884289240470814038425599), (Int.negSucc 262870481852888472579445166286852587519), (Int.negSucc 245877151115644078738431441673880862719), (Int.negSucc 228725134656758428876529138400189480959), (Int.negSucc 211451330354828444686984799396183408639), (Int.negSucc 194092554618997868776625210225307156479), (Int.negSucc 176685254522953727117679941282137374719), (Int.negSucc 159265234667676177529126538799218687999), (Int.negSucc 141867402507866969659372726263459348479), (Int.negSucc 124525535281711918380798767867206041599), (Int.negSucc 107272071042686324068164144778948116479), (Int.negSucc 90137925633975669625514525573523701759), (Int.negSucc 73152336781316839810872163397586124799), (Int.negSucc 56342735846976987475233471539592560639), (Int.negSucc 39734647191335054332886366606170521599), (Int.negSucc 23351614552198736611965908033564835839), (Int.negSucc 7215153373858354880604887323477278719), (Int.ofNat 8655272375038287943944976291017523200), (Int.ofNat 24242250682072971244424792414135255040), (Int.ofNat 39530401296577407058675198686438359040), (Int.ofNat 54506337058950737596101655305042001920), (Int.ofNat 69158609050621811833302248603705671680), (Int.ofNat 83477637892937263129700397166236794880), (Int.ofNat 97455633501154807444075922883178659840), (Int.ofNat 111086505537099975046365978015301632000), (Int.ofNat 124365766682485675639388198478419066880), (Int.ofNat 137290430726213556398324677150160977920), (Int.ofNat 205468404830748482070217875665601953792), (Int.ofNat 213519117364068512504683517121335918592), (Int.ofNat 219993234332800891529467042752865763328), (Int.ofNat 225344268101663852061050834243758850048), (Int.ofNat 229582698044777691561261939688321581056), (Int.ofNat 232721623171509370247618937952659308544), (Int.ofNat 234776460765134712548749922850398273536), (Int.ofNat 235764659431741635861279577281663074304), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 51), ([(Int.negSucc 234064936598536932804179836116528005119), (Int.negSucc 224103469079570593647086183612350988287), (Int.negSucc 213904381087012255331275164356236541951), (Int.negSucc 203487920293327552641090345460205355007), (Int.negSucc 192875436593913872781392975593667035135), (Int.negSucc 182089202460813222176815433128586772479), (Int.negSucc 171152223647688182611920143135241404415), (Int.negSucc 160088043590805056305900633382585368575), (Int.negSucc 148920544918881545197706689496081235967), (Int.negSucc 137673751455076613822603788557811187711), (Int.negSucc 126371633978639645550976075036606070783), (Int.negSucc 115037922798363837795899500615671218175), (Int.negSucc 103695929915777006338146321438238310399), (Int.negSucc 92368383209840581823242116133378064383), (Int.negSucc 81077274687353620138335964610460385279), (Int.negSucc 69843724425945100886831735364370038783), (Int.negSucc 58687861408031923323288576458760388607), (Int.negSucc 47628722011297107557488376653115555839), (Int.negSucc 36684166509045649285327687043159949311), (Int.negSucc 25870813545581953965009518191737569279), (Int.negSucc 15203992202552474549443025479739113471), (Int.negSucc 4697710960890863873243650271138021375), (Int.ofNat 5635357392821444135894523021161922560), (Int.ofNat 15783876079260449950518092117764472832), (Int.ofNat 25737831177944927800787159022705836032), (Int.ofNat 35488506449159170207695843153921703936), (Int.ofNat 45028447621666627988009493339459026944), (Int.ofNat 54351417662133887781077271165223829504), (Int.ofNat 63452344527794306820443857737767452672), (Int.ofNat 72327262863108611412685094729128345600), (Int.ofNat 80973251022034092786100308248157487104), (Int.ofNat 89388364713731543977770749624095604736), (Int.ofNat 97571568460493932236668967988158791680), (Int.ofNat 105522665941719713050704954165269889024), (Int.ofNat 113242230177836005845303891868998696960), (Int.ofNat 120731534387679494596578184659623477248), (Int.ofNat 127992484226529620618649903418467942400), (Int.ofNat 135027552005661619811221775971422044160), (Int.ofNat 141839713374209380345123448970788470784), (Int.ofNat 148432386849313179651889665362182012928), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 47), ([(Int.negSucc 305070501116177795725553698232650956799), (Int.negSucc 292087138755176541174992727957642936319), (Int.negSucc 278794071754054371587377803665111777279), (Int.negSucc 265217690086787278244111183158307717119), (Int.negSucc 251385820318867341792864697867871191039), (Int.negSucc 237327491463805479661295526338573107199), (Int.negSucc 223072688263871897550141878060701450239), (Int.negSucc 208652096254474560989582385337744752639), (Int.negSucc 194096843060351973811768025874452971519), (Int.negSucc 179438240333203605296732042845413703679), (Int.negSucc 164707530589503836131103709264095477759), (Int.negSucc 149935642926538174162768429799062896639), (Int.negSucc 135152961237304270182555833132384255999), (Int.negSucc 120389108093746609195400937277761781759), (Int.negSucc 105672746962645974740802201304904499199), (Int.negSucc 91031404874575666526261039286986997759), (Int.negSucc 76491317107839733494225243227679621119), (Int.negSucc 62077294885185120258902088826329497599), (Int.negSucc 47812616543839125083235267821363527679), (Int.negSucc 33718942133442212472460070742078259199), (Int.negSucc 19816250941313077033537031261734830079), (Int.negSucc 6122801038739157404713248837221744639), (Int.ofNat 7344890391445077443919769237874278400), (Int.ofNat 20572047462685769033623229688163860480), (Int.ofNat 33545618447612982890147425961881108480), (Int.ofNat 46254242961982237378849788505662423040), (Int.ofNat 58688205418766115321867520482381660160), (Int.ofNat 70839376728182295977688156850419138560), (Int.ofNat 82701146200688858160146238597580718080), (Int.ofNat 94268345556837159331148046568259584000), (Int.ofNat 105537166844717418083193035634046402560), (Int.ofNat 116505075956533515372903536962610135040), (Int.ofNat 127170723293718618757208411057894195200), (Int.ofNat 137533852980167733755119777978106511360), (Int.ofNat 147595211866867563097082400094971494400), (Int.ofNat 157356459414283148369471903510529310720), (Int.ofNat 166820079374229273288273963815796736000), (Int.ofNat 175989294054372399789259113284134502400), (Int.ofNat 184867981792004790463193662814431477760), (Int.ofNat 193460598140154652260561880247875665920), (Int.ofNat 235705427800718781001600407990406479872), (Int.ofNat 234619479727603836351405734864514711552), (Int.ofNat 232528796513965127029881284067999088640), (Int.ofNat 229456406347957605555000440226179973120), (Int.ofNat 225426180927486587785897714210714943488), (Int.ofNat 220462649004464400847283843452031205376), (Int.ofNat 214590826424927539541374400351313068032), (Int.ofNat 207836062089372212979630080963951722496), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 47), ([(Int.negSucc 162610860995875649869362702177261322239), (Int.negSucc 155690376306535423441710853470212325375), (Int.negSucc 148604810634274134242413732369325359103), (Int.negSucc 141368230551815771965552618513226530815), (Int.negSucc 133995468374171685973407564322803023871), (Int.negSucc 126501997353798604429389050791549992959), (Int.negSucc 118903800172533866773021597510959890431), (Int.negSucc 111217233053986613349288596300210634751), (Int.negSucc 103458887867383679105371560977404788735), (Int.negSucc 95645454573319171663042512133369626623), (Int.negSucc 87793586281434924767634599868490579967), (Int.negSucc 79919769040434501267860845604951293951), (Int.negSucc 72040198290331529363517249736723660799), (Int.negSucc 64170663666345346672502536154977927167), (Int.negSucc 56326443574599444236298565815170498559), (Int.negSucc 48522210669859873726507471539135315967), (Int.negSucc 40771949067856864894524866503183958015), (Int.negSucc 33088883824039828959809558638420295679), (Int.negSucc 25485422924252148999190780805407309823), (Int.negSucc 17973111763110356689424638032803266559), (Int.negSucc 10562599843273968999387416304648454143), (Int.negSucc 3263619212519849890477720366693220351), (Int.ofNat 3915026022192749092628472421018501120), (Int.ofNat 10965459912105395554646163351209508864), (Int.ofNat 17880725532122600698199882141756555264), (Int.ofNat 24654767488961565159276961143531241472), (Int.ofNat 31282407110919097875321762599338508288), (Int.ofNat 37759311372403476525791318005050769408), (Int.ofNat 44081956596381834331318770349107052544), (Int.ofNat 50247587949568304028887816560915251200), (Int.ofNat 56254175690193639195213971986587844608), (Int.ofNat 62100369069991207680248347865301123072), (Int.ofNat 67785448716277815023767248740663951360), (Int.ofNat 73309278240141425518103617967329640448), (Int.ofNat 78672255733437983966125790515345489920), (Int.ofNat 83875265733656437111162641041164599296), (Int.ofNat 88919632147957996322212949225426124800), (Int.ofNat 93807072553827603160073966568414904320), (Int.ofNat 98539654210354615016588332451095379968), (Int.ofNat 103119752048289395064444904080362438656), (Int.ofNat 107550008840707838522264412046791540736), (Int.ofNat 111833297695688445439715373872490479616), (Int.ofNat 115972686965641946204108111885044285440), (Int.ofNat 119971407616059210270294834149192630272), (Int.ofNat 123832823064007861326005649006999371776), (Int.ofNat 127560401460384921133067935711699664896), (Int.ofNat 131157690363495807247462846424487559168), (Int.ofNat 134628293730091604660516101765048827904), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 39), ([(Int.negSucc 239956184367510155981559317598327275519), (Int.negSucc 229743993804974648169424950453231157247), (Int.negSucc 219288202030744055424552604005713313791), (Int.negSucc 208609566336780950105026085216078266367), (Int.negSucc 197729973980145920597856398693426528255), (Int.negSucc 186672258015141322907121995437131694079), (Int.negSucc 175460003233866284719358043838413275135), (Int.negSucc 164117345644111888626147457229962346495), (Int.negSucc 152668768983353068754288510115961110527), (Int.negSucc 141138901737269559278026344460820938751), (Int.negSucc 129552318012554083332470411923568984063), (Int.negSucc 117933345392973042684506363191514628095), (Int.negSucc 106305882626531477946445407766079078399), (Int.negSucc 94693229636719021253889280621531889663), (Int.negSucc 83117931953484641379281522169615482879), (Int.negSucc 71601641231770948954959263000967512063), (Int.negSucc 60164993086147777158554394491741011967), (Int.negSucc 48827503026368007455065732033428848639), (Int.negSucc 37607480856096843988636997731171172351), (Int.negSucc 26521963499081159980021802546893946879), (Int.negSucc 15586665859036114758482390745939443711), (Int.negSucc 4815949000384568837122842597361975295), (Int.ofNat 5777195325278490377829321189107957760), (Int.ofNat 16181144999966765524384748574471094272), (Int.ofNat 26385634059951755045142504699668201472), (Int.ofNat 36381726883971223323585448286990893056), (Int.ofNat 46161781582090024882137358324595687424), (Int.ofNat 55719404139287337513277373622396125184), (Int.ofNat 65049394853092047756467428001329446912), (Int.ofNat 74147688562789816334452037703539097600), (Int.ofNat 83011290086587638140520458566483574784), (Int.ofNat 91638206197230475765266819070983929856), (Int.ofNat 100027375354774807610003857134090977280), (Int.ofNat 108178596297369354537428404127718703104), (Int.ofNat 116092456467957320188971094385004380160), (Int.ofNat 123770261131386807561812450576493969408), (Int.ofNat 131213963906923562746919661307586150400), (Int.ofNat 138426099332157006508024810794500751360), (Int.ofNat 145409717951190670988538101036759384064), (Int.ofNat 152168324322806817778787954271021170688), (Int.ofNat 158705818246438014234332013976803606528), (Int.ofNat 165026439414608917897797566865780768768), (Int.ofNat 171134715631503484165095581543426949120), (Int.ofNat 177035414660764707324206738655418515456), (Int.ofNat 182733499717770950140363995005948264448), (Int.ofNat 188234088568032852195427994099628638208), (Int.ofNat 193542416154343139110001731129168625664), (Int.ofNat 198663800643676142426850915914656776192), (Int.ofNat 200223899159559415053240459340608962560), (Int.ofNat 191779950749837424562199648325483888640), (Int.ofNat 182529789291512039251407096615406665728), (Int.ofNat 172498848719799736764737273224060993536), (Int.ofNat 161712338616805735017312046921948332032), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 39), ([(Int.negSucc 84123999404531041793337888294117048319), (Int.negSucc 80543802815449028482904144191284051967), (Int.negSucc 76878204350847131473443636015028764671), (Int.negSucc 73134481116007308007342045971913637887), (Int.negSucc 69320306360130386175357652116067844095), (Int.negSucc 65443684910645998572630097934973665279), (Int.negSucc 61512885139722725339506621803371954175), (Int.negSucc 57536368665094640201990431901992615935), (Int.negSucc 53522719011800662432983654253564264447), (Int.negSucc 49480570450802040844046501527821484031), (Int.negSucc 45418538188838433152581527994078593023), (Int.negSucc 41345151006477311825977778372960321535), (Int.negSucc 37268787342758472198097812926654054399), (Int.negSucc 33197615700423087319485517064384282623), (Int.negSucc 29139540106420915132636437676115886079), (Int.negSucc 25102151212404882602123546234951041023), (Int.negSucc 21092683465915320863489758968296767487), (Int.negSucc 17117978627397612327265779738466058239), (Int.negSucc 13184455760051518674903664560420421631), (Int.negSucc 9298087679984758693132756188219310079), (Int.negSucc 5464383728639233238063537084948283391), (Int.negSucc 1688378617573394339853226596668276735), (Int.ofNat 2025372996260192640286824828407644160), (Int.ofNat 5672796622974402091221819215264612352), (Int.ofNat 9250293214147707541928956572888727552), (Int.ofNat 12754730113709065034655394376131280896), (Int.ofNat 16183428222780284900113020190965366784), (Int.ofNat 19534145923304212201547038453812690944), (Int.ofNat 22805060300115160908944722685530734592), (Int.ofNat 25994746186454400448867176852068761600), (Int.ofNat 29102153529488179644748376068319084544), (Int.ofNat 32126583542273966310072196190957469696), (Int.ofNat 35067664069429259754624996113624596480), (Int.ofNat 37925324552439797099518014845211377664), (Int.ofNat 40699770937445014250251764367947202560), (Int.ofNat 43391460825067266490486829863590166528), (Int.ofNat 46001079116453742410287563487471206400), (Int.ofNat 48529514371485593641444245975607541760), (Int.ofNat 50977836051952377545995313177924993024), (Int.ofNat 53347272788412998927366852500162347008), (Int.ofNat 55639191775157564636594597694116200448), (Int.ofNat 57855079366423452592422167622910476288), (Int.ofNat 59996522922826013828011033112787025920), (Int.ofNat 62065193930128040388092213514570039296), (Int.ofNat 64062832395692270122316041029228167168), (Int.ofNat 65991232509170052840316303499306467328), (Int.ofNat 67852229540302565639273802637324058624), (Int.ofNat 69647687935620166162818415796600963072), (Int.ofNat 71379490566803423580391060416380272640), (Int.ofNat 73049529077205651549440284488894513152), (Int.ofNat 74659695266945447736267218936144068608), (Int.ofNat 76211873455368716629599536757017149440), (Int.ofNat 77707933756576527257632673967328198656), (Int.ofNat 79149726204577136620205008977032904704), (Int.ofNat 80539075662551759565545437156842930176), (Int.ofNat 81877777455608214646292946535990689792), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 32), ([(Int.negSucc 166286016814878277176437707380631797759), (Int.negSucc 159209122772432218478451443694907162623), (Int.negSucc 151963416764206551016243490360861392895), (Int.negSucc 144563283280475687549212981171987677183), (Int.negSucc 137023889860285149567971302901838512127), (Int.negSucc 129361059465904755048756126279574487039), (Int.negSucc 121591136002559986339060386868722925567), (Int.negSucc 113730845359637570220264080214220341247), (Int.negSucc 105797154397950781118985586438794379263), (Int.negSucc 97807130286635768107186522566086885375), (Int.negSucc 89777802511010810222208515235781804031), (Int.negSucc 81726029719724235358046666642369282047), (Int.negSucc 73668373384709328688159840638546739199), (Int.negSucc 65620980001541500536371506233928056831), (Int.negSucc 57599473282450033104312682344286781439), (Int.negSucc 49618857497765974297956413492305068031), (Int.negSucc 41693432817165672901686820745703849983), (Int.negSucc 33836723194580436549074882134351544319), (Int.negSucc 26061417047806933209381506638650802175), (Int.negSucc 18379320708055645096237456965438013439), (Int.negSucc 10801324366593411664976412989357817855), (Int.negSucc 3337380024475733414901522811110555647), (Int.ofNat 4003509230380013574760411863848058880), (Int.ofNat 11213289445490845856226919403420123136), (Int.ofNat 18284846462821294691016388761916276736), (Int.ofNat 25211988031601162047736644964899094528), (Int.ofNat 31989418437358230694013413889474035712), (Int.ofNat 38612706724115810299768616683508334592), (Int.ofNat 45078249576481872118510085403318419456), (Int.ofNat 51383229899390991653407303284870348800), (Int.ofNat 57525572077033107286911854861868859392), (Int.ofNat 63503894832981771967266440562950012928), (Int.ofNat 69317462536065972633313267564559728640), (Int.ofNat 74966135714858147580743042439736983552), (Int.ofNat 80450321458458287385022884776855470080), (Int.ofNat 85770924295720489429986962950747848704), (Int.ofNat 90929298055331978458482591856276275200), (Int.ofNat 95927199133617038693523955436413255680), (Int.ofNat 100766741511631968164385506595577004032), (Int.ofNat 105450353795758102484565199122117689344), (Int.ofNat 109980738488186530636576992776383627264), (Int.ofNat 114360833631894987910773164616538128384), (Int.ofNat 118593776926895883850054128194090434560), (Int.ofNat 122682872361487740755589252553772105728), (Int.ofNat 126631559369073943082448641427163316224), (Int.ofNat 130443384483968661413720165833825583104), (Int.ofNat 134121975442575317085791521016834424832), (Int.ofNat 137671017654400020596856730734712324096), (Int.ofNat 141094232949528735730305513532445163520), (Int.ofNat 144395360496815575777878703222382657536), (Int.ofNat 147578139774989063679049305039405318144), (Int.ofNat 150646295475702658761807060430403665920), (Int.ofNat 153603524211421975159695384179751518208), (Int.ofNat 150195169447682744604065709047404298240), (Int.ofNat 137971888021555475685908376846931591168), (Int.ofNat 125066622353671288218888549468207054848), (Int.ofNat 111503035105856344411398278866570051584), (Int.ofNat 97304284836825984023021149981360783360), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 32), ([(Int.negSucc 21494057195741664673650043916679905279), (Int.negSucc 20579300992964372402051747575781916671), (Int.negSucc 19642724229942186206991910158244773887), (Int.negSucc 18686186239543930653964977479564132351), (Int.negSucc 17711647571177232868586206304334249983), (Int.negSucc 16721153493966628762252233151736709119), (Int.negSucc 15716816613893349985394039310520418303), (Int.negSucc 14700798912042842727857901227521081343), (Int.negSucc 13675293517360872190520982931444334591), (Int.negSucc 12642506524602778992751402066617827327), (Int.negSucc 11604639157530225709643134284381290495), (Int.negSucc 10563870557632261772727886187272863743), (Int.negSucc 9522341453466815159557661484751257599), (Int.negSucc 8482138933930813533710521703539408895), (Int.negSucc 7445282513176429149635264358194872319), (Int.negSucc 6413711636569263294660398367947882495), (Int.negSucc 5389274737734823016430681731736010751), (Int.negSucc 4373719916993748702640402632498216959), (Int.negSucc 3368687273634416872457909064305737727), (Int.negSucc 2375702888822103650072155258166968319), (Int.negSucc 1396174423877018553272757560455200767), (Int.negSucc 431388270066426995703060826417004543), (Int.ofNat 517491837436136829357635712728432640), (Int.ofNat 1449424848284787537833465991930052608), (Int.ofNat 2363491189549444405328136539794833408), (Int.ofNat 3258890453626543358884152003142877184), (Int.ofNat 4134938118798994536910559411265601536), (Int.ofNat 4991061441651452182627311990840754176), (Int.ofNat 5826794659225526445267789786610925568), (Int.ofNat 6641773635055494621812417601365606400), (Int.ofNat 7435730075957164820940221211608088576), (Int.ofNat 8208485438748844051553615001245712384), (Int.ofNat 8959944636069805356735310321334353920), (Int.ofNat 9690089639904833720600465032196653056), (Int.ofNat 10398973070411453882952498385508106240), (Int.ofNat 11086711846590418697726080320024870912), (Int.ofNat 11753480963740754660376524143303065600), (Int.ofNat 12399507452876708650642980853556183040), (Int.ofNat 13025064566257280709101397462006890496), (Int.ofNat 13630466224472224840076621802563960832), (Int.ofNat 14216061751762866465809498061869678592), (Int.ofNat 14782230918268731468308457547420925952), (Int.ofNat 15329379301709592228027739689115975680), (Int.ofNat 15857933974155745310216987374239350784), (Int.ofNat 16368339515252005896418998956926697472), (Int.ofNat 16861054348459682264238571696907354112), (Int.ofNat 17336547393386326379801347756860112896), (Int.ofNat 17795295024439308024170832040179007488), (Int.ofNat 18237778323734086108283634725746114560), (Int.ofNat 18664480614587643566178375494226935808), (Int.ofNat 19075885260371192857879289363517407232), (Int.ofNat 19472473713085145320506865389152501760), (Int.ofNat 19854723795226475291523911351978164224), (Int.ofNat 20223108198738849459876531481362825216), (Int.ofNat 20578093184307317024346878839885922304), (Int.ofNat 20920137465507380252257409575963066368), (Int.ofNat 21249691261701594342483303258138869760), (Int.ofNat 21567195505133204855144110581664972800), (Int.ofNat 21873081187710378876715908523175706624), (Int.ofNat 22167768833958322664906795888626630656), (Int.ofNat 22451668087526901915956417093689147392), (Int.ofNat 22725177399169955673462827438133215232), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 26), ([(Int.negSucc 85830667758085215420621695507895418879), (Int.negSucc 82177837815128686210666809554540429311), (Int.negSucc 78437873403345777367947840582422888447), (Int.negSucc 74618199262526768493679997333213806591), (Int.negSucc 70726644313163352183134265449658712063), (Int.negSucc 66771375780880046194218552671097323519), (Int.negSucc 62760829782712714803574585558023798783), (Int.negSucc 58703639601738364048867487347715866623), (Int.negSucc 54608562901537227898869407099893317631), (Int.negSucc 50484409121121407267490163007252594687), (Int.negSucc 46339968248515401026693555320327766015), (Int.negSucc 42183942092197764638216357786391937023), (Int.negSucc 38024879069060780455660950598031769599), (Int.negSucc 33871113400608673226393088819426492415), (Int.negSucc 29730709466993096624909061033002270719), (Int.negSucc 25611411915457422717334638832717398015), (Int.negSucc 21520601962629994709681831187937492991), (Int.negSucc 17465260171392091848225465712152412159), (Int.negSucc 13451935831895356889518408176488153087), (Int.negSucc 9486722933947104424652161954841886719), (Int.negSucc 5575242589931586753292175527985020927), (Int.negSucc 1722631653280525196270975459549773823), (Int.ofNat 2066462816303559322409928849033789440), (Int.ofNat 5787883667588426170188331942378733568), (Int.ofNat 9437958836341515080944983112174010368), (Int.ofNat 13013492112630614482105513766513803264), (Int.ofNat 16511750045272558551240389088149241856), (Int.ofNat 19930445539311495404197205390756151296), (Int.ofNat 23267718697131469026040969957608521728), (Int.ofNat 26522115438857124815595060377052774400), (Int.ofNat 29692564408673949765202794953306013696), (Int.ofNat 32778352642976757293356759733936062464), (Int.ofNat 35779100436268710555649449761513144320), (Int.ofNat 38694735798577410842215512766232395776), (Int.ofNat 41525468854181246080180178310439895040), (Int.ofNat 44271766487289969543614127369304932352), (Int.ofNat 46934327494004902932391047848368537600), (Int.ofNat 49514058460894470638516062922829987840), (Int.ofNat 52012050546488809320051306270625366016), (Int.ofNat 54429557307228949392543807355247132672), (Int.ofNat 56767973674403293102494908570383941632), (Int.ofNat 59028816156708790667713497882471432192), (Int.ofNat 61213704318390519170401938085018337280), (Int.ofNat 63324343555532641085664621337052708864), (Int.ofNat 65362509175953435562556456431215706112), (Int.ofNat 67330031768984723001698708767272599552), (Int.ofNat 69228783837461799582372202554815676416), (Int.ofNat 71060667652934194396259826629290754048), (Int.ofNat 72827604285902477765575690975717621760), (Int.ofNat 74531523756495558465621651897888800768), (Int.ofNat 76174356244788010040473917435068547072), (Int.ofNat 77758024298315295354488631633861672960), (Int.ofNat 79284435971178678647860125508099375104), (Int.ofNat 80755478830011080996258636623706587136), (Int.ofNat 82173014759964415158270825395633782784), (Int.ofNat 83538875508862580041194062773934358528), (Int.ofNat 84854858905201788446714744504540200960), (Int.ofNat 86122725691894799289338893486050508800), (Int.ofNat 82492994321442208992722975654982713344), (Int.ofNat 67091225241339065259073421389032587264), (Int.ofNat 51120458594521521069103155065659588608), (Int.ofNat 34601580207753187221498489803114545152), (Int.ofNat 17554870790636556438034910347461132288), (Int.ofNat 0)], 26), ([(Int.negSucc 906116415125083402922600156951499243519), (Int.negSucc 867553401933781009970988549657170280447), (Int.negSucc 828070508068250144496169055473046126591), (Int.negSucc 787746116684275714988727994681359597567), (Int.negSucc 746662877882987379220122392889609158655), (Int.negSucc 704907013260904274501749148200552366079), (Int.negSucc 662567583107614942586235163850924097535), (Int.negSucc 619735729199326290116383431626269392895), (Int.negSucc 576503906400196653894996049912794185727), (Int.negSucc 532965116168858586614897484818968215551), (Int.negSucc 489212154619402684467173723286131441663), (Int.negSucc 445336886952341161586939351962795114495), (Int.negSucc 401429559009536292608731009891329638399), (Int.negSucc 357578155367008752077201515477429387263), (Int.negSucc 313867811879157551844908075035006074879), (Int.negSucc 270380288972411526321566721455805169663), (Int.negSucc 227193510327492662796735563188213383167), (Int.negSucc 184381169913919730885127221633760624639), (Int.negSucc 142012408744675954504895660724848689151), (Int.negSucc 100151561216105262106790958719702138879), (Int.negSucc 58857969546271127972440312060693184511), (Int.negSucc 18185863619877389155695863527894941695), (Int.ofNat 21815697442501608787314272999581941760), (Int.ofNat 61102826495745340238930611532382339072), (Int.ofNat 99636757469806504222981530943615926272), (Int.ofNat 137383747899883061250724640648861843456), (Int.ofNat 174314940676369496027791130559223169024), (Int.ofNat 210406190883042062254478298466729590784), (Int.ofNat 245637863536225463983893335650926067712), (Int.ofNat 279994607879851072993565466445846937600), (Int.ofNat 313465113584926621903011919469041680384), (Int.ofNat 346041853877597022476973576190748000256), (Int.ofNat 377720820197838405157721468780706529280), (Int.ofNat 408501252545788031746741090343876296704), (Int.ofNat 438385369208485218424083877569138524160), (Int.ofNat 467378099093713981502729552315556036608), (Int.ofNat 495486819408651802797577800075601510400), (Int.ofNat 522721101009413848426298821850808975360), (Int.ofNat 549092463282735490107612002750681841664), (Int.ofNat 574614140053986756374446689118100389888), (Int.ofNat 599300857646187239392753053927083081728), (Int.ofNat 623168625877970292391107595426194259968), (Int.ofNat 646234542527858974436685266134625157120), (Int.ofNat 668516611503157200120033935109029625856), (Int.ofNat 690033574771020305975421366263923867648), (Int.ofNat 710804757906866049040365220582452625408), (Int.ofNat 730849928967972188282996337341328523264), (Int.ofNat 750189170280645585834866352945985748992), (Int.ofNat 768842762632169471882908364392408023040), (Int.ofNat 786831081291267784933206119390088527872), (Int.ofNat 804174503215214677077102060610925887488), (Int.ofNat 820893324784386113340179227680272547840), (Int.ofNat 837007689371626113133946753104075554816), (Int.ofNat 852537524063084732124699040387793158144), (Int.ofNat 867502484824901962126881867654586433536), (Int.ofNat 881921909462724178297927321753497894912), (Int.ofNat 895814777695043022086526482075447459840), (Int.ofNat 909199677726957430468433927864529715200), (Int.ofNat 922094778712816432062826213224445116416), (Int.ofNat 934517808537671322038296693229018415104), (Int.ofNat 946486036385841968935415873067630460928), (Int.ofNat 958016259587184927239923297104573759488), (Int.negSucc 14904161708061873801127073349803966463), (Int.negSucc 14904161708061873801127073349803966463)], 25), ([(Int.negSucc 906116415125083402922600156951499243519), (Int.negSucc 867553401933781009970988549657170280447), (Int.negSucc 828070508068250144496169055473046126591), (Int.negSucc 787746116684275714988727994681359597567), (Int.negSucc 746662877882987379220122392889609158655), (Int.negSucc 704907013260904274501749148200552366079), (Int.negSucc 662567583107614942586235163850924097535), (Int.negSucc 619735729199326290116383431626269392895), (Int.negSucc 576503906400196653894996049912794185727), (Int.negSucc 532965116168858586614897484818968215551), (Int.negSucc 489212154619402684467173723286131441663), (Int.negSucc 445336886952341161586939351962795114495), (Int.negSucc 401429559009536292608731009891329638399), (Int.negSucc 357578155367008752077201515477429387263), (Int.negSucc 313867811879157551844908075035006074879), (Int.negSucc 270380288972411526321566721455805169663), (Int.negSucc 227193510327492662796735563188213383167), (Int.negSucc 184381169913919730885127221633760624639), (Int.negSucc 142012408744675954504895660724848689151), (Int.negSucc 100151561216105262106790958719702138879), (Int.negSucc 58857969546271127972440312060693184511), (Int.negSucc 18185863619877389155695863527894941695), (Int.ofNat 21815697442501608787314272999581941760), (Int.ofNat 61102826495745340238930611532382339072), (Int.ofNat 99636757469806504222981530943615926272), (Int.ofNat 137383747899883061250724640648861843456), (Int.ofNat 174314940676369496027791130559223169024), (Int.ofNat 210406190883042062254478298466729590784), (Int.ofNat 245637863536225463983893335650926067712), (Int.ofNat 279994607879851072993565466445846937600), (Int.ofNat 313465113584926621903011919469041680384), (Int.ofNat 346041853877597022476973576190748000256), (Int.ofNat 377720820197838405157721468780706529280), (Int.ofNat 408501252545788031746741090343876296704), (Int.ofNat 438385369208485218424083877569138524160), (Int.ofNat 467378099093713981502729552315556036608), (Int.ofNat 495486819408651802797577800075601510400), (Int.ofNat 522721101009413848426298821850808975360), (Int.ofNat 549092463282735490107612002750681841664), (Int.ofNat 574614140053986756374446689118100389888), (Int.ofNat 599300857646187239392753053927083081728), (Int.ofNat 623168625877970292391107595426194259968), (Int.ofNat 646234542527858974436685266134625157120), (Int.ofNat 668516611503157200120033935109029625856), (Int.ofNat 690033574771020305975421366263923867648), (Int.ofNat 710804757906866049040365220582452625408), (Int.ofNat 730849928967972188282996337341328523264), (Int.ofNat 750189170280645585834866352945985748992), (Int.ofNat 768842762632169471882908364392408023040), (Int.ofNat 786831081291267784933206119390088527872), (Int.ofNat 804174503215214677077102060610925887488), (Int.ofNat 820893324784386113340179227680272547840), (Int.ofNat 837007689371626113133946753104075554816), (Int.ofNat 852537524063084732124699040387793158144), (Int.ofNat 867502484824901962126881867654586433536), (Int.ofNat 881921909462724178297927321753497894912), (Int.ofNat 895814777695043022086526482075447459840), (Int.ofNat 909199677726957430468433927864529715200), (Int.ofNat 922094778712816432062826213224445116416), (Int.ofNat 934517808537671322038296693229018415104), (Int.ofNat 946486036385841968935415873067630460928), (Int.ofNat 958016259587184927239923297104573759488), (Int.ofNat 969124794275597900935247994490261078016), (Int.negSucc 10980295676939285676078788835241099263)], 23)]⟩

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
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 4 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 54)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_apos : ([hd0, hd1].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 14745097429585168258 15572126455556479823 [hd0, hd1] = true := by decide +kernel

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
  have hGM : G ≤ 54 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 54) by omega) with h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 4 50 lf_c50 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [1199 / 1500, 1013 / 1200], every m ≥ 30, every level z ∈ (0, g(0)], every ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (1199 / 1500 : ℝ) ≤ a → a ≤ 1013 / 1200 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 14745097429585168258 ≤ (1199 / 1500 : ℝ) := by norm_num [vz, D]
  have hq : (1013 / 1200 : ℝ) ≤ vz 15572126455556479823 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0, hd1], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := List.all_eq_true.1 lf_apos cl hcl
    simpa using h)
  exact leaf_sound [hd0, hd1] lf_prec lf_cen hA 14745097429585168258 15572126455556479823 lf_cover m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)

end WDG234HQ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

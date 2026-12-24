import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H3_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2 — the Huber lemma on a ∈ [1013 / 1200, 889 / 1000] (R1 data, wDB run 15), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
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

/-! ## Leaf data and kernel checks: a ∈ [1013 / 1200, 889 / 1000] (2 subcells, centres 0..51 shared by all subcells; data wDB run 15) -/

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

-- subcell a ∈ [1013/1200, 10399/12000]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 15572126455556479822), (Int.ofNat 15985640968542135605)⟩, [(Int.negSucc 23854802905545572351), (Int.negSucc 22838355496987000831), (Int.negSucc 21798966617505267711), (Int.negSucc 20738584257855750143), (Int.negSucc 19659257347873701887), (Int.negSucc 18563119477927444479), (Int.negSucc 17452371778121760767), (Int.negSucc 16329265241168805887), (Int.negSucc 15196082781219192831), (Int.negSucc 14055121318462881791), (Int.negSucc 12908674170451132415), (Int.negSucc 11759014014045126655), (Int.negSucc 10608376659348291583), (Int.negSucc 9458945849397608447), (Int.negSucc 8312839267025944575), (Int.negSucc 7172095896836898815), (Int.negSucc 6038664853323775999), (Int.negSucc 4914395751099924479), (Int.negSucc 3801030657774190591), (Int.negSucc 2700197636618584063), (Int.negSucc 1613405856211140607), (Int.negSucc 542042216755888127), (Int.ofNat 512630580253294592), (Int.ofNat 1549474612021035008), (Int.ofNat 2567476071750434816), (Int.ofNat 3565743482339328000), (Int.ofNat 4543504912788488192), (Int.ofNat 5500104326959333376), (Int.ofNat 6434997195241422848), (Int.ofNat 7347745496603033600), (Int.ofNat 8238012234807115776), (Int.ofNat 9105555584605749248), (Int.ofNat 9950222777082445824), (Int.ofNat 10771943822809104384), (Int.ofNat 11570725162894491648), (Int.ofNat 12346643326575837184), (Int.ofNat 13099838665113206784), (Int.ofNat 13830509220522360832), (Int.ofNat 14538904778873765888), (Int.ofNat 15225321148288860160), (Int.ofNat 15890094693661278208), (Int.ofNat 16533597152044122112), (Int.ofNat 17156230745933479936), (Int.ofNat 17758423605454045184), (Int.ofNat 18340625504748437504), (Int.ofNat 18903303913727852544), (Int.ofNat 19446940361811820544), (Int.ofNat 19972027107382394880), (Int.ofNat 20479064103993737216), (Int.ofNat 20968556251727265792), (Int.ofNat 21441010921461776384), (Int.ofNat 21896935737546244096), (Int.ofNat 22336836604245573632), (Int.ofNat 22761215960876580864), (Int.ofNat 23170571249729404928), (Int.ofNat 23565393581825851392), (Int.ofNat 23946166585012518912), (Int.ofNat 24313365419641536512), (Int.ofNat 24667455947645386752), (Int.ofNat 25008894041315606528), (Int.ofNat 25338125018632028160), (Int.ofNat 25655583193012633600), (Int.ofNat 25961691525790302208), (Int.ofNat 26256861370863583232)], [(Int.negSucc 22550505726375100415), (Int.negSucc 21592112424925790207), (Int.negSucc 20577413776105537535), (Int.negSucc 19511363975600144383), (Int.negSucc 18399159838375411711), (Int.negSucc 17246199803600175103), (Int.negSucc 16058040975410331647), (Int.negSucc 14840354914256814079), (Int.negSucc 13598882905425182719), (Int.negSucc 12339391423898976255), (Int.negSucc 11067628487341768703), (Int.negSucc 9789281546291642367), (Int.negSucc 8509937500632907775), (Int.negSucc 7235045361130143743), (Int.negSucc 5969881994044112895), (Int.negSucc 4719521300295450623), (Int.negSucc 3488807091051692031), (Int.negSucc 2282329832408743935), (Int.negSucc 1104407344445390847), (Int.ofNat 40930541037420544), (Int.ofNat 1149953434909147136), (Int.ofNat 2219238093800603648), (Int.ofNat 3245672564747403264), (Int.ofNat 4226457010746425344), (Int.ofNat 5159101492270989312), (Int.ofNat 6041421005878984704), (Int.ofNat 6871528096785235968), (Int.ofNat 7647823370657988608), (Int.ofNat 8368984228389453824), (Int.ofNat 9033952141516996608), (Int.ofNat 9641918772231012352), (Int.ofNat 10192311225329647616), (Int.ofNat 10684776698173456384), (Int.ofNat 11118733413249449984), (Int.ofNat 11465578491311816704), (Int.ofNat 11754080913258971136), (Int.ofNat 11984662737994121216), (Int.ofNat 12157885869025394688), (Int.ofNat 12274437221175525376), (Int.ofNat 12335114491355201536), (Int.ofNat 12340812605978312704), (Int.ofNat 12292510898991398912), (Int.ofNat 12191261057443954688), (Int.ofNat 12038175856560963584), (Int.ofNat 11834418693226364928), (Int.ofNat 11581193915797078016), (Int.ofNat 11279737938822299648), (Int.ofNat 10931311123206504448), (Int.ofNat 10537190396734210048), (Int.ofNat 10098662584421974016), (Int.ofNat 9617018414824423424), (Int.ofNat 9093547165988421632), (Int.ofNat 8529531912685879296), (Int.ofNat 7926245336002068480), (Int.ofNat 7284946055920091136), (Int.ofNat 6606875448146132992), (Int.ofNat 5893254907007336448), (Int.ofNat 5145283517143318528), (Int.ofNat 4364136098910175232), (Int.ofNat 3550961593053347840), (Int.ofNat 2706881752671977472), (Int.ofNat 1832990112158318592), (Int.ofNat 930351204372840448), (Int.ofNat 0)], [((Int.ofNat 8421248345837666304), (Int.ofNat 8719070317093322752)), ((Int.ofNat 8413456070340509696), (Int.ofNat 8716304691098550272)), ((Int.ofNat 8400477373044097024), (Int.ofNat 8708011004291710976)), ((Int.ofNat 8382324853721530368), (Int.ofNat 8694198811297316864)), ((Int.ofNat 8359016066625568768), (Int.ofNat 8674883973714804736)), ((Int.ofNat 8330573436048900096), (Int.ofNat 8650088566702997504)), ((Int.ofNat 8297024149621047296), (Int.ofNat 8619840750315634688)), ((Int.ofNat 8258400030214324224), (Int.ofNat 8584174606795931648)), ((Int.ofNat 8214737387851350016), (Int.ofNat 8543129946514522112)), ((Int.ofNat 8166076853476392960), (Int.ofNat 8496752084748599296)), ((Int.ofNat 8112463195932721152), (Int.ofNat 8445091592389263360)), ((Int.ofNat 8053945124360552448), (Int.ofNat 8388204023613751296)), ((Int.ofNat 7990575077609439232), (Int.ofNat 8326149623861215232)), ((Int.ofNat 7922409003013898240), (Int.ofNat 8258993021417160704)), ((Int.ofNat 7849506126344224768), (Int.ofNat 8186802906364641280)), ((Int.ofNat 7771928714996088832), (Int.ofNat 8109651699888553984)), ((Int.ofNat 7689741836499288064), (Int.ofNat 8027615217875681280)), ((Int.ofNat 7603013114258259968), (Int.ofNat 7940772331494834176)), ((Int.ofNat 7511812482302738432), (Int.ofNat 7849204628213202944)), ((Int.ofNat 7416211940910825472), (Int.ofNat 7752996075882938368)), ((Int.ofNat 7316285314631204864), (Int.ofNat 7652232692666204160)), ((Int.ofNat 7212108014415773696), (Int.ofNat 7547002224962961408)), ((Int.ofNat 7103756804902879232), (Int.ofNat 7437393835405082624)), ((Int.ofNat 6991309578361110528), (Int.ofNat 7323497802930061312)), ((Int.ofNat 6874845136166060032), (Int.ofNat 7205405235991281664)), ((Int.ofNat 6754442978850242560), (Int.ofNat 7083207800498683904)), ((Int.ofNat 6630183105313374208), (Int.ofNat 6956997463060250624)), ((Int.ofNat 6502145821981540352), (Int.ofNat 6826866250530947072)), ((Int.ofNat 6370411562301128704), (Int.ofNat 6692906025885892608)), ((Int.ofNat 6235060716802408448), (Int.ofNat 6555208281021743104)), ((Int.ofNat 6096173474168963072), (Int.ofNat 6413863946201071616)), ((Int.ofNat 5953829673245868032), (Int.ofNat 6268963216089415680)), ((Int.ofNat 5808108665986613248), (Int.ofNat 6120595392116555776)), ((Int.ofNat 5659089191321993216), (Int.ofNat 5968848740574822400)), ((Int.ofNat 5506849259783192576), (Int.ofNat 5813810366051778560)), ((Int.ofNat 5351466048493191168), (Int.ofNat 5655566099459080192)), ((Int.ofNat 5193015806425825280), (Int.ofNat 5494200400003203072)), ((Int.ofNat 5031573769328525312), (Int.ofNat 5329796270376615936)), ((Int.ofNat 4867214084258398208), (Int.ofNat 5162435184313761792)), ((Int.ofNat 4700009742926348288), (Int.ofNat 4992197025756872704)), ((Int.ofNat 4530032523647909888), (Int.ofNat 4819160038859866112)), ((Int.ofNat 4357352941397475328), (Int.ofNat 4643400787907575808)), ((Int.ofNat 4182040205429047296), (Int.ofNat 4464994126596669440)), ((Int.ofNat 4004162183993753600), (Int.ofNat 4284013175520624640)), ((Int.ofNat 3823785375751471104), (Int.ofNat 4100529307573551104)), ((Int.ofNat 3640974887306133504), (Int.ofNat 3914612140182339584)), ((Int.ofNat 3455794416478846976), (Int.ofNat 3726329533847044096)), ((Int.ofNat 3268306240865828864), (Int.ofNat 3535747596419072000)), ((Int.ofNat 3078571211093966848), (Int.ofNat 3342930692295098368)), ((Int.ofNat 2886648748656558080), (Int.ofNat 3147941456191160320)), ((Int.ofNat 2692596847624585216), (Int.ofNat 2950840810741956608)), ((Int.ofNat 2496472079998648320), (Int.ofNat 2751687987606585344)), ((Int.ofNat 2298329604349231104), (Int.ofNat 2550540551560626176)), ((Int.ofNat 2098223177359425536), (Int.ofNat 2347454427155136512)), ((Int.ofNat 1896205167951347712), (Int.ofNat 2142483927506354176)), ((Int.ofNat 1692326573744586752), (Int.ofNat 1935681784964448256)), ((Int.ofNat 1486637039494365184), (Int.ofNat 1727099183275442176)), ((Int.ofNat 1279184877257752576), (Int.ofNat 1516785791001427968)), ((Int.ofNat 1070017088187269120), (Int.ofNat 1304789795762864128)), ((Int.ofNat 859179385515671552), (Int.ofNat 1091157939370065920)), ((Int.ofNat 646716218648035328), (Int.ofNat 875935553441234944)), ((Int.ofNat 432670798193360896), (Int.ofNat 659166595137929216)), ((Int.ofNat 217085121717600256), (Int.ofNat 440893683420626944)), ((Int.ofNat 0), (Int.ofNat 221158134918414336))], [(Int.ofNat 411441071554297856), (Int.ofNat 303312542741037056)], [(0, 8, 48), (8, 8, 51), (16, 8, 52), (24, 8, 50), (32, 8, 47), (40, 8, 39), (48, 8, 32), (56, 6, 26)], [25, 23], [([(Int.negSucc 415983407867163191153394540690335072255), (Int.negSucc 398304171913370196248225210306163376127), (Int.negSucc 379586285626644110762623370473217458175), (Int.negSucc 359921137786891999872747503049500524543), (Int.negSucc 339404592709786417543632355170914926591), (Int.negSucc 318136234021072363101977545454926168063), (Int.negSucc 296218572198535682994604939387934343167), (Int.negSucc 273756229066313306141527411709475553279), (Int.negSucc 250855112644722118226441232126071275519), (Int.negSucc 227621595621990905926419790311190429695), (Int.negSucc 204161710208890781044329878920221425663), (Int.negSucc 180580371349929629521989898513508466687), (Int.negSucc 156980639157438765171316692383239766015), (Int.negSucc 133463030138447261819093226391867490303), (Int.negSucc 110124885294378600281034168088643239935), (Int.negSucc 87059801576971100912507209819707408383), (Int.negSucc 64357131531173660037285313556839923711), (Int.negSucc 42101554310236511335613324760319000575), (Int.negSucc 20372719636109317113485939603950010367), (Int.ofNat 755035215315763022777291775466799104), (Int.ofNat 21212896710452252542557461091530571776), (Int.ofNat 40937717154966767363311156204213895168), (Int.ofNat 59872091148955842115656238889774874624), (Int.ofNat 77964370815774808422298641581058555904), (Int.ofNat 95168624878215976201931239752248328192), (Int.ofNat 111444547136982559281427438489162481664), (Int.ofNat 126757320196701725812073786250035724288), (Int.ofNat 141077440439462658896258463184115990528), (Int.ofNat 154380510218011861947111435190176579584), (Int.ofNat 166647003128704369748265150018672918528), (Int.ofNat 177862007970841303137223040435677560832), (Int.ofNat 188014956693253015532334171566643347456), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 48), ([(Int.negSucc 415983407867707900881324368914607505407), (Int.negSucc 398304171913370196248225210306163376127), (Int.negSucc 380133445555996823708678855322761166847), (Int.negSucc 361642348842417853807691703740924952575), (Int.negSucc 342820894395888786389094907409231511551), (Int.negSucc 323706288065308158481236985070401617919), (Int.negSucc 304336913466997315374610759123910787071), (Int.negSucc 284752023728437347549678886316043927551), (Int.negSucc 250855112644722118226441232126071275519), (Int.negSucc 227621595621990905926419790311190429695), (Int.negSucc 204161710208890781044329878920221425663), (Int.negSucc 180580371349929629521989898513508466687), (Int.negSucc 156980639157438765171316692383239766015), (Int.negSucc 133463030138447261819093226391867490303), (Int.negSucc 110124885294378600281034168088643239935), (Int.negSucc 87059801576971100912507209819707408383), (Int.negSucc 64357131531173660037285313556839923711), (Int.negSucc 42101554310236511335613324760319000575), (Int.negSucc 20372719636109317113485939603950010367), (Int.ofNat 755035215315763022777291775466799104), (Int.ofNat 21212896710452252542557461091530571776), (Int.ofNat 40937717154966767363311156204213895168), (Int.ofNat 59872091148955842115656238889774874624), (Int.ofNat 77964370815774808422298641581058555904), (Int.ofNat 95168624878215976201931239752248328192), (Int.ofNat 111444547136982559281427438489162481664), (Int.ofNat 126757320196701725812073786250035724288), (Int.ofNat 141077440439462658896258463184115990528), (Int.ofNat 154380510218011861947111435190176579584), (Int.ofNat 166647003128704369748265150018672918528), (Int.ofNat 177862007970841303137223040435677560832), (Int.ofNat 188014956693253015532334171566643347456), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 48), ([(Int.negSucc 370795655384363532723696821629750345727), (Int.negSucc 354996141780644086205514502451859816447), (Int.negSucc 338840029223660704747975390474186784767), (Int.negSucc 322357597003989913569808711602841583615), (Int.negSucc 305580693394874954476908290858268229631), (Int.negSucc 288542482620815021923595993345656094719), (Int.negSucc 271277178734343724242313920378361085951), (Int.negSucc 253819770845254752287067004407625285631), (Int.negSucc 250855112644722118226441232126071275519), (Int.negSucc 227621595621990905926419790311190429695), (Int.negSucc 204161710208890781044329878920221425663), (Int.negSucc 182780437351597483368510084380134211583), (Int.negSucc 164895094356566538809120889242203979775), (Int.negSucc 147028505721052686046035775149123305471), (Int.negSucc 129213588405091956778565129020809150463), (Int.negSucc 111482036094664640615310523320263245823), (Int.negSucc 64357131531173660037285313556839923711), (Int.negSucc 42101554310236511335613324760319000575), (Int.negSucc 20372719636109317113485939603950010367), (Int.ofNat 755035215315763022777291775466799104), (Int.ofNat 21212896710452252542557461091530571776), (Int.ofNat 40937717154966767363311156204213895168), (Int.ofNat 59872091148955842115656238889774874624), (Int.ofNat 77964370815774808422298641581058555904), (Int.ofNat 95168624878215976201931239752248328192), (Int.ofNat 111444547136982559281427438489162481664), (Int.ofNat 126757320196701725812073786250035724288), (Int.ofNat 141077440439462658896258463184115990528), (Int.ofNat 154380510218011861947111435190176579584), (Int.ofNat 166647003128704369748265150018672918528), (Int.ofNat 177862007970841303137223040435677560832), (Int.ofNat 188014956693253015532334171566643347456), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 51), ([(Int.negSucc 407589362141136024400771794781599694847), (Int.negSucc 390222077550908396971005352753252794367), (Int.negSucc 372462809026159261493180820132607295487), (Int.negSucc 354344840443204209951484210758870368255), (Int.negSucc 335903180349710969272458067705344294911), (Int.negSucc 317174283825217944782863928393224683519), (Int.negSucc 298195759950753826476074324543020204031), (Int.negSucc 279006069772815811324256570804023590911), (Int.negSucc 259644219755894746559454960205711802367), (Int.negSucc 240149455675309837663770179530452369407), (Int.negSucc 220560961750759151940082588358943965183), (Int.negSucc 200917569529745717711561073612705234943), (Int.negSucc 181257480644768150077739123986783010815), (Int.negSucc 161618007096895903177234150468828004351), (Int.negSucc 142035332165382354165097187716076929023), (Int.negSucc 122544294471082477762097198468677238783), (Int.negSucc 64357131531173660037285313556839923711), (Int.negSucc 42101554310236511335613324760319000575), (Int.negSucc 20372719636109317113485939603950010367), (Int.ofNat 755035215315763022777291775466799104), (Int.ofNat 21212896710452252542557461091530571776), (Int.ofNat 40937717154966767363311156204213895168), (Int.ofNat 59872091148955842115656238889774874624), (Int.ofNat 77964370815774808422298641581058555904), (Int.ofNat 95168624878215976201931239752248328192), (Int.ofNat 111444547136982559281427438489162481664), (Int.ofNat 126757320196701725812073786250035724288), (Int.ofNat 141077440439462658896258463184115990528), (Int.ofNat 154380510218011861947111435190176579584), (Int.ofNat 166647003128704369748265150018672918528), (Int.ofNat 177862007970841303137223040435677560832), (Int.ofNat 188014956693253015532334171566643347456), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 51), ([(Int.negSucc 333552624086914419545174166432185843711), (Int.negSucc 319340027080202679340848494351159918591), (Int.negSucc 304806648222677353930922893604523343871), (Int.negSucc 289979725527191697670897714628671832063), (Int.negSucc 274887908399310909489739270860180553727), (Int.negSucc 259561030020591680116177386523726970879), (Int.negSucc 244029867955003584190385767566444331007), (Int.negSucc 228325896976365244225375420190690377727), (Int.negSucc 212481038203812173680896632206594670591), (Int.negSucc 196527408597593971980611182336621412351), (Int.negSucc 180497074743635329572797301745879351295), (Int.negSucc 164421814616952448547374292541150068735), (Int.negSucc 148332890698728301371672258523592392703), (Int.negSucc 132260837436185140805590987625189081087), (Int.negSucc 116235265581869679331161641527076192255), (Int.negSucc 100284685480960459864582131418656669695), (Int.negSucc 84436350859110211475050638612627455999), (Int.negSucc 68716124173044092193162639499465850879), (Int.negSucc 53148364090681862069640230890899505151), (Int.negSucc 37755835200719080187410108035926851583), (Int.negSucc 22559639632625711927259680976874242047), (Int.negSucc 7579169883763059816547798386022023167), (Int.ofNat 7167918171771344893218831519713329152), (Int.ofNat 21665713392900055168346435445690728448), (Int.ofNat 95168624878215976201931239752248328192), (Int.ofNat 111444547136982559281427438489162481664), (Int.ofNat 126757320196701725812073786250035724288), (Int.ofNat 141077440439462658896258463184115990528), (Int.ofNat 154380510218011861947111435190176579584), (Int.ofNat 166647003128704369748265150018672918528), (Int.ofNat 177862007970841303137223040435677560832), (Int.ofNat 188014956693253015532334171566643347456), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 52), ([(Int.negSucc 382994357647965309284731092559063941119), (Int.negSucc 366675060277735131809702947151853649919), (Int.negSucc 349987432305298505305608513481573662719), (Int.negSucc 332962749171119723310462629178916208639), (Int.negSucc 315633906915850471016931756487244513279), (Int.negSucc 298035160824509650309590176978750668799), (Int.negSucc 280201850548148619355463892242352046079), (Int.negSucc 262170116293470225800148412664150753279), (Int.negSucc 243976610773227598822929014567385169919), (Int.negSucc 225658211570363079099676585648214507519), (Int.negSucc 207251738426624493316494320166984744959), (Int.negSucc 188793679692724117823509797679776399359), (Int.negSucc 170319931815083055348903339336180695039), (Int.negSucc 151865555291372507338847476421366906879), (Int.negSucc 133464550007463993483759507863041474559), (Int.negSucc 115149652331023242435271533156850728959), (Int.negSucc 96952155744385926027497936844226559999), (Int.negSucc 78901756236386685209897110873099468799), (Int.negSucc 61026423103920206275832767265133035519), (Int.negSucc 43352295277982588759694476905902243839), (Int.negSucc 25903602807860591230067798987746836479), (Int.negSucc 8702612695921272265730554678927687679), (Int.ofNat 8230402094379576767612708393079275520), (Int.ofNat 24877171950344155331785200117460500480), (Int.ofNat 95168624878215976201931239752248328192), (Int.ofNat 111444547136982559281427438489162481664), (Int.ofNat 126757320196701725812073786250035724288), (Int.ofNat 141077440439462658896258463184115990528), (Int.ofNat 154380510218011861947111435190176579584), (Int.ofNat 166647003128704369748265150018672918528), (Int.ofNat 177862007970841303137223040435677560832), (Int.ofNat 188014956693253015532334171566643347456), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 52), ([(Int.negSucc 284054866776937956734480745312999702527), (Int.negSucc 271951357292198178337995727520292405247), (Int.negSucc 259574668586797946318788270195965165567), (Int.negSucc 246947996671062406917932793479577993215), (Int.negSucc 234095739503494625343667538183514488831), (Int.negSucc 221043303151385530279805886506173726719), (Int.negSucc 207816897922200183540689613680805937151), (Int.negSucc 194443327870346364013607388614945144831), (Int.negSucc 180949777159846856735595906876464693247), (Int.negSucc 167363596733869786760785456054495346687), (Int.negSucc 153712094636588884577702064894586650623), (Int.negSucc 140022333129871758958859518276202921983), (Int.negSucc 126320935478793463933248141772640485375), (Int.negSucc 112633904951538645507447671757232668671), (Int.negSucc 98986458193885001416716390267684388863), (Int.negSucc 85402874739904928230939861009746100223), (Int.negSucc 71906363981012009737199066927857663999), (Int.negSucc 58518950497944291137750390614492446719), (Int.negSucc 45261378238346472015211284314495909887), (Int.negSucc 32153033625056178924829186940884484095), (Int.negSucc 19211887323397090455539138603528486911), (Int.negSucc 6454454068546350774099019564887048191), (Int.ofNat 6104230320250625339539848037702565888), (Int.ofNat 18450615845983934008587535608040128512), (Int.ofNat 30572630442672952294242930742708404224), (Int.ofNat 42459658704669889667798682663124992000), (Int.ofNat 54102508740596961563258716880044556288), (Int.ofNat 65493368695596945489984483778378072064), (Int.ofNat 76625754496564635694964194209035190272), (Int.ofNat 87494450338267675748765326712923750400), (Int.ofNat 98095443384314226388918337406882545664), (Int.ofNat 108425854062030673821986921934982479872), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 50), ([(Int.negSucc 343767043518316212549546625017845907455), (Int.negSucc 329119212558840811123837953382228688895), (Int.negSucc 314140776409943229028404691252633665535), (Int.negSucc 298859807197200380549122113829425119231), (Int.negSucc 283305831660138498078858107498753163263), (Int.negSucc 267509596565180310742949162470804029439), (Int.negSucc 251502821981090019284255996577425915903), (Int.negSucc 235317946537216305368514397771099275263), (Int.negSucc 218987868876707459879631969878483664895), (Int.negSucc 202545689481090269331101481010018123775), (Int.negSucc 186024456914948007667286431864033640447), (Int.negSucc 169456922293791228224444833365300871167), (Int.negSucc 152875305453271762269755155753889431551), (Int.negSucc 136311075900415058177952359959907794943), (Int.negSucc 119794751161165338139824548060938108927), (Int.negSucc 103355714656200355649911510309848219647), (Int.negSucc 87022054705071320969016937208086527999), (Int.negSucc 70820425753417406508003031537617469439), (Int.negSucc 54775932407379076669675926612581810175), (Int.negSucc 38912036378205659438778624768571604991), (Int.negSucc 23250486008245498888113214154472423423), (Int.negSucc 7811267653482395090299151090643369983), (Int.ofNat 7387422134172675547609521049279922176), (Int.ofNat 22329184964983850696982865731464986624), (Int.ofNat 36999411061345821178835232354256027648), (Int.ofNat 51385253515699160300305127344963584000), (Int.ofNat 65475588176716568753427265150020222976), (Int.ofNat 79260961031942169817884942818584035328), (Int.ofNat 92733524968363520010724119604986118144), (Int.ofNat 105886967747909716801684114988911820800), (Int.ofNat 118716432981678863407626887610947862528), (Int.ofNat 131218435771855842668377986357048377344), (Int.ofNat 197099341235941117050264132257572716544), (Int.ofNat 205104429698015666424106287879258374144), (Int.ofNat 211502592086257956526259536894218993664), (Int.ofNat 216824522428562480023683735724046155776), (Int.ofNat 221078006337500744263050266075312685056), (Int.ofNat 224273409103281301312860217369908215808), (Int.ofNat 226423402067839559588164739898189807616), (Int.ofNat 227542700141935374092814597407874482176), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 50), ([(Int.negSucc 224235612143303903422990839676510666751), (Int.negSucc 214680986696508854146262805445955551231), (Int.negSucc 204910710976001962778026411759985754111), (Int.negSucc 194943096132842035460652655089700306943), (Int.negSucc 184797402147405602493516034160342335487), (Int.negSucc 174493684810729713946963332284526100479), (Int.negSucc 164052634788690225579992021597964730367), (Int.negSucc 153495411456643908081123182698706239487), (Int.negSucc 142843474252091052432930494353330143231), (Int.negSucc 132118414269574732917569622007131144191), (Int.negSucc 121341788738764038216558446746445807615), (Int.negSucc 110534960866439125222605187569057529855), (Int.negSucc 99718947311138874745406120865126416383), (Int.negSucc 88914275299963005661951361666198274047), (Int.negSucc 78140851092805326594761436003120971775), (Int.negSucc 67417841184671020351349902610861654015), (Int.negSucc 56763567289777310257816086014590975999), (Int.negSucc 46195415821530988724100346637954580479), (Int.negSucc 35729762249400884122058765218969812991), (Int.negSucc 25381910399868088993978445889340964863), (Int.negSucc 15166046486973575638564334809496158207), (Int.negSucc 5095207399660139433955369714584649727), (Int.ofNat 4818737443424943740780002631317716992), (Int.ofNat 14565091545831776001336395871297732608), (Int.ofNat 24134325103914623382965915854114390016), (Int.ofNat 33518058215541933840091141455740928000), (Int.ofNat 42709034714279245770666343613534830592), (Int.ofNat 51701087847640464664251839420957720576), (Int.ofNat 60489099026676824125276158035857768448), (Int.ofNat 69068950845154914576382522381932953600), (Int.ofNat 77437475531879808336717031002630782976), (Int.ofNat 85592399924808885043795097973684174848), (Int.ofNat 93532287993150323089512293463830298624), (Int.ofNat 101256481834916168259572596249863389184), (Int.ofNat 108765041996654338218606936557510197248), (Int.ofNat 116058687854686028349451996411130281984), (Int.ofNat 123138738713590721076328628317096771584), (Int.ofNat 130007056172175581555676657532882911232), (Int.ofNat 136665988224370290026264024988923199488), (Int.ofNat 143118315472280439124086516917374812160), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 47), ([(Int.negSucc 292011193487061712895273441745703010303), (Int.negSucc 279568666836756898847509103375772811263), (Int.negSucc 266845309264010727127790009532519809023), (Int.negSucc 253864966495305691826770995004192063487), (Int.negSucc 240652719871658641538879242739097010175), (Int.negSucc 227234687079823602380708768646126632959), (Int.negSucc 213637812573354140214373325409601191935), (Int.negSucc 199889651183493664387859050826538418175), (Int.negSucc 186018148497903854020447742781254795263), (Int.negSucc 172051421554846168782406973556925661183), (Int.negSucc 158017543291994408323239030161651269631), (Int.negSucc 143944333980397212988343747576816730111), (Int.negSucc 129859162598087949531466817415694778367), (Int.negSucc 115788760760206046032535178002401591295), (Int.negSucc 101759051426329126695688947948377341951), (Int.negSucc 87794994195995958943164193117864722431), (Int.negSucc 73920448551579401075246541781860351999), (Int.negSucc 60158055978438755828353101422615592959), (Int.negSucc 46529141458532943983683226562444918783), (Int.negSucc 33053634424983439429144956339201507327), (Int.negSucc 19750008898279547111925024498821103615), (Int.negSucc 6635242188417464432606097838656454655), (Int.ofNat 6275208734712702255392946183454326784), (Int.ofNat 18967414341075069785663787599361212416), (Int.ofNat 31428964428250453749420542960632594432), (Int.ofNat 43648946254951464671555157340717056000), (Int.ofNat 55617910466544308878942971658170793984), (Int.ofNat 67327826399495252320894212428164759552), (Int.ofNat 78772028362955226205283007926785540096), (Int.ofNat 89945154457907402567176486290404147200), (Int.ofNat 100843079449120485472243083563187044352), (Int.ofNat 111462843107598240162182243947324112896), (Int.ofNat 121802575359888034103239524993988558848), (Int.ofNat 131861419452047602119306640378684243968), (Int.ofNat 141639454230918219626350359792316317696), (Int.ofNat 151137616505493385601713848507661549568), (Int.ofNat 160357624342324372923161226545115168768), (Int.ofNat 169301902011509398551947250072251531264), (Int.ofNat 177973507191992287544942656570236338176), (Int.ofNat 186376060927423090603032803776208568320), (Int.ofNat 227647811804090567766377686432076529664), (Int.ofNat 226756802576979660530991608444110241792), (Int.ofNat 224889072662450312654931791102301175808), (Int.ofNat 222065149140289360289035853545544351744), (Int.ofNat 218306492895070983391118447232468123648), (Int.ofNat 213635320232710864820529783802330873856), (Int.ofNat 208074438975967048914521858156074631168), (Int.ofNat 201647098679884888153662087036789587968), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 47), ([(Int.negSucc 155929602421637803246130997379523936255), (Int.negSucc 149285479603830046827390404066275229695), (Int.negSucc 142491397280836668397617262674193678335), (Int.negSucc 135560088713343564128927251566094712831), (Int.negSucc 128504946961686046138086642482323390463), (Int.negSucc 121339918479296587422215495057082941439), (Int.negSucc 114079391200692026857196832998874415103), (Int.negSucc 106738078992930924701630028708487102463), (Int.negSucc 99330904381144899664603691889455005695), (Int.negSucc 91872881442517186987445762496267288575), (Int.negSucc 84379000705177924766053844374517710847), (Int.negSucc 76864117777064857673871810994601197567), (Int.negSucc 69342847282406828858348660885030961151), (Int.negSucc 61829463503196264542193123853697286143), (Int.negSucc 54337808911470834157637240981530083327), (Int.negSucc 46881211559440480610877530270280450047), (Int.negSucc 39472412053230464342384583196540927999), (Int.negSucc 32123500606808791463868059126008381439), (Int.negSucc 24845864441051467358465388577581694975), (Int.negSucc 17650145574663359697249425602843246591), (Int.negSucc 10546208857808693932596066273537818623), (Int.negSucc 3543119919672035044516222206354653183), (Int.ofNat 3350867449401027697088449937697406976), (Int.ofNat 10128315089063015142055726810161741824), (Int.ofNat 16782596137151257444793826616486658048), (Int.ofNat 23307883353312558256871968849526784000), (Int.ofNat 29699130923742338910595987767113547776), (Int.ofNat 35952050594428677160627500862278729728), (Int.ofNat 42063082986323293823992077740454969344), (Int.ofNat 48029364925682967308189168881683660800), (Int.ofNat 53848693598698300923968777102901116928), (Int.ofNat 59519488287435342110043518558529388544), (Int.ofNat 65040750400687753529338722124270927872), (Int.ofNat 70412022444686220140426360595312279552), (Int.ofNat 75633346522462702676462872350890655744), (Int.ofNat 80705222875984493334707132557743357952), (Int.ofNat 85628568927049964937111552842375626752), (Int.ofNat 90404679199571244107407185691537309696), (Int.ofNat 95035186448294305265091970076417982464), (Int.ofNat 99522024256277938994547035472375316480), (Int.ofNat 103867391310484293302095180863241191424), (Int.ofNat 108073717511974597387919152812220481536), (Int.ofNat 112143632033337213754034116385107345408), (Int.ofNat 116079933395289019289700416611734781952), (Int.ofNat 119885561597104621740797982419726630912), (Int.ofNat 123563572308440376569649630266662060032), (Int.ofNat 127117113100510306142917344246766764032), (Int.ofNat 130549401675598777589220312345099632640), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 39), ([(Int.negSucc 229920225794566894987027687826257870847), (Int.negSucc 220123380328710623521430383471905210367), (Int.negSucc 210105417623043220166348277486073151487), (Int.negSucc 199885113035973448953328749610329440255), (Int.negSucc 189482214809070275180596686506963238911), (Int.negSucc 178917287169218321747113263486226923519), (Int.negSucc 168211545312900190514747748556348588031), (Int.negSucc 157386685028368247124738534397194534911), (Int.negSucc 146464709772916055266615083152460218367), (Int.negSucc 135467757998527428080238440157605265407), (Int.negSucc 124417933433801258482108464649086173183), (Int.negSucc 113337140865758845540908538756484562943), (Int.negSucc 102246929747810019035779768260352802815), (Int.negSucc 91168347694312695993025720284560228351), (Int.negSucc 80121805610233143980161165307385217023), (Int.negSucc 69126955881814391183242024582102646783), (Int.negSucc 58202584698411032087124107092557823999), (Int.negSucc 47366519237686945932323084052222443519), (Int.negSucc 36635550104853221564110116668580036607), (Int.negSucc 26025369094832268425606490276113678335), (Int.negSucc 15550522057430431858261855259372552191), (Int.negSucc 5224376380729987602235951283460636671), (Int.ofNat 4940897614108445759085237784027332608), (Int.ofNat 14934332262959334072467692277089697792), (Int.ofNat 24746156171417203683720324855086710784), (Int.ofNat 34367776997829420475845845264105472000), (Int.ofNat 43791754624147526691067215432025899008), (Int.ofNat 53011765964085317559911454120265908224), (Int.ofNat 62022562666965569540689790779315453952), (Int.ofNat 70819922945883763253641673018074726400), (Int.ofNat 79400598723242225073381170400485965824), (Int.ofNat 87762259209898626878289968165449367552), (Int.ofNat 95903431970137929038369013412267032576), (Int.ofNat 103823442423450036407089376193744470016), (Int.ofNat 111522352651302898038410031647164465152), (Int.ofNat 119000900266980236254001528769102217216), (Int.ofNat 126260438020849876440562921898420207616), (Int.ofNat 133302874705248553994843089267345850368), (Int.ofNat 140130617838274381477931177113825574912), (Int.ofNat 146746518513283369326745607437381795840), (Int.ofNat 153153818722783275583088412483326574592), (Int.ofNat 159356101387476646390890024777797337088), (Int.ofNat 165357243256523237883853357542396657664), (Int.ofNat 171161370785099760114099897638076809216), (Int.ofNat 176772819040355463213266683293278928896), (Int.ofNat 182196093646921154055705977330237177856), (Int.ofNat 187435835739469103681758448157622009856), (Int.ofNat 192496789861846482976030623645428613120), (Int.ofNat 194376854504505988233383485366041837568), (Int.ofNat 186287444181578433666823355256962809856), (Int.ofNat 177402677450418059089654793948767453184), (Int.ofNat 167746337293195205013520291942274957312), (Int.ofNat 157342092261854740566651249162857742336), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 39), ([(Int.negSucc 80740233736988702737648100403113361407), (Int.negSucc 77299911816353719768179210943440355327), (Int.negSucc 73781940973950626534362369209137102847), (Int.negSucc 70192914482820890126349839992488984575), (Int.negSucc 66539767259780386656656167238004375551), (Int.negSucc 62829720768184708197088197234047057919), (Int.negSucc 59070225069971041188406869149532291071), (Int.negSucc 55268898994707556702819279367728791551), (Int.negSucc 51433469414959574576791700253681123327), (Int.negSucc 47571710608877575004479387204130439167), (Int.negSucc 43691384660929621117481986856702705663), (Int.negSucc 39800183794007138225079546252439322623), (Int.negSucc 35905675449813878861064432998558990335), (Int.negSucc 32015250841093269173093070269728161791), (Int.negSucc 28136077589710957352245853639151714303), (Int.negSucc 24275056951323196204174702262316171263), (Int.negSucc 20438786002434566694105109552431103999), (Int.negSucc 16633525046967780292302600472016977919), (Int.negSucc 12865170379538257688265418676652474367), (Int.negSucc 9139232429623918130298880886105440255), (Int.negSucc 5460819209402501951383617191052050431), (Int.negSucc 1834624895014825573701544124205760511), (Int.ofNat 1735076706953514895130938347112890368), (Int.ofNat 5244434122531562095345740392570028032), (Int.ofNat 8690015967353248265047081564466315264), (Int.ofNat 12068804900638812670686307194765312000), (Int.ofNat 15378188203702079323055099403743264768), (Int.ofNat 18615945421761729958084793045042069504), (Int.ofNat 21780233510957885393467321596501819392), (Int.ofNat 24869569922026857895060265243141734400), (Int.ofNat 27882814039594224660127214660279599104), (Int.ofNat 30819147369073470477724446274189524992), (Int.ofNat 33678052840670565078104639048616247296), (Int.ofNat 36459293564447395038251781162623041536), (Int.ofNat 39162891341323020957122485517750894592), (Int.ofNat 41789105196221106837684536645030772736), (Int.ofNat 44338410169475788434375459167205851136), (Int.ofNat 46811476564619044231405570262541795328), (Int.ofNat 49209149820860477823564474769108631552), (Int.ofNat 51532431146089367901220688848633200640), (Int.ofNat 53782459018801659538939814626126200832), (Int.ofNat 55960491639984173041822930440130920448), (Int.ofNat 58067890393274283827464572723206815744), (Int.ofNat 60106104350646070696502062841631604736), (Int.ofNat 62076655841567010484955986900356694016), (Int.ofNat 63981127089543388027256723299343794176), (Int.ofNat 65821147904640624984915368012127666176), (Int.ofNat 67598384410740916245089917731361259520), (Int.ofNat 69314528777214953482816655580005924864), (Int.ofNat 70971289915712476484076780083811975168), (Int.ofNat 72570385100675345720069606403825729536), (Int.ofNat 74113532464454061919154890698479632384), (Int.ofNat 75602444317511162984343288434055446528), (Int.ofNat 77038821242661732066820302980782227456), (Int.ofNat 78424346909518782815904300476464627712), (Int.ofNat 79760683558548036071447993067207917568), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 32), ([(Int.negSucc 159489905583197168453191168269402243071), (Int.negSucc 152694079104848640082574057213475684351), (Int.negSucc 145744869131949246758067402874428588031), (Int.negSucc 138655299660667903268369485389820329983), (Int.negSucc 131439069551869867481006168386534637567), (Int.negSucc 124110443695009233928486762096917217279), (Int.negSucc 116684138540856029227763362327846453247), (Int.negSucc 109175203914661445358587111052115181567), (Int.negSucc 101598903063989400252579769198000996351), (Int.negSucc 93970592878841434336730329498792230911), (Int.negSucc 86305606162476117440692789743426994175), (Int.negSucc 78619137717359277632407143813077794815), (Int.negSucc 70926135859924694586443737836053069823), (Int.negSucc 63241200793417188950750588104215625727), (Int.negSucc 55578491051713837969093998100072103935), (Int.negSucc 47951639003239617128801851749565464575), (Int.negSucc 40373676157319458293695595346395135999), (Int.negSucc 32856968780873120937859724157942497279), (Int.negSucc 25413164096455936158563159640440307711), (Int.negSucc 18053147109429903361942586967514415103), (Int.negSucc 10787007911713748411800581985678655487), (Int.negSucc 3624019125825861736722778833926750207), (Int.ofNat 3427377001075568146668115849444851712), (Int.ofNat 10359572474914315014229012297063333888), (Int.ofNat 17165789123975561418808753778983960576), (Int.ofNat 23840066655926689224399897030033408000), (Int.ofNat 30377244047108402732160508117292941312), (Int.ofNat 36772935130834860778411627747251060736), (Int.ofNat 43023499257610851917459144128885424128), (Int.ofNat 49126007879534740932548311918418329600), (Int.ofNat 55078207886478483987286819304569307136), (Int.ofNat 60878482468355192947091124285004054528), (Int.ofNat 66525810233365353724460575544221630464), (Int.ofNat 72019723241894295489208003214520090624), (Int.ofNat 77360264558302395599967118115028860928), (Int.ofNat 82547945846461639367878143818464231424), (Int.ofNat 87583705475441979247828840770409857024), (Int.ofNat 92468867526709113994353113066060644352), (Int.ofNat 97205102035305984506741767375125741568), (Int.ofNat 101794386733328962667391918691592437760), (Int.ofNat 106238970509831531569877726159949529088), (Int.ofNat 110541338747222247766276659606487826432), (Int.ofNat 114704180649355719925153976555348688896), (Int.ofNat 118730358634900216130741103921593319424), (Int.ofNat 122622879831427664251431825851960786944), (Int.ofNat 126384869677965785078673965059758096384), (Int.ofNat 130019547613466159976595468427286544384), (Int.ofNat 133530204809236600459711924882039111680), (Int.ofNat 136920183885438964620809935213324926976), (Int.ofNat 140192860534030683117038802760642854912), (Int.ofNat 143351626966377962220215848226598682624), (Int.ofNat 146399877088513492316385934778518470656), (Int.ofNat 149340993306226299255508487988054065152), (Int.ofNat 146213419178664130436152849709326663680), (Int.ofNat 134383535484337712971078763960416075776), (Int.ofNat 121875340518826816758988569284624515072), (Int.ofNat 108711365030697318332427858004534099968), (Int.ofNat 94913728227418949182302289909145141248), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 32), ([(Int.negSucc 20642553227775414957252544269631094783), (Int.negSucc 19762979004610194255344071434456530943), (Int.negSucc 18863552572372865334379164051024379903), (Int.negSucc 17945959608493432835127155597191938047), (Int.negSucc 17011973137186419629149018631801143295), (Int.negSucc 16063439442947184408138795855286108159), (Int.negSucc 15102263255214454833996779446396256255), (Int.negSucc 14130392451615222108644230035507511295), (Int.negSucc 13149802532724991515608070068784594943), (Int.negSucc 12162481119127716099701988364086411263), (Int.negSucc 11170412713894224572409751312344809471), (Int.negSucc 10175563958847643288189827525275287551), (Int.negSucc 9179869593472089391086072937502998527), (Int.negSucc 8185219301453282622285408267524898815), (Int.negSucc 7193445601834457150755623092923400191), (Int.negSucc 6206312912807499150748562977846198271), (Int.negSucc 5225507884219585521951283810926591999), (Int.negSucc 4252631064532931336465218845970268159), (Int.negSucc 3289189937313189281910838549087780863), (Int.negSucc 2336593333431178845989229793732722687), (Int.negSucc 1396147199233434130644396994289729535), (Int.negSucc 469051677156537712484461771411685375), (Int.ofNat 443600564673037443129002730522148864), (Int.ofNat 1340824834326978818013872167988494336), (Int.ofNat 2221743842613230724755855064822710272), (Int.ofNat 3085586157313062614390073276235776000), (Int.ofNat 3931683794423303544326802302581080064), (Int.ofNat 4759469058584505572192575410292129792), (Int.ofNat 5568470745674290099457922324408303616), (Int.ofNat 6358309817873814979471880666428211200), (Int.ofNat 7128694658321335171723151083246190592), (Int.ofNat 7879416005570768857874462770689212416), (Int.ofNat 8610341662324043876076235084800196608), (Int.ofNat 9321411063817717009461224185295536128), (Int.ofNat 10012629783811130952023039925043593216), (Int.ofNat 10684064046236600196276954643696713728), (Int.ofNat 11335835302877564962628054474375036928), (Int.ofNat 11968114927728094986083698429021650944), (Int.ofNat 12581119071065162965855703733995831296), (Int.ofNat 13175103707960798398116981094712606720), (Int.ofNat 13750359908949027462893120517608308736), (Int.ofNat 14307209353564817609661570118219464704), (Int.ofNat 14846000101665036335685109929645965312), (Int.ofNat 15367102632055247163974962991205449728), (Int.ofNat 15870906153010038049814836644746887168), (Int.ofNat 16357815185688625794315068760127438848), (Int.ofNat 16828246417527613866847543831558094848), (Int.ofNat 17282625820181163080600924657245224960), (Int.ofNat 17721386024255950905277369148948611072), (Int.ofNat 18144963940794447586486255354342539264), (Int.ofNat 18553798618922870394964938286723760128), (Int.ofNat 18948329327105726217570942415674540032), (Int.ofNat 19328993845347226541855439715034988544), (Int.ofNat 19696226955287872268366012186558988288), (Int.ofNat 20050459114433122663884820076849790976), (Int.ofNat 20392115301578590072761093514239934464), (Int.ofNat 20721614020017107248576825208082530304), (Int.ofNat 21039366445766325197820960149554069504), (Int.ofNat 21345775708534594182167418337266499584), (Int.ofNat 21641236293578421212243232082075058176), (Int.ofNat 21926133553069374097816754678629662720), (Int.ofNat 22200843316473901514794153144431411200), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 26), ([(Int.negSucc 82399221230728805997522366663600635903), (Int.negSucc 78888210252400908865838362417759780863), (Int.negSucc 75297954882683952326536979852111642623), (Int.negSucc 71635183868063216361395330531551346687), (Int.negSucc 67906974618628811880785357850412056575), (Int.negSucc 64120696978745883834068358235380776959), (Int.negSucc 60283954088426939111722199045778702335), (Int.negSucc 56404521323021421929518180362224664575), (Int.negSucc 52490284320859355584003605325219364863), (Int.negSucc 48549177099908998317380362144038518783), (Int.negSucc 44589121233909893679764941884654354431), (Int.negSucc 40617966999563634360704412592648486911), (Int.negSucc 36643437328477396116101360095558893567), (Int.negSucc 32673075302282486440237887088226205695), (Int.negSucc 28714195817561068506921505260937674751), (Int.negSucc 24773841931600315859345388509941727231), (Int.negSucc 20858746272499222702818459387953151999), (Int.negSucc 16975297776033965560355634864413736959), (Int.negSucc 13129513889293442650699041418598416383), (Int.negSucc 9327018265772471464422999577254166527), (Int.negSucc 5573023873108152878761725897018966015), (Int.negSucc 1872321339719809167950609821577773055), (Int.ofNat 1770727712954962210821256859179024384), (Int.ofNat 5352192673855124399846056208751394816), (Int.ofNat 8868571653198833093278454445330399232), (Int.ofNat 12316785312235968922804772149395456000), (Int.ofNat 15694167248169914176106997102709571584), (Int.ofNat 18998451382042380503917852113189732352), (Int.ofNat 22227756800562445037099055077178474496), (Int.ofNat 25380570492197815228320177965970227200), (Int.ofNat 28455728405096939670371811835250737152), (Int.ofNat 31452395226883461894472848117958967296), (Int.ofNat 34370043263415588639353027202329346048), (Int.ofNat 37208430757325097185744832832280199168), (Int.ofNat 39967579957479368314453473643877892096), (Int.ofNat 42647755211044633784390695789965344768), (Int.ofNat 45249441319114156212648348869845843968), (Int.ofNat 47773322358095283562134286360446500864), (Int.ofNat 50220261138624608588495716819010584576), (Int.ofNat 52591279440632015635441503198060216320), (Int.ofNat 54887539135183662262081239881105801216), (Int.ofNat 57110324275801160112507740677077991424), (Int.ofNat 59261024218773486596861026305648361472), (Int.ofNat 61341117810478029243095024690966560768), (Int.ofNat 63352158660023541663827934381403537408), (Int.ofNat 65295761501213687553346775057052991488), (Int.ofNat 67173589632182854462169381410321727488), (Int.ofNat 68987343411030252142839551099676917760), (Int.ofNat 70738749776506017124235639594294444032), (Int.ofNat 72429552753646655699482419568557686784), (Int.ofNat 74061504902112939724764582120068743168), (Int.ofNat 75636359657101920460404151884858785792), (Int.ofNat 77155864512299062860846788591132606464), (Int.ofNat 78621754992771803253435220825240240128), (Int.ofNat 80035749362866193572826961057106886656), (Int.ofNat 81399544017471549747754318592930217984), (Int.ofNat 82714809503105611377443172184724865024), (Int.ofNat 83983187117880552279618175305697460224), (Int.ofNat 80504101719433196541713050610708774912), (Int.ofNat 65503679722627072777032289654082109440), (Int.ofNat 49933154929334324666734837389173194752), (Int.ofNat 33812699488624669820815661420796444672), (Int.ofNat 17161950565733238416828959910388563968), (Int.ofNat 0)], 26), ([(Int.negSucc 880086888254764359133280051840013041663), (Int.negSucc 842586597834633838010823356614677889023), (Int.negSucc 804239916528915294406390375139124445183), (Int.negSucc 765118712511453517263029209443134865407), (Int.negSucc 725298577950840334551153138325065302015), (Int.negSucc 684858228438040864418082123203068559359), (Int.negSucc 643878871340486840235254033723399602175), (Int.negSucc 602443553631124084293830915541241430015), (Int.negSucc 560636499976109812363647874920322433023), (Int.negSucc 518542451773247888423334014455061151743), (Int.negSucc 476246017506433978498094461645605568511), (Int.negSucc 433831044152509012584669352407378952191), (Int.negSucc 391380018545023657243210086864532799487), (Int.negSucc 348973506581829789143230588809627303935), (Int.negSucc 306689636969421791960042025071654469631), (Int.negSucc 264603634962105309830912616822642573311), (Int.negSucc 222787410192337047366275872464044031999), (Int.negSucc 181309201394931865158088184464523919359), (Int.negSucc 140233279520568738242075162227291193343), (Int.negSucc 99619709502276805881652699540486094847), (Int.negSucc 59524169833102285959464189679219245055), (Int.negSucc 19997828099284135087748856085475229695), (Int.ofNat 18912730236579501420657392166155321344), (Int.ofNat 57165523233324868600120011999837945856), (Int.ofNat 94723148021906825945945397080790925312), (Int.ofNat 131552714902422916017876563285508096000), (Int.ofNat 167625744647702555423158993757661036544), (Int.ofNat 202918033796242689958243335622447071232), (Int.ofNat 237409492751314606768539597991875444736), (Int.ofNat 271083961389176112771382515602764595200), (Int.ofNat 303929006743149884265975912190319788032), (Int.ofNat 335935707036318033323806082411618369536), (Int.ofNat 367098426090470808774508916703303303168), (Int.ofNat 397414581751472117305851467414359769088), (Int.ofNat 426884411654291900139431304180673806336), (Int.ofNat 455510739229436817367025022904920178688), (Int.ofNat 483298742524456581621891499857058725888), (Int.ofNat 510255728000112339618375780456961409024), (Int.ofNat 536390911135834239780747170139672150016), (Int.ofNat 561715205325044472946586336082652037120), (Int.ofNat 586241020241959553642616892186223968256), (Int.ofNat 609982070563142059963100293447741865984), (Int.ofNat 632953195679484042223836810890184753152), (Int.ofNat 655170190804666433277377317212088434688), (Int.ofNat 676649649675688986696535966592876412928), (Int.ofNat 697408818888179674181549388137609822208), (Int.ofNat 717465463742070568242701675333794398208), (Int.ofNat 736837745366145422812049060114108252160), (Int.ofNat 755544108790928961295047738126984282112), (Int.ofNat 773603181541590618469343270099950239744), (Int.ofNat 791033682299633591911200449094995673088), (Int.ofNat 807854339097960135958646664762094518272), (Int.ofNat 824083816509571241082902964734865178624), (Int.ofNat 839740651273446651009324379601211752448), (Int.ofNat 854843195770821638966579261146761527296), (Int.ofNat 869409568800358255562430721403538898944), (Int.ofNat 883457613080282750136274485500480323584), (Int.ofNat 897004858933414518322508527497625206784), (Int.ofNat 910068493631437939207018632921653182464), (Int.ofNat 922665335893337566048344735843925098496), (Int.ofNat 934811815052724175163658962740571013120), (Int.ofNat 946523954446536348777890413758591795200), (Int.negSucc 15179496296749903100109462326940270591), (Int.negSucc 15179496296749903100109462326940270591)], 25), ([(Int.negSucc 880086888254764359133280051840013041663), (Int.negSucc 842586597834633838010823356614677889023), (Int.negSucc 804239916528915294406390375139124445183), (Int.negSucc 765118712511453517263029209443134865407), (Int.negSucc 725298577950840334551153138325065302015), (Int.negSucc 684858228438040864418082123203068559359), (Int.negSucc 643878871340486840235254033723399602175), (Int.negSucc 602443553631124084293830915541241430015), (Int.negSucc 560636499976109812363647874920322433023), (Int.negSucc 518542451773247888423334014455061151743), (Int.negSucc 476246017506433978498094461645605568511), (Int.negSucc 433831044152509012584669352407378952191), (Int.negSucc 391380018545023657243210086864532799487), (Int.negSucc 348973506581829789143230588809627303935), (Int.negSucc 306689636969421791960042025071654469631), (Int.negSucc 264603634962105309830912616822642573311), (Int.negSucc 222787410192337047366275872464044031999), (Int.negSucc 181309201394931865158088184464523919359), (Int.negSucc 140233279520568738242075162227291193343), (Int.negSucc 99619709502276805881652699540486094847), (Int.negSucc 59524169833102285959464189679219245055), (Int.negSucc 19997828099284135087748856085475229695), (Int.ofNat 18912730236579501420657392166155321344), (Int.ofNat 57165523233324868600120011999837945856), (Int.ofNat 94723148021906825945945397080790925312), (Int.ofNat 131552714902422916017876563285508096000), (Int.ofNat 167625744647702555423158993757661036544), (Int.ofNat 202918033796242689958243335622447071232), (Int.ofNat 237409492751314606768539597991875444736), (Int.ofNat 271083961389176112771382515602764595200), (Int.ofNat 303929006743149884265975912190319788032), (Int.ofNat 335935707036318033323806082411618369536), (Int.ofNat 367098426090470808774508916703303303168), (Int.ofNat 397414581751472117305851467414359769088), (Int.ofNat 426884411654291900139431304180673806336), (Int.ofNat 455510739229436817367025022904920178688), (Int.ofNat 483298742524456581621891499857058725888), (Int.ofNat 510255728000112339618375780456961409024), (Int.ofNat 536390911135834239780747170139672150016), (Int.ofNat 561715205325044472946586336082652037120), (Int.ofNat 586241020241959553642616892186223968256), (Int.ofNat 609982070563142059963100293447741865984), (Int.ofNat 632953195679484042223836810890184753152), (Int.ofNat 655170190804666433277377317212088434688), (Int.ofNat 676649649675688986696535966592876412928), (Int.ofNat 697408818888179674181549388137609822208), (Int.ofNat 717465463742070568242701675333794398208), (Int.ofNat 736837745366145422812049060114108252160), (Int.ofNat 755544108790928961295047738126984282112), (Int.ofNat 773603181541590618469343270099950239744), (Int.ofNat 791033682299633591911200449094995673088), (Int.ofNat 807854339097960135958646664762094518272), (Int.ofNat 824083816509571241082902964734865178624), (Int.ofNat 839740651273446651009324379601211752448), (Int.ofNat 854843195770821638966579261146761527296), (Int.ofNat 869409568800358255562430721403538898944), (Int.ofNat 883457613080282750136274485500480323584), (Int.ofNat 897004858933414518322508527497625206784), (Int.ofNat 910068493631437939207018632921653182464), (Int.ofNat 922665335893337566048344735843925098496), (Int.ofNat 934811815052724175163658962740571013120), (Int.ofNat 946523954446536348777890413758591795200), (Int.ofNat 957817358593695488145041655585629536256), (Int.negSucc 11190257700580000782992682001201364991)], 23)]⟩
-- subcell a ∈ [10399/12000, 889/1000]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(Int.ofNat 15985640968542135604), (Int.ofNat 16399155481527791387)⟩, [(Int.negSucc 23188725256687714303), (Int.negSucc 22199516014485438463), (Int.negSucc 21189150548456112127), (Int.negSucc 20159419507758071807), (Int.negSucc 19112201951790497791), (Int.negSucc 18049451231545393151), (Int.negSucc 16973180166920470527), (Int.negSucc 15885445754756530175), (Int.negSucc 14788333647094087679), (Int.negSucc 13683942637902495743), (Int.negSucc 12574369389521928191), (Int.negSucc 11461693617123360767), (Int.negSucc 10347963932429254655), (Int.negSucc 9235184525640728575), (Int.negSucc 8125302839854497791), (Int.negSucc 7020198365476421631), (Int.negSucc 5921672652761595903), (Int.negSucc 4831440612777525247), (Int.negSucc 3751123147743559679), (Int.negSucc 2682241125443436543), (Int.negSucc 1626210686621188095), (Int.negSucc 584339851738873855), (Int.ofNat 442173626020528128), (Int.ofNat 1452243232304922624), (Int.ofNat 2444893570981691392), (Int.ofNat 3419259245936246784), (Int.ofNat 4374582846648483840), (Int.ofNat 5310212143226814464), (Int.ofNat 6225596598676619264), (Int.ofNat 7120283304854552576), (Int.ofNat 7993912446345543680), (Int.ofNat 8846212391969488896), (Int.ofNat 9676994507484168192), (Int.ofNat 10486147776558137344), (Int.ofNat 11273633309671817216), (Int.ofNat 12039478811947958272), (Int.ofNat 12783773073480351744), (Int.ofNat 13506660536971952128), (Int.ofNat 14208335989910274048), (Int.ofNat 14889039420236759040), (Int.ofNat 15549051068091465728), (Int.ofNat 16188686698496917504), (Int.ofNat 16808293114610450432), (Int.ofNat 17408243924832616448), (Int.ofNat 17988935572747452416), (Int.ofNat 18550783634139250688), (Int.ofNat 19094219381673033728), (Int.ofNat 19619686614822813696), (Int.ofNat 20127638749645373440), (Int.ofNat 20618536161034371072), (Int.ofNat 21092843768411848704), (Int.ofNat 21551028854153281536), (Int.ofNat 21993559103404769280), (Int.ofNat 22420900853045002240), (Int.ofNat 22833517537209090048), (Int.ofNat 23231868316455796736), (Int.ofNat 23616406878062379008), (Int.ofNat 23987580394344022016), (Int.ofNat 24345828627119603712), (Int.ofNat 24691583165975756800), (Int.ofNat 25025266789088493568), (Int.ofNat 25347292935328104448), (Int.ofNat 25658065277497114624), (Int.ofNat 25957977386819518464)], [(Int.negSucc 21550091772719267839), (Int.negSucc 20633216159032803327), (Int.negSucc 19663834051183116287), (Int.negSucc 18646550278911819775), (Int.negSucc 17586184502567239679), (Int.negSucc 16487735261543792639), (Int.negSucc 15356342363488255999), (Int.negSucc 14197248206508654591), (Int.negSucc 13015758637476347903), (Int.negSucc 11817203943404994559), (Int.negSucc 10606900552774189055), (Int.negSucc 9390113989742034943), (Int.negSucc 8172023577785139199), (Int.negSucc 6957689333235056639), (Int.negSucc 5752021425628119039), (Int.negSucc 4559752511841370111), (Int.negSucc 3385413179734491135), (Int.negSucc 2233310663583727615), (Int.negSucc 1107510922978525183), (Int.negSucc 11824108954189823), (Int.ofNat 1050206621294133248), (Int.ofNat 2075313035404115968), (Int.ofNat 3060506646426943488), (Int.ofNat 4003080606975000576), (Int.ofNat 4900608894050500608), (Int.ofNat 5750943026264408064), (Int.ofNat 6552206571999330304), (Int.ofNat 7302787716767285248), (Int.ofNat 8001330160898932736), (Int.ofNat 8646722615915839488), (Int.ofNat 9238087160186273792), (Int.ofNat 9774766702284767232), (Int.ofNat 10256311785594290176), (Int.ofNat 10682466949704712192), (Int.ofNat 11029071572177518592), (Int.ofNat 11315367223100440576), (Int.ofNat 11546033207417765888), (Int.ofNat 11721499259273478144), (Int.ofNat 11842318559986319360), (Int.ofNat 11909154762047619072), (Int.ofNat 11922769543279149056), (Int.ofNat 11884010749351165952), (Int.ofNat 11793801168147185664), (Int.ofNat 11653127965687939072), (Int.ofNat 11463032800895041536), (Int.ofNat 11224602626643460096), (Int.ofNat 10938961174888185856), (Int.ofNat 10607261116352430080), (Int.ofNat 10230676878855766016), (Int.ofNat 9810398103310696448), (Int.ofNat 9347623712104382464), (Int.ofNat 8843556562149572608), (Int.ofNat 8299398651650768896), (Int.ofNat 7716346849480671232), (Int.ofNat 7095589113931235328), (Int.ofNat 6438301168274767872), (Int.ofNat 5745643600385933312), (Int.ofNat 5018759354195640320), (Int.ofNat 4258771581536305152), (Int.ofNat 3466781824531824640), (Int.ofNat 2643868499239239680), (Int.ofNat 1791085653094563840), (Int.ofNat 909461970208423936), (Int.ofNat 0)], [((Int.ofNat 8280586112758448128), (Int.ofNat 8571601571375218688)), ((Int.ofNat 8272990170584711168), (Int.ofNat 8568909723288469504)), ((Int.ofNat 8260338074714636288), (Int.ofNat 8560837120241958912)), ((Int.ofNat 8242641498953220096), (Int.ofNat 8547392569351340032)), ((Int.ofNat 8219916711294402560), (Int.ofNat 8528590694292389888)), ((Int.ofNat 8192184499698663424), (Int.ofNat 8504451853847625728)), ((Int.ofNat 8159470077805068288), (Int.ofNat 8475002029264076800)), ((Int.ofNat 8121802971953496064), (Int.ofNat 8440272682016047104)), ((Int.ofNat 8079216890372685824), (Int.ofNat 8400300583784808448)), ((Int.ofNat 8031749575926611968), (Int.ofNat 8355127620618158080)), ((Int.ofNat 7979442644096909312), (Int.ofNat 8304800573853532160)), ((Int.ofNat 7922341407442862080), (Int.ofNat 8249370880405143552)), ((Int.ofNat 7860494688451559424), (Int.ofNat 8188894374965280768)), ((Int.ofNat 7793954622338498560), (Int.ofNat 8123431017391325184)), ((Int.ofNat 7722776451627352064), (Int.ofNat 8053044607862177792)), ((Int.ofNat 7647018314186620928), (Int.ofNat 7977802492907880448)), ((Int.ofNat 7566741026551889920), (Int.ofNat 7897775265198112768)), ((Int.ofNat 7482007864110743552), (Int.ofNat 7813036459908136960)), ((Int.ofNat 7392884339811287040), (Int.ofNat 7723662250212327424)), ((Int.ofNat 7299437982971330560), (Int.ofNat 7629731144589639680)), ((Int.ofNat 7201738119647854592), (Int.ofNat 7531323687937507328)), ((Int.ofNat 7099855655791493120), (Int.ofNat 7428522169027526656)), ((Int.ofNat 6993862864662429696), (Int.ofNat 7321410335728992256)), ((Int.ofNat 6883833179178795008), (Int.ofNat 7210073119912886272)), ((Int.ofNat 6769840990841733120), (Int.ofNat 7094596373227503616)), ((Int.ofNat 6651961455287468032), (Int.ofNat 6975066615104667648)), ((Int.ofNat 6530270305925988352), (Int.ofNat 6851570793667624960)), ((Int.ofNat 6404843675817345024), (Int.ofNat 6724196060429811712)), ((Int.ofNat 6275757928288878592), (Int.ofNat 6593029559203921920)), ((Int.ofNat 6143089496947687424), (Int.ofNat 6458158229489713152)), ((Int.ofNat 6006914735054782464), (Int.ofNat 6319668624474767360)), ((Int.ofNat 5867309774462255104), (Int.ofNat 6177646743631429632)), ((Int.ofNat 5724350394298007552), (Int.ofNat 6032177879809261568)), ((Int.ofNat 5578111899364491264), (Int.ofNat 5883346480286138368)), ((Int.ofNat 5428669007882354688), (Int.ofNat 5731236021710880768)), ((Int.ofNat 5276095748864212992), (Int.ofNat 5575928898199224320)), ((Int.ofNat 5120465368514560000), (Int.ofNat 5417506322180472832)), ((Int.ofNat 4961850245639045120), (Int.ofNat 5256048237306970112)), ((Int.ofNat 4800321815509467136), (Int.ofNat 5091633242872741888)), ((Int.ofNat 4635950502218039296), (Int.ofNat 4924338529003110400)), ((Int.ofNat 4468805658631733248), (Int.ofNat 4754239821960970240)), ((Int.ofNat 4298955514181582848), (Int.ofNat 4581411338965745664)), ((Int.ofNat 4126467129463537664), (Int.ofNat 4405925751702945792)), ((Int.ofNat 3951406357734752256), (Int.ofNat 4227854157836451840)), ((Int.ofNat 3773837812650999808), (Int.ofNat 4047266060221546496)), ((Int.ofNat 3593824841792225280), (Int.ofNat 3864229352560394240)), ((Int.ofNat 3411429505875574784), (Int.ofNat 3678810311499972608)), ((Int.ofNat 3226712562766708736), (Int.ofNat 3491073594283261952)), ((Int.ofNat 3039733456490725376), (Int.ofNat 3301082241316159488)), ((Int.ofNat 2850550310236061696), (Int.ofNat 3108897683398459392)), ((Int.ofNat 2659219923569475584), (Int.ofNat 2914579752914255872)), ((Int.ofNat 2465797773157466112), (Int.ofNat 2718186698629447680)), ((Int.ofNat 2270338016675364864), (Int.ofNat 2519775203576250368)), ((Int.ofNat 2072893499820212224), (Int.ofNat 2319400405705949184)), ((Int.ofNat 1873515765924102144), (Int.ofNat 2117115920974348288)), ((Int.ofNat 1672255067849228288), (Int.ofNat 1912973868306268160)), ((Int.ofNat 1469160382198185984), (Int.ofNat 1707024896472645632)), ((Int.ofNat 1264279425168441344), (Int.ofNat 1499318212293033984)), ((Int.ofNat 1057658670252294144), (Int.ofNat 1289901610012508160)), ((Int.ofNat 849343367195131904), (Int.ofNat 1078821501718757376)), ((Int.ofNat 639377562245529600), (Int.ofNat 866122948447043584)), ((Int.ofNat 427804119512645632), (Int.ofNat 651849691754921984)), ((Int.ofNat 214664743095369728), (Int.ofNat 436044185867386880)), ((Int.ofNat 0), (Int.ofNat 218747629872349184))], [(Int.ofNat 418427197594796032), (Int.ofNat 308655338729504768)], [(0, 8, 47), (8, 8, 50), (16, 8, 51), (24, 8, 49), (32, 8, 46), (40, 8, 38), (48, 8, 31), (56, 6, 26)], [25, 23], [([(Int.negSucc 397529027696306119562700773530208829439), (Int.negSucc 380615657903206522072277713542392578047), (Int.negSucc 362733714250070234251106567898066321407), (Int.negSucc 343968140852643798225799320091561558015), (Int.negSucc 324407844751894987484081157703603322879), (Int.negSucc 304145032724774960910869603442480906239), (Int.negSucc 283274517487531915512969039441821695999), (Int.negSucc 261893004216397084525861550799739420671), (Int.negSucc 240098368510700728950485273809061412863), (Int.negSucc 217988936810823226992921829312519208959), (Int.negSucc 195662779912313839104121684215774314495), (Int.negSucc 173217029591731036458036555229643669503), (Int.negSucc 150747227503722743540687508820144947199), (Int.negSucc 128346714474565942699762191666763530239), (Int.negSucc 106106067145055871301079505599872368639), (Int.negSucc 84112587625392036193072449474623700991), (Int.negSucc 62449850510325433469187343564486475775), (Int.negSucc 41197310248215473530070286249236627455), (Int.negSucc 20429970555022705109370298509603897343), (Int.negSucc 218116311777597180005118611589955583), (Int.ofNat 19372892767528083887489391361437728768), (Int.ofNat 38282768436933057110485513362145804288), (Int.ofNat 56456382842524913851520925001851076608), (Int.ofNat 73843803463297726648156958578301730816), (Int.ofNat 90400278073894392013464401876015382528), (Int.ofNat 106086174187984243703255245857094631424), (Int.ofNat 120866877751749422806809233360120971264), (Int.ofNat 134712656035835826694581512647651360768), (Int.ofNat 147598489727355880545649051463504101376), (Int.ofNat 159503879172155863547310185852707012608), (Int.ofNat 170412629574578447321790256246132047872), (Int.ofNat 180312619737264987004709763417649446912), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 47), ([(Int.negSucc 397529027696825266503544797941731426303), (Int.negSucc 380615657903206522072277713542392578047), (Int.negSucc 363249912274504975219086271812498096127), (Int.negSucc 345597023861422651871852399786415095807), (Int.negSucc 327644360564815904955842202128762273791), (Int.negSucc 309425409077549736219432576845875249151), (Int.negSucc 290974675580020403606567038879717654527), (Int.negSucc 272327423586933741787010843016142258175), (Int.negSucc 240098368510700728950485273809061412863), (Int.negSucc 217988936810823226992921829312519208959), (Int.negSucc 195662779912313839104121684215774314495), (Int.negSucc 173217029591731036458036555229643669503), (Int.negSucc 150747227503722743540687508820144947199), (Int.negSucc 128346714474565942699762191666763530239), (Int.negSucc 106106067145055871301079505599872368639), (Int.negSucc 84112587625392036193072449474623700991), (Int.negSucc 62449850510325433469187343564486475775), (Int.negSucc 41197310248215473530070286249236627455), (Int.negSucc 20429970555022705109370298509603897343), (Int.negSucc 218116311777597180005118611589955583), (Int.ofNat 19372892767528083887489391361437728768), (Int.ofNat 38282768436933057110485513362145804288), (Int.ofNat 56456382842524913851520925001851076608), (Int.ofNat 73843803463297726648156958578301730816), (Int.ofNat 90400278073894392013464401876015382528), (Int.ofNat 106086174187984243703255245857094631424), (Int.ofNat 120866877751749422806809233360120971264), (Int.ofNat 134712656035835826694581512647651360768), (Int.ofNat 147598489727355880545649051463504101376), (Int.ofNat 159503879172155863547310185852707012608), (Int.ofNat 170412629574578447321790256246132047872), (Int.ofNat 180312619737264987004709763417649446912), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 47), ([(Int.negSucc 354649213441065607376055725811222708223), (Int.negSucc 339520211057698663000604327329277149183), (Int.negSucc 324067644612202745613876201609198829567), (Int.negSucc 308318900358394019547164412544599195647), (Int.negSucc 292302716699550437141934233295049981951), (Int.negSucc 276048968257291762588791859744302170111), (Int.negSucc 259588439172859931485950285808264019967), (Int.negSucc 242952589231282590990823934679010246655), (Int.negSucc 240098368510700728950485273809061412863), (Int.negSucc 217988936810823226992921829312519208959), (Int.negSucc 195662779912313839104121684215774314495), (Int.negSucc 175295562003476471378808686858005905407), (Int.negSucc 158262139411658230991564493564502081535), (Int.negSucc 141243250404935065422802906850898477055), (Int.negSucc 124268679249359810533902488901833981951), (Int.negSucc 107367170940042354977598122830166228991), (Int.negSucc 62449850510325433469187343564486475775), (Int.negSucc 41197310248215473530070286249236627455), (Int.negSucc 20429970555022705109370298509603897343), (Int.negSucc 218116311777597180005118611589955583), (Int.ofNat 19372892767528083887489391361437728768), (Int.ofNat 38282768436933057110485513362145804288), (Int.ofNat 56456382842524913851520925001851076608), (Int.ofNat 73843803463297726648156958578301730816), (Int.ofNat 90400278073894392013464401876015382528), (Int.ofNat 106086174187984243703255245857094631424), (Int.ofNat 120866877751749422806809233360120971264), (Int.ofNat 134712656035835826694581512647651360768), (Int.ofNat 147598489727355880545649051463504101376), (Int.ofNat 159503879172155863547310185852707012608), (Int.ofNat 170412629574578447321790256246132047872), (Int.ofNat 180312619737264987004709763417649446912), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 50), ([(Int.negSucc 389584524621958677193256251831179280383), (Int.negSucc 372965214672444465767658573983062687743), (Int.negSucc 355990467444200145630247921558579314687), (Int.negSucc 338690366919565972736325600718218067967), (Int.negSucc 321096482426077748095290168258573893631), (Int.negSucc 303241631434692391787981272514341896191), (Int.negSucc 285159630529733522150835906477018841087), (Int.negSucc 266885038494726374978177107346583453695), (Int.negSucc 248452895537777980344478416204233441279), (Int.negSucc 229898462659300333359303004824350490623), (Int.negSucc 211256965047053757615422295724661932031), (Int.negSucc 192563343166167960442911637465756336127), (Int.negSucc 173852014925139220013644089328744267775), (Int.negSucc 155156651924200483080158552414639620095), (Int.negSucc 136509972378116199497172027387917893631), (Int.negSucc 117943552855593485383810197395207094271), (Int.negSucc 62449850510325433469187343564486475775), (Int.negSucc 41197310248215473530070286249236627455), (Int.negSucc 20429970555022705109370298509603897343), (Int.negSucc 218116311777597180005118611589955583), (Int.ofNat 19372892767528083887489391361437728768), (Int.ofNat 38282768436933057110485513362145804288), (Int.ofNat 56456382842524913851520925001851076608), (Int.ofNat 73843803463297726648156958578301730816), (Int.ofNat 90400278073894392013464401876015382528), (Int.ofNat 106086174187984243703255245857094631424), (Int.ofNat 120866877751749422806809233360120971264), (Int.ofNat 134712656035835826694581512647651360768), (Int.ofNat 147598489727355880545649051463504101376), (Int.ofNat 159503879172155863547310185852707012608), (Int.ofNat 170412629574578447321790256246132047872), (Int.ofNat 180312619737264987004709763417649446912), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 50), ([(Int.negSucc 319254632609696415370654748696970788863), (Int.negSucc 305635529804451737108504098284108775423), (Int.negSucc 291725155168153492467790219735149314047), (Int.negSucc 277548161760978532378279756285951868927), (Int.negSucc 263130419845802306916727676870089244671), (Int.negSucc 248498822507363481203353517257949970431), (Int.negSucc 233681081578453226317336070750835048447), (Int.negSucc 218705517105275875786537538709740322815), (Int.negSucc 203600843649264875878115982606996602879), (Int.negSucc 188395956705545207605737616011536891903), (Int.negSucc 173119722421682517423479221270528131071), (Int.negSucc 157800773622271213985424883395002892287), (Int.negSucc 142467314910003963130590862939307114495), (Int.negSucc 127146939306888456992691266749743497215), (Int.negSucc 111866458559732158038412096839113244671), (Int.negSucc 96651748865366671590943743715009626111), (Int.negSucc 81527613366631970740539179155496894463), (Int.negSucc 66517662386939714221411371841872723967), (Int.negSucc 51644211967245434403920835309868154879), (Int.negSucc 36928200907770801785699763232863944703), (Int.negSucc 22389126161796128744737516005187649535), (Int.negSucc 8044996118632955484989677977989021695), (Int.ofNat 6087698955515815399261776493619970048), (Int.ofNat 19994000293556969688913692389994921984), (Int.ofNat 90400278073894392013464401876015382528), (Int.ofNat 106086174187984243703255245857094631424), (Int.ofNat 120866877751749422806809233360120971264), (Int.ofNat 134712656035835826694581512647651360768), (Int.ofNat 147598489727355880545649051463504101376), (Int.ofNat 159503879172155863547310185852707012608), (Int.ofNat 170412629574578447321790256246132047872), (Int.ofNat 180312619737264987004709763417649446912), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 51), ([(Int.negSucc 366278681527485976813023608304717266943), (Int.negSucc 350653576957144970339097662539593416703), (Int.negSucc 334694298184311415138616544840392900607), (Int.negSucc 318429129498248027058542756400451289087), (Int.negSucc 301887751676644174309877865907342016511), (Int.negSucc 285101018973797641009856904069981929471), (Int.negSucc 268100724988111334125662412744329003007), (Int.negSucc 250919361117124979501255123998485774335), (Int.negSucc 233589871383033365039557160133438996479), (Int.negSucc 216145407392032292243758114611904118783), (Int.negSucc 198619087080061155550992860541628710911), (Int.negSucc 181043760693191933951276089438422171647), (Int.negSucc 163451787181403925124721216888154095615), (Int.negSucc 145874823832291424786953848703456116735), (Int.negSucc 128343631581693670194193100309646016511), (Int.negSucc 110887898015287807272028284016501194751), (Int.negSucc 93536079611161250065930034337277804543), (Int.negSucc 76315264333735903849584724830142332927), (Int.negSucc 59251055225922343187327329524755988479), (Int.negSucc 42367475231648643015210637202328387583), (Int.negSucc 25686893073595317739957899162294419455), (Int.negSucc 9229969655065620728705339505629986815), (Int.ofNat 6984375853015775345085355144519876608), (Int.ofNat 22938981358298349528254581202132926464), (Int.ofNat 90400278073894392013464401876015382528), (Int.ofNat 106086174187984243703255245857094631424), (Int.ofNat 120866877751749422806809233360120971264), (Int.ofNat 134712656035835826694581512647651360768), (Int.ofNat 147598489727355880545649051463504101376), (Int.ofNat 159503879172155863547310185852707012608), (Int.ofNat 170412629574578447321790256246132047872), (Int.ofNat 180312619737264987004709763417649446912), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 51), ([(Int.negSucc 272110868711767183213472826734235615231), (Int.negSucc 260502874600243556529056757999323840511), (Int.negSucc 248646620251017600578205152446328602623), (Int.negSucc 236563118250707996215221175364893016063), (Int.negSucc 224274418646473954792441877102105460735), (Int.negSucc 211803443269052146643166422880397295615), (Int.negSucc 199173811794162734745767800271299149823), (Int.negSucc 186409662297145849742844157150372036607), (Int.negSucc 173535469111208380101002322236607037439), (Int.negSucc 160575860785092256929956508736004554751), (Int.negSucc 147555440853681977796271248069346983935), (Int.negSucc 134498613983279069545628083489282719743), (Int.negSucc 121429419853050081100914283655303528447), (Int.negSucc 108371376872508823139610294957069303807), (Int.negSucc 95347337545488428684262910459417460735), (Int.negSucc 82379356976847510667025128918096019455), (Int.negSucc 69488575673427886294667666195618988031), (Int.negSucc 56695117464166962516102945228753731583), (Int.negSucc 44018003019934819153586637730417213439), (Int.negSucc 31475079145557829938309827723528241151), (Int.negSucc 19082963713894944282446478031840083967), (Int.negSucc 6857005847430639099997532518296322047), (Int.ofNat 5188739275919324851076998815887130624), (Int.ofNat 17041521823598663812982670286538145792), (Int.ofNat 28689895893081610422512677089009729536), (Int.ofNat 40123706390204361149944976301015171072), (Int.ofNat 51334065390671131250894326217803038720), (Int.ofNat 62313319224845698140082290303290048512), (Int.ofNat 73055007550548594952254386472497446912), (Int.ofNat 83553815663027050554313365459784695808), (Int.ofNat 93805521265277371688520564067469885440), (Int.ofNat 103806936868743416277082428716894650368), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 49), ([(Int.negSucc 329029292211731341482291205157869846527), (Int.negSucc 314993211607548554709508873403810971647), (Int.negSucc 300656941265696604445464520940842909695), (Int.negSucc 286045889052224404889972507547015315455), (Int.negSucc 271186717303128963089484608676240031743), (Int.negSucc 256107142492137289726060935812443275263), (Int.negSucc 240835724908741929300792171147082858495), (Int.negSucc 225401651677595845671387222925306232831), (Int.negSucc 209834516517503951647200714958842101759), (Int.negSucc 194164099620632490128579465898369220607), (Int.negSucc 178420150933050420919931197581944684543), (Int.negSucc 162632179934176445483205957113585074175), (Int.negSucc 146829254770603212748832395572849672191), (Int.negSucc 131039813283394952660755130631829061631), (Int.negSucc 115291488118013711320043351155088031743), (Int.negSucc 99610947726093339681178232440041242623), (Int.negSucc 84023754651445817350963263292181577727), (Int.negSucc 68554242097750996580545736602902593535), (Int.negSucc 53225409359022391440020005415823605759), (Int.negSucc 38058836321385324953480692658453086207), (Int.negSucc 23074616878812979004833077844112310271), (Int.negSucc 8291310785757823262251243956015726591), (Int.ofNat 6274086807004186758545563166699421696), (Int.ofNat 20606159137909382129873881327120416768), (Int.ofNat 34691066123227895854444017354952146944), (Int.ofNat 48516528490687810530982487761656741888), (Int.ofNat 62071799196431164146634431749035130880), (Int.ofNat 75347623624811213753899098541442203648), (Int.ofNat 88336190100297250736465122338430517248), (Int.ofNat 101031072221946904394052495826204229632), (Int.ofNat 113427164499482590568744179625371893760), (Int.ofNat 125520612705733871110604884587023695872), (Int.ofNat 189195558649028901688438400962753724416), (Int.ofNat 197056733897063550414976407274648502272), (Int.ofNat 203450460662584128347841524171823644672), (Int.ofNat 208731683264575357977801056189012770816), (Int.ofNat 212986719643787359050078520796940075008), (Int.ofNat 216223496995993931980287339915015880704), (Int.ofNat 218452219715408267886590239119780085760), (Int.ofNat 219685130029691802466782743837490020352), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 49), ([(Int.negSucc 215003564999075082629933978253386579967), (Int.negSucc 205831714832702349124420079465883762687), (Int.negSucc 196463706253377511626386545662572363775), (Int.negSucc 186916141982830343060179768262667534335), (Int.negSucc 177206444473791498192461035324114468863), (Int.negSucc 167352725003285746517028505637810601983), (Int.negSucc 157373646238144438785668613875827736575), (Int.negSucc 147288280449441912732437301685955592191), (Int.negSucc 137115965596427528957507045367018946559), (Int.negSucc 126876161489013833181444613153329512447), (Int.negSucc 116588308172858646382091326767092465663), (Int.negSucc 106271688561144679511163953326017478655), (Int.negSucc 95945297178959119945658607133997924351), (Int.negSucc 85627716679440801291907487119276244991), (Int.negSucc 75337003562194239913537934050002468863), (Int.negSucc 65090584276201350886845777882480902143), (Int.negSucc 54905162617081899107641069269489287167), (Int.negSucc 44796639070485199395318189411392290815), (Int.negSucc 34780042481326935832212538202322370559), (Int.negSucc 24869474185138757170911759359748866047), (Int.negSucc 15078064498707678941492369326270840831), (Int.negSucc 5417941258269693751071528286790090751), (Int.ofNat 4099790087234877726868006981154635776), (Int.ofNat 13465055484293509495592974068542865408), (Int.ofNat 22668811156524455429126505608001880064), (Int.ofNat 31703033236823635234212231355331248128), (Int.ofNat 40560699089828917279527598111881953280), (Int.ofNat 49235761304553362663122973444106354688), (Int.ofNat 57723115356483580624318230247965196288), (Int.ofNat 66018561926150367221607266356132052992), (Int.ofNat 74118764840645316661691494953448898560), (Int.ofNat 82021205562556789476612258408727314432), (Int.ofNat 89724135093864874713125094295458545664), (Int.ofNat 97226524102134545862108896515114139648), (Int.ofNat 104528012007590155095940870897634639872), (Int.ofNat 111628855689387160466635003508528513024), (Int.ofNat 118529878400485368871797575304188264448), (Int.ofNat 125232419399327387565027829339469643776), (Int.ofNat 131738284736214354968709342705185980416), (Int.ofNat 138049699555581575407291418348806471680), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 46), ([(Int.negSucc 279757031108731942393617966759982137343), (Int.negSucc 267822858890101041217760269001088303103), (Int.negSucc 255633450460690484756593739583778193407), (Int.negSucc 243210408848987106169458441175997349887), (Int.negSucc 230576403696076071485478763637308915711), (Int.negSucc 217755000923248309522064881066727964671), (Int.negSucc 204770483905829864534203223645574135807), (Int.negSucc 191647668985504562196672779544938151935), (Int.negSucc 178411718210479956820673901518892564479), (Int.negSucc 165087952177868461322838953825805533183), (Int.negSucc 151701665768049727027969166294082650111), (Int.negSucc 138277949404725081174789787313082728447), (Int.negSucc 124841518268527620371892198591971721215), (Int.negSucc 111416551623053582255159445032152334335), (Int.negSucc 98026544114643352952424493886012915711), (Int.negSucc 84694170584200009203087929129882877951), (Int.negSucc 71441165574919858338004752494906834943), (Int.negSucc 58288218384017383510689619818712137727), (Int.negSucc 45254884152518378533432734977076756479), (Int.negSucc 32359511170429193290774900657811881983), (Int.negSucc 19619184263491523791085495369183789055), (Int.negSucc 7049683855900516686395440014521532415), (Int.ofNat 5334539931832165391080997410106769408), (Int.ofNat 17520379004024914141183808865633828864), (Int.ofNat 29496065834727267067345760886364045312), (Int.ofNat 41251159977339847186989111672909594624), (Int.ofNat 52776523761892030564723261874362122240), (Int.ofNat 64064288454934640989636828617563439104), (Int.ofNat 75107812182305758927973137373047291904), (Int.ofNat 85901630899037633986560967067184398336), (Int.ofNat 96441403663955058195017130536578580480), (Int.ofNat 106723853421865855745147181552271097856), (Int.ofNat 116746704422163438118303700908467290112), (Int.ofNat 126508617324330134471715530492329590784), (Int.ofNat 136009122951366421458657218459259109376), (Int.ofNat 145248555547729524577666493867194580992), (Int.ofNat 154227986308698871147393519291081949184), (Int.ofNat 162949157842429785109124440926252433408), (Int.ofNat 171414420134469165138078009494788374528), (Int.ofNat 179626668484720580421951773423897149440), (Int.ofNat 219936278414689380229880847239789674496), (Int.ofNat 219221304862494228152458893248725778432), (Int.ofNat 217557231805027884216664092785743233024), (Int.ofNat 214962269241233033223509789976247140352), (Int.ofNat 211455632386648809997432899096255922176), (Int.ofNat 207057371982779914342792722774948315136), (Int.ofNat 201788217225407516455893602381433143296), (Int.ofNat 195669431136363952223828746628791009280), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 46), ([(Int.negSucc 149646702200599840973580399657497919487), (Int.negSucc 143262914422561802242289345966278443007), (Int.negSucc 136742596538116867086037288834266300415), (Int.negSucc 130097304367534459618117171051417829375), (Int.negSucc 123339164279953619636627377205830221823), (Int.negSucc 116480782079745125392037974268385951743), (Int.negSucc 109535147349410049238656471414096265215), (Int.negSucc 102515534764043954411714432301973635071), (Int.negSucc 95435403922928224222190428396411944959), (Int.negSucc 88308299235797997423438128662255239167), (Int.negSucc 81147751356079111464451594224742170623), (Int.negSucc 73967181569909894238734975013010538495), (Int.negSucc 66779810439652539043237223837447749631), (Int.negSucc 59598571856707293298784668617248079871), (Int.negSucc 52436033499285045895219431060038221823), (Int.negSucc 45304324517994168420093268902547554303), (Int.negSucc 38215071082515807298418312305797234687), (Int.negSucc 31179340243021052308550974416204333055), (Int.negSucc 24207592370618289722479012108786728959), (Int.negSucc 17309642271675704439821240800292896767), (Int.negSucc 10494628904452125809474170375804813311), (Int.negSucc 3770993481062120568019436896394412031), (Int.ofNat 2853534388009093124781359534142652416), (Int.ofNat 9371942963742451236607728559249686528), (Int.ofNat 15777937600228367092071130380604801024), (Int.ofNat 22065933528437421767145987032689410048), (Int.ofNat 28231042856288826579326277922565652480), (Int.ofNat 34269056467012582972914757293999915008), (Int.ofNat 40176421511335078507714488793309380608), (Int.ofNat 45950215180464487584991192762781007872), (Int.ofNat 51588115432560638584815935548251176960), (Int.ofNat 57088369316140972125754349868036390912), (Int.ofNat 62449759494247209496718714076999450624), (Int.ofNat 67671569531296663996960430483065274368), (Int.ofNat 72753548456686563706442085889004797952), (Int.ofNat 77695875063352172457043227297011728384), (Int.ofNat 82499122351515661054044727468955271168), (Int.ofNat 87164222471345476001926157239022780416), (Int.ofNat 91692432469307683702063211889511366656), (Int.ofNat 96085301089613408005357917648589946880), (Int.ofNat 100344636841023686239891865513404399616), (Int.ofNat 104472477489468635489078139934776229888), (Int.ofNat 108471061103157422627266416734218747904), (Int.ofNat 112342798735929279871355028288837779456), (Int.ofNat 116090248806770287238342170162183012352), (Int.ofNat 119716093202888360248354267997967220736), (Int.ofNat 123223115110135910627633048781760495616), (Int.ofNat 126614178555189226964471535009647296512), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 38), ([(Int.negSucc 220489522071713705561522708007532625919), (Int.negSucc 211083646128653917205035580442510622719), (Int.negSucc 201476606661992362875449301578222141439), (Int.negSucc 191685430022800491252804044990541987839), (Int.negSucc 181727983209125128297359116649795420159), (Int.negSucc 171622839619111169948371155640343592959), (Int.negSucc 161389138109782897885686600224410173439), (Int.negSucc 151046437593728673083965404881595924479), (Int.negSucc 140614569450920042231939172040861286399), (Int.negSucc 130113490021091381644598432511421317119), (Int.negSucc 119563135375424411866412948903858012159), (Int.negSucc 108983280443287511397256493269663088639), (Int.negSucc 98393404407542002269125482411594874879), (Int.negSucc 87812564069917769651042163978907156479), (Int.negSucc 77259276653457626937541267080515420159), (Int.negSucc 66751413254426634135119384964088463359), (Int.negSucc 56306103876752872113266081325299793919), (Int.negSucc 45939654717412845186162132224353239039), (Int.negSucc 35667478092164030877005402568287846399), (Int.negSucc 25504035141369192397253335892224901119), (Int.negSucc 15462791210465888924294597459396526079), (Int.negSucc 5556183585391446774916179605460090879), (Int.ofNat 4204398922095344570213604496181821440), (Int.ofNat 13808625212394758561662095102333419520), (Int.ofNat 23247220751235034478920107689152348160), (Int.ofNat 32511956937276686531931119521439416320), (Int.ofNat 41595631948007204378893338702721843200), (Int.ofNat 50492044068779265194910314427811102720), (Int.ofNat 59195958529786304528275932481029406720), (Int.ofNat 67703068863166753652582802900102676480), (Int.ofNat 76009953771370843302909091026200166400), (Int.ofNat 84114030454851903143564842866132910080), (Int.ofNat 92013505288757637359607433071333212160), (Int.ofNat 99707322676560365655893030082833285120), (Int.ofNat 107195112838054807914015757694591303680), (Int.ofNat 114477139206836669279562587280307650560), (Int.ofNat 121554246041705345601879098149432197120), (Int.ofNat 128427806773161592769711509595425341440), (Int.ofNat 135099673534065334284498358076744663040), (Int.ofNat 141572128244872553721968222062981939200), (Int.ofNat 147847835563250408341980933701175869440), (Int.ofNat 153929797934487824370416234474158161920), (Int.ofNat 159821312929346779629797209460294287360), (Int.ofNat 165525932995698720438252234391725015040), (Int.ofNat 171047427709292424774275028687184199680), (Int.ofNat 176389748564013343362156229550135050240), (Int.ofNat 181556996307217822266705339022248509440), (Int.ofNat 186553390797170489375516910501840814080), (Int.ofNat 188722678085069934089688768175570681856), (Int.ofNat 180969903072978015207453592318763859968), (Int.ofNat 172433222314528397085800719210013261824), (Int.ofNat 163134824603347844495967786061715734528), (Int.ofNat 153096882892691864523287777545799335936), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 38), ([(Int.negSucc 77554926654918854664303293074038063103), (Int.negSucc 74246506318046753697101498391424139263), (Int.negSucc 70867328776151977155215595443194953727), (Int.negSucc 67423382873494061413450082351377809407), (Int.negSucc 63920953143279144397107230077135880191), (Int.negSucc 60366572587698557015287774009519767551), (Int.negSucc 56766973103301534723083181589295792127), (Int.negSucc 53129034336871233681166315540369637375), (Int.negSucc 49459731772796698428233565630816583679), (Int.negSucc 45766084848781171878652150439208812543), (Int.negSucc 42055105873272502632050922161902190591), (Int.negSucc 38333750474739384912814421211630010367), (Int.negSucc 34608870255851700824303971129261817855), (Int.negSucc 30887168251050959453723325247338315775), (Int.negSucc 27175157703512820991166970785999880191), (Int.negSucc 23479124587949629964948698381819052031), (Int.negSucc 19805094207449524444943188259403464703), (Int.negSucc 16158802099459595159702320614471630847), (Int.negSucc 12545669387881434360664665620144455679), (Int.negSucc 8970782630432808843120982610195513343), (Int.negSucc 5438878124185710040845397006584119295), (Int.negSucc 1954330556833196996944412039557677055), (Int.ofNat 1478854173964195118976379861994569728), (Int.ofNat 4857042209943301961913663083903975424), (Int.ofNat 8176971328852260752258543048344993792), (Int.ofNat 11435747204614439038322128683043651584), (Int.ofNat 14630836670068461141762151498477731840), (Int.ofNat 17760058335731105170004415061912715264), (Int.ofNat 20821570925043789599853158262389080064), (Int.ofNat 23813859682130554488581032730244939776), (Int.ofNat 26735721200688715265963488951591239680), (Int.ofNat 29586247007483243441305740070770180096), (Int.ofNat 32364806213379094319856824409592430592), (Int.ofNat 35071027523130524635174791114227974144), (Int.ofNat 37704780870345129523332409296385212416), (Int.ofNat 40266158915086758681078805544851996672), (Int.ofNat 42755458616724046500437008322389868544), (Int.ofNat 45173163065341051974678568371358793728), (Int.ofNat 47519923729664075000333777038787739648), (Int.ofNat 49796543251795712202220462228415447040), (Int.ofNat 52003958897724819203369461287200227328), (Int.ofNat 54143226746769724539755804386398306304), (Int.ofNat 56215506685605230903974319102552440832), (Int.ofNat 58222048251313766334815091137391362048), (Int.ofNat 60164177353480374746768020687202287616), (Int.ofNat 62043283889527772746539460622746124288), (Int.ofNat 63860810255255377650209017569191395328), (Int.ofNat 65618240742502240770670982260794064896), (Int.ofNat 67317091805865960769982043147143741440), (Int.ofNat 68958903173844598302823066157262569472), (Int.ofNat 70545229774157456281202491843625877504), (Int.ofNat 72077634437445544763409471760798580736), (Int.ofNat 73557681341420309849714377893378785280), (Int.ofNat 74986930154499181243430993838462730240), (Int.ofNat 76366930836844261756738650111001755648), (Int.ofNat 77699219055598250661446519603578535936), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 31), ([(Int.negSucc 153095778287222631352686263188485832703), (Int.negSucc 146564856162463134567192469264467492863), (Int.negSucc 139894257168166065404400644897718140927), (Int.negSucc 133095803464605448639483131477369028607), (Int.negSucc 126181900911007308794703192674367700991), (Int.negSucc 119165445851913163158953149159390052351), (Int.negSucc 112059727255361625741300047493703139327), (Int.negSucc 104878325752835914878499605122201419775), (Int.negSucc 97635011162161052181566660657471815679), (Int.negSucc 90343640066337860976634209504690438143), (Int.negSucc 83018054975000709645605127307910971391), (Int.negSucc 75671986509785405846167021722500333567), (Int.negSucc 68318959942244687025014927688525152255), (Int.negSucc 60972207265740818919493828869070258175), (Int.negSucc 53644585819918882541676511776831700991), (Int.negSucc 46348504309581890549021799302490488831), (Int.negSucc 39095856865837713679026897622143074303), (Int.negSucc 31897965613627104141080138816629506047), (Int.negSucc 24765532016012474511174390127452487679), (Int.negSucc 17708597092258395212643111549423058943), (Int.negSucc 10736510436487524512176972828766109695), (Int.negSucc 3857907814937028087449099128019091455), (Int.ofNat 2919303008869476583983056996876156928), (Int.ofNat 9587948688466716095485019561366913024), (Int.ofNat 16141589498151421379779665359737454592), (Int.ofNat 22574511950432453858780465615742173184), (Int.ofNat 28881715496475204493618905213661347840), (Int.ofNat 35058894007254919228972612305618468864), (Int.ofNat 41102412746979346774882064096154353664), (Int.ofNat 47009281541590595441424332145794482176), (Int.ofNat 52777124830534981715382442881900871680), (Int.ofNat 58404149260082849578033249713962090496), (Int.ofNat 63889109435940005672266570111377211392), (Int.ofNat 69231272410025996804892534017825439744), (Int.ofNat 74430381427335910970042496470080290816), (Int.ofNat 79486619401647158249761124643841769472), (Int.ofNat 84400572539763376708343025378885894144), (Int.ofNat 89173194476167787929603632606297980928), (Int.ofNat 93805771229892122150395973953910734848), (Int.ofNat 98299887240799624724508158433731543040), (Int.ofNat 102657392700389598605869174779468054528), (Int.ofNat 106880372341278605327371284543285755904), (Int.ofNat 110971115814954473798710286880060997632), (Int.ofNat 114932089745529741080622980939800117248), (Int.ofNat 118765911518754302817589931130293846016), (Int.ofNat 122475324834311056045944153252443455488), (Int.ofNat 126063177025271342263128494749702422528), (Int.ofNat 129532398128759895456760013449693495296), (Int.ofNat 132885981672162662544667840976718397440), (Int.ofNat 136126967126251248744730889321051062272), (Int.ofNat 139258423965521146434076692646780207104), (Int.ofNat 142283437265075078037530260679883227136), (Int.ofNat 145205094759173677780681094784645857280), (Int.ofNat 142341475516344941553623126969430310912), (Int.ofNat 130890516436889023738614127083858690048), (Int.ofNat 118765693920629856876510872131602481152), (Int.ofNat 105988417035066426537323156981197832192), (Int.ofNat 92579769374382804565484456329210757120), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 31), ([(Int.negSucc 19840464382115870380870907404019040255), (Int.negSucc 18994088804367638315520483944348778495), (Int.negSucc 18129611787206318667081370916242849791), (Int.negSucc 17248565424804987858535885554227085311), (Int.negSucc 16352557455867202457930557040348889087), (Int.negSucc 15443259183595428519497518994191024127), (Int.negSucc 14522392793277823022034629879127867391), (Int.negSucc 13591718268359023659978946724405182463), (Int.negSucc 12653020109908635477585134924354027519), (Int.negSucc 11708094063338853243044883242120380415), (Int.negSucc 10758734050222383728105491807692914687), (Int.negSucc 9806719491994339671627949389750730751), (Int.negSucc 8853803197723022655980257224828125183), (Int.negSucc 7901699969057083613515032099567960063), (Int.negSucc 6952076054355105051245218113244889087), (Int.negSucc 6006539561093509198770658713270222847), (Int.negSucc 5066631910513574144633626907069382655), (Int.negSucc 4133820394653852516257396436313833471), (Int.negSucc 3209491870807874567222296892166635519), (Int.negSucc 2294947605981874103935333086701551615), (Int.negSucc 1391399261864064530701280680129593343), (Int.negSucc 499965991538597641231348301754793983), (Int.ofNat 378327397502851779357569038304673792), (Int.ofNat 1242551274628811824332336262583156736), (Int.ofNat 2091871082871900921906179384161599488), (Int.ofNat 2925546382186457405401067920583294976), (Int.ofNat 3742929125891155040026816079997173760), (Int.ofNat 4543461260717012478333124072488042496), (Int.ofNat 5326671742675545146079148524433309696), (Int.ofNat 6092173059827784845502142634801496064), (Int.ofNat 6839657351140068763615790500434411520), (Int.ofNat 7568892206736724029041985967613804544), (Int.ofNat 8279716229605944889952265961564274688), (Int.ofNat 8972034433259881305779922078915362816), (Int.ofNat 9645813543505169632385746306569601024), (Int.ofNat 10301077265073098373806785174918135808), (Int.ofNat 10937901567499459136501901790770364416), (Int.ofNat 11556410037150966870029321993864609792), (Int.ofNat 12156769335806798122738203549260316672), (Int.ofNat 12739184799126916991965345375385026560), (Int.ofNat 13303896202884063237975516227873800192), (Int.ofNat 13851173718233103881630689399779885056), (Int.ofNat 14381314072812775643671304407034626048), (Int.ofNat 14894636929048759821715052930397110272), (Int.ofNat 15391481487337867072039402448380493824), (Int.ofNat 15872203317745077328237113633912389632), (Int.ofNat 16337171420715850205057494449695752192), (Int.ofNat 16786765514736625597232391438408351744), (Int.ofNat 17221373546321293268809683206049628160), (Int.ofNat 17641389416021907492728728999855915008), (Int.ofNat 18047210912726450376621531182300921856), (Int.ofNat 18439237847085329811310183243793301504), (Int.ofNat 18817870374362818457445911238719569920), (Int.ofNat 19183507496234485076909641715532431360), (Int.ofNat 19536545730764575030843890391603740672), (Int.ofNat 19877377939510202281435627003580514304), (Int.ofNat 20206392301043728616269938347959386112), (Int.ofNat 20523971419682290465761568591628468224), (Int.ofNat 20830491559261328553509422625055571968), (Int.ofNat 21126321991387043340768923882828595200), (Int.ofNat 21411824448550111025912576162190589952), (Int.ofNat 21687352672454285411274065088213942272), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 26), ([(Int.negSucc 79167462661259937036969678675699040255), (Int.negSucc 75790253052739688728569181923228778495), (Int.negSucc 72340815042643194436763448858002849791), (Int.negSucc 68825261996358710590418349441587085311), (Int.negSucc 65250009116238940555185365984988889087), (Int.negSucc 61621725239833681898317725750031024127), (Int.negSucc 57947282234497956620748512748887867391), (Int.negSucc 54233702789870187954731757814325182463), (Int.negSucc 50488107425867454054049062629954027519), (Int.negSucc 46717661529606258343770429758600380415), (Int.negSucc 42929523210714947457560627920332914687), (Int.negSucc 39130792720342376315242634000310730751), (Int.negSucc 35328464120915438818544292276348125183), (Int.negSucc 31529379817575287315137420917487960063), (Int.negSucc 27740188478023035288910907057884889087), (Int.negSucc 23967306776089649440065841110710222847), (Int.negSucc 20216885294050520148562494050749382655), (Int.negSucc 16494778823680581219002549808473833471), (Int.negSucc 12806521205866189136593754837766635519), (Int.negSucc 9157304758949509544631607539181551615), (Int.negSucc 5551964257944487157428126816449593343), (Int.negSucc 1994965349838784483446850617274793983), (Int.ofNat 1509602776361252708976957700064673792), (Int.ofNat 4958030706556821605744260148663156736), (Int.ofNat 8346988389783317266724547240801599488), (Int.ofNat 11673521320614916072710630513863294976), (Int.ofNat 14935043661822279099648424732797173760), (Int.ofNat 18129328668079077278620815971368042496), (Int.ofNat 21254496778672821551439515239313309696), (Int.ofNat 24309001742650499417629921532721496064), (Int.ofNat 27291615132268790161542225726034411520), (Int.ofNat 30201409585153503329352411239933804544), (Int.ofNat 33037741094609045228891382874204274688), (Int.ofNat 35800230645352035161384063667395362816), (Int.ofNat 38488745466626206235718994593289601024), (Int.ofNat 41103380145100148197393783201158135808), (Int.ofNat 43644437814575184595009443827250364416), (Int.ofNat 46112411609631429683845492735624609792), (Int.ofNat 48507966544450301099476372217420316672), (Int.ofNat 50831921949813586684567552812185026560), (Int.ofNat 53085234579513428543810260281633800192), (Int.ofNat 55268982471059592028894497215459885056), (Int.ofNat 57384349627699573102388519700474626048), (Int.ofNat 59432611567115918722835523806557110272), (Int.ofNat 61415121767444624434951700719100493824), (Int.ofNat 63333299025106006620108262730872389632), (Int.ofNat 65188615726452788185482385063455752192), (Int.ofNat 66982587024987329575093289926728351744), (Int.ofNat 68716760905704408341581979090849628160), (Int.ofNat 70392709111414395172706305202095915008), (Int.ofNat 72012018900173849185423229301980921856), (Int.ofNat 73576285597280008470141267664913301504), (Int.ofNat 75087105903109078336908190816319569920), (Int.ofNat 76546071914985194171505122496332431360), (Int.ofNat 77954765820121370793198217779763740672), (Int.ofNat 79314755215528185189679131008700514304), (Int.ofNat 80627589012160617524189446459319386112), (Int.ofNat 81894793878568736531439299694348468224), (Int.ofNat 78560469432987491554829325179270725632), (Int.ofNat 63950837076526422823711343336740618240), (Int.ofNat 48770765570008810742193113925555322880), (Int.ofNat 33039698656728347343587783493487165440), (Int.ofNat 16776612209206457026731262388601880576), (Int.ofNat 0)], 26), ([(Int.negSucc 855512960411366189856184205367499030527), (Int.negSucc 819017580958859093186188492285199515647), (Int.negSucc 781741674613344563422263476018999197695), (Int.negSucc 743751304668321874662968116744820883455), (Int.negSucc 705115796179462981325013777235516063743), (Int.negSucc 665907215078439098092734023968713867263), (Int.negSucc 626199821312289375581705500301245546495), (Int.negSucc 586069504669579156576682965041867128831), (Int.negSucc 545593212129144843243250208514779381759), (Int.negSucc 504848375521418624259029488035176644607), (Int.negSucc 463912348033596842599647647264139116543), (Int.negSucc 422861857612689899570142987936570802175), (Int.negSucc 381772484690999080695881092669680648191), (Int.negSucc 340718170835954532981912604889036357631), (Int.negSucc 299770764016362694174951469858364063743), (Int.negSucc 258999605189235323312418681429765914623), (Int.negSucc 218471159827555777448646148456844361727), (Int.negSucc 178248696982466916861112356784398401535), (Int.negSucc 138392017390786456684516452329072885759), (Int.negSucc 98957231170067502179687305656777310207), (Int.negSucc 59996584692065084653509377202713526271), (Int.negSucc 21558335394192778665914347685089902591), (Int.ofNat 16313327430689681664818461452791709696), (Int.ofNat 53578318478211270150605257609228320768), (Int.ofNat 90200651982714197322258378899213778944), (Int.ofNat 126148400462902101244188633141124005888), (Int.ofNat 161393620402728759036243184425243770880), (Int.ofNat 195912248766419472831984163058926747648), (Int.ofNat 229683974323888536358049441864375861248), (Int.ofNat 262692087713917556767464500946515525632), (Int.ofNat 294923314090755363766939204905085173760), (Int.ofNat 326367632032678332774656979353701711872), (Int.ofNat 357018082164506921655839283302098796544), (Int.ofNat 386870568706532822981647190764770295808), (Int.ofNat 415923656888726385074912854206538842112), (Int.ofNat 444178368849705424970565511511596335104), (Int.ofNat 471637980365742837716904967272407236608), (Int.ofNat 498307820431988056190391227446194077696), (Int.ofNat 524195075438302966718123024299522523136), (Int.ofNat 549308599376960666118331730798869217280), (Int.ofNat 573658731284246838304994911374222032896), (Int.ofNat 597257120833277319567036292755963772928), (Int.ofNat 620116562802226775504059615701026996224), (Int.ofNat 642250840908192745175626956468373159936), (Int.ofNat 663674581337844012972920741579311808512), (Int.ofNat 684403116131452723182390060637399023616), (Int.ofNat 704452356441974187928875432018649808896), (Int.ofNat 723838675580042705669664641639327465472), (Int.ofNat 742578801645575043914533430542550958080), (Int.ofNat 760689719474253747548630060963362504704), (Int.ofNat 778188581565265432170793776786941411328), (Int.ofNat 795092627595391189915270850707143524352), (Int.ofNat 811419112101025374478369685169462312960), (Int.ofNat 827185239876274651010891166760231239680), (Int.ofNat 842408108622909796144316670954895835136), (Int.ofNat 857104658375563333025882311389192650752), (Int.ofNat 871291627240421366709092591115861753856), (Int.ofNat 884985512963994034558732458498784755712), (Int.ofNat 898202539893733797763353150430258397184), (Int.ofNat 910958630874939639498211881708525977600), (Int.ofNat 923269383669237256578062988484360011776), (Int.ofNat 935150051478687391399912753410590375936), (Int.negSucc 15437238855021398506343314347391975423), (Int.negSucc 15437238855021398506343314347391975423)], 25), ([(Int.negSucc 855512960411366189856184205367499030527), (Int.negSucc 819017580958859093186188492285199515647), (Int.negSucc 781741674613344563422263476018999197695), (Int.negSucc 743751304668321874662968116744820883455), (Int.negSucc 705115796179462981325013777235516063743), (Int.negSucc 665907215078439098092734023968713867263), (Int.negSucc 626199821312289375581705500301245546495), (Int.negSucc 586069504669579156576682965041867128831), (Int.negSucc 545593212129144843243250208514779381759), (Int.negSucc 504848375521418624259029488035176644607), (Int.negSucc 463912348033596842599647647264139116543), (Int.negSucc 422861857612689899570142987936570802175), (Int.negSucc 381772484690999080695881092669680648191), (Int.negSucc 340718170835954532981912604889036357631), (Int.negSucc 299770764016362694174951469858364063743), (Int.negSucc 258999605189235323312418681429765914623), (Int.negSucc 218471159827555777448646148456844361727), (Int.negSucc 178248696982466916861112356784398401535), (Int.negSucc 138392017390786456684516452329072885759), (Int.negSucc 98957231170067502179687305656777310207), (Int.negSucc 59996584692065084653509377202713526271), (Int.negSucc 21558335394192778665914347685089902591), (Int.ofNat 16313327430689681664818461452791709696), (Int.ofNat 53578318478211270150605257609228320768), (Int.ofNat 90200651982714197322258378899213778944), (Int.ofNat 126148400462902101244188633141124005888), (Int.ofNat 161393620402728759036243184425243770880), (Int.ofNat 195912248766419472831984163058926747648), (Int.ofNat 229683974323888536358049441864375861248), (Int.ofNat 262692087713917556767464500946515525632), (Int.ofNat 294923314090755363766939204905085173760), (Int.ofNat 326367632032678332774656979353701711872), (Int.ofNat 357018082164506921655839283302098796544), (Int.ofNat 386870568706532822981647190764770295808), (Int.ofNat 415923656888726385074912854206538842112), (Int.ofNat 444178368849705424970565511511596335104), (Int.ofNat 471637980365742837716904967272407236608), (Int.ofNat 498307820431988056190391227446194077696), (Int.ofNat 524195075438302966718123024299522523136), (Int.ofNat 549308599376960666118331730798869217280), (Int.ofNat 573658731284246838304994911374222032896), (Int.ofNat 597257120833277319567036292755963772928), (Int.ofNat 620116562802226775504059615701026996224), (Int.ofNat 642250840908192745175626956468373159936), (Int.ofNat 663674581337844012972920741579311808512), (Int.ofNat 684403116131452723182390060637399023616), (Int.ofNat 704452356441974187928875432018649808896), (Int.ofNat 723838675580042705669664641639327465472), (Int.ofNat 742578801645575043914533430542550958080), (Int.ofNat 760689719474253747548630060963362504704), (Int.ofNat 778188581565265432170793776786941411328), (Int.ofNat 795092627595391189915270850707143524352), (Int.ofNat 811419112101025374478369685169462312960), (Int.ofNat 827185239876274651010891166760231239680), (Int.ofNat 842408108622909796144316670954895835136), (Int.ofNat 857104658375563333025882311389192650752), (Int.ofNat 871291627240421366709092591115861753856), (Int.ofNat 884985512963994034558732458498784755712), (Int.ofNat 898202539893733797763353150430258397184), (Int.ofNat 910958630874939639498211881708525977600), (Int.ofNat 923269383669237256578062988484360011776), (Int.ofNat 935150051478687391399912753410590375936), (Int.ofNat 946615527201045442291910379337592864768), (Int.negSucc 11387372081054612647423575118028210175)], 23)]⟩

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
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 2 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 52)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_apos : ([hd0, hd1].all fun cl => decide (0 < cl.A.lo)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 15572126455556479822 16399155481527791387 [hd0, hd1] = true := by decide +kernel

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
  have hGM : G ≤ 52 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 52) by omega) with h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 2 50 lf_c50 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [1013 / 1200, 889 / 1000], every m ≥ 30, every level z ∈ (0, g(0)], every ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (1013 / 1200 : ℝ) ≤ a → a ≤ 889 / 1000 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have hp : vz 15572126455556479822 ≤ (1013 / 1200 : ℝ) := by norm_num [vz, D]
  have hq : (889 / 1000 : ℝ) ≤ vz 16399155481527791387 := by norm_num [vz, D]
  have hA : ∀ cl ∈ [hd0, hd1], 0 < vz cl.A.lo := fun cl hcl => vz_pos_of (by
    have h := List.all_eq_true.1 lf_apos cl hcl
    simpa using h)
  exact leaf_sound [hd0, hd1] lf_prec lf_cen hA 15572126455556479822 16399155481527791387 lf_cover m hm a (le_trans hp h1) (le_trans h2 hq) z hz hzg ξ
    (by linarith)

end WDG234HQ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

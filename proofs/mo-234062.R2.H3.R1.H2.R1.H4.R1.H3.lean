import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H4_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H4.R1.H3 — the Huber lemma on a ∈ [32 / 27, 16 / 9], HAT form b = 1/a ∈ [9/16, 27/32], every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
Quadrature route (wDG runs 12-14) on the hat profile ĝ = a·g = (1 − t²)(1 + 1/(2m(1 + b²t²)))/(√(1+b²) + √(1+b²t²)) (data: wDB run 15;
op sequence profIvB = wDB hatform.py): per b-subcell, kernel-checked enclosures of G1'' and F2 = 2 G2'' on 64 t-pieces, block configurations
for t_z, scaled last pieces, xi-steps at the centres (13 + 2g)/4, Abel / total-variation tail; soundness: interval arithmetic (wDJ, verbatim),
trig rotations, Taylor xi-step, the two-IBP Huber identity, IVT for t_z, concavity in z, h_z(ĝ/a) = h_{az}(ĝ)/a². Kit = S2.lean of wDJ
(credit wDJ) + wDG soundness parts 1-6. -/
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

/-! ===== wDG run 14: HAT instance (v5 parametric checker + soundness part 6) ===== -/

/-! ## v5 (wDG run 13; manager 21:06/21:15/21:31): ONE checker for both profiles — the per-subcell checks take the profile PROGRAM
`prof : T A E B ↦ (g, g', g'', 1 − βt)` as a parameter. Instances: the a-form `profIv` (band, R1) and the HAT form `profIvB`
(R2, `b = 1/a`, wDB r15/hub/hatform.py op sequence copied 1:1). `F2ivP profIv` has the same op sequence as wDJ's `F2iv`, so the
a-form data of the band is unchanged. Everything after the per-piece enclosures (blocks, vectors, centres, tails) is shared (v3). -/

def QUARTER : Iz := ⟨D / 4, D / 4⟩

/-- HAT profile `ĝ = (1 − t²)(1 + ε/(2(1 + b²t²))) / (√(1 + b²) + √(1 + b²t²))` with its two derivatives and `1 − βt`
(wDB r15/hub/hatform.py `profIvB`, every line one kit op, same order) -/
def profIvB (T Bb E B : Iz) : Option (Iz × Iz × Iz × Iz) := do
  let one := Iz.c 1
  let b2 := Bb.mul Bb
  let t2 := T.mul T
  let w := one.add (b2.mul t2)
  let w1 := (Iz.c 2).mul (b2.mul T)
  let w2 := (Iz.c 2).mul b2
  let iw ← w.inv
  let iw2 := iw.mul iw
  let iw3 := iw2.mul iw
  let eh := E.mul Iz.half
  let v := one.add (eh.mul iw)
  let v1 := ((eh.mul w1).mul iw2).neg
  let v2 := (eh.mul ((w2.mul iw2).sub ((Iz.c 2).mul ((w1.mul w1).mul iw3)))).neg
  let st ← w.sqrt
  let s1 ← (one.add b2).sqrt
  let ist ← st.inv
  let d := s1.add st
  let d1 := (w1.mul Iz.half).mul ist
  let d2 := ((w2.mul Iz.half).mul ist).sub (((w1.mul w1).mul QUARTER).mul (iw.mul ist))
  let u := one.sub t2
  let u1 := ((Iz.c 2).mul T).neg
  let u2 := Iz.c (-2)
  let N0 := u.mul v
  let N1 := (u1.mul v).add (u.mul v1)
  let N2 := ((u2.mul v).add ((Iz.c 2).mul (u1.mul v1))).add (u.mul v2)
  let idd ← d.inv
  let g := N0.mul idd
  let g1 := ((N1.mul d).sub (N0.mul d1)).mul (idd.mul idd)
  let g2 := ((N2.sub ((Iz.c 2).mul (g1.mul d1))).sub (g.mul d2)).mul idd
  let bt := one.sub (B.mul T)
  pure (g, g1, g2, bt)

/-- the profile program type -/
abbrev ProfProg := Iz → Iz → Iz → Iz → Option (Iz × Iz × Iz × Iz)

def G1ivP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (_, g1, g2, bt) => some ((bt.mul g2).sub ((Iz.c 2).mul (B.mul g1)))
  | none => none

def F2ivP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (g, g1, g2, bt) =>
    some ((bt.mul (((Iz.c 2).mul (g1.mul g1)).add ((Iz.c 2).mul (g.mul g2)))).sub ((Iz.c 4).mul (B.mul (g.mul g1))))
  | none => none

def gIvP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (g, _, _, _) => some g
  | none => none

def MIvP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (_, _, g2, bt) => some (bt.mul g2)
  | none => none

def los1OKP (prof : ProfProg) (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls => (match G1ivP prof (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && los1OKP prof N A E B (i + 1) ls

def losOKP (prof : ProfProg) (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls => (match F2ivP prof (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOKP prof N A E B (i + 1) ls

def zsOKP (prof : ProfProg) (N : ℕ) (A E B : Iz) : ℕ → List (ℤ × ℤ) → Bool
  | i, [] => i == N
  | i, (zl, zh) :: zs =>
    (match gIvP prof (tpiece N i) A E B with
     | some J => decide (0 ≤ zl) && decide (zl ≤ J.lo) && decide (J.hi ≤ zh)
     | none => false) && zsOKP prof N A E B (i + 1) zs

def MOKP (prof : ProfProg) (N : ℕ) (A E B : Iz) (j : ℕ) (M : ℤ) : Bool :=
  match MIvP prof ⟨(j : ℤ) * (D / N), D⟩ A E B with
  | some J => decide (J.absUp ≤ M)
  | none => false

/-- per-subcell checks with the profile program as a parameter (`bcellPreP profIv` = `bcell2Pre` up to wDJ's `F2iv`) -/
def bcellPreP (prof : ProfProg) (N KS : ℕ) (cl : BCell2) : Bool :=
  los1OKP prof N cl.A Ebox Bbox 0 cl.lo1 && losOKP prof N cl.A Ebox Bbox 0 cl.lo2 && zsOKP prof N cl.A Ebox Bbox 0 cl.zs &&
  (List.range KS).all (fun r => MOKP prof N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) &&
  blocksCover 0 (N - KS) cl.blocks && decide (cl.vecs = expVecs N KS cl) &&
  cl.vecs.all (fun (c, G) => vecTail N G c)

/-! ## Soundness, part 6 (wDG run 14): the HAT instance of the ONE checker.
(h7) the parametric per-piece checks `los1OKP/losOKP/zsOKP/MOKP` are sound for ANY profile program that encloses a real
profile (`ProfOK`); (gen) one subcell ⇒ Huber inequality for any such profile (`bcellP_sound` = `hub_core` behind the
parametric checks); (h1–h2) the real hat profile with the expression tree of `profIvB` and `profIvB_sound`; (h3) its derivative
chain and continuity; (h4) `ĝ ≥ 0` decreasing, `ĝ(1) = 0`, `ĝ' ≤ 0` on `[0,1]`; (h5) `a·g = ĝ(·; 1/a, 1/m)`; (h6) scaling
`h_z(y/a) = h_{az}(y)/a²`; (h8) the hat cell theorem `hatcell_sound` and the leaf assembly `hatleaf_sound`. -/

/-- `prof` encloses `(g, g', g'', 1 − bt)` at every point of every input interval `T` (parameters `A E B` fixed) -/
def ProfOK (prof : ProfProg) (A E B : Iz) (g g1 g2 : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ (T : Iz) (t : ℝ) (gI g1I g2I btI : Iz), T.mem t → prof T A E B = some (gI, g1I, g2I, btI) →
    gI.mem (g t) ∧ g1I.mem (g1 t) ∧ g2I.mem (g2 t) ∧ btI.mem (1 - b * t)

/-- `F₂ = 2 G₂''` for a profile `(g, g', g'')` -/
noncomputable def F2g (g g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ :=
  (1 - b * t) * (2 * (g1 t * g1 t) + 2 * (g t * g2 t)) - 4 * (b * (g t * g1 t))

section profsound
variable {prof : ProfProg} {A E B : Iz} {g g1 g2 : ℝ → ℝ} {b : ℝ}

theorem G1ivP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : G1ivP prof T A E B = some J) : J.mem (G1g g1 g2 b t) := by
  unfold G1ivP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    obtain ⟨_, m1, m2, mb⟩ := hp T t gI g1I g2I btI ht hq
    exact mem_sub (mem_mul mb m2) (mem_mul mem_two (mem_mul hb m1))

theorem F2ivP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : F2ivP prof T A E B = some J) : J.mem (F2g g g1 g2 b t) := by
  unfold F2ivP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    obtain ⟨m0, m1, m2, mb⟩ := hp T t gI g1I g2I btI ht hq
    exact mem_sub (mem_mul mb (mem_add (mem_mul mem_two (mem_mul m1 m1)) (mem_mul mem_two (mem_mul m0 m2))))
      (mem_mul mem_four (mem_mul hb (mem_mul m0 m1)))

theorem gIvP_sound (hp : ProfOK prof A E B g g1 g2 b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : gIvP prof T A E B = some J) : J.mem (g t) := by
  unfold gIvP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    exact (hp T t _ _ _ _ ht hq).1

theorem MIvP_sound (hp : ProfOK prof A E B g g1 g2 b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : MIvP prof T A E B = some J) : J.mem ((1 - b * t) * g2 t) := by
  unfold MIvP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    obtain ⟨_, _, m2, mb⟩ := hp T t gI g1I g2I btI ht hq
    exact mem_mul mb m2

theorem los1OKP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), los1OKP prof 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (G1g g1 g2 b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [los1OKP, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [los1OKP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : G1ivP prof (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := G1ivP_sound hp hb (mem_tpiece (by exact_mod_cast ht)) hJ
      exact le_trans (vz_le h1) hm.1

theorem losOKP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), losOKP prof 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (F2g g g1 g2 b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [losOKP, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [losOKP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2ivP prof (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2ivP_sound hp hb (mem_tpiece (by exact_mod_cast ht)) hJ
      exact le_trans (vz_le h1) hm.1

theorem zsOKP_sound (hp : ProfOK prof A E B g g1 g2 b) :
    ∀ (zs : List (ℤ × ℤ)) (i : ℕ), zsOKP prof 64 A E B i zs = true → i + zs.length = 64 ∧ zsBound g 64 i zs := by
  intro zs
  induction zs with
  | nil =>
    intro i h
    simp only [zsOKP, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons p zs ih =>
    obtain ⟨zl, zh⟩ := p
    intro i h
    simp only [zsOKP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    cases hJ : gIvP prof (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨h0, hlo⟩, hhi⟩ := h1
      refine ⟨h0, fun t ht => ?_⟩
      have hm := gIvP_sound hp (mem_tpiece (by exact_mod_cast ht)) hJ
      exact ⟨le_trans (vz_le hlo) hm.1, le_trans hm.2 (vz_le hhi)⟩

theorem MOKP_sound (hp : ProfOK prof A E B g g1 g2 b) (j : ℕ) (M : ℤ) (h : MOKP prof 64 A E B j M = true) :
    ∀ t ∈ Set.Icc ((j : ℝ) / 64) 1, |(1 - b * t) * g2 t| ≤ vz M := by
  intro t ht
  unfold MOKP at h
  split at h
  · rename_i J hJ
    simp only [decide_eq_true_eq] at h
    have hm := MIvP_sound hp (t := t) ?_ hJ
    · exact le_trans (abs_le_absUp hm) (vz_le h)
    · unfold Iz.mem
      try simp only [Nat.cast_ofNat]
      rw [vz_piece j, vz_D]; exact ht
  · simp at h

end profsound

/-- GENERIC CELL THEOREM: the parametric per-subcell checks with a profile program that encloses a `C²` profile `g ≥ 0`
(decreasing, `g(1) = 0`, `g' ≤ 0` on `[0,1]`) ⇒ the Huber inequality for this profile, every `ξ ≥ 3` -/
theorem bcellP_sound (prof : ProfProg) (cl : BCell2) (hpre : bcellPreP prof 64 2 cl = true)
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g' : ℕ, g' < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g' : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (g g1 g2 : ℝ → ℝ) (hd0 : ∀ t, HasDerivAt g (g1 t) t) (hd1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (hanti : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ g u ∧ g u ≤ g s) (hgone : g 1 = 0)
    (hg1np : ∀ t ∈ Set.Icc (0 : ℝ) 1, g1 t ≤ 0) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : Bbox.mem b)
    (hp : ProfOK prof cl.A Ebox Bbox g g1 g2 b) (z : ℝ) (hz : 0 < z) (hzg : z ≤ g 0) (ξ : ℝ) (hξ : 3 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) := by
  unfold bcellPreP at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hpre
  obtain ⟨hl1, hb1'⟩ := los1OKP_sound hp hB cl.lo1 0 h1
  obtain ⟨hl2, hb2'⟩ := losOKP_sound hp hB cl.lo2 0 h2
  obtain ⟨hl3, hb3'⟩ := zsOKP_sound hp cl.zs 0 h3
  simp only [zero_add] at hl1 hl2 hl3
  have hA1 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo1.getD i 0) ≤ G1g g1 g2 b t := by
    intro i hi t ht
    exact losBound_get _ cl.lo1 0 i hb1' (by omega) t (by simpa using ht)
  have hB2 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo2.getD i 0) / 2 ≤ G2g g g1 g2 b t := by
    intro i hi t ht
    have := losBound_get _ cl.lo2 0 i hb2' (by omega) t (by simpa using ht)
    have hF : F2g g g1 g2 b t = 2 * G2g g g1 g2 b t := by unfold F2g G2g; ring
    rw [hF] at this; linarith
  have hZ : ∀ k : ℕ, k < 64 → ∀ t ∈ Set.Icc ((k : ℝ) / 64) (((k : ℝ) + 1) / 64),
      vz (cl.zs.getD k (0, 0)).1 ≤ g t ∧ g t ≤ vz (cl.zs.getD k (0, 0)).2 := by
    intro k hk t ht
    exact (zsBound_get _ cl.zs 0 k hb3' (by omega)).2 t (by simpa using ht)
  have hM : ∀ r : ℕ, r < 2 → ∀ t ∈ Set.Icc (((64 - 2 + r : ℕ) : ℝ) / 64) 1,
      |(1 - b * t) * g2 t| ≤ vz (cl.Ms.getD r 0) := by
    intro r hr
    exact MOKP_sound hp (64 - 2 + r) (cl.Ms.getD r 0) (List.all_eq_true.1 h4 r (List.mem_range.2 hr))
  exact hub_core g g1 g2 hd0 hd1 hc2 hanti hgone hg1np b hb0 hb1 cl h5 h6 h7 hl1 hA1 hB2 hZ hM hcen z hz hzg ξ hξ

/-! ### (h1) the real hat profile (expression trees of `profIvB`, line by line) -/

lemma mem_quarter : QUARTER.mem (1 / 4) := by
  unfold Iz.mem QUARTER vz; norm_num [D]

noncomputable def hw (b t : ℝ) : ℝ := 1 + b * b * (t * t)
noncomputable def hw1 (b t : ℝ) : ℝ := 2 * (b * b * t)
noncomputable def hw2 (b : ℝ) : ℝ := 2 * (b * b)
noncomputable def hv (e b t : ℝ) : ℝ := 1 + e * (1 / 2) * (hw b t)⁻¹
noncomputable def hv1 (e b t : ℝ) : ℝ := -(e * (1 / 2) * hw1 b t * ((hw b t)⁻¹ * (hw b t)⁻¹))
noncomputable def hv2 (e b t : ℝ) : ℝ :=
  -(e * (1 / 2) * (hw2 b * ((hw b t)⁻¹ * (hw b t)⁻¹) - 2 * (hw1 b t * hw1 b t * ((hw b t)⁻¹ * (hw b t)⁻¹ * (hw b t)⁻¹))))
noncomputable def hst (b t : ℝ) : ℝ := Real.sqrt (hw b t)
noncomputable def hs1 (b : ℝ) : ℝ := Real.sqrt (1 + b * b)
noncomputable def hdd (b t : ℝ) : ℝ := hs1 b + hst b t
noncomputable def hdd1 (b t : ℝ) : ℝ := hw1 b t * (1 / 2) * (hst b t)⁻¹
noncomputable def hdd2 (b t : ℝ) : ℝ :=
  hw2 b * (1 / 2) * (hst b t)⁻¹ - hw1 b t * hw1 b t * (1 / 4) * ((hw b t)⁻¹ * (hst b t)⁻¹)
noncomputable def hN0 (e b t : ℝ) : ℝ := (1 - t * t) * hv e b t
noncomputable def hN1 (e b t : ℝ) : ℝ := -(2 * t) * hv e b t + (1 - t * t) * hv1 e b t
noncomputable def hN2 (e b t : ℝ) : ℝ :=
  ((-2 : ℤ) : ℝ) * hv e b t + 2 * (-(2 * t) * hv1 e b t) + (1 - t * t) * hv2 e b t
/-- the hat profile `ĝ(t; b, e) = (1 − t²)(1 + e/(2(1 + b²t²)))/(√(1 + b²) + √(1 + b²t²))` and its derivatives -/
noncomputable def hg (e b t : ℝ) : ℝ := hN0 e b t * (hdd b t)⁻¹
noncomputable def hg1 (e b t : ℝ) : ℝ :=
  (hN1 e b t * hdd b t - hN0 e b t * hdd1 b t) * ((hdd b t)⁻¹ * (hdd b t)⁻¹)
noncomputable def hg2 (e b t : ℝ) : ℝ :=
  (hN2 e b t - 2 * (hg1 e b t * hdd1 b t) - hg e b t * hdd2 b t) * (hdd b t)⁻¹

/-! ### (h2) the interval program `profIvB` encloses the hat profile -/

theorem profIvB_sound {T Bb E B g g1 g2 bt : Iz} {t b e β : ℝ}
    (ht : T.mem t) (hb : Bb.mem b) (he : E.mem e) (hB : B.mem β) (h : profIvB T Bb E B = some (g, g1, g2, bt)) :
    g.mem (hg e b t) ∧ g1.mem (hg1 e b t) ∧ g2.mem (hg2 e b t) ∧ bt.mem (1 - β * t) := by
  unfold profIvB at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨iw, hiw, st, hstq, s1, hs1q, ist, hist, idd, hidd, rfl, rfl, rfl, rfl⟩ := h
  have mb2 := mem_mul hb hb
  have mt2 := mem_mul ht ht
  have mw : (((Iz.c 1).add ((Bb.mul Bb).mul (T.mul T)))).mem (hw b t) := mem_add mem_one (mem_mul mb2 mt2)
  have mw1 : ((Iz.c 2).mul ((Bb.mul Bb).mul T)).mem (hw1 b t) := mem_mul mem_two (mem_mul mb2 ht)
  have mw2 : ((Iz.c 2).mul (Bb.mul Bb)).mem (hw2 b) := mem_mul mem_two mb2
  have miw : iw.mem (hw b t)⁻¹ := mem_inv mw hiw
  have miw2 := mem_mul miw miw
  have miw3 := mem_mul miw2 miw
  have meh := mem_mul he mem_half
  have mv : ((Iz.c 1).add ((E.mul Iz.half).mul iw)).mem (hv e b t) := mem_add mem_one (mem_mul meh miw)
  have mv1 : (((E.mul Iz.half).mul ((Iz.c 2).mul ((Bb.mul Bb).mul T))).mul (iw.mul iw)).neg.mem (hv1 e b t) :=
    mem_neg (mem_mul (mem_mul meh mw1) miw2)
  have mv2 : ((E.mul Iz.half).mul ((((Iz.c 2).mul (Bb.mul Bb)).mul (iw.mul iw)).sub
      ((Iz.c 2).mul ((((Iz.c 2).mul ((Bb.mul Bb).mul T)).mul ((Iz.c 2).mul ((Bb.mul Bb).mul T))).mul ((iw.mul iw).mul iw))))).neg.mem
      (hv2 e b t) :=
    mem_neg (mem_mul meh (mem_sub (mem_mul mw2 miw2) (mem_mul mem_two (mem_mul (mem_mul mw1 mw1) miw3))))
  have mst : st.mem (hst b t) := mem_sqrt mw hstq
  have ms1 : s1.mem (hs1 b) := mem_sqrt (mem_add mem_one mb2) hs1q
  have mist : ist.mem (hst b t)⁻¹ := mem_inv mst hist
  have md : (s1.add st).mem (hdd b t) := mem_add ms1 mst
  have md1 := mem_mul (mem_mul mw1 mem_half) mist
  have md2 := mem_sub (mem_mul (mem_mul mw2 mem_half) mist) (mem_mul (mem_mul (mem_mul mw1 mw1) mem_quarter) (mem_mul miw mist))
  have mu := mem_sub mem_one mt2
  have mu1 := mem_neg (mem_mul mem_two ht)
  have mu2 := mem_c (-2)
  have mN0 := mem_mul mu mv
  have mN1 := mem_add (mem_mul mu1 mv) (mem_mul mu mv1)
  have mN2 := mem_add (mem_add (mem_mul mu2 mv) (mem_mul mem_two (mem_mul mu1 mv1))) (mem_mul mu mv2)
  have midd : idd.mem (hdd b t)⁻¹ := mem_inv md hidd
  have mg := mem_mul mN0 midd
  have mg1 := mem_mul (mem_sub (mem_mul mN1 md) (mem_mul mN0 md1)) (mem_mul midd midd)
  have mg2 := mem_mul (mem_sub (mem_sub mN2 (mem_mul mem_two (mem_mul mg1 md1))) (mem_mul mg md2)) midd
  exact ⟨mg, mg1, mg2, mem_sub mem_one (mem_mul hB ht)⟩

/-! ### (h3) derivative chain and continuity of the hat profile (`b`, `e` fixed; `w = 1 + b²t² ≥ 1` for EVERY real `t`) -/
section hatderiv
variable (e b : ℝ)

lemma hw_pos (t : ℝ) : 0 < hw b t := by
  unfold hw; have := mul_nonneg (mul_self_nonneg b) (mul_self_nonneg t); linarith
lemma hst_pos (t : ℝ) : 0 < hst b t := Real.sqrt_pos.2 (hw_pos b t)
lemma hst_sq (t : ℝ) : hst b t * hst b t = hw b t := Real.mul_self_sqrt (hw_pos b t).le
lemma hdd_pos (t : ℝ) : 0 < hdd b t := by
  unfold hdd; have := hst_pos b t; have : 0 ≤ hs1 b := Real.sqrt_nonneg _; linarith

lemma hd_hw (t : ℝ) : HasDerivAt (fun t => hw b t) (hw1 b t) t := by
  have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (b * b)).const_add 1
  refine h.congr_deriv ?_; unfold hw1; ring
lemma hd_hw1 (t : ℝ) : HasDerivAt (fun t => hw1 b t) (hw2 b) t := by
  have h := ((hasDerivAt_id' t).const_mul (b * b)).const_mul 2
  refine h.congr_deriv ?_; unfold hw2; ring
lemma hd_hv (t : ℝ) : HasDerivAt (fun t => hv e b t) (hv1 e b t) t := by
  have h := (((hd_hw b t).inv (hw_pos b t).ne').const_mul (e * (1 / 2))).const_add 1
  refine h.congr_deriv ?_; unfold hv1; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); ring
lemma hd_hv1 (t : ℝ) : HasDerivAt (fun t => hv1 e b t) (hv2 e b t) t := by
  have hi := (hd_hw b t).inv (hw_pos b t).ne'
  have h := (((hd_hw1 b t).const_mul (e * (1 / 2))).mul (hi.mul hi)).neg
  refine h.congr_deriv ?_; unfold hv2; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); ring
lemma hd_hst (t : ℝ) : HasDerivAt (fun t => hst b t) (hdd1 b t) t := by
  have h := (hd_hw b t).sqrt (hw_pos b t).ne'
  refine h.congr_deriv ?_; unfold hdd1 hst; ring
lemma hd_hdd (t : ℝ) : HasDerivAt (fun t => hdd b t) (hdd1 b t) t :=
  (hd_hst b t).const_add (hs1 b)
lemma hd_hdd1 (t : ℝ) : HasDerivAt (fun t => hdd1 b t) (hdd2 b t) t := by
  have h := ((hd_hw1 b t).mul_const (1 / 2)).mul ((hd_hst b t).inv (hst_pos b t).ne')
  refine h.congr_deriv ?_
  unfold hdd2 hdd1
  rw [← hst_sq b t]
  try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring
lemma hd_hN0 (t : ℝ) : HasDerivAt (fun t => hN0 e b t) (hN1 e b t) t := by
  have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_sub 1).mul (hd_hv e b t)
  refine h.congr_deriv ?_; unfold hN1; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); ring
lemma hd_hN1 (t : ℝ) : HasDerivAt (fun t => hN1 e b t) (hN2 e b t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).neg.mul (hd_hv e b t)).add
    ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_sub 1).mul (hd_hv1 e b t))
  refine h.congr_deriv ?_; unfold hN2; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); push_cast; ring
lemma hd_hg (t : ℝ) : HasDerivAt (fun t => hg e b t) (hg1 e b t) t := by
  have h := (hd_hN0 e b t).mul ((hd_hdd b t).inv (hdd_pos b t).ne')
  refine h.congr_deriv ?_
  have hi : hdd b t * (hdd b t)⁻¹ = 1 := mul_inv_cancel₀ (hdd_pos b t).ne'
  unfold hg1
  try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  linear_combination (-(hN1 e b t * (hdd b t)⁻¹)) * hi
lemma hd_hg1 (t : ℝ) : HasDerivAt (fun t => hg1 e b t) (hg2 e b t) t := by
  have hi' := (hd_hdd b t).inv (hdd_pos b t).ne'
  have h := (((hd_hN1 e b t).mul (hd_hdd b t)).sub ((hd_hN0 e b t).mul (hd_hdd1 b t))).mul (hi'.mul hi')
  refine h.congr_deriv ?_
  have hi : hdd b t * (hdd b t)⁻¹ = 1 := mul_inv_cancel₀ (hdd_pos b t).ne'
  unfold hg2 hg1 hg
  try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  linear_combination (hN2 e b t * (hdd b t)⁻¹) * hi

lemma hc_hw : Continuous (fun t => hw b t) := by unfold hw; fun_prop
lemma hc_hw1 : Continuous (fun t => hw1 b t) := by unfold hw1; fun_prop
lemma hc_iw : Continuous (fun t => (hw b t)⁻¹) := (hc_hw b).inv₀ (fun t => (hw_pos b t).ne')
lemma hc_hst : Continuous (fun t => hst b t) := Real.continuous_sqrt.comp (hc_hw b)
lemma hc_ist : Continuous (fun t => (hst b t)⁻¹) := (hc_hst b).inv₀ (fun t => (hst_pos b t).ne')
lemma hc_hdd : Continuous (fun t => hdd b t) := by unfold hdd; exact continuous_const.add (hc_hst b)
lemma hc_idd : Continuous (fun t => (hdd b t)⁻¹) := (hc_hdd b).inv₀ (fun t => (hdd_pos b t).ne')
lemma hc_hv : Continuous (fun t => hv e b t) := by
  unfold hv; exact continuous_const.add (continuous_const.mul (hc_iw b))
lemma hc_hv1 : Continuous (fun t => hv1 e b t) := by
  unfold hv1; exact ((continuous_const.mul (hc_hw1 b)).mul ((hc_iw b).mul (hc_iw b))).neg
lemma hc_hv2 : Continuous (fun t => hv2 e b t) := by
  unfold hv2
  exact (continuous_const.mul ((continuous_const.mul ((hc_iw b).mul (hc_iw b))).sub
    (continuous_const.mul (((hc_hw1 b).mul (hc_hw1 b)).mul (((hc_iw b).mul (hc_iw b)).mul (hc_iw b)))))).neg
lemma hc_hdd1 : Continuous (fun t => hdd1 b t) := by
  unfold hdd1; exact ((hc_hw1 b).mul continuous_const).mul (hc_ist b)
lemma hc_hdd2 : Continuous (fun t => hdd2 b t) := by
  unfold hdd2
  exact (continuous_const.mul (hc_ist b)).sub ((((hc_hw1 b).mul (hc_hw1 b)).mul continuous_const).mul ((hc_iw b).mul (hc_ist b)))
lemma hc_hN0 : Continuous (fun t => hN0 e b t) := by
  unfold hN0; exact (continuous_const.sub (continuous_id.mul continuous_id)).mul (hc_hv e b)
lemma hc_hN1 : Continuous (fun t => hN1 e b t) := by
  unfold hN1
  exact ((continuous_const.mul continuous_id).neg.mul (hc_hv e b)).add
    ((continuous_const.sub (continuous_id.mul continuous_id)).mul (hc_hv1 e b))
lemma hc_hN2 : Continuous (fun t => hN2 e b t) := by
  unfold hN2
  exact ((continuous_const.mul (hc_hv e b)).add (continuous_const.mul ((continuous_const.mul continuous_id).neg.mul (hc_hv1 e b)))).add
    ((continuous_const.sub (continuous_id.mul continuous_id)).mul (hc_hv2 e b))
lemma hc_hg : Continuous (fun t => hg e b t) := by
  unfold hg; exact (hc_hN0 e b).mul (hc_idd b)
lemma hc_hg1 : Continuous (fun t => hg1 e b t) := by
  unfold hg1; exact (((hc_hN1 e b).mul (hc_hdd b)).sub ((hc_hN0 e b).mul (hc_hdd1 b))).mul ((hc_idd b).mul (hc_idd b))
lemma hc_hg2 : Continuous (fun t => hg2 e b t) := by
  unfold hg2
  exact (((hc_hN2 e b).sub (continuous_const.mul ((hc_hg1 e b).mul (hc_hdd1 b)))).sub ((hc_hg e b).mul (hc_hdd2 b))).mul (hc_idd b)

end hatderiv

/-! ### (h4) profile facts on `[0,1]` -/
lemma hg_one (e b : ℝ) : hg e b 1 = 0 := by unfold hg hN0; ring

lemma hg_anti {e b : ℝ} (he : 0 ≤ e) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ hg e b u ∧ hg e b u ≤ hg e b s := by
  have hss : s * s ≤ u * u := mul_le_mul hsu hsu hs (le_trans hs hsu)
  have hws : hw b s ≤ hw b u := by
    unfold hw; have := mul_le_mul_of_nonneg_left hss (mul_self_nonneg b); linarith
  have hw0 := hw_pos b s
  have hwu := hw_pos b u
  have hinv : (hw b u)⁻¹ ≤ (hw b s)⁻¹ := inv_anti₀ hw0 hws
  have he2 : 0 ≤ e * (1 / 2) := by linarith
  have hvsu : hv e b u ≤ hv e b s := by
    unfold hv; have := mul_le_mul_of_nonneg_left hinv he2; linarith
  have hv0 : 0 < hv e b u := by
    unfold hv; have := mul_nonneg he2 (inv_nonneg.2 hwu.le); linarith
  have hdsu : hdd b s ≤ hdd b u := by
    unfold hdd hst; have := Real.sqrt_le_sqrt hws; linarith
  have hd0 := hdd_pos b s
  have huu : u * u ≤ 1 * 1 := mul_le_mul hu hu (le_trans hs hsu) zero_le_one
  have hu2 : 0 ≤ 1 - u * u := by linarith
  have hsu2 : 1 - u * u ≤ 1 - s * s := by linarith
  have hid : (hdd b u)⁻¹ ≤ (hdd b s)⁻¹ := inv_anti₀ hd0 hdsu
  have hid0 : 0 ≤ (hdd b u)⁻¹ := (inv_pos.2 (hdd_pos b u)).le
  have k0 : 0 ≤ (1 - u * u) * hv e b u := mul_nonneg hu2 hv0.le
  have k1 : (1 - u * u) * hv e b u ≤ (1 - s * s) * hv e b s := mul_le_mul hsu2 hvsu hv0.le (by linarith)
  unfold hg hN0
  exact ⟨mul_nonneg k0 hid0, mul_le_mul k1 hid hid0 (le_trans k0 k1)⟩

lemma hg1_nonpos {e b : ℝ} (he : 0 ≤ e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : hg1 e b t ≤ 0 := by
  have hw0 := hw_pos b t
  have hiw := inv_nonneg.2 hw0.le
  have he2 : 0 ≤ e * (1 / 2) := by linarith
  have hv0 : 0 ≤ hv e b t := by unfold hv; have := mul_nonneg he2 hiw; linarith
  have hbt : 0 ≤ 2 * (b * b * t) := mul_nonneg zero_le_two (mul_nonneg (mul_self_nonneg b) ht0)
  have hv1n : hv1 e b t ≤ 0 := by
    unfold hv1 hw1
    have : 0 ≤ e * (1 / 2) * (2 * (b * b * t)) * ((hw b t)⁻¹ * (hw b t)⁻¹) :=
      mul_nonneg (mul_nonneg he2 hbt) (mul_nonneg hiw hiw)
    linarith
  have htt : t * t ≤ 1 * 1 := mul_le_mul ht1 ht1 ht0 zero_le_one
  have h1 : 0 ≤ 1 - t * t := by linarith
  have hN1n : hN1 e b t ≤ 0 := by
    unfold hN1
    have k1 : 0 ≤ (2 * t) * hv e b t := mul_nonneg (by linarith) hv0
    have k2 : 0 ≤ (1 - t * t) * (-hv1 e b t) := mul_nonneg h1 (by linarith)
    have e1 : -(2 * t) * hv e b t = -((2 * t) * hv e b t) := by ring
    have e2 : (1 - t * t) * hv1 e b t = -((1 - t * t) * (-hv1 e b t)) := by ring
    rw [e1, e2]; linarith
  have hN00 : 0 ≤ hN0 e b t := by unfold hN0; exact mul_nonneg h1 hv0
  have hd1 : 0 ≤ hdd1 b t := by
    unfold hdd1
    exact mul_nonneg (mul_nonneg (by unfold hw1; exact hbt) (by norm_num)) (inv_nonneg.2 (hst_pos b t).le)
  have hd0 := hdd_pos b t
  have hnum : hN1 e b t * hdd b t - hN0 e b t * hdd1 b t ≤ 0 := by
    have k1 : 0 ≤ (-hN1 e b t) * hdd b t := mul_nonneg (by linarith) hd0.le
    have k2 : 0 ≤ hN0 e b t * hdd1 b t := mul_nonneg hN00 hd1
    have e1 : hN1 e b t * hdd b t = -((-hN1 e b t) * hdd b t) := by ring
    rw [e1]; linarith
  have hii : 0 ≤ (hdd b t)⁻¹ * (hdd b t)⁻¹ := mul_nonneg (inv_nonneg.2 hd0.le) (inv_nonneg.2 hd0.le)
  unfold hg1
  have k := mul_nonneg (neg_nonneg.2 hnum) hii
  have e3 : (hN1 e b t * hdd b t - hN0 e b t * hdd1 b t) * ((hdd b t)⁻¹ * (hdd b t)⁻¹) =
      -((-(hN1 e b t * hdd b t - hN0 e b t * hdd1 b t)) * ((hdd b t)⁻¹ * (hdd b t)⁻¹)) := by ring
  rw [e3]; linarith

/-! ### (h5) the hat profile IS `a·g`: `a · gprof m a t = ĝ(t; 1/a, 1/m)` -/
lemma gprof_hat (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    a * WDG234LC.gprof m a t = hg (1 / (m : ℝ)) (1 / a) t := by
  have ha' : a ≠ 0 := ha.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm' : (m : ℝ) ≠ 0 := hmR.ne'
  have h1a : a * (1 / a) = 1 := mul_one_div_cancel ha'
  have e1 : Real.sqrt (1 + a ^ 2) = a * hs1 (1 / a) := by
    unfold hs1
    have hx : (1 : ℝ) + a ^ 2 = (a * a) * (1 + 1 / a * (1 / a)) := by
      calc (1 : ℝ) + a ^ 2 = (a * (1 / a)) * (a * (1 / a)) + a * a := by rw [h1a]; ring
        _ = (a * a) * (1 + 1 / a * (1 / a)) := by ring
    rw [hx, Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self ha.le]
  have e2 : Real.sqrt (a ^ 2 + t ^ 2) = a * hst (1 / a) t := by
    unfold hst hw
    have hx : a ^ 2 + t ^ 2 = (a * a) * (1 + 1 / a * (1 / a) * (t * t)) := by
      calc a ^ 2 + t ^ 2 = a * a + (a * (1 / a)) * (a * (1 / a)) * (t * t) := by rw [h1a]; ring
        _ = (a * a) * (1 + 1 / a * (1 / a) * (t * t)) := by ring
    rw [hx, Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self ha.le]
  have hs1sq : hs1 (1 / a) * hs1 (1 / a) = 1 + 1 / a * (1 / a) :=
    Real.mul_self_sqrt (by have := mul_self_nonneg (1 / a); linarith)
  have hssq := hst_sq (1 / a) t
  have hdpos : 0 < hs1 (1 / a) + hst (1 / a) t := hdd_pos (1 / a) t
  have k1 : a * (a * hs1 (1 / a) - a * hst (1 / a) t) = (1 - t * t) * (hs1 (1 / a) + hst (1 / a) t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hdpos.ne']
    calc a * (a * hs1 (1 / a) - a * hst (1 / a) t) * (hs1 (1 / a) + hst (1 / a) t)
        = a * a * (hs1 (1 / a) * hs1 (1 / a) - hst (1 / a) t * hst (1 / a) t) := by ring
      _ = a * a * ((1 + 1 / a * (1 / a)) - hw (1 / a) t) := by rw [hs1sq, hssq]
      _ = (a * (1 / a)) * (a * (1 / a)) * (1 - t * t) := by unfold hw; ring
      _ = 1 - t * t := by rw [h1a]; ring
  have hw' : hw (1 / a) t * (a * a) = a ^ 2 + t ^ 2 := by
    unfold hw
    calc (1 + 1 / a * (1 / a) * (t * t)) * (a * a) = a * a + (a * (1 / a)) * (a * (1 / a)) * (t * t) := by ring
      _ = a ^ 2 + t ^ 2 := by rw [h1a]; ring
  have hwne : hw (1 / a) t ≠ 0 := (hw_pos (1 / a) t).ne'
  have k2 : (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) = 1 + 1 / (m : ℝ) * (1 / 2) * (hw (1 / a) t)⁻¹ := by
    rw [← hw']
    field_simp <;> ring
  unfold WDG234LC.gprof
  rw [e1, e2, k2]
  unfold hg hN0 hv hdd
  rw [show a * ((a * hs1 (1 / a) - a * hst (1 / a) t) * (1 + 1 / (m : ℝ) * (1 / 2) * (hw (1 / a) t)⁻¹)) =
      (a * (a * hs1 (1 / a) - a * hst (1 / a) t)) * (1 + 1 / (m : ℝ) * (1 / 2) * (hw (1 / a) t)⁻¹) by ring, k1]
  ring

/-! ### (h6) scaling of the Huber function -/
lemma hub_scale {a : ℝ} (ha : 0 < a) (z y : ℝ) : WDG234S1.hub z (y / a) = WDG234S1.hub (a * z) y / (a * a) := by
  have ha' : a ≠ 0 := ha.ne'
  unfold WDG234S1.hub
  have hle : y / a ≤ z ↔ y ≤ a * z := by
    rw [div_le_iff₀ ha]; constructor <;> intro h <;> linarith
  by_cases h : y ≤ a * z
  · rw [if_pos (hle.2 h), if_pos h]
    field_simp <;> ring
  · rw [if_neg (fun h' => h (hle.1 h')), if_neg h]
    field_simp <;> ring

/-! ### (h8) the HAT cell theorem and leaf assembly (`b̂ = 1/a` in the subcell's interval `cl.A`) -/
theorem hatcell_sound (cl : BCell2) (hpre : bcellPreP profIvB 64 2 cl = true)
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g' : ℕ, g' < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g' : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → cl.A.mem (1 / a) → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
      ∀ ξ : ℝ, 3 ≤ ξ → HubCos m a z ξ := by
  intro m hm a ha hA z hz hzg ξ hξ
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (m : ℝ) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨bh, hbh⟩ : ∃ bh : ℝ, bh = 1 / a := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  have hE : Ebox.mem e := by rw [he]; exact memE m hm
  have hB : Bbox.mem β := by rw [hβ]; exact memB m hm
  have hA' : cl.A.mem bh := by rw [hbh]; exact hA
  have hp : ProfOK profIvB cl.A Ebox Bbox (hg e bh) (hg1 e bh) (hg2 e bh) β := by
    intro T t gI g1I g2I btI ht hq
    exact profIvB_sound ht hA' hE hB hq
  have hgp : ∀ t, a * WDG234LC.gprof m a t = hg e bh t := fun t => by rw [he, hbh]; exact gprof_hat m hm0 ha t
  have haz : 0 < a * z := mul_pos ha hz
  have hazg : a * z ≤ hg e bh 0 := by rw [← hgp 0]; exact mul_le_mul_of_nonneg_left hzg ha.le
  have hcore := bcellP_sound profIvB cl hpre hcen (hg e bh) (hg1 e bh) (hg2 e bh) (hd_hg e bh) (hd_hg1 e bh)
    (hc_hg2 e bh) (fun s u hs hsu hu => hg_anti he0 hs hsu hu) (hg_one e bh) (fun t ht => hg1_nonpos he0 ht.1 ht.2)
    β hβ0 hβ1 hB hp (a * z) haz hazg ξ hξ
  have hfun : (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
        Real.cos (ξ * t)) =
      (fun t => (1 / (a * a)) * ((1 - β * t) * WDG234S1.hub (a * z) (hg e bh t) * Real.cos (ξ * t))) := by
    funext t
    have h1 : WDG234LC.gprof m a t = hg e bh t / a := by
      rw [eq_div_iff ha.ne', mul_comm]; exact hgp t
    have h2 : (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) =
        WDG234S1.hub z (WDG234LC.gprof m a t) := rfl
    rw [h2, h1, hub_scale ha, hβ]
    ring
  unfold HubCos
  rw [hfun, intervalIntegral.integral_const_mul]
  exact mul_nonneg (div_nonneg zero_le_one (mul_self_nonneg a)) hcore

/-- HAT LEAF ASSEMBLY: per-cell checks + centre facts + covering of `[vz p, vz q] ∋ 1/a` ⇒ the Huber inequality, `ξ ≥ 3` -/
theorem hatleaf_sound (cells : List BCell2) (hpre : ∀ cl ∈ cells, bcellPreP profIvB 64 2 cl = true)
    (hcen : ∀ cl ∈ cells, ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (p q : ℤ) (hcov : coverOK2 p q cells = true) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → vz p ≤ 1 / a → 1 / a ≤ vz q → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
      ∀ ξ : ℝ, 3 ≤ ξ → HubCos m a z ξ := by
  intro m hm a ha h1 h2 z hz hzg ξ hξ
  obtain ⟨cl, hcl, hmem⟩ := coverOK2_sound cells p q hcov (1 / a) h1 h2
  exact hatcell_sound cl (hpre cl hcl) (hcen cl hcl) m hm a ha hmem z hz hzg ξ hξ

end WDG234HQ

/-! ## Leaf data and kernel checks: HAT form, b = 1/a ∈ [9/16, 27/32] (2 subcells, centres 0..83 shared by all subcells) -/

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

-- subcell b ∈ [9/16, 45/64]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 10376293541461622784), (Int.ofNat 12970366926827028480)⟩, [(Int.negSucc 19619627634134089727), (Int.negSucc 18799941233198235647), (Int.negSucc 17976008428866240511), (Int.negSucc 17148241447703543807), (Int.negSucc 16317057548618301439), (Int.negSucc 15482878085971312639), (Int.negSucc 14646127560639905791), (Int.negSucc 13807232663582408703), (Int.negSucc 12966621317120917503), (Int.negSucc 12124721718841311231), (Int.negSucc 11281961392724246527), (Int.negSucc 10438766252607406079), (Int.negSucc 9595559682173304831), (Int.negSucc 8752761636076388351), (Int.negSucc 7910787766336618495), (Int.negSucc 7070048577740865535), (Int.negSucc 6230948615959871487), (Int.negSucc 5393885691652341759), (Int.negSucc 4559250143475400703), (Int.negSucc 3727424142467661823), (Int.negSucc 2898781040338272255), (Int.negSucc 2073684763188658175), (Int.negSucc 1252489252411801599), (Int.negSucc 435537953775681535), (Int.ofNat 376836644470259712), (Int.ofNat 1184313424079749120), (Int.ofNat 1986582999784751104), (Int.ofNat 2783348032911966208), (Int.ofNat 3574323496345403392), (Int.ofNat 4359236891388674048), (Int.ofNat 5137828417835630592), (Int.ofNat 5909851098490863616), (Int.ofNat 6675070859415126016), (Int.ofNat 7433266568059944960), (Int.ofNat 8184230030667153408), (Int.ofNat 8927765951248596992), (Int.ofNat 9663691854176059392), (Int.ofNat 10391837972411449344), (Int.ofNat 11112047103977717760), (Int.ofNat 11824174438633439232), (Int.ofNat 12528087357234085888), (Int.ofNat 13223665206195912704), (Int.ofNat 13910799049226715136), (Int.ofNat 14589391398621937664), (Int.ofNat 15259355928558829568), (Int.ofNat 15920617172368359424), (Int.ofNat 16573110206049812480), (Int.ofNat 17216780319940673536), (Int.ofNat 17851582680706056192), (Int.ofNat 18477481985409286144), (Int.ofNat 19094452109291028480), (Int.ofNat 19702475749303779328), (Int.ofNat 20301544064676790272), (Int.ofNat 20891656316088483840), (Int.ofNat 21472819504788537344), (Int.ofNat 22045048013028589568), (Int.ofNat 22608363246875312128), (Int.ofNat 23162793282429255680), (Int.ofNat 23708372516573544448), (Int.ofNat 24245141322957062144), (Int.ofNat 24773145714101321728), (Int.ofNat 25292437010234998784), (Int.ofNat 25803071515543994368), (Int.ofNat 26305110202239680512)], [(Int.negSucc 18577916776666890239), (Int.negSucc 17814183773231644671), (Int.negSucc 17023391088875929599), (Int.negSucc 16207902820869865471), (Int.negSucc 15370115713855389695), (Int.negSucc 14512453670878052351), (Int.negSucc 13637362187763711999), (Int.negSucc 12747302738992300031), (Int.negSucc 11844747142734282751), (Int.negSucc 10932171933218766847), (Int.negSucc 10012052767897550847), (Int.negSucc 9086858896231890943), (Int.negSucc 8159047716341547007), (Int.negSucc 7231059444447051775), (Int.negSucc 6305311921113399295), (Int.negSucc 5384195576709513215), (Int.negSucc 4470068576853688319), (Int.negSucc 3565252167256244223), (Int.negSucc 2672026235340587007), (Int.negSucc 1792625103993831423), (Int.negSucc 929233571338518527), (Int.negSucc 83983207833272319), (Int.ofNat 741051079533264896), (Int.ofNat 1543854208489357312), (Int.ofNat 2322473802614702080), (Int.ofNat 3075022788570906624), (Int.ofNat 3799681707934744576), (Int.ofNat 4494700743550304256), (Int.ofNat 5158401462161637376), (Int.ofNat 5789178277000118272), (Int.ofNat 6385499634889916416), (Int.ofNat 6945908934532136960), (Int.ofNat 7469025183383158784), (Int.ofNat 7953543401868099584), (Int.ofNat 8398234784794411008), (Int.ofNat 8801946630283591680), (Int.ofNat 9163602047881183232), (Int.ofNat 9482199457605877760), (Int.ofNat 9756811892403208192), (Int.ofNat 9970834584662704128), (Int.ofNat 10125484964590911488), (Int.ofNat 10232749990917177344), (Int.ofNat 10292006526281318400), (Int.ofNat 10302700889437110272), (Int.ofNat 10264347187060146176), (Int.ofNat 10176525541000085504), (Int.ofNat 10038880223811862528), (Int.ofNat 9851117714997772288), (Int.ofNat 9613004689721262080), (Int.ofNat 9324365951384158208), (Int.ofNat 8985082319106736128), (Int.ofNat 8595088480462176256), (Int.ofNat 8154370819078750208), (Int.ofNat 7662965226790191104), (Int.ofNat 7120954908420866048), (Int.ofNat 6528468187862794240), (Int.ofNat 5885676322356723712), (Int.ofNat 5192791332325687296), (Int.ofNat 4450063852851167232), (Int.ofNat 3657781012412235776), (Int.ofNat 2816264344474484736), (Int.ofNat 1925867736089493504), (Int.ofNat 986975418034683904), (Int.ofNat 0)], [((Int.ofNat 8297931166720196608), (Int.ofNat 8733653935555870720)), ((Int.ofNat 8291176786226577408), (Int.ofNat 8731353593803702272)), ((Int.ofNat 8279922201042354176), (Int.ofNat 8724453144005705728)), ((Int.ofNat 8264171479407525888), (Int.ofNat 8712954311799209984)), ((Int.ofNat 8243930306617278464), (Int.ofNat 8696859970735439872)), ((Int.ofNat 8219205974737551360), (Int.ofNat 8676174138705969152)), ((Int.ofNat 8190007369535586304), (Int.ofNat 8650901972657897472)), ((Int.ofNat 8156344954591903744), (Int.ofNat 8621049762134622208)), ((Int.ofNat 8118230752677593088), (Int.ofNat 8586624921239552000)), ((Int.ofNat 8075678324514357248), (Int.ofNat 8547635979207311360)), ((Int.ofNat 8028702744900534272), (Int.ofNat 8504092569632768000)), ((Int.ofNat 7977320576454754304), (Int.ofNat 8456005418391437312)), ((Int.ofNat 7921549840893345792), (Int.ofNat 8403386330200932352)), ((Int.ofNat 7861409988193812480), (Int.ofNat 8346248173974454272)), ((Int.ofNat 7796921863426277376), (Int.ofNat 8284604866915991552)), ((Int.ofNat 7728107671823319040), (Int.ofNat 8218471357390782464)), ((Int.ofNat 7654990941769433088), (Int.ofNat 8147863606805921792)), ((Int.ofNat 7577596486179880960), (Int.ofNat 8072798570316562432)), ((Int.ofNat 7495950362285703168), (Int.ofNat 7993294176525484032)), ((Int.ofNat 7410079829875228672), (Int.ofNat 7909369306192805888)), ((Int.ofNat 7320013308377956352), (Int.ofNat 7821043770090061824)), ((Int.ofNat 7225780332690145280), (Int.ofNat 7728338286015414272)), ((Int.ofNat 7127411508060880896), (Int.ofNat 7631274454902898688)), ((Int.ofNat 7024938464055394304), (Int.ofNat 7529874736411574272)), ((Int.ofNat 6918393807947956224), (Int.ofNat 7424162423558373376)), ((Int.ofNat 6807811077376573440), (Int.ofNat 7314161617048961024)), ((Int.ofNat 6693224692695695360), (Int.ofNat 7199897198903951360)), ((Int.ofNat 6574669909094039552), (Int.ofNat 7081394805598584832)), ((Int.ofNat 6452182768393650176), (Int.ofNat 6958680800850083840)), ((Int.ofNat 6325800050999951360), (Int.ofNat 6831782248052686848)), ((Int.ofNat 6195559227952463872), (Int.ofNat 6700726882360360960)), ((Int.ofNat 6061498413025853440), (Int.ofNat 6565543082618519552)), ((Int.ofNat 5923656315502067712), (Int.ofNat 6426259843094413312)), ((Int.ofNat 5782072193043136512), (Int.ofNat 6282906745006194688)), ((Int.ofNat 5636785805436387328), (Int.ofNat 6135513928186200064)), ((Int.ofNat 5487837368759091200), (Int.ofNat 5984112062559682560)), ((Int.ofNat 5335267510415523840), (Int.ofNat 5828732319824871424)), ((Int.ofNat 5179117225029664768), (Int.ofNat 5669406345082699776)), ((Int.ofNat 5019427831092871168), (Int.ofNat 5506166228701413376)), ((Int.ofNat 4856240928685293568), (Int.ofNat 5339044478499946496)), ((Int.ofNat 4689598358304587776), (Int.ofNat 5168073991880966144)), ((Int.ofNat 4519542160567042048), (Int.ofNat 4993288028551118848)), ((Int.ofNat 4346114537301213184), (Int.ofNat 4814720183409049600)), ((Int.ofNat 4169357813581086720), (Int.ofNat 4632404359785742336)), ((Int.ofNat 3989314401202077696), (Int.ofNat 4446374743188176896)), ((Int.ofNat 3806026763197218816), (Int.ofNat 4256665775378530304)), ((Int.ofNat 3619537379762634752), (Int.ofNat 4063312128973471744)), ((Int.ofNat 3429888715441307648), (Int.ofNat 3866348682479665152)), ((Int.ofNat 3237123187565133824), (Int.ofNat 3665810495916474368)), ((Int.ofNat 3041283136055934976), (Int.ofNat 3461732786941984768)), ((Int.ofNat 2842410794518315008), (Int.ofNat 3254150907482341376)), ((Int.ofNat 2640548262624362496), (Int.ofNat 3043100321048952832)), ((Int.ofNat 2435737479924416512), (Int.ofNat 2828616580592566272)), ((Int.ofNat 2228020200765128704), (Int.ofNat 2610735306927767552)), ((Int.ofNat 2017437970633588736), (Int.ofNat 2389492167845347328)), ((Int.ofNat 1804032103810072576), (Int.ofNat 2164922857811869696)), ((Int.ofNat 1587843662111309824), (Int.ofNat 1937063078390661120)), ((Int.ofNat 1368913434975928320), (Int.ofNat 1705948519115784192)), ((Int.ofNat 1147281920824967168), (Int.ofNat 1471614839238426624)), ((Int.ofNat 922989309412245504), (Int.ofNat 1234097649993383936)), ((Int.ofNat 696075465584017408), (Int.ofNat 993432497486299136)), ((Int.ofNat 466579913860710400), (Int.ofNat 749654846419763200)), ((Int.ofNat 234541824427950080), (Int.ofNat 502800064222068736)), ((Int.ofNat 0), (Int.ofNat 252903405998047232))], [(Int.ofNat 839607638206447616), (Int.ofNat 628277388047810560)], [(0, 8, 62), (8, 8, 65), (16, 8, 65), (24, 8, 61), (32, 8, 54), (40, 8, 44), (48, 8, 35), (56, 6, 28)], [27, 25], [([(Int.negSucc 342702076201849213100859050583486627839), (Int.negSucc 328613688946833700293275520075355389951), (Int.negSucc 314026138683162045238077176271182233599), (Int.negSucc 298983035308141515238442519027360202751), (Int.negSucc 283528590956791964296666357157106548735), (Int.negSucc 267707518748254139884336363881294200831), (Int.negSucc 251564930118160979838784013275758591999), (Int.negSucc 235146231256287745866026923035262451711), (Int.negSucc 218497019159821774845600621881282527231), (Int.negSucc 201662977821877179427318112002525626367), (Int.negSucc 184689775061881458997499104030640570367), (Int.negSucc 167622960492700551718999689442050965503), (Int.negSucc 150507865108536883005626137871466364927), (Int.negSucc 133389502953495135025451591462096470015), (Int.negSucc 116312475313688786287380449597730062335), (Int.negSucc 99320877846359394432277455832986157055), (Int.negSucc 82458211029151064387486682103016325119), (Int.negSucc 65767294287614258248036654727229865983), (Int.negSucc 49290184121565417059445113405915004927), (Int.negSucc 33068096513481178488654141092930781183), (Int.negSucc 17141333875180778515169381648588341247), (Int.negSucc 1549216741389533761989921593224069119), (Int.ofNat 13669979609696319817648334040712871936), (Int.ofNat 28479083471122602527217236175531016192), (Int.ofNat 42842079854728442536663698726222561280), (Int.ofNat 56724158401592191295375752677644304384), (Int.ofNat 70091756027827836874247636084448034816), (Int.ofNat 82912594304184490187737194650136477696), (Int.ofNat 95155711601944870127156825101346799616), (Int.ofNat 106791490072900004756072531408088727552), (Int.ofNat 117791677547580071239216952543077728256), (Int.ofNat 128129404474606923403990354063901327360), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 62), ([(Int.negSucc 342702076201991819219416585427295928319), (Int.negSucc 328613688946833700293275520075355389951), (Int.negSucc 314026138683162045238077176271182233599), (Int.negSucc 299533612815196714824905791446209003519), (Int.negSucc 285015067752363713424608113253259673599), (Int.negSucc 270444198258550203049544667713083801599), (Int.negSucc 255828419221272035621349679226662420479), (Int.negSucc 241175183782864142672761843091253493759), (Int.negSucc 218497019159821774845600621881282527231), (Int.negSucc 201662977821877179427318112002525626367), (Int.negSucc 184689775061881458997499104030640570367), (Int.negSucc 167622960492700551718999689442050965503), (Int.negSucc 150507865108536883005626137871466364927), (Int.negSucc 133389502953495135025451591462096470015), (Int.negSucc 116312475313688786287380449597730062335), (Int.negSucc 99320877846359394432277455832986157055), (Int.negSucc 82458211029151064387486682103016325119), (Int.negSucc 65767294287614258248036654727229865983), (Int.negSucc 49290184121565417059445113405915004927), (Int.negSucc 33068096513481178488654141092930781183), (Int.negSucc 17141333875180778515169381648588341247), (Int.negSucc 1549216741389533761989921593224069119), (Int.ofNat 13669979609696319817648334040712871936), (Int.ofNat 28479083471122602527217236175531016192), (Int.ofNat 42842079854728442536663698726222561280), (Int.ofNat 56724158401592191295375752677644304384), (Int.ofNat 70091756027827836874247636084448034816), (Int.ofNat 82912594304184490187737194650136477696), (Int.ofNat 95155711601944870127156825101346799616), (Int.ofNat 106791490072900004756072531408088727552), (Int.ofNat 117791677547580071239216952543077728256), (Int.ofNat 128129404474606923403990354063901327360), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 62), ([(Int.negSucc 303245189675336906516903706948261642239), (Int.negSucc 290575940148213668686295286622810275839), (Int.negSucc 277841057295763682272808457957497896959), (Int.negSucc 265046912580552751845801686121201008639), (Int.negSucc 252199955246119389932015039016022835199), (Int.negSucc 239306697836200094042604400060609331199), (Int.negSucc 226373701527768418605632238908719759359), (Int.negSucc 213407561348161465175353760158129848319), (Int.negSucc 218497019159821774845600621881282527231), (Int.negSucc 201662977821877179427318112002525626367), (Int.negSucc 184689775061881458997499104030640570367), (Int.negSucc 167622960492700551718999689442050965503), (Int.negSucc 150507865108536883005626137871466364927), (Int.negSucc 135284568698805524945258979233271644159), (Int.negSucc 122270839254384158313124183745945927679), (Int.negSucc 109276193307605456813440202875737210879), (Int.negSucc 82458211029151064387486682103016325119), (Int.negSucc 65767294287614258248036654727229865983), (Int.negSucc 49290184121565417059445113405915004927), (Int.negSucc 33068096513481178488654141092930781183), (Int.negSucc 17141333875180778515169381648588341247), (Int.negSucc 1549216741389533761989921593224069119), (Int.ofNat 13669979609696319817648334040712871936), (Int.ofNat 28479083471122602527217236175531016192), (Int.ofNat 42842079854728442536663698726222561280), (Int.ofNat 56724158401592191295375752677644304384), (Int.ofNat 70091756027827836874247636084448034816), (Int.ofNat 82912594304184490187737194650136477696), (Int.ofNat 95155711601944870127156825101346799616), (Int.ofNat 106791490072900004756072531408088727552), (Int.ofNat 117791677547580071239216952543077728256), (Int.ofNat 128129404474606923403990354063901327360), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 65), ([(Int.negSucc 336932767177391932306214001901043711999), (Int.negSucc 322856087821638012541284975107899391999), (Int.negSucc 308706483919430210654141530398261247999), (Int.negSucc 294491034740568526034136636988588031999), (Int.negSucc 280216905976531720062561595173109759999), (Int.negSucc 265891333651030016033913802651074559999), (Int.negSucc 251521607823688125860171706288570367999), (Int.negSucc 237115056164938939828000411107721215999), (Int.negSucc 222679027491732988559980934427836415999), (Int.negSucc 208220875348194519212400572920496127999), (Int.negSucc 193747941710456999467644805984550911999), (Int.negSucc 179267540903266323218079058042552319999), (Int.negSucc 164786943800381548448729795582230527999), (Int.negSucc 150313362388005980876805382348996607999), (Int.negSucc 135853934762125956567249216899907583999), (Int.negSucc 121415710624007932336845204953759743999), (Int.negSucc 82458211029151064387486682103016325119), (Int.negSucc 65767294287614258248036654727229865983), (Int.negSucc 49290184121565417059445113405915004927), (Int.negSucc 33068096513481178488654141092930781183), (Int.negSucc 17141333875180778515169381648588341247), (Int.negSucc 1549216741389533761989921593224069119), (Int.ofNat 13669979609696319817648334040712871936), (Int.ofNat 28479083471122602527217236175531016192), (Int.ofNat 42842079854728442536663698726222561280), (Int.ofNat 56724158401592191295375752677644304384), (Int.ofNat 70091756027827836874247636084448034816), (Int.ofNat 82912594304184490187737194650136477696), (Int.ofNat 95155711601944870127156825101346799616), (Int.ofNat 106791490072900004756072531408088727552), (Int.ofNat 117791677547580071239216952543077728256), (Int.ofNat 128129404474606923403990354063901327360), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 65), ([(Int.negSucc 275653353634945403762773044670312218623), (Int.negSucc 264136860582150578000850165259497897983), (Int.negSucc 252560706084252858718878064940517687295), (Int.negSucc 240930681873763168531495442239155339263), (Int.negSucc 229252650386988255772872490259861995519), (Int.negSucc 217532531600840472441589235975318405119), (Int.negSucc 205776289700402157388148097727946817535), (Int.negSucc 193989919641124153964126408665603244031), (Int.negSucc 182179433678966704151827900729950994431), (Int.negSucc 170350847937312322613361851540288045055), (Int.negSucc 158510169075473051158140966584685953023), (Int.negSucc 146663381130450310907682673130093936639), (Int.negSucc 134816432590876807156796618953096953855), (Int.negSucc 122975223767962887430149448303185494015), (Int.negSucc 111145594521433936453304323510598893567), (Int.negSucc 99333312393023881897417043685448613887), (Int.negSucc 87544061199618449116777949610014408703), (Int.negSucc 75783430132013139778484193443530670079), (Int.negSucc 64056903400300835063603997238238380031), (Int.negSucc 52369850460539542979293582610495700991), (Int.negSucc 40727516858293680601312778600367259647), (Int.negSucc 29135015710499212866605444408706859007), (Int.negSucc 17597319850167301195563148942036172799), (Int.negSucc 6119254648069531143751977509624741887), (Int.ofNat 42842079854728442536663698726222561280), (Int.ofNat 56724158401592191295375752677644304384), (Int.ofNat 70091756027827836874247636084448034816), (Int.ofNat 82912594304184490187737194650136477696), (Int.ofNat 95155711601944870127156825101346799616), (Int.ofNat 106791490072900004756072531408088727552), (Int.ofNat 117791677547580071239216952543077728256), (Int.ofNat 128129404474606923403990354063901327360), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 65), ([(Int.negSucc 319716099958489836959967410259757105151), (Int.negSucc 306358713968131891095809677305348882431), (Int.negSucc 292932129746391475671533182707468075007), (Int.negSucc 279443064824929196695223531916987727871), (Int.negSucc 265898318741089812296525962521041960959), (Int.negSucc 252304757770597172543734620366842101759), (Int.negSucc 238669299463950159686873814989199638527), (Int.negSucc 224998897060610198303868989172808155135), (Int.negSucc 211300523866006782240498899079015694335), (Int.negSucc 197581157671192923463363464607446335487), (Int.negSucc 183847765290334680044324400983391076351), (Int.negSucc 170107287299147431619731219720930590719), (Int.negSucc 156366623042628136159393608953535397887), (Int.negSucc 142632615987267725263757304123063533567), (Int.negSucc 128912039484999284082885082859033329663), (Int.negSucc 115211583009849532438028104960808321023), (Int.negSucc 101537838927714329855893130315397332991), (Int.negSucc 87897289852570606906875202544431267839), (Int.negSucc 74296296636695789596388661334571483135), (Int.negSucc 60741087035084066304253557326496137215), (Int.negSucc 47237745085342434508453919597478805503), (Int.negSucc 33792201227945648409193683374554742783), (Int.negSucc 20410223195283348728594058134840934399), (Int.negSucc 7097407685903190806422978491028865023), (Int.ofNat 42842079854728442536663698726222561280), (Int.ofNat 56724158401592191295375752677644304384), (Int.ofNat 70091756027827836874247636084448034816), (Int.ofNat 82912594304184490187737194650136477696), (Int.ofNat 95155711601944870127156825101346799616), (Int.ofNat 106791490072900004756072531408088727552), (Int.ofNat 117791677547580071239216952543077728256), (Int.ofNat 128129404474606923403990354063901327360), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 65), ([(Int.negSucc 237848683536923928762666058609474928639), (Int.negSucc 227911627900020822894856086434862858239), (Int.negSucc 217923093128224163816238990146205122559), (Int.negSucc 207888076642878388636083386823254999039), (Int.negSucc 197811636872402713179250730118361907199), (Int.negSucc 187698881894375749581019628986118963199), (Int.negSucc 177554957931586006005597716523998248959), (Int.negSucc 167385037757166995430494709480968683519), (Int.negSucc 157194309072071285891649655530869227519), (Int.negSucc 146987962914273411994163671050915676159), (Int.negSucc 136771182155633935176083745616313712639), (Int.negSucc 126549130148255254165904722913289830399), (Int.negSucc 116326939571176699713285436444151644159), (Int.negSucc 106109701533341201080424576235350261759), (Int.negSucc 95902454982867497828320329268178452479), (Int.negSucc 85710176467983897296824206341366087679), (Int.negSucc 75537770294572797904763500247845437439), (Int.negSucc 65390059119987054852139238397103308799), (Int.negSucc 55271775018528071943728830831153643519), (Int.negSucc 45187551048483969572837048917814149119), (Int.negSucc 35141913351439739449210905658948321279), (Int.negSucc 25139273802367888476054973741667450879), (Int.negSucc 15183923231652145953217468335915007999), (Int.negSucc 5280025231247642285626129448100167679), (Int.ofNat 4568389444852933987126900494497218560), (Int.ofNat 14357427881169227704737573818177945600), (Int.ofNat 24083339401078816325771906055164395520), (Int.ofNat 33742519368789028119739270895281111040), (Int.ofNat 43331512401477365037012346003741736960), (Int.ofNat 52847014998312404755087178850359050240), (Int.ofNat 62285877602219612533986117802744872960), (Int.ofNat 71645106109442932968334418082088878080), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 61), ([(Int.negSucc 291318604491091557639724470924220563455), (Int.negSucc 279147634537232015725526314440034615295), (Int.negSucc 266913612606314671631802358286226817023), (Int.negSucc 254622659572293782105810563974473711615), (Int.negSucc 242280971030982999261486148460876922879), (Int.negSucc 229894803388807219329866293595896545279), (Int.negSucc 217470459772690900213175205866801987583), (Int.negSucc 205014275828592620759293823188528529407), (Int.negSucc 192532605486160196801268250997851947007), (Int.negSucc 180031806762247511495744361793757118463), (Int.negSucc 167518227671799287089845833429791277055), (Int.negSucc 154998192321834318288761995950985052159), (Int.negSucc 142477987250805555523606646344241905663), (Int.negSucc 129963848081843265249065106507986632703), (Int.negSucc 117461946551163201357597705260071124991), (Int.negSucc 104978377967192110073408238540996739071), (Int.negSucc 92519149155464663582989472694561406975), (Int.negSucc 80090166937868965275903395133673963519), (Int.negSucc 67697227189586384852290779312090513407), (Int.negSucc 55346004510345415617252025710986395647), (Int.negSucc 43042042547605700495034219099179712511), (Int.negSucc 30790744994341560104064664077286244351), (Int.negSucc 18597367287332832425448341203268403199), (Int.negSucc 6467009020909837256823961947914371071), (Int.ofNat 5595392911391856888509145645972455424), (Int.ofNat 17585070441537251713633693938734858240), (Int.ofNat 29497429716563642582037167478520414208), (Int.ofNat 41328055755260268452398831332717756416), (Int.ofNat 53072716382418657538467290740145782784), (Int.ofNat 64727365448874415949570675120690692096), (Int.ofNat 76288145356771316461222528165487837184), (Int.ofNat 87751388908482090352493507180842975232), (Int.ofNat 137779196037960681275584103894371794944), (Int.ofNat 146716979613402072702647413110676127744), (Int.ofNat 154920087746027712848448242142494588928), (Int.ofNat 162367256839291602587655589654828154880), (Int.ofNat 169038621770584927634577986874257702912), (Int.ofNat 174915706650323150287621090535706460160), (Int.ofNat 179981411954487756087223760512218038272), (Int.ofNat 183929433784564975869752743872952270848), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 61), ([(Int.negSucc 190555277444893962002730273048266539007), (Int.negSucc 182594088147071086194189880605045424127), (Int.negSucc 174591655733304113532963790582429253631), (Int.negSucc 166551983946631001235345641532857253887), (Int.negSucc 158479125406627039779046611167834275839), (Int.negSucc 150377172509877015685392043009418199039), (Int.negSucc 142250248213450418781177424758767091711), (Int.negSucc 134102496745538711970841539669596831743), (Int.negSucc 125938074293931617790302113511499628543), (Int.negSucc 117761139719913356299472716591951511551), (Int.negSucc 109575845342389645968187492254569463807), (Int.negSucc 101386327841781782984758721711576186879), (Int.negSucc 93196699324424900491464108317345841151), (Int.negSucc 85011038592281219401690352700591439871), (Int.negSucc 76833382658053598678961151732357267455), (Int.negSucc 68667718542036879619682441061147344895), (Int.negSucc 60517975386718621869403325881665978367), (Int.negSucc 52388016920904170345944268760531599359), (Int.negSucc 44281634301719075716383165161347743743), (Int.negSucc 36202539358442284112425873935972696063), (Int.negSucc 28154358262775305392756520178539298815), (Int.negSucc 20140625640375664899931635893126823935), (Int.negSucc 12164779140601272937605641847544217599), (Int.negSucc 4230154474242616329118922558874320895), (Int.ofNat 3660019072609807641692128967846264832), (Int.ofNat 11502622644815001569067783501979320320), (Int.ofNat 19294651343570232107177239656104198144), (Int.ofNat 27033217272405583649405167553151500288), (Int.ofNat 34715552110628134557794408453805965312), (Int.ofNat 42339009219593053341212018914285846528), (Int.ofNat 49901065294511590451579287003843264512), (Int.ofNat 57399321573854147743437597981620043776), (Int.ofNat 64831504618732504454156401897348530176), (Int.ofNat 72195466683281544081000474799044034560), (Int.ofNat 79489185689402251448465851206743359488), (Int.ofNat 86710764828352859996256307327283494912), (Int.ofNat 93858431808904906415980086433847181312), (Int.ofNat 100930537771780949764646557834002038784), (Int.ofNat 107925555895630957987626876952494735360), (Int.ofNat 114842079713612325355089587822816919552), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 54), ([(Int.negSucc 252161650403402701843101032734651318271), (Int.negSucc 241626614798873369840850186088168292351), (Int.negSucc 231037002211099635825909075575452991487), (Int.negSucc 220398110790128980824390137018100744191), (Int.negSucc 209715303364292716248001457565529538559), (Int.negSucc 198993995398807875735638175766659727359), (Int.negSucc 188239642799557126770814410002381406207), (Int.negSucc 177457729620482296282104540925364535295), (Int.negSucc 166653755741652284390540359996062826495), (Int.negSucc 155833224580969179988441195143671840767), (Int.negSucc 145001630898810690352523607842825961471), (Int.negSucc 134164448761160252462801078567483473919), (Int.negSucc 123327119715132200757134220886349447167), (Int.negSucc 112495041236190103524278118490621083647), (Int.negSucc 101673555500103124669609556774175637503), (Int.negSucc 90867938527725789112569750882000830463), (Int.negSucc 80083389750255271077019287820552896511), (Int.negSucc 69325022037013957563796504036235018239), (Int.negSucc 58597852223276819817462234485983543295), (Int.negSucc 47906792169841129128388930875399602175), (Int.negSucc 37256640386898571307029915384093343743), (Int.negSucc 26652074241832044232038006534464077823), (Int.negSucc 16097642773362606359855501953885798399), (Int.negSucc 5597760124984346130942047693742014463), (Int.ofNat 4843300391531352781387497841820172288), (Int.ofNat 15221411597602671904368035653096570880), (Int.ofNat 25532597112981567087915380621648592896), (Int.ofNat 35773035386515991805758578156258721792), (Int.ofNat 45939063101586573590189953772429508608), (Int.ofNat 56027177963333517064774486920320253952), (Int.ofNat 66034040884492834490734997623598481408), (Int.ofNat 75956477585798486747051865847453712384), (Int.ofNat 85791479627338276662154887836135849984), (Int.ofNat 95536204898679700057815308196422615040), (Int.ofNat 105187977585447373416632284933722734592), (Int.ofNat 114744287642108909023996805666735915008), (Int.ofNat 124202789797060406953785556508614852608), (Int.ofNat 133561302116102733267037245102574534656), (Int.ofNat 142817804157731156756124912775845642240), (Int.ofNat 151970434745466995607998968655687712768), (Int.ofNat 186782229764002565580340794649223364608), (Int.ofNat 188760920252702909296501150618593787904), (Int.ofNat 189854010395259938788431299141330534400), (Int.ofNat 190051286575426140281528156779867799552), (Int.ofNat 189343785643399057900405195856377020416), (Int.ofNat 187723762214397215906287102717501374464), (Int.ofNat 185184654275281492241110945280712245248), (Int.ofNat 181721047328550335655950545787350417408), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 54), ([(Int.negSucc 134586278846953909761440278348969279487), (Int.negSucc 128963412573412739310293690423137271807), (Int.negSucc 123311416917692297153511515973906071551), (Int.negSucc 117633119662282595346378985278346887167), (Int.negSucc 111931383110424636481171275716482826239), (Int.negSucc 106209097659253035100127198753262141439), (Int.negSucc 100469175290305478321475822960018194431), (Int.negSucc 94714543008587864917043406798673936383), (Int.negSucc 88948136265987480786761723190584541183), (Int.negSucc 83172892402639897389671846450059804671), (Int.negSucc 77391744137898784240630146135687692287), (Int.negSucc 71607613145895377644348670889091399679), (Int.negSucc 65823403744459597584230599127593910271), (Int.negSucc 60041996729052003875207501143911432191), (Int.negSucc 54266243380018231627359718649486114815), (Int.negSucc 48498959668830522810694785526352838655), (Int.negSucc 42742920688750794776119128137503080447), (Int.negSucc 37000855332357399428222373151595560959), (Int.negSucc 31275441235960879424426893981079568383), (Int.negSucc 25569300007826652647969473831217659903), (Int.negSucc 19884992757582908072861334187358027775), (Int.negSucc 14225015937286718078782215119853060095), (Int.negSucc 8591797506117515853572148983077273599), (Int.negSucc 2987693425603215943511489956498374655), (Int.ofNat 2585015508866623665118665198903754752), (Int.ofNat 8124126497593574676789282897154539520), (Int.ofNat 13627517226498519023770368751943286784), (Int.ofNat 19093148018461028518500698236615917568), (Int.ofNat 24519063650903638263413695693069484032), (Int.ofNat 29903394843418916751324271035923038208), (Int.ofNat 35244359424416194134624345334304735232), (Int.ofNat 40540263185304458270855425623731470336), (Int.ofNat 45789500430958104087566274715489140736), (Int.ofNat 50990554241311884095865385266614108160), (Int.ofNat 56141996453522273401595360122679328768), (Int.ofNat 61242487380577388752567492563678789632), (Int.ofNat 66290775280281105709907514056383660032), (Int.ofNat 71285695588537018031563477116543565824), (Int.ofNat 76226169934770874256801392938146856960), (Int.ofNat 81111204952956783709060220563249692672), (Int.ofNat 85939890905280211132302928297326542848), (Int.ofNat 90711400135010427305320977245231120384), (Int.ofNat 95424985363428763463401936230868320256), (Int.ofNat 100079977846579721098128679023404908544), (Int.ofNat 104675785408532692447437356452573872128), (Int.ofNat 109211890364734671860975582894048149504), (Int.ofNat 113687847350990833676189602632779694080), (Int.ofNat 118103281071193004919502504755416006656), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 44), ([(Int.negSucc 202791374612714961266592032509252337663), (Int.negSucc 194318974672364758270310171228843802623), (Int.negSucc 185802683278113292076215027175266451455), (Int.negSucc 177246761264743783154436532743337672703), (Int.negSucc 168655521482078473857388409174852894719), (Int.negSucc 160033319111144188464667588062158520319), (Int.negSucc 151384541855828229923909039700203012095), (Int.negSucc 142713600057019207654442922972389834751), (Int.negSucc 134024916783163862273862508678481969151), (Int.negSucc 125322917947876129148312098031917858815), (Int.negSucc 116612022502286682282668004734155096063), (Int.negSucc 107896632754850141899400283520279511039), (Int.negSucc 99181124861962892538999812819167215615), (Int.negSucc 90469839537079753198143799935815909375), (Int.negSucc 81767073020988799189158162676840398847), (Int.negSucc 73077068351915164295709857436944826367), (Int.negSucc 64404006973777828224999146903037804543), (Int.negSucc 55752000716414687886101801337754746879), (Int.negSucc 47125084177949563490148920362115530751), (Int.negSucc 38527207534792672210080524531570573311), (Int.negSucc 29962229805459749287035219721981001727), (Int.negSucc 21433912583990289230545931507689586687), (Int.negSucc 12945914260999732995021706311290060799), (Int.negSucc 4501784742770308372407885159483834367), (Int.ofNat 3895039322948887032398428426318381056), (Int.ofNat 12241238810444089134752222501467586560), (Int.ofNat 20533615867800886288094522148181245952), (Int.ofNat 28769097158490759872400272179440123904), (Int.ofNat 36944736600063441621164771180749520896), (Int.ofNat 45057717605667676668869425098678861824), (Int.ofNat 53105354841926511730786817960885354496), (Int.ofNat 61085095515999580677658943590034833408), (Int.ofNat 68994520205011683342445519035179204608), (Int.ofNat 76831343250217778124910837264526868480), (Int.ofNat 84593412730124154955235310426604437504), (Int.ofNat 92278710036496615268404007098904477696), (Int.ofNat 99885349074238485256488333623370448896), (Int.ofNat 107411575106121288665937009628070019072), (Int.ofNat 114855763269246906176264794473895034880), (Int.ofNat 122216416783530400477928961003346722816), (Int.ofNat 129492164877868451574461204316232351744), (Int.ofNat 136681760458964699684596519574806986752), (Int.ofNat 143784077545182116310167506382296711168), (Int.ofNat 150798108489179818334184864723324895232), (Int.ofNat 157722961014479034312177154899348291584), (Int.ofNat 164557855086420813861911356266734682112), (Int.ofNat 171302119640926071441251912904857354240), (Int.ofNat 177955189190826908269953647299545530368), (Int.ofNat 177328637290657818308526951938423521280), (Int.ofNat 172004192354794845498498308077286064128), (Int.ofNat 165745514021774659002974181640107982848), (Int.ofNat 158551397489974885072024252277321629696), (Int.ofNat 150421591581671037711812088025346736128), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 44), ([(Int.negSucc 70788876233554317547476651158752198655), (Int.negSucc 67831395068864686590753038428060778495), (Int.negSucc 64858592608070322461473089893982797823), (Int.negSucc 61871956191087417559820094481750818815), (Int.negSucc 58872991314847799864481202016490618879), (Int.negSucc 55863218252939393749212825224772321279), (Int.negSucc 52844168631783791106271610538645520383), (Int.negSucc 49817381979755449638604335438268203007), (Int.negSucc 46784402268068366084814570915897540607), (Int.negSucc 43746774461105939962414819241847947263), (Int.negSucc 40706041092840677781469932853192032255), (Int.negSucc 37663738887745852584777868799807324159), (Int.negSucc 34621395441332436952865784039382974463), (Int.negSucc 31580525976957959425907277402162069503), (Int.negSucc 28542630193798469390626335432367931391), (Int.negSucc 25509189219482530211531962826434281471), (Int.negSucc 22481662680765093840721254145826226175), (Int.negSucc 19461485904045245054107750931911147519), (Int.negSucc 16450067256260604738316575905842987007), (Int.negSucc 13448785635056783293553811364929077247), (Int.negSucc 10458988117372408307970036971614502911), (Int.negSucc 7481987771948254305851220861231562751), (Int.negSucc 4519061642055934915160614269825843199), (Int.negSucc 1571448902078153807618370952046313471), (Int.ofNat 1359650809032821961025507552577716224), (Int.ofNat 4273078876026200941803324318144266240), (Int.ofNat 7167719016990018979108264968672247808), (Int.ofNat 10042498414899603046017409342679023616), (Int.ofNat 12896388673619544675589881775033155584), (Int.ofNat 15728406600356780982392836694575415296), (Int.ofNat 18537614819286378533398017188491689984), (Int.ofNat 21323122220829482237179176099755589632), (Int.ofNat 24084084251183957965446873266291474432), (Int.ofNat 26819703049916521066272099632330833920), (Int.ofNat 29529227440580079118353913967611478016), (Int.ofNat 32211952782709880538660551115390582784), (Int.ofNat 34867220692522995022370556330412867584), (Int.ofNat 37494418639645651794040500267975180288), (Int.ofNat 40092979429251092915731637904888299520), (Int.ofNat 42662380576690334540809617868811403264), (Int.ofNat 45202143583574760451277821308594814976), (Int.ofNat 47711833124027339126292461353600811008), (Int.ofNat 50191056148911256501210893892475420672), (Int.ofNat 52639460916329022756949486571175804928), (Int.ofNat 55056735957169377659852289079389454336), (Int.ofNat 57442608982844920613337723222987112448), (Int.ofNat 59796845743392457215993415639981096960), (Int.ofNat 62119248842836855397173943572965097472), (Int.ofNat 64409656519627203289452944428508381184), (Int.ofNat 66667941398501262456006351345982373888), (Int.ofNat 68894009219649943910578620828965928960), (Int.ofNat 71087797552566866181511619021537017856), (Int.ofNat 73249274499183524133872680238101561344), (Int.ofNat 75378437391980196169674367736406343680), (Int.ofNat 77475311491915251610434898427052556288), (Int.ofNat 79539948691076053338881305233992974336), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 35), ([(Int.negSucc 143843673814363304397124940941448183807), (Int.negSucc 137834043790541997828108038788431740927), (Int.negSucc 131793280746441752768183268339542392831), (Int.negSucc 125724406971003136566308350645594226687), (Int.negSucc 119630481648396214344630399770914979839), (Int.negSucc 113514593989097622106599530435748823039), (Int.negSucc 107379856272650632135819452752605478911), (Int.negSucc 101229396835442345907376386225832198143), (Int.negSucc 95066353041752317293792249858117074943), (Int.negSucc 88893864273989829256555888487277002751), (Int.negSucc 82715064975945976001014129990049988607), (Int.negSucc 76533077786453824053697820878574714879), (Int.negSucc 70351006794207699514611744504757092351), (Int.negSucc 64171930947567753462270216509243523071), (Int.negSucc 57998897649608836007966799262757421055), (Int.negSucc 51834916565843613148533917859757162495), (Int.negSucc 45682953671803852188827928990652039167), (Int.negSucc 39545925564465692590912187980432015359), (Int.negSucc 33426694058921631137698231327490310143), (Int.negSucc 27328061088380837195532070421176254463), (Int.negSucc 21252763926071430616253054584059068415), (Int.negSucc 15203470740238103478645824573235265535), (Int.negSucc 9182776495027521326337380694202777599), (Int.negSucc 3193199204641755242746202538949738495), (Int.ofNat 2762823453090045786410798808702124032), (Int.ofNat 8682937160892645875820836912701112320), (Int.ofNat 14564873623240351474426620768151404544), (Int.ofNat 20406452865674316531517580780228313088), (Int.ofNat 26205585177407699533485805846776512512), (Int.ofNat 31960272701277810648580506900997603328), (Int.ofNat 37668610680639575722450025029369331712), (Int.ofNat 43328788372302627111219939812495589376), (Int.ofNat 48939089634860339716876064770307915776), (Int.ofNat 54497893208278352607257244486661570560), (Int.ofNat 60003672694828919719487433995911692288), (Int.ofNat 65454996258345667730243015558259802112), (Int.ofNat 70850526056682267963079342464027328512), (Int.ofNat 76189017422258529203040499507012829184), (Int.ofNat 81469317809759560715120200740356751360), (Int.ofNat 86690365525379495580757351687627210752), (Int.ofNat 91851188255814394325863387304525037568), (Int.ofNat 96950901414716932057838034519163142144), (Int.ofNat 101988706322480409493878413925963268096), (Int.ofNat 106963888236203661774967320143099592704), (Int.ofNat 111875814247672472472007445278305026048), (Int.ofNat 116723931063871987087295188292614488064), (Int.ofNat 121507762686635691567699658538253025280), (Int.ofNat 126226908005453433376700053792799850496), (Int.ofNat 130881038319306025507586327364671373312), (Int.ofNat 135469894800441873283885284040307113984), (Int.ofNat 139993285912027030280993319708556001280), (Int.ofNat 144451084794675194428249909919280529408), (Int.ofNat 148843226631205962656220634257599496192), (Int.ofNat 141356758384334327922270113182792024064), (Int.ofNat 131358432756065553623204091016477933568), (Int.ofNat 120428981854859335336641176759267491840), (Int.ofNat 108571564819206521671815709214315118592), (Int.ofNat 95790092735589198914541881067187470336), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 35), ([(Int.negSucc 18308248343026993928902079374845542399), (Int.negSucc 17543349922344100878399770615768678399), (Int.negSucc 16774488928599629183877737747159449599), (Int.negSucc 16002050035064366550955649952802406399), (Int.negSucc 15226422610989162971154504799485951999), (Int.negSucc 14447999847336751525189206421798911999), (Int.negSucc 13667177871272687559857907332389273599), (Int.negSucc 12884354853658134540415686361166643199), (Int.negSucc 12099930114413457840008337810469683199), (Int.negSucc 11314303230324127071890150686038425599), (Int.negSucc 10527873149594278562282070765626982399), (Int.negSucc 9741037317907308457500585140158463999), (Int.negSucc 8954190819907452463408595374545305599), (Int.negSucc 8167725540407703815044672050010521599), (Int.negSucc 7382029349175402178513136576679116799), (Int.negSucc 6597485312786742235396699679673548799), (Int.negSucc 5814470937010139051968975832770150399), (Int.negSucc 5033357442771335911686861234372607999), (Int.negSucc 4254509078424367985606456564200243199), (Int.negSucc 3478282470629787967576679015199539199), (Int.negSucc 2705026016204183097033528353541324799), (Int.negSucc 1935079316365663552685667884256460799), (Int.negSucc 1168772655003527912280647039713279999), (Int.negSucc 406426521911455117984069466246348799), (Int.ofNat 351648818232985853018040161638809600), (Int.ofNat 1105153710782424660872954113949696000), (Int.ofNat 1853799449833441674417813977248563200), (Int.ofNat 2597308570880885857468903007348326400), (Int.ofNat 3335415098070303077716231175379353600), (Int.ofNat 4067864746565117029966200038647398400), (Int.ofNat 4794415081249717045124342474185113600), (Int.ofNat 5514835632926983760341312054545612800), (Int.ofNat 6228907973200095273729706974563532800), (Int.ofNat 6936425750058215078646181860999168000), (Int.ofNat 7637194685449839344899662761322086400), (Int.ofNat 8331032537004307257809964224846233600), (Int.ofNat 9017769025795829118173621291424153600), (Int.ofNat 9697245732044386906193749202907955200), (Int.ofNat 10369315961180160028165715848593408000), (Int.ofNat 11033844582103207653006619501500825600), (Int.ofNat 11690707839955469589474921404589670400), (Int.ofNat 12339793145659524358957762507649843200), (Int.ofNat 12980998844243705758820417686785228800), (Int.ofNat 13614233964098425803249981295113011200), (Int.ofNat 14239417949433798520463018410010214400), (Int.ofNat 14856480377785951837357379398349619200), (Int.ofNat 15465360664685563790555861519171584000), (Int.ofNat 16066007757273386998953094926879948800), (Int.ofNat 16658379818882362692760106406877593600), (Int.ofNat 17242443906230185818228092625433395200), (Int.ofNat 17818175640740936145295294158864384000), (Int.ofNat 18385558875905785905205988181829222400), (Int.ofNat 18944585361872626581509184723458457600), (Int.ofNat 19495254408736262309704302562639872000), (Int.ofNat 20037572549781635804910229929538355200), (Int.ofNat 20571553205948208560926380245018214400), (Int.ofNat 21097216352517468056186867031631462400), (Int.ofNat 21614588188978567230132306936070144000), (Int.ofNat 22123700813121036437476990190511718400), (Int.ofNat 22624591900012112488044031225574195200), (Int.ofNat 23117304386688443443755367858071142400), (Int.ofNat 23601886163125778836495991378752307200), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 28), ([(Int.negSucc 76008912603708526837563273014641950719), (Int.negSucc 72833344077484992453159216928543211519), (Int.negSucc 69641324448792222964826683569214586879), (Int.negSucc 66434450735349907620445217752004689919), (Int.negSucc 63214339450808283223091824826096025599), (Int.negSucc 59982622975117795952055430407625113599), (Int.negSucc 56740945878230880319168002578794414079), (Int.negSucc 53490961214750056174559835817204776959), (Int.negSucc 50234326809736426729689300239080488959), (Int.negSucc 46972701554657716589969527688323399679), (Int.negSucc 43707741731350038916473814367569182719), (Int.negSucc 40441097383752495325165052839015219199), (Int.negSucc 37174408753663871359541720391541063679), (Int.negSucc 33909302798395616656182203470294548479), (Int.negSucc 30647389806310384433705704733320151039), (Int.negSucc 27390260124740472754765866816126320639), (Int.negSucc 24139481014650515908006106669116293119), (Int.negSucc 20896593644718850921972831525168742399), (Int.negSucc 17663110236147046144767735286946856959), (Int.negSucc 14440511367752158436943981207890165759), (Int.negSucc 11230243451156273730525357172787773439), (Int.negSucc 8033716381988062626413283404666634239), (Int.negSucc 4852301373856044369912963828547583999), (Int.negSucc 1687328978993382284992887571234160639), (Int.ofNat 1459912701175936765543814003561594880), (Int.ofNat 4588179614054606713074042241076428800), (Int.ofNat 7696273162083208101294017474419752960), (Int.ofNat 10783041417730088851575307608438865920), (Int.ofNat 13847380149989796131967543543941038080), (Int.ofNat 16888233664534962024185635005813227520), (Int.ofNat 19904595462591412993379955197953966080), (Int.ofNat 22895508723346284960113682275987619840), (Int.ofNat 25860066614828919876658625844703395840), (Int.ofNat 28797412441649163430930082410423910400), (Int.ofNat 31706739634922822088233468643162193920), (Int.ofNat 34587291593353872556235407350646702080), (Int.ofNat 37438361383338066885731249230530478080), (Int.ofNat 40259291305952576419781013467100610560), (Int.ofNat 43049472340906217549467113910330982400), (Int.ofNat 45808343475054914283471573471650119680), (Int.ofNat 48535390925101961230321102718364549120), (Int.ofNat 51230147263842662386774138216733736960), (Int.ofNat 53892190458337965355670384553901424640), (Int.ofNat 56521142828921687027311964832776847360), (Int.ofNat 59116669938465903169193845297847992320), (Int.ofNat 61678479419574153982624806834284789760), (Int.ofNat 64206319748477067557620927918453555200), (Int.ofNat 66699978973040065079238571330256240640), (Int.ofNat 69159283403267767408667418557499310080), (Int.ofNat 71584096271129793430158413230831042560), (Int.ofNat 73974316366012664144112914063897395200), (Int.ofNat 76329876653727452770248610473018654720), (Int.ofNat 78650742884012956762953529083329249280), (Int.ofNat 80936912192644114565123721272072601600), (Int.ofNat 83188411703345431207970240387937730560), (Int.ofNat 85405297134774173915624587393310392320), (Int.ofNat 87587651416733149000531111840548126720), (Int.ofNat 89735583319577880181584144769430323200), (Int.ofNat 82089189005211363286121547852951846912), (Int.ofNat 67474150213642734161937773601033814016), (Int.ofNat 51950907606434216520242021043196133376), (Int.ofNat 35525989247457295056828563428384702464), (Int.ofNat 18206482943528312617359286500132388864), (Int.ofNat 0)], 28), ([(Int.negSucc 723836499576702341340704564542382800895), (Int.negSucc 693595409059174785913044310512774414335), (Int.negSucc 663197653908282540208920294758268534783), (Int.negSucc 632658442599931697264192157963786387455), (Int.negSucc 601993169270704711959268958947854254079), (Int.negSucc 571217379152717594112363829066706452479), (Int.negSucc 540346733564056627469297107929602719743), (Int.negSucc 509396974622535489913016987674191331327), (Int.negSucc 478383889875272451001714298548731772927), (Int.negSucc 447323277024826892571196955936449101823), (Int.negSucc 416230908922111907803263856620649578495), (Int.negSucc 385122499014249864731456026075264450559), (Int.negSucc 354013667402113439094857551143212417023), (Int.negSucc 322919907677768871941686085901210353663), (Int.negSucc 291856554694088076814774704523624579071), (Int.negSucc 260838753404559910899265001796615012351), (Int.negSucc 229881428910092984473545961658925449215), (Int.negSucc 198999257833509162493763170571984568319), (Int.negSucc 168206641129428541729726459635541475327), (Int.negSucc 137517678420534496339691425653921415167), (Int.negSucc 106946143953683264850061041907785531391), (Int.negSucc 76505464232184350327492161139304824831), (Int.negSucc 46208697388624615786246685045502771199), (Int.negSucc 16068514335374276009348808526740324351), (Int.ofNat 13902818276276713234317154437178589184), (Int.ofNat 43693453274115558125186490121941155840), (Int.ofNat 73291976356423001762615208780001968128), (Int.ofNat 102687417662379901345686783985247584256), (Int.ofNat 131869261547460748390217493373930962944), (Int.ofNat 160827454584240142630169135317711323136), (Int.ofNat 189552411836891881135598952249865273344), (Int.ofNat 218035021455184444100705830815936806912), (Int.ofNat 246266647635014598794817229294992883712), (Int.ofNat 274239132025326254210223860022478110720), (Int.ofNat 301944793632170108017562718085532614656), (Int.ofNat 329376427305321948539439695258812678144), (Int.ofNat 356527300882354984119057285812211154944), (Int.ofNat 383391151065061572260612890821874679808), (Int.ofNat 409962178124164701586084692289199800320), (Int.ofNat 436235039504738718906599843149406797824), (Int.ofNat 462204842423946864315503113512226390016), (Int.ofNat 487867135550227297131673372927436259328), (Int.ofNat 513217899843774745226994936406240919552), (Int.ofNat 538253538643116670429032323029084930048), (Int.ofNat 562970867087534602847098497070085963776), (Int.ofNat 587367100948369106439554027857136058368), (Int.ofNat 611439844952769328474100336923361935360), (Int.ofNat 635187080670449715120333708119194468352), (Int.ofNat 658607154043301025708467088416040812544), (Int.ofNat 681698762622847497716702143833763217408), (Int.ofNat 704460942575590254392592513824572047360), (Int.ofNat 726893055531751297404806460882179588096), (Int.ofNat 748994775324459806018133365822381359104), (Int.ofNat 770766074677563924638146941655323770880), (Int.ofNat 792207211891585640296940377045423095808), (Int.ofNat 813318717577955321670991310492350283776), (Int.ofNat 834101381481140000888288804029853597696), (Int.ofNat 854556239426422569322926414826842357760), (Int.ofNat 874684560434802878693221603899852455936), (Int.ofNat 894487834031017488288354467709775249408), (Int.ofNat 913967757777483469364588369927676624896), (Int.ofNat 933126225056449187418209318317890469888), (Int.negSucc 30976054448652121734656616431104294911), (Int.negSucc 30976054448652121734656616431104294911)], 27), ([(Int.negSucc 723836499576702341340704564542382800895), (Int.negSucc 693595409059174785913044310512774414335), (Int.negSucc 663197653908282540208920294758268534783), (Int.negSucc 632658442599931697264192157963786387455), (Int.negSucc 601993169270704711959268958947854254079), (Int.negSucc 571217379152717594112363829066706452479), (Int.negSucc 540346733564056627469297107929602719743), (Int.negSucc 509396974622535489913016987674191331327), (Int.negSucc 478383889875272451001714298548731772927), (Int.negSucc 447323277024826892571196955936449101823), (Int.negSucc 416230908922111907803263856620649578495), (Int.negSucc 385122499014249864731456026075264450559), (Int.negSucc 354013667402113439094857551143212417023), (Int.negSucc 322919907677768871941686085901210353663), (Int.negSucc 291856554694088076814774704523624579071), (Int.negSucc 260838753404559910899265001796615012351), (Int.negSucc 229881428910092984473545961658925449215), (Int.negSucc 198999257833509162493763170571984568319), (Int.negSucc 168206641129428541729726459635541475327), (Int.negSucc 137517678420534496339691425653921415167), (Int.negSucc 106946143953683264850061041907785531391), (Int.negSucc 76505464232184350327492161139304824831), (Int.negSucc 46208697388624615786246685045502771199), (Int.negSucc 16068514335374276009348808526740324351), (Int.ofNat 13902818276276713234317154437178589184), (Int.ofNat 43693453274115558125186490121941155840), (Int.ofNat 73291976356423001762615208780001968128), (Int.ofNat 102687417662379901345686783985247584256), (Int.ofNat 131869261547460748390217493373930962944), (Int.ofNat 160827454584240142630169135317711323136), (Int.ofNat 189552411836891881135598952249865273344), (Int.ofNat 218035021455184444100705830815936806912), (Int.ofNat 246266647635014598794817229294992883712), (Int.ofNat 274239132025326254210223860022478110720), (Int.ofNat 301944793632170108017562718085532614656), (Int.ofNat 329376427305321948539439695258812678144), (Int.ofNat 356527300882354984119057285812211154944), (Int.ofNat 383391151065061572260612890821874679808), (Int.ofNat 409962178124164701586084692289199800320), (Int.ofNat 436235039504738718906599843149406797824), (Int.ofNat 462204842423946864315503113512226390016), (Int.ofNat 487867135550227297131673372927436259328), (Int.ofNat 513217899843774745226994936406240919552), (Int.ofNat 538253538643116670429032323029084930048), (Int.ofNat 562970867087534602847098497070085963776), (Int.ofNat 587367100948369106439554027857136058368), (Int.ofNat 611439844952769328474100336923361935360), (Int.ofNat 635187080670449715120333708119194468352), (Int.ofNat 658607154043301025708467088416040812544), (Int.ofNat 681698762622847497716702143833763217408), (Int.ofNat 704460942575590254392592513824572047360), (Int.ofNat 726893055531751297404806460882179588096), (Int.ofNat 748994775324459806018133365822381359104), (Int.ofNat 770766074677563924638146941655323770880), (Int.ofNat 792207211891585640296940377045423095808), (Int.ofNat 813318717577955321670991310492350283776), (Int.ofNat 834101381481140000888288804029853597696), (Int.ofNat 854556239426422569322926414826842357760), (Int.ofNat 874684560434802878693221603899852455936), (Int.ofNat 894487834031017488288354467709775249408), (Int.ofNat 913967757777483469364588369927676624896), (Int.ofNat 933126225056449187418209318317890469888), (Int.ofNat 951965313125729833140534382373818597376), (Int.negSucc 23179344369233331448584787896219729919)], 25)]⟩
-- subcell b ∈ [45/64, 27/32]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(Int.ofNat 12970366926827028480), (Int.ofNat 15564440312192434176)⟩, [(Int.negSucc 19777103588203954175), (Int.negSucc 18957511180295340031), (Int.negSucc 18131320463840772095), (Int.negSucc 17299156205419102207), (Int.negSucc 16461655159802429439), (Int.negSucc 15619463883666751487), (Int.negSucc 14773236505665077247), (Int.negSucc 13923632470126755839), (Int.negSucc 13071314272233979903), (Int.negSucc 12216945201922441215), (Int.negSucc 11361187113753116671), (Int.negSucc 10504698239213633535), (Int.negSucc 9648131056917807103), (Int.negSucc 8792130235618295807), (Int.negSucc 7937330663135379455), (Int.negSucc 7084355573751218175), (Int.negSucc 6233814784437911551), (Int.negSucc 5386303049448816639), (Int.negSucc 4542398540856426495), (Int.negSucc 3702661460975943679), (Int.negSucc 2867632791657381887), (Int.negSucc 2037833182996332543), (Int.negSucc 1213761983241781247), (Int.negSucc 395896409917751295), (Int.ofNat 415309139065962496), (Int.ofNat 1219423636763443200), (Int.ofNat 2016039844744003584), (Int.ofNat 2804774601123430400), (Int.ofNat 3585268984913592320), (Int.ofNat 4357188362495328256), (Int.ofNat 5120222323344932864), (Int.ofNat 5874084512144556032), (Int.ofNat 6618512364843040768), (Int.ofNat 7353266756854480896), (Int.ofNat 8078131571011354624), (Int.ofNat 8792913193828614144), (Int.ofNat 9497439947594924032), (Int.ofNat 10191561466662879232), (Int.ofNat 10875148025135628288), (Int.ofNat 11548089823919079424), (Int.ofNat 12210296243666026496), (Int.ofNat 12861695070792843264), (Int.ofNat 13502231702793093120), (Int.ofNat 14131868338720079872), (Int.ofNat 14750583160492261376), (Int.ofNat 15358369510054690816), (Int.ofNat 15955235066943111168), (Int.ofNat 16541201030797328384), (Int.ofNat 17116301312128974848), (Int.ofNat 17680581735235977216), (Int.ofNat 18234099255679647744), (Int.ofNat 18776921195545624576), (Int.ofNat 19309124498065719296), (Int.ofNat 19830795003966259200), (Int.ofNat 20342026750885101568), (Int.ofNat 20842921297115611136), (Int.ofNat 21333587070768119808), (Int.ofNat 21814138744919293952), (Int.ofNat 22284696639420497920), (Int.ofNat 22745386149566480384), (Int.ofNat 23196337201775378432), (Int.ofNat 23637683736112267264), (Int.ofNat 24069563215706587136), (Int.ofNat 24492116162375581696)], [(Int.negSucc 18094192586989240319), (Int.negSucc 17357434603354193919), (Int.negSucc 16591715199069716479), (Int.negSucc 15799594371122200575), (Int.negSucc 14983684242704171007), (Int.negSucc 14146640113240637439), (Int.negSucc 13291151326885969919), (Int.negSucc 12419932028277882879), (Int.negSucc 11535711874804875263), (Int.negSucc 10641226773854945279), (Int.negSucc 9739209712540319743), (Int.negSucc 8832381744675028991), (Int.negSucc 7923443197047472127), (Int.negSucc 7015065153389461503), (Int.negSucc 6109881269661728767), (Int.negSucc 5210479969964130303), (Int.negSucc 4319397066724868095), (Int.negSucc 3439108843253006335), (Int.negSucc 2572025630900092927), (Int.negSucc 1720485907271778303), (Int.negSucc 886750935504650239), (Int.negSucc 72999959238017023), (Int.ofNat 718674038431416320), (Int.ofNat 1486268008740421632), (Int.ofNat 2227871946211590144), (Int.ofNat 2941671439897460736), (Int.ofNat 3625949678442381312), (Int.ofNat 4279088924850126848), (Int.ofNat 4899571480083300352), (Int.ofNat 5485980158059872256), (Int.ofNat 6036998297229459456), (Int.ofNat 6551409335757438976), (Int.ofNat 7028095979559583744), (Int.ofNat 7466038993419763712), (Int.ofNat 7864315646077566976), (Int.ofNat 8222097841229660160), (Int.ofNat 8538649965818281984), (Int.ofNat 8813326486997041152), (Int.ofNat 9045569328946085888), (Int.ofNat 9208902660311220224), (Int.ofNat 9327837131638308864), (Int.ofNat 9402370201934102528), (Int.ofNat 9432288104535818240), (Int.ofNat 9417449400868798464), (Int.ofNat 9357781546922147840), (Int.ofNat 9253277427746996224), (Int.ofNat 9103991880445591552), (Int.ofNat 8910038224022274048), (Int.ofNat 8671584813125206016), (Int.ofNat 8388851630593802240), (Int.ofNat 8062106932585955328), (Int.ofNat 7691663957995552768), (Int.ofNat 7277877712763486208), (Int.ofNat 6821141838041186304), (Int.ofNat 6321885569672544256), (Int.ofNat 5780570795654774784), (Int.ofNat 5197689216460390400), (Int.ofNat 4573759612330704896), (Int.ofNat 3909325220812423168), (Int.ofNat 3204951226215038976), (Int.ofNat 2461222362733871104), (Int.ofNat 1678740631339401216), (Int.ofNat 858123130516799488), (Int.ofNat 0)], [((Int.ofNat 7988882147362471936), (Int.ofNat 8438519280240164864)), ((Int.ofNat 7982128215055400960), (Int.ofNat 8436213328941940736)), ((Int.ofNat 7970875570256871424), (Int.ofNat 8429296382208114688)), ((Int.ofNat 7955130065799348224), (Int.ofNat 8417771159826726912)), ((Int.ofNat 7934899874451947520), (Int.ofNat 8401642188626198528)), ((Int.ofNat 7910195467646926848), (Int.ofNat 8380915793415634944)), ((Int.ofNat 7881029588569030656), (Int.ofNat 8355600084234141696)), ((Int.ofNat 7847417219607691264), (Int.ofNat 8325704940194365440)), ((Int.ofNat 7809375544172085248), (Int.ofNat 8291241989702156288)), ((Int.ofNat 7766923903422693376), (Int.ofNat 8252224587505336320)), ((Int.ofNat 7720083747936141312), (Int.ofNat 8208667788353470464)), ((Int.ofNat 7668878584705974272), (Int.ofNat 8160588317587406848)), ((Int.ofNat 7613333919680692224), (Int.ofNat 8108004538776027136)), ((Int.ofNat 7553477196157812736), (Int.ofNat 8050936418366652416)), ((Int.ofNat 7489337729621164032), (Int.ofNat 7989405487785312256)), ((Int.ofNat 7420946638853636096), (Int.ofNat 7923434802936545280)), ((Int.ofNat 7348336774298468352), (Int.ofNat 7853048901337612288)), ((Int.ofNat 7271542643501301760), (Int.ofNat 7778273757172334592)), ((Int.ofNat 7190600334387970048), (Int.ofNat 7699136734197448704)), ((Int.ofNat 7105547436478693376), (Int.ofNat 7615666537055125504)), ((Int.ofNat 7016422960575545344), (Int.ofNat 7527893160773550080)), ((Int.ofNat 6923267257191628800), (Int.ofNat 7435847839076319232)), ((Int.ofNat 6826121934208499712), (Int.ofNat 7339562991282552832)), ((Int.ofNat 6725029773862502400), (Int.ofNat 7239072168334589952)), ((Int.ofNat 6620034649630441472), (Int.ofNat 7134409997953269760)), ((Int.ofNat 6511181443299803136), (Int.ofNat 7025612129155678208)), ((Int.ofNat 6398515962324189184), (Int.ofNat 6912715176353464320)), ((Int.ofNat 6282084858034388992), (Int.ofNat 6795756663182721024)), ((Int.ofNat 6161935544772198400), (Int.ofNat 6674774966149316608)), ((Int.ofNat 6038116120299307008), (Int.ofNat 6549809258576216064)), ((Int.ofNat 5910675287632248832), (Int.ofNat 6420899454534025216)), ((Int.ofNat 5779662278622183424), (Int.ofNat 6288086153375514624)), ((Int.ofNat 5645126779346616320), (Int.ofNat 6151410584622465024)), ((Int.ofNat 5507118857581494272), (Int.ofNat 6010914553724928000)), ((Int.ofNat 5365688892387229696), (Int.ofNat 5866640388407689216)), ((Int.ofNat 5220887506177753088), (Int.ofNat 5718630886107250688)), ((Int.ofNat 5072765499020935168), (Int.ofNat 5566929262381891584)), ((Int.ofNat 4921373785556254720), (Int.ofNat 5411579100328361984)), ((Int.ofNat 4766763334563266560), (Int.ofNat 5252624301407862784)), ((Int.ofNat 4608985111046651904), (Int.ofNat 5090109037463207936)), ((Int.ofNat 4448090021139841024), (Int.ofNat 4924077703994277888)), ((Int.ofNat 4284128859609104384), (Int.ofNat 4754574875044085760)), ((Int.ofNat 4117152260192993280), (Int.ofNat 4581645259494129664)), ((Int.ofNat 3947210648559026176), (Int.ofNat 4405333658718699520)), ((Int.ofNat 3774354198078947328), (Int.ofNat 4225684926034345984)), ((Int.ofNat 3598632788154122240), (Int.ofNat 4042743927608967168)), ((Int.ofNat 3420095965325950976), (Int.ofNat 3856555504880844800)), ((Int.ofNat 3238792906886086656), (Int.ofNat 3667164438789619712)), ((Int.ofNat 3054772387070345216), (Int.ofNat 3474615415416553472)), ((Int.ofNat 2868082745752420352), (Int.ofNat 3278952993403174912)), ((Int.ofNat 2678771859519963136), (Int.ofNat 3080221572896653312)), ((Int.ofNat 2486887115116249088), (Int.ofNat 2878465366072229888)), ((Int.ofNat 2292475385230655488), (Int.ofNat 2673728369350148096)), ((Int.ofNat 2095583006319181824), (Int.ofNat 2466054337005092864)), ((Int.ofNat 1896255758757003264), (Int.ofNat 2255486756486905856)), ((Int.ofNat 1694538848769409024), (Int.ofNat 2042068825117032448)), ((Int.ofNat 1490476892510224384), (Int.ofNat 1825843428345249792)), ((Int.ofNat 1284113901918617600), (Int.ofNat 1606853119432458240)), ((Int.ofNat 1075493272354291712), (Int.ofNat 1385140100475650048)), ((Int.ofNat 864657771876843520), (Int.ofNat 1160746204875718656)), ((Int.ofNat 651649532169289728), (Int.ofNat 933712881147445248)), ((Int.ofNat 436510041005096960), (Int.ofNat 704081177920667648)), ((Int.ofNat 219280136023834624), (Int.ofNat 471891730216517632)), ((Int.ofNat 0), (Int.ofNat 237184747065835520))], [(Int.ofNat 725984796940959744), (Int.ofNat 540203481747685376)], [(0, 8, 79), (8, 8, 83), (16, 8, 84), (24, 8, 76), (32, 8, 64), (40, 8, 49), (48, 8, 38), (56, 6, 30)], [29, 26], [([(Int.negSucc 333778939872603069378046059403668357119), (Int.negSucc 320188153904225078385876923476313374719), (Int.negSucc 306063124021115985922942102065045831679), (Int.negSucc 291451073832513243552219447200176930815), (Int.negSucc 276400188506438357402246916332666748927), (Int.negSucc 260959449671823548872382210412422103039), (Int.negSucc 245178466972010609071108768364463390719), (Int.negSucc 229107307538510487254902899734562734079), (Int.negSucc 212796324662577733810174499200249626623), (Int.negSucc 196295986927608122859190568413015572479), (Int.negSucc 179656709047417649001252756651511906303), (Int.negSucc 162928685605324521109342230632120451071), (Int.negSucc 146161728838509719501565937621137358847), (Int.negSucc 129405111544973435675506446079532990463), (Int.negSucc 112707416102201485994494203484688089087), (Int.negSucc 96116390507118143190735368311237771263), (Int.negSucc 79678812242605381240435084992903643135), (Int.negSucc 63440360673119505905369507870567038975), (Int.negSucc 47445498564235359817531796215612571647), (Int.negSucc 31737363213866477585291908638796939263), (Int.negSucc 16357667564376807637934863873306787839), (Int.negSucc 1346611565454929372790367860014710783), (Int.ofNat 13257196059363639543301728915024773120), (Int.ofNat 27416805582176468803027855429506957312), (Int.ofNat 41096983620762415432412715376604872704), (Int.ofNat 54264260200729127283478507867525349376), (Int.ofNat 66886965742376051793015435798817800192), (Int.ofNat 78935258265355254308277281966803386368), (Int.ofNat 90381141163942957175935431275374968832), (Int.ofNat 101198471969179137804000456471998365696), (Int.ofNat 111362962562412185438550215567811280896), (Int.ofNat 120852171338828967477451366657442185216), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 79), ([(Int.negSucc 333778939872732026559974855877882544127), (Int.negSucc 320188153904225078385876923476313374719), (Int.negSucc 306063124021115985922942102065045831679), (Int.negSucc 291958526342630767919775609969572839423), (Int.negSucc 277823988901315585985896903866654392319), (Int.negSucc 263610294258673611891660851664874635263), (Int.negSucc 249328482169205191832320459893630828543), (Int.negSucc 234989682100285240996533143158149611519), (Int.negSucc 212796324662577733810174499200249626623), (Int.negSucc 196295986927608122859190568413015572479), (Int.negSucc 179656709047417649001252756651511906303), (Int.negSucc 162928685605324521109342230632120451071), (Int.negSucc 146161728838509719501565937621137358847), (Int.negSucc 129405111544973435675506446079532990463), (Int.negSucc 112707416102201485994494203484688089087), (Int.negSucc 96116390507118143190735368311237771263), (Int.negSucc 79678812242605381240435084992903643135), (Int.negSucc 63440360673119505905369507870567038975), (Int.negSucc 47445498564235359817531796215612571647), (Int.negSucc 31737363213866477585291908638796939263), (Int.negSucc 16357667564376807637934863873306787839), (Int.negSucc 1346611565454929372790367860014710783), (Int.ofNat 13257196059363639543301728915024773120), (Int.ofNat 27416805582176468803027855429506957312), (Int.ofNat 41096983620762415432412715376604872704), (Int.ofNat 54264260200729127283478507867525349376), (Int.ofNat 66886965742376051793015435798817800192), (Int.ofNat 78935258265355254308277281966803386368), (Int.ofNat 90381141163942957175935431275374968832), (Int.ofNat 101198471969179137804000456471998365696), (Int.ofNat 111362962562412185438550215567811280896), (Int.ofNat 120852171338828967477451366657442185216), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 79), ([(Int.negSucc 293529660798284639395830550765127073791), (Int.negSucc 281365357748885862582721757215817990143), (Int.negSucc 269103123308234655738426718211310354431), (Int.negSucc 256752230195217816157448226313324199935), (Int.negSucc 244322129056206909082624449436954132479), (Int.negSucc 231822416016385081477042762498437021695), (Int.negSucc 219262799583410181787073021299042287615), (Int.negSucc 206653067159640998897265412800805601279), (Int.negSucc 212796324662577733810174499200249626623), (Int.negSucc 196295986927608122859190568413015572479), (Int.negSucc 179656709047417649001252756651511906303), (Int.negSucc 162928685605324521109342230632120451071), (Int.negSucc 146161728838509719501565937621137358847), (Int.negSucc 130491858640750039715047711367428571135), (Int.negSucc 117805014612128793345594890732596887551), (Int.negSucc 105145249366946250412489044494009761791), (Int.negSucc 79678812242605381240435084992903643135), (Int.negSucc 63440360673119505905369507870567038975), (Int.negSucc 47445498564235359817531796215612571647), (Int.negSucc 31737363213866477585291908638796939263), (Int.negSucc 16357667564376807637934863873306787839), (Int.negSucc 1346611565454929372790367860014710783), (Int.ofNat 13257196059363639543301728915024773120), (Int.ofNat 27416805582176468803027855429506957312), (Int.ofNat 41096983620762415432412715376604872704), (Int.ofNat 54264260200729127283478507867525349376), (Int.ofNat 66886965742376051793015435798817800192), (Int.ofNat 78935258265355254308277281966803386368), (Int.ofNat 90381141163942957175935431275374968832), (Int.ofNat 101198471969179137804000456471998365696), (Int.ofNat 111362962562412185438550215567811280896), (Int.ofNat 120852171338828967477451366657442185216), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 83), ([(Int.negSucc 327953503410411615205535730230284517375), (Int.negSucc 314362625436625616748851356697133842431), (Int.negSucc 300662331117085172971927227403962679295), (Int.negSucc 286862980633574961752762908005323767807), (Int.negSucc 272975132961902125196961353657944637439), (Int.negSucc 259009509617788172003278679371665113087), (Int.negSucc 244976957679142091512220095767377870847), (Int.negSucc 230888412370990624527318879060193443839), (Int.negSucc 216754859509078913042600443705718472703), (Int.negSucc 202587298088139266050329380824249532415), (Int.negSucc 188396703300825778603137325517684867071), (Int.negSucc 174193990260236769274296248133260148735), (Int.negSucc 159989978682532734143100428026489339903), (Int.negSucc 145795358776976654219533180162862481407), (Int.negSucc 131620658560677038344181788928592838655), (Int.negSucc 117476212806133222386576915307876581375), (Int.negSucc 79678812242605381240435084992903643135), (Int.negSucc 63440360673119505905369507870567038975), (Int.negSucc 47445498564235359817531796215612571647), (Int.negSucc 31737363213866477585291908638796939263), (Int.negSucc 16357667564376807637934863873306787839), (Int.negSucc 1346611565454929372790367860014710783), (Int.ofNat 13257196059363639543301728915024773120), (Int.ofNat 27416805582176468803027855429506957312), (Int.ofNat 41096983620762415432412715376604872704), (Int.ofNat 54264260200729127283478507867525349376), (Int.ofNat 66886965742376051793015435798817800192), (Int.ofNat 78935258265355254308277281966803386368), (Int.ofNat 90381141163942957175935431275374968832), (Int.ofNat 101198471969179137804000456471998365696), (Int.ofNat 111362962562412185438550215567811280896), (Int.ofNat 120852171338828967477451366657442185216), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 83), ([(Int.negSucc 266003220942869045479604408428580044799), (Int.negSucc 254979654251634863078780672444832153599), (Int.negSucc 243867339917543339384278786717306060799), (Int.negSucc 232674681088283460073757814888490598399), (Int.negSucc 221410242153457255730067392075661311999), (Int.negSucc 210082719338857874506735892365207142399), (Int.negSucc 198700910713820159202097294853170790399), (Int.negSucc 187273685843842265060207759072428031999), (Int.negSucc 175809955328574764015279485641503539199), (Int.negSucc 164318640457150117143537828261317836799), (Int.negSucc 152808643212825397086407623186160025599), (Int.negSucc 141288816848305378159417600731040972799), (Int.negSucc 129767937239799493160754105243874099199), (Int.negSucc 118254675220419555603308874404619878399), (Int.negSucc 106757570069154454235600799587421388799), (Int.negSucc 95285004324211426426865113455447244799), (Int.negSucc 83845180060178424939747638121175449599), (Int.negSucc 72446096757179364901789491498319871999), (Int.negSucc 61095530864018109494462462632447180799), (Int.negSucc 49801017135192906562500884812529663999), (Int.negSucc 38569831808800678754308286560233062399), (Int.negSucc 27408977659630659438685617044796211199), (Int.negSucc 16325170951366757147855785621349990399), (Int.negSucc 5324830288124303101029560206806220799), (Int.ofNat 41096983620762415432412715376604872704), (Int.ofNat 54264260200729127283478507867525349376), (Int.ofNat 66886965742376051793015435798817800192), (Int.ofNat 78935258265355254308277281966803386368), (Int.ofNat 90381141163942957175935431275374968832), (Int.ofNat 101198471969179137804000456471998365696), (Int.ofNat 111362962562412185438550215567811280896), (Int.ofNat 120852171338828967477451366657442185216), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 84), ([(Int.negSucc 310621123209970424196235414712013029375), (Int.negSucc 297748524693027643236167990191883026431), (Int.negSucc 284772292496729884267485541662034231295), (Int.negSucc 271702239266068437091844029006697463807), (Int.negSucc 258548365933770209907379898542393917439), (Int.negSucc 245320827382223395124353224974782169087), (Int.negSucc 232029897420027682668658432278788046847), (Int.negSucc 218685933344315249391035835058319523839), (Int.negSucc 205299340369211414037158508661470920703), (Int.negSucc 191880536191317681801075121986958524415), (Int.negSucc 178439915963099902484489366917529731071), (Int.negSucc 164987817932679550302784060149764980735), (Int.negSucc 151534489992979362252894143576648187903), (Int.negSucc 138090057374478920311496757900799377407), (Int.negSucc 124664491687377266433904941135776710655), (Int.negSucc 111267581510263987677415452174373093375), (Int.negSucc 97908904688144611377022228930024701951), (Int.negSucc 84597802489490920533776609529445744639), (Int.negSucc 71343355741420266515172961049636765695), (Int.negSucc 58154363036284505822382813477527879679), (Int.negSucc 45039321087929425744061962198594879487), (Int.negSucc 32006407277677357390326897339577401343), (Int.negSucc 19063464417964463214276967744665550847), (Int.negSucc 6217987733896203616414887205715050495), (Int.ofNat 41096983620762415432412715376604872704), (Int.ofNat 54264260200729127283478507867525349376), (Int.ofNat 66886965742376051793015435798817800192), (Int.ofNat 78935258265355254308277281966803386368), (Int.ofNat 90381141163942957175935431275374968832), (Int.ofNat 101198471969179137804000456471998365696), (Int.ofNat 111362962562412185438550215567811280896), (Int.ofNat 120852171338828967477451366657442185216), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 84), ([(Int.negSucc 228609959178291651497558390295125557247), (Int.negSucc 219136024530622565797616297776708059135), (Int.negSucc 209585817892941961058959828922985873407), (Int.negSucc 199966561144907304904805228381558800383), (Int.negSucc 190285614741592664678315614064995205119), (Int.negSucc 180550452441460550836356173559521869823), (Int.negSucc 170768635529913286289756288206770274303), (Int.negSucc 160947786737981251863490492365086392319), (Int.negSucc 151095564062493023022074934115635822591), (Int.negSucc 141219634687090814748680251812419207167), (Int.negSucc 131327649203454651466461780875312889855), (Int.negSucc 121427216322983814499791329177819414527), (Int.negSucc 111525878257742055763326166045076488191), (Int.negSucc 101631086943073267964788097333732573183), (Int.negSucc 91750181253349506836938243466946674687), (Int.negSucc 81890365355913462512170364753829429247), (Int.negSucc 72058688323066150114716474361665028095), (Int.negSucc 62262025112253925399908823939646750719), (Int.negSucc 52507059002112670220267146435371204607), (Int.negSucc 42800265553021530676902716120907120639), (Int.negSucc 33147898149764393574804178723902849023), (Int.negSucc 23555975155776960488476103987337101311), (Int.negSucc 14030268699536347638495530041479266303), (Int.negSucc 4576295093287144863897492695451435007), (Int.ofNat 4800693130053196108112957191233732608), (Int.ofNat 14095713590123903692127241936411033600), (Int.ofNat 23304058885732481309329713810722783232), (Int.ofNat 32421299924301342739427322745795379200), (Int.ofNat 41443287821638271108738096347595407360), (Int.ofNat 50366154439131618093642047372644057088), (Int.ofNat 59186311640791889426566579308747292672), (Int.ofNat 67900449352561362791678460701899227136), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 76), ([(Int.negSucc 282195931140479553478413239400813035519), (Int.negSucc 270501314602019930939705110850846064639), (Int.negSucc 258712547986640641929899250412337233919), (Int.negSucc 246838545976194781703324703274471260159), (Int.negSucc 234888394309906966410021470479371468799), (Int.negSucc 222871318588604158840426995293890805759), (Int.negSucc 210796652456290307740174070169164840959), (Int.negSucc 198673805405398217010400144378350796799), (Int.negSucc 186512230460430748738743521949861806079), (Int.negSucc 174321391986085385301289986857180856319), (Int.negSucc 162110733865956175775733392426338877439), (Int.negSucc 149889648286655711374600924843181342719), (Int.negSucc 137667445348075701174343606011512750079), (Int.negSucc 125453323712604813936589977745002332159), (Int.negSucc 113256342480268215703125051307060101119), (Int.negSucc 101085394468853327366653983044686315519), (Int.negSucc 88949181046965486651672330048152535039), (Int.negSucc 76856188655987645182942583301393612799), (Int.negSucc 64814667129148866603249272784599121919), (Int.negSucc 52832609892446066338733512315214233599), (Int.negSucc 40917736118518142327330593541204213759), (Int.negSucc 29077474869859940131049984746198138879), (Int.negSucc 17318951256751506396560706176506920959), (Int.negSucc 5648974610142021739218525019355217919), (Int.ofNat 5925971347987135434425378409461841920), (Int.ofNat 17399736371731291135554970152075264000), (Int.ofNat 28766509649227553788885965611917639680), (Int.ofNat 40020823912520792175121474055569408000), (Int.ofNat 51157557782638607467548893623248486400), (Int.ofNat 62171936432704611359987379599436677120), (Int.ofNat 73059530670831217219074215912962785280), (Int.ofNat 83816254544533151193878419835862384640), (Int.ofNat 129645487860402677439678754925842530304), (Int.ofNat 137724110555950452288296485684187758592), (Int.ofNat 145071018038062662188196954957169033216), (Int.ofNat 151670934626163331398438848473658818560), (Int.ofNat 157510290654438658665099387576090886144), (Int.ofNat 162577178143680090490377445632620101632), (Int.ofNat 166861302412065095526006672642705195008), (Int.ofNat 169874270574464125766680257724871081984), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 76), ([(Int.negSucc 182304751955318679133010439877278302207), (Int.negSucc 174749773544963325563664656893640441855), (Int.negSucc 167133972122915186173761195654216941567), (Int.negSucc 159463106768893876332470882647947608063), (Int.negSucc 151743047069427381093568550874403307519), (Int.negSucc 143979752964701942847122767252820066303), (Int.negSucc 136179254193162415599856874335852560383), (Int.negSucc 128347629492999867829239869042558238719), (Int.negSucc 120490985725076031568782597680038674431), (Int.negSucc 112615437076266727792100162638108950527), (Int.negSucc 104727084502206398163301436141365886975), (Int.negSucc 96831995561147234978878091926425305087), (Int.negSucc 88936184781521940353905553233812652031), (Int.negSucc 81045594700695633747946553609356836863), (Int.negSucc 73166077695690024156304255354769768447), (Int.negSucc 65303378721559451334850168572459614207), (Int.negSucc 57463119052993656351960560831368790015), (Int.negSucc 49650781116989547886213680973605765119), (Int.negSucc 41871694486494612898775350285348896767), (Int.negSucc 34131023089768736314632995901737533439), (Int.negSucc 26433753681396037329473443497460629503), (Int.negSucc 18784685598453807721843823444389527551), (Int.negSucc 11188421818231651185344087431141392383), (Int.negSucc 3649361317655475558348762874713735167), (Int.ofNat 3828307276873249106068849976061984768), (Int.ofNat 11240610771802140744663628445751705600), (Int.ofNat 18583795255403832444967619967552847872), (Int.ofNat 25854328752839405324556045934342963200), (Int.ofNat 33048902741128180497804627754415554560), (Int.ofNat 40164432577533419744317291340494798848), (Int.ofNat 47198056907090982815515865341715546112), (Int.ofNat 54147136115007989315883388428254969856), (Int.ofNat 61009249893679481910290951521953644544), (Int.ofNat 67782193999793207076250212081460051968), (Int.ofNat 74463976271734465785014388325657608192), (Int.ofNat 81052811986163491635317671766997860352), (Int.ofNat 87547118623049397558690101957656313856), (Int.ofNat 93945510116331977967663941188589715456), (Int.ofNat 100246790656557021793353673771742920704), (Int.ofNat 106449948118944778223782611722113646592), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 64), ([(Int.negSucc 243314168691305473057158518474117480447), (Int.negSucc 233230869865134949141093011696214081535), (Int.negSucc 223066393228904055179485202797830340607), (Int.negSucc 212828425174104926321309839715922345983), (Int.negSucc 202524799580827360760510672073255813119), (Int.negSucc 192163470920231939586789413329959911423), (Int.negSucc 181752486820158310317162562554276347903), (Int.negSucc 171299960306261527830888881833975480319), (Int.negSucc 160814041938293594516173141541117755391), (Int.negSucc 150302892053716686263083134723312058367), (Int.negSucc 139774653330834550937116961894622560255), (Int.negSucc 129237423873927432824065234328226889727), (Int.negSucc 118699231010697858335030953802037460991), (Int.negSucc 108168005985523184350998600053931638783), (Int.negSucc 97651559709718845064438124384656293887), (Int.negSucc 87157559723204799265958321151906152447), (Int.negSucc 76693508495134758562470731617451114495), (Int.negSucc 66266723180727422605035497193178398719), (Int.negSucc 55884316927595725177328388326773751807), (Int.negSucc 45553181804642200355420349932387696639), (Int.negSucc 35279973414823373924110603617382170623), (Int.negSucc 25071097223157057451014108449825882111), (Int.negSucc 14932696621851696363977623588678139903), (Int.negSucc 4870642732764179119990167524981342207), (Int.ofNat 5109474067881609970515142693311479808), (Int.ofNat 15002350932650929136173905507621273600), (Int.ofNat 24802977679957789414990131041541292032), (Int.ofNat 34506640337661844284700480261796659200), (Int.ofNat 44108923165032225334899619522790031360), (Int.ofNat 53605709224495176486291673413517836288), (Int.ofNat 62993179590888499227530543942936297472), (Int.ofNat 72267811285945821340111864099856449536), (Int.ofNat 81426374031100285874090017279772196864), (Int.ofNat 90465925919334319399528059758872363008), (Int.ofNat 99383808099784297560951361952601341952), (Int.ofNat 108177638580367722899360290102063398912), (Int.ofNat 116845305240903290440077975635714113536), (Int.ofNat 125384958159720978041164751618111963136), (Int.ofNat 133795001342310802325525203315089997824), (Int.ofNat 142074083950053607075460338327436132352), (Int.ofNat 172068224328576876727274129853958324224), (Int.ofNat 173443116801351185915970905318252085248), (Int.ofNat 173995004693867204802076258282074275840), (Int.ofNat 173721278924936075557408191626109517824), (Int.ofNat 172620601293754731078743342146062909440), (Int.ofNat 170692840552682266290779584761885097984), (Int.ofNat 167939008267709592711655919581797548032), (Int.ofNat 164361194805508462035402492074753261568), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 64), ([(Int.negSucc 128107885640452679300430236515578150911), (Int.negSucc 122798905485908463936659847866675625983), (Int.negSucc 117447184221532086593513179278005501951), (Int.negSucc 112056768826451636923681595604017872895), (Int.negSucc 106631783934345715609224065926331105279), (Int.negSucc 101176417671566565017180777944769888255), (Int.negSucc 95694907212597297472732592085324005375), (Int.negSucc 90191524164670677340427416036788142079), (Int.negSucc 84670559897180568076461283853413122047), (Int.negSucc 79136310927604824586179028808884027391), (Int.negSucc 73593064475658411220959439186940657663), (Int.negSucc 68045084292287760499908784451047391231), (Int.negSucc 62496596863705512116771299175272808447), (Int.negSucc 56951778087078468532710891745859076095), (Int.negSucc 51414740502744610969149659986916278271), (Int.negSucc 45889521164248716355094475490996518911), (Int.negSucc 40380070213358254457077999997470900223), (Int.negSucc 34890240221787451602030920839389511679), (Int.negSucc 29423776348751008066083975411900874751), (Int.negSucc 23984307352818722279391565023711068159), (Int.negSucc 18575337490347751184765841485705773055), (Int.negSucc 13200239317011236916262378456353865727), (Int.negSucc 7862247403942940571473729347047653375), (Int.negSucc 2564452968606558933887063313824612351), (Int.ofNat 2690200587543613368696102095004106752), (Int.ofNat 7898921250477351297682034496267878400), (Int.ofNat 13059071098313212396579496831597150208), (Int.ofNat 18168168167065638714095873372769484800), (Int.ofNat 23223887515233645669389362775552163840), (Int.ofNat 28224061524832944158719506331962703872), (Int.ofNat 33166679485058734854877450160012525568), (Int.ofNat 38049886504766413650777340069999017984), (Int.ofNat 42871981802782999463851227533977583616), (Int.ofNat 47631416429083102303068951663505047552), (Int.ofNat 52326790466168270384293950201620594688), (Int.ofNat 56956849766074403035632678015942524928), (Int.ofNat 61520482271694013040351436940177833984), (Int.ofNat 66016713976642590739100188660029456384), (Int.ofNat 70444704570291012268249515488345849856), (Int.ofNat 74803742819585023703531704090821132288), (Int.ofNat 79093241729926709231544455949296074752), (Int.ofNat 83312733531631209869567197881059770368), (Int.ofNat 87461864532277435441837048925194813440), (Int.ofNat 91540389872989319536951477851666776064), (Int.ofNat 95548168225271381038434195705075597312), (Int.ofNat 99485156461001349135321741316526702592), (Int.ofNat 103351404325031008885298663450178748416), (Int.ofNat 107147049139846424402909203251024887808), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 49), ([(Int.negSucc 194767989656520642721823973998724120575), (Int.negSucc 186696516252229061968909888798517624831), (Int.negSucc 178560061679947069275313917471800426495), (Int.negSucc 170364778738036914897594134644452753407), (Int.negSucc 162116938286451008832014876721744445439), (Int.negSucc 153822907715814648892894654858618994687), (Int.negSucc 145489128986759484908853148770996584447), (Int.negSucc 137122096409523863802309778817773731839), (Int.negSucc 128728334339619062384435078185567125503), (Int.negSucc 120314374959412328000425970480097263615), (Int.negSucc 111886736315477647159976058028107497471), (Int.negSucc 103451900773799604655186596281960103935), (Int.negSucc 95016294045167442469761694297913032703), (Int.negSucc 86586264927644014977445341108274987007), (Int.negSucc 78168065895150076835667508223180537855), (Int.negSucc 69767834655751927174480638346920984575), (Int.negSucc 61391576781761231718286854042106724351), (Int.negSucc 53045149505494612953786613785836912639), (Int.negSucc 44734246755374541321738056271340240895), (Int.negSucc 36464385490861046622939845481914695679), (Int.negSucc 28240893385285964891410977894420185087), (Int.negSucc 20068897881703864567939154931187974143), (Int.negSucc 11953316639273462805025285993238888447), (Int.negSucc 3898849370334756533705514200592285695), (Int.ofNat 4090028943879529732890860342420176896), (Int.ofNat 12009073483020975409530810121007923200), (Int.ofNat 19854273699736067259764806672327901184), (Int.ofNat 27621856156242655500466836010853990400), (Int.ofNat 35308286142870433997551662788845240320), (Int.ofNat 42910268135733166699431018712484806656), (Int.ofNat 50424745163753128262800368671039422464), (Int.ofNat 57848897155258226825347908036389240832), (Int.ofNat 65180138338668117272493639860609875968), (Int.ofNat 72416113777898924673077889353222455296), (Int.ofNat 79554695117498560122551280743139508224), (Int.ofNat 86593975621777190539176160674126495744), (Int.ofNat 93532264581953496868903140484114808832), (Int.ofNat 100368081173763811309137428133584044032), (Int.ofNat 107100147836415500027912171743491391488), (Int.ofNat 113727383251366290857130074489197953024), (Int.ofNat 120248894985201927217134817779589840896), (Int.ofNat 126663971867328290118648122556089892864), (Int.ofNat 132972076163776326150668927376681861120), (Int.ofNat 139172835604948402122821927308646940672), (Int.ofNat 145266035322986786834384620018546507776), (Int.ofNat 151251609748331649114410496794050953216), (Int.ofNat 157129634510244446993405644584536506368), (Int.ofNat 162900318386072582867016025147371945984), (Int.ofNat 159962505761187143699985991106985721856), (Int.ofNat 154746999101884930172126190938976419840), (Int.ofNat 148719623280292663012207938605886210048), (Int.ofNat 141886156534119816574587444651347673088), (Int.ofNat 134253147567102665550382960648680112128), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 49), ([(Int.negSucc 67026140692696953735581463086993768447), (Int.negSucc 64248478341981731944587377483538497535), (Int.negSucc 61448453810931938369802682315579588607), (Int.negSucc 58628184482026127409547262649627049983), (Int.negSucc 55789828366661221441574072776518533119), (Int.negSucc 52935576695648039089026181255265255423), (Int.negSucc 50067646361815813909603735720536571903), (Int.negSucc 47188272273233911448931617374281400319), (Int.negSucc 44299699677549027699152254739144507391), (Int.negSucc 41404176515889217615161975175399866367), (Int.negSucc 38503945864786102340909272663123296255), (Int.negSucc 35601238521894217235270973668854857727), (Int.negSucc 32698265787931764761251189208217812991), (Int.negSucc 29797212495390679779359024396353142783), (Int.negSucc 26900230328423111620202743550221221887), (Int.negSucc 24009431476435070788449172087214440447), (Int.negSucc 21126882656526280635886232023645290495), (Int.negSucc 18254599537072309912706936937874718719), (Int.negSucc 15394541588149384631735767684830199807), (Int.negSucc 12548607378930067400223991108615536639), (Int.negSucc 9718630338937012925214173129682714623), (Int.negSucc 6906374991797411555477381860516954111), (Int.negSucc 4113533667525205448696571140090363903), (Int.negSucc 1341723693387936652468535905860190207), (Int.ofNat 1407514940792500966660134167335927808), (Int.ofNat 4132721451206662077692249902782873600), (Int.ofNat 6832515675171523874857653118835884032), (Int.ofNat 9505599047290752288429094175191859200), (Int.ofNat 12150755156448292839868570302530191360), (Int.ofNat 14766849903308599987351555612017164288), (Int.ofNat 17352831282488702604935475764471529472), (Int.ofNat 19907728813567303238638780278988865536), (Int.ofNat 22430652646574450285579142348998180864), (Int.ofNat 24920792369709115919497798528436011008), (Int.ofNat 27377415545098796774535732412339453952), (Int.ofNat 29799866001599374559181325887615270912), (Int.ofNat 32187561910108197880820833565630529536), (Int.ofNat 34539993669763170278514998365845979136), (Int.ofNat 36856721629420479261557726905393741824), (Int.ofNat 39137373671419128425702748613196644352), (Int.ofNat 41381642679750535901718520472490999808), (Int.ofNat 43589283916968974645254904627878428672), (Int.ofNat 45760112330937650628378835222800629760), (Int.ofNat 47893999811311169933115971039035129856), (Int.ofNat 49990872414915974995894242065722114048), (Int.ofNat 52050707577086536574606715630720647168), (Int.ofNat 54073531324366168641411856582588760064), (Int.ofNat 56059415503981333404389256011481874432), (Int.ofNat 58008475041290716306811938007840456704), (Int.ofNat 59920865238400425952830053614897594368), (Int.ofNat 61796779122133056513990326278749683712), (Int.ofNat 63636444852267596022490401200981147648), (Int.ofNat 65440123195394953676972891958786654208), (Int.ofNat 67208105072406265849566314440006041600), (Int.ofNat 68940709184162723879964221595151499264), (Int.ofNat 70638279719611370299471895414626582528), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 38), ([(Int.negSucc 137435657999726985019306476792283398143), (Int.negSucc 131740121169971699660969270311500382207), (Int.negSucc 125998731171037522642841967823499034623), (Int.negSucc 120215829650096285294830017119730532351), (Int.negSucc 114395841563041938596712468834534031359), (Int.negSucc 108543259981461206709397953886575132671), (Int.negSucc 102662630596356910384357027033605210111), (Int.negSucc 96758536038593780587777020050496552959), (Int.negSucc 90835580140117188809881675370778853375), (Int.negSucc 84898372255798025649278957206481403903), (Int.negSucc 78951511765756959262200437161085370367), (Int.negSucc 72999572872541634172406566078312873983), (Int.negSucc 67047089800651634883250100655594930175), (Int.negSucc 61098542502058610092859319011090890751), (Int.negSucc 55158342958777368671666037916868542463), (Int.negSucc 49230822169696329920972810070884614143), (Int.negSucc 43320217893719173562496635410829017087), (Int.negSucc 37430663215440097574689195715366748159), (Int.negSucc 31566175986050797376435028300843188223), (Int.negSucc 25730649180751582683819898096760913919), (Int.negSucc 19927842207293489804745077159752630271), (Int.negSucc 14161373183372878867164998888939585535), (Int.negSucc 8434712195236923129319415428637786111), (Int.negSucc 2751175537616579118642804753562599423), (Int.ofNat 2886079073523940908489466709461172224), (Int.ofNat 8474056332443151201859214215269580800), (Int.ofNat 14009926245283019957600206008191287296), (Int.ofNat 19491026131664572367589992067340697600), (Int.ofNat 24914861766791253123634570601777070080), (Int.ofNat 30279107704399754728676179617633009664), (Int.ofNat 35581606830108528955191473996212207616), (Int.ofNat 40820369194714198790947348522056286208), (Int.ofNat 45993570180017395626033076173895892992), (Int.ofNat 51099548054073330062349051311972941824), (Int.ofNat 56136800968798387339519046560100909056), (Int.ofNat 61103983459393008185426695909263015936), (Int.ofNat 65999902497812613605246633870211678208), (Int.ofNat 70823513158464358203660791755212587008), (Int.ofNat 75573913946146284367158097508535631872), (Int.ofNat 80250341841608531980722164282221920256), (Int.ofNat 84852167110089626138495354370705588224), (Int.ofNat 89378887922727826428634718428742025216), (Int.ofNat 93830124834101962811658759673510625280), (Int.ofNat 98205615156707819431246296373597831168), (Int.ofNat 102505207271660473989572991490608594944), (Int.ofNat 106728854910599216692009498018582626304), (Int.ofNat 110876611440390599112205520207024750592), (Int.ofNat 114948624182225163328584090853358698496), (Int.ofNat 118945128788075834428747124209470144512), (Int.ofNat 122866443701566565612189431377275387904), (Int.ofNat 126712964720040015413636693495000334336), (Int.ofNat 130485159680209296410094719783082655744), (Int.ofNat 134183563278353137599788160993852391424), (Int.ofNat 125827857776818531597348110208560267264), (Int.ofNat 116618205167026938427326429055676317696), (Int.ofNat 106632710067403224250361106458103250944), (Int.ofNat 95880442750724749433471343008310886400), (Int.ofNat 84370973023333526780324866593375911936), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 38), ([(Int.negSucc 17265808596497916519265626484553809919), (Int.negSucc 16550287965330605891325558896659005439), (Int.negSucc 15829006878295378120495987595484856319), (Int.negSucc 15102510769162139668420086950380175359), (Int.negSucc 14371355537634248849274627261517004799), (Int.negSucc 13636105640674009410000370187328552959), (Int.negSucc 12897332145731716394665123680259932159), (Int.negSucc 12155610760949859329340653418892492799), (Int.negSucc 11411519857926727390962443540422983679), (Int.negSucc 10665638502096374750065280923960606719), (Int.negSucc 9918544505781904277287637275105034239), (Int.negSucc 9170812518290626018591354595175301119), (Int.negSucc 8423012166555482901337998100193607679), (Int.negSucc 7675706259343790199251890314003087359), (Int.negSucc 6929449066472475863571784399344107519), (Int.negSucc 6184784683985662893581784449988689919), (Int.negSucc 5442245494346344876243164579328163839), (Int.negSucc 4702350729961563500237601760922828799), (Int.negSucc 3965605146661462657098499815186104319), (Int.negSucc 3232497812317202786261253651798425599), (Int.negSucc 2503501014947848871034606834375720959), (Int.negSucc 1779069292542552751702958582246932479), (Int.negSucc 1059638586150595483511230394699612159), (Int.negSucc 345625516253936586020515035291320319), (Int.ofNat 362573218646949609805751968407224320), (Int.ofNat 1064581323372390104065617998905344000), (Int.ofNat 1760043270594228626806106681015009280), (Int.ofNat 2448624552292886147831176959623168000), (Int.ofNat 3130011823237869075331660607022694400), (Int.ofNat 3803912941559534028262245368615403520), (Int.ofNat 4470056912637018939960167226020986880), (Int.ofNat 5128193742527250250500275256625725440), (Int.ofNat 5778094207540753953974923746145730560), (Int.ofNat 6419549547111931586951387501895352320), (Int.ofNat 7052371086613469463759923236128686080), (Int.ofNat 7676389797584772867606073194294804480), (Int.ofNat 8291455801936212424230997471988285440), (Int.ofNat 8897437827437959055742981081860669440), (Int.ofNat 9494222620776904658067670199917608960), (Int.ofNat 10081714325138920583922837950121902080), (Int.ofNat 10659833828014077215236324652818104320), (Int.ofNat 11228518085493674921966484228805754880), (Int.ofNat 11787719428493066454455772407817830400), (Int.ofNat 12337404856026667040195434900608778240), (Int.ofNat 12877555320471139451532358105086033920), (Int.ofNat 13408165009210807990784903625803038720), (Int.ofNat 13929240626634596791076088495797698560), (Int.ofNat 14440800680453787831192472989760225280), (Int.ofNat 14942874775226027422648635335282524160), (Int.ofNat 15435502916483649554224908444861726720), (Int.ofNat 15918734827575461988282452882730516480), (Int.ofNat 16392629282034189634594431685277777920), (Int.ofNat 16857253452846378771586224369245880320), (Int.ofNat 17312682280689967469824086128984064000), (Int.ofNat 17758997862311269936810071230576066560), (Int.ofNat 18196288860139888269699925922671493120), (Int.ofNat 18624649934093596637678428807873167360), (Int.ofNat 19044181196071190674591751753003171840), (Int.ofNat 19454987687719175941365750842156646400), (Int.ofNat 19857178881648057616068860223716065280), (Int.ofNat 20250868206230053030013593489705533440), (Int.ofNat 20636172593831758585014425211507834880), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 30), ([(Int.negSucc 72219789236450897912105248321683062783), (Int.negSucc 69226894412647692976574300681234546687), (Int.negSucc 66209904632250839977507510350526808063), (Int.negSucc 63171101347164831667667086668277481471), (Int.negSucc 60112809786421877182710471690509352959), (Int.negSucc 57037390972537822806922958025095380991), (Int.negSucc 53947233578517445786241601771071864831), (Int.negSucc 50844745688550949383240656374789570559), (Int.negSucc 47732346527587767239315767698376359935), (Int.negSucc 44612458222768240099578098555912454143), (Int.negSucc 41487497659693727955969550972719464447), (Int.negSucc 38359868493636259123634549259736449023), (Int.negSucc 35231953372174174555199451151504244735), (Int.negSucc 32106106423718476105361754886212943871), (Int.negSucc 28984646059777952429013053986050146303), (Int.negSucc 25869848136789406603870792126021238783), (Int.negSucc 22763939515374841477916388112484794367), (Int.negSucc 19669092051824201783984423159212277759), (Int.negSucc 16587417049495515921396906075214577663), (Int.negSucc 13520960191820296666948991425047429119), (Int.negSucc 10471696975109947145486244992193134591), (Int.negSucc 7441528650475473212250205159157661695), (Int.negSucc 4432278681354606997852341211163000831), (Int.negSucc 1445689716707606755035466120103460863), (Int.ofNat 1516578924590622151388597828047601664), (Int.ofNat 4452953267106795428647503836007628800), (Int.ofNat 7361946203616033246632850965246509056), (Int.ofNat 10242158546901769320600317023852953600), (Int.ofNat 13092279629909054113297483692905594880), (Int.ofNat 15911087475448990305553268498711445504), (Int.ofNat 18697448561491984677928425215099928576), (Int.ofNat 21450317208087500546026574279960690688), (Int.ofNat 24168734613540888510200721283599040512), (Int.ofNat 26851827569744683429275351183223947264), (Int.ofNat 29498806884478740796496228971148476416), (Int.ofNat 32108965541924433488827260697728516096), (Int.ofNat 34681676628839691232852200236607602688), (Int.ofNat 37216391056966187227650922569938239488), (Int.ofNat 39712635107951416623885955404442632192), (Int.ofNat 42170007829886607959651608535934959616), (Int.ofNat 44588178309292606685959090506420977664), (Int.ofNat 46966882844775210341934246807969202176), (Int.ofNat 49305922045079322007738273157433262080), (Int.ofNat 51605157872984720740881548676062773248), (Int.ofNat 53864510655689800892532985571347267584), (Int.ofNat 56083956080062822051542162321696620544), (Int.ofNat 58263522189363522328278838221169754112), (Int.ofNat 60403286398037947690394447141463392256), (Int.ofNat 62503372536655729764839909174890463232), (Int.ofNat 64563947941203324391041113305481478144), (Int.ofNat 66585220595555390964136359268498538496), (Int.ofNat 68567436338887219286814809478748176384), (Int.ofNat 70510876143787127010707361354548772864), (Int.ofNat 72415853473707212288757055527636172800), (Int.ofNat 74282711724653672771293624472501747712), (Int.ofNat 76111821755711576382741498305313767424), (Int.ofNat 77903579512386317924300008935886159872), (Int.ofNat 79658403744844776234003749499429715968), (Int.ofNat 72114321849224851346968894955730239488), (Int.ofNat 59120915038710430775754051716923785216), (Int.ofNat 45401539033842457168871123011778904064), (Int.ofNat 30967298792455530560428725145285165056), (Int.ofNat 15829577772373859036178608615858372608), (Int.ofNat 0)], 30), ([(Int.negSucc 729646336821682400444202226142341496831), (Int.negSucc 699408714034791261636264512425950183423), (Int.negSucc 668927656629766962425927752830809014271), (Int.negSucc 638226214424981276754793530225911136255), (Int.negSucc 607327879525071454287986522339755950079), (Int.negSucc 576256505661100050716274620295561609215), (Int.negSucc 545036225920773736967551999640166465535), (Int.negSucc 513691369505641237540013295302218874879), (Int.negSucc 482246378173854498856841186725989449727), (Int.negSucc 450725723004794267835092854478955610111), (Int.negSucc 419153822121861260861470769631308283903), (Int.negSucc 387554959980642512444456840745401188351), (Int.negSucc 355953208793143261653370225203638960127), (Int.negSucc 324372352638348723806700337067464851455), (Int.negSucc 292835814742531332750656048815556001791), (Int.negSucc 261366588392293028420663309773498744831), (Int.negSucc 229987171862866061824993686178773336063), (Int.negSucc 198719507713247288607571820952399380479), (Int.negSucc 167584926727940400068457755304444035071), (Int.negSucc 136604096724421478595516420830537973759), (Int.negSucc 105796976410161973341153272921919062015), (Int.negSucc 75182774383292539129804966381337182207), (Int.negSucc 44779913342518560678310227814473793535), (Int.negSucc 14605999506906332148803614934325788671), (Int.ofNat 15322202799644919399784217255264387072), (Int.ofNat 44988791489614789529452503464568422400), (Int.ofNat 74378742116787545290402508962673983488), (Int.ofNat 103477918502729422446741809311567052800), (Int.ofNat 132273078800218937896276876822042378240), (Int.ofNat 160751877207793844080764761288990523392), (Int.ofNat 188902861598476983734767173422125416448), (Int.ofNat 216715467325743303321250279388216295424), (Int.ofNat 244180007485883504012783458454576562176), (Int.ofNat 271287659938821699803969810809195855872), (Int.ofNat 298030451368399471672889737959616544768), (Int.ofNat 324401238697801027809329565809831313408), (Int.ofNat 350393688137418038709720391992605671424), (Int.ofNat 376002252174020186940489536044556877824), (Int.ofNat 401222144766769569996538661389851426816), (Int.ofNat 426049315044089715585126384421063098368), (Int.ofNat 450480419742168546976161834145071235072), (Int.ofNat 474512794650014466825980541222411829248), (Int.ofNat 498144425290703436762040697393868963840), (Int.ofNat 521373917055456559603481333401653346304), (Int.ofNat 544200464999141060837128991725670367232), (Int.ofNat 566623823482885675241759935369746317312), (Int.ofNat 588644275831551313983786919946644094976), (Int.ofNat 610262604173797887507539556310699737088), (Int.ofNat 631480059586684378089748220815643508736), (Int.ofNat 652298332688403206615335625085903962112), (Int.ofNat 672719524768280576403063425094131908608), (Int.ofNat 692746119572885037852430375935260229632), (Int.ofNat 712380955806427455758234905217358364672), (Int.ofNat 731627200432727152062421414449669734400), (Int.ofNat 750488322828261825614625519423797067776), (Int.ofNat 768968069832724000414619989896752791552), (Int.ofNat 787070441737317053613436247510096019456), (Int.ofNat 804799669231835803941012886618441252864), (Int.ofNat 822160191335290461346078823525321277440), (Int.ofNat 839156634317501578083983355775799001088), (Int.ofNat 855793791617236731429257342742874292224), (Int.ofNat 872076604750699237816478606133190197248), (Int.negSucc 26784111501147762748848974309892292607), (Int.negSucc 26784111501147762748848974309892292607)], 29), ([(Int.negSucc 729646336821682400444202226142341496831), (Int.negSucc 699408714034791261636264512425950183423), (Int.negSucc 668927656629766962425927752830809014271), (Int.negSucc 638226214424981276754793530225911136255), (Int.negSucc 607327879525071454287986522339755950079), (Int.negSucc 576256505661100050716274620295561609215), (Int.negSucc 545036225920773736967551999640166465535), (Int.negSucc 513691369505641237540013295302218874879), (Int.negSucc 482246378173854498856841186725989449727), (Int.negSucc 450725723004794267835092854478955610111), (Int.negSucc 419153822121861260861470769631308283903), (Int.negSucc 387554959980642512444456840745401188351), (Int.negSucc 355953208793143261653370225203638960127), (Int.negSucc 324372352638348723806700337067464851455), (Int.negSucc 292835814742531332750656048815556001791), (Int.negSucc 261366588392293028420663309773498744831), (Int.negSucc 229987171862866061824993686178773336063), (Int.negSucc 198719507713247288607571820952399380479), (Int.negSucc 167584926727940400068457755304444035071), (Int.negSucc 136604096724421478595516420830537973759), (Int.negSucc 105796976410161973341153272921919062015), (Int.negSucc 75182774383292539129804966381337182207), (Int.negSucc 44779913342518560678310227814473793535), (Int.negSucc 14605999506906332148803614934325788671), (Int.ofNat 15322202799644919399784217255264387072), (Int.ofNat 44988791489614789529452503464568422400), (Int.ofNat 74378742116787545290402508962673983488), (Int.ofNat 103477918502729422446741809311567052800), (Int.ofNat 132273078800218937896276876822042378240), (Int.ofNat 160751877207793844080764761288990523392), (Int.ofNat 188902861598476983734767173422125416448), (Int.ofNat 216715467325743303321250279388216295424), (Int.ofNat 244180007485883504012783458454576562176), (Int.ofNat 271287659938821699803969810809195855872), (Int.ofNat 298030451368399471672889737959616544768), (Int.ofNat 324401238697801027809329565809831313408), (Int.ofNat 350393688137418038709720391992605671424), (Int.ofNat 376002252174020186940489536044556877824), (Int.ofNat 401222144766769569996538661389851426816), (Int.ofNat 426049315044089715585126384421063098368), (Int.ofNat 450480419742168546976161834145071235072), (Int.ofNat 474512794650014466825980541222411829248), (Int.ofNat 498144425290703436762040697393868963840), (Int.ofNat 521373917055456559603481333401653346304), (Int.ofNat 544200464999141060837128991725670367232), (Int.ofNat 566623823482885675241759935369746317312), (Int.ofNat 588644275831551313983786919946644094976), (Int.ofNat 610262604173797887507539556310699737088), (Int.ofNat 631480059586684378089748220815643508736), (Int.ofNat 652298332688403206615335625085903962112), (Int.ofNat 672719524768280576403063425094131908608), (Int.ofNat 692746119572885037852430375935260229632), (Int.ofNat 712380955806427455758234905217358364672), (Int.ofNat 731627200432727152062421414449669734400), (Int.ofNat 750488322828261825614625519423797067776), (Int.ofNat 768968069832724000414619989896752791552), (Int.ofNat 787070441737317053613436247510096019456), (Int.ofNat 804799669231835803941012886618441252864), (Int.ofNat 822160191335290461346078823525321277440), (Int.ofNat 839156634317501578083983355775799001088), (Int.ofNat 855793791617236731429257342742874292224), (Int.ofNat 872076604750699237816478606133190197248), (Int.ofNat 888010145212225808468369620824387223552), (Int.negSucc 19929990751052762289279346221600735231)], 26)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0 : bcellPreP profIvB 64 2 hd0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1 : bcellPreP profIvB 64 2 hd1 = true := by decide +kernel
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
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c70 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 70) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 70 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c80 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 80) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 4 80 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 84)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 10376293541461622784 15564440312192434176 [hd0, hd1] = true := by decide +kernel

theorem lf_prec : ∀ cl ∈ [hd0, hd1], bcellPreP profIvB 64 2 cl = true := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact lf_pre0
  · exact lf_pre1

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0, hd1], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 84 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 70) ∨ (70 ≤ g ∧ g < 80) ∨ (80 ≤ g ∧ g < 84) by omega) with h | h | h | h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 50 lf_c50 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 60 lf_c60 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 70 lf_c70 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 4 80 lf_c80 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [32 / 27, 16 / 9] (b = 1/a ∈ [9/16, 27/32]), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (32 / 27 : ℝ) ≤ a → a ≤ 16 / 9 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h1
  have hp0 : vz 10376293541461622784 ≤ 1 / (16 / 9 : ℝ) := by norm_num [vz, D]
  have hp : vz 10376293541461622784 ≤ 1 / a := le_trans hp0 (one_div_le_one_div_of_le ha h2)
  have hq0 : 1 / (32 / 27 : ℝ) ≤ vz 15564440312192434176 := by norm_num [vz, D]
  have hq : 1 / a ≤ vz 15564440312192434176 := le_trans (one_div_le_one_div_of_le (by norm_num) h1) hq0
  exact hatleaf_sound [hd0, hd1] lf_prec lf_cen 10376293541461622784 15564440312192434176 lf_cover m hm a ha hp hq z hz hzg ξ (by linarith)

end WDG234HQ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1.H3 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H4_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H4.R1.H2 — the Huber lemma on a ∈ [64 / 63, 32 / 27], HAT form b = 1/a ∈ [27/32, 63/64], every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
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

/-! ## Leaf data and kernel checks: HAT form, b = 1/a ∈ [27/32, 63/64] (1 subcells, centres 0..106 shared by all subcells) -/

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

-- subcell b ∈ [27/32, 63/64]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 15564440312192434176), (Int.ofNat 18158513697557839872)⟩, [(Int.negSucc 19917084169624092671), (Int.negSucc 19096225132574670847), (Int.negSucc 18265844506727284735), (Int.negSucc 17426835227392606207), (Int.negSucc 16580114827779768319), (Int.negSucc 15726620916379025407), (Int.negSucc 14867306529891024895), (Int.negSucc 14003135414165045247), (Int.negSucc 13135077285038129151), (Int.negSucc 12264103120413392895), (Int.negSucc 11391180533523283967), (Int.negSucc 10517269274135887871), (Int.negSucc 9643316901643812863), (Int.negSucc 8770254669428555775), (Int.negSucc 7898993655732502527), (Int.negSucc 7030421170918785023), (Int.negSucc 6165397465731170303), (Int.negSucc 5304752760149770239), (Int.negSucc 4449284606264344575), (Int.negSucc 3599755594090676223), (Int.negSucc 2756891403417026559), (Int.negSucc 1921379200573374463), (Int.negSucc 1093866374301745151), (Int.negSucc 274959600946511871), (Int.ofNat 534775773953785856), (Int.ofNat 1334816053980561408), (Int.ofNat 2124679228292071424), (Int.ofNat 2903924746791944192), (Int.ofNat 3672153055551291392), (Int.ofNat 4429004915334971392), (Int.ofNat 5174160526317453312), (Int.ofNat 5907338481989844992), (Int.ofNat 6628294575561637888), (Int.ofNat 7336820480885653504), (Int.ofNat 8032742329632686080), (Int.ofNat 8715919205083381760), (Int.ofNat 9386241571780820992), (Int.ofNat 10043629659012202496), (Int.ofNat 10688031814645186560), (Int.ofNat 11319422844334505984), (Int.ofNat 11937802349503840256), (Int.ofNat 12543193076501315584), (Int.ofNat 13135639287280173056), (Int.ofNat 13715205160882405376), (Int.ofNat 14281973233828757504), (Int.ofNat 14836042885823987712), (Int.ofNat 15377528876481642496), (Int.ofNat 15906559937178763264), (Int.ofNat 16423277421882507264), (Int.ofNat 16927834018961948672), (Int.ofNat 17420392526182875136), (Int.ofNat 17901124689372119040), (Int.ofNat 18370210105607061504), (Int.ofNat 18827835190259220480), (Int.ofNat 19274192207606710272), (Int.ofNat 19709478363623063552), (Int.ofNat 20133894959717679104), (Int.ofNat 20547646605599178752), (Int.ofNat 20950940489483288576), (Int.ofNat 21343985703279656960), (Int.ofNat 21726992620744343552), (Int.ofNat 22100172326198837248), (Int.ofNat 22463736091231911936), (Int.ofNat 22817894897337499648)], [(Int.negSucc 17543773896707145727), (Int.negSucc 16833781846012592127), (Int.negSucc 16092525821998137343), (Int.negSucc 15322806302170677247), (Int.negSucc 14527502589488005119), (Int.negSucc 13709558856919547903), (Int.negSucc 12871969813060124671), (Int.negSucc 12017766141721051135), (Int.negSucc 11149999869295329279), (Int.negSucc 10271729811630063615), (Int.negSucc 9386007247223521279), (Int.negSucc 8495861956836589567), (Int.negSucc 7604288759625940991), (Int.negSucc 6714234664749367295), (Int.negSucc 5828586744810831871), (Int.negSucc 4950160822513958911), (Int.negSucc 4081691047531380735), (Int.negSucc 3225820424944222207), (Int.negSucc 2385092340617314303), (Int.negSucc 1561943113910452223), (Int.negSucc 758695593110405119), (Int.ofNat 22446205241917440), (Int.ofNat 779401424940302336), (Int.ofNat 1510215690022289408), (Int.ofNat 2213063450458849280), (Int.ofNat 2886249396641464320), (Int.ofNat 3528208993786789888), (Int.ofNat 4137508193301430272), (Int.ofNat 4712842382863761408), (Int.ofNat 5253034640905601024), (Int.ofNat 5757033362451595264), (Int.ofNat 6223909325002244096), (Int.ofNat 6652852262475399168), (Int.ofNat 7043167014482870272), (Int.ofNat 7394269316121624576), (Int.ofNat 7705681291160584192), (Int.ofNat 7977026707947257856), (Int.ofNat 8208026054405652480), (Int.ofNat 8384765668100145152), (Int.ofNat 8510497896842395648), (Int.ofNat 8594997386890182656), (Int.ofNat 8638348131563470848), (Int.ofNat 8640704882879234048), (Int.ofNat 8602288018428002304), (Int.ofNat 8523378512889905152), (Int.ofNat 8404313037275660288), (Int.ofNat 8245479205219860480), (Int.ofNat 8047310982617235456), (Int.ofNat 7810284273151246336), (Int.ofNat 7534912689982668800), (Int.ofNat 7221743520913031168), (Int.ofNat 6871353891653419008), (Int.ofNat 6484347130554089472), (Int.ofNat 6061349335214325760), (Int.ofNat 5603006140704096256), (Int.ofNat 5109979687015153664), (Int.ofNat 4582945782302244864), (Int.ofNat 4022591257887899648), (Int.ofNat 3429611509360099328), (Int.ofNat 2804708218025017344), (Int.ofNat 2148587246222049280), (Int.ofNat 1461956699354038272), (Int.ofNat 745525147636596736), (Int.ofNat 0)], [((Int.ofNat 7673629950544445440), (Int.ofNat 8124319413525544960)), ((Int.ofNat 7666876547776643072), (Int.ofNat 8122007045109972992)), ((Int.ofNat 7655626194796150784), (Int.ofNat 8115071259525513216)), ((Int.ofNat 7639886849254621184), (Int.ofNat 8103516011732402176)), ((Int.ofNat 7619669612585549824), (Int.ofNat 8087347880513241088)), ((Int.ofNat 7594988690930139136), (Int.ofNat 8066576049212751872)), ((Int.ofNat 7565861345610956800), (Int.ofNat 8041212279095558144)), ((Int.ofNat 7532307833455378432), (Int.ofNat 8011270875288436736)), ((Int.ofNat 7494351337304358912), (Int.ofNat 7976768645692915712)), ((Int.ofNat 7452017887411175424), (Int.ofNat 7937724853086322688)), ((Int.ofNat 7405336274267013120), (Int.ofNat 7894161160730050560)), ((Int.ofNat 7354337953641922560), (Int.ofNat 7846101571854139392)), ((Int.ofNat 7299056944243802112), (Int.ofNat 7793572363387273216)), ((Int.ofNat 7239529719186587648), (Int.ofNat 7736602014401953792)), ((Int.ofNat 7175795091586416640), (Int.ofNat 7675221129576841216)), ((Int.ofNat 7107894095426617344), (Int.ofNat 7609462358431236096)), ((Int.ofNat 7035869862295502848), (Int.ofNat 7539360310482698240)), ((Int.ofNat 6959767494835830784), (Int.ofNat 7464951467015667712)), ((Int.ofNat 6879633937761566720), (Int.ofNat 7386274089914073088)), ((Int.ofNat 6795517847045931008), (Int.ofNat 7303368128128352256)), ((Int.ofNat 6707469458337693696), (Int.ofNat 7216275121994989568)), ((Int.ofNat 6615540454874152960), (Int.ofNat 7125038106331316224)), ((Int.ofNat 6519783836031647744), (Int.ofNat 7029701512406237184)), ((Int.ofNat 6420253786849148928), (Int.ofNat 6930311069441196032)), ((Int.ofNat 6317005549263126528), (Int.ofNat 6826913705993699328)), ((Int.ofNat 6210095295506677760), (Int.ofNat 6719557451726716928)), ((Int.ofNat 6099580004310450176), (Int.ofNat 6608291339849170944)), ((Int.ofNat 5985517340173795328), (Int.ofNat 6493165310747607040)), ((Int.ofNat 5867965536310132736), (Int.ofNat 6374230116976820224)), ((Int.ofNat 5746983281484627968), (Int.ofNat 6251537230163083264)), ((Int.ofNat 5622629610962288640), (Int.ofNat 6125138749752868864)), ((Int.ofNat 5494963802103349248), (Int.ofNat 5995087314278154240)), ((Int.ofNat 5364045274471727104), (Int.ofNat 5861436015054422016)), ((Int.ofNat 5229933494842425344), (Int.ofNat 5724238312680456192)), ((Int.ofNat 5092687887091105792), (Int.ofNat 5583547956423819264)), ((Int.ofNat 4952367747200712704), (Int.ofNat 5439418906676559872)), ((Int.ofNat 4809032163150266368), (Int.ofNat 5291905260548259840)), ((Int.ofNat 4662739939971039232), (Int.ofNat 5141061180898410496)), ((Int.ofNat 4513549529785565184), (Int.ofNat 4986940828439019520)), ((Int.ofNat 4361518966812704768), (Int.ofNat 4829598297494650880)), ((Int.ofNat 4206705807154216960), (Int.ofNat 4669087554983690240)), ((Int.ofNat 4049167073497055232), (Int.ofNat 4505462382872494080)), ((Int.ofNat 3888959204395843584), (Int.ofNat 4338776324085645312)), ((Int.ofNat 3726138007984537600), (Int.ofNat 4169082631721320448)), ((Int.ofNat 3560758620184379392), (Int.ofNat 3996434221588545536)), ((Int.ofNat 3392875467005493248), (Int.ofNat 3820883628032786432)), ((Int.ofNat 3222542230891790336), (Int.ofNat 3642482963033096192)), ((Int.ofNat 3049811820857524224), (Int.ofNat 3461283878252052480)), ((Int.ofNat 2874736346365165568), (Int.ofNat 3277337530273366016)), ((Int.ofNat 2697367094625828864), (Int.ofNat 3090694548708392960)), ((Int.ofNat 2517754511120924672), (Int.ofNat 2901405007154774016)), ((Int.ofNat 2335948183328260096), (Int.ofNat 2709518396839428096)), ((Int.ofNat 2151996827283488768), (Int.ofNat 2515083602945900544)), ((Int.ofNat 1965948276809138176), (Int.ofNat 2318148883458293760)), ((Int.ofNat 1777849475461545984), (Int.ofNat 2118761850270121984)), ((Int.ofNat 1587746470675611648), (Int.ofNat 1916969452742639616)), ((Int.ofNat 1395684410208026624), (Int.ofNat 1712817963309989888)), ((Int.ofNat 1201707540509884416), (Int.ofNat 1506352965181505536)), ((Int.ofNat 1005859207146110976), (Int.ofNat 1297619341956612096)), ((Int.ofNat 808181856775176192), (Int.ofNat 1086661269068447744)), ((Int.ofNat 608717040806526976), (Int.ofNat 873522207005868032)), ((Int.ofNat 407505420467306496), (Int.ofNat 658244895995068416)), ((Int.ofNat 204586773144141824), (Int.ofNat 440871352342151168)), ((Int.ofNat 0), (Int.ofNat 221442866084315136))], [(Int.ofNat 623160961716453376), (Int.ofNat 460854156391874560)], [(0, 8, 100), (8, 8, 107), (16, 8, 107), (24, 8, 93), (32, 8, 74), (40, 8, 55), (48, 8, 41), (56, 6, 32)], [30, 27], [([(Int.negSucc 323625507159582867793878442474049896447), (Int.negSucc 310528465506052219632780155244771278847), (Int.negSucc 296854705337962070769992468813425147903), (Int.negSucc 282655886347166309532300139453132832767), (Int.negSucc 267985122298438023490769052405512273919), (Int.negSucc 252896723597052964977525950989272612863), (Int.negSucc 237445932866035099767817098422179069951), (Int.negSucc 221688656354020103448906173782767435775), (Int.negSucc 205681194010785890508081647111876116479), (Int.negSucc 189479971029432604964018435200915603455), (Int.negSucc 173141273563515393488084534477434388479), (Int.negSucc 156720991203329793023823954839903141887), (Int.negSucc 140274368611405984069146962402394243071), (Int.negSucc 123855768511460629254564168407854350335), (Int.negSucc 107518447992941259484792200025081905151), (Int.negSucc 91314349816618571130776197304567201791), (Int.negSucc 75293910141762829352103001739940069375), (Int.negSucc 59505883806691058466463952761549488127), (Int.negSucc 43997187999532485923084357993983115263), (Int.negSucc 28812764879999077676396901806829993983), (Int.negSucc 13995463435958918966132420179310673919), (Int.ofNat 414059403523608808677803310490583040), (Int.ofNat 14377418616558302036015148754037374976), (Int.ofNat 27858562329941848358278549309466083328), (Int.ofNat 40823815089494989833823929888124436480), (Int.ofNat 53241903952743700974566951340862341120), (Int.ofNat 65083968346945206585287484548482859008), (Int.ofNat 76323554744707872797209048080608919552), (Int.ofNat 86936597296419292448224407398884835328), (Int.ofNat 96901385631116378260333279662030454784), (Int.ofNat 106198521060952138011280313413349146624), (Int.ofNat 114810862456290761908980054509943259136), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 100), ([(Int.negSucc 323625507160198648421764737068685066239), (Int.negSucc 310528465506052219632780155244771278847), (Int.negSucc 296854705337962070769992468813425147903), (Int.negSucc 283162351508433210821650708075758223359), (Int.negSucc 269404297547627838469558642781087334399), (Int.negSucc 255536183240190024297336447513772687359), (Int.negSucc 241573494135257512705196847062654648319), (Int.negSucc 227531889791056299070923503124516700159), (Int.negSucc 205681194010785890508081647111876116479), (Int.negSucc 189479971029432604964018435200915603455), (Int.negSucc 173141273563515393488084534477434388479), (Int.negSucc 156720991203329793023823954839903141887), (Int.negSucc 140274368611405984069146962402394243071), (Int.negSucc 123855768511460629254564168407854350335), (Int.negSucc 107518447992941259484792200025081905151), (Int.negSucc 91314349816618571130776197304567201791), (Int.negSucc 75293910141762829352103001739940069375), (Int.negSucc 59505883806691058466463952761549488127), (Int.negSucc 43997187999532485923084357993983115263), (Int.negSucc 28812764879999077676396901806829993983), (Int.negSucc 13995463435958918966132420179310673919), (Int.ofNat 414059403523608808677803310490583040), (Int.ofNat 14377418616558302036015148754037374976), (Int.ofNat 27858562329941848358278549309466083328), (Int.ofNat 40823815089494989833823929888124436480), (Int.ofNat 53241903952743700974566951340862341120), (Int.ofNat 65083968346945206585287484548482859008), (Int.ofNat 76323554744707872797209048080608919552), (Int.ofNat 86936597296419292448224407398884835328), (Int.ofNat 96901385631116378260333279662030454784), (Int.ofNat 106198521060952138011280313413349146624), (Int.ofNat 114810862456290761908980054509943259136), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 100), ([(Int.negSucc 283137049934772080443422095468277006335), (Int.negSucc 271467891729529751827105793037695975423), (Int.negSucc 259663376634695162039550036532808122367), (Int.negSucc 247736198429512956143078822931389743103), (Int.negSucc 235699400571742243506476985155227484159), (Int.negSucc 223566311905086425449637263353738952703), (Int.negSucc 211350480597420015351984709541138792447), (Int.negSucc 199065607055606169823460884282683162623), (Int.negSucc 205681194010785890508081647111876116479), (Int.negSucc 189479971029432604964018435200915603455), (Int.negSucc 173141273563515393488084534477434388479), (Int.negSucc 156720991203329793023823954839903141887), (Int.negSucc 140274368611405984069146962402394243071), (Int.negSucc 124676082760437902755767502365825957887), (Int.negSucc 112290420730786730624050445525937291263), (Int.negSucc 99942978258271834807605550773291712511), (Int.negSucc 75293910141762829352103001739940069375), (Int.negSucc 59505883806691058466463952761549488127), (Int.negSucc 43997187999532485923084357993983115263), (Int.negSucc 28812764879999077676396901806829993983), (Int.negSucc 13995463435958918966132420179310673919), (Int.ofNat 414059403523608808677803310490583040), (Int.ofNat 14377418616558302036015148754037374976), (Int.ofNat 27858562329941848358278549309466083328), (Int.ofNat 40823815089494989833823929888124436480), (Int.ofNat 53241903952743700974566951340862341120), (Int.ofNat 65083968346945206585287484548482859008), (Int.ofNat 76323554744707872797209048080608919552), (Int.ofNat 86936597296419292448224407398884835328), (Int.ofNat 96901385631116378260333279662030454784), (Int.ofNat 106198521060952138011280313413349146624), (Int.ofNat 114810862456290761908980054509943259136), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 107), ([(Int.negSucc 317747945035768368841885752772345724927), (Int.negSucc 304652339777229353951544466807615127551), (Int.negSucc 291404831496728774199544256025344344063), (Int.negSucc 278019665671044228488604355588303880191), (Int.negSucc 264511480200443705942546203889295687679), (Int.negSucc 250895233256941199079639194024900820991), (Int.negSucc 237186129147080545894017749436443131903), (Int.negSucc 223399543026207628669982472347060273151), (Int.negSucc 209550945292090755356542522497012072447), (Int.negSucc 195655826476916403273202427585735163903), (Int.negSucc 181729623434472061806560819078529810431), (Int.negSucc 167787647568473281947977930739158089727), (Int.negSucc 153845015803025842417494011682106638335), (Int.negSucc 139916584923679182080637711757317505023), (Int.negSucc 126016889851148574971558008861461839871), (Int.negSucc 112160086324401279024491672198159794175), (Int.negSucc 75293910141762829352103001739940069375), (Int.negSucc 59505883806691058466463952761549488127), (Int.negSucc 43997187999532485923084357993983115263), (Int.negSucc 28812764879999077676396901806829993983), (Int.negSucc 13995463435958918966132420179310673919), (Int.ofNat 414059403523608808677803310490583040), (Int.ofNat 14377418616558302036015148754037374976), (Int.ofNat 27858562329941848358278549309466083328), (Int.ofNat 40823815089494989833823929888124436480), (Int.ofNat 53241903952743700974566951340862341120), (Int.ofNat 65083968346945206585287484548482859008), (Int.ofNat 76323554744707872797209048080608919552), (Int.ofNat 86936597296419292448224407398884835328), (Int.ofNat 96901385631116378260333279662030454784), (Int.ofNat 106198521060952138011280313413349146624), (Int.ofNat 114810862456290761908980054509943259136), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 107), ([(Int.negSucc 255745470126044635691489849294802911231), (Int.negSucc 245205223443872843079496540317064101887), (Int.negSucc 234542714728627149155412346235850326015), (Int.negSucc 223769409722927058734184342569298690047), (Int.negSucc 212897090018893564525617908818032721919), (Int.negSucc 201937794985446941157815643509775925247), (Int.negSucc 190903762097559864316137240006519422975), (Int.negSucc 179807366341109114415820786230821388287), (Int.negSucc 168661059359644573276544494561092698111), (Int.negSucc 157477309002285099286459983500962430975), (Int.negSucc 146268539914070345106801734984933572607), (Int.negSucc 135047075769166267836598621409674002431), (Int.negSucc 123825083711130182745933256470596419583), (Int.negSucc 112614521506060232056416840891557216255), (Int.negSucc 101427087861028003907381253168816979967), (Int.negSucc 90274176291471514499060583884384108543), (Int.negSucc 79166832853581384102372621887654068223), (Int.negSucc 68115717993300074859952694317484605439), (Int.negSucc 57131072684276565669297670034666029055), (Int.negSucc 46222688969384143716440569828809375743), (Int.negSucc 35399884945440058977053079600743055359), (Int.negSucc 24671484176908795723480197230896349183), (Int.negSucc 14045799463835455755297438232699994111), (Int.negSucc 3530620838414747360177971466896146431), (Int.ofNat 40823815089494989833823929888124436480), (Int.ofNat 53241903952743700974566951340862341120), (Int.ofNat 65083968346945206585287484548482859008), (Int.ofNat 76323554744707872797209048080608919552), (Int.ofNat 86936597296419292448224407398884835328), (Int.ofNat 96901385631116378260333279662030454784), (Int.ofNat 106198521060952138011280313413349146624), (Int.ofNat 114810862456290761908980054509943259136), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 107), ([(Int.negSucc 300324147778014266771296118628742594559), (Int.negSucc 287946643689151351529725606333817815039), (Int.negSucc 275425566222936219056356313324092129279), (Int.negSucc 262774379701451085450174430571229347839), (Int.negSucc 250006919351616925878341152951343513599), (Int.negSucc 237137323109910130630080198434713763839), (Int.negSucc 224179961550481288843286365738190766079), (Int.negSucc 211149366727741285502048890581459927039), (Int.negSucc 198060160715878612905989280789126184959), (Int.negSucc 184926984619423492367880821166655406079), (Int.negSucc 171764428807977148808504920500747632639), (Int.negSucc 158586965080158579873997261833303490559), (Int.negSucc 145408881419320697120189498832684318719), (Int.negSucc 132244219935030420582961192477634068479), (Int.negSucc 119106718521568527743942217122122301439), (Int.negSucc 106009756684004771938058468308046315519), (Int.negSucc 92966305902968394050874260917762129919), (Int.negSucc 79988884833593444448069221262504755199), (Int.negSucc 67089519541022077426322141323177492479), (Int.negSucc 54279708907050621107967986507469291519), (Int.negSucc 41570395254466550105960724613090508799), (Int.negSucc 28971940172379750070276997369267486719), (Int.negSucc 16494105454764377472788701467597864959), (Int.negSucc 4146039004724585112297167869507010559), (Int.ofNat 40823815089494989833823929888124436480), (Int.ofNat 53241903952743700974566951340862341120), (Int.ofNat 65083968346945206585287484548482859008), (Int.ofNat 76323554744707872797209048080608919552), (Int.ofNat 86936597296419292448224407398884835328), (Int.ofNat 96901385631116378260333279662030454784), (Int.ofNat 106198521060952138011280313413349146624), (Int.ofNat 114810862456290761908980054509943259136), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 107), ([(Int.negSucc 218887313111060065702033626728667021311), (Int.negSucc 209866131720628095757829873263976644607), (Int.negSucc 200740308758629472807844644181094957055), (Int.negSucc 191519657519483720542342835336713863167), (Int.negSucc 182214261626733666691102082410972446719), (Int.negSucc 172834425329808295948574248749779386367), (Int.negSucc 163390622433051875515701083073901756415), (Int.negSucc 153893444433576830412296477740533547007), (Int.negSucc 144353548438228912479743056406372155391), (Int.negSucc 134781605423868654148826256393860284415), (Int.negSucc 125188249389869525740597593049166512127), (Int.negSucc 115584027916700941112532518410767040511), (Int.negSucc 105979354613488351069905053902694252543), (Int.negSucc 96384463887475578478223900362351312895), (Int.negSucc 86809368422588212481020432962853797887), (Int.negSucc 77263819695479535059674874298608123903), (Int.negSucc 67757271799545010950563516058156662783), (Int.negSucc 58298848792261635552008511203353559039), (Int.negSucc 48897315713356452213140868106284957695), (Int.negSucc 39561053371894605980430216559123759103), (Int.negSucc 30298036936212925422066790890744053759), (Int.negSucc 21115818314529926840346503095353606143), (Int.negSucc 12021512262252245805731119581093691391), (Int.negSucc 3021786108483729085582918868388544511), (Int.ofNat 5877147040235712747332652533941272576), (Int.ofNat 14669531798179230367990743288269242368), (Int.ofNat 23350070901091621517927599908065378304), (Int.ofNat 31913922735307734798147351657402335232), (Int.ofNat 40356696232075111220452641149584146432), (Int.ofNat 48674443378206953662267450690929426432), (Int.ofNat 56863649596772839819382410466140618752), (Int.ofNat 64921222250612692304852183215119532032), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 93), ([(Int.negSucc 271944429802073712231483537321552248831), (Int.negSucc 260736562180630736859302666342957580287), (Int.negSucc 249398688429052444546646202402855714815), (Int.negSucc 237943000531960818383380081242116456447), (Int.negSucc 226382026329438128056120834223159377919), (Int.negSucc 214728567765990320337469996762449051647), (Int.negSucc 202995637440245325053842646064772939775), (Int.negSucc 191196394171698209572930261968054386687), (Int.negSucc 179344078293026625653438563105439219711), (Int.negSucc 167451947368940576513059062565910347775), (Int.negSucc 155533213023517455398069500382709547007), (Int.negSucc 143600979514449396711607930638179500031), (Int.negSucc 131668184654145681189102800116629110783), (Int.negSucc 119747543615554096233862656197243437055), (Int.negSucc 107851496103754996019855994699663802367), (Int.negSucc 95992157301307451430786647481850527743), (Int.negSucc 84181272923397891425233166559476711423), (Int.negSucc 72430178650348747114048222133684797439), (Int.negSucc 60749764120745667924124875751063289855), (Int.negSucc 49150441607050258482310791309708754943), (Int.negSucc 37642119415847807175514961992860303359), (Int.negSucc 26234179997611174413643137079138320383), (Int.negSucc 14935462686492436129343097573539315711), (Int.negSucc 3754250936592600083179405542300844031), (Int.ofNat 7301736121676978048340226776326209536), (Int.ofNat 18225348027800640591426784472384667648), (Int.ofNat 29010003488934516937427711763513606144), (Int.ofNat 39649687310096413314819352918807805952), (Int.ofNat 50138944050899507116215584571525169152), (Int.ofNat 60472868720827560139809570654259249152), (Int.ofNat 70647094828256390068712441261611548672), (Int.ofNat 80657780097280973453064528862749130752), (Int.ofNat 122723463046083251984461806903899455488), (Int.ofNat 129923499384558482886928113861815959552), (Int.ofNat 136400193686578957236852451618446114816), (Int.ofNat 142144730691611072347517453044937654272), (Int.ofNat 147150170150648893043269824342493495296), (Int.ofNat 151411355975961063574211385676718407680), (Int.ofNat 154671626397469661782677461738436165632), (Int.ofNat 156990976642895064870534117433349767168), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 93), ([(Int.negSucc 173737480738841101097560876068416520191), (Int.negSucc 166577096220499769061608340564400406527), (Int.negSucc 159333654521885411775820350713281642495), (Int.negSucc 152014944751585293569627352402375999487), (Int.negSucc 144628970586588043146580147375198699519), (Int.negSucc 137183910821321038329715302744549490687), (Int.negSucc 129688078831076163802484295978771808255), (Int.negSucc 122149881407455049642883521159970684927), (Int.negSucc 114577777418489056534408958911260393471), (Int.negSucc 106980236741259779915034616147273056255), (Int.negSucc 99365699902698937123557787615623118847), (Int.negSucc 91742538836440326200815031010975547391), (Int.negSucc 84119019139010032016383384752545071103), (Int.negSucc 76503264168980668370863397461018279935), (Int.negSucc 68903221296421068409861002770155307007), (Int.negSucc 61326630563287730669013209427543588863), (Int.negSucc 53780995969450964510573648752561618943), (Int.negSucc 46273559555290539527074501016305008639), (Int.negSucc 38811278397939472182966527842620276735), (Int.negSucc 31400804599033240819386859151178072063), (Int.negSucc 24048468290892514674361931875389276159), (Int.negSucc 16760263651480409673596187969484488703), (Int.negSucc 9541837877351413810592907575502569471), (Int.negSucc 2398483029270928119937543726686011391), (Int.ofNat 4664869362182761279499353745644322816), (Int.ofNat 11643651073284619495585223527196786688), (Int.ofNat 18533657505177700485012309053762699264), (Int.ofNat 25331045722659691474105102441656614912), (Int.ofNat 32032330401652370578145688109671514112), (Int.ofNat 38634377884680350762927176478843994112), (Int.ofNat 45134398545734359374486198360559583232), (Int.ofNat 51529937665162561005022294849158643712), (Int.ofNat 57818865017867700711607326394934099968), (Int.ofNat 63999363366965374443552360658993414144), (Int.ofNat 70069916052424464285704209891726458880), (Int.ofNat 76029293852356564506264988707832463360), (Int.ofNat 81876541284815888861290043486305779712), (Int.ofNat 87610962506848679447283940549361401856), (Int.ofNat 93232106954945184316692264611123036160), (Int.ofNat 98739754857875924828110534688242663424), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 74), ([(Int.negSucc 233485428933409907345422022330762133503), (Int.negSucc 223862603487321160909884743156169179135), (Int.negSucc 214128157674230561233497582875078295551), (Int.negSucc 204292559260516280155716610346666950655), (Int.negSucc 194366564370572359587286625191974666239), (Int.negSucc 184361164468744394664376766205637165055), (Int.negSucc 174287531882314072289045326550293020671), (Int.negSucc 164156964480542032460583326878254759935), (Int.negSucc 153980830118091496491843581810640420863), (Int.negSucc 143770511444664760050408674069600796671), (Int.negSucc 133537351666360445000723200432958078975), (Int.negSucc 123292601806890744347311683511888379903), (Int.negSucc 113047369983756132339368453939971227647), (Int.negSucc 102812573161175502469652776426596728831), (Int.negSucc 92598891792793761365627837328597712895), (Int.negSucc 82416727704448893746333440426553376767), (Int.negSucc 72276165505523886574980959523966025727), (Int.negSucc 62186937758602430836600217116795207679), (Int.negSucc 52158394064770125892333953001489170431), (Int.negSucc 42199474169193433503190999293826695167), (Int.negSucc 32318685123164978262125164548241489919), (Int.negSucc 22524082489634502125933184708507598847), (Int.negSucc 12823255523978499849217121686980132863), (Int.negSucc 3223316215345753261935869528484347903), (Int.ofNat 6269107962862645875365058314231611392), (Int.ofNat 15647877784548980254834192193270317056), (Int.ofNat 24907342698298367421085828247420141568), (Int.ofNat 34042338191708189675783164030976262144), (Int.ofNat 43048180345200962034343888297912172544), (Int.ofNat 51920657843194924964859842676909932544), (Int.ofNat 60656021713260128825975297090449833984), (Int.ofNat 69250973062904391139520907871984287744), (Int.ofNat 77702649087173696645111329972253884416), (Int.ofNat 86008607605304146213512866578330288128), (Int.ofNat 94166810381122371884176637031937474560), (Int.ofNat 102175605465960485640983682966953656320), (Int.ofNat 110033708789674260075552295737039519744), (Int.ofNat 117740185210405775217056260136865103872), (Int.ofNat 125294429216817530375206175554582609920), (Int.ofNat 132696145458824075785991503508026687488), (Int.ofNat 158549717110165559096839104206099972096), (Int.ofNat 159349397202558433964973725250767290368), (Int.ofNat 159392871590925695962749848755600621568), (Int.ofNat 158684205524279433643315371006454923264), (Int.ofNat 157228582070635188961788873126688325632), (Int.ofNat 155032211713964708381794286018817425408), (Int.ofNat 152102244663784805066085082678878535680), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 74), ([(Int.negSucc 121486717475067649869481134960521773055), (Int.negSucc 116479786286165547645960430201973243903), (Int.negSucc 111414776989124693281388714285730889727), (Int.negSucc 106297136153276583097818973483705565183), (Int.negSucc 101132460385875703761440563743015567359), (Int.negSucc 95926468745835883373717630425742966783), (Int.negSucc 90684974398347813069500009297014161407), (Int.negSucc 85413855830378356515568060788432175103), (Int.negSucc 80119027943572884788977050302961156095), (Int.negSucc 74806413337704828903826608044699025407), (Int.negSucc 69481914089322861876552723661181681663), (Int.negSucc 64151384310802528582245335115975622655), (Int.negSucc 58820603757816911490726894861205635071), (Int.negSucc 53495252725508215761716342270510235647), (Int.negSucc 48180888448263150746174436683802476543), (Int.negSucc 42882923185350214570438972349456842751), (Int.negSucc 37606604142543891626049763375098888191), (Int.negSucc 32356995349262696484791053297668587519), (Int.negSucc 27138961573088826923559331882806018047), (Int.negSucc 21957154326111488244320867589241700351), (Int.negSucc 16815999981923474306618791698502778879), (Int.negSucc 11719689996516914851149575544606031871), (Int.negSucc 6672173197568047049960188386629124095), (Int.negSucc 1677150082449879226857868597087174655), (Int.ofNat 3261930953824974835902675096057151488), (Int.ofNat 8141875560200622666453331184959094784), (Int.ofNat 12959743651951203495379018146436349952), (Int.ofNat 17712848039293528585178215745392214016), (Int.ofNat 22398751593636810605913406966245359616), (Int.ofNat 27015263090849348027596520965973999616), (Int.ofNat 31560431872354716346835107138058059776), (Int.ofNat 36032541464358344448486170485290172416), (Int.ofNat 40430102297347379063468278108152397824), (Int.ofNat 44751843660229302828844788267500961792), (Int.ofNat 48996705021632746795887373871575203840), (Int.ofNat 53163826842604827260012453998079508480), (Int.ofNat 57252540998082911661647228518495420416), (Int.ofNat 61262360916741280852044252543826526208), (Int.ofNat 65192971540012370529468129280398458880), (Int.ofNat 69044219191872151349159501840705912832), (Int.ofNat 72816101441155075688328566641092722688), (Int.ofNat 76508757032023936846084732322297413632), (Int.ofNat 80122455945735152648806330780864217088), (Int.ofNat 83657589650290564416685648290615656448), (Int.ofNat 87114661587403413012281346215003553792), (Int.ofNat 90494277935870348652978583006636670976), (Int.ofNat 93797138686143273628315230103255646208), (Int.ofNat 97024029051173020244335376394482614272), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 55), ([(Int.negSucc 185989219655909034520591057436603842559), (Int.negSucc 178323894227342331831599671152780247039), (Int.negSucc 170569654535255134799394040161008353279), (Int.negSucc 162734838965940370489340445213946019839), (Int.negSucc 154828015605174133700163456491690393599), (Int.negSucc 146857940005223011565528950933123235839), (Int.negSucc 138833511789683875293519627675584430079), (Int.negSucc 130763730586058791411192312303231959039), (Int.negSucc 122657651770640973131970959765363752959), (Int.negSucc 114524342505117629295059631482161070079), (Int.negSucc 106372838531292076114202763048140144639), (Int.negSucc 98212102160560446608628204842841538559), (Int.negSucc 90050981868458011003563106653406494719), (Int.negSucc 81898173862132935973095417196293652479), (Int.negSucc 73762185949751502543448638599137853439), (Int.negSucc 65651303990861525178564343913533931519), (Int.negSucc 57573561157546780178042566215645265919), (Int.negSucc 49536710189361345838631965766660915199), (Int.negSucc 41548198767378719071866971446816276479), (Int.negSucc 33615148090703393498429031945097707519), (Int.negSucc 25744334684271917898529331833785548799), (Int.negSucc 17942175427603308681173703840204062719), (Int.negSucc 10214715750134818811895703457979432959), (Int.negSucc 2567620901805280554227639157061058559), (Int.ofNat 4993829821748785241715243163194490880), (Int.ofNat 12464746051666153905043014877540515840), (Int.ofNat 19840626686301723165358198850343403520), (Int.ofNat 27117357791710860970886986360590172160), (Int.ofNat 34291208263339732735093036659412828160), (Int.ofNat 41358823462304215150920585713979228160), (Int.ofNat 48317217041833363843934041625340149760), (Int.ofNat 55163761178670059231292511731486556160), (Int.ofNat 61896175427041489409081143321679626240), (Int.ofNat 68512514400905316744724426247813201920), (Int.ofNat 75011154487357340395623168803759718400), (Int.ofNat 81390779781396311925031392127012044800), (Int.ofNat 87650367421744766268184373194035036160), (Int.ofNat 93789172495517918155892332840437678080), (Int.ofNat 99806712666059176148360066644102348800), (Int.ofNat 105702752664160654154075631935364792320), (Int.ofNat 111477288767846876545499540652692602880), (Int.ofNat 117130533386499758131341118046281400320), (Int.ofNat 122662899845989373379587614809396346880), (Int.ofNat 128074987461448240110043884520189460480), (Int.ofNat 133367566973360042214538183608023121920), (Int.ofNat 138541566406810189295509255036348661760), (Int.ofNat 143598057407165530717328504092968878080), (Int.ofNat 148446686177892276687784059615257296896), (Int.ofNat 144074315129739666208604818778122878976), (Int.ofNat 138994606009856691634718132059032780800), (Int.ofNat 133217654496252809032369638324712767488), (Int.ofNat 126754106679218771513940111953051516928), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 55), ([(Int.negSucc 63246560192939496852230625261269286911), (Int.negSucc 60639928114944695565443396829349675007), (Int.negSucc 58003060298931509803141299694108409855), (Int.negSucc 55338792254676061356510518366403821567), (Int.negSucc 52650037602407407580646711711466782719), (Int.negSucc 49939773711268102096756826617065504767), (Int.negSucc 47211026942573899458573907420791177215), (Int.negSucc 44466857664466439968466966647991697407), (Int.negSucc 41710345202741369175288139238439124991), (Int.negSucc 38944572890876240863543023871476105215), (Int.negSucc 36172613377860650071837556175984918527), (Int.negSucc 33397514342308615791685045642290266111), (Int.negSucc 30622284752382876592524840796101279743), (Int.negSucc 27849881796622985122268865012166557695), (Int.negSucc 25083198597556656548778113680212492287), (Int.negSucc 22325052802978804023926790608444719103), (Int.negSucc 19578176133054051923084972748108201983), (Int.negSucc 16845204945469014248776775597335511039), (Int.negSucc 14128671861255082985333863365262442495), (Int.negSucc 11430998479624521687779500210262114303), (Int.negSucc 8754489191622635605911706690922741759), (Int.negSucc 6101326089079806898672884293088313343), (Int.negSucc 3473564950376646887522800662837460991), (Int.negSucc 873132271962397585419974171386970111), (Int.ofNat 1698176695395884355902642116022501376), (Int.ofNat 4238698957417566196353787625648160768), (Int.ofNat 6746903892077037134683295760204693504), (Int.ofNat 9221392535652957198266180737362296832), (Int.ofNat 11660896107464452378317259531754668032), (Int.ofNat 14064273845856074010097093468363948032), (Int.ofNat 16430510228739203431439381286566756352), (Int.ofNat 18758711651731203298012311468619333632), (Int.ofNat 21048102637892583691429828118181838848), (Int.ofNat 23298021649013480401580879486788829184), (Int.ofNat 25507916567441776006841271754350919680), (Int.ofNat 27677339913129843966167241456573480960), (Int.ofNat 29805943857007408561173698010396229632), (Int.ofNat 31893475087739042771552202600864546816), (Int.ofNat 33939769584343096102600616454138101760), (Int.ofNat 35944747342354010595119119062232203264), (Int.ofNat 37908407096095493873508915635369803776), (Int.ofNat 39830821076435462228898464751748644864), (Int.ofNat 41712129836894003154132030952178712576), (Int.ofNat 43552537177565947164509779500566839296), (Int.ofNat 45352305192590323569321894174139613184), (Int.ofNat 47111749461518105829883193632072138752), (Int.ofNat 48831234402692063038466680096938786816), (Int.ofNat 50511168801691320609099597598785798144), (Int.ofNat 52152001527040818375449180150006022144), (Int.ofNat 53754217439578777813821066463162662912), (Int.ofNat 55318333502461325350112130680022368256), (Int.ofNat 56844895093349273749239948459733155840), (Int.ofNat 58334472521494134067208663486309597184), (Int.ofNat 59787657747592320926470262191376302080), (Int.ofNat 61205061305501860287861335005448896512), (Int.ofNat 62587309421399697447482765314350907392), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 41), ([(Int.negSucc 130550014885445157711860773182718869503), (Int.negSucc 125169550627072906565356670064458203135), (Int.negSucc 119726675448069857763936930213555863551), (Int.negSucc 114227242249247553775180314133875654655), (Int.negSucc 108677265162649122450267461982082826239), (Int.negSucc 103082889907262190759029531123495469055), (Int.negSucc 97450363328980278113104482539952668671), (Int.negSucc 91786002468686355490194731651810983935), (Int.negSucc 86096163498593303796199288668751396863), (Int.negSucc 80387210863347021325073528738044444671), (Int.negSucc 74665486953270486634319467243137662975), (Int.negSucc 68937282616232935286894351340382715903), (Int.negSucc 63208808796153483427823637787362459647), (Int.negSucc 57486169556346878153340309138237816831), (Int.negSucc 51775336718646693203822291235578576895), (Int.negSucc 46082126314161113934906548083142688767), (Int.negSucc 40412177006986126940768271346043977727), (Int.negSucc 34770930619320139112672506907648327679), (Int.negSucc 29163614845955385573282699599184658431), (Int.negSucc 23595228216649740514648336044201607167), (Int.negSucc 18070527326613263611183116274546769919), (Int.negSucc 12594016327851514853793684425799630847), (Int.negSucc 7169938643206325647848774828099108863), (Int.negSucc 1802270838981982982735707879090683903), (Int.ofNat 3505281428519456788462077375143739392), (Int.ofNat 8749285499443786279355098507096621056), (Int.ofNat 13926581949347717150463801539132653568), (Int.ofNat 19034283115501640281802896649322758144), (Int.ofNat 24069770051732527939811649942972268544), (Int.ofNat 29030688061585027386054960389810028544), (Int.ofNat 33914940961118364165328529446334889984), (Int.ofNat 38720684222106827314298402875841183744), (Int.ofNat 43446317148391054319216065103754428416), (Int.ofNat 48090474229769674504404240739889840128), (Int.ofNat 52652015815841423945797657074136514560), (Int.ofNat 57130018243300339860473967639076536320), (Int.ofNat 61523763542818706069969461639584415744), (Int.ofNat 65832728843294761988328158343433551872), (Int.ofNat 70056575581784836445980803806967889920), (Int.ofNat 74195138617542339723495783184348479488), (Int.ofNat 78248415338029004036385824134966280192), (Int.ofNat 82216554838165610754118030759913586688), (Int.ofNat 86099847240673200321800904128218529792), (Int.ofNat 89898713218317732097783246964268204032), (Int.ofNat 93613693771173317369357457970197168128), (Int.ofNat 97245440300912259679398555516124790784), (Int.ofNat 100794705019511430226144835172535631872), (Int.ofNat 104262331719317432164768533426573672448), (Int.ofNat 107649246929653500450575180301701480448), (Int.ofNat 110956451473164441139904313048122261504), (Int.ofNat 114185012436305575257110884686707556352), (Int.ofNat 117336055557164794007344929846885089280), (Int.ofNat 119615092002424186158717316616266186752), (Int.ofNat 111812159928048194113913071029358428160), (Int.ofNat 103357220320991513718784005564264349696), (Int.ofNat 94262487508222975257225009970779521024), (Int.ofNat 84540427949816120325459633115678900224), (Int.ofNat 74203711447399463457704618246084231168), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 41), ([(Int.negSucc 16232639518050799880532773247463194623), (Int.negSucc 15563630503976373957613202104664457215), (Int.negSucc 14886861291808685569445689955148890111), (Int.negSucc 14203059633506185608335698766736654335), (Int.negSucc 13512973328581235040383402786622013439), (Int.negSucc 12817366538117943484862205462614900735), (Int.negSucc 12117015997359147147832460851997048831), (Int.negSucc 11412707169619913713024440441048662015), (Int.negSucc 10705230383820058953720730400833142783), (Int.negSucc 9995376997476930602985090051402104831), (Int.negSucc 9283935625864805147166565850998112255), (Int.negSucc 8571688475449256752674342858626433023), (Int.negSucc 7859407817407690565340939419111129087), (Int.negSucc 7147852633341683520181205284046241791), (Int.negSucc 6437765461895719795020575659341643775), (Int.negSucc 5729869470635025519762209220285431807), (Int.negSucc 5024865773241692895962321905482989567), (Int.negSucc 4323431007999873618093236732118958079), (Int.negSucc 3626215188508931933055464867094331391), (Int.negSucc 2933839833898919411752092585015902207), (Int.negSucc 2246896381064316210134576616985067519), (Int.negSucc 1565944878013580366953639383335436287), (Int.negSucc 891512953589761454731793627332214783), (Int.negSucc 224095055590462251188437972653441023), (Int.ofNat 435848053241533517822742508603441152), (Int.ofNat 1087889554647719122786068727370612736), (Int.ofNat 1731636604566625707208540083462340608), (Int.ofNat 2366730149893735537297102642782142464), (Int.ofNat 2992844549845466614809423937340964864), (Int.ofNat 3609687020550689451073813574911524864), (Int.ofNat 4216996921684667381063751861748629504), (Int.ofNat 4814544903891943731808980421589336064), (Int.ofNat 5402131935990824191997738386924240896), (Int.ofNat 5979588229912908147651402791248723968), (Int.ofNat 6546772081084997716180162198225551360), (Int.ofNat 7103568640853150564551519436191825920), (Int.ofNat 7649888636632510531616409155549528064), (Int.ofNat 8185667054427355492664390979296428032), (Int.ofNat 8710861797189871193099037629239787520), (Int.ofNat 9225452331255534615261489446548144128), (Int.ofNat 9729438331780323602042788897150205952), (Int.ofNat 10222838337284552685683510009898467328), (Int.ofNat 10705688421739954293833597122145943552), (Int.ofNat 11178040891761513278020422088620244992), (Int.ofNat 11639963015508409805223954026455891968), (Int.ofNat 12091535788517390748267069620883554304), (Int.ofNat 12532852741117597968059562966260908032), (Int.ofNat 12964018790776888653267757733026725888), (Int.ofNat 13385149142510905076250398146468773888), (Int.ofNat 13796368238995727315745016062488346624), (Int.ofNat 14197808762175352238916689510019366912), (Int.ofNat 14589610686760533517469540377354567680), (Int.ofNat 14971920386316336936776755088581459968), (Int.ofNat 15344889791391466481201062508400476160), (Int.ofNat 15708675599456909775953741126591053824), (Int.ofNat 16063438535518993013073919066540867584), (Int.ofNat 16409342662408671618316946902685319168), (Int.ofNat 16746554739256632850595364086149545984), (Int.ofNat 17075243626704807364378084710014779392), (Int.ofNat 17395579736926310313228870804119224320), (Int.ofNat 17707734526812978443999895874210627584), (Int.ofNat 18011880032375176534020063587274326016), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 32), ([(Int.negSucc 68228679084978359154413225250989801471), (Int.negSucc 65416714876971178714672899983616770047), (Int.negSucc 62572133172299189461804638019713499135), (Int.negSucc 59697992842242776533563205668892049407), (Int.negSucc 56797437021527013049929843660365496319), (Int.negSucc 53873677615481218183485190711550148607), (Int.negSucc 50929979380866517120823188615432503295), (Int.negSucc 47969643760088329052336091627884904447), (Int.negSucc 44995992646556639775839742215116029951), (Int.negSucc 42012352257060318581525578051062071295), (Int.negSucc 39022037282251510473829960453265031167), (Int.negSucc 36028335475416334348941339828443676671), (Int.negSucc 33034492830052715255117497195208638463), (Int.negSucc 30043699481201095081975678634007986175), (Int.negSucc 27059076451220552823109078961228873727), (Int.negSucc 24083663342369095349217058277371674623), (Int.negSucc 21120407060500472591161720145291771903), (Int.negSucc 18172151637005553502762678519846666239), (Int.negSucc 15241629194976369905940853923015294975), (Int.negSucc 12331452090168269441447507793044045823), (Int.negSucc 9444106237335142258779008321254850559), (Int.negSucc 6581945618144527609311933435754840063), (Int.negSucc 3747187950729596386901058867746045951), (Int.negSucc 941911487371464064912581290383900671), (Int.ofNat 1831947103942094056570357445354848256), (Int.ofNat 4572593829944925423042016178086084608), (Int.ofNat 7278377496980533643040749928027521024), (Int.ofNat 9947788940811311885539168070760660992), (Int.ofNat 12579459435143838156948154185722888192), (Int.ofNat 15172158357147959799929703520578568192), (Int.ofNat 17724790189052011430509223721264218112), (Int.ofNat 20236390934609147360586626724414881792), (Int.ofNat 22706124030264276962754283619995353088), (Int.ofNat 25133275826483171259581884445023535104), (Int.ofNat 27517250713670801609719500958156718080), (Int.ofNat 29857565962450688019030802844887285760), (Int.ofNat 32153846344226368135124719911716257792), (Int.ofNat 34405818593578177808905812980736720896), (Int.ofNat 36613305769105887593232950842947010560), (Int.ofNat 38776221564155202499732171073030979584), (Int.ofNat 40894564613348759482496301649054662656), (Int.ofNat 42968412837393899084708107283473629184), (Int.ofNat 44997917861627826351075571196500115456), (Int.ofNat 46983299540082527540759055823353675776), (Int.ofNat 48924840612828724803991637403688239104), (Int.ofNat 50822881518553414963889290789112512512), (Int.ofNat 52677815381911687922060531678782160896), (Int.ofNat 54490083189733619988190086184371748864), (Int.ofNat 56260169169247475291718940815853092864), (Int.ofNat 57988596375215931341012398962190057472), (Int.ofNat 59675922493514243768068668997853249536), (Int.ofNat 61322735862817056641237626983064535040), (Int.ofNat 62929651717324962673741195039268143104), (Int.ofNat 64497308648231907972864793375125012480), (Int.ofNat 66026365282956406553889385602531459072), (Int.ofNat 67517497177366336006868242641402724352), (Int.ofNat 68971393916801812043135186018137800704), (Int.ofNat 70388756419631624828813583540448919552), (Int.ofNat 63265165785414482690193940548102914048), (Int.ofNat 51737734699337465704662333496863227904), (Int.ofNat 39634439051094512750427762401455636480), (Int.ofNat 26968341079829082161179845868023447552), (Int.ofNat 13752511598966829370973331522769125376), (Int.ofNat 0)], 32), ([(Int.negSucc 734810708743175114787567052247902715903), (Int.negSucc 704526355589090412195176111689732980735), (Int.negSucc 673890717811543415637088874967441866751), (Int.negSucc 642936738908834809817618312770676064255), (Int.negSucc 611698269881540608551579727327123210239), (Int.negSucc 580209902377382929703953090261502918655), (Int.negSucc 548506797244581164420069940853706063871), (Int.negSucc 516624510429202792069016904500863041535), (Int.negSucc 484598818130988111655096426514836619263), (Int.negSucc 452465543111697149803976541850799439871), (Int.negSucc 420260383998652493799818219954242584575), (Int.negSucc 388018749308547494417557697798344802303), (Int.negSucc 355775597812602319994549271092105576447), (Int.negSucc 323565286696409467862604986390813868031), (Int.negSucc 291421428814305774390080522752932970495), (Int.negSucc 259376760140656528617638397741071597567), (Int.negSucc 227463018326080708303514929405548822527), (Int.negSucc 195710833081574321320953034791641415679), (Int.negSucc 164149628885707868121952974930163269631), (Int.negSucc 132807540344189975717252199434543955967), (Int.negSucc 101711340315687686786789275995125841919), (Int.negSucc 70886380763051382624234355699008667647), (Int.negSucc 40356546115161743099572696480443531263), (Int.negSucc 10144218778539222188052894568681570303), (Int.ofNat 19729743677890876059371581902885486592), (Int.ofNat 49246020266516580196802370727267270656), (Int.ofNat 78386827926061104066961884301773242368), (Int.ofNat 107135913226765613569502777666430828544), (Int.ofNat 135478535230490412735275352388160978944), (Int.ofNat 163401440348771715859896863497014738944), (Int.ofNat 190892830050536752724964358605068304384), (Int.ofNat 217942322268085103837039227651326214144), (Int.ofNat 244540907361085622968100064190074454016), (Int.ofNat 270680899451296582788315988693958524928), (Int.ofNat 296355883929575219028424161868969410560), (Int.ofNat 321560661886606277017937314845105848320), (Int.ofNat 346291192177308173129346883897360646144), (Int.ofNat 370544531781833662165642886905512067072), (Int.ofNat 394318775072850480039200326940538961920), (Int.ofNat 417612992543080129322239795995017740288), (Int.ofNat 440427169487651853363371698679701307392), (Int.ofNat 462762145098690643486172107461506367488), (Int.ofNat 484619552354043781389330064249288916992), (Int.ofNat 506001759042436337610773974337015775232), (Int.ofNat 526911810224018145543196429092470652928), (Int.ofNat 547353372362748798504485089897227485184), (Int.ofNat 567330679341070476541574280070742147072), (Int.ofNat 586848480508516257780176368453705269248), (Int.ofNat 605911990905998048818568986126605877248), (Int.ofNat 624526843740050536522560892757453307904), (Int.ofNat 642699045188116233794828900584550039552), (Int.ofNat 660434931552821749888263870020352737280), (Int.ofNat 677741128796812756265102973886349180928), (Int.ofNat 694624514433388847216140624780968591360), (Int.ofNat 711092181762415804906092333243882799104), (Int.ofNat 727151406400140757214768215308384600064), (Int.ofNat 742809615057725416940139769408025264128), (Int.ofNat 758074356501029670222246697655508926464), (Int.ofNat 772953274626034692105818616924190277632), (Int.ofNat 787454083562630816471992350351787294720), (Int.ofNat 801584544732493757982001982772361560064), (Int.ofNat 815352445772536473223936990421278785536), (Int.negSucc 22990581555020262175445728149458911231), (Int.negSucc 22990581555020262175445728149458911231)], 30), ([(Int.negSucc 734810708743175114787567052247902715903), (Int.negSucc 704526355589090412195176111689732980735), (Int.negSucc 673890717811543415637088874967441866751), (Int.negSucc 642936738908834809817618312770676064255), (Int.negSucc 611698269881540608551579727327123210239), (Int.negSucc 580209902377382929703953090261502918655), (Int.negSucc 548506797244581164420069940853706063871), (Int.negSucc 516624510429202792069016904500863041535), (Int.negSucc 484598818130988111655096426514836619263), (Int.negSucc 452465543111697149803976541850799439871), (Int.negSucc 420260383998652493799818219954242584575), (Int.negSucc 388018749308547494417557697798344802303), (Int.negSucc 355775597812602319994549271092105576447), (Int.negSucc 323565286696409467862604986390813868031), (Int.negSucc 291421428814305774390080522752932970495), (Int.negSucc 259376760140656528617638397741071597567), (Int.negSucc 227463018326080708303514929405548822527), (Int.negSucc 195710833081574321320953034791641415679), (Int.negSucc 164149628885707868121952974930163269631), (Int.negSucc 132807540344189975717252199434543955967), (Int.negSucc 101711340315687686786789275995125841919), (Int.negSucc 70886380763051382624234355699008667647), (Int.negSucc 40356546115161743099572696480443531263), (Int.negSucc 10144218778539222188052894568681570303), (Int.ofNat 19729743677890876059371581902885486592), (Int.ofNat 49246020266516580196802370727267270656), (Int.ofNat 78386827926061104066961884301773242368), (Int.ofNat 107135913226765613569502777666430828544), (Int.ofNat 135478535230490412735275352388160978944), (Int.ofNat 163401440348771715859896863497014738944), (Int.ofNat 190892830050536752724964358605068304384), (Int.ofNat 217942322268085103837039227651326214144), (Int.ofNat 244540907361085622968100064190074454016), (Int.ofNat 270680899451296582788315988693958524928), (Int.ofNat 296355883929575219028424161868969410560), (Int.ofNat 321560661886606277017937314845105848320), (Int.ofNat 346291192177308173129346883897360646144), (Int.ofNat 370544531781833662165642886905512067072), (Int.ofNat 394318775072850480039200326940538961920), (Int.ofNat 417612992543080129322239795995017740288), (Int.ofNat 440427169487651853363371698679701307392), (Int.ofNat 462762145098690643486172107461506367488), (Int.ofNat 484619552354043781389330064249288916992), (Int.ofNat 506001759042436337610773974337015775232), (Int.ofNat 526911810224018145543196429092470652928), (Int.ofNat 547353372362748798504485089897227485184), (Int.ofNat 567330679341070476541574280070742147072), (Int.ofNat 586848480508516257780176368453705269248), (Int.ofNat 605911990905998048818568986126605877248), (Int.ofNat 624526843740050536522560892757453307904), (Int.ofNat 642699045188116233794828900584550039552), (Int.ofNat 660434931552821749888263870020352737280), (Int.ofNat 677741128796812756265102973886349180928), (Int.ofNat 694624514433388847216140624780968591360), (Int.ofNat 711092181762415804906092333243882799104), (Int.ofNat 727151406400140757214768215308384600064), (Int.ofNat 742809615057725416940139769408025264128), (Int.ofNat 758074356501029670222246697655508926464), (Int.ofNat 772953274626034692105818616924190277632), (Int.ofNat 787454083562630816471992350351787294720), (Int.ofNat 801584544732493757982001982772361560064), (Int.ofNat 815352445772536473223936990421278785536), (Int.ofNat 828765581228615278037594163745916977152), (Int.negSucc 17002517356532453832895308406634577919)], 27)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0 : bcellPreP profIvB 64 2 hd0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c40 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c50 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 50) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c60 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 60) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 60 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c70 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 70) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 70 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c80 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 80) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 80 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c90 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 90) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 10 90 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c100 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 100) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0] zc zs 7 100 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 107)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 15564440312192434176 18158513697557839872 [hd0] = true := by decide +kernel

theorem lf_prec : ∀ cl ∈ [hd0], bcellPreP profIvB 64 2 cl = true := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rw [hcl]
  exact lf_pre0

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 107 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 60) ∨ (60 ≤ g ∧ g < 70) ∨ (70 ≤ g ∧ g < 80) ∨ (80 ≤ g ∧ g < 90) ∨ (90 ≤ g ∧ g < 100) ∨ (100 ≤ g ∧ g < 107) by omega) with h | h | h | h | h | h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 50 lf_c50 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 60 lf_c60 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 70 lf_c70 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 80 lf_c80 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 10 90 lf_c90 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0] 7 100 lf_c100 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [64 / 63, 32 / 27] (b = 1/a ∈ [27/32, 63/64]), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (64 / 63 : ℝ) ≤ a → a ≤ 32 / 27 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h1
  have hp0 : vz 15564440312192434176 ≤ 1 / (32 / 27 : ℝ) := by norm_num [vz, D]
  have hp : vz 15564440312192434176 ≤ 1 / a := le_trans hp0 (one_div_le_one_div_of_le ha h2)
  have hq0 : 1 / (64 / 63 : ℝ) ≤ vz 18158513697557839872 := by norm_num [vz, D]
  have hq : 1 / a ≤ vz 18158513697557839872 := le_trans (one_div_le_one_div_of_le (by norm_num) h1) hq0
  exact hatleaf_sound [hd0] lf_prec lf_cen 15564440312192434176 18158513697557839872 lf_cover m hm a ha hp hq z hz hzg ξ (by linarith)

end WDG234HQ

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1.H2 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ

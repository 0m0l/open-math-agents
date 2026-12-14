import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H3_R1

/-!
# mo-234062.R2.H3.R1.H2.R1.H1.R1.H3.R1.H3 — the Huber lemma for `a ∈ [3 / 10, 13 / 40]` (outer regime)

Small-a route (wDB/wDG, 9 Dec 2026): Huber identity + Pólya part + cap bound + ε-dipole lemma, reduced to one finite check per cell
`[a1, a2] × [T1, T2]` (`WDB234SI.CellOK`), verified by the kernel (`WDG234SK.SH3c_cover`); IVT for the level `t_z` of `z`.
-/

namespace WDG234LC
noncomputable def gprof (m : ℕ) (a t : ℝ) : ℝ :=
  (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t)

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
def D : ℤ := 18446744073709551616

def fd (p : ℤ) : ℤ := p / D

def cd (p : ℤ) : ℤ := -((-p) / D)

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

def Iz.inv (I : Iz) : Option Iz :=
  if 0 < I.lo then some ⟨(D * D) / I.hi, -((-(D * D)) / I.lo)⟩ else none

def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then isqrtAux n f ((x + n / x) / 2) else x

def isqrt (n : ℕ) : ℕ := isqrtAux n 80 (1 <<< (n.log2 / 2 + 1))

def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0

def sqHi (n : ℕ) : ℕ :=
  if n ≤ isqrt n * isqrt n then isqrt n else if n ≤ (isqrt n + 1) * (isqrt n + 1) then isqrt n + 1 else n + 1

def Iz.sqrt (I : Iz) : Option Iz :=
  if 0 ≤ I.lo then some ⟨(sqLo (I.lo.toNat * D.toNat) : ℤ), (sqHi (I.hi.toNat * D.toNat) : ℤ)⟩ else none

def Iz.c (k : ℤ) : Iz := ⟨k * D, k * D⟩

def Iz.half : Iz := ⟨D / 2, D / 2⟩

def Iz.absUp (I : Iz) : ℤ := max I.hi (-I.lo)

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

def tpiece (N i : ℕ) : Iz := ⟨(i : ℤ) * (D / N), ((i : ℤ) + 1) * (D / N)⟩

def losOK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match F2iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOK N A E B (i + 1) ls

def rot (C S c s : Iz) : Iz × Iz := ((C.mul c).sub (S.mul s), (S.mul c).add (C.mul s))

def rowAux (c s : Iz) : ℕ → Iz → Iz → List (Iz × Iz)
  | 0, _, _ => []
  | k + 1, C, S => match rot C S c s with
    | (C', S') => (C', S') :: rowAux c s k C' S'

def diffs : List ℤ → List ℤ
  | [] => []
  | [l] => [l]
  | l :: l' :: ls => (l - l') :: diffs (l' :: ls)

def smul (k : ℤ) (I : Iz) : Iz := if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

def accT : ℕ → List ℤ → List (Iz × Iz) → Iz × Iz
  | _, [], _ => (Iz.pt 0, Iz.pt 0)
  | _, _ :: _, [] => (Iz.pt 0, Iz.pt 0)
  | j, d :: ds, cs :: rs => match accT (j + 1) ds rs with
    | (T1, T2) => ((smul d cs.2).add T1, (smul ((j : ℤ) * d) cs.1).add T2)

def sumL : List ℤ → ℤ
  | [] => 0
  | l :: ls => l + sumL ls

def absL : List ℤ → ℤ
  | [] => 0
  | l :: ls => |l| + absL ls

def s3L : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, l :: ls => |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + s3L (i + 1) ls

def centreOK (N : ℕ) (los : List ℤ) (k : ℤ) (row : List (Iz × Iz)) : Bool :=
  match accT 1 (diffs los) row with
  | (T1, T2) => decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

structure Cell where
  A : Iz
  los : List ℤ
  G : ℕ

def Ebox : Iz := ⟨0, 614891469123651721⟩

def Bbox : Iz := ⟨17851687813267308015, 18446744073709551616⟩

def cellPre (N : ℕ) (cl : Cell) : Bool :=
  losOK N cl.A Ebox Bbox 0 cl.los && decide (0 < sumL cl.los) &&
  decide (2 * (N : ℤ) * absL (diffs cl.los) ≤ sumL cl.los * (6 + (cl.G : ℤ)))

def centres (N : ℕ) (cells : List Cell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    (cells.all fun cl => decide (cl.G ≤ g) || centreOK N cl.los (13 + 2 * (g : ℤ)) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => centres N cells zc zs k (g + 1) c' s')

def zpow (c s : Iz) : ℕ → Iz × Iz
  | 0 => (Iz.c 1, Iz.pt 0)
  | k + 1 => match zpow c s k with
    | (C, S) => rot C S c s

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

end deriv
lemma hd_tsq' (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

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

lemma mem_one : (Iz.c 1).mem 1 := by simpa using mem_c 1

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

noncomputable def wsum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))) + wsum ξ N (i + 1) ls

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

lemma wsum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x 64 i ls = vz (sumL ls) / 64 - sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x
  | [], i => by simp [wsum, sumL, sumW, vz]
  | l :: ls, i => by
    simp only [wsum, sumL, sumW]
    rw [wsum_closed x hx ls (i + 1), w_closed x _ _ hx, vz_add]
    push_cast
    field_simp
    ring

lemma abs_le_absUp {y : ℝ} {I : Iz} (h : I.mem y) : |y| ≤ vz I.absUp := by
  obtain ⟨h1, h2⟩ := h
  unfold Iz.absUp
  rw [abs_le]
  constructor
  · have : vz (-I.lo) ≤ vz (max I.hi (-I.lo)) := vz_le (le_max_right _ _)
    rw [vz_neg] at this; linarith
  · exact le_trans h2 (vz_le (le_max_left _ _))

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

lemma s3L_nonneg : ∀ (i : ℕ) (ls : List ℤ), 0 ≤ s3L i ls
  | _, [] => le_refl 0
  | i, l :: ls => by
    simp only [s3L]
    have h1 : (0 : ℤ) ≤ ((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3 := by
      have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      nlinarith [sq_nonneg (i : ℤ)]
    exact add_nonneg (mul_nonneg (abs_nonneg l) h1) (s3L_nonneg (i + 1) ls)

end WDJ234
namespace WDG234HQ
open WDJ234
def wuRow (N : ℕ) (ix ix2 : Iz) : ℕ → Iz × Iz → List (Iz × Iz) → List (Iz × Iz)
  | _, _, [] => []
  | i, (C0, S0), (C1, S1) :: rs =>
    ((Iz.pt (D / N)).sub ((S1.sub S0).mul ix),
     ((((Iz.pt (((i : ℤ) + 1) * (D / N))).mul C1).sub ((Iz.pt ((i : ℤ) * (D / N))).mul C0)).neg.mul ix).add
       ((S1.sub S0).mul ix2)) :: wuRow N ix ix2 (i + 1) (C1, S1) rs

def tvL : List ℤ → ℤ
  | l :: l' :: ls => |l' - l| + tvL (l' :: ls)
  | _ => 0

lemma w_nonneg (ξ s u : ℝ) (h : s ≤ u) : 0 ≤ ∫ t in s..u, (1 - Real.cos (ξ * t)) :=
  intervalIntegral.integral_nonneg h (fun t _ => by linarith [Real.cos_le_one (ξ * t)])

noncomputable def wP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))

noncomputable def uP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), t * Real.sin (ξ * t)

lemma wP_closed (ξ : ℝ) (hξ : ξ ≠ 0) (i : ℕ) :
    wP ξ i = 1 / 64 - (Real.sin (ξ * (((i : ℝ) + 1) / 64)) - Real.sin (ξ * ((i : ℝ) / 64))) / ξ := by
  unfold wP; rw [w_closed ξ _ _ hξ]; ring

end WDG234HQ
namespace WDG234S1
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

noncomputable def hub (z y : ℝ) : ℝ := if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2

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
namespace WDG234HQ
open WDJ234
def sumWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ
  | l :: ls, (W, U) :: ws, i =>
    match sumWU ls ws (i + 1) with
    | (P, Q, L) => ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _ => (Iz.pt 0, Iz.pt 0, 0)

def vecOK (N : ℕ) (c : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  match sumWU c wu 0 with
  | (P, Q, L) => decide (0 < 96 * (N : ℤ) ^ 3 * P.lo - 24 * (N : ℤ) ^ 3 * Q.absUp - D * L)

def vecTail (N G : ℕ) (c : List ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * c.sum - 2 * (N : ℤ) * (tvL c + |c.getLastD 0|))

structure BCell2 where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ
  blocks : List (ℕ × ℕ × ℕ)
  Gs : List ℕ
  vecs : List (List ℤ × ℕ)

def cell2CentreOK (g N : ℕ) (cl : BCell2) (wu : List (Iz × Iz)) : Bool :=
  cl.vecs.all (fun (c, G) => decide (G ≤ g) || vecOK N c wu)

def wuCells2 (N g : ℕ) (cells : List BCell2) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cell2CentreOK g N cl wu

def ixIv (g : ℕ) : Iz := ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩

def ix2Iv (g : ℕ) : Iz :=
  ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩

def bandCentres2 (N KS : ℕ) (cells : List BCell2) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells2 N g cells (wuRow N (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres2 N KS cells zc zs k (g + 1) c' s')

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

def HubCos (m : ℕ) (a z ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
    (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
      Real.cos (ξ * t)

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

end WDG234HQ

namespace WDB234SI

open Real

noncomputable def nn (a t : ℝ) : ℝ := Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)
noncomputable def kplus (x : ℝ) : ℝ := x + 2 - Real.sqrt (x ^ 2 + 4)
noncomputable def wpc (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))

structure CellR where
  a1 : ℝ
  a2 : ℝ
  T1 : ℝ
  T2 : ℝ
  eb : ℝ          -- ε̄
  er : ℝ          -- ≥ sup ε/a on the cell
  c : ℕ → ℝ       -- step coefficients c_i, i < 64
  Aq : ℝ          -- ≥ q̄ (1 + ε̄/2)
  Mb : ℝ          -- ≥ cap mass bound
  Kc : ℝ          -- ≥ dipole constant

noncomputable def qbar (C : CellR) : ℝ := 1 + C.eb / 2 * (C.a2 ^ 2 / (C.a2 ^ 2 + C.T1 ^ 2))

noncomputable def gainR (C : CellR) (i : ℕ) : ℝ :=
  max 0 (1 - (1 + C.eb / 2) * nn C.a1 ((i : ℝ) / 64) / nn C.a2 C.T2) * (1 - ((i : ℝ) + 1) / 64) *
    (C.a1 ^ 2 / Real.sqrt (C.a2 ^ 2 + (((i : ℝ) + 1) / 64) ^ 2) ^ 3)

noncomputable def pc (C : CellR) (i : ℕ) : ℝ :=
  let tl : ℝ := (i : ℝ) / 64
  let tr : ℝ := ((i : ℝ) + 1) / 64
  2 * (30 / 31) * (tl / Real.sqrt (C.a2 ^ 2 + tl ^ 2)) * min 1 (nn C.a2 tr / nn C.a1 C.T1) +
    (if C.T2 ≤ tl then (1 - tr) * (tl ^ 2 / (C.a2 ^ 2 + tl ^ 2)) / nn C.a1 C.T1 + (if C.T2 < 1 then gainR C i else 0) else 0)

noncomputable def dxPiece (C : CellR) : ℝ :=
  2 / 64 * ∑ i ∈ Finset.range 64,
    (qbar C * nn C.a1 0 - min 1 (nn C.a2 (((i : ℝ) + 1) / 64) / nn C.a1 C.T1) * (1 - ((i : ℝ) + 1) / 64) * nn C.a2 (((i : ℝ) + 1) / 64)) *
    (2 * C.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - C.a1 ^ 2) / (C.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)

noncomputable def dxScal (C : CellR) : ℝ := 9 / 4 * (qbar C * (1 + Real.sqrt (1 + C.a2 ^ 2)) + 1 + Real.sqrt 3 / 2 * C.er)

def CellOK (C : CellR) : Prop :=
  0 ≤ C.a1 ∧ C.a1 ≤ C.a2 ∧ C.a2 ≤ 1 / 2 ∧ 0 ≤ C.T1 ∧ C.T1 < 1 ∧ C.T1 ≤ C.T2 ∧ C.T2 ≤ 1 ∧
  -- ε̄ and sup ε/a (the outer regime 208 ≤ 2025 a⁴ m³ and m ≥ 30 then give 1/m ≤ ε̄ and (1/m)/a ≤ er; wDB's eps_le)
  0 ≤ C.eb ∧ (1 / 30 ≤ C.eb ∨ 2025 * C.a2 ^ 4 ≤ 208 * C.eb ^ 3) ∧
  0 ≤ C.er ∧ (2025 * C.a2 ≤ 208 * C.er ^ 3 ∨ (0 < C.a1 ∧ 1 ≤ 30 * C.a1 * C.er)) ∧
  -- step coefficients
  (∀ i, i < 64 → 0 ≤ C.c i ∧ C.c i ≤ pc C i) ∧
  -- constants
  qbar C * (1 + C.eb / 2) ≤ C.Aq ∧
  1 / Real.sqrt (1 + C.a1 ^ 2) - 30 / 31 * (C.a1 - C.a1 ^ 2) + C.a2 ^ 2 / 1860 ≤ C.Mb ∧
  C.eb / 2 * (qbar C * nn C.a1 0 * (5 / 1000 + 4 * C.a2 ^ 2) + (if 0 < C.a1 then min (dxScal C) (dxPiece C) else dxScal C)) ≤ C.Kc ∧
  -- *** the CHECK (O6 with the second-order ξ-step + O7 rows/dot products): for every ξ ≥ 3
  ∀ ξ : ℝ, 3 ≤ ξ → C.Aq * min C.Mb (kplus (C.a2 * ξ)) + C.Kc ≤ ∑ i ∈ Finset.range 64, C.c i * wpc ξ i

def CellsCover (lo hi : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → lo ≤ a → a ≤ hi → ∀ T : ℝ, 0 ≤ T → T < 1 →
    ∃ C : CellR, C.a1 ≤ a ∧ a ≤ C.a2 ∧ C.T1 ≤ T ∧ T ≤ C.T2 ∧ CellOK C

def CellsCover0 (lo hi : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → lo ≤ a → a ≤ hi → ∃ C : CellR, C.a1 ≤ a ∧ a ≤ C.a2 ∧ C.T1 = 0 ∧ C.T2 = 0 ∧ CellOK C

end WDB234SI

namespace WDG234SK
open WDJ234 WDG234HQ

def offOK (K : ℤ) (c : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  match sumWU c wu 0 with
  | (P, Q, L) => decide (384 * 64 ^ 3 * K ≤ 384 * 64 ^ 3 * P.lo - 96 * 64 ^ 3 * Q.absUp - 4 * D * L)

def offTail (G : ℕ) (Kinf : ℤ) (c : List ℤ) : Bool :=
  decide (2 * 64 * (tvL c + |c.getLastD 0|) ≤ (c.sum - 64 * Kinf) * (6 + (G : ℤ)))

lemma off_centre (c : List ℤ) (K : ℤ) (x : ℝ) (wu : List (Iz × Iz)) (hwu : wuGood x 0 wu) (hlen : c.length ≤ wu.length)
    (hok : offOK K c wu = true) (ξ : ℝ) (hd : |ξ - x| ≤ 1 / 4) :
    (K : ℝ) / ((D : ℝ) * D) ≤ sumZ (wP ξ) 0 c / D := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
  unfold offOK at hok
  rcases hs : sumWU c wu 0 with ⟨P, Q, L⟩
  obtain ⟨hP, hQ, hL⟩ := sumWU_sound c wu 0 hwu hlen P Q L hs
  rw [hs] at hok
  simp only [decide_eq_true_eq] at hok
  have hint : (384 * 64 ^ 3 * K : ℝ) ≤ 384 * 64 ^ 3 * (P.lo : ℝ) - 96 * 64 ^ 3 * (Q.absUp : ℝ) - (4 : ℝ) * D * (L : ℝ) := by
    exact_mod_cast hok
  have e1 : vz P.lo * D = P.lo := div_mul_cancel₀ _ hD0
  have e2 : vz Q.absUp * D = Q.absUp := div_mul_cancel₀ _ hD0
  have hSW : vz P.lo ≤ sumZ (wP x) 0 c := hP.1
  have hSU := abs_le_absUp hQ
  rw [hL] at hint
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
  -- K/D ≤ vz P.lo − vz|Q|/4 − L/(96·64³)  (divide the integer check by 384·64³·D)
  have hK : (K : ℝ) / D ≤ vz P.lo - vz Q.absUp / 4 - (s3L 0 c : ℝ) / (96 * 64 ^ 3) := by
    rw [div_le_iff₀ hD]
    have e : (vz P.lo - vz Q.absUp / 4 - (s3L 0 c : ℝ) / (96 * 64 ^ 3)) * D =
        ((384 * 64 ^ 3 * (vz P.lo * D) - 96 * 64 ^ 3 * (vz Q.absUp * D) - 4 * D * (s3L 0 c : ℝ)) / (384 * 64 ^ 3)) := by ring
    rw [e, e1, e2, le_div_iff₀ (by norm_num)]
    linarith
  have hmain : (K : ℝ) / D ≤ sumZ (wP ξ) 0 c := by nlinarith
  rw [show (K : ℝ) / ((D : ℝ) * D) = (K : ℝ) / D / D by rw [div_div]]
  exact div_le_div_of_nonneg_right hmain hD.le

lemma off_tail (c : List ℤ) (G : ℕ) (Kinf : ℤ) (htail : offTail G Kinf c = true) (ξ : ℝ) (hξ : (6 + (G : ℝ)) / 2 ≤ ξ) :
    vz Kinf ≤ sumZ (wP ξ) 0 c / D := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
  have hξ0 : 0 < ξ := by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith
  have hw := sumZ_wP ξ c 0
  rw [← hw, wsum_closed ξ hξ0.ne' c 0, abel0 (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (by simp) c]
  unfold offTail at htail
  simp only [decide_eq_true_eq] at htail
  rw [← absL_diffs, ← sumL_eq] at htail
  have hA0 := absL_nonneg (diffs c)
  have htail' : (2 * 64 * absL (diffs c) : ℝ) ≤ ((sumL c : ℝ) - 64 * Kinf) * (6 + (G : ℝ)) := by exact_mod_cast htail
  have hab := sumZ_abs (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (fun j => Real.abs_sin_le_one _) (diffs c) 1
  have hA0' : (0 : ℝ) ≤ absL (diffs c) := by exact_mod_cast hA0
  have h1 : sumZ (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) 1 (diffs c) / D / ξ ≤ (absL (diffs c) : ℝ) / D / ξ := by
    apply div_le_div_of_nonneg_right _ hξ0.le
    exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hD.le
  have hG6 : (0 : ℝ) < 6 + (G : ℝ) := by positivity
  have key : (absL (diffs c) : ℝ) * 64 ≤ ((sumL c : ℝ) - 64 * Kinf) * ξ := by
    have hpos : 0 ≤ (sumL c : ℝ) - 64 * Kinf := by
      by_contra hneg; push_neg at hneg
      have := mul_neg_of_neg_of_pos hneg hG6
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (show (6 + (G : ℝ)) ≤ 2 * ξ by linarith) hpos]
  have h2 : (absL (diffs c) : ℝ) / D / ξ ≤ vz (sumL c) / 64 - vz Kinf := by
    unfold vz
    rw [div_div, div_le_iff₀ (mul_pos hD hξ0)]
    have e : ((sumL c : ℝ) / D / 64 - (Kinf : ℝ) / D) * (D * ξ) = ((sumL c : ℝ) - 64 * Kinf) * ξ / 64 := by
      field_simp
    rw [e]; linarith
  linarith

theorem off_check (c : List ℤ) (G : ℕ) (Kg : ℕ → ℤ) (Kinf : ℤ) (K : ℝ → ℝ)
    (hKc : ∀ g : ℕ, g < G → ∀ ξ : ℝ, |ξ - (13 + 2 * (g : ℝ)) / 4| ≤ 1 / 4 → K ξ ≤ (Kg g : ℝ) / ((D : ℝ) * D))
    (hKt : ∀ ξ : ℝ, 3 ≤ ξ → K ξ ≤ vz Kinf)
    (htail : offTail G Kinf c = true)
    (hcen : ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      c.length ≤ wu.length ∧ offOK (Kg g) c wu = true) :
    ∀ ξ : ℝ, 3 ≤ ξ → K ξ ≤ sumZ (wP ξ) 0 c / D := by
  intro ξ hξ
  rcases le_or_gt ((6 + (G : ℝ)) / 2) ξ with hT | hT
  · exact le_trans (hKt ξ hξ) (off_tail c G Kinf htail ξ hT)
  · set g := ⌊2 * ξ - 6⌋₊ with hg
    have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
    have hgl : (g : ℝ) ≤ 2 * ξ - 6 := Nat.floor_le h2ξ
    have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgG : g < G := by
      have : 2 * ξ - 6 < (G : ℝ) := by linarith
      exact (Nat.floor_lt h2ξ).2 this
    obtain ⟨wu, hwu, hlen, hok⟩ := hcen g hgG
    have hxg : (((13 + 2 * g : ℕ) : ℝ) / 4) = (13 + 2 * (g : ℝ)) / 4 := by push_cast; ring
    have hd : |ξ - (13 + 2 * (g : ℝ)) / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have hd' : |ξ - ((13 + 2 * g : ℕ) : ℝ) / 4| ≤ 1 / 4 := by rw [hxg]; exact hd
    exact le_trans (hKc g hgG ξ hd) (off_centre c (Kg g) _ wu hwu hlen hok ξ hd')

lemma sumZ_getD (f : ℕ → ℝ) : ∀ (l : List ℤ) (j : ℕ), sumZ f j l = ∑ k ∈ Finset.range l.length, ((l.getD k 0 : ℤ) : ℝ) * f (j + k)
  | [], j => by simp [sumZ]
  | x :: xs, j => by
    rw [List.length_cons, Finset.sum_range_succ', sumZ, sumZ_getD f xs (j + 1)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show j + (k + 1) = j + 1 + k by ring]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def cdiv (p q : ℤ) : ℤ := -((-p) / q)
def tD (i : ℕ) : ℤ := (i : ℤ) * (D / 64)

structure ACell where
  a1 : ℤ
  a2 : ℤ
  A : List ℤ
  B : List ℤ
  C : List ℤ
  S2 : List ℤ
  Bhi : List ℤ
  Vlo : List ℤ
  E : ℤ
  R : ℤ
  c2hi : ℤ
  c1lo : ℤ
  c1hi : ℤ
  Mb : ℤ

def listOK (f : ℕ → ℤ → Bool) : ℕ → List ℤ → Bool
  | _, [] => true
  | i, x :: xs => f i x && listOK f (i + 1) xs

def encA (a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x * x * (a2 * a2 + tD i * tD i) ≤ tD i * tD i * D * D)
def encB (a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) &&
    (let u := D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x
     decide (0 ≤ u) && decide (4 * x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) ≤ u * u))
def encC (a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x * (a2 * a2 + tD i * tD i) ≤ (D - tD (i + 1)) * tD i * tD i)
def encS (a1 a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && (decide (a1 = 0) ||
    decide (2 * a2 * a2 * max 0 (3 * tD (i + 1) * tD (i + 1) - a1 * a1) * D * D * D ≤ x * (a1 * a1 + tD i * tD i) ^ 3))
def encBhi (a1 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 < x) &&
    (let Y := a1 * a1 + tD i * tD i
     let u := D * D + a1 * a1 - x * x - Y
     decide (u ≤ 0) || decide (u * u ≤ 4 * x * x * Y))
def encV (a1 a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) ^ 3 ≤ a1 ^ 4 * D ^ 4)

def aEnc (c : ACell) : Bool :=
  decide (0 ≤ c.a1) && decide (0 < c.a2) && decide (c.a1 ≤ c.a2) && decide (2 * c.a2 ≤ D) &&
  decide (c.A.length = 64) && decide (c.B.length = 64) && decide (c.C.length = 64) && decide (c.S2.length = 64) &&
  decide (c.Bhi.length = 64) && decide (c.Vlo.length = 64) &&
  listOK (encA c.a2) 0 c.A && listOK (encB c.a2) 0 c.B && listOK (encC c.a2) 0 c.C && listOK (encS c.a1 c.a2) 0 c.S2 &&
  listOK (encBhi c.a1) 0 c.Bhi && listOK (encV c.a1 c.a2) 0 c.Vlo &&
  decide (0 ≤ c.E) && (decide (D ≤ 30 * c.E) || decide (2025 * c.a2 ^ 4 ≤ 208 * c.E ^ 3 * D)) &&
  decide (0 ≤ c.R) && decide (2025 * c.a2 * D * D ≤ 208 * c.R ^ 3) &&
  decide (0 ≤ c.c2hi) && decide (D * D + c.a2 * c.a2 ≤ c.c2hi * c.c2hi) && decide (0 < c.c1lo) &&
  decide (c.c1lo * c.c1lo ≤ D * D + c.a1 * c.a1) && decide (0 ≤ c.c1hi) && decide (D * D + c.a1 * c.a1 ≤ c.c1hi * c.c1hi) &&
  decide (cdiv (D * D) c.c1lo - (30 * (c.a1 - c.a1 * c.a1 / D)) / 31 + cdiv (c.a2 * c.a2) (1860 * D) + 1 ≤ c.Mb)

structure TCell where
  T1 : ℤ
  T2 : ℤ
  T2i : ℕ
  N1 : ℤ
  N2 : ℤ
  G : ℕ

def nEnc (c : ACell) (t : TCell) : Bool :=
  decide (0 ≤ t.T1) && decide (t.T1 < D) && decide (0 < t.N1) &&
  (let Y := c.a1 * c.a1 + t.T1 * t.T1
   let u := D * D + c.a1 * c.a1 - t.N1 * t.N1 - Y
   decide (u ≤ 0) || decide (u * u ≤ 4 * t.N1 * t.N1 * Y)) &&
  decide (t.T1 ≤ t.T2) && decide (t.T2 ≤ D) && decide (64 * t.T2 ≤ (t.T2i : ℤ) * D) && decide (0 ≤ t.N2) &&
  (decide (t.N2 = 0) ||
    (let Y2 := c.a2 * c.a2 + t.T2 * t.T2
     let u := D * D + c.a2 * c.a2 - Y2 - t.N2 * t.N2
     decide (0 ≤ u) && decide (4 * t.N2 * t.N2 * Y2 ≤ u * u)))

def qbar (c : ACell) (t : TCell) : ℤ := D + cdiv (c.E * c.a2 * c.a2) (2 * (c.a2 * c.a2 + t.T1 * t.T1)) + 1
def aqv (c : ACell) (t : TCell) : ℤ := cdiv (qbar c t * (2 * D + c.E)) (2 * D) + 1

def gain (E N2 bh v : ℤ) (i : ℕ) : ℤ :=
  let f := D - cdiv ((2 * D + E) * bh) (2 * N2)
  if 0 < N2 ∧ 0 < f then ((f * (D - tD (i + 1)) / D) * v) / D else 0
def cterm (E : ℤ) (t : TCell) (i : ℕ) (a b c bh v : ℤ) : ℤ :=
  (60 * a * min D ((b * D) / t.N1)) / (31 * D) + (if t.T2i ≤ i then (c * D) / t.N1 + gain E t.N2 bh v i else 0)
def cvec (E : ℤ) (t : TCell) : ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | i, a :: as, b :: bs, c :: cs, bh :: bhs, v :: vs => cterm E t i a b c bh v :: cvec E t (i + 1) as bs cs bhs vs
  | _, _, _, _, _, _ => []

def xterm (qn N1 : ℤ) (i : ℕ) (b s : ℤ) : ℤ := max 0 (qn - ((min D ((b * D) / N1) * (D - tD (i + 1)) / D) * b) / D + 1) * s
def xups (qn N1 : ℤ) : ℕ → List ℤ → List ℤ → ℤ
  | i, b :: bs, s :: ss => xterm qn N1 i b s + xups qn N1 (i + 1) bs ss
  | _, _, _ => 0

def erat (c : ACell) : ℤ := if c.a1 = 0 then c.R else min c.R (cdiv (D * D) (30 * c.a1))

def kcv (c : ACell) (t : TCell) : ℤ :=
  let qb := qbar c t
  let n0 := c.c1hi - c.a1
  let x1 := cdiv (qb * (D + c.c2hi)) D + D + cdiv (866100 * erat c) 1000000 + 1
  let DX := if c.a1 = 0 then cdiv (9 * x1) 4 else min (cdiv (9 * x1) 4) (cdiv (2 * xups (cdiv (qb * n0) D) t.N1 0 c.B c.S2) (64 * D) + 1)
  cdiv (c.E * (cdiv (cdiv (qb * n0) D * (cdiv (5 * D) 1000 + cdiv (4 * c.a2 * c.a2) D)) D + DX)) (2 * D) + 1

def kinf (c : ACell) (t : TCell) : ℤ := cdiv (aqv c t * c.Mb) D + kcv c t

def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0
def kap (a2 : ℤ) (g : ℕ) : ℤ :=
  let x := cdiv (a2 * (14 + 2 * (g : ℤ))) 4
  x + 2 * D - (sqLo (x * x + 4 * D * D).toNat : ℤ) + 1

def cvOf (c : ACell) (t : TCell) : List ℤ := cvec c.E t 0 c.A c.B c.C c.Bhi c.Vlo

def prep (c : ACell) (t : TCell) : ℕ × ℤ × ℤ × List ℤ := (t.G, aqv c t, kcv c t, cvOf c t)
def prepAll (cells : List (ACell × List TCell)) : List (ACell × List (ℕ × ℤ × ℤ × List ℤ)) :=
  cells.map fun p => (p.1, p.2.map fun t => prep p.1 t)

def cellsAt (g : ℕ) (wu : List (Iz × Iz)) : List (ACell × List (ℕ × ℤ × ℤ × List ℤ)) → Bool
  | [] => true
  | (c, ts) :: rest =>
    (ts.all fun p => decide (p.1 ≤ g) || offOK (p.2.1 * min c.Mb (kap c.a2 g) + p.2.2.1 * D) p.2.2.2 wu) && cellsAt g wu rest

def sCentres (cells : List (ACell × List (ℕ × ℤ × ℤ × List ℤ))) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    cellsAt g (wuRow 64 (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s 64 (Iz.c 1) (Iz.pt 0))) cells &&
    (match rot c s zc zs with
     | (c', s') => sCentres cells zc zs k (g + 1) c' s')

def cellPre (c : ACell) (ts : List TCell) : Bool :=
  aEnc c && ts.all fun t => nEnc c t && decide ((cvOf c t).length = 64) && offTail t.G (kinf c t) (cvOf c t)

def tCover : ℤ → List TCell → Bool
  | _, [] => false
  | p, t :: ts => decide (t.T1 ≤ p) && (decide (D ≤ t.T2) || tCover t.T2 ts)
def aCover : ℤ → ℤ → List (ACell × List TCell) → Bool
  | p, q, [] => decide (q < p)
  | p, q, (c, ts) :: rest => decide (c.a1 ≤ p) && tCover 0 ts && (decide (q ≤ c.a2) || aCover c.a2 q rest)

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma vz_nonneg {x : ℤ} (h : 0 ≤ x) : 0 ≤ vz x := div_nonneg (by exact_mod_cast h) D_pos.le
lemma vz_pos {x : ℤ} (h : 0 < x) : 0 < vz x := div_pos (by exact_mod_cast h) D_pos
lemma vz_tD (i : ℕ) : vz (tD i) = (i : ℝ) / 64 := vz_piece i

lemma le_div_sqrt {y S t : ℝ} (hy : 0 ≤ y) (hS : 0 < S) (ht : 0 ≤ t) (h : y ^ 2 * S ≤ t ^ 2) : y ≤ t / Real.sqrt S := by
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  rw [le_div_iff₀ hs]
  have h1 : (y * Real.sqrt S) ^ 2 ≤ t ^ 2 := by rw [mul_pow, Real.sq_sqrt hS.le]; exact h
  have h2 : 0 ≤ y * Real.sqrt S := mul_nonneg hy hs.le
  nlinarith

lemma le_sqrt_sub {y X Y : ℝ} (hy : 0 ≤ y) (hY : 0 ≤ Y) (hu : 0 ≤ X - Y - y ^ 2) (h : 4 * y ^ 2 * Y ≤ (X - Y - y ^ 2) ^ 2) :
    y ≤ Real.sqrt X - Real.sqrt Y := by
  have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hs2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
  have h2 : 2 * y * Real.sqrt Y ≤ X - Y - y ^ 2 := by
    have h3 : (2 * y * Real.sqrt Y) ^ 2 ≤ (X - Y - y ^ 2) ^ 2 := by
      have : (2 * y * Real.sqrt Y) ^ 2 = 4 * y ^ 2 * Real.sqrt Y ^ 2 := by ring
      rw [this, hs2]; exact h
    have h4 : 0 ≤ 2 * y * Real.sqrt Y := by positivity
    nlinarith
  have h5 : (y + Real.sqrt Y) ^ 2 ≤ X := by nlinarith
  have h6 : y + Real.sqrt Y ≤ Real.sqrt X := by
    have := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_sq (by positivity)] at this
  linarith

lemma sqrt_sub_le {y X Y : ℝ} (hy : 0 ≤ y) (hY : 0 ≤ Y) (h : X - y ^ 2 - Y ≤ 0 ∨ (X - y ^ 2 - Y) ^ 2 ≤ 4 * y ^ 2 * Y) :
    Real.sqrt X - Real.sqrt Y ≤ y := by
  have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hs2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
  have h4 : 0 ≤ 2 * y * Real.sqrt Y := by positivity
  have h2 : X - y ^ 2 - Y ≤ 2 * y * Real.sqrt Y := by
    rcases h with h | h
    · linarith
    · have h3 : (X - y ^ 2 - Y) ^ 2 ≤ (2 * y * Real.sqrt Y) ^ 2 := by
        have : (2 * y * Real.sqrt Y) ^ 2 = 4 * y ^ 2 * Real.sqrt Y ^ 2 := by ring
        rw [this, hs2]; exact h
      nlinarith
  have h5 : X ≤ (y + Real.sqrt Y) ^ 2 := by nlinarith
  have h6 : Real.sqrt X ≤ y + Real.sqrt Y := by
    have := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_sq (by positivity)] at this
  linarith

lemma sqrt_scale (p q : ℝ) : Real.sqrt ((p / D) ^ 2 + (q / D) ^ 2) = Real.sqrt (p ^ 2 + q ^ 2) / D := by
  have hD := D_pos
  rw [show (p / D) ^ 2 + (q / D) ^ 2 = (p ^ 2 + q ^ 2) / (D : ℝ) ^ 2 by rw [div_pow, div_pow, ← add_div],
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]

lemma nn_scale (p q : ℝ) : WDB234SI.nn (p / D) (q / D) = (Real.sqrt ((D : ℝ) ^ 2 + p ^ 2) - Real.sqrt (p ^ 2 + q ^ 2)) / D := by
  have hD := D_pos
  unfold WDB234SI.nn
  rw [sqrt_scale p q, sub_div]
  congr 1
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  rw [show (1 : ℝ) + (p / D) ^ 2 = ((D : ℝ) ^ 2 + p ^ 2) / (D : ℝ) ^ 2 by
      rw [div_pow, add_div, div_self (pow_ne_zero 2 hD0)],
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]

lemma tD_nonneg (i : ℕ) : 0 ≤ tD i := by unfold tD; exact mul_nonneg (by positivity) (by norm_num [D])
lemma tD_cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (tD i : ℝ) := by exact_mod_cast tD_nonneg i
lemma tD_div (i : ℕ) : (tD i : ℝ) / D = (i : ℝ) / 64 := vz_tD i
lemma tD1_div (i : ℕ) : (tD (i + 1) : ℝ) / D = ((i : ℝ) + 1) / 64 := by
  have h := vz_tD (i + 1); push_cast at h; exact h

theorem encA_sound {a2 x : ℤ} {i : ℕ} (ha : 0 < a2) (h : encA a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ ((i : ℝ) / 64) / Real.sqrt (vz a2 ^ 2 + ((i : ℝ) / 64) ^ 2) := by
  unfold encA at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hx0 := vz_nonneg h0
  refine ⟨hx0, ?_⟩
  have hR : ((x * x * (a2 * a2 + tD i * tD i) : ℤ) : ℝ) ≤ ((tD i * tD i * D * D : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  have ha' : (0 : ℝ) < a2 := by exact_mod_cast ha
  have hti := tD_cast_nonneg i
  have hS : (0 : ℝ) < (a2 : ℝ) ^ 2 + (tD i : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  rw [← tD_div i]
  unfold vz
  rw [sqrt_scale, div_div_div_cancel_right₀ hD0]
  apply le_div_sqrt (div_nonneg (by exact_mod_cast h0) hD.le) hS hti
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hD 2)]
  nlinarith [hR]

theorem encB_sound {a2 x : ℤ} {i : ℕ} (h : encB a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ WDB234SI.nn (vz a2) (((i : ℝ) + 1) / 64) := by
  unfold encB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  have h1r : ((0 : ℤ) : ℝ) ≤ ((D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h2r : ((4 * x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) : ℤ) : ℝ) ≤
      (((D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x) *
        (D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x) : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h1r h2r
  rw [← tD1_div i]
  unfold vz
  rw [nn_scale]
  apply (le_div_iff₀ hD).2
  rw [div_mul_cancel₀ _ hD0]
  apply le_sqrt_sub (by exact_mod_cast h0) (by positivity)
  · nlinarith [h1r]
  · nlinarith [h2r]

theorem encC_sound {a2 x : ℤ} {i : ℕ} (ha : 0 < a2) (h : encC a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ (1 - ((i : ℝ) + 1) / 64) * (((i : ℝ) / 64) ^ 2 / (vz a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) := by
  unfold encC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  have hR : ((x * (a2 * a2 + tD i * tD i) : ℤ) : ℝ) ≤ (((D - tD (i + 1)) * tD i * tD i : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  have ha' : (0 : ℝ) < a2 := by exact_mod_cast ha
  have hS : (0 : ℝ) < (a2 : ℝ) ^ 2 + (tD i : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  rw [← tD1_div i, ← tD_div i]
  unfold vz
  have e3 : (1 - (tD (i + 1) : ℝ) / D) * (((tD i : ℝ) / D) ^ 2 / (((a2 : ℝ) / D) ^ 2 + ((tD i : ℝ) / D) ^ 2)) =
      ((D : ℝ) - tD (i + 1)) * (tD i : ℝ) ^ 2 / ((a2 : ℝ) ^ 2 + (tD i : ℝ) ^ 2) / D := by
    field_simp
  rw [e3, div_le_div_iff_of_pos_right hD, le_div_iff₀ hS]
  nlinarith [hR]

theorem encBhi_sound {a1 x : ℤ} {i : ℕ} (h : encBhi a1 i x = true) :
    0 < vz x ∧ WDB234SI.nn (vz a1) ((i : ℝ) / 64) ≤ vz x := by
  unfold encBhi at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  refine ⟨vz_pos h0, ?_⟩
  rw [← tD_div i]
  unfold vz
  rw [nn_scale]
  apply div_le_div_of_nonneg_right _ hD.le
  apply sqrt_sub_le (by exact_mod_cast h0.le) (by positivity)
  rcases h1 with h1 | h1
  · left
    have h1r : ((D * D + a1 * a1 - x * x - (a1 * a1 + tD i * tD i) : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; nlinarith [h1r]
  · right
    have h1r : (((D * D + a1 * a1 - x * x - (a1 * a1 + tD i * tD i)) * (D * D + a1 * a1 - x * x - (a1 * a1 + tD i * tD i)) : ℤ) : ℝ) ≤
        ((4 * x * x * (a1 * a1 + tD i * tD i) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; nlinarith [h1r]

theorem encV_sound {a1 a2 x : ℤ} {i : ℕ} (ha : 0 < a2) (h : encV a1 a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ vz a1 ^ 2 / Real.sqrt (vz a2 ^ 2 + (((i : ℝ) + 1) / 64) ^ 2) ^ 3 := by
  unfold encV at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  have hR : ((x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) ^ 3 : ℤ) : ℝ) ≤ ((a1 ^ 4 * D ^ 4 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  rw [← tD1_div i]
  have hS : 0 < vz a2 ^ 2 + ((tD (i + 1) : ℝ) / D) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos (vz_pos ha) 2) (sq_nonneg _)
  set S : ℝ := vz a2 ^ 2 + ((tD (i + 1) : ℝ) / D) ^ 2 with hSdef
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have hss : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  rw [le_div_iff₀ (pow_pos hs 3)]
  have hx := vz_nonneg h0
  have key : (vz x * Real.sqrt S ^ 3) ^ 2 ≤ (vz a1 ^ 2) ^ 2 := by
    have e2 : (vz x * Real.sqrt S ^ 3) ^ 2 = vz x ^ 2 * (Real.sqrt S ^ 2) ^ 3 := by ring
    rw [e2, hss, hSdef]
    unfold vz
    have e4 : ((x : ℝ) / D) ^ 2 * (((a2 : ℝ) / D) ^ 2 + ((tD (i + 1) : ℝ) / D) ^ 2) ^ 3 =
        (x : ℝ) ^ 2 * ((a2 : ℝ) ^ 2 + (tD (i + 1) : ℝ) ^ 2) ^ 3 / (D : ℝ) ^ 8 := by field_simp
    have e5 : (((a1 : ℝ) / D) ^ 2) ^ 2 = (a1 : ℝ) ^ 4 * (D : ℝ) ^ 4 / (D : ℝ) ^ 8 := by field_simp; try ring
    rw [e4, e5]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hR]
  have h3 : 0 ≤ vz x * Real.sqrt S ^ 3 := by positivity
  nlinarith [key, sq_nonneg (vz a1)]

theorem encS_sound {a1 a2 x : ℤ} {i : ℕ} (ha1 : 0 < a1) (h : encS a1 a2 i x = true) :
    0 ≤ vz x ∧ 2 * vz a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz a1 ^ 2) / (vz a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3 ≤ vz x := by
  unfold encS at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  rcases h1 with h1 | h1
  · exact absurd h1 (ne_of_gt ha1)
  have hR : ((2 * a2 * a2 * max 0 (3 * tD (i + 1) * tD (i + 1) - a1 * a1) * D * D * D : ℤ) : ℝ) ≤
      ((x * (a1 * a1 + tD i * tD i) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  rw [← tD1_div i, ← tD_div i]
  unfold vz
  have ha' : (0 : ℝ) < a1 := by exact_mod_cast ha1
  have hS : (0 : ℝ) < (a1 : ℝ) ^ 2 + (tD i : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  set M : ℝ := max 0 (3 * (tD (i + 1) : ℝ) * tD (i + 1) - (a1 : ℝ) * a1) with hM
  have em : max 0 (3 * ((tD (i + 1) : ℝ) / D) ^ 2 - ((a1 : ℝ) / D) ^ 2) = M / (D : ℝ) ^ 2 := by
    rw [show 3 * ((tD (i + 1) : ℝ) / D) ^ 2 - ((a1 : ℝ) / D) ^ 2 = (3 * (tD (i + 1) : ℝ) * tD (i + 1) - (a1 : ℝ) * a1) / (D : ℝ) ^ 2 by
      field_simp; try ring]
    rw [hM, ← max_div_div_right (by positivity), zero_div]
  rw [em]
  have e3 : 2 * ((a2 : ℝ) / D) ^ 2 * (M / (D : ℝ) ^ 2) / (((a1 : ℝ) / D) ^ 2 + ((tD i : ℝ) / D) ^ 2) ^ 3 =
      2 * (a2 : ℝ) ^ 2 * M * (D : ℝ) ^ 2 / ((a1 : ℝ) ^ 2 + (tD i : ℝ) ^ 2) ^ 3 := by
    field_simp
  rw [e3, div_le_div_iff₀ (pow_pos hS 3) hD]
  nlinarith [hR]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma listOK_spec (f : ℕ → ℤ → Bool) : ∀ (xs : List ℤ) (i : ℕ), listOK f i xs = true →
    ∀ j, j < xs.length → f (i + j) (xs.getD j 0) = true
  | [], _, _, j, hj => by simp at hj
  | x :: xs, i, h, j, hj => by
    simp only [listOK, Bool.and_eq_true] at h
    rcases j with _ | j
    · rw [Nat.add_zero, List.getD_cons_zero]; exact h.1
    · have := listOK_spec f xs (i + 1) h.2 j (by simp only [List.length_cons] at hj; omega)
      rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]; exact this

lemma cvec_getD (E : ℤ) (t : TCell) : ∀ (n : ℕ) (j : ℕ) (as bs cs bhs vs : List ℤ),
    as.length = n → bs.length = n → cs.length = n → bhs.length = n → vs.length = n →
    (cvec E t j as bs cs bhs vs).length = n ∧
    ∀ k, k < n → (cvec E t j as bs cs bhs vs).getD k 0 =
      cterm E t (j + k) (as.getD k 0) (bs.getD k 0) (cs.getD k 0) (bhs.getD k 0) (vs.getD k 0)
  | 0, j, as, bs, cs, bhs, vs, ha, _, _, _, _ => by
    rw [List.length_eq_zero_iff] at ha; subst ha
    exact ⟨by simp [cvec], fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, j, a :: as, b :: bs, c :: cs, bh :: bhs, v :: vs, ha, hb, hc, hbh, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb hc hbh hv
    obtain ⟨ih1, ih2⟩ := cvec_getD E t n (j + 1) as bs cs bhs vs ha hb hc hbh hv
    refine ⟨by simp [cvec, ih1], fun k hk => ?_⟩
    rcases k with _ | k
    · simp [cvec]
    · simp only [cvec, List.getD_cons_succ]
      rw [ih2 k (by omega), show j + 1 + k = j + (k + 1) by ring]
  | n + 1, _, [], _, _, _, _, ha, _, _, _, _ => by simp at ha
  | n + 1, _, _ :: _, [], _, _, _, _, hb, _, _, _ => by simp at hb
  | n + 1, _, _ :: _, _ :: _, [], _, _, _, _, hc, _, _ => by simp at hc
  | n + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, hbh, _ => by simp at hbh
  | n + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, hv => by simp at hv

lemma vz_ediv_le (P q : ℤ) (hq : 0 < q) : vz (P / q) ≤ (P : ℝ) / ((q : ℝ) * D) := ediv_le P q hq
lemma le_vz_cdiv (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (cdiv P q) := le_cdiv P q hq

lemma vz_min (u v : ℤ) : vz (min u v) = min (vz u) (vz v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (vz_le h)]
  · rw [min_eq_right h, min_eq_right (vz_le h)]

lemma nn_pos {a T : ℝ} (ha : 0 ≤ a) (hT0 : 0 ≤ T) (hT : T < 1) : 0 < WDB234SI.nn a T := by
  unfold WDB234SI.nn
  have : Real.sqrt (a ^ 2 + T ^ 2) < Real.sqrt (1 + a ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

lemma nn_nonneg {a T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1) : 0 ≤ WDB234SI.nn a T := by
  unfold WDB234SI.nn
  have : Real.sqrt (a ^ 2 + T ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma nn_one (a : ℝ) : WDB234SI.nn a 1 = 0 := by unfold WDB234SI.nn; ring_nf

structure TFacts (c : ACell) (t : TCell) : Prop where
  T1nn : 0 ≤ vz t.T1
  T1lt : vz t.T1 < 1
  T12 : vz t.T1 ≤ vz t.T2
  T2le : vz t.T2 ≤ 1
  T2i : vz t.T2 ≤ (t.T2i : ℝ) / 64
  N1pos : 0 < vz t.N1
  N1up : WDB234SI.nn (vz c.a1) (vz t.T1) ≤ vz t.N1
  N2nn : 0 ≤ vz t.N2
  N2lo : 0 < t.N2 → vz t.N2 ≤ WDB234SI.nn (vz c.a2) (vz t.T2)

theorem nEnc_sound (c : ACell) (t : TCell) (h : nEnc c t = true) : TFacts c t := by
  unfold nEnc at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hT0, hT1⟩, hN1⟩, hN1e⟩, h12⟩, hT2⟩, hT2i⟩, hN2⟩, hN2e⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg hT0, ?_, vz_le h12, ?_, ?_, vz_pos hN1, ?_, vz_nonneg hN2, ?_⟩
  · unfold vz; rw [div_lt_one hD]; exact_mod_cast hT1
  · have := vz_le hT2; rwa [vz_D] at this
  · have hR : ((64 * t.T2 : ℤ) : ℝ) ≤ (((t.T2i : ℤ) * D : ℤ) : ℝ) := by exact_mod_cast hT2i
    push_cast at hR
    unfold vz
    rw [div_le_div_iff₀ hD (by norm_num)]
    linarith
  · unfold vz
    rw [nn_scale]
    apply div_le_div_of_nonneg_right _ hD.le
    apply sqrt_sub_le (by exact_mod_cast hN1.le) (by positivity)
    rcases hN1e with h1 | h1
    · left
      have h1r : ((D * D + c.a1 * c.a1 - t.N1 * t.N1 - (c.a1 * c.a1 + t.T1 * t.T1) : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1r; nlinarith [h1r]
    · right
      have h1r : (((D * D + c.a1 * c.a1 - t.N1 * t.N1 - (c.a1 * c.a1 + t.T1 * t.T1)) *
          (D * D + c.a1 * c.a1 - t.N1 * t.N1 - (c.a1 * c.a1 + t.T1 * t.T1)) : ℤ) : ℝ) ≤
          ((4 * t.N1 * t.N1 * (c.a1 * c.a1 + t.T1 * t.T1) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r; nlinarith [h1r]
  · intro hpos
    rcases hN2e with h0 | ⟨hu, h2⟩
    · exact absurd h0 (ne_of_gt hpos)
    have hur : ((0 : ℤ) : ℝ) ≤ ((D * D + c.a2 * c.a2 - (c.a2 * c.a2 + t.T2 * t.T2) - t.N2 * t.N2 : ℤ) : ℝ) := by
      exact_mod_cast hu
    have h2r : ((4 * t.N2 * t.N2 * (c.a2 * c.a2 + t.T2 * t.T2) : ℤ) : ℝ) ≤
        (((D * D + c.a2 * c.a2 - (c.a2 * c.a2 + t.T2 * t.T2) - t.N2 * t.N2) *
          (D * D + c.a2 * c.a2 - (c.a2 * c.a2 + t.T2 * t.T2) - t.N2 * t.N2) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at hur h2r
    unfold vz
    rw [nn_scale]
    apply (le_div_iff₀ hD).2
    rw [div_mul_cancel₀ _ hD0]
    apply le_sqrt_sub (by exact_mod_cast hN2) (by positivity)
    · nlinarith [hur]
    · nlinarith [h2r]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

noncomputable def cellR (c : ACell) (t : TCell) : WDB234SI.CellR where
  a1 := vz c.a1
  a2 := vz c.a2
  T1 := vz t.T1
  T2 := vz t.T2
  eb := vz c.E
  er := vz (erat c)
  c := fun i => vz ((cvOf c t).getD i 0)
  Aq := vz (aqv c t)
  Mb := vz c.Mb
  Kc := vz (kcv c t)

lemma vz_ediv_nonneg {P q : ℤ} (hP : 0 ≤ P) (hq : 0 < q) : 0 ≤ vz (P / q) := vz_nonneg (Int.ediv_nonneg hP hq.le)

lemma D_posZ' : (0 : ℤ) < D := D_posZ

lemma vz_mulD_le (P Q : ℤ) : vz ((P * Q) / D) ≤ vz P * vz Q := by
  have h := vz_ediv_le (P * Q) D D_posZ
  have e : ((P * Q : ℤ) : ℝ) / ((D : ℝ) * D) = vz P * vz Q := by unfold vz; push_cast; ring
  rw [e] at h; exact h

lemma vz_tD1_le (i : ℕ) (hi : i < 64) : vz (D - tD (i + 1)) = 1 - ((i : ℝ) + 1) / 64 := by
  rw [vz_sub, vz_D, vz_tD]; push_cast; ring

theorem cterm_sound (c : ACell) (t : TCell) (i : ℕ) (hi : i < 64) (ha2 : 0 < c.a2) (ha1 : 0 ≤ c.a1) (hE : 0 ≤ c.E)
    (tf : TFacts c t) {a b cc bh v : ℤ}
    (hA : encA c.a2 i a = true) (hB : encB c.a2 i b = true) (hC : encC c.a2 i cc = true)
    (hBh : encBhi c.a1 i bh = true) (hV : encV c.a1 c.a2 i v = true) :
    0 ≤ vz (cterm c.E t i a b cc bh v) ∧ vz (cterm c.E t i a b cc bh v) ≤ WDB234SI.pc (cellR c t) i := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  obtain ⟨hA0, hA1⟩ := encA_sound ha2 hA
  obtain ⟨hB0, hB1⟩ := encB_sound hB
  obtain ⟨hC0, hC1⟩ := encC_sound ha2 hC
  obtain ⟨hBh0, hBh1⟩ := encBhi_sound hBh
  obtain ⟨hV0, hV1⟩ := encV_sound ha2 hV
  have hα1 : 0 ≤ vz c.a1 := vz_nonneg ha1
  have hnn1 : 0 < WDB234SI.nn (vz c.a1) (vz t.T1) := nn_pos hα1 tf.T1nn tf.T1lt
  have hN1 : WDB234SI.nn (vz c.a1) (vz t.T1) ≤ vz t.N1 := tf.N1up
  have hN1p : 0 < t.N1 := by
    have := tf.N1pos; unfold vz at this; exact_mod_cast (div_pos_iff_of_pos_right hD).1 this
  have hi1 : ((i : ℝ) + 1) / 64 ≤ 1 := by
    have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
    linarith
  have htr0 : 0 ≤ 1 - ((i : ℝ) + 1) / 64 := by linarith
  have htl0 : (0 : ℝ) ≤ (i : ℝ) / 64 := by positivity
  have htl1 : (i : ℝ) / 64 ≤ 1 := by
    have : (i : ℝ) ≤ 64 := by exact_mod_cast hi.le
    linarith
  -- term 1
  set m : ℤ := min D ((b * D) / t.N1) with hm
  have hbD0 : 0 ≤ (b * D) / t.N1 := Int.ediv_nonneg (mul_nonneg (by
      unfold encB at hB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact hB.1) D_posZ.le) hN1p.le
  have hm0 : 0 ≤ m := le_min D_posZ.le hbD0
  have hmR : vz m ≤ min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) := by
    rw [hm, vz_min, vz_D]
    apply min_le_min_left
    have h1 := vz_ediv_le (b * D) t.N1 hN1p
    have e : ((b * D : ℤ) : ℝ) / ((t.N1 : ℝ) * D) = vz b / vz t.N1 := by unfold vz; push_cast; field_simp
    rw [e] at h1
    refine le_trans h1 (le_trans (div_le_div_of_nonneg_left hB0 hnn1 hN1) ?_)
    exact div_le_div_of_nonneg_right hB1 hnn1.le
  have ha0 : 0 ≤ a := by unfold encA at hA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; exact hA.1
  have hT1k0 : 0 ≤ (60 * a * m) / (31 * D) := Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hm0) (by linarith [D_posZ])
  have hT1k : vz ((60 * a * m) / (31 * D)) ≤
      2 * (30 / 31) * ((i : ℝ) / 64 / Real.sqrt (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) *
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) := by
    have h1 := vz_ediv_le (60 * a * m) (31 * D) (by linarith [D_posZ])
    have e : ((60 * a * m : ℤ) : ℝ) / (((31 * D : ℤ) : ℝ) * D) = 2 * (30 / 31) * vz a * vz m := by
      unfold vz; push_cast; field_simp; try ring
    rw [e] at h1
    refine le_trans h1 ?_
    have hvm0 : 0 ≤ vz m := vz_nonneg hm0
    have : vz a * vz m ≤ ((i : ℝ) / 64 / Real.sqrt (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) *
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) :=
      mul_le_mul hA1 hmR hvm0 (le_trans hA0 hA1)
    nlinarith
  -- term 2 pieces
  have hc0 : 0 ≤ cc := by unfold encC at hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; exact hC.1
  have hC2k0 : 0 ≤ (cc * D) / t.N1 := Int.ediv_nonneg (mul_nonneg hc0 D_posZ.le) hN1p.le
  have hC2k : vz ((cc * D) / t.N1) ≤ (1 - ((i : ℝ) + 1) / 64) * (((i : ℝ) / 64) ^ 2 / (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) /
      WDB234SI.nn (vz c.a1) (vz t.T1) := by
    have h1 := vz_ediv_le (cc * D) t.N1 hN1p
    have e : ((cc * D : ℤ) : ℝ) / ((t.N1 : ℝ) * D) = vz cc / vz t.N1 := by unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans h1 (le_trans (div_le_div_of_nonneg_left hC0 hnn1 hN1) (div_le_div_of_nonneg_right hC1 hnn1.le))
  have hgainR0 : 0 ≤ WDB234SI.gainR (cellR c t) i := by
    unfold WDB234SI.gainR
    apply mul_nonneg (mul_nonneg (le_max_left _ _) htr0)
    exact div_nonneg (sq_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hv0 : 0 ≤ v := by unfold encV at hV; simp only [Bool.and_eq_true, decide_eq_true_eq] at hV; exact hV.1
  have hgain : 0 ≤ gain c.E t.N2 bh v i ∧
      vz (gain c.E t.N2 bh v i) ≤ (if vz t.T2 < 1 then WDB234SI.gainR (cellR c t) i else 0) := by
    unfold gain
    simp only
    split_ifs with hg hT2
    · obtain ⟨hN2p, hf⟩ := hg
      set f : ℤ := D - cdiv ((2 * D + c.E) * bh) (2 * t.N2) with hfdef
      have htD : 0 ≤ D - tD (i + 1) := by
        have h := vz_tD1_le i hi
        have : 0 ≤ vz (D - tD (i + 1)) := by rw [h]; exact htr0
        unfold vz at this; exact_mod_cast (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by
          exfalso; have := h.2; linarith [D_pos])
      have hF10 : 0 ≤ f * (D - tD (i + 1)) / D := Int.ediv_nonneg (mul_nonneg hf.le htD) D_posZ.le
      refine ⟨Int.ediv_nonneg (mul_nonneg hF10 hv0) D_posZ.le, ?_⟩
      have hF1 : vz (f * (D - tD (i + 1)) / D) ≤ vz f * (1 - ((i : ℝ) + 1) / 64) := by
        have := vz_mulD_le f (D - tD (i + 1)); rwa [vz_tD1_le i hi] at this
      have hG := vz_mulD_le (f * (D - tD (i + 1)) / D) v
      have hN2v : 0 < vz t.N2 := vz_pos hN2p
      have hnn2 : vz t.N2 ≤ WDB234SI.nn (vz c.a2) (vz t.T2) := tf.N2lo hN2p
      have hfR : vz f ≤ 1 - (1 + vz c.E / 2) * WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) / WDB234SI.nn (vz c.a2) (vz t.T2) := by
        have h1 := le_vz_cdiv ((2 * D + c.E) * bh) (2 * t.N2) (by linarith)
        have e : (((2 * D + c.E) * bh : ℤ) : ℝ) / (((2 * t.N2 : ℤ) : ℝ) * D) = (1 + vz c.E / 2) * vz bh / vz t.N2 := by
          unfold vz; push_cast; field_simp; try ring
        rw [e] at h1
        have hnn1t : 0 ≤ WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) := nn_nonneg htl0 htl1
        have hE2 : 0 ≤ 1 + vz c.E / 2 := by have := vz_nonneg hE; linarith
        have h2 : (1 + vz c.E / 2) * WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) / WDB234SI.nn (vz c.a2) (vz t.T2) ≤
            (1 + vz c.E / 2) * vz bh / vz t.N2 := by
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hE2
          exact le_trans (div_le_div_of_nonneg_left hnn1t hN2v hnn2) (div_le_div_of_nonneg_right hBh1 hN2v.le)
        have e2 : vz f = 1 - vz (cdiv ((2 * D + c.E) * bh) (2 * t.N2)) := by rw [hfdef, vz_sub, vz_D]
        rw [e2]; linarith
      have hfpos : 0 < vz f := vz_pos hf
      unfold WDB234SI.gainR
      simp only [cellR]
      calc vz ((f * (D - tD (i + 1)) / D * v) / D) ≤ vz (f * (D - tD (i + 1)) / D) * vz v := hG
        _ ≤ (vz f * (1 - ((i : ℝ) + 1) / 64)) * vz v := mul_le_mul_of_nonneg_right hF1 (vz_nonneg hv0)
        _ ≤ (max 0 (1 - (1 + vz c.E / 2) * WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) / WDB234SI.nn (vz c.a2) (vz t.T2)) *
              (1 - ((i : ℝ) + 1) / 64)) * (vz c.a1 ^ 2 / Real.sqrt (vz c.a2 ^ 2 + (((i : ℝ) + 1) / 64) ^ 2) ^ 3) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (le_trans hfR (le_max_right _ _)) htr0) hV1 (vz_nonneg hv0)
          exact mul_nonneg (le_max_left _ _) htr0
    · -- gain branch taken but T2 = 1: impossible
      exfalso
      obtain ⟨hN2p, _⟩ := hg
      have hT2 : vz t.T2 = 1 := le_antisymm tf.T2le (not_lt.1 hT2)
      have := lt_of_lt_of_le (vz_pos hN2p) (tf.N2lo hN2p)
      rw [hT2, nn_one] at this; exact lt_irrefl _ this
    · exact ⟨le_rfl, by simp only [vz, Int.cast_zero, zero_div]; exact hgainR0⟩
    · exact ⟨le_rfl, by simp [vz]⟩
  -- assemble
  set GR : ℝ := (if vz t.T2 < 1 then WDB234SI.gainR (cellR c t) i else 0) with hGR
  set T1r : ℝ := 2 * (30 / 31) * ((i : ℝ) / 64 / Real.sqrt (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) *
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) with hT1r
  set C2r : ℝ := (1 - ((i : ℝ) + 1) / 64) * (((i : ℝ) / 64) ^ 2 / (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) /
      WDB234SI.nn (vz c.a1) (vz t.T1) with hC2r
  have hpc : WDB234SI.pc (cellR c t) i = T1r + (if vz t.T2 ≤ (i : ℝ) / 64 then C2r + GR else 0) := rfl
  have hck : cterm c.E t i a b cc bh v = (60 * a * m) / (31 * D) +
      (if t.T2i ≤ i then (cc * D) / t.N1 + gain c.E t.N2 bh v i else 0) := rfl
  have hGR0 : 0 ≤ GR := by rw [hGR]; split_ifs; exacts [hgainR0, le_rfl]
  have hC2r0 : 0 ≤ C2r := div_nonneg (mul_nonneg htr0 (div_nonneg (sq_nonneg _) (by positivity))) hnn1.le
  have hz : vz (0 : ℤ) = 0 := by simp [vz]
  rw [hpc, hck, vz_add]
  have hT1v := vz_nonneg hT1k0
  by_cases hk : t.T2i ≤ i
  · have hr : vz t.T2 ≤ (i : ℝ) / 64 := by
      refine le_trans tf.T2i ?_
      have : (t.T2i : ℝ) ≤ i := by exact_mod_cast hk
      linarith
    rw [if_pos hk, if_pos hr, vz_add]
    have hC2v := vz_nonneg hC2k0
    have hg0 := vz_nonneg hgain.1
    have hg1 := hgain.2
    constructor <;> linarith
  · rw [if_neg hk, hz]
    have hr0 : 0 ≤ (if vz t.T2 ≤ (i : ℝ) / 64 then C2r + GR else 0) := by
      split_ifs; exacts [add_nonneg hC2r0 hGR0, le_rfl]
    constructor <;> linarith

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

structure AFacts (c : ACell) : Prop where
  a1nn : 0 ≤ c.a1
  a2pos : 0 < c.a2
  a12 : c.a1 ≤ c.a2
  a2half : 2 * c.a2 ≤ D
  E0 : 0 ≤ c.E
  Ecase : D ≤ 30 * c.E ∨ 2025 * c.a2 ^ 4 ≤ 208 * c.E ^ 3 * D
  R0 : 0 ≤ c.R
  Rcase : 2025 * c.a2 * D * D ≤ 208 * c.R ^ 3
  c2hi0 : 0 ≤ c.c2hi
  c2hi : D * D + c.a2 * c.a2 ≤ c.c2hi * c.c2hi
  c1lo0 : 0 < c.c1lo
  c1lo : c.c1lo * c.c1lo ≤ D * D + c.a1 * c.a1
  c1hi0 : 0 ≤ c.c1hi
  c1hi : D * D + c.a1 * c.a1 ≤ c.c1hi * c.c1hi
  Mb : cdiv (D * D) c.c1lo - (30 * (c.a1 - c.a1 * c.a1 / D)) / 31 + cdiv (c.a2 * c.a2) (1860 * D) + 1 ≤ c.Mb
  lens : c.A.length = 64 ∧ c.B.length = 64 ∧ c.C.length = 64 ∧ c.S2.length = 64 ∧ c.Bhi.length = 64 ∧ c.Vlo.length = 64
  encs : listOK (encA c.a2) 0 c.A = true ∧ listOK (encB c.a2) 0 c.B = true ∧ listOK (encC c.a2) 0 c.C = true ∧
    listOK (encS c.a1 c.a2) 0 c.S2 = true ∧ listOK (encBhi c.a1) 0 c.Bhi = true ∧ listOK (encV c.a1 c.a2) 0 c.Vlo = true

theorem aEnc_facts (c : ACell) (h : aEnc c = true) : AFacts c := by
  unfold aEnc at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, hE⟩, hEc⟩,
    hR⟩, hRc⟩, hc20⟩, hc2⟩, hc10⟩, hc1⟩, hc1h0⟩, hc1h⟩, hMb⟩ := h
  exact ⟨h1, h2, h3, h4, hE, hEc, hR, hRc, hc20, hc2, hc10, hc1, hc1h0, hc1h, hMb, ⟨l1, l2, l3, l4, l5, l6⟩,
    ⟨e1, e2, e3, e4, e5, e6⟩⟩

lemma vz_one_D : vz 1 = 1 / D := by unfold vz; push_cast; rfl

lemma sqrt1_le {p h : ℤ} (h0 : 0 ≤ h) (hh : D * D + p * p ≤ h * h) : Real.sqrt (1 + vz p ^ 2) ≤ vz h := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hr : ((D * D + p * p : ℤ) : ℝ) ≤ ((h * h : ℤ) : ℝ) := by exact_mod_cast hh
  push_cast at hr
  have e : 1 + vz p ^ 2 = ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
    unfold vz; rw [div_pow, add_div, div_self (pow_ne_zero 2 hD0)]
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]
  unfold vz
  apply div_le_div_of_nonneg_right _ hD.le
  have h0' : (0 : ℝ) ≤ h := by exact_mod_cast h0
  calc Real.sqrt ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) ≤ Real.sqrt ((h : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr])
    _ = h := Real.sqrt_sq h0'

lemma le_sqrt1 {p l : ℤ} (h0 : 0 < l) (hl : l * l ≤ D * D + p * p) : vz l ≤ Real.sqrt (1 + vz p ^ 2) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hr : ((l * l : ℤ) : ℝ) ≤ ((D * D + p * p : ℤ) : ℝ) := by exact_mod_cast hl
  push_cast at hr
  have e : 1 + vz p ^ 2 = ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
    unfold vz; rw [div_pow, add_div, div_self (pow_ne_zero 2 hD0)]
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]
  unfold vz
  apply div_le_div_of_nonneg_right _ hD.le
  have h0' : (0 : ℝ) ≤ l := by exact_mod_cast h0.le
  calc (l : ℝ) = Real.sqrt ((l : ℝ) ^ 2) := (Real.sqrt_sq h0').symm
    _ ≤ Real.sqrt ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr])

theorem qbar_le (c : ACell) (t : TCell) (af : AFacts c) (_hT : 0 ≤ vz t.T1) : WDB234SI.qbar (cellR c t) ≤ vz (qbar c t) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  unfold WDB234SI.qbar qbar
  simp only [cellR]
  rw [vz_add, vz_add, vz_D]
  have hq : 0 < 2 * (c.a2 * c.a2 + t.T1 * t.T1) := by
    have := mul_pos af.a2pos af.a2pos; nlinarith [mul_self_nonneg t.T1]
  have h1 := le_vz_cdiv (c.E * c.a2 * c.a2) (2 * (c.a2 * c.a2 + t.T1 * t.T1)) hq
  have e : ((c.E * c.a2 * c.a2 : ℤ) : ℝ) / (((2 * (c.a2 * c.a2 + t.T1 * t.T1) : ℤ) : ℝ) * D) =
      vz c.E / 2 * (vz c.a2 ^ 2 / (vz c.a2 ^ 2 + vz t.T1 ^ 2)) := by
    have ha : (0 : ℝ) < c.a2 := by exact_mod_cast af.a2pos
    have hs : (0 : ℝ) < (c.a2 : ℝ) * c.a2 + (t.T1 : ℝ) * t.T1 := by nlinarith [sq_nonneg (t.T1 : ℝ)]
    unfold vz; push_cast; field_simp; try ring
  rw [e] at h1
  have h2 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
  linarith

lemma qbar_nonneg (c : ACell) (t : TCell) (af : AFacts c) : 0 ≤ WDB234SI.qbar (cellR c t) := by
  unfold WDB234SI.qbar; simp only [cellR]
  have h1 := vz_nonneg af.E0
  have h2 : 0 ≤ vz c.a2 ^ 2 / (vz c.a2 ^ 2 + vz t.T1 ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  exact add_nonneg zero_le_one (mul_nonneg (by linarith) h2)

theorem aq_sound (c : ACell) (t : TCell) (af : AFacts c) (hT : 0 ≤ vz t.T1) :
    WDB234SI.qbar (cellR c t) * (1 + (cellR c t).eb / 2) ≤ (cellR c t).Aq := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  change WDB234SI.qbar (cellR c t) * (1 + vz c.E / 2) ≤ vz (aqv c t)
  unfold aqv
  rw [vz_add]
  have h1 := le_vz_cdiv (qbar c t * (2 * D + c.E)) (2 * D) (by linarith [D_posZ])
  have e : ((qbar c t * (2 * D + c.E) : ℤ) : ℝ) / (((2 * D : ℤ) : ℝ) * D) = vz (qbar c t) * (1 + vz c.E / 2) := by
    unfold vz; push_cast; field_simp; try ring
  rw [e] at h1
  have hq := qbar_le c t af hT
  have hq0 := qbar_nonneg c t af
  have hE2 : 0 ≤ 1 + vz c.E / 2 := by have := vz_nonneg af.E0; linarith
  have h2 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
  have h3 : WDB234SI.qbar (cellR c t) * (1 + vz c.E / 2) ≤ vz (qbar c t) * (1 + vz c.E / 2) :=
    mul_le_mul_of_nonneg_right hq hE2
  linarith

theorem mb_sound (c : ACell) (t : TCell) (af : AFacts c) :
    1 / Real.sqrt (1 + (cellR c t).a1 ^ 2) - 30 / 31 * ((cellR c t).a1 - (cellR c t).a1 ^ 2) + (cellR c t).a2 ^ 2 / 1860
      ≤ (cellR c t).Mb := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  simp only [cellR]
  have hM := vz_le af.Mb
  rw [vz_add, vz_add, vz_sub] at hM
  -- term 1
  have hs := le_sqrt1 af.c1lo0 af.c1lo
  have hl0 : 0 < vz c.c1lo := vz_pos af.c1lo0
  have t1 : 1 / Real.sqrt (1 + vz c.a1 ^ 2) ≤ vz (cdiv (D * D) c.c1lo) := by
    have h1 := le_vz_cdiv (D * D) c.c1lo af.c1lo0
    have e : ((D * D : ℤ) : ℝ) / ((c.c1lo : ℝ) * D) = 1 / vz c.c1lo := by unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans (one_div_le_one_div_of_le hl0 hs) h1
  -- term 2: ⌊30 (a1 − ⌊a1²/D⌋)/31⌋ ≤ (30/31)(a1 − a1²/D) + 30/31   (scale D)
  have t2 : vz ((30 * (c.a1 - c.a1 * c.a1 / D)) / 31) ≤ 30 / 31 * (vz c.a1 - vz c.a1 ^ 2) + vz 1 := by
    have hf1 : (((30 * (c.a1 - c.a1 * c.a1 / D)) / 31 : ℤ) : ℝ) * 31 ≤ ((30 * (c.a1 - c.a1 * c.a1 / D) : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le _ (by norm_num)
    have hf2 : ((c.a1 * c.a1 : ℤ) : ℝ) < (((c.a1 * c.a1 / D) : ℤ) + 1 : ℝ) * D := by
      exact_mod_cast Int.lt_ediv_add_one_mul_self (c.a1 * c.a1) D_posZ
    push_cast at hf1 hf2
    unfold vz
    rw [div_pow]
    have e : 30 / 31 * ((c.a1 : ℝ) / D - (c.a1 : ℝ) ^ 2 / (D : ℝ) ^ 2) + ((1 : ℤ) : ℝ) / D =
        (30 * ((c.a1 : ℝ) * D - (c.a1 : ℝ) ^ 2) + 31 * D) / (31 * (D : ℝ) ^ 2) := by field_simp; try ring
    rw [e, div_le_div_iff₀ hD (mul_pos (by norm_num) (pow_pos hD 2))]
    nlinarith [hf1, hf2]
  -- term 3
  have t3 : vz c.a2 ^ 2 / 1860 ≤ vz (cdiv (c.a2 * c.a2) (1860 * D)) := by
    have h1 := le_vz_cdiv (c.a2 * c.a2) (1860 * D) (by linarith [D_posZ])
    have e : ((c.a2 * c.a2 : ℤ) : ℝ) / (((1860 * D : ℤ) : ℝ) * D) = vz c.a2 ^ 2 / 1860 := by
      unfold vz; push_cast; field_simp; try ring
    rwa [e] at h1
  linarith

theorem eps_sound (c : ACell) (t : TCell) (af : AFacts c) :
    0 ≤ (cellR c t).eb ∧ (1 / 30 ≤ (cellR c t).eb ∨ 2025 * (cellR c t).a2 ^ 4 ≤ 208 * (cellR c t).eb ^ 3) ∧
    0 ≤ (cellR c t).er ∧ (2025 * (cellR c t).a2 ≤ 208 * (cellR c t).er ^ 3 ∨ (0 < (cellR c t).a1 ∧ 1 ≤ 30 * (cellR c t).a1 * (cellR c t).er)) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  simp only [cellR]
  refine ⟨vz_nonneg af.E0, ?_, ?_, ?_⟩
  · rcases af.Ecase with h | h
    · left
      have hr : ((D : ℤ) : ℝ) ≤ ((30 * c.E : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hr
      unfold vz; rw [le_div_iff₀ hD]; linarith
    · right
      have hr : ((2025 * c.a2 ^ 4 : ℤ) : ℝ) ≤ ((208 * c.E ^ 3 * D : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hr
      unfold vz
      rw [div_pow, div_pow, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (pow_pos hD 4) (pow_pos hD 3)]
      nlinarith [hr, pow_pos hD 3]
  · unfold erat; split_ifs
    · exact vz_nonneg af.R0
    · rename_i ha
      have ha1 : 0 < c.a1 := lt_of_le_of_ne af.a1nn (Ne.symm ha)
      have hq : (0 : ℤ) < 30 * c.a1 := by linarith
      rw [vz_min]
      refine le_min (vz_nonneg af.R0) (le_trans ?_ (le_vz_cdiv (D * D) (30 * c.a1) hq))
      exact div_nonneg (by push_cast; exact mul_self_nonneg _) (mul_nonneg (by exact_mod_cast hq.le) D_pos.le)
  · have hRr : 2025 * vz c.a2 ≤ 208 * vz c.R ^ 3 := by
      have hr : ((2025 * c.a2 * D * D : ℤ) : ℝ) ≤ ((208 * c.R ^ 3 : ℤ) : ℝ) := by exact_mod_cast af.Rcase
      push_cast at hr
      unfold vz
      rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hD (pow_pos hD 3)]
      nlinarith [hr]
    unfold erat; split_ifs with ha
    · left; exact hRr
    · rw [vz_min]
      rcases le_total c.R (cdiv (D * D) (30 * c.a1)) with hm | hm
      · left; rw [min_eq_left (vz_le hm)]; exact hRr
      · right
        have ha1 : 0 < c.a1 := lt_of_le_of_ne af.a1nn (Ne.symm ha)
        refine ⟨vz_pos ha1, ?_⟩
        rw [min_eq_right (vz_le hm)]
        have h1 := le_vz_cdiv (D * D) (30 * c.a1) (by linarith [ha1])
        have e : ((D * D : ℤ) : ℝ) / (((30 * c.a1 : ℤ) : ℝ) * D) = 1 / (30 * vz c.a1) := by
          unfold vz; push_cast; field_simp
        rw [e] at h1
        have h30 : 0 < 30 * vz c.a1 := by have := vz_pos ha1; linarith
        calc (1 : ℝ) = 30 * vz c.a1 * (1 / (30 * vz c.a1)) := (mul_one_div_cancel h30.ne').symm
          _ ≤ 30 * vz c.a1 * vz (cdiv (D * D) (30 * c.a1)) := mul_le_mul_of_nonneg_left h1 h30.le

lemma kplus_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : WDB234SI.kplus x ≤ WDB234SI.kplus y := by
  unfold WDB234SI.kplus
  have hs0 : 0 ≤ Real.sqrt (x ^ 2 + 4) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hxs : x ≤ Real.sqrt (x ^ 2 + 4) := by
    have := Real.abs_le_sqrt (show x ^ 2 ≤ x ^ 2 + 4 by linarith)
    exact le_trans (le_abs_self x) this
  have h : y ^ 2 + 4 ≤ (Real.sqrt (x ^ 2 + 4) + (y - x)) ^ 2 := by nlinarith
  have h2 : Real.sqrt (y ^ 2 + 4) ≤ Real.sqrt (x ^ 2 + 4) + (y - x) := by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by linarith)] at this
  linarith

lemma sqLo_sq (n : ℕ) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp

lemma sqLo_le_sqrt (n : ℕ) : (sqLo n : ℝ) ≤ Real.sqrt n := by
  have h : ((sqLo n * sqLo n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast sqLo_sq n
  push_cast at h
  calc (sqLo n : ℝ) = Real.sqrt ((sqLo n : ℝ) * sqLo n) := (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h

theorem kap_spec {a2 : ℤ} (ha : 0 < a2) (g : ℕ) :
    WDB234SI.kplus (vz a2 * ((14 + 2 * (g : ℝ)) / 4)) ≤ vz (kap a2 g) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  set x : ℤ := cdiv (a2 * (14 + 2 * (g : ℤ))) 4 with hxdef
  have hxR : vz a2 * ((14 + 2 * (g : ℝ)) / 4) ≤ vz x := by
    have h1 := le_vz_cdiv (a2 * (14 + 2 * (g : ℤ))) 4 (by norm_num)
    have e : ((a2 * (14 + 2 * (g : ℤ)) : ℤ) : ℝ) / (((4 : ℤ) : ℝ) * D) = vz a2 * ((14 + 2 * (g : ℝ)) / 4) := by
      unfold vz; push_cast; field_simp
    rw [e] at h1; exact h1
  have ha0 : 0 ≤ vz a2 := vz_nonneg ha.le
  have harg0 : 0 ≤ vz a2 * ((14 + 2 * (g : ℝ)) / 4) := mul_nonneg ha0 (by positivity)
  refine le_trans (kplus_mono harg0 hxR) ?_
  have hx0 : (0 : ℝ) ≤ x := by
    have := le_trans harg0 hxR; unfold vz at this; exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
  set n : ℤ := x * x + 4 * D * D with hn
  have hn0 : 0 ≤ n := by nlinarith [mul_self_nonneg x, mul_self_nonneg D]
  have hnR : ((n.toNat : ℕ) : ℝ) = (x : ℝ) ^ 2 + 4 * (D : ℝ) ^ 2 := by
    have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    have h2 : (((n.toNat : ℕ) : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by rw [this]
    rw [Int.cast_natCast] at h2
    rw [h2, hn]; push_cast; ring
  have hsq := sqLo_le_sqrt n.toNat
  rw [hnR] at hsq
  have hs : Real.sqrt ((x : ℝ) ^ 2 + 4 * (D : ℝ) ^ 2) = (D : ℝ) * Real.sqrt (vz x ^ 2 + 4) := by
    rw [show (x : ℝ) ^ 2 + 4 * (D : ℝ) ^ 2 = (D : ℝ) ^ 2 * (vz x ^ 2 + 4) by unfold vz; field_simp; try ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  rw [hs] at hsq
  have hk : vz (kap a2 g) = ((x : ℝ) + 2 * D - (sqLo n.toNat : ℝ) + 1) / D := by
    unfold vz kap; push_cast; rfl
  rw [hk]
  unfold WDB234SI.kplus
  rw [le_div_iff₀ hD]
  have e2 : vz x * D = x := by unfold vz; field_simp
  nlinarith [hsq, e2]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma mfac_sound (c : ACell) (t : TCell) (tf : TFacts c t) (ha1 : 0 ≤ c.a1) {b : ℤ} {i : ℕ} (hB : encB c.a2 i b = true) :
    0 ≤ vz (min D ((b * D) / t.N1)) ∧
    vz (min D ((b * D) / t.N1)) ≤ min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  obtain ⟨hB0, hB1⟩ := encB_sound hB
  have hnn1 : 0 < WDB234SI.nn (vz c.a1) (vz t.T1) := nn_pos (vz_nonneg ha1) tf.T1nn tf.T1lt
  have hN1p : 0 < t.N1 := by
    have := tf.N1pos; unfold vz at this; exact_mod_cast (div_pos_iff_of_pos_right hD).1 this
  have hb0 : 0 ≤ b := by unfold encB at hB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact hB.1
  have hbD0 : 0 ≤ (b * D) / t.N1 := Int.ediv_nonneg (mul_nonneg hb0 D_posZ.le) hN1p.le
  refine ⟨vz_nonneg (le_min D_posZ.le hbD0), ?_⟩
  rw [vz_min, vz_D]
  apply min_le_min_left
  have h1 := vz_ediv_le (b * D) t.N1 hN1p
  have e : ((b * D : ℤ) : ℝ) / ((t.N1 : ℝ) * D) = vz b / vz t.N1 := by unfold vz; push_cast; field_simp
  rw [e] at h1
  exact le_trans h1 (le_trans (div_le_div_of_nonneg_left hB0 hnn1 tf.N1up) (div_le_div_of_nonneg_right hB1 hnn1.le))

lemma xups_sum (qn N1 : ℤ) : ∀ (n j : ℕ) (bs ss : List ℤ), bs.length = n → ss.length = n →
    xups qn N1 j bs ss = ∑ k ∈ Finset.range n, xterm qn N1 (j + k) (bs.getD k 0) (ss.getD k 0)
  | 0, j, bs, ss, hb, _ => by
    rw [List.length_eq_zero_iff] at hb; subst hb; simp [xups]
  | n + 1, j, b :: bs, s :: ss, hb, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hs
    rw [Finset.sum_range_succ', xups, xups_sum qn N1 n (j + 1) bs ss hb hs]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have hs : ∑ k ∈ Finset.range n, xterm qn N1 (j + 1 + k) (bs.getD k 0) (ss.getD k 0) =
        ∑ k ∈ Finset.range n, xterm qn N1 (j + (k + 1)) (bs.getD k 0) (ss.getD k 0) :=
      Finset.sum_congr rfl (fun k _ => by rw [show j + 1 + k = j + (k + 1) by ring])
    rw [hs, add_comm]
  | n + 1, _, [], _, hb, _ => by simp at hb
  | n + 1, _, _ :: _, [], _, hs => by simp at hs

lemma sqrt3_le : Real.sqrt 3 / 2 ≤ 866100 / 1000000 := by
  have h := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ (17322 / 10000) ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h
  linarith

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma vz_cdiv_ge (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (cdiv P q) := le_vz_cdiv P q hq

lemma n0_le (c : ACell) (af : AFacts c) : WDB234SI.nn (vz c.a1) 0 ≤ vz (c.c1hi - c.a1) := by
  have h := sqrt1_le af.c1hi0 af.c1hi
  unfold WDB234SI.nn
  rw [vz_sub, show vz c.a1 ^ 2 + (0 : ℝ) ^ 2 = vz c.a1 ^ 2 by ring, Real.sqrt_sq (vz_nonneg af.a1nn)]
  linarith

lemma xterm_sound (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t) (i : ℕ) (hi : i < 64) (ha1 : 0 < c.a1)
    {qn b s : ℤ} (hqn : WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 ≤ vz qn)
    (hB : encB c.a2 i b = true) (hS : encS c.a1 c.a2 i s = true) :
    (WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 -
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64)) *
      (2 * vz c.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz c.a1 ^ 2) / (vz c.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)
      ≤ (xterm qn t.N1 i b s : ℝ) / ((D : ℝ) * D) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  obtain ⟨hm0, hm1⟩ := mfac_sound c t tf af.a1nn hB
  obtain ⟨hB0, hB1⟩ := encB_sound hB
  obtain ⟨hS0, hS1⟩ := encS_sound ha1 hS
  have hi1 : ((i : ℝ) + 1) / 64 ≤ 1 := by
    have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
    linarith
  have htr0 : 0 ≤ 1 - ((i : ℝ) + 1) / 64 := by linarith
  set m : ℤ := min D ((b * D) / t.N1) with hm
  set F : ℤ := m * (D - tD (i + 1)) / D with hF
  set X : ℤ := qn - (F * b) / D + 1 with hX
  have hF1 : vz F ≤ vz m * (1 - ((i : ℝ) + 1) / 64) := by
    have := vz_mulD_le m (D - tD (i + 1)); rwa [vz_tD1_le i hi] at this
  have hFb : vz ((F * b) / D) ≤ vz m * (1 - ((i : ℝ) + 1) / 64) * vz b := by
    exact le_trans (vz_mulD_le F b) (mul_le_mul_of_nonneg_right hF1 hB0)
  have hXr : WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 -
      min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
        WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) ≤ vz X := by
    rw [hX, vz_add, vz_sub]
    have h1 : vz m * (1 - ((i : ℝ) + 1) / 64) * vz b ≤
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm1 htr0) hB1 hB0 (mul_nonneg (le_trans hm0 hm1) htr0)
    have h2 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
    linarith
  have hS2 : (0 : ℝ) ≤ 2 * vz c.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz c.a1 ^ 2) / (vz c.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3 := by
    apply div_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (by positivity)
  have e : (xterm qn t.N1 i b s : ℝ) / ((D : ℝ) * D) = vz (max 0 X) * vz s := by
    unfold xterm vz; rw [Int.cast_mul, div_mul_div_comm]
  rw [e]
  have hmx : vz X ≤ vz (max 0 X) := vz_le (le_max_right _ _)
  have hmx0 : 0 ≤ vz (max 0 X) := vz_nonneg (le_max_left _ _)
  calc _ ≤ max 0 (WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 -
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64)) *
      (2 * vz c.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz c.a1 ^ 2) / (vz c.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hS2
    _ ≤ vz (max 0 X) * vz s := mul_le_mul (max_le hmx0 (le_trans hXr hmx)) hS1 hS2 hmx0

theorem kc_sound (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t) :
    (cellR c t).eb / 2 * (WDB234SI.qbar (cellR c t) * WDB234SI.nn (cellR c t).a1 0 * (5 / 1000 + 4 * (cellR c t).a2 ^ 2) +
      (if 0 < (cellR c t).a1 then min (WDB234SI.dxScal (cellR c t)) (WDB234SI.dxPiece (cellR c t)) else WDB234SI.dxScal (cellR c t)))
      ≤ (cellR c t).Kc := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hDz := D_posZ
  have hQ := qbar_le c t af tf.T1nn
  have hQ0 := qbar_nonneg c t af
  set Q := WDB234SI.qbar (cellR c t) with hQdef
  have hnn0 := n0_le c af
  have hnn00 : 0 ≤ WDB234SI.nn (vz c.a1) 0 := nn_nonneg le_rfl zero_le_one
  -- qn
  have hqn : Q * WDB234SI.nn (vz c.a1) 0 ≤ vz (cdiv (qbar c t * (c.c1hi - c.a1)) D) := by
    have h1 := vz_cdiv_ge (qbar c t * (c.c1hi - c.a1)) D hDz
    have e : ((qbar c t * (c.c1hi - c.a1) : ℤ) : ℝ) / ((D : ℝ) * D) = vz (qbar c t) * vz (c.c1hi - c.a1) := by
      unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans (mul_le_mul hQ hnn0 hnn00 (le_trans hQ0 hQ)) h1
  -- W
  have hW : 5 / 1000 + 4 * vz c.a2 ^ 2 ≤ vz (cdiv (5 * D) 1000 + cdiv (4 * c.a2 * c.a2) D) := by
    rw [vz_add]
    have h1 := vz_cdiv_ge (5 * D) 1000 (by norm_num)
    have h2 := vz_cdiv_ge (4 * c.a2 * c.a2) D hDz
    have e1 : ((5 * D : ℤ) : ℝ) / (((1000 : ℤ) : ℝ) * D) = 5 / 1000 := by push_cast; field_simp
    have e2 : ((4 * c.a2 * c.a2 : ℤ) : ℝ) / ((D : ℝ) * D) = 4 * vz c.a2 ^ 2 := by unfold vz; push_cast; field_simp; try ring
    rw [e1] at h1; rw [e2] at h2
    linarith
  have hW0 : 0 ≤ 5 / 1000 + 4 * vz c.a2 ^ 2 := by positivity
  set qn := cdiv (qbar c t * (c.c1hi - c.a1)) D with hqndef
  set W := cdiv (5 * D) 1000 + cdiv (4 * c.a2 * c.a2) D with hWdef
  have hP1 : Q * WDB234SI.nn (vz c.a1) 0 * (5 / 1000 + 4 * vz c.a2 ^ 2) ≤ vz (cdiv (qn * W) D) := by
    have h1 := vz_cdiv_ge (qn * W) D hDz
    have e : ((qn * W : ℤ) : ℝ) / ((D : ℝ) * D) = vz qn * vz W := by unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans (mul_le_mul hqn hW hW0 (le_trans (mul_nonneg hQ0 hnn00) hqn)) h1
  -- x1 and dxScal
  have her0 : 0 ≤ vz (erat c) := (eps_sound c t af).2.2.1
  have hx1 : Q * (1 + Real.sqrt (1 + vz c.a2 ^ 2)) + 1 + Real.sqrt 3 / 2 * vz (erat c) ≤
      vz (cdiv (qbar c t * (D + c.c2hi)) D + D + cdiv (866100 * erat c) 1000000 + 1) := by
    rw [vz_add, vz_add, vz_add, vz_D]
    have h1 := vz_cdiv_ge (qbar c t * (D + c.c2hi)) D hDz
    have e1 : ((qbar c t * (D + c.c2hi) : ℤ) : ℝ) / ((D : ℝ) * D) = vz (qbar c t) * (1 + vz c.c2hi) := by
      unfold vz; push_cast; field_simp
    rw [e1] at h1
    have hc2 := sqrt1_le af.c2hi0 af.c2hi
    have h1' : Q * (1 + Real.sqrt (1 + vz c.a2 ^ 2)) ≤ vz (qbar c t) * (1 + vz c.c2hi) :=
      mul_le_mul hQ (by linarith) (by positivity) (le_trans hQ0 hQ)
    have h2 := vz_cdiv_ge (866100 * erat c) 1000000 (by norm_num)
    have e2 : ((866100 * erat c : ℤ) : ℝ) / (((1000000 : ℤ) : ℝ) * D) = 866100 / 1000000 * vz (erat c) := by
      unfold vz; push_cast; field_simp
    rw [e2] at h2
    have h3 : Real.sqrt 3 / 2 * vz (erat c) ≤ 866100 / 1000000 * vz (erat c) := mul_le_mul_of_nonneg_right sqrt3_le her0
    have h4 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
    linarith
  set x1 := cdiv (qbar c t * (D + c.c2hi)) D + D + cdiv (866100 * erat c) 1000000 + 1 with hx1def
  have hsc : WDB234SI.dxScal (cellR c t) ≤ vz (cdiv (9 * x1) 4) := by
    unfold WDB234SI.dxScal
    have h1 := vz_cdiv_ge (9 * x1) 4 (by norm_num)
    have e : ((9 * x1 : ℤ) : ℝ) / (((4 : ℤ) : ℝ) * D) = 9 / 4 * vz x1 := by unfold vz; push_cast; field_simp; try ring
    rw [e] at h1
    change 9 / 4 * (Q * (1 + Real.sqrt (1 + vz c.a2 ^ 2)) + 1 + Real.sqrt 3 / 2 * vz (erat c)) ≤ _
    linarith
  -- dx
  set DX : ℤ := (if c.a1 = 0 then cdiv (9 * x1) 4 else
        min (cdiv (9 * x1) 4) (cdiv (2 * xups qn t.N1 0 c.B c.S2) (64 * D) + 1)) with hDXdef
  have hdx : (if 0 < vz c.a1 then min (WDB234SI.dxScal (cellR c t)) (WDB234SI.dxPiece (cellR c t))
      else WDB234SI.dxScal (cellR c t)) ≤ vz DX := by
    by_cases ha : c.a1 = 0
    · have : ¬ (0 < vz c.a1) := by rw [ha]; simp [vz]
      rw [if_neg this, hDXdef, if_pos ha]; exact hsc
    · have ha1 : 0 < c.a1 := lt_of_le_of_ne af.a1nn (Ne.symm ha)
      rw [if_pos (vz_pos ha1), hDXdef, if_neg ha, vz_min]
      apply min_le_min hsc
      obtain ⟨l1, l2, l3, l4, l5, l6⟩ := af.lens
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := af.encs
      have hsum := xups_sum qn t.N1 64 0 c.B c.S2 l2 l4
      have hsumR : ((xups qn t.N1 0 c.B c.S2 : ℤ) : ℝ) =
          ∑ k ∈ Finset.range 64, (xterm qn t.N1 k (c.B.getD k 0) (c.S2.getD k 0) : ℝ) := by
        rw [hsum]; push_cast; simp only [zero_add]
      rw [vz_add]
      have h1 := vz_cdiv_ge (2 * xups qn t.N1 0 c.B c.S2) (64 * D) (by linarith)
      have h1' : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
      have e : (((2 * xups qn t.N1 0 c.B c.S2 : ℤ) : ℝ) / (((64 * D : ℤ) : ℝ) * D)) =
          2 / 64 * ∑ k ∈ Finset.range 64, (xterm qn t.N1 k (c.B.getD k 0) (c.S2.getD k 0) : ℝ) / ((D : ℝ) * D) := by
        rw [Int.cast_mul, hsumR, ← Finset.sum_div]; push_cast; field_simp; try ring
      rw [e] at h1
      refine le_trans ?_ (le_trans h1 (by linarith))
      unfold WDB234SI.dxPiece
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro k hk
      have hk64 : k < 64 := Finset.mem_range.1 hk
      have hB := listOK_spec _ c.B 0 e2 k (by rw [l2]; exact hk64)
      have hS := listOK_spec _ c.S2 0 e4 k (by rw [l4]; exact hk64)
      rw [zero_add] at hB hS
      exact xterm_sound c t af tf k hk64 ha1 hqn hB hS
  -- assemble
  have hk : kcv c t = cdiv (c.E * (cdiv (qn * W) D + DX)) (2 * D) + 1 := rfl
  change vz c.E / 2 * (Q * WDB234SI.nn (vz c.a1) 0 * (5 / 1000 + 4 * vz c.a2 ^ 2) +
      (if 0 < vz c.a1 then min (WDB234SI.dxScal (cellR c t)) (WDB234SI.dxPiece (cellR c t)) else WDB234SI.dxScal (cellR c t)))
      ≤ vz (kcv c t)
  rw [hk, vz_add]
  have hfin := vz_cdiv_ge (c.E * (cdiv (qn * W) D + DX)) (2 * D) (by linarith)
  have e : ((c.E * (cdiv (qn * W) D + DX) : ℤ) : ℝ) / (((2 * D : ℤ) : ℝ) * D) =
      vz c.E / 2 * (vz (cdiv (qn * W) D) + vz DX) := by
    unfold vz; push_cast; field_simp; try ring
  rw [e] at hfin
  have hE0 : 0 ≤ vz c.E / 2 := by have := vz_nonneg af.E0; linarith
  have h1' : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
  have hmain := mul_le_mul_of_nonneg_left (add_le_add hP1 hdx) hE0
  linarith

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma wpc_eq (ξ : ℝ) (i : ℕ) : WDB234SI.wpc ξ i = wP ξ i := rfl

lemma sum_vz (ξ : ℝ) (cv : List ℤ) (hl : cv.length = 64) :
    ∑ i ∈ Finset.range 64, vz (cv.getD i 0) * WDB234SI.wpc ξ i = sumZ (wP ξ) 0 cv / D := by
  rw [sumZ_getD (wP ξ) cv 0, hl, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [wpc_eq, zero_add]; unfold vz; ring

theorem check_sound (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t)
    (hlen : (cvOf c t).length = 64) (htail : offTail t.G (kinf c t) (cvOf c t) = true)
    (hcen : ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      (cvOf c t).length ≤ wu.length ∧ offOK (aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D) (cvOf c t) wu = true) :
    ∀ ξ : ℝ, 3 ≤ ξ → (cellR c t).Aq * min (cellR c t).Mb (WDB234SI.kplus ((cellR c t).a2 * ξ)) + (cellR c t).Kc ≤
      ∑ i ∈ Finset.range 64, (cellR c t).c i * WDB234SI.wpc ξ i := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hAq0 : 0 ≤ vz (aqv c t) := le_trans (mul_nonneg (qbar_nonneg c t af) (by have := vz_nonneg af.E0; change 0 ≤ 1 + vz c.E / 2; linarith))
    (aq_sound c t af tf.T1nn)
  have ha20 : 0 ≤ vz c.a2 := vz_nonneg af.a2pos.le
  intro ξ hξ
  change vz (aqv c t) * min (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ)) + vz (kcv c t) ≤
    ∑ i ∈ Finset.range 64, vz ((cvOf c t).getD i 0) * WDB234SI.wpc ξ i
  rw [sum_vz ξ _ hlen]
  refine off_check (cvOf c t) t.G (fun g => aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D) (kinf c t)
    (fun ξ => vz (aqv c t) * min (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ)) + vz (kcv c t)) ?_ ?_ htail hcen ξ hξ
  · intro g _ ξ' hd
    beta_reduce
    have hξ' : ξ' ≤ (14 + 2 * (g : ℝ)) / 4 := by rw [abs_le] at hd; linarith
    have hξ0 : 0 ≤ ξ' := by rw [abs_le] at hd; have : (0 : ℝ) ≤ g := Nat.cast_nonneg g; linarith
    have hk : WDB234SI.kplus (vz c.a2 * ξ') ≤ vz (kap c.a2 g) :=
      le_trans (kplus_mono (mul_nonneg ha20 hξ0) (mul_le_mul_of_nonneg_left hξ' ha20)) (kap_spec af.a2pos g)
    have hm : min (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ')) ≤ vz (min c.Mb (kap c.a2 g)) := by
      rw [vz_min]; exact min_le_min_left _ hk
    have e : ((aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D : ℤ) : ℝ) / ((D : ℝ) * D) =
        vz (aqv c t) * vz (min c.Mb (kap c.a2 g)) + vz (kcv c t) := by
      unfold vz; push_cast; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hm hAq0
    linarith
  · intro ξ' _
    have h1 := vz_cdiv_ge (aqv c t * c.Mb) D D_posZ
    have e : ((aqv c t * c.Mb : ℤ) : ℝ) / ((D : ℝ) * D) = vz (aqv c t) * vz c.Mb := by unfold vz; push_cast; field_simp
    rw [e] at h1
    unfold kinf
    rw [vz_add]
    have := mul_le_mul_of_nonneg_left (min_le_left (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ'))) hAq0
    linarith

theorem cellOK_of (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t)
    (hlen : (cvOf c t).length = 64) (htail : offTail t.G (kinf c t) (cvOf c t) = true)
    (hcen : ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      (cvOf c t).length ≤ wu.length ∧ offOK (aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D) (cvOf c t) wu = true) :
    WDB234SI.CellOK (cellR c t) := by
  have hD := D_pos
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := af.lens
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := af.encs
  have hcv := cvec_getD c.E t 64 0 c.A c.B c.C c.Bhi c.Vlo l1 l2 l3 l5 l6
  obtain ⟨eps1, eps2, eps3, eps4⟩ := eps_sound c t af
  refine ⟨vz_nonneg af.a1nn, vz_le af.a12, ?_, tf.T1nn, tf.T1lt, tf.T12, tf.T2le, eps1, eps2, eps3, eps4, ?_,
    aq_sound c t af tf.T1nn, mb_sound c t af, kc_sound c t af tf, check_sound c t af tf hlen htail hcen⟩
  · have h := vz_le af.a2half
    have e : vz (2 * c.a2) = 2 * vz c.a2 := by unfold vz; push_cast; ring
    rw [e, vz_D] at h
    change vz c.a2 ≤ 1 / 2
    linarith
  · intro i hi
    change 0 ≤ vz ((cvOf c t).getD i 0) ∧ vz ((cvOf c t).getD i 0) ≤ WDB234SI.pc (cellR c t) i
    unfold cvOf
    rw [hcv.2 i hi, zero_add]
    have hA := listOK_spec _ c.A 0 e1 i (by rw [l1]; exact hi)
    have hB := listOK_spec _ c.B 0 e2 i (by rw [l2]; exact hi)
    have hC := listOK_spec _ c.C 0 e3 i (by rw [l3]; exact hi)
    have hBh := listOK_spec _ c.Bhi 0 e5 i (by rw [l5]; exact hi)
    have hV := listOK_spec _ c.Vlo 0 e6 i (by rw [l6]; exact hi)
    rw [zero_add] at hA hB hC hBh hV
    exact cterm_sound c t i hi af.a2pos af.a1nn af.E0 tf hA hB hC hBh hV

lemma sCentres_sound (cells : List (ACell × List (ℕ × ℤ × ℤ × List ℤ))) (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256)))
    (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → sCentres cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * (g + j) : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        cellsAt (g + j) wu cells = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [sCentres, Bool.and_eq_true] at h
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
      have ih := sCentres_sound cells zc zs hz1 hz2 K (g + 1) c' s' hr.1 hr.2 h2 j (by omega)
      rw [show g + 1 + j = g + (j + 1) by ring] at ih
      exact ih

lemma sRange_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (cells : List (ACell × List (ℕ × ℤ × ℤ × List ℤ))) (k g0 : ℕ)
    (h : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * g0) with
      | (zc, zs), (c, s) => sCentres cells zc zs k g0 c s) = true) :
    ∀ g, g0 ≤ g → g < g0 + k → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      cellsAt g wu cells = true := by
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
  obtain ⟨wu, hw1, hw2, hw3⟩ := sCentres_sound cells zc zs hz.1 hz.2 k g0 c0 s0 h13.1 h13.2 h (g - g0) (by omega)
  rw [show g0 + (g - g0) = g by omega] at hw1 hw3
  exact ⟨wu, hw1, hw2, hw3⟩

lemma cellsAt_sound (g : ℕ) (wu : List (Iz × Iz)) : ∀ (L : List (ACell × List TCell)), cellsAt g wu (prepAll L) = true →
    ∀ x ∈ L, ∀ t ∈ x.2, g < t.G → offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true
  | [], _, x, hx, _, _, _ => by simp at hx
  | (c, ts) :: rest, h, x, hx, t, ht, hg => by
    simp only [prepAll, List.map_cons] at h
    simp only [cellsAt, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx'
    · have := List.all_eq_true.1 h1 (prep c t) (List.mem_map.2 ⟨t, ht, rfl⟩)
      simp only [prep, Bool.or_eq_true] at this
      rcases this with h3 | h3
      · have h4 : t.G ≤ g := of_decide_eq_true h3
        omega
      · exact h3
    · exact cellsAt_sound g wu rest (by simpa [prepAll] using h2) x hx' t ht hg

lemma tCover_sound : ∀ (ts : List TCell) (p : ℤ), tCover p ts = true →
    ∀ T : ℝ, vz p ≤ T → T < 1 → ∃ t ∈ ts, vz t.T1 ≤ T ∧ T ≤ vz t.T2
  | [], p, h, _, _, _ => by simp [tCover] at h
  | t :: ts, p, h, T, h1, h2 => by
    simp only [tCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hq⟩ := h
    by_cases hT : T ≤ vz t.T2
    · exact ⟨t, List.mem_cons_self .., le_trans (vz_le hp) h1, hT⟩
    · rcases hq with hq | hq
      · exfalso; have := vz_le hq; rw [vz_D] at this; linarith
      · obtain ⟨t', ht', h3⟩ := tCover_sound ts t.T2 hq T (not_le.1 hT).le h2
        exact ⟨t', List.mem_cons_of_mem _ ht', h3⟩

lemma aCover_sound : ∀ (L : List (ACell × List TCell)) (p q : ℤ), aCover p q L = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ x ∈ L, vz x.1.a1 ≤ a ∧ a ≤ vz x.1.a2 ∧ tCover 0 x.2 = true
  | [], p, q, h, a, h1, h2 => by
    simp only [aCover, decide_eq_true_eq] at h
    have := vz_le h.le; have h' : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | (c, ts) :: rest, p, q, h, a, h1, h2 => by
    simp only [aCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, ht⟩, hq⟩ := h
    by_cases ha : a ≤ vz c.a2
    · exact ⟨(c, ts), List.mem_cons_self .., le_trans (vz_le hp) h1, ha, ht⟩
    · rcases hq with hq | hq
      · exfalso; have := vz_le hq; linarith
      · obtain ⟨x, hx, h3⟩ := aCover_sound rest c.a2 q hq a (not_le.1 ha).le h2
        exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩

theorem cover_of_kernel (L : List (ACell × List TCell)) (GM : ℕ) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hGM : ∀ x ∈ L, ∀ t ∈ x.2, t.G ≤ GM)
    (hcen : ∀ g : ℕ, g < GM → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      cellsAt g wu (prepAll L) = true)
    (hcov : aCover p q L = true) : WDB234SI.CellsCover lo hi := by
  intro a _ ha1 ha2 T hT0 hT1
  obtain ⟨x, hx, hxa1, hxa2, htc⟩ := aCover_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  obtain ⟨t, ht, hT1', hT2'⟩ := tCover_sound x.2 0 htc T (by simp [vz]; exact hT0) hT1
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, hT1', hT2', ?_⟩
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen g (lt_of_lt_of_le hg (hGM x hx t ht))
  exact ⟨wu, hw1, by rw [hw2, hlen], cellsAt_sound g wu L hw3 x hx t ht hg⟩

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def aCover0 : ℤ → ℤ → List (ACell × List TCell) → Bool
  | p, q, [] => decide (q < p)
  | p, q, (c, ts) :: rest => decide (c.a1 ≤ p) && (ts.any fun t => decide (t.T1 = 0) && decide (t.T2 = 0)) &&
      (decide (q ≤ c.a2) || aCover0 c.a2 q rest)

lemma aCover0_sound : ∀ (L : List (ACell × List TCell)) (p q : ℤ), aCover0 p q L = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ x ∈ L, vz x.1.a1 ≤ a ∧ a ≤ vz x.1.a2 ∧ ∃ t ∈ x.2, t.T1 = 0 ∧ t.T2 = 0
  | [], p, q, h, a, h1, h2 => by
    simp only [aCover0, decide_eq_true_eq] at h
    have h' : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | (c, ts) :: rest, p, q, h, a, h1, h2 => by
    simp only [aCover0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, ht⟩, hq⟩ := h
    by_cases ha : a ≤ vz c.a2
    · obtain ⟨t, ht1, ht2⟩ := List.any_eq_true.1 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht2
      exact ⟨(c, ts), List.mem_cons_self .., le_trans (vz_le hp) h1, ha, t, ht1, ht2⟩
    · rcases hq with hq | hq
      · exfalso; have := vz_le hq; linarith
      · obtain ⟨x, hx, h3⟩ := aCover0_sound rest c.a2 q hq a (not_le.1 ha).le h2
        exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩

theorem cover0_of_kernel (L : List (ACell × List TCell)) (GM : ℕ) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hGM : ∀ x ∈ L, ∀ t ∈ x.2, t.G ≤ GM)
    (hcen : ∀ g : ℕ, g < GM → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      cellsAt g wu (prepAll L) = true)
    (hcov : aCover0 p q L = true) : WDB234SI.CellsCover0 lo hi := by
  intro a _ ha1 ha2
  obtain ⟨x, hx, hxa1, hxa2, t, ht, hT1, hT2⟩ := aCover0_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, ?_, ?_, ?_⟩
  · change vz t.T1 = 0; rw [hT1]; simp [vz]
  · change vz t.T2 = 0; rw [hT2]; simp [vz]
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen g (lt_of_lt_of_le hg (hGM x hx t ht))
  exact ⟨wu, hw1, by rw [hw2, hlen], cellsAt_sound g wu L hw3 x hx t ht hg⟩

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma slice_range_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (S : List (ACell × List TCell)) (k g0 : ℕ)
    (h : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * g0) with
      | (zc, zs), (c, s) => sCentres (prepAll S) zc zs k g0 c s) = true) :
    ∀ x ∈ S, ∀ t ∈ x.2, ∀ g : ℕ, g0 ≤ g → g < g0 + k → g < t.G →
      ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g h1 h2 hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := sRange_sound z0c z0s hc0 hs0 (prepAll S) k g0 h g h1 h2
  exact ⟨wu, hw1, hw2, cellsAt_sound g wu S hw3 x hx t ht hg⟩

theorem cover_of_kernel2 (L : List (ACell × List TCell)) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hcen : ∀ x ∈ L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G →
      ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true)
    (hcov : aCover p q L = true) : WDB234SI.CellsCover lo hi := by
  intro a _ ha1 ha2 T hT0 hT1
  obtain ⟨x, hx, hxa1, hxa2, htc⟩ := aCover_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  obtain ⟨t, ht, hT1', hT2'⟩ := tCover_sound x.2 0 htc T (by simp [vz]; exact hT0) hT1
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, hT1', hT2', ?_⟩
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen x hx t ht g hg
  exact ⟨wu, hw1, by rw [hw2, hlen], hw3⟩

theorem cover0_of_kernel2 (L : List (ACell × List TCell)) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hcen : ∀ x ∈ L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G →
      ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true)
    (hcov : aCover0 p q L = true) : WDB234SI.CellsCover0 lo hi := by
  intro a _ ha1 ha2
  obtain ⟨x, hx, hxa1, hxa2, t, ht, hT1, hT2⟩ := aCover0_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, ?_, ?_, ?_⟩
  · change vz t.T1 = 0; rw [hT1]; simp [vz]
  · change vz t.T2 = 0; rw [hT2]; simp [vz]
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen x hx t ht g hg
  exact ⟨wu, hw1, by rw [hw2, hlen], hw3⟩

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def SH3c_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH3c_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH3c_base_sin : (SH3c_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH3c_z0s).lo) (vz (SH3c_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH3c_z0s, vz, D]; norm_num) (by simp only [SH3c_z0s, vz, D]; norm_num)
  exact h
lemma SH3c_base_cos : (SH3c_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH3c_z0c).lo) (vz (SH3c_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH3c_z0c, vz, D]; norm_num) (by simp only [SH3c_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH3c_a0 : ACell := ⟨5534023222112865484, 5626257074422808576, [0, 943779958570625963, 1880191988539744148, 2802152313532977354, 3703120322033043811, 4577311218551902453, 5419847992179868116, 6226846708080884444, 6995437188624734063, 7723727583050959471, 8410725372680565394, 9056228917462359521, 9660703115642402013, 10225150784254675607, 10750988677655744041, 11239934234077462613, 11693906580912455018, 12114943255294590796, 12505132573851827827, 12866560580487249423, 13201270926762416728, 13511235791284905983, 13798335922426444404, 14064348008673752107, 14310937778545073272, 14539657461685962506, 14751946474640783585, 14949134411120985978, 15132445608224190268, 15303004723622800892, 15461842894428106019, 15609904158440581185, 15748051905966106229, 15877075198743061338, 15997694845112215002, 16110569160382241374, 16216299371010023149, 16315434642921174721, 16408476729844181404, 16495884248373570291, 16578076593767042702, 16655437515123059531, 16728318371280550769, 16797041090069894508, 16861900853833720250, 16923168533735976396, 16981092894518128345, 17035902590211988926, 17087807970003068717, 17137002712045053032, 17183665301617354358, 17227960368636325670, 17270039898204817067, 17310044326631863502, 17348103534184276221, 17384337744749179300, 17418858341591673936, 17451768607482822553, 17483164396646324495, 17513134745222868454, 17541762426273888487, 17569124454735779997, 17595292547186004111, 17620333540788529259], [13652036582441074376, 13629959995541536636, 13593355947376387350, 13542502203224982624, 13477773060443651460, 13399626266633834543, 13308588081910787125, 13205237520652292578, 13090190722788939754, 12964086236958972770, 12827571786549293925, 12681292871085462530, 12525883357327800846, 12361958053557487193, 12190107143425366703, 12010892281106506860, 11824844111245370032, 11632460967027547255, 11434208509224134164, 11230520090771719281, 11021797659456169246, 10808413041263464769, 10590709476094224336, 10369003304119578923, 10143585724250450236, 9914724565750594007, 9682666030063714030, 9447636372770187386, 9209843505657563262, 8969478506621573271, 8726717030931174668, 8481720621669572182, 8234637920228600307, 7985605779858503513, 7734750286681542631, 7482187693444504101, 7228025271753081670, 6972362088710051191, 6715289713853622731, 6456892862126493395, 6197249978348087331, 5936433768347912736, 5674511681572904602, 5411546349624703049, 5147595984827108905, 4882714742578347707, 4616953050913045623, 4350357910388486400, 4082973167120643814, 3814839761528366516, 3545995955098816687, 3276477537263167908, 3006318014267635772, 2735548781739920684, 2464199282483750703, 2192297150883050736, 1919868345160972698, 1646937268616285051, 1373526880849191333, 1099658799889357081, 825353396049688992, 550629878249232314, 275506373476520880, 0], [0, 46777121625524545, 182656248744906069, 399057088858554644, 685311409000296462, 1029317083215837337, 1418238829873872775, 1839181879448766527, 2279778827046160697, 2728650791211168130, 3175726392449141455, 3612421602732911013, 4031697612952172274, 4428021795428708441, 4797259289681736135, 5136521155775741010, 5443991038053003981, 5718747266333865145, 5960592306047586134, 6169897061536803929, 6347464012122084148, 6494410560752721042, 6612072207161279148, 6701924067151499322, 6765518680456579638, 6804437830109712505, 6820256112237809178, 6814514151993224969, 6788699591256573216, 6744234231124857432, 6682465968241551173, 6604664402076779669, 6512019201992377229, 6405640505394051261, 6286560771837867533, 6155737644812916977, 6014057476133355192, 5862339250779650594, 5701338715885299264, 5531752569350950213, 5354222603902078910, 5169339733527133077, 4977647853013177513, 4779647499277485517, 4575799296629869690, 4366527178000442385, 4152221381335460076, 3933241225436881503, 3709917673000227690, 3482555690881939532, 3251436419006167353, 3016819160037190863, 2778943202178415823, 2538029487350408776, 2294282136653696421, 2047889844516182936, 1799027152319124943, 1547855611633333887, 1294524846510516007, 1039173523586263495, 781930238077191794, 522914323105939877, 262236589171222346, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31078053784086060308, 59134699780701751640, 81274074617063856104, 97991058955005524814, 109916883842837961344, 117739751636138899330, 122146539108724297349, 123783778770931295119, 123234564367335159079, 121007586078752886035, 117534737307303097864, 113174305133501273179, 108217428122476940952, 102896142482709721938, 97391876032838701800, 91843669829330313668, 86355715720934769179, 81004012065854555025, 75842080048893383624, 70905768869507221528, 66217225776503275826, 61788129135116527076, 57622288739755337421, 53717713994832043104, 50068241816892546504, 46664805042475988705, 43496410534194046712, 40550885088259613697, 37815437192844989086, 35277073889509460078, 32922904483525330671, 30740356562248492625, 28717324590450748625, 26842267114762625510, 25104265182450387261, 23493051828806171462, 21999020293256818372, 20613216883933142433, 19327323036872058452, 18133630036888457372, 17025009023015839674, 15994878243923640635, 15037169018844041447, 14146291465971003157, 13317100758040848611, 12544864434010459173, 11825231120695806375, 11154200886514600597, 10528097351330799139, 9943541604164873739, 9397427928215168675, 8886901295549446389, 8409336568324086867], [13724942999982829474, 13717442084042967957, 13695000008877763252, 13657796364778968585, 13606122599752213080, 13540370960469078254, 13461020377798723395, 13368620412215279579, 13263774398140090684, 13147122821652126795, 13019327771308647481, 12881059062140488462, 12732982389373711839, 12575749651583960030, 12409991410399445104, 12236311331414404961, 12055282375934543803, 11867444477776092089, 11673303433813512946, 11473330751706548484, 11267964225005007300, 11057609038268971426, 10842639238465712034, 10623399440840208498, 10400206666088915455, 10173352230282442826, 9943103629463858735, 9709706377435759684, 9473385768369644300, 9234348546027988571, 8992784469088105645, 8748867767765403990, 8502758491063392254, 8254603746877273733, 8004538839134594990, 7752688307402034856, 7499166875105855804, 7244080312848311428, 6987526223363960165, 6729594754532446642, 6470369246611009328, 6209926819517542516, 5948338905617653145, 5685671733071344527, 5421986764393978679, 5157341094493810049, 4891787812072396793, 4625376327919371917, 4358152673302047047, 4090159771344258204, 3821437684007819837, 3552023837033290704, 3281953224963369779, 3011258598160749389, 2739970633541123898, 2468118090569696342, 2195727953914359714, 1922825564009220459, 1649434736656821307, 1375577872684942946, 1101276058572953179, 826549158872164496, 551415901163493864, 275893954222926956], [58284790345861143109, 57604921999681966560, 56500779099867426688, 55013146159798031313, 53194202076324026689, 51103489260386609644, 48803772013940813993, 46357244119193453648, 43822414395586571775, 41251841862069892640, 38690746253002565626, 36176409090007374389, 33738214302991926863, 31398152379680791291, 29171618119848914806, 27068357183910085144, 25093450018073738066, 23248255609584079454, 21531267225287589486, 19938855760139767451, 18465893292663370605, 17106260645910836150, 15853249349571493844, 14699871614442092968, 13639092847040037798, 12664000712752690815, 11767923436983347819, 10944508353616460883, 10187769950514255781, 9492114989243350838, 8852350777710504589, 8263681384793997566, 7721695508599526954, 7222348830126765857, 6761942978852271218, 6337102680150682623, 5944752221234035061, 5582092039287863335, 5246575982626960346, 4935889606051631145, 4647929721222422789, 4380785320524298392, 4132719919585763041, 3902155312288074172, 3687656697235790646, 3487919112006141315, 3301755097788575317, 3128083509785823660, 2965919386100485201, 2814364788373335443, 2672600530129029860, 2539878712854878826, 2415515994731072185, 2298887522245787177, 2189421460383661029, 2086594062476555205, 1989925226021575872, 1898974485720528800, 1813337399629244053, 1732642288600835651, 1656547293157434538, 1584737715535443695, 1516923617932847109, 1452837650961336383], 614891469123651721, 26513897308088931497, 19285671769177011596, 19258966222095694956, 19258966222095694957, 13920844494947439553⟩
set_option maxRecDepth 100000 in
def SH3c_t0 : List TCell := [⟨0, 461168601842738790, 2, 13724942999982829474, 13640545982552032632, 29⟩, ⟨461168601842738790, 922337203685477580, 4, 13705760886236948933, 13584314511050219982, 29⟩, ⟨922337203685477580, 1383505805528216371, 5, 13648608039217634912, 13491808034032476818, 28⟩, ⟨1383505805528216371, 1844674407370955161, 7, 13554625652247612986, 13364726545929114868, 28⟩, ⟨1844674407370955161, 2305843009213693952, 8, 13425593553382179075, 13205237520652292578, 28⟩, ⟨2305843009213693952, 2767011611056432742, 10, 13263774398140090684, 13015813563187515982, 27⟩, ⟨2767011611056432742, 3228180212899171532, 12, 13071740165242302671, 12799076656604743036, 27⟩, ⟨3228180212899171532, 3689348814741910323, 13, 12852207251302568411, 12557665872603329228, 26⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12607898059783569004, 11393892395019548323, 33⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11432675526896025632, 10006666037157936312, 30⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10035594185240919151, 8481720621669572182, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8502758491063392254, 6869697350750137765, 26⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6884514108388910383, 5200462205285086735, 22⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5210344481364531376, 3492145136505848825, 18⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3498061176626856836, 1756168471209528786, 13⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1758848215955147305, 1172734843569211964, 10⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1174466548993364725, 782646617995541775, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 783777884743195461, 522117159006021940, 8⟩, ⟨17900173545007218688, 18082363721241329664, 63, 522861345033847121, 348231434887974201, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 348723210168295376, 232221748892225569, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 232547693353033199, 154844023883041966, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 155060480716491054, 103243083829181107, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 103387018536042297, 68834839946107615, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 68930632758076432, 45892448771214550, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45956237886913668, 30596449867019572, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30638944152546948, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH3c_a1 : ACell := ⟨5626257074422808576, 5718491806342053888, [0, 928596426966600354, 1850173530640449266, 2757974204026023518, 3645743289684501263, 4507925744788183627, 5339810161694158063, 6137611869605191273, 6898496990051747675, 7620554621993852086, 8302728103215493993, 8944717895607050330, 9546868374028214665, 10110049210063699190, 10635539737964821082, 11124922193981936037, 11579987405669426255, 12002654587852731540, 12394905456021484142, 12758731882120097909, 13096095725463049636, 13408899185227665698, 13698963953132616933, 13968017519507549209, 14217685143094063043, 14449486190933730084, 14664833760074502356, 14865036689219597492, 15051303245720273962, 15224745926992051118, 15386386944660657360, 15537164065816012914, 15677936571087766488, 15809491156720588154, 15932547660323353315, 16047764530198469714, 16155743988520995080, 16257036861178933204, 16352147063510943847, 16441535742877225356, 16525625087091360171, 16604801813111500932, 16679420353732728678, 16749805761877247532, 16816256352859005831, 16879046105019261382, 16938426838626999975, 16994630192090251970, 17047869413462116981, 17098340984044085437, 17146226089657454594, 17191691953919359627, 17234893046656054673, 17275972179434187257, 17315061499104243844, 17352283389236441295, 17387751288391158640, 17421570433303615310, 17453838534273941817, 17484646389335765615, 17514078443124845353, 17542213295779588296, 17569124166672759952, 17594879317293632273], [13587030074881523627, 13565307302843006522, 13529283992313056923, 13479225062854316573, 13415487925947730683, 13338510347742917256, 13248796538656318481, 13146902411800633784, 13033420883110486625, 12908967941587452789, 12774170031825555350, 12629653094904257919, 12476033432955745433, 12313910413101680516, 12143860914936381963, 11966435352177755285, 11782155058815302313, 11591510816120296561, 11394962301855587482, 11192938260216620334, 10985837214975023818, 10774028574894196193, 10557854006942731832, 10337628977410431691, 10113644382804574277, 9886168211010763646, 9655447188652628561, 9421708383106340057, 9185160737558959016, 8945996525223059671, 8704392714707854027, 8460512242943017790, 8214505195257473498, 7966509894487938261, 7716653902543493837, 7465054938855254368, 7211821720732140935, 6957054730933286608, 6700846917839012303, 6443284333520403486, 6184446714821450580, 5924408012314364855, 5663236871695332088, 5400997071874501440, 5137747923694648360, 4873544632897628949, 4608438630653170140, 4342477874675034638, 4075707123677725978, 3808168187673951649, 3539900156379432522, 3270939607777100060, 3001320798696602476, 2731075839086421800, 2460234851493700816, 2188826117119928311, 1916876209687746054, 1644410118234150398, 1371451359837136082, 1098022083185298949, 824143163812074879, 549834291737214047, 275114052186916165, 0], [0, 45284128025888522, 176870362315079346, 386573387948532585, 664239174801157657, 998347660196141242, 1376660318069599023, 1786846198845231597, 2217031947173987611, 2656239459349325491, 3094694656094392632, 3524008467496553530, 3937244176337117329, 4328892956558411503, 4694782237235871702, 5031940595896587760, 5338439626563571528, 5613228886985415405, 5855975542724806874, 6066916282363541887, 6246725768974766583, 6396403393507326859, 6517178348498528235, 6610431922486790591, 6677635283831285569, 6720300742177208926, 6739944432231070517, 6738058468475704624, 6716090805382676204, 6675431260151284028, 6617402384416204857, 6543254089813457788, 6454161130085185656, 6351222715333482925, 6235463681363744990, 6107836760086150694, 5969225598034213883, 5820448252015662902, 5662260956591466897, 5495362010176719439, 5320395667489546041, 5137955957940489253, 4948590374135140338, 4752803393439816162, 4551059809751457346, 4343787863207349939, 4131382163363086243, 3914206406993125152, 3692595895630487138, 3466859860656828009, 3237283605491783610, 3004130475452867123, 2767643666351677640, 2528047883003091359, 2285550858662014657, 2040344746051306853, 1792607390168161600, 1542503492502126069, 1290185675701252157, 1035795457109341105, 779464138985329098, 521313622618510577, 261457152979277021, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23961508374707862279, 51773254827139212099, 73984301095722331857, 91012165601072699156, 103415761804700204083, 111820582854248728985, 116862385119918832706, 119148315077451147279, 119232821571295947753, 117605114707263237449, 114685007413966204454, 110824400730885369085, 106312232238751765360, 101381265089721206899, 96215583409241133778, 90958052163528058365, 85717295090438727786, 80573954878465938204, 75586141987485091089, 70794068951436886738, 66223920194728794278, 61891034982561253952, 57802491935280444803, 53959183948246384507, 50357466799782440475, 46990456154142644288, 43849037960352026846, 40922647552666886940, 38199863713460859990, 35668855876969062976, 33317715640868237076, 31134697799768584424, 29108391142147348848, 27227835151017290911, 25482595400194912187, 23862807726843806418, 22359199080935077474, 20963091209705243588, 19666391949540538695, 18461577801021392700, 17341670598629395871, 16300210408410308601, 15331226256859724131, 14429205881838143175, 13589065376804825610, 12806119353373670463, 12076052058425592542, 11394889738276856822, 10758974433814731795, 10164939309261857715, 9609685557167088652, 9090360878508528799, 8604339505643430725], [13659414694754203021, 13652036582441074380, 13629959995541536640, 13593355947376387354, 13542502203224982628, 13477773060443651464, 13399626266633834547, 13308588081910787129, 13205237520652292582, 13090190722788939758, 12964086236958972774, 12827571786549293929, 12681292871085462534, 12525883357327800850, 12361958053557487197, 12190107143425366707, 12010892281106506864, 11824844111245370036, 11632460967027547259, 11434208509224134168, 11230520090771719285, 11021797659456169250, 10808413041263464773, 10590709476094224340, 10369003304119578927, 10143585724250450240, 9914724565750594011, 9682666030063714034, 9447636372770187390, 9209843505657563266, 8969478506621573275, 8726717030931174672, 8481720621669572186, 8234637920228600311, 7985605779858503517, 7734750286681542635, 7482187693444504105, 7228025271753081674, 6972362088710051195, 6715289713853622735, 6456892862126493399, 6197249978348087335, 5936433768347912740, 5674511681572904606, 5411546349624703053, 5147595984827108909, 4882714742578347711, 4616953050913045627, 4350357910388486404, 4082973167120643818, 3814839761528366520, 3545995955098816691, 3276477537263167912, 3006318014267635776, 2735548781739920688, 2464199282483750707, 2192297150883050740, 1919868345160972702, 1646937268616285055, 1373526880849191337, 1099658799889357085, 825353396049688996, 550629878249232318, 275506373476520884], [57382729303791548944, 56734545414549655081, 55680998065192544725, 54259833575396566325, 52519480795538745412, 50515409429132909979, 48306360614172012164, 45950860906260064220, 43504320395554059086, 41016880158423982328, 38532045523877262640, 36086041347028029162, 33707762679792842041, 31419167446032178508, 29235959101930328252, 27168426680832483224, 25222337714130463744, 23399809194747904407, 21700108552247690303, 20120358363219193474, 18656134687315450676, 17301959943453403227, 16051698036184860435, 14898863043508969077, 13836854140365907284, 12859129344205337466, 11959329728166194051, 11131364377523551624, 10369464847835902407, 9668216392531660305, 9022571860613707311, 8427852967206296456, 7879742623571924195, 7374271172477859195, 6907798692726978622, 6476994992319003262, 6078818481363191082, 5710494783055980159, 5369495685528523566, 5053518843503131143, 4760468493389852060, 4488437337988331985, 4235689678696399137, 4000645817189578036, 3781867709510598479, 3578045829170848911, 3387987178948121449, 3210604381057056425, 3044905770357209151, 2889986413800924741, 2745019980322153723, 2609251388018536152, 2481990159185538073, 2362604418087781951, 2250515470985850997, 2145192912655520106, 2046150208287912269, 1952940704141642024, 1865154024567023324, 1782412817000400518, 1704369810215508504, 1630705154514017812, 1561124015643968481, 1495354397063742375], 614891469123651721, 26657998974430142466, 19312781142552712877, 19285671769177011595, 19285671769177011596, 13861151283486317322⟩
set_option maxRecDepth 100000 in
def SH3c_t1 : List TCell := [⟨0, 461168601842738790, 2, 13659414694754203021, 13575723968484565862, 28⟩, ⟨461168601842738790, 922337203685477580, 4, 13640545982552032636, 13520384880511971544, 29⟩, ⟨922337203685477580, 1383505805528216371, 5, 13584314511050219986, 13429309645797460878, 28⟩, ⟨1383505805528216371, 1844674407370955161, 7, 13491808034032476822, 13304123038748620496, 28⟩, ⟨1844674407370955161, 2305843009213693952, 8, 13364726545929114872, 13146902411800633784, 28⟩, ⟨2305843009213693952, 2767011611056432742, 10, 13205237520652292582, 12960025693543021791, 27⟩, ⟨2767011611056432742, 3228180212899171532, 12, 13015813563187515986, 12746024254548182309, 27⟩, ⟨3228180212899171532, 3689348814741910323, 13, 12799076656604743040, 12507456520167771502, 26⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12557665872603329232, 11354982353811842225, 33⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11393892395019548327, 9977561421166860004, 30⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10006666037157936316, 8460512242943017790, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8481720621669572186, 6854739537599747669, 26⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6869697350750137769, 5190475794966538641, 22⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5200462205285086739, 3486162319550693567, 18⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3492145136505848829, 1753456960080274629, 13⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1756168471209528790, 1170982335853443515, 10⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1172734843569211968, 781501650381575708, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 782646617995541779, 521363913387225982, 8⟩, ⟨17900173545007218688, 18082363721241329664, 63, 522117159006021944, 347733652855625546, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 348231434887974205, 231891814557573057, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 232221748892225573, 154624913629793502, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 154844023883041970, 103097383048398702, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 103243083829181111, 68737871026815980, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 68834839946107619, 45827876153194799, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45892448771214554, 30553433493541601, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30596449867019576, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH3c_a2 : ACell := ⟨5718491806342053888, 5810726538261299200, [0, 913893113809862171, 1821093892197183534, 2715152277603549784, 3590082626342330909, 4440548514250114250, 5261998266165837419, 6050745677004265999, 6803996735690961454, 7519828398363611439, 8197128959412356493, 8835511179677934408, 9435209275163319015, 9996969599292660413, 10521942885790030112, 11011583721082677148, 11467560827387390858, 11891679966744065699, 12285819910162982039, 12651880956977840109, 12991744888236071063, 13307244922103992688, 13600144132789956657, 13872120829152138384, 14124759509622604626, 14359546174900483518, 14577866960169382226, 14781009225752446260, 14970164408250478190, 15146432077913395305, 15310824770513002952, 15464273263804552571, 15607632051531597190, 15741684834176454007, 15867149897781781922, 15984685292571213886, 16094893753957556840, 16198327331742171773, 16295491710481874101, 16386850216455676777, 16472827515480213211, 16553813011862814665, 16630163962728189646, 16702208324343609416, 16770247348313615390, 16834557945937714996, 16895394838866522874, 16952992513636934414, 17007566996852417354, 17059317466801793446, 17108427716252918270, 17155067480069511590, 17199393640217304261, 17241551319675067075, 17281674875763586365, 17319888802461391838, 17356308550395463547, 17391041272380326078, 17424186501629604707, 17455836769078395421, 17486078165629768743, 17514990854570830659, 17542649538889105927, 17569123887754562735], [13522421677763018615, 13501041592730539072, 13465581025011516253, 13416292822997609559, 13353518499399768002, 13277676959023757607, 13189251534172211064, 13088776185459742667, 12976821670289388790, 12853982356936510518, 12720864198014703270, 12578074201261474922, 12426211570773761649, 12265860552961026012, 12097584915687357028, 11921923917117601384, 11739389579156606009, 11550465063302637976, 11355603947795157685, 11155230218101431888, 10949738803015479516, 10739496512075501540, 10524843253918545790, 10306093437828924988, 10083537481100579804, 9857443362470655636, 9628058176707350464, 9395609657592254580, 9160307646293125994, 8922345489798358012, 8681901360008723175, 8439139488566224315, 8194211315822391448, 7947256554749330560, 7698404172277945918, 7447773291674791060, 7195474020275847799, 6941608207288747744, 6686270136538248232, 6429547159028135465, 6171520270076019714, 5912264635583541213, 5651850071761672141, 5390341482360040829, 5127799257165771113, 4864279635252105086, 4599835036177628143, 4334514362068317293, 4068363273260110742, 3801424439941112060, 3533737772010773927, 3265340629168633202, 2996268013057084165, 2726552743110648601, 2456225617607392140, 2185315561275588133, 1913849760679428469, 1641853788490497263, 1369351717645848013, 1096366226297885441, 822918694374928736, 549029292493460633, 274717063892846323, 0], [0, 43861431630030226, 171354223819697837, 374662250411160549, 644111722656344811, 968727292452524882, 1336831161794526482, 1736625320642315679, 2156707190005196834, 2586484759013927128, 3016474846932669296, 3438484006396986319, 3845683636661411507, 4232598275958090333, 4595029074662598493, 4929934067032454850, 5235284245661634955, 5509910707221847279, 5753354140185706374, 5965724229602626116, 6147573460629009769, 6299787412508218748, 6423491921051259587, 6519976354962065306, 6590631578643680614, 6636900841718983576, 6660241738995739413, 6662097440234733753, 6643875533849153730, 6606933017827793799, 6552566174711468046, 6482004266499525680, 6396406169092606912, 6296859228967584270, 6184379765498311782, 6059914761146397020, 5924344380346966831, 5778485038592220092, 5623092808439142176, 5458867001343809444, 5286453805564844351, 5106449892837952735, 4919405931783975580, 4725829965492297316, 4526190625596374133, 4320920166392970732, 4110417310933901354, 3895049907168175792, 3675157396636233840, 3451053101315405002, 3223026336301648536, 2991344357334026964, 2756254152918054843, 2517984091131749877, 2276745431219495194, 2032733709882434966, 1786130011827735047, 1537102133693851749, 1285805649963367608, 1032384888937457060, 776973826297473303, 519696903234467512, 260669775597152483, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17292441007933072097, 44808998799656051193, 67030263408652488268, 84303584611188881245, 97120969540609014329, 106048848806403549982, 111673974567186958308, 114565021690905585453, 115247845835294474549, 114191666761179754986, 111803385795669090351, 108427544131899828986, 104349883707204059054, 99802955360309297650, 94972657801432594225, 90004953965699026428, 85012291956804713238, 80079462940813321383, 75268770749579664958, 70624481551435025116, 66176579526756964639, 61943886671195216471, 57936619912243373671, 54158462798129264245, 50608226463589255108, 47281168380623273111, 44170029528017347598, 41265842295606342854, 38558553408081362179, 36037498801905406971, 33691760893803729981, 31510433082712934628, 29482811593695608388, 27598530825952301499, 25847655113877724499, 24220737152800580342, 22708851186835939265, 21303607321035074158, 19997151929939457080, 18782158026488393889, 17651808575720144257, 16599775042554775712, 15620192915707642696, 14707635520707496215, 13857087099961782602, 13063915877370918356, 12323847623526151692, 11632940082542390472, 10987558503122647415, 10384352426612236317, 9820233817306640762, 9292356570167582285, 8798097394464666711], [13594289336210658990, 13587030074881523631, 13565307302843006526, 13529283992313056927, 13479225062854316577, 13415487925947730687, 13338510347742917260, 13248796538656318485, 13146902411800633788, 13033420883110486629, 12908967941587452793, 12774170031825555354, 12629653094904257923, 12476033432955745437, 12313910413101680520, 12143860914936381967, 11966435352177755289, 11782155058815302317, 11591510816120296565, 11394962301855587486, 11192938260216620338, 10985837214975023822, 10774028574894196197, 10557854006942731836, 10337628977410431695, 10113644382804574281, 9886168211010763650, 9655447188652628565, 9421708383106340061, 9185160737558959020, 8945996525223059675, 8704392714707854031, 8460512242943017794, 8214505195257473502, 7966509894487938265, 7716653902543493841, 7465054938855254372, 7211821720732140939, 6957054730933286612, 6700846917839012307, 6443284333520403490, 6184446714821450584, 5924408012314364859, 5663236871695332092, 5400997071874501444, 5137747923694648364, 4873544632897628953, 4608438630653170144, 4342477874675034642, 4075707123677725982, 3808168187673951653, 3539900156379432526, 3270939607777100064, 3001320798696602480, 2731075839086421804, 2460234851493700820, 2188826117119928315, 1916876209687746058, 1644410118234150402, 1371451359837136086, 1098022083185298953, 824143163812074883, 549834291737214051, 275114052186916169], [56508041195439588954, 55889608143655616246, 54883632719417971226, 53525088801633252487, 51858969545751262110, 49936993199578703544, 47814169397635279690, 45545593645969939920, 43183744776140813385, 40776443207982979250, 38365514356293624888, 35986110755189898811, 33666587332878917605, 31428796540484298843, 29288667679978747330, 27256949382442877636, 25340017622579111211, 23540677516686057842, 21858911223784586360, 20292544324578291921, 18837818350666356208, 17489867882150312681, 16243107520272563778, 15091537935734813202, 14028981928932829973, 13049261727956489731, 12146328150526228959, 11314351173069892804, 10547780161890750614, 9841380705901770842, 9190253752597148888, 8589841643044460198, 8035924688792291183, 7524611134410216536, 7052322693146732246, 6615777313564352683, 6211970413781716419, 5838155489237264366, 5491824743305117191, 5170690193285062842, 4872665555057884202, 4595849097915366280, 4338507578475780529, 4099061302529708704, 3876070320837605531, 3668221735152576275, 3474318070815215924, 3293266659640147586, 3124069969545921751, 2965816813989051604, 2817674373625033876, 2678880963888103842, 2548739484725618068, 2426611492075420579, 2311911834494040365, 2204103802384126749, 2102694741357070427, 2007232085281036142, 1917299768425418397, 1832514979769270135, 1752525225964265576, 1677005672618392435, 1605656736491866247, 1538201903876262714], 614891469123651721, 26800559356111680644, 19340292392396569073, 19312781142552712876, 19312781142552712877, 13802050068420476197⟩
set_option maxRecDepth 100000 in
def SH3c_t2 : List TCell := [⟨0, 461168601842738790, 2, 13594289336210658990, 13511294246764703425, 28⟩, ⟨461168601842738790, 922337203685477580, 4, 13575723968484565866, 13456819878671661050, 29⟩, ⟨922337203685477580, 1383505805528216371, 5, 13520384880511971548, 13367133159931355383, 28⟩, ⟨1383505805528216371, 1844674407370955161, 7, 13429309645797460882, 13243787937246591370, 28⟩, ⟨1844674407370955161, 2305843009213693952, 8, 13304123038748620500, 13088776185459742667, 28⟩, ⟨2305843009213693952, 2767011611056432742, 10, 13146902411800633788, 12904385606389234637, 27⟩, ⟨2767011611056432742, 3228180212899171532, 12, 12960025693543021795, 12693060608457642643, 27⟩, ⟨3228180212899171532, 3689348814741910323, 13, 12746024254548182313, 12457281599197732282, 26⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12507456520167771506, 11315957159784548920, 33⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11354982353811842229, 9948289325435597513, 30⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9977561421166860008, 8439139488566224315, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8460512242943017794, 6839644609421800820, 26⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6854739537599747673, 5180387636582920275, 22⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5190475794966538645, 3480114028586950223, 18⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3486162319550693571, 1750714224958490988, 14⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1753456960080274633, 1169209367270962397, 10⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1170982335853443519, 780343201188757607, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 781501650381575712, 520601750841633022, 8⟩, ⟨17900173545007218688, 18082363721241329664, 63, 521363913387225986, 347229957662176580, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 347733652855625550, 231557952082324287, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 231891814557573061, 154403190822642788, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 154624913629793506, 102949943310293653, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 103097383048398706, 68639744021700643, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 68737871026815984, 45762532022256379, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45827876153194803, 30509903014089439, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30553433493541605, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH3c_a3 : ACell := ⟨5810726538261299200, 5902961270180544512, [0, 899647618382643973, 1792909919408697062, 2673625713988027444, 3536063994928343120, 4375096413676992198, 5186325260901838820, 5966161674070520240, 6711854431387963176, 7421474414505602254, 8093863067055566478, 8728554772029330134, 9325683182109424181, 9885880535175414743, 10410177316266916886, 10899907696319688411, 11356624299637815882, 11782024223803402957, 12177886950837529872, 12546023861847327752, 12888238464631009197, 13206296105758513223, 13501901800012302802, 13776684809882186836, 14032188695280059443, 14269865689725551412, 14491074415979482041, 14697080112819562927, 14889056693953183360, 15068090093802647944, 15235182470539786690, 15391256934059348401, 15537162546695202095, 15673679409235006436, 15801523696284177713, 15921352545380054809, 16033768735427053061, 16139325113757534578, 16238528748919158793, 16331844799403160077, 16419700097991833961, 16502486458053699375, 16580563712619984186, 16654262499965082895, 16723886811100636900, 16789716315399354722, 16852008480737967006, 16911000504277459039, 16966911069425530243, 17019941943757787829, 17070279431789413933, 17118095695545540409, 17163549954917632512, 17206789578843800515, 17247951077432837951, 17287161004277734809, 17324536777382153788, 17360187426356904803, 17394214272834172853, 17426711550394653812, 17457766969705073077, 17487462234018220094, 17515873509691544410, 17543071855930177651], [13458209854673254346, 13437161844091425735, 13402246841472876536, 13353706341479215035, 13291866875057787938, 13217129530281517628, 13129957859265659830, 13030864952983086197, 12920400421634376442, 12799137911340028347, 12667663643236849169, 12526566303421493083, 12376428462065889460, 12217819571368193030, 12051290491960581409, 11877369427445512230, 11696559104361976432, 11509335015335635433, 11316144540876772662, 11117406774881962120, 10913512895752199402, 10704826945536257463, 10491686901015148579, 10274405941410277127, 10053273836374731941, 9828558394586579468, 9600506927438959440, 9369347694080347921, 9135291303600359587, 8898532057748632963, 8659249223503585885, 8417608229352980612, 8173761782564269391, 7927850907233338094, 7680005904696050695, 7430347239126458265, 7178986351958173600, 6926026409255386601, 6671562986409971033, 6415684694615931813, 6158473753522322550, 5900006514329265539, 5640353937398050219, 5379582028217353924, 5117752235319582659, 4854921813485909808, 4591144155324149224, 4326469094055915061, 4060943180112437272, 3794609933914321464, 3527510077000808308, 3259681743479277513, 2991160673585886652, 2721980390982990874, 2452172365267759654, 2181766161028436634, 1910789574659133556, 1639268760030023919, 1367228344006414582, 1094691532716551168, 821680209383316748, 548215024458418894, 274315478728484066, 0], [0, 42504690893641600, 166091374260986459, 363289438941851393, 624874133486730360, 940380366079151628, 1298657593931451397, 1688411752044284092, 2098688828099762413, 2519268476927997332, 2940951608098974622, 3355740196449120655, 3756918675038325626, 4139053345828935813, 4497929430350293118, 4830445442576040242, 5134482509729568874, 5408763072020653942, 5652709844219236999, 5866312556446328692, 6050007111409964324, 6204569521282571440, 6331025317935294878, 6430573994265838502, 6504527330925365156, 6554260086823711521, 6581171388687674623, 6586655166677843950, 6572078089573802274, 6538763610618747060, 6487980913668234831, 6420937729272469206, 6338776159979657158, 6242570807190577680, 6133328625695786150, 6011990046284395099, 5879431002596221061, 5736465577488408583, 5583849048692158333, 5422281165567652687, 5252409530329973030, 5074832990022971328, 4890104971340594373, 4698736710484136273, 4501200345730387924, 4297931852205749371, 4089333807281267905, 3875777981644688151, 3657607755968071082, 3435140366573151028, 3208668985919034319, 2978464645349145289, 2744778008533847586, 2507841004586262144, 2267868330031560773, 2025058828767365087, 1779596758936307651, 1531652955295936372, 1281385895257379124, 1028942676303647360, 774459912014257779, 518064553431915489, 259874642021495101, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11048059622726299044, 38226065373883618398, 60402611139008737976, 77861587604701531582, 91033275596164862650, 100428651473852610854, 106587668411751849436, 110041603093023678221, 111287955013084110016, 110775625749821893102, 108897936587604907344, 105991230342867489200, 102337164974537979655, 98167219191185236042, 93668320960888427371, 88988842998615825567, 84244473610923153176, 79523669295842502457, 74892536495960256318, 70399085324581160376, 66076859024134763315, 61947978944498313722, 58025663619962829798, 54316287910281983868, 50821048402109252653, 47537297321122809293, 44459601094751376291, 41580572736189580750, 38891520198186832520, 36382946233747755588, 34044929337739218915, 31867410121352159157, 29840402995490410222, 27954149264723721440, 26199224590670371539, 24566611193296329055, 23047743041192917670, 21634530563018576768, 20319370025153943292, 19095141606932865316, 17955199314756578994, 16893355168048880470, 15903859528501416823, 14981379000666494017, 14120972983193318376, 13318069676785096666, 12568442141845470378, 11868184833357255105, 11213690912825861954, 10601630539152207012, 10028930265717938948, 9492753614712281797, 8990482857791307202], [13529565854135269874, 13522421677763018619, 13501041592730539076, 13465581025011516257, 13416292822997609563, 13353518499399768006, 13277676959023757611, 13189251534172211068, 13088776185459742671, 12976821670289388794, 12853982356936510522, 12720864198014703274, 12578074201261474926, 12426211570773761653, 12265860552961026016, 12097584915687357032, 11921923917117601388, 11739389579156606013, 11550465063302637980, 11355603947795157689, 11155230218101431892, 10949738803015479520, 10739496512075501544, 10524843253918545794, 10306093437828924992, 10083537481100579808, 9857443362470655640, 9628058176707350468, 9395609657592254584, 9160307646293125998, 8922345489798358016, 8681901360008723179, 8439139488566224319, 8194211315822391452, 7947256554749330564, 7698404172277945922, 7447773291674791064, 7195474020275847803, 6941608207288747748, 6686270136538248236, 6429547159028135469, 6171520270076019718, 5912264635583541217, 5651850071761672145, 5390341482360040833, 5127799257165771117, 4864279635252105090, 4599835036177628147, 4334514362068317297, 4068363273260110746, 3801424439941112064, 3533737772010773931, 3265340629168633206, 2996268013057084169, 2726552743110648605, 2456225617607392144, 2185315561275588137, 1913849760679428473, 1641853788490497267, 1369351717645848017, 1096366226297885445, 822918694374928740, 549029292493460637, 274717063892846327], [55659488439813378685, 55069017686610794825, 54107811815425903727, 52808311465333348265, 51212358571030090566, 49368212849036516470, 47327421126696428018, 45141868588276537729, 42861262775035111265, 40531200250252389280, 38191865799674919710, 35877332065993567615, 33615372154611579126, 31427669715456103160, 29330305744678551503, 27334411915462014647, 25446899609131187708, 23671196232648385729, 22007941929056630254, 20455618184378508373, 19011094222480065691, 17670087466916123679, 16427541240786912216, 15277926980071877399, 14215480276579768159, 13234380682736716509, 12328884916068718446, 11493422281663774224, 10722660057418506819, 10011545439018432723, 9355329529850124135, 8749577846762448676, 8190170924024438248, 7673297842114107472, 7195444879753635691, 6753380974866608302, 6344141268008506887, 5965009674939031070, 5613501178817149601, 5287344333961607781, 4984464320946910233, 4702966777487497845, 4441122543241990761, 4197353392949928860, 3970218786056293114, 3758403628097328655, 3560707016393753584, 3376031927505827257, 3203375794494125085, 3041821916793387914, 2890531643290917027, 2748737269128752401, 2615735588158685641, 2490882045376003491, 2373585436674922248, 2263303106637268246, 2159536598592069924, 2061827714729825994, 1969754947526222914, 1882930247062568277, 1800996091984153728, 1723622834790231277, 1650506294889679236, 1581365575382879255], 614891469123651721, 26941619016720592898, 19368203806191992127, 19340292392396569072, 19340292392396569073, 13743545780234557980⟩
set_option maxRecDepth 100000 in
def SH3c_t3 : List TCell := [⟨0, 461168601842738790, 2, 13529565854135269874, 13447255551344877354, 28⟩, ⟨461168601842738790, 922337203685477580, 4, 13511294246764703429, 13393619496421658523, 29⟩, ⟨922337203685477580, 1383505805528216371, 5, 13456819878671661054, 13305280413043948539, 28⟩, ⟨1383505805528216371, 1844674407370955161, 7, 13367133159931355387, 13183725216491734131, 28⟩, ⟨1844674407370955161, 2305843009213693952, 8, 13243787937246591374, 13030864952983086197, 28⟩, ⟨2305843009213693952, 2767011611056432742, 10, 13088776185459742671, 12848901311831677289, 27⟩, ⟨2767011611056432742, 3228180212899171532, 12, 12904385606389234641, 12640195241675650201, 27⟩, ⟨3228180212899171532, 3689348814741910323, 13, 12693060608457642647, 12407151699355767187, 26⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12457281599197732286, 11276827855209614917, 33⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11315957159784548924, 9918858301629167559, 30⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9948289325435597517, 8417608229352980612, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8439139488566224319, 6824416345907544438, 26⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6839644609421800824, 5170200018739639338, 22⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5180387636582920279, 3474001511435198511, 18⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3480114028586950227, 1747940784227431711, 14⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1750714224958490992, 1167416263868299180, 10⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1169209367270962401, 779171479709452477, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 780343201188757611, 519830807478606996, 8⟩, ⟨17900173545007218688, 18082363721241329664, 63, 520601750841633026, 346720438575362032, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 347229957662176584, 231220220337895473, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 231557952082324291, 154178894428492589, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 154403190822642792, 102800790469375202, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 102949943310293657, 68540476112592894, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 68639744021700647, 45696427808788101, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45762532022256383, 30465866038299017, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30509903014089443, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH3c_a4 : ACell := ⟨5902961270180544512, 5995191823955604276, [0, 885839526199227172, 1765582270045441222, 2633339033245994863, 3483619539650928691, 4311493526508204311, 5112711601873989056, 5883780853017117408, 6621995203826591363, 7325424780973725033, 7992871548570356639, 8623800033845770707, 9218252207408454727, 9776754805576004674, 10300225968186876609, 10789886373314912041, 11247178364381004706, 11673695072401503377, 12071120332452396359, 12441179303654280291, 12785599103954041610, 13106078417438972360, 13404264866954337125, 13681738914456916273, 13940003109520073760, 14180475616172698755, 14404487082937852852, 14613280062082661156, 14808010319960604597, 14989749504196926520, 15159488742140133962, 15318142837614414253, 15466554810133382763, 15605500583747711553, 15735693683337202980, 15857789836251314303, 15972391408505998948, 16080051628851107301, 16181278572322350403, 16276538888567251425, 16366261270269813126, 16450839664199706607, 16530636232429605293, 16605984074618653075, 16677189724361872045, 16744535433776449318, 16808281260986258868, 16868666975168175076, 16925913793484704728, 16980225963658416884, 17031792205227886849, 17080787021724061257, 17127371895165112541, 17171696373419264758, 17213899060151352769, 17254108516265354207, 17292444080991702800, 17329016620050730530, 17363929207655044692, 17397277748494873411, 17429151545280784848, 17459633816896072833, 17488802171734223483, 17516729040362557555], [13394395925331540276, 13373669846342667515, 13339283976270797781, 13291469121796926352, 13230537685437633193, 13156873914248131406, 13070922610465615427, 12973177017323385261, 12864166558612706442, 12744445018737499570, 12614579622509081591, 12475141332639330793, 12326696546253030504, 12169800252712636349, 12004990620715576015, 11832784914988953219, 11653676600285343501, 11468133468900820220, 11276596622804765224, 11079480147913074817, 10877171331842184976, 10670031294264565544, 10458395918229235294, 10242576989783663782, 10022863470854620690, 9799522846027834422, 9572802497374471416, 9342931072804782692, 9110119822726249200, 8874563887261414237, 8636443522185908582, 8395925256327810394, 8153162976657400566, 7908298939898775326, 7661464711390701813, 7412782033264428007, 7162363624915538277, 6910313919326702050, 6656729739129519800, 6401700916440947262, 6145310860523338993, 5887637077236009178, 5628751644100257517, 5368721644611704239, 5107609565220473015, 4845473658173759454, 4582368273185691515, 4318344160672554423, 4053448749071838189, 3787726398554081982, 3521218633238922392, 3253964353842060314, 2986000032508402525, 2717359891428342676, 2448076066688662032, 2178178758676297668, 1907696370231568263, 1636655633636620458, 1365081727424088743, 1092998383899474663, 820427988187790575, 547391669539853906, 273909385565573767, 0], [0, 41209951391490932, 161066809685364752, 352423700574957752, 606476183771433412, 913237578489603244, 1262053456519529913, 1642106453285227608, 2042869934064967257, 2454481086534512826, 2868017786129603940, 3275676480649104639, 3670858564196328814, 4048179440333030111, 4403417747138329709, 4733422636151217740, 5035995419751097385, 5309759188183659337, 5554026861244392613, 5768675085421336299, 5954028715662761813, 6110758466968093175, 6239792704174559093, 6342243208862173476, 6419344037389011556, 6472402172386779924, 6502758486349594223, 6511757508113979381, 6500724554184450827, 6470948914671371507, 6423671938187236460, 6360079021424069021, 6281294664817619728, 6188379898580756733, 6082331510040024489, 5964082612632243924, 5834504189594535209, 5694407322630507657, 5544545879378460417, 5385619485187693486, 5218276646323496624, 5043117924926952421, 4860699092324645751, 4671534207890070428, 4476098586684580514, 4274831631455336448, 4068139513987607058, 3856397697909669704, 3639953300325639423, 3419127293503634393, 3194216550592855474, 2965495741237334342, 2733219084197266537, 2497621964839273604, 2258922425738664953, 2017322538746493042, 1773009666786892542, 1526157623423655962, 1276927737913468628, 1025469833080312528, 771923122926541133, 516417036459837347, 259071973775482608, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5206211990824346719, 32008520637305136780, 54091388783966868655, 71681482207444199354, 85152286768749069907, 94962863335861037713, 101608625191609250588, 105584650379957526207, 107360477276983333991, 107364523225828965618, 105976009401405970837, 103522368002495369638, 100280386108654888420, 96479687948705463068, 92307501766543135604, 87913960724064706292, 83417434232939429711, 78909575615798805065, 74459910228212420269, 70119884226831189522, 65926357514251174606, 61904563545385583086, 58070580685565228710, 54433370159656936770, 50996438419098338142, 47759179917826444814, 44717951862101132666, 41866926839422100089, 39198763204890003822, 36705127233593531946, 34377095626498021422, 32205462123831748380, 30180967776819773953, 28294470840940704073, 26537069235083152222, 24900185999451326885, 23375626114623713113, 21955611350199050642, 20632798434309677976, 19400284721798570070, 18251604642874741269, 17180719496205187443, 16182002577550278788, 15250221179646671990, 14380516638355811129, 13568383315505671945, 12809647185191184287, 12100444515269089773, 11437200999458049427, 10816611589846115464, 10235621198306408601, 9691406373200144321, 9181358010711015372], [13465242536011447616, 13458209854673254350, 13437161844091425739, 13402246841472876540, 13353706341479215039, 13291866875057787942, 13217129530281517632, 13129957859265659834, 13030864952983086201, 12920400421634376446, 12799137911340028351, 12667663643236849173, 12526566303421493087, 12376428462065889464, 12217819571368193034, 12051290491960581413, 11877369427445512234, 11696559104361976436, 11509335015335635437, 11316144540876772666, 11117406774881962124, 10913512895752199406, 10704826945536257467, 10491686901015148583, 10274405941410277131, 10053273836374731945, 9828558394586579472, 9600506927438959444, 9369347694080347925, 9135291303600359591, 8898532057748632967, 8659249223503585889, 8417608229352980616, 8173761782564269395, 7927850907233338098, 7680005904696050699, 7430347239126458269, 7178986351958173604, 6926026409255386605, 6671562986409971037, 6415684694615931817, 6158473753522322554, 5900006514329265543, 5640353937398050223, 5379582028217353928, 5117752235319582663, 4854921813485909812, 4591144155324149228, 4326469094055915065, 4060943180112437276, 3794609933914321468, 3527510077000808312, 3259681743479277517, 2991160673585886656, 2721980390982990878, 2452172365267759658, 2181766161028436638, 1910789574659133560, 1639268760030023923, 1367228344006414586, 1094691532716551172, 821680209383316752, 548215024458418898, 274315478728484070], [54836037330496602505, 54271870448538076583, 53352830555341664802, 52109040820000648885, 50579449896851088140, 48809126504597380757, 46846402494247602360, 44740159101767231613, 42537485207912260101, 40281849294786971516, 38011838644627634771, 35760445420540298746, 33554827703522236575, 31416445718866580703, 29361466012783930951, 27401333535520980800, 25543427405469675205, 23791735445568704523, 22147501734942793231, 20609818216495869512, 19176144859212934679, 17842752842074334463, 16605092047087365050, 15458088391577649584, 14396378814349957378, 13414492625225934991, 12506987903904231749, 11668551054542037405, 10894066749045881571, 10178664503434741181, 9517747141888079036, 8907005479168085661, 8342422728292274656, 7820271429435643861, 7337105097593109484, 6889746292529820464, 6475272413288164775, 6091000198049730962, 5734469655720551819, 5403427956480890150, 5095813654360953541, 4809741496804291334, 4543487986735461627, 4295477795744625915, 4064271077674731655, 3848551696160717065, 3647116354354340216, 3458864597672112329, 3282789648969621088, 3117970028551110372, 2963561907692953340, 2818792142991729045, 2682951939154853967, 2555391089314511577, 2435512744174302438, 2322768664003223616, 2216654910460870981, 2116707938317489502, 2022501050213607602, 1933641180611023849, 1849765977969552519, 1770541156910506099, 1695658094680396286, 1624831648598658901], 614891469123651721, 27081210547158384745, 19396512365035178888, 19368203806191992126, 19368203806191992127, 13685642793144261137⟩
set_option maxRecDepth 100000 in
def SH3c_t4 : List TCell := [⟨0, 461168601842738790, 2, 13465242536011447616, 13383609448360928128, 28⟩, ⟨461168601842738790, 922337203685477580, 4, 13447255551344877358, 13330786446126010816, 29⟩, ⟨922337203685477580, 1383505805528216371, 5, 13393619496421658527, 13243755802326525444, 28⟩, ⟨1383505805528216371, 1844674407370955161, 7, 13305280413043948543, 13123941227516409394, 28⟩, ⟨1844674407370955161, 2305843009213693952, 8, 13183725216491734135, 12973177017323385261, 28⟩, ⟨2305843009213693952, 2767011611056432742, 10, 13030864952983086201, 12793582843849507420, 27⟩, ⟨2767011611056432742, 3228180212899171532, 12, 12848901311831677293, 12587439557891913682, 27⟩, ⟨3228180212899171532, 3689348814741910323, 13, 12640195241675650205, 12357079171740305109, 26⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12407151699355767191, 11237606921968162502, 33⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11276827855209614921, 9889278081955042264, 30⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9918858301629167563, 8395925256327810394, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8417608229352980616, 6809059203352233737, 26⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6824416345907544442, 5159915693172764552, 22⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5170200018739639342, 3467826297583640910, 19⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3474001511435198515, 1745137285116212963, 14⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1747940784227431715, 1165603435155189148, 10⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1167416263868299184, 777986749837140915, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 779171479709452481, 519051255357309289, 8⟩, ⟨17900173545007218688, 18082363721241329664, 63, 519830807478607000, 346205208632458233, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 346720438575362036, 230878693955536306, 8⟩, ⟨18203823472226861056, 18284797006054424576, 64, 231220220337895477, 153952073882627221, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 154178894428492593, 102649957342241249, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 102800790469375206, 68440089115263351, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 68540476112592898, 45629578029156152, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45696427808788105, 30421332231676764, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30465866038299021, 0, 7⟩]
def SH3c_L : List (ACell × List TCell) := [(SH3c_a0, SH3c_t0), (SH3c_a1, SH3c_t1), (SH3c_a2, SH3c_t2), (SH3c_a3, SH3c_t3), (SH3c_a4, SH3c_t4)]

set_option maxRecDepth 100000 in
theorem SH3c_pre0 : cellPre SH3c_a0 SH3c_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_pre1 : cellPre SH3c_a1 SH3c_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_pre2 : cellPre SH3c_a2 SH3c_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_pre3 : cellPre SH3c_a3 SH3c_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_pre4 : cellPre SH3c_a4 SH3c_t4 = true := by decide +kernel
def SH3c_S0_0 : List (ACell × List TCell) := [(SH3c_a0, SH3c_t0)]
def SH3c_S0_1 : List (ACell × List TCell) := [(SH3c_a1, SH3c_t1)]
def SH3c_S0_2 : List (ACell × List TCell) := [(SH3c_a2, SH3c_t2)]
def SH3c_S0_3 : List (ACell × List TCell) := [(SH3c_a3, SH3c_t3)]
def SH3c_S0_4 : List (ACell × List TCell) := [(SH3c_a4, SH3c_t4)]
theorem SH3c_split0 : SH3c_L = SH3c_S0_0 ++ SH3c_S0_1 ++ SH3c_S0_2 ++ SH3c_S0_3 ++ SH3c_S0_4 := rfl
set_option maxRecDepth 100000 in
theorem SH3c_c0_0 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_c0_1 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_c0_2 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_c0_3 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S0_3) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_c0_4 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S0_4) zc zs 10 0 c s) = true := by decide +kernel
def SH3c_S10_0 : List (ACell × List TCell) := [(SH3c_a0, SH3c_t0), (SH3c_a1, SH3c_t1), (SH3c_a2, SH3c_t2)]
def SH3c_S10_1 : List (ACell × List TCell) := [(SH3c_a3, SH3c_t3), (SH3c_a4, SH3c_t4)]
theorem SH3c_split10 : SH3c_L = SH3c_S10_0 ++ SH3c_S10_1 := rfl
set_option maxRecDepth 100000 in
theorem SH3c_c10_0 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_c10_1 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S10_1) zc zs 10 10 c s) = true := by decide +kernel
def SH3c_S20_0 : List (ACell × List TCell) := [(SH3c_a0, SH3c_t0), (SH3c_a1, SH3c_t1), (SH3c_a2, SH3c_t2)]
def SH3c_S20_1 : List (ACell × List TCell) := [(SH3c_a3, SH3c_t3), (SH3c_a4, SH3c_t4)]
theorem SH3c_split20 : SH3c_L = SH3c_S20_0 ++ SH3c_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH3c_c20_0 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_c20_1 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH3c_S30_0 : List (ACell × List TCell) := [(SH3c_a0, SH3c_t0), (SH3c_a1, SH3c_t1), (SH3c_a2, SH3c_t2), (SH3c_a3, SH3c_t3), (SH3c_a4, SH3c_t4)]
theorem SH3c_split30 : SH3c_L = SH3c_S30_0 := rfl
set_option maxRecDepth 100000 in
theorem SH3c_c30_0 : (match rot SH3c_z0c SH3c_z0s SH3c_z0c SH3c_z0s, zpow SH3c_z0c SH3c_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH3c_S30_0) zc zs 3 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_gm : (SH3c_L.all fun x => x.2.all fun t => decide (t.G ≤ 33)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH3c_cov : aCover 5534023222112865484 5995191823955604276 SH3c_L = true := by decide +kernel

theorem SH3c_preAll : ∀ x ∈ SH3c_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH3c_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact SH3c_pre0
  · exact SH3c_pre1
  · exact SH3c_pre2
  · exact SH3c_pre3
  · exact SH3c_pre4

theorem SH3c_gmAll : ∀ x ∈ SH3c_L, ∀ t ∈ x.2, t.G ≤ 33 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH3c_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH3c_cenAll : ∀ x ∈ SH3c_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 33 := SH3c_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 33) by omega) with h | h | h | h
  · rw [SH3c_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx | hx
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S0_0 10 0 SH3c_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S0_1 10 0 SH3c_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S0_2 10 0 SH3c_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S0_3 10 0 SH3c_c0_3 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S0_4 10 0 SH3c_c0_4 x hx t ht g (by omega) (by omega) hg
  · rw [SH3c_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S10_0 10 10 SH3c_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S10_1 10 10 SH3c_c10_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH3c_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S20_0 10 20 SH3c_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S20_1 10 20 SH3c_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH3c_split30] at hx
    exact slice_range_sound SH3c_z0c SH3c_z0s SH3c_base_cos SH3c_base_sin SH3c_S30_0 3 30 SH3c_c30_0 x hx t ht g (by omega) (by omega) hg

theorem SH3c_cover : WDB234SI.CellsCover (3 / 10) (13 / 40) :=
  cover_of_kernel2 SH3c_L 5534023222112865484 5995191823955604276 (3 / 10) (13 / 40) (by norm_num [vz, D]) (by norm_num [vz, D]) SH3c_preAll SH3c_cenAll SH3c_cov

end WDG234SK

open Real MeasureTheory Set

namespace WDB234S5

theorem cauchy_laplace {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * Real.cos (t * s) = a / (a ^ 2 + t ^ 2) := by
  set z : ℂ := (-a : ℂ) + (t : ℂ) * Complex.I with hz
  have hre : z.re < 0 := by simp [hz]; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hpt : ∀ s : ℝ, Real.exp (-a * s) * Real.cos (t * s) = RCLike.re (Complex.exp (z * s)) := by
    intro s
    rw [RCLike.re_to_complex, Complex.exp_re]
    simp [hz, Complex.mul_re, Complex.mul_im]
  simp_rw [hpt]
  rw [integral_re hint, h]
  have hz0 : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hz] at this; linarith
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, RCLike.re_to_complex]
  rw [Complex.div_re]
  simp [hz, Complex.normSq_apply]
  first | (field_simp; ring) | field_simp | ring

theorem tent_cos {L : ℝ} (hL : 0 < L) (y : ℝ) : 0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (y * t) := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    apply intervalIntegral.integral_nonneg hL.le
    intro t ht
    simp only [zero_mul, Real.cos_zero, mul_one]
    have : t / L ≤ 1 := (div_le_one hL).2 ht.2
    linarith
  · have hd : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt
        (fun t => (1 - t / L) * (Real.sin (y * t) / y) - Real.cos (y * t) / (L * y ^ 2))
        ((1 - t / L) * Real.cos (y * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => y * t) y t := by simpa using (hasDerivAt_id t).const_mul y
      have hs := (h1.sin).div_const y
      have hc := (h1.cos).div_const (L * y ^ 2)
      have hl : HasDerivAt (fun t => 1 - t / L) (-(1 / L)) t := by
        simpa using ((hasDerivAt_id t).div_const L).const_sub 1
      have := (hl.mul hs).sub hc
      have hL0 : L ≠ 0 := hL.ne'
      exact this.congr_deriv (by first | (field_simp; ring) | field_simp | ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1 - x / L) * Real.cos (y * x))).intervalIntegrable 0 L)]
    have e : ((1 - L / L) * (Real.sin (y * L) / y) - Real.cos (y * L) / (L * y ^ 2)) -
        ((1 - 0 / L) * (Real.sin (y * 0) / y) - Real.cos (y * 0) / (L * y ^ 2)) =
        (1 - Real.cos (y * L)) / (L * y ^ 2) := by
      rw [div_self hL.ne']; simp; ring
    rw [e]
    apply div_nonneg (by linarith [Real.cos_le_one (y * L)])
    positivity

theorem tent_cauchy_pd {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by
  set F : ℝ → ℝ → ℝ := fun t s => (a * (1 - t / L) * Real.cos (ξ * t)) * (Real.exp (-a * s) * Real.cos (t * s)) with hF
  have hrow : ∀ t, (1 - t / L) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) = ∫ s in Ioi (0 : ℝ), F t s := by
    intro t
    simp only [hF]
    rw [integral_const_mul, cauchy_laplace ha t]
    have : 0 < a ^ 2 + t ^ 2 := by positivity
    field_simp
  simp_rw [hrow]
  rw [intervalIntegral.integral_of_le hL.le]
  -- Fubini
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    fun_prop
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun t : ℝ => a * |1 - t / L|) (volume.restrict (Ioc (0 : ℝ) L)) := by
      have : IntegrableOn (fun t : ℝ => a * |1 - t / L|) (Icc 0 L) :=
        (by fun_prop : Continuous (fun t : ℝ => a * |1 - t / L|)).continuousOn.integrableOn_Icc
      exact this.mono_set Ioc_subset_Icc_self
    have hg : Integrable (fun s : ℝ => Real.exp (-a * s)) (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine (hf.mul_prod hg).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (ξ * t)
    have h2 := Real.abs_cos_le_one (t * s)
    have h3 : 0 ≤ |a| := abs_nonneg a
    rw [abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
    have h4 : 0 ≤ |1 - t / L| := abs_nonneg _
    have h5 : 0 < Real.exp (-a * s) := Real.exp_pos _
    calc a * |1 - t / L| * |Real.cos (ξ * t)| * (Real.exp (-a * s) * |Real.cos (t * s)|)
        ≤ a * |1 - t / L| * 1 * (Real.exp (-a * s) * 1) := by gcongr
      _ = a * |1 - t / L| * Real.exp (-a * s) := by ring
  rw [integral_integral_swap hint]
  apply integral_nonneg
  intro s
  show (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) L, F t s
  rw [← intervalIntegral.integral_of_le hL.le]
  have e : ∀ t, F t s = (a * Real.exp (-a * s) / 2) *
      ((1 - t / L) * Real.cos ((s - ξ) * t) + (1 - t / L) * Real.cos ((s + ξ) * t)) := by
    intro t
    simp only [hF]
    rw [show (s - ξ) * t = t * s - ξ * t by ring, show (s + ξ) * t = t * s + ξ * t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add]
  · exact mul_nonneg (by positivity) (add_nonneg (tent_cos hL _) (tent_cos hL _))
  · exact ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

end WDB234S5

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral

noncomputable def Sc (a t : ℝ) : ℝ := a ^ 2 / (a ^ 2 + t ^ 2)
noncomputable def S1 (a t : ℝ) : ℝ := -(2 * a ^ 2 * t) / (a ^ 2 + t ^ 2) ^ 2
noncomputable def S2 (a t : ℝ) : ℝ := 2 * a ^ 2 * (3 * t ^ 2 - a ^ 2) / (a ^ 2 + t ^ 2) ^ 3

lemma den_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < a ^ 2 + t ^ 2 := by positivity

lemma hasDerivAt_den (a t : ℝ) : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * t) t := by
  have h := ((hasDerivAt_id t).pow 2).const_add (a ^ 2)
  exact h.congr_deriv (by norm_num)

lemma hasDerivAt_Sc {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (Sc a) (S1 a t) t := by
  have hd := den_pos ha t
  have h := (hasDerivAt_const t (a ^ 2)).div (hasDerivAt_den a t) hd.ne'
  have e : (0 * (a ^ 2 + t ^ 2) - a ^ 2 * (2 * t)) / (a ^ 2 + t ^ 2) ^ 2 = S1 a t := by
    unfold S1; ring
  exact (h.congr_deriv e : _)

lemma hasDerivAt_S1 {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (S1 a) (S2 a t) t := by
  have hd := den_pos ha t
  have hN : HasDerivAt (fun t : ℝ => -(2 * a ^ 2 * t)) (-(2 * a ^ 2)) t := by
    have h := ((hasDerivAt_id t).const_mul (2 * a ^ 2)).neg
    exact h.congr_deriv (by simp)
  have hD : HasDerivAt (fun t : ℝ => (a ^ 2 + t ^ 2) ^ 2) (2 * (a ^ 2 + t ^ 2) * (2 * t)) t := by
    have h := (hasDerivAt_den a t).pow 2
    exact h.congr_deriv (by norm_num)
  have h := hN.div hD (pow_ne_zero 2 hd.ne')
  have e : (-(2 * a ^ 2) * (a ^ 2 + t ^ 2) ^ 2 - -(2 * a ^ 2 * t) * (2 * (a ^ 2 + t ^ 2) * (2 * t))) /
      ((a ^ 2 + t ^ 2) ^ 2) ^ 2 = S2 a t := by
    have hd' : a ^ 2 + t ^ 2 ≠ 0 := hd.ne'
    unfold S2; field_simp; ring
  exact (h.congr_deriv e : _)

lemma Sc_cont {a : ℝ} (ha : 0 < a) : Continuous (Sc a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Sc ha t).continuousAt

lemma S1_cont {a : ℝ} (ha : 0 < a) : Continuous (S1 a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_S1 ha t).continuousAt

lemma S2_cont {a : ℝ} (ha : 0 < a) : Continuous (S2 a) := by
  have h : ∀ t, (a ^ 2 + t ^ 2) ^ 3 ≠ 0 := fun t => pow_ne_zero 3 (den_pos ha t).ne'
  exact (by fun_prop : Continuous fun t : ℝ => 2 * a ^ 2 * (3 * t ^ 2 - a ^ 2)).div
    (by fun_prop : Continuous fun t : ℝ => (a ^ 2 + t ^ 2) ^ 3) h

lemma Sc_nonneg (a t : ℝ) : 0 ≤ Sc a t := by unfold Sc; positivity

lemma Sc_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) : Sc a t ≤ 1 := by
  unfold Sc; rw [div_le_one (den_pos ha t)]; nlinarith [sq_nonneg t]

lemma Sc_zero {a : ℝ} (ha : 0 < a) : Sc a 0 = 1 := by
  unfold Sc; have : a ^ 2 ≠ 0 := by positivity
  simp [this]

lemma S1_nonpos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : S1 a t ≤ 0 := by
  unfold S1
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have : 0 ≤ 2 * a ^ 2 * t := by positivity
  linarith

lemma S1_one {a : ℝ} : S1 a 1 = -(2 * a ^ 2) / (a ^ 2 + 1) ^ 2 := by
  unfold S1; norm_num

lemma S2_nonneg {a t : ℝ} (ha : 0 < a) (ht : a ^ 2 ≤ 3 * t ^ 2) : 0 ≤ S2 a t := by
  unfold S2
  apply div_nonneg _ (by have := den_pos ha t; positivity)
  have : 0 ≤ 3 * t ^ 2 - a ^ 2 := by linarith
  positivity

lemma S2_nonpos {a t : ℝ} (ha : 0 < a) (ht : 3 * t ^ 2 ≤ a ^ 2) : S2 a t ≤ 0 := by
  unfold S2
  apply div_nonpos_of_nonpos_of_nonneg _ (by have := den_pos ha t; positivity)
  have : 3 * t ^ 2 - a ^ 2 ≤ 0 := by linarith
  have h2 : 0 ≤ 2 * a ^ 2 := by positivity
  nlinarith

lemma w_nonneg (ξ t : ℝ) : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]

lemma w_le_two (ξ t : ℝ) : 1 - Real.cos (ξ * t) ≤ 2 := by linarith [Real.neg_one_le_cos (ξ * t)]

lemma sin_int_le {a ξ L : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, Sc a t * Real.sin (ξ * t) ≤ 3 / ξ := by
  have hv : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (fun t => -Real.cos (ξ * t) / ξ) (Real.sin (ξ * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => ξ * t) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    have h := (h1.cos.neg).div_const ξ
    exact h.congr_deriv (by rw [neg_mul, neg_neg, mul_div_assoc, div_self hξ.ne', mul_one])
  have hu : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (Sc a) (S1 a t) t := fun t _ => hasDerivAt_Sc ha t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((S1_cont ha).intervalIntegrable 0 L)
    ((by fun_prop : Continuous (fun t => Real.sin (ξ * t))).intervalIntegrable 0 L)
  rw [hibp]
  have hb : ∫ t in (0 : ℝ)..L, S1 a t * (-Real.cos (ξ * t) / ξ) ≥ ∫ t in (0 : ℝ)..L, S1 a t / ξ := by
    apply intervalIntegral.integral_mono_on hL ((S1_cont ha).div_const ξ |>.intervalIntegrable 0 L)
      (((S1_cont ha).mul (by fun_prop : Continuous (fun t => -Real.cos (ξ * t) / ξ))).intervalIntegrable 0 L)
    intro t ht
    have h1 := S1_nonpos ha ht.1
    have h2 := Real.neg_one_le_cos (ξ * t)
    show S1 a t / ξ ≤ S1 a t * (-Real.cos (ξ * t) / ξ)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hξ]
    nlinarith
  have hftc : ∫ t in (0 : ℝ)..L, S1 a t / ξ = (Sc a L - Sc a 0) / ξ := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Sc ha t)
      ((S1_cont ha).intervalIntegrable 0 L)]
  rw [hftc] at hb
  have hS0 := Sc_zero ha
  rw [hS0] at hb
  have hSL := Sc_nonneg a L
  have hSL1 := Sc_le_one ha L
  have hc := Real.neg_one_le_cos (ξ * L)
  have hc1 := Real.cos_le_one (ξ * L)
  have hcos0 : Real.cos (ξ * 0) = 1 := by simp
  rw [hcos0, hS0]
  have k1 : Sc a L * (-Real.cos (ξ * L) / ξ) ≤ 1 / ξ := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hξ]; nlinarith
  have k2 : (Sc a L - 1) / ξ ≥ -1 / ξ := by
    rw [ge_iff_le, div_le_div_iff_of_pos_right hξ]; linarith
  have k3 : (3 : ℝ) / ξ = 1 / ξ + 1 / ξ + 1 / ξ := by ring
  have k4 : (1 : ℝ) * (-1 / ξ) = -1 / ξ := by ring
  rw [k4]
  have k5 : -1 / ξ = -(1 / ξ) := by ring
  linarith

lemma tent_part {a ξ Λ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hΛ : 0 < Λ) :
    -(5 / Λ) ≤ ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (1 - Real.cos (ξ * t)) * S2 a t := by
  have h1 : ∀ t, HasDerivAt (fun t => ξ * t) ξ t := fun t => by simpa using (hasDerivAt_id t).const_mul ξ
  have hT : ∀ t, HasDerivAt (fun t => 1 - t / Λ) (-(1 / Λ)) t := fun t => by
    simpa using ((hasDerivAt_id t).div_const Λ).const_sub 1
  -- first integration by parts: u = T·w, v = S1
  set u' : ℝ → ℝ := fun t => -(1 / Λ) * (1 - Real.cos (ξ * t)) + (1 - t / Λ) * (Real.sin (ξ * t) * ξ) with hu'
  have hu : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (fun t => (1 - t / Λ) * (1 - Real.cos (ξ * t))) (u' t) t := by
    intro t _
    have hw : HasDerivAt (fun t => 1 - Real.cos (ξ * t)) (Real.sin (ξ * t) * ξ) t := by
      have h := ((h1 t).cos).const_sub 1
      exact h.congr_deriv (by ring)
    have h := (hT t).mul hw
    exact h.congr_deriv (by first | (simp only [hu']; done) | (simp only [hu']; ring))
  have hv : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (S1 a) (S2 a t) t := fun t _ => hasDerivAt_S1 ha t
  have hu'c : Continuous u' := by simp only [hu']; fun_prop
  have I1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv (hu'c.intervalIntegrable 0 Λ)
    ((S2_cont ha).intervalIntegrable 0 Λ)
  have b0 : (1 - Λ / Λ) * (1 - Real.cos (ξ * Λ)) * S1 a Λ - (1 - 0 / Λ) * (1 - Real.cos (ξ * 0)) * S1 a 0 = 0 := by
    rw [div_self hΛ.ne']; simp
  rw [b0, zero_sub] at I1
  -- split -∫ u' S1 = (1/Λ)∫ w S1 − ξ ∫ T sin S1
  have hA : Continuous (fun t => (1 - Real.cos (ξ * t)) * S1 a t) := by
    have := S1_cont ha; fun_prop
  have hB : Continuous (fun t => (1 - t / Λ) * Real.sin (ξ * t) * S1 a t) := by
    have := S1_cont ha; fun_prop
  have esplit : ∫ t in (0 : ℝ)..Λ, u' t * S1 a t =
      -(1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) +
        ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * Real.sin (ξ * t) * S1 a t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hA.const_mul _).intervalIntegrable 0 Λ) ((hB.const_mul _).intervalIntegrable 0 Λ)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hu']; ring
  -- bound A: (1/Λ) ∫ w S1 ≥ −2/Λ
  have hAb : ∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t ≥ ∫ t in (0 : ℝ)..Λ, 2 * S1 a t := by
    apply intervalIntegral.integral_mono_on hΛ.le (((S1_cont ha).const_mul 2).intervalIntegrable 0 Λ) (hA.intervalIntegrable 0 Λ)
    intro t ht
    have := S1_nonpos ha ht.1
    have := w_le_two ξ t
    nlinarith
  have hA2 : ∫ t in (0 : ℝ)..Λ, 2 * S1 a t = 2 * (Sc a Λ - Sc a 0) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_Sc ha t) ((S1_cont ha).intervalIntegrable 0 Λ)]
  -- second integration by parts: ∫ T sin S1 = (1/Λ) ∫ sin S − ξ ∫ T cos S
  set u2' : ℝ → ℝ := fun t => -(1 / Λ) * Real.sin (ξ * t) + (1 - t / Λ) * (Real.cos (ξ * t) * ξ) with hu2'
  have hu2 : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (fun t => (1 - t / Λ) * Real.sin (ξ * t)) (u2' t) t := by
    intro t _
    have h := (hT t).mul ((h1 t).sin)
    exact h.congr_deriv (by first | (simp only [hu2']; done) | (simp only [hu2']; ring))
  have hv2 : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (Sc a) (S1 a t) t := fun t _ => hasDerivAt_Sc ha t
  have hu2'c : Continuous u2' := by simp only [hu2']; fun_prop
  have I2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2 (hu2'c.intervalIntegrable 0 Λ)
    ((S1_cont ha).intervalIntegrable 0 Λ)
  have b2 : (1 - Λ / Λ) * Real.sin (ξ * Λ) * Sc a Λ - (1 - 0 / Λ) * Real.sin (ξ * 0) * Sc a 0 = 0 := by
    rw [div_self hΛ.ne']; simp
  rw [b2, zero_sub] at I2
  have hC : Continuous (fun t => Sc a t * Real.sin (ξ * t)) := by have := Sc_cont ha; fun_prop
  have hD : Continuous (fun t => (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t)) := by
    have : Continuous (fun t => a ^ 2 / (a ^ 2 + t ^ 2)) := Sc_cont ha
    fun_prop
  have esplit2 : ∫ t in (0 : ℝ)..Λ, u2' t * Sc a t =
      -(1 / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) +
        ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hC.const_mul _).intervalIntegrable 0 Λ) ((hD.const_mul _).intervalIntegrable 0 Λ)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hu2', Sc]; ring
  have eB : ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * Real.sin (ξ * t) * S1 a t =
      ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * Real.sin (ξ * t) * S1 a t := rfl
  have hPD := WDB234S5.tent_cauchy_pd ha hΛ ξ
  have hsin := sin_int_le ha hξ hΛ.le
  have hS0 := Sc_zero ha
  have hSΛ := Sc_nonneg a Λ
  -- assemble
  rw [I1, esplit]
  rw [esplit2] at I2
  -- I2 : ∫ T sin S1 = -( -(1/Λ) ∫ S sin + ξ ∫ T S cos )
  rw [I2]
  have hAΛ : (1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) ≥ (1 / Λ) * (2 * (Sc a Λ - Sc a 0)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hsinΛ : (ξ / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) ≤ (ξ / Λ) * (3 / ξ) :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  have e3 : (ξ / Λ) * (3 / ξ) = 3 / Λ := by
    rw [div_mul_div_comm, mul_comm ξ 3, mul_div_mul_right _ _ hξ.ne']
  have hPD' : 0 ≤ ξ * ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) :=
    mul_nonneg (mul_nonneg hξ.le hξ.le) hPD
  rw [hS0] at hAΛ
  have e4 : (1 / Λ) * (2 * (Sc a Λ - 1)) ≥ -(2 / Λ) := by
    have : (1 / Λ) * (2 * (Sc a Λ - 1)) = 2 * Sc a Λ / Λ - 2 / Λ := by ring
    rw [this]; have : 0 ≤ 2 * Sc a Λ / Λ := div_nonneg (mul_nonneg (by norm_num) hSΛ) hΛ.le
    linarith
  have e5 : -(-(1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) +
      ξ * -(-(1 / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) +
        ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t))) =
      (1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) -
        (ξ / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) +
          ξ * ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by ring
  have e6 : (5 : ℝ) / Λ = 2 / Λ + 3 / Λ := by ring
  first
    | (rw [e5]; linarith)
    | (linarith)

theorem dipole {a ξ Λ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hξ : 0 < ξ) (hΛ : 1 ≤ Λ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hp0 : 0 ≤ ψ 0) (hup : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ ψ 0 * (1 - t / Λ)) :
    -(ψ 0 * (5 / Λ + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2)) - 2 * ∫ t in (a / √3)..1, (ψ 0 - ψ t) * S2 a t
      ≤ ∫ t in (0 : ℝ)..1, ψ t * S2 a t * (1 - Real.cos (ξ * t)) := by
  have hΛ0 : 0 < Λ := by linarith
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs0 : 0 ≤ a / √3 := by positivity
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) ha1
  have hsq : (a / √3) ^ 2 = a ^ 2 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  set T : ℝ → ℝ := fun t => 1 - t / Λ with hTdef
  set w : ℝ → ℝ := fun t => 1 - Real.cos (ξ * t) with hwdef
  have cS2 := S2_cont ha
  have cT : Continuous T := by simp only [hTdef]; fun_prop
  have cw : Continuous w := by simp only [hwdef]; fun_prop
  -- E1: pointwise split ψ S2 w = ψ0 (T w S2) − (ψ0 T − ψ) S2 w
  have cX : Continuous (fun t => T t * w t * S2 a t) := by fun_prop
  have cY : Continuous (fun t => (ψ 0 * T t - ψ t) * S2 a t * w t) := by fun_prop
  have E1 : ∫ t in (0 : ℝ)..1, ψ t * S2 a t * (1 - Real.cos (ξ * t)) =
      ψ 0 * (∫ t in (0 : ℝ)..1, T t * w t * S2 a t) - ∫ t in (0 : ℝ)..1, (ψ 0 * T t - ψ t) * S2 a t * w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((cX.const_mul _).intervalIntegrable 0 1) (cY.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hTdef, hwdef]; ring
  -- E2: ∫₀¹ = ∫₀^Λ − ∫₁^Λ
  have E2 : ∫ t in (0 : ℝ)..1, T t * w t * S2 a t =
      (∫ t in (0 : ℝ)..Λ, T t * w t * S2 a t) - ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cX.intervalIntegrable 0 1) (cX.intervalIntegrable 1 Λ)]
    ring
  -- B1: tent part
  have B1 : -(5 / Λ) ≤ ∫ t in (0 : ℝ)..Λ, T t * w t * S2 a t := tent_part ha hξ hΛ0
  -- B2: the [1, Λ] piece
  have B2 : ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t ≤ 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 := by
    have hm : ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t ≤ ∫ t in (1 : ℝ)..Λ, 2 * S2 a t := by
      apply intervalIntegral.integral_mono_on hΛ (cX.intervalIntegrable 1 Λ) ((cS2.const_mul 2).intervalIntegrable 1 Λ)
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have hS : 0 ≤ S2 a t := S2_nonneg ha (by nlinarith)
      have hT0 : 0 ≤ T t := by
        simp only [hTdef]; have : t / Λ ≤ 1 := (div_le_one hΛ0).2 ht.2
        linarith
      have hT1 : T t ≤ 1 := by
        simp only [hTdef]; have : 0 ≤ t / Λ := div_nonneg (by linarith) hΛ0.le
        linarith
      have hw0 : 0 ≤ w t := w_nonneg ξ t
      have hw2 : w t ≤ 2 := w_le_two ξ t
      have : T t * w t ≤ 2 := by nlinarith
      have : 0 ≤ T t * w t := mul_nonneg hT0 hw0
      nlinarith
    have hf : ∫ t in (1 : ℝ)..Λ, 2 * S2 a t = 2 * (S1 a Λ - S1 a 1) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_S1 ha t) (cS2.intervalIntegrable 1 Λ)]
    have hS1Λ := S1_nonpos ha hΛ0.le
    have hS11 : S1 a 1 = -(2 * a ^ 2) / (a ^ 2 + 1) ^ 2 := S1_one
    have e : 2 * (S1 a Λ - S1 a 1) = 2 * S1 a Λ + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 := by rw [hS11]; ring
    linarith
  -- B3: the χ part
  have B3 : ∫ t in (0 : ℝ)..1, (ψ 0 * T t - ψ t) * S2 a t * w t ≤ 2 * ∫ t in (a / √3)..1, (ψ 0 - ψ t) * S2 a t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cY.intervalIntegrable 0 (a / √3)) (cY.intervalIntegrable (a / √3) 1)]
    have hL : ∫ t in (0 : ℝ)..(a / √3), (ψ 0 * T t - ψ t) * S2 a t * w t ≤ 0 := by
      have h0 : ∀ t ∈ Icc (0 : ℝ) (a / √3), (ψ 0 * T t - ψ t) * S2 a t * w t ≤ (fun _ : ℝ => (0 : ℝ)) t := ?_
      · have := intervalIntegral.integral_mono_on hs0 (cY.intervalIntegrable 0 (a / √3))
          ((continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable (μ := MeasureTheory.volume) 0 (a / √3)) h0
        simpa using this
      intro t ht
      have ht1 : t ≤ 1 := le_trans ht.2 hs1
      have hchi : 0 ≤ ψ 0 * T t - ψ t := by have := hup t ⟨ht.1, ht1⟩; simp only [hTdef]; linarith
      have hsq' : t ^ 2 ≤ (a / √3) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      have hS : S2 a t ≤ 0 := S2_nonpos ha (by rw [hsq] at hsq'; linarith)
      have hw0 : 0 ≤ w t := w_nonneg ξ t
      have : (ψ 0 * T t - ψ t) * S2 a t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hchi hS
      nlinarith
    have hR : ∫ t in (a / √3)..1, (ψ 0 * T t - ψ t) * S2 a t * w t ≤ ∫ t in (a / √3)..1, 2 * ((ψ 0 - ψ t) * S2 a t) := by
      apply intervalIntegral.integral_mono_on hs1 (cY.intervalIntegrable _ 1)
        ((by fun_prop : Continuous fun t => 2 * ((ψ 0 - ψ t) * S2 a t)).intervalIntegrable _ 1)
      intro t ht
      have ht0 : 0 ≤ t := le_trans hs0 ht.1
      have hchi : 0 ≤ ψ 0 * T t - ψ t := by have := hup t ⟨ht0, ht.2⟩; simp only [hTdef]; linarith
      have hTle : ψ 0 * T t ≤ ψ 0 := by
        simp only [hTdef]; have : 0 ≤ t / Λ := div_nonneg ht0 hΛ0.le
        nlinarith
      have hsq' : (a / √3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 ht.1 2
      have hS : 0 ≤ S2 a t := S2_nonneg ha (by rw [hsq] at hsq'; linarith)
      have hw0 : 0 ≤ w t := w_nonneg ξ t
      have hw2 : w t ≤ 2 := w_le_two ξ t
      have k1 : (ψ 0 * T t - ψ t) * S2 a t * w t ≤ (ψ 0 * T t - ψ t) * S2 a t * 2 :=
        mul_le_mul_of_nonneg_left hw2 (mul_nonneg hchi hS)
      have k2 : (ψ 0 * T t - ψ t) * S2 a t ≤ (ψ 0 - ψ t) * S2 a t := mul_le_mul_of_nonneg_right (by linarith) hS
      linarith
    rw [intervalIntegral.integral_const_mul] at hR
    linarith
  -- combine
  rw [E1, E2]
  have k : ψ 0 * ((∫ t in (0 : ℝ)..Λ, T t * w t * S2 a t) - ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t) ≥
      ψ 0 * (-(5 / Λ) - 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hp0; linarith
  have e : ψ 0 * (-(5 / Λ) - 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) = -(ψ 0 * (5 / Λ + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2)) := by ring
  linarith

theorem tS2_int_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∫ t in (a / √3)..1, t * S2 a t ≤ 9 / 8 := by
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs0 : 0 ≤ a / √3 := by positivity
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) ha1
  -- ∫ t S″ = [t S′] − ∫ S′ = t S′ − S
  have hd : ∀ t ∈ uIcc (a / √3) 1, HasDerivAt (fun t => t * S1 a t - Sc a t) (t * S2 a t) t := by
    intro t _
    have h := ((hasDerivAt_id t).mul (hasDerivAt_S1 ha t)).sub (hasDerivAt_Sc ha t)
    exact h.congr_deriv (by simp only [id_eq, one_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul (S2_cont ha)).intervalIntegrable _ _)]
  have hS11 : S1 a 1 ≤ 0 := S1_nonpos ha zero_le_one
  have hSc1 := Sc_nonneg a 1
  set s := a / √3 with hs
  have hsq : s ^ 2 = a ^ 2 / 3 := by rw [hs, div_pow, Real.sq_sqrt (by norm_num)]
  have hden : a ^ 2 + s ^ 2 = 4 * a ^ 2 / 3 := by rw [hsq]; ring
  have ha2 : 0 < a ^ 2 := by positivity
  have ha0 : a ≠ 0 := ha.ne'
  have hval : s * S1 a s - Sc a s = -(9 / 8) := by
    unfold S1 Sc
    rw [hden]
    have e1 : s * (-(2 * a ^ 2 * s) / (4 * a ^ 2 / 3) ^ 2) = -(2 * a ^ 2 * s ^ 2) / (4 * a ^ 2 / 3) ^ 2 := by ring
    rw [e1, hsq]
    field_simp
    ring
  have : 1 * S1 a 1 - Sc a 1 ≤ 0 := by linarith
  linarith

end WDB234SA

namespace WDB234SA

noncomputable def Rr (a t : ℝ) : ℝ := Real.sqrt (a * a + t * t)
noncomputable def cc (a : ℝ) : ℝ := Real.sqrt (1 + a * a)
noncomputable def iR (a t : ℝ) : ℝ := (Rr a t)⁻¹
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

lemma Rr_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rr a t :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos ha ha, mul_self_nonneg t])

lemma Rr_sq (a t : ℝ) : Rr a t * Rr a t = a * a + t * t :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t))

lemma iR_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < iR a t := inv_pos.2 (Rr_pos ha t)

lemma a2iR2_le {a : ℝ} (ha : 0 < a) (t : ℝ) : a * a * (iR a t * iR a t) ≤ 1 := by
  have hR := Rr_pos ha t
  have hs := Rr_sq a t
  have e : a * a * (iR a t * iR a t) = a * a / (Rr a t * Rr a t) := by unfold iR; rw [div_eq_mul_inv, mul_inv]
  rw [e, div_le_one (mul_pos hR hR), hs]; nlinarith [mul_self_nonneg t]

lemma tiR_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : t * iR a t ≤ 1 := by
  have hR := Rr_pos ha t
  have e : t * iR a t = t / Rr a t := by unfold iR; ring
  rw [e, div_le_one hR]
  unfold Rr
  calc t = Real.sqrt (t * t) := (Real.sqrt_mul_self ht).symm
    _ ≤ Real.sqrt (a * a + t * t) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg a])

lemma n1f_nonpos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : n1f a t ≤ 0 := by
  unfold n1f; have := iR_pos ha t; nlinarith

lemma q1f_nonpos {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (ht : 0 ≤ t) : q1f a e t ≤ 0 := by
  unfold q1f; have := iR_pos ha t; have : 0 ≤ e * (a * a) * t := by positivity
  have : 0 ≤ (iR a t * iR a t) * (iR a t * iR a t) := by positivity
  nlinarith

lemma one_le_qf {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) : 1 ≤ qf a e t := by
  unfold qf; have : 0 ≤ e * (a * a) * (iR a t * iR a t) := by have := iR_pos ha t; positivity
  linarith

lemma qf_le {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) : qf a e t ≤ 1 + e / 2 := by
  unfold qf
  have h := a2iR2_le ha t
  have : e * (a * a) * (iR a t * iR a t) = e * (a * a * (iR a t * iR a t)) := by ring
  rw [this]; nlinarith [mul_le_mul_of_nonneg_left h he]

lemma g1f_le {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (ht0 : 0 ≤ t) (hnn : 0 ≤ nnf a t) : g1f a e t ≤ -(t * iR a t) := by
  unfold g1f
  have h1 := n1f_nonpos ha ht0
  have h2 := q1f_nonpos ha he ht0 (t := t)
  have h3 := one_le_qf ha he (t := t)
  have k1 : n1f a t * qf a e t ≤ n1f a t := by nlinarith
  have k2 : nnf a t * q1f a e t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnn h2
  unfold n1f at k1 ⊢
  linarith

lemma G1_split (a e b z t : ℝ) :
    z * ((1 - b * t) * g2f a e t - 2 * (b * g1f a e t)) =
      z * (-(2 * b) * g1f a e t) + z * (1 - b * t) * (n2f a t * qf a e t) + z * (1 - b * t) * (2 * (n1f a t * q1f a e t)) +
        z * (1 - b * t) * (nnf a t * q2f a e t) := by
  unfold g2f; ring

lemma G2_split (a e b t : ℝ) :
    (1 - b * t) * (g1f a e t * g1f a e t + ggf a e t * g2f a e t) - 2 * (b * (ggf a e t * g1f a e t)) =
      (-(2 * b) * ggf a e t * g1f a e t + (1 - b * t) * (g1f a e t * g1f a e t)) +
        ggf a e t * (1 - b * t) * (n2f a t * qf a e t) + ggf a e t * (1 - b * t) * (2 * (n1f a t * q1f a e t)) +
          ggf a e t * (1 - b * t) * (nnf a t * q2f a e t) := by
  unfold g2f; ring

lemma nq_cross_nonneg {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (ht : 0 ≤ t) : 0 ≤ 2 * (n1f a t * q1f a e t) := by
  have := mul_nonneg_of_nonpos_of_nonpos (n1f_nonpos ha ht) (q1f_nonpos ha he ht); linarith

lemma cap_lower {a e t m z L : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hm0 : 0 ≤ m) (hmz : m ≤ z) (hL : 0 ≤ L) :
    -(z * (1 + e / 2) * L * (a * a * (iR a t * iR a t) * iR a t)) ≤ m * L * (n2f a t * qf a e t) := by
  have hk : 0 ≤ a * a * (iR a t * iR a t) * iR a t := by have := iR_pos ha t; positivity
  have hq1 := one_le_qf ha he (t := t)
  have hq2 := qf_le ha he (t := t)
  unfold n2f
  have e1 : m * L * (-(a * a * (iR a t * iR a t) * iR a t) * qf a e t) =
      -(m * qf a e t * (L * (a * a * (iR a t * iR a t) * iR a t))) := by ring
  rw [e1, neg_le_neg_iff]
  have hLk : 0 ≤ L * (a * a * (iR a t * iR a t) * iR a t) := mul_nonneg hL hk
  have k1 : m * qf a e t ≤ z * (1 + e / 2) := mul_le_mul hmz hq2 (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_right k1 hLk
  linarith

lemma P_right {a e b t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (hnn : 0 ≤ nnf a t) (hL : 0 ≤ 1 - b * t) :
    2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t)) ≤
      -(2 * b) * ggf a e t * g1f a e t + (1 - b * t) * (g1f a e t * g1f a e t) := by
  have hg1 := g1f_le ha he ht0 hnn
  have hti : 0 ≤ t * iR a t := mul_nonneg ht0 (iR_pos ha t).le
  have hgn : nnf a t ≤ ggf a e t := by
    unfold ggf; have := one_le_qf ha he (t := t); nlinarith
  have hg0 : 0 ≤ ggf a e t := le_trans hnn hgn
  -- −g′ ≥ tiR ≥ 0
  have k1 : nnf a t * (t * iR a t) ≤ ggf a e t * (-g1f a e t) := mul_le_mul hgn (by linarith) hti hg0
  have hg1' : t * iR a t ≤ -g1f a e t := by linarith
  have k2 : (t * iR a t) * (t * iR a t) ≤ g1f a e t * g1f a e t := by
    nlinarith [mul_le_mul hg1' hg1' hti (le_trans hti hg1')]
  nlinarith [mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * b by linarith), mul_le_mul_of_nonneg_left k2 hL]

lemma P_left {a e b t z : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (hnn : 0 ≤ nnf a t) (hz : 0 ≤ z) :
    2 * b * z * (t * iR a t) ≤ z * (-(2 * b) * g1f a e t) := by
  have hg1 := g1f_le ha he ht0 hnn
  have : 0 ≤ 2 * b * z := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show t * iR a t ≤ -g1f a e t by linarith) this]

end WDB234SA

namespace WDB234SA

open Real

lemma cc_pos (a : ℝ) : 0 < cc a := Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg a])

lemma cc_sq (a : ℝ) : cc a * cc a = 1 + a * a := Real.mul_self_sqrt (by nlinarith [mul_self_nonneg a])

lemma one_le_cc (a : ℝ) : 1 ≤ cc a := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + a * a by nlinarith [mul_self_nonneg a])
  simpa [cc] using h

lemma nnf_mul (a t : ℝ) : nnf a t * (cc a + Rr a t) = 1 - t * t := by
  unfold nnf
  have h1 := cc_sq a
  have h2 := Rr_sq a t
  have e : (cc a - Rr a t) * (cc a + Rr a t) = cc a * cc a - Rr a t * Rr a t := by ring
  rw [e, h1, h2]; ring

lemma nnf_nonneg {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ nnf a t := by
  unfold nnf cc Rr
  have := Real.sqrt_le_sqrt (show a * a + t * t ≤ 1 + a * a by nlinarith)
  linarith

lemma nnf_anti_t {a s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : nnf a t ≤ nnf a s := by
  unfold nnf Rr
  have := Real.sqrt_le_sqrt (show a * a + s * s ≤ a * a + t * t by nlinarith)
  linarith

lemma nnf_anti_a {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : nnf b t ≤ nnf a t := by
  have hb : 0 ≤ b := le_trans ha hab
  have hab2 : a * a ≤ b * b := mul_self_le_mul_self ha hab
  have hDa : 0 < cc a + Rr a t := by
    have := cc_pos a; have : 0 ≤ Rr a t := Real.sqrt_nonneg _; linarith
  have hle : cc a + Rr a t ≤ cc b + Rr b t := by
    unfold cc Rr
    have := Real.sqrt_le_sqrt (show 1 + a * a ≤ 1 + b * b by linarith)
    have := Real.sqrt_le_sqrt (show a * a + t * t ≤ b * b + t * t by linarith)
    linarith
  have ea := nnf_mul a t
  have eb := nnf_mul b t
  have hnb : 0 ≤ nnf b t := nnf_nonneg ht0 ht1
  have k : nnf b t * (cc a + Rr a t) ≤ nnf a t * (cc a + Rr a t) := by
    have := mul_le_mul_of_nonneg_left hle hnb
    linarith
  exact le_of_mul_le_mul_right k hDa

lemma tR_mono {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) : s / Rr a s ≤ t / Rr a t := by
  have ht : 0 ≤ t := le_trans hs hst
  rw [div_le_div_iff₀ (Rr_pos ha s) (Rr_pos ha t)]
  have e1 : s * Rr a t = Real.sqrt (s * s * (a * a + t * t)) := by
    unfold Rr; rw [Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs]
  have e2 : t * Rr a s = Real.sqrt (t * t * (a * a + s * s)) := by
    unfold Rr; rw [Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  have hss : s * s ≤ t * t := mul_self_le_mul_self hs hst
  nlinarith [mul_le_mul_of_nonneg_left hss (mul_self_nonneg a)]

lemma tR_anti_a {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) : t / Rr b t ≤ t / Rr a t := by
  apply div_le_div_of_nonneg_left ht (Rr_pos ha t)
  unfold Rr
  apply Real.sqrt_le_sqrt
  have := mul_self_le_mul_self ha.le hab
  linarith

lemma sqR_mono {a b s t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    s * s / (b * b + s * s) ≤ t * t / (a * a + t * t) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (by nlinarith [mul_pos hb hb, mul_self_nonneg s]) (by nlinarith [mul_pos ha ha, mul_self_nonneg t])]
  have hss : s * s ≤ t * t := mul_self_le_mul_self hs hst
  have haa : a * a ≤ b * b := mul_self_le_mul_self ha.le hab
  nlinarith [mul_le_mul hss haa (mul_self_nonneg a) (mul_self_nonneg t), mul_self_nonneg s]

lemma q_le {a a2 T T1 e e2 : ℝ} (ha : 0 < a) (haa : a ≤ a2) (hT1 : 0 ≤ T1) (hT : T1 ≤ T) (he : 0 ≤ e) (hee : e ≤ e2) :
    1 + e / 2 * (a * a / (a * a + T * T)) ≤ 1 + e2 / 2 * (a2 * a2 / (a2 * a2 + T1 * T1)) := by
  have ha2 : 0 < a2 := lt_of_lt_of_le ha haa
  have hS : a * a / (a * a + T * T) ≤ a2 * a2 / (a2 * a2 + T1 * T1) := by
    rw [div_le_div_iff₀ (by nlinarith [mul_pos ha ha, mul_self_nonneg T]) (by nlinarith [mul_pos ha2 ha2, mul_self_nonneg T1])]
    have h1 : a * a ≤ a2 * a2 := mul_self_le_mul_self ha.le haa
    have h2 : T1 * T1 ≤ T * T := mul_self_le_mul_self hT1 hT
    nlinarith [mul_le_mul h1 h2 (mul_self_nonneg T1) (mul_self_nonneg a2)]
  have hS0 : 0 ≤ a * a / (a * a + T * T) := div_nonneg (mul_self_nonneg a) (by nlinarith [mul_self_nonneg a, mul_self_nonneg T])
  have hS2 : 0 ≤ a2 * a2 / (a2 * a2 + T1 * T1) := le_trans hS0 hS
  have : e / 2 * (a * a / (a * a + T * T)) ≤ e2 / 2 * (a2 * a2 / (a2 * a2 + T1 * T1)) :=
    mul_le_mul (by linarith) hS hS0 (by linarith)
  linarith

lemma mass_le {a a1 β : ℝ} (ha1 : 0 ≤ a1) (haa : a1 ≤ a) (ha : a ≤ 1 / 2) (hβ : 30 / 31 ≤ β) :
    1 / cc a - β * (a - a * a / cc a) ≤ 1 / cc a1 - 30 / 31 * (a1 - a1 * a1) := by
  have ha0 : 0 ≤ a := le_trans ha1 haa
  have hc := one_le_cc a
  have hcp := cc_pos a
  have h1 : 1 / cc a ≤ 1 / cc a1 := by
    apply one_div_le_one_div_of_le (cc_pos a1)
    unfold cc
    exact Real.sqrt_le_sqrt (by nlinarith [mul_self_le_mul_self ha1 haa])
  have h2 : a * a / cc a ≤ a * a := div_le_self (mul_self_nonneg a) hc
  have h3 : a1 - a1 * a1 ≤ a - a * a := by
    nlinarith [mul_nonneg (sub_nonneg.2 haa) (show (0 : ℝ) ≤ 1 - a - a1 by linarith)]
  have h4 : 0 ≤ a - a * a / cc a := by
    nlinarith [h2, mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) ha0]
  have h5 : 30 / 31 * (a1 - a1 * a1) ≤ β * (a - a * a / cc a) := by
    have : 30 / 31 * (a - a * a / cc a) ≤ β * (a - a * a / cc a) := mul_le_mul_of_nonneg_right hβ h4
    have : 30 / 31 * (a1 - a1 * a1) ≤ 30 / 31 * (a - a * a / cc a) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    linarith
  linarith

lemma eps_le {m : ℕ} (hm : 30 ≤ m) {a a2 e : ℝ} (ha : 0 < a) (haa : a ≤ a2) (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3)
    (he0 : 0 ≤ e) (he : 1 / 30 ≤ e ∨ 2025 * a2 ^ 4 ≤ 208 * e ^ 3) : 1 / (m : ℝ) ≤ e := by
  have hm0 : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  rcases he with h | h
  · have : 1 / (m : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) hm0
    linarith
  · have ha4 : a ^ 4 ≤ a2 ^ 4 := pow_le_pow_left₀ ha.le haa 4
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have k : (1 / (m : ℝ)) ^ 3 ≤ e ^ 3 := by
      rw [div_pow, one_pow, div_le_iff₀ hm3]
      nlinarith [mul_le_mul_of_nonneg_right ha4 hm3.le, mul_le_mul_of_nonneg_right h hm3.le]
    exact (pow_le_pow_iff_left₀ (by positivity) he0 (by norm_num)).1 k

lemma piece_left {a a2 β t tl A B N1 : ℝ} (ha : 0 < a) (haa : a ≤ a2) (hβ : 30 / 31 ≤ β) (htl : 0 ≤ tl) (ht : tl ≤ t)
    (hA0 : 0 ≤ A) (hA : A ≤ tl / Rr a2 tl) (hm : min 1 (B / N1) ≤ 1) :
    2 * (30 / 31) * A * min 1 (B / N1) ≤ 2 * β * (t / Rr a t) := by
  have k1 : A ≤ t / Rr a t := le_trans hA (le_trans (tR_anti_a ha haa htl) (tR_mono ha htl ht))
  have htR : 0 ≤ t / Rr a t := div_nonneg (le_trans htl ht) (Rr_pos ha t).le
  have k2 : A * min 1 (B / N1) ≤ t / Rr a t := le_trans (mul_le_of_le_one_right hA0 hm) k1
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) htR, k2]

lemma piece_right {a a1 a2 β t tl tr T T1 A B C N1 : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (ha : 0 < a) (haa : a ≤ a2)
    (hβ : 30 / 31 ≤ β) (hβ1 : β ≤ 1) (htl : 0 ≤ tl) (ht : tl ≤ t) (htr : t ≤ tr) (htr1 : tr ≤ 1)
    (hT1 : 0 ≤ T1) (hT : T1 ≤ T) (hTt : T ≤ t) (hnT : 0 < nnf a T)
    (hA0 : 0 ≤ A) (hA : A ≤ tl / Rr a2 tl) (hB0 : 0 ≤ B) (hB : B ≤ nnf a2 tr) (hN : nnf a1 T1 ≤ N1)
    (hC0 : 0 ≤ C) (hC : C ≤ (1 - tr) * (tl * tl / (a2 * a2 + tl * tl))) (flag : Bool) (hflag : flag = true → T ≤ tl) :
    2 * (30 / 31) * A * min 1 (B / N1) + (if flag then C / N1 else 0) ≤
      (2 * β * nnf a t * (t / Rr a t) + (1 - β * t) * (t * t / (a * a + t * t))) / nnf a T := by
  have ht0 : 0 ≤ t := le_trans htl ht
  have ht1 : t ≤ 1 := le_trans htr htr1
  have hT0 : 0 ≤ T := le_trans hT1 hT
  have hT11 : T ≤ 1 := le_trans hTt ht1
  -- n(T) ≤ N1, B ≤ n(t)
  have hnTN : nnf a T ≤ N1 := le_trans (nnf_anti_t hT1 hT) (le_trans (nnf_anti_a ha1 haa1 hT1 (le_trans hT hT11)) hN)
  have hN1 : 0 < N1 := lt_of_lt_of_le hnT hnTN
  have htr0 : 0 ≤ tr := le_trans ht0 htr
  have hBn : B ≤ nnf a t := le_trans hB (le_trans (nnf_anti_a ha.le haa htr0 htr1) (nnf_anti_t ht0 htr))
  have hnt0 : 0 ≤ nnf a t := le_trans hB0 hBn
  have hAt : A ≤ t / Rr a t := le_trans hA (le_trans (tR_anti_a ha haa htl) (tR_mono ha htl ht))
  have htR : 0 ≤ t / Rr a t := div_nonneg ht0 (Rr_pos ha t).le
  -- first term: 2β0 A min(1, B/N1) ≤ 2β n(t)(t/R)/n(T)
  have hmin : min 1 (B / N1) ≤ nnf a t / nnf a T := by
    apply le_trans (min_le_right _ _)
    rw [div_le_div_iff₀ hN1 hnT]
    exact mul_le_mul hBn hnTN hnT.le hnt0
  have hm0 : 0 ≤ min 1 (B / N1) := le_min zero_le_one (div_nonneg hB0 hN1.le)
  have k1 : 2 * (30 / 31) * A * min 1 (B / N1) ≤ 2 * β * nnf a t * (t / Rr a t) / nnf a T := by
    have e : 2 * β * nnf a t * (t / Rr a t) / nnf a T = 2 * β * (t / Rr a t) * (nnf a t / nnf a T) := by
      ring
    rw [e]
    have hq : 0 ≤ nnf a t / nnf a T := div_nonneg hnt0 hnT.le
    have : A * min 1 (B / N1) ≤ (t / Rr a t) * (nnf a t / nnf a T) := mul_le_mul hAt hmin hm0 htR
    nlinarith [mul_nonneg (sub_nonneg.2 hβ) (mul_nonneg htR hq)]
  -- second term
  have hL : 0 ≤ 1 - β * t := by nlinarith
  have hsq0 : 0 ≤ t * t / (a * a + t * t) := div_nonneg (mul_self_nonneg t) (by nlinarith [mul_self_nonneg a, mul_self_nonneg t])
  have k2 : (if flag then C / N1 else 0) ≤ (1 - β * t) * (t * t / (a * a + t * t)) / nnf a T := by
    cases flag with
    | false => rw [if_neg (by decide)]; exact div_nonneg (mul_nonneg hL hsq0) hnT.le
    | true =>
      rw [if_pos rfl]
      have hTl : T ≤ tl := hflag rfl
      have hsq : tl * tl / (a2 * a2 + tl * tl) ≤ t * t / (a * a + t * t) := sqR_mono ha haa htl ht
      have hLb : 1 - tr ≤ 1 - β * t := by nlinarith
      have hsl0 : 0 ≤ tl * tl / (a2 * a2 + tl * tl) := div_nonneg (mul_self_nonneg tl) (by nlinarith [mul_self_nonneg a2, mul_self_nonneg tl])
      have hC' : C ≤ (1 - β * t) * (t * t / (a * a + t * t)) := by
        have h1r : 0 ≤ 1 - tr := by linarith
        exact le_trans hC (mul_le_mul hLb hsq hsl0 hL)
      exact div_le_div₀ (mul_nonneg hL hsq0) hC' hnT hnTN
  have e2 : (2 * β * nnf a t * (t / Rr a t) + (1 - β * t) * (t * t / (a * a + t * t))) / nnf a T =
      2 * β * nnf a t * (t / Rr a t) / nnf a T + (1 - β * t) * (t * t / (a * a + t * t)) / nnf a T := add_div _ _ _
  rw [e2]
  linarith

end WDB234SA

namespace WDB234SA

open Real Finset

noncomputable def wpc (N : ℕ) (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))

noncomputable def mpc (N : ℕ) (i : ℕ) : ℝ := (((i : ℝ) + 1) ^ 2 - (i : ℝ) ^ 2) / (2 * (N : ℝ) ^ 2)

lemma piece_le (N : ℕ) (i : ℕ) (hN : 0 < N) : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
  div_le_div_of_nonneg_right (by linarith) (by exact_mod_cast hN.le)

lemma int_id_piece (N i : ℕ) : ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t = mpc N i := by
  rw [integral_id, mpc]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    first | (field_simp; done) | (field_simp; ring)

lemma wpc_lip (N : ℕ) (hN : 0 < N) (ξ η : ℝ) (i : ℕ) : |wpc N ξ i - wpc N η i| ≤ |ξ - η| * mpc N i := by
  have hle := piece_le N i hN
  have h0 : 0 ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cf : ∀ x : ℝ, Continuous (fun t : ℝ => 1 - Real.cos (x * t)) := fun x => by fun_prop
  have e : wpc N ξ i - wpc N η i = ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (Real.cos (η * t) - Real.cos (ξ * t)) := by
    unfold wpc
    rw [← intervalIntegral.integral_sub ((cf ξ).intervalIntegrable _ _) ((cf η).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr; intro t _; simp only; ring
  rw [e, ← int_id_piece, ← intervalIntegral.integral_const_mul]
  have hb := intervalIntegral.norm_integral_le_of_norm_le hle
    (f := fun t => Real.cos (η * t) - Real.cos (ξ * t)) (g := fun t => |ξ - η| * t)
    (Filter.Eventually.of_forall fun t ht => by
      have ht0 : 0 ≤ t := le_trans h0 ht.1.le
      have := Real.abs_cos_sub_cos_le (η * t) (ξ * t)
      rw [Real.norm_eq_abs]
      calc |Real.cos (η * t) - Real.cos (ξ * t)| ≤ |η * t - ξ * t| := this
        _ = |ξ - η| * t := by rw [← sub_mul, abs_mul, abs_of_nonneg ht0, abs_sub_comm])
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := MeasureTheory.volume) _ _)
  simpa [Real.norm_eq_abs] using hb

lemma wpc_closed (N : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) (i : ℕ) :
    wpc N ξ i = (((i : ℝ) + 1) / N - (i : ℝ) / N) - (Real.sin (ξ * (((i : ℝ) + 1) / N)) - Real.sin (ξ * ((i : ℝ) / N))) / ξ := by
  unfold wpc
  have hd : ∀ t ∈ Set.uIcc ((i : ℝ) / N) (((i : ℝ) + 1) / N),
      HasDerivAt (fun t => t - Real.sin (ξ * t) / ξ) (1 - Real.cos (ξ * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => ξ * t) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    have h := (hasDerivAt_id t).sub ((h1.sin).div_const ξ)
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ => 1 - Real.cos (ξ * t)).intervalIntegrable _ _)]
  ring

lemma abel_id (c s : ℕ → ℝ) (hs0 : s 0 = 0) : ∀ n : ℕ,
    ∑ i ∈ range (n + 1), c i * (s (i + 1) - s i) = c n * s (n + 1) - ∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)
  | 0 => by simp [hs0]
  | n + 1 => by
    rw [sum_range_succ, abel_id c s hs0 n, sum_range_succ]
    ring

lemma abel_bound (c s : ℕ → ℝ) (hs0 : s 0 = 0) (hs : ∀ j, |s j| ≤ 1) (n : ℕ) :
    |∑ i ∈ range (n + 1), c i * (s (i + 1) - s i)| ≤ |c n| + ∑ i ∈ range n, |c (i + 1) - c i| := by
  rw [abel_id c s hs0 n]
  have h1 : |c n * s (n + 1)| ≤ |c n| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs _)
  have h2 : |∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)| ≤ ∑ i ∈ range n, |c (i + 1) - c i| := by
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs _)
  calc |c n * s (n + 1) - ∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)|
      ≤ |c n * s (n + 1)| + |∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

lemma tail_bound (n : ℕ) (c : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∑ i ∈ range (n + 1), c i) / ((n + 1 : ℕ) : ℝ) - (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ξ ≤
      ∑ i ∈ range (n + 1), c i * wpc (n + 1) ξ i := by
  set N : ℕ := n + 1 with hNdef
  have hNp : (0 : ℝ) < N := by rw [hNdef]; positivity
  set s : ℕ → ℝ := fun j => Real.sin (ξ * ((j : ℝ) / N)) with hsdef
  have hs0 : s 0 = 0 := by simp [hsdef]
  have hs : ∀ j, |s j| ≤ 1 := fun j => Real.abs_sin_le_one _
  have hw : ∀ i, c i * wpc N ξ i = c i * (1 / N) - c i * (s (i + 1) - s i) / ξ := by
    intro i
    rw [wpc_closed N hξ.ne' i]
    simp only [hsdef]
    push_cast
    ring
  rw [sum_congr rfl (fun i _ => hw i), sum_sub_distrib, ← sum_mul, ← sum_div]
  have hab := abel_bound c s hs0 hs n
  have k : (∑ i ∈ range N, c i * (s (i + 1) - s i)) / ξ ≤ (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ξ :=
    div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hξ.le
  have e : (∑ i ∈ range N, c i) * (1 / N) = (∑ i ∈ range N, c i) / N := by ring
  rw [e]
  linarith

theorem check_sound (n G : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (K : ℝ → ℝ) (hK : Monotone K) (Kinf : ℝ) (hKinf : ∀ ξ, K ξ ≤ Kinf)
    (hcen : ∀ g : ℕ, g < G → K ((14 + 2 * (g : ℝ)) / 4) ≤
      ∑ i ∈ range (n + 1), c i * wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - (1 / 4) * ∑ i ∈ range (n + 1), c i * mpc (n + 1) i)
    (htail : Kinf ≤ (∑ i ∈ range (n + 1), c i) / ((n + 1 : ℕ) : ℝ) -
      (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ((6 + (G : ℝ)) / 2)) :
    ∀ ξ : ℝ, 3 ≤ ξ → K ξ ≤ ∑ i ∈ range (n + 1), c i * wpc (n + 1) ξ i := by
  intro ξ hξ
  have hNp : 0 < n + 1 := Nat.succ_pos n
  rcases le_or_gt ((6 + (G : ℝ)) / 2) ξ with hT | hT
  · -- tail
    have hX : 0 < (6 + (G : ℝ)) / 2 := by positivity
    have hV : 0 ≤ |c n| + ∑ i ∈ range n, |c (i + 1) - c i| := by positivity
    have k1 : (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ξ ≤ (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ((6 + (G : ℝ)) / 2) :=
      div_le_div_of_nonneg_left hV hX hT
    have k2 := tail_bound n c (show 0 < ξ by linarith)
    linarith [hKinf ξ]
  · -- centre g = ⌊2(ξ − 3)⌋
    set g : ℕ := ⌊2 * (ξ - 3)⌋₊ with hg
    have hx0 : 0 ≤ 2 * (ξ - 3) := by linarith
    have hfl := Nat.floor_le hx0
    have hfl2 := Nat.lt_floor_add_one (2 * (ξ - 3))
    rw [← hg] at hfl hfl2
    have hgG : g < G := by
      have : (g : ℝ) < G := by linarith
      exact_mod_cast this
    have hlo : (13 + 2 * (g : ℝ)) / 4 - 1 / 4 ≤ ξ := by linarith
    have hhi : ξ ≤ (14 + 2 * (g : ℝ)) / 4 := by linarith
    have hcg := hcen g hgG
    -- Lipschitz step from the centre
    have hstep : ∑ i ∈ range (n + 1), c i * wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - (1 / 4) * ∑ i ∈ range (n + 1), c i * mpc (n + 1) i ≤
        ∑ i ∈ range (n + 1), c i * wpc (n + 1) ξ i := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      have hl := wpc_lip (n + 1) hNp ξ ((13 + 2 * (g : ℝ)) / 4) i
      have hd : |ξ - (13 + 2 * (g : ℝ)) / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      have hm : 0 ≤ mpc (n + 1) i := by
        unfold mpc; apply div_nonneg _ (by positivity); nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have h1 : wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - 1 / 4 * mpc (n + 1) i ≤ wpc (n + 1) ξ i := by
        have := (abs_le.1 hl).1
        nlinarith [mul_le_mul_of_nonneg_right hd hm]
      calc c i * wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - 1 / 4 * (c i * mpc (n + 1) i)
          = c i * (wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - 1 / 4 * mpc (n + 1) i) := by ring
        _ ≤ c i * wpc (n + 1) ξ i := mul_le_mul_of_nonneg_left h1 (hc i)
    have hKm : K ξ ≤ K ((14 + 2 * (g : ℝ)) / 4) := hK hhi
    linarith

end WDB234SA

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral

noncomputable def RR (a t : ℝ) : ℝ := Real.sqrt (a ^ 2 + t ^ 2)

lemma RR_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < RR a t := Real.sqrt_pos.2 (by positivity)

lemma RR_sq (a t : ℝ) : RR a t ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)

lemma hasDerivAt_RR {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (RR a) (t / RR a t) t := by
  have hp : 0 < a ^ 2 + t ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * t) t := by
    have h := ((hasDerivAt_id t).pow 2).const_add (a ^ 2)
    exact h.congr_deriv (by norm_num)
  have h := h1.sqrt hp.ne'
  have hR := (RR_pos ha t).ne'
  unfold RR at hR
  have e : 2 * t / (2 * Real.sqrt (a ^ 2 + t ^ 2)) = t / RR a t := by
    unfold RR; field_simp
  exact (h.congr_deriv e : _)

lemma RR_cont {a : ℝ} (ha : 0 < a) : Continuous (RR a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_RR ha t).continuousAt

lemma hasDerivAt_tR {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (fun t => t / RR a t) (a ^ 2 / RR a t ^ 3) t := by
  have hR := RR_pos ha t
  have h := (hasDerivAt_id t).div (hasDerivAt_RR ha t) hR.ne'
  have hs := RR_sq a t
  have hR0 := hR.ne'
  have e : (1 * RR a t - id t * (t / RR a t)) / RR a t ^ 2 = a ^ 2 / RR a t ^ 3 := by
    calc (1 * RR a t - id t * (t / RR a t)) / RR a t ^ 2 = (RR a t ^ 2 - t ^ 2) / RR a t ^ 3 := by
          simp only [id]; field_simp; try ring
      _ = a ^ 2 / RR a t ^ 3 := by rw [hs]; ring
  exact (h.congr_deriv e : _)

lemma hasDerivAt_invR {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (fun t => -(a ^ 2 / RR a t)) (a ^ 2 * t / RR a t ^ 3) t := by
  have hR := RR_pos ha t
  have h := ((hasDerivAt_const t (a ^ 2)).div (hasDerivAt_RR ha t) hR.ne').neg
  have hR0 := hR.ne'
  have e : -((0 * RR a t - a ^ 2 * (t / RR a t)) / RR a t ^ 2) = a ^ 2 * t / RR a t ^ 3 := by
    field_simp; try ring
  exact (h.congr_deriv e : _)

lemma cR3_cont {a : ℝ} (ha : 0 < a) : Continuous (fun t => a ^ 2 / RR a t ^ 3) :=
  continuous_const.div ((RR_cont ha).pow 3) (fun t => pow_ne_zero 3 (RR_pos ha t).ne')

theorem mass_eq {a β : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) = 1 / RR a 1 - β * (a - a ^ 2 / RR a 1) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t / RR a t + β * (a ^ 2 / RR a t)) ((1 - β * t) * (a ^ 2 / RR a t ^ 3)) t := by
    intro t _
    have h := (hasDerivAt_tR ha t).sub ((hasDerivAt_invR ha t).const_mul β)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hR0 : RR a 0 = a := by unfold RR; simp [Real.sqrt_sq ha.le]
  have hcont : Continuous (fun t => (1 - β * t) * (a ^ 2 / RR a t ^ 3)) := by
    have := cR3_cont ha; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1), hR0]
  have ha0 : a ≠ 0 := ha.ne'
  have hR1 := (RR_pos ha 1).ne'
  field_simp
  ring

lemma one_sub_cos_le_min {x : ℝ} (hx : 0 ≤ x) : 1 - Real.cos x ≤ min 2 x := by
  apply le_min
  · linarith [Real.neg_one_le_cos x]
  · rcases le_or_gt x 2 with h | h
    · have := Real.one_sub_sq_div_two_le_cos (x := x)
      nlinarith
    · linarith [Real.neg_one_le_cos x]

noncomputable def kplus (x : ℝ) : ℝ := x + 2 - Real.sqrt (x ^ 2 + 4)

lemma kplus_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) : kplus x ≤ kplus y := by
  unfold kplus
  have hy0 : 0 ≤ y := le_trans h0 hxy
  -- √(y²+4) − √(x²+4) ≤ y − x
  have hx4 : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hy4 : 0 < Real.sqrt (y ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have sx := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 4 by positivity)
  have sy := Real.sq_sqrt (show (0 : ℝ) ≤ y ^ 2 + 4 by positivity)
  have hle : Real.sqrt (x ^ 2 + 4) ≤ Real.sqrt (y ^ 2 + 4) := Real.sqrt_le_sqrt (by nlinarith)
  have hxs : x ≤ Real.sqrt (x ^ 2 + 4) := by nlinarith
  have hys : y ≤ Real.sqrt (y ^ 2 + 4) := by nlinarith
  -- (√Y − √X)(√Y + √X) = y² − x² = (y − x)(y + x) and √Y + √X ≥ y + x
  have key : (Real.sqrt (y ^ 2 + 4) - Real.sqrt (x ^ 2 + 4)) * (Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4)) =
      (y - x) * (y + x) := by nlinarith [sx, sy]
  have hsum : 0 < Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4) := by linarith
  have k1 : (Real.sqrt (y ^ 2 + 4) - Real.sqrt (x ^ 2 + 4)) * (Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4)) ≤
      (y - x) * (Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4)) := by
    rw [key]
    exact mul_le_mul_of_nonneg_left (show y + x ≤ Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4) by linarith)
      (show 0 ≤ y - x by linarith)
  have k2 := le_of_mul_le_mul_right k1 hsum
  linarith

theorem kappa_le {a ξ β : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) ≤ kplus (a * ξ) := by
  set ts : ℝ := 2 / ξ with hts
  have hts0 : 0 < ts := by positivity
  set U : ℝ := max 1 ts with hU
  have hU1 : 1 ≤ U := le_max_left _ _
  have hUt : ts ≤ U := le_max_right _ _
  have hk := cR3_cont ha
  set f : ℝ → ℝ := fun t => a ^ 2 / RR a t ^ 3 * min 2 (ξ * t) with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hk0 : ∀ t, 0 ≤ a ^ 2 / RR a t ^ 3 := fun t => div_nonneg (by positivity) (pow_nonneg (RR_pos ha t).le 3)
  -- step 1: pointwise ≤ f on [0,1], then extend to [0, U]
  have s1 : ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) ≤ ∫ t in (0 : ℝ)..1, f t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t => (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t))).intervalIntegrable 0 1)
      (hfc.intervalIntegrable 0 1)
    intro t ht
    have hL0 : 0 ≤ 1 - β * t := by nlinarith [ht.1, ht.2]
    have hL1 : 1 - β * t ≤ 1 := by nlinarith [ht.1]
    have hw := one_sub_cos_le_min (show 0 ≤ ξ * t by nlinarith [ht.1])
    have hw0 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
    simp only [hf]
    have := hk0 t
    calc (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t))
        ≤ 1 * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) := by gcongr
      _ ≤ a ^ 2 / RR a t ^ 3 * min 2 (ξ * t) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hw this
  have hf0 : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => by
    simp only [hf]; exact mul_nonneg (hk0 t) (le_min (by norm_num) (by nlinarith))
  have s2 : ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..U, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 1) (hfc.intervalIntegrable 1 U)]
    have : 0 ≤ ∫ t in (1 : ℝ)..U, f t := intervalIntegral.integral_nonneg hU1 fun t ht => hf0 t (by linarith [ht.1])
    linarith
  -- step 2: closed form on [0, ts] ∪ [ts, U]
  have e1 : ∫ t in (0 : ℝ)..ts, f t = ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) := by
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) ts, f t = ξ * (a ^ 2 * t / RR a t ^ 3) := by
      intro t ht
      rw [uIcc_of_le hts0.le] at ht
      simp only [hf]
      have hm : min 2 (ξ * t) = ξ * t := min_eq_right (by
        have := ht.2; rw [hts] at this
        have k : ξ * t ≤ ξ * (2 / ξ) := mul_le_mul_of_nonneg_left this hξ.le
        have e2 : ξ * (2 / ξ) = 2 := by field_simp
        linarith)
      rw [hm]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_invR ha t)
        (((continuous_const.mul continuous_id).div ((RR_cont ha).pow 3) (fun t => pow_ne_zero 3 (RR_pos ha t).ne') :
          Continuous fun t => a ^ 2 * t / RR a t ^ 3).intervalIntegrable 0 ts)]
    ring
  have e2 : ∫ t in ts..U, f t = 2 * (U / RR a U - ts / RR a ts) := by
    have hcongr : ∀ t ∈ uIcc ts U, f t = 2 * (a ^ 2 / RR a t ^ 3) := by
      intro t ht
      rw [uIcc_of_le hUt] at ht
      simp only [hf]
      have hm : min 2 (ξ * t) = 2 := min_eq_left (by
        have := ht.1; rw [hts] at this
        have k : ξ * (2 / ξ) ≤ ξ * t := mul_le_mul_of_nonneg_left this hξ.le
        have e2 : ξ * (2 / ξ) = 2 := by field_simp
        linarith)
      rw [hm]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_tR ha t) (hk.intervalIntegrable ts U)]
  have s3 : ∫ t in (0 : ℝ)..U, f t = ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (U / RR a U - ts / RR a ts) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 ts) (hfc.intervalIntegrable ts U), e1, e2]
  -- step 3: compare with k⁺(aξ)
  have hR0 : RR a 0 = a := by unfold RR; simp [Real.sqrt_sq ha.le]
  have hUR : U / RR a U ≤ 1 := by
    rw [div_le_one (RR_pos ha U)]
    unfold RR
    calc U = Real.sqrt (U ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (a ^ 2 + U ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  -- RR a ts = Q/ξ with Q = √((aξ)² + 4)
  have ha0 := ha.ne'
  have hξ0 := hξ.ne'
  set Q : ℝ := Real.sqrt ((a * ξ) ^ 2 + 4) with hQ
  have hQp : 0 < Q := Real.sqrt_pos.2 (by positivity)
  have hQ2 : Q ^ 2 = (a * ξ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs : RR a ts = Q / ξ := by
    have e : a ^ 2 + ts ^ 2 = ((a * ξ) ^ 2 + 4) / ξ ^ 2 := by rw [hts]; field_simp; ring
    unfold RR
    rw [e, Real.sqrt_div' _ (sq_nonneg ξ), Real.sqrt_sq hξ.le]
  have key : ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (1 - ts / RR a ts) = kplus (a * ξ) := by
    unfold kplus
    rw [hR0, hs, hts, ← hQ]
    have hQ0 := hQp.ne'
    calc ξ * (a ^ 2 / a - a ^ 2 / (Q / ξ)) + 2 * (1 - 2 / ξ / (Q / ξ))
        = a * ξ + 2 - ((a * ξ) ^ 2 + 4) / Q := by field_simp; ring
      _ = a * ξ + 2 - Q ^ 2 / Q := by rw [hQ2]
      _ = a * ξ + 2 - Q := by rw [pow_two, mul_div_assoc, div_self hQ0, mul_one]
  have hfin : 2 * (U / RR a U - ts / RR a ts) ≤ 2 * (1 - ts / RR a ts) := by linarith
  calc ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t))
      ≤ ∫ t in (0 : ℝ)..U, f t := le_trans s1 s2
    _ = ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (U / RR a U - ts / RR a ts) := s3
    _ ≤ ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (1 - ts / RR a ts) := by linarith
    _ = kplus (a * ξ) := key

end WDB234SA

namespace WDB234SA

open Real

lemma ediv_le_div {p q : ℤ} (hq : 0 < q) : (((p / q : ℤ)) : ℝ) ≤ (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqR]
  have := Int.ediv_mul_le p hq.ne'
  exact_mod_cast this

lemma div_le_cdiv {p q : ℤ} (hq : 0 < q) : (p : ℝ) / q ≤ ((-((-p) / q) : ℤ) : ℝ) := by
  have h := ediv_le_div (p := -p) hq
  push_cast at h ⊢
  have e : -(p : ℝ) / q = -((p : ℝ) / q) := neg_div _ _
  linarith

lemma encA {A a T D : ℤ} (hD : 0 < D) (hA : 0 ≤ A) (hT : 0 ≤ T) (ha : 0 < a)
    (h : A * A * (a * a + T * T) ≤ T * T * D * D) :
    (A : ℝ) / D ≤ ((T : ℝ) / D) / Real.sqrt (((a : ℝ) / D) ^ 2 + ((T : ℝ) / D) ^ 2) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hDR.ne'
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  set x : ℝ := (A : ℝ) / D with hx
  set t : ℝ := (T : ℝ) / D with ht
  set b : ℝ := (a : ℝ) / D with hb
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast hA) hDR.le
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hT) hDR.le
  have hb0 : 0 < b := div_pos haR hDR
  have hS : 0 < b ^ 2 + t ^ 2 := by positivity
  have hsq : x * x * (b * b + t * t) ≤ t * t := by
    have hR : ((A * A * (a * a + T * T) : ℤ) : ℝ) ≤ ((T * T * D * D : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    have hD4 : (0 : ℝ) < (D : ℝ) ^ 4 := by positivity
    have e1 : x * x * (b * b + t * t) = ((A : ℝ) * A * ((a : ℝ) * a + (T : ℝ) * T)) / (D : ℝ) ^ 4 := by
      rw [hx, ht, hb]; field_simp; try ring
    have e2 : t * t = ((T : ℝ) * T * D * D) / (D : ℝ) ^ 4 := by rw [ht]; field_simp; try ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hR hD4.le
  rw [le_div_iff₀ (Real.sqrt_pos.2 hS)]
  have hsx : x * Real.sqrt (b ^ 2 + t ^ 2) = Real.sqrt (x * x * (b ^ 2 + t ^ 2)) := by
    rw [Real.sqrt_mul (mul_self_nonneg x), Real.sqrt_mul_self hx0]
  rw [hsx]
  calc Real.sqrt (x * x * (b ^ 2 + t ^ 2)) ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt (by nlinarith [hsq])
    _ = t := Real.sqrt_mul_self ht0

lemma sub_sqrt_core {b x y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hu : 0 ≤ x - y - b * b)
    (h : 4 * (b * b) * y ≤ (x - y - b * b) * (x - y - b * b)) : b ≤ Real.sqrt x - Real.sqrt y := by
  have hsy := Real.sq_sqrt hy
  have hsy0 := Real.sqrt_nonneg y
  have k1 : 2 * b * Real.sqrt y ≤ x - y - b * b := by
    have hl : 0 ≤ 2 * b * Real.sqrt y := by positivity
    have : (2 * b * Real.sqrt y) * (2 * b * Real.sqrt y) ≤ (x - y - b * b) * (x - y - b * b) := by
      have e : (2 * b * Real.sqrt y) * (2 * b * Real.sqrt y) = 4 * (b * b) * (Real.sqrt y) ^ 2 := by ring
      rw [e, hsy]; exact h
    exact (mul_self_le_mul_self_iff hl hu).2 this
  have k2 : (b + Real.sqrt y) ^ 2 ≤ x := by nlinarith [hsy, k1]
  have k3 : b + Real.sqrt y ≤ Real.sqrt x := by
    have : 0 ≤ b + Real.sqrt y := by positivity
    calc b + Real.sqrt y = Real.sqrt ((b + Real.sqrt y) ^ 2) := (Real.sqrt_sq this).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt k2
  linarith

lemma sub_sqrt_le_core {n x y : ℝ} (hn : 0 < n) (hy : 0 ≤ y)
    (h : x - n * n - y ≤ 0 ∨ (x - n * n - y) * (x - n * n - y) ≤ 4 * (n * n) * y) : Real.sqrt x - Real.sqrt y ≤ n := by
  have hsy := Real.sq_sqrt hy
  have hsy0 := Real.sqrt_nonneg y
  have k1 : x - n * n - y ≤ 2 * n * Real.sqrt y := by
    rcases h with h | h
    · have : 0 ≤ 2 * n * Real.sqrt y := by positivity
      linarith
    · have hr : 0 ≤ 2 * n * Real.sqrt y := by positivity
      by_contra hc
      push_neg at hc
      have hpos : 0 < x - n * n - y := lt_of_le_of_lt hr hc
      have : (2 * n * Real.sqrt y) * (2 * n * Real.sqrt y) < (x - n * n - y) * (x - n * n - y) :=
        mul_self_lt_mul_self hr hc
      have e : (2 * n * Real.sqrt y) * (2 * n * Real.sqrt y) = 4 * (n * n) * y := by
        have : (2 * n * Real.sqrt y) * (2 * n * Real.sqrt y) = 4 * (n * n) * (Real.sqrt y) ^ 2 := by ring
        rw [this, hsy]
      linarith
  have k2 : x ≤ (n + Real.sqrt y) ^ 2 := by nlinarith [hsy, k1]
  have k3 : Real.sqrt x ≤ n + Real.sqrt y := by
    have : 0 ≤ n + Real.sqrt y := by positivity
    calc Real.sqrt x ≤ Real.sqrt ((n + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt k2
      _ = n + Real.sqrt y := Real.sqrt_sq this
  linarith

lemma encB {B X Y D : ℤ} (hD : 0 < D) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hu : 0 ≤ X - Y - B * B)
    (h : 4 * B * B * Y ≤ (X - Y - B * B) * (X - Y - B * B)) :
    (B : ℝ) / D ≤ Real.sqrt ((X : ℝ) / D ^ 2) - Real.sqrt ((Y : ℝ) / D ^ 2) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hDR.ne'
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  apply sub_sqrt_core (div_nonneg (by exact_mod_cast hB) hDR.le) (div_nonneg (by exact_mod_cast hY) hD2.le)
  · have hR : (0 : ℝ) ≤ ((X - Y - B * B : ℤ) : ℝ) := by exact_mod_cast hu
    push_cast at hR
    have e : (X : ℝ) / D ^ 2 - (Y : ℝ) / D ^ 2 - (B : ℝ) / D * ((B : ℝ) / D) = ((X : ℝ) - Y - B * B) / D ^ 2 := by
      field_simp; try ring
    rw [e]; exact div_nonneg hR hD2.le
  · have hR : ((4 * B * B * Y : ℤ) : ℝ) ≤ (((X - Y - B * B) * (X - Y - B * B) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    have e1 : 4 * ((B : ℝ) / D * ((B : ℝ) / D)) * ((Y : ℝ) / D ^ 2) = (4 * B * B * Y : ℝ) / D ^ 4 := by field_simp; try ring
    have e2 : ((X : ℝ) / D ^ 2 - (Y : ℝ) / D ^ 2 - (B : ℝ) / D * ((B : ℝ) / D)) *
        ((X : ℝ) / D ^ 2 - (Y : ℝ) / D ^ 2 - (B : ℝ) / D * ((B : ℝ) / D)) = (((X : ℝ) - Y - B * B) * ((X : ℝ) - Y - B * B)) / D ^ 4 := by
      field_simp; try ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hR (by positivity)

lemma encN {N X Y D : ℤ} (hD : 0 < D) (hN : 0 < N) (hY : 0 ≤ Y)
    (h : X - N * N - Y ≤ 0 ∨ (X - N * N - Y) * (X - N * N - Y) ≤ 4 * N * N * Y) :
    Real.sqrt ((X : ℝ) / D ^ 2) - Real.sqrt ((Y : ℝ) / D ^ 2) ≤ (N : ℝ) / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hDR.ne'
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  have hD4 : (0 : ℝ) < (D : ℝ) ^ 4 := by positivity
  apply sub_sqrt_le_core (div_pos (by exact_mod_cast hN) hDR) (div_nonneg (by exact_mod_cast hY) hD2.le)
  have e : (X : ℝ) / D ^ 2 - (N : ℝ) / D * ((N : ℝ) / D) - (Y : ℝ) / D ^ 2 = ((X : ℝ) - N * N - Y) / D ^ 2 := by field_simp; try ring
  rw [e]
  rcases h with h | h
  · left
    have hR : ((X - N * N - Y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast at hR
    exact div_nonpos_of_nonpos_of_nonneg hR hD2.le
  · right
    have hR : (((X - N * N - Y) * (X - N * N - Y) : ℤ) : ℝ) ≤ ((4 * N * N * Y : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    have e1 : ((X : ℝ) - N * N - Y) / D ^ 2 * (((X : ℝ) - N * N - Y) / D ^ 2) = (((X : ℝ) - N * N - Y) * ((X : ℝ) - N * N - Y)) / D ^ 4 := by
      field_simp; try ring
    have e2 : 4 * ((N : ℝ) / D * ((N : ℝ) / D)) * ((Y : ℝ) / D ^ 2) = (4 * N * N * Y : ℝ) / D ^ 4 := by field_simp; try ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hR hD4.le

end WDB234SA

namespace WDB234SA

lemma cap_lower_gain {a e t g z L : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hg0 : 0 ≤ g) (hgz : g ≤ z) (hL : 0 ≤ L) :
    -(z * (1 + e / 2) * L * (a * a * (iR a t * iR a t) * iR a t)) + (z - g) * L * (a * a * (iR a t * iR a t) * iR a t) ≤
      g * L * (n2f a t * qf a e t) := by
  have hK : 0 ≤ a * a * (iR a t * iR a t) * iR a t := by have := iR_pos ha t; positivity
  have hq1 := one_le_qf ha he (t := t)
  have hq2 := qf_le ha he (t := t)
  unfold n2f
  have hLK : 0 ≤ L * (a * a * (iR a t * iR a t) * iR a t) := mul_nonneg hL hK
  -- difference = L K (z e/2 + g (1 − q)) ≥ 0
  have hgq : -(z * (e / 2)) ≤ g * (1 - qf a e t) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show -(z * (e / 2)) + 0 ≤ g * (1 - qf a e t) + 0 by linarith) hLK]

lemma gain_coef {a a1 a2 e eb t tl T T2 : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha : 0 < a) (he : 0 ≤ e) (heb : e ≤ eb)
    (htl : 0 ≤ tl) (ht : tl ≤ t) (ht1 : t ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ T2) (hT21 : T2 < 1)
    (hnT2 : 0 < nnf a2 T2) :
    1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2 ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T := by
  have hT1 : T < 1 := lt_of_le_of_lt hT hT21
  have ht0 : 0 ≤ t := le_trans htl ht
  have hnTa : nnf a2 T2 ≤ nnf a T := le_trans (nnf_anti_a ha.le haa2 (le_trans hT0 hT) hT21.le) (nnf_anti_t hT0 hT)
  have hnT : 0 < nnf a T := lt_of_lt_of_le hnT2 hnTa
  have hnt0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
  have hnt : nnf a t ≤ nnf a1 tl := le_trans (nnf_anti_t htl ht) (nnf_anti_a ha1 haa1 htl (le_trans ht ht1))
  have hq1 := one_le_qf ha he (t := T)
  have hq2 := qf_le ha he (t := t)
  -- (n(T) q(T) − n(t) q(t))/n(T) ≥ 1 − n(t) q(t)/n(T) ≥ 1 − (1+eb/2) n(a1,tl)/n(a2,T2)
  have hq1t := one_le_qf ha he (t := t)
  have k1 : nnf a t * qf a e t ≤ nnf a1 tl * (1 + eb / 2) := by
    have : qf a e t ≤ 1 + eb / 2 := by linarith
    exact mul_le_mul hnt this (by linarith) (le_trans hnt0 hnt)
  have k2 : nnf a t * qf a e t / nnf a T ≤ (1 + eb / 2) * nnf a1 tl / nnf a2 T2 := by
    rw [div_le_div_iff₀ hnT hnT2]
    have hpos : 0 ≤ nnf a1 tl * (1 + eb / 2) := mul_nonneg (le_trans hnt0 hnt) (by linarith)
    calc nnf a t * qf a e t * nnf a2 T2 ≤ nnf a1 tl * (1 + eb / 2) * nnf a2 T2 := mul_le_mul_of_nonneg_right k1 hnT2.le
      _ ≤ nnf a1 tl * (1 + eb / 2) * nnf a T := mul_le_mul_of_nonneg_left hnTa hpos
      _ = (1 + eb / 2) * nnf a1 tl * nnf a T := by ring
  have hnT0 := hnT.ne'
  have e1 : (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T = qf a e T - nnf a t * qf a e t / nnf a T := by
    field_simp
  rw [e1]
  linarith

end WDB234SA

namespace WDB234SA

lemma K_lower {a a1 a2 t tr : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha : 0 < a) (ht0 : 0 ≤ t) (htr : t ≤ tr) :
    a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3 ≤ a * a * (iR a t * iR a t) * iR a t := by
  have hR := Rr_pos ha t
  have hRle : Rr a t ≤ Real.sqrt (a2 ^ 2 + tr ^ 2) := by
    unfold Rr; apply Real.sqrt_le_sqrt
    nlinarith [mul_self_le_mul_self ha.le haa2, mul_self_le_mul_self ht0 htr]
  have e : a * a * (iR a t * iR a t) * iR a t = a ^ 2 / Rr a t ^ 3 := by unfold iR; ring
  rw [e]
  have h1 : a1 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha1 haa1 2
  have h3 : Rr a t ^ 3 ≤ Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3 := pow_le_pow_left₀ hR.le hRle 3
  exact div_le_div₀ (by positivity) h1 (by positivity) h3

lemma piece_gain {a a1 a2 e eb b t tl tr T T2 : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha : 0 < a)
    (he : 0 ≤ e) (heb : e ≤ eb) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (htl : 0 ≤ tl) (ht : tl ≤ t) (htr : t ≤ tr) (htr1 : tr ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ T2) (hT2t : T2 ≤ tl) (hT21 : T2 < 1)
    (hnT2 : 0 < nnf a2 T2) :
    max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) * (1 - tr) * (a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3) ≤
      (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) / nnf a T := by
  have ht0 : 0 ≤ t := le_trans htl ht
  have ht1 : t ≤ 1 := le_trans htr htr1
  have hnT : 0 < nnf a T := lt_of_lt_of_le hnT2
    (le_trans (nnf_anti_a ha.le haa2 (le_trans hT0 hT) hT21.le) (nnf_anti_t hT0 hT))
  have hgc := gain_coef ha1 haa1 haa2 ha he heb htl ht ht1 hT0 hT hT21 hnT2
  -- z − g ≥ 0 (g decreasing, t ≥ T): from the coefficient bound being ≥ ... we use max with 0 directly
  have hzg : 0 ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T := by
    -- n(t) q(t) ≤ n(T) q(T): n decreasing and q decreasing in t ≥ 0
    have hn : nnf a t ≤ nnf a T := nnf_anti_t hT0 (le_trans hT (le_trans hT2t ht))
    have hq : qf a e t ≤ qf a e T := by
      unfold qf
      have hiR : iR a t * iR a t ≤ iR a T * iR a T := by
        have h1 : Rr a T ≤ Rr a t := by
          unfold Rr; apply Real.sqrt_le_sqrt
          nlinarith [mul_self_le_mul_self hT0 (le_trans hT (le_trans hT2t ht))]
        have h2 : iR a t ≤ iR a T := by unfold iR; exact inv_anti₀ (Rr_pos ha T) h1
        exact mul_self_le_mul_self (iR_pos ha t).le h2
      have : 0 ≤ e * (a * a) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hiR this]
    have hn0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
    have hq0 : 0 ≤ qf a e t := le_trans zero_le_one (one_le_qf ha he)
    apply div_nonneg _ hnT.le
    nlinarith [mul_le_mul hn hq hq0 (le_trans hn0 hn)]
  have hmax : max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T :=
    max_le hzg hgc
  have hL : 1 - tr ≤ 1 - b * t := by nlinarith
  have hL0 : 0 ≤ 1 - tr := by linarith
  have hK := K_lower ha1 haa1 haa2 ha ht0 htr
  have hK0 : 0 ≤ a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3 := by positivity
  have hm0 : 0 ≤ max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) := le_max_left _ _
  have e1 : (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) / nnf a T =
      (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) := by
    ring
  rw [e1]
  calc max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) * (1 - tr) * (a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3)
      ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T * (1 - b * t) * (a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hK0
        exact mul_le_mul hmax hL hL0 hzg
    _ ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) := by
        apply mul_le_mul_of_nonneg_left hK
        exact mul_nonneg hzg (by linarith)

end WDB234SA

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral Finset

theorem steps_le_int {f : ℝ → ℝ} {c : ℕ → ℝ} {ξ : ℝ}
    (hfi : IntervalIntegrable (fun t => f t * (1 - Real.cos (ξ * t))) volume 0 1)
    (h : ∀ i : ℕ, i < 64 → ∀ t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), c i ≤ f t) :
    ∑ i ∈ range 64, c i * wpc 64 ξ i ≤ ∫ t in (0 : ℝ)..1, f t * (1 - Real.cos (ξ * t)) := by
  set a : ℕ → ℝ := fun k => (k : ℝ) / 64 with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have ha64 : a 64 = 1 := by simp [ha]
  have hsub : ∀ k, k < 64 → Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
    intro k hk t ht
    simp only [ha] at ht
    have hk' : (k : ℝ) + 1 ≤ 64 := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) ht.1
    · push_cast at ht; linarith [ht.2, (div_le_one (by norm_num : (0:ℝ) < 64)).2 hk']
  have hint : ∀ k, k < 64 → IntervalIntegrable (fun t => f t * (1 - Real.cos (ξ * t))) volume (a k) (a (k + 1)) := by
    intro k hk
    have hle : a k ≤ a (k + 1) := by simp only [ha]; push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ k + 1) (by norm_num : (0:ℝ) ≤ 64)]
    exact hfi.mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]; exact hsub k hk)
  have hlim : ∫ t in (0 : ℝ)..1, f t * (1 - Real.cos (ξ * t)) = ∫ t in (a 0)..(a 64), f t * (1 - Real.cos (ξ * t)) := by
    rw [ha0, ha64]
  rw [hlim, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  apply Finset.sum_le_sum
  intro i hi
  have hi64 : i < 64 := Finset.mem_range.1 hi
  have hle : a i ≤ a (i + 1) := by simp only [ha]; push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (i : ℝ) ≤ i + 1) (by norm_num : (0:ℝ) ≤ 64)]
  have hw : Continuous fun t : ℝ => 1 - Real.cos (ξ * t) := by fun_prop
  have e : c i * wpc 64 ξ i = ∫ t in (a i)..(a (i + 1)), c i * (1 - Real.cos (ξ * t)) := by
    rw [intervalIntegral.integral_const_mul]; unfold wpc; simp only [ha]; push_cast; first | rfl | ring_nf
  rw [e]
  apply intervalIntegral.integral_mono_on hle ((hw.const_mul (c i)).intervalIntegrable _ _) (hint i hi64)
  intro t ht
  have hct : c i ≤ f t := h i hi64 t (by simpa [ha] using ht)
  have hw0 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
  exact mul_le_mul_of_nonneg_right hct hw0

end WDB234SA

namespace WDB234SA

open Real

lemma q2f_eq (a e t : ℝ) (ha : 0 < a) : q2f a e t = e / 2 * S2 a t := by
  have hd : 0 < a ^ 2 + t ^ 2 := by positivity
  have hd' : a ^ 2 + t ^ 2 ≠ 0 := hd.ne'
  have hiR2 : iR a t * iR a t = 1 / (a ^ 2 + t ^ 2) := by
    unfold iR; rw [← mul_inv, Rr_sq, one_div]; congr 1; ring
  have e1 : q2f a e t = -(e * (a * a) * ((iR a t * iR a t) * (iR a t * iR a t))) +
      4 * (e * (a * a)) * (t * t) * ((iR a t * iR a t) * (iR a t * iR a t) * (iR a t * iR a t)) := by
    unfold q2f; ring
  rw [e1, hiR2]
  unfold S2
  first | (field_simp; ring) | field_simp

lemma psi_tent {a e b z Λ t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hz : 0 ≤ z) (hzg : z ≤ ggf a e 0) (hΛ : 0 < Λ) (hbΛ : 1 / Λ ≤ b) (hb1 : b ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (ggf a e t) z * (1 - b * t) * nnf a t ≤ min (ggf a e 0) z * (1 - b * 0) * nnf a 0 * (1 - t / Λ) := by
  have hm0 : min (ggf a e 0) z = z := min_eq_right hzg
  rw [hm0, mul_zero, sub_zero, mul_one]
  have hn0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
  have hnle : nnf a t ≤ nnf a 0 := nnf_anti_t le_rfl ht0
  have hL : 0 ≤ 1 - b * t := by nlinarith
  have hLΛ : 1 - b * t ≤ 1 - t / Λ := by
    have : t / Λ ≤ b * t := by
      rw [div_le_iff₀ hΛ]
      have : 1 ≤ b * Λ := by rw [div_le_iff₀ hΛ] at hbΛ; linarith
      nlinarith
    linarith
  have hmin : min (ggf a e t) z ≤ z := min_le_right _ _
  have hmin0 : 0 ≤ min (ggf a e t) z := by
    apply le_min _ hz
    unfold ggf; exact mul_nonneg hn0 (le_trans zero_le_one (one_le_qf ha he))
  calc min (ggf a e t) z * (1 - b * t) * nnf a t ≤ z * (1 - t / Λ) * nnf a 0 := by
        apply mul_le_mul (mul_le_mul hmin hLΛ hL hz) hnle hn0
        exact mul_nonneg hz (le_trans hL hLΛ)
    _ = z * nnf a 0 * (1 - t / Λ) := by ring

end WDB234SA

section S5F

open Real MeasureTheory Set Filter Topology

namespace WDB234S5F

theorem cauchy_laplace {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * Real.cos (t * s) = a / (a ^ 2 + t ^ 2) := by
  set z : ℂ := (-a : ℂ) + (t : ℂ) * Complex.I with hz
  have hre : z.re < 0 := by simp [hz]; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hpt : ∀ s : ℝ, Real.exp (-a * s) * Real.cos (t * s) = RCLike.re (Complex.exp (z * s)) := by
    intro s
    rw [RCLike.re_to_complex, Complex.exp_re]
    simp [hz, Complex.mul_re, Complex.mul_im]
  simp_rw [hpt]
  rw [integral_re hint, h]
  have hz0 : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hz] at this; linarith
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, RCLike.re_to_complex]
  rw [Complex.div_re]
  simp [hz, Complex.normSq_apply]
  first | (field_simp; ring) | field_simp | ring

theorem tent_cos {L : ℝ} (hL : 0 < L) (y : ℝ) : 0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (y * t) := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    apply intervalIntegral.integral_nonneg hL.le
    intro t ht
    simp only [zero_mul, Real.cos_zero, mul_one]
    have : t / L ≤ 1 := (div_le_one hL).2 ht.2
    linarith
  · have hd : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt
        (fun t => (1 - t / L) * (Real.sin (y * t) / y) - Real.cos (y * t) / (L * y ^ 2))
        ((1 - t / L) * Real.cos (y * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => y * t) y t := by simpa using (hasDerivAt_id t).const_mul y
      have hs := (h1.sin).div_const y
      have hc := (h1.cos).div_const (L * y ^ 2)
      have hl : HasDerivAt (fun t => 1 - t / L) (-(1 / L)) t := by
        simpa using ((hasDerivAt_id t).div_const L).const_sub 1
      have := (hl.mul hs).sub hc
      have hL0 : L ≠ 0 := hL.ne'
      exact this.congr_deriv (by first | (field_simp; ring) | field_simp | ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1 - x / L) * Real.cos (y * x))).intervalIntegrable 0 L)]
    have e : ((1 - L / L) * (Real.sin (y * L) / y) - Real.cos (y * L) / (L * y ^ 2)) -
        ((1 - 0 / L) * (Real.sin (y * 0) / y) - Real.cos (y * 0) / (L * y ^ 2)) =
        (1 - Real.cos (y * L)) / (L * y ^ 2) := by
      rw [div_self hL.ne']; simp; ring
    rw [e]
    apply div_nonneg (by linarith [Real.cos_le_one (y * L)])
    positivity

theorem pd_mul_mix {L : ℝ} (hL : 0 ≤ L) {φ w : ℝ → ℝ} (hφ : Continuous φ) (hw : Continuous w)
    (hw0 : ∀ s, 0 < s → 0 ≤ w s) (hwi : IntegrableOn w (Ioi 0))
    (hpd : ∀ y, 0 ≤ ∫ t in (0 : ℝ)..L, φ t * Real.cos (y * t)) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, φ t * (∫ s in Ioi (0 : ℝ), w s * Real.cos (t * s)) * Real.cos (ξ * t) := by
  set F : ℝ → ℝ → ℝ := fun t s => (φ t * Real.cos (ξ * t)) * (w s * Real.cos (t * s)) with hF
  have hrow : ∀ t, φ t * (∫ s in Ioi (0 : ℝ), w s * Real.cos (t * s)) * Real.cos (ξ * t) =
      ∫ s in Ioi (0 : ℝ), F t s := by
    intro t
    simp only [hF]
    rw [integral_const_mul]
    ring
  simp_rw [hrow]
  rw [intervalIntegral.integral_of_le hL]
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    fun_prop
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun t : ℝ => |φ t|) (volume.restrict (Ioc (0 : ℝ) L)) := by
      have : IntegrableOn (fun t : ℝ => |φ t|) (Icc 0 L) := (hφ.abs).continuousOn.integrableOn_Icc
      exact this.mono_set Ioc_subset_Icc_self
    have hg : Integrable (fun s : ℝ => |w s|) (volume.restrict (Ioi (0 : ℝ))) := Integrable.abs hwi
    refine (hf.mul_prod hg).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (ξ * t)
    have h2 := Real.abs_cos_le_one (t * s)
    calc |φ t| * |Real.cos (ξ * t)| * (|w s| * |Real.cos (t * s)|) ≤ |φ t| * 1 * (|w s| * 1) := by gcongr
      _ = |φ t| * |w s| := by ring
  rw [integral_integral_swap hint]
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  show (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) L, F t s
  rw [← intervalIntegral.integral_of_le hL]
  have e : ∀ t, F t s = (w s / 2) * (φ t * Real.cos ((s - ξ) * t) + φ t * Real.cos ((s + ξ) * t)) := by
    intro t
    simp only [hF]
    rw [show (s - ξ) * t = t * s - ξ * t by ring, show (s + ξ) * t = t * s + ξ * t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add]
  · exact mul_nonneg (div_nonneg (hw0 s hs) (by norm_num)) (add_nonneg (hpd _) (hpd _))
  · exact (hφ.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact (hφ.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem pd_mix {L : ℝ} (hL : 0 ≤ L) {φ w k : ℝ → ℝ} (hφ : Continuous φ) (hw : Continuous w)
    (hw0 : ∀ s, 0 < s → 0 ≤ w s) (hwi : IntegrableOn w (Ioi 0))
    (hk : ∀ t, k t = ∫ s in Ioi (0 : ℝ), w s * Real.cos (t * s))
    (hpd : ∀ y, 0 ≤ ∫ t in (0 : ℝ)..L, φ t * Real.cos (y * t)) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, φ t * k t * Real.cos (ξ * t) := by
  simp only [hk]
  exact pd_mul_mix hL hφ hw hw0 hwi hpd ξ

theorem cauchy_w {B : ℝ} (hB : 0 < B) :
    Continuous (fun s : ℝ => Real.exp (-B * s)) ∧ (∀ s : ℝ, 0 < s → 0 ≤ Real.exp (-B * s)) ∧
      IntegrableOn (fun s : ℝ => Real.exp (-B * s)) (Ioi 0) :=
  ⟨by fun_prop, fun s _ => (Real.exp_pos _).le, integrableOn_exp_mul_Ioi (by linarith) 0⟩

theorem tent_c1_pd {B L : ℝ} (hB : 0 < B) (hL : 0 < L) (y : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (B / (B ^ 2 + t ^ 2)) * Real.cos (y * t) := by
  obtain ⟨hw, hw0, hwi⟩ := cauchy_w hB
  exact pd_mix hL.le (φ := fun t => 1 - t / L) (k := fun t => B / (B ^ 2 + t ^ 2))
    (by fun_prop) hw hw0 hwi (fun t => (cauchy_laplace hB t).symm) (tent_cos hL) y

theorem tent_c2_pd {B L : ℝ} (hB : 0 < B) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, ((1 - t / L) * (B / (B ^ 2 + t ^ 2))) * (B / (B ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by
  obtain ⟨hw, hw0, hwi⟩ := cauchy_w hB
  have hc : Continuous (fun t : ℝ => (1 - t / L) * (B / (B ^ 2 + t ^ 2))) :=
    (continuous_const.sub (continuous_id.div_const L)).mul
      (continuous_const.div (by fun_prop) (fun t => by positivity))
  exact pd_mix hL.le (φ := fun t => (1 - t / L) * (B / (B ^ 2 + t ^ 2))) (k := fun t => B / (B ^ 2 + t ^ 2))
    hc hw hw0 hwi (fun t => (cauchy_laplace hB t).symm) (fun y => tent_c1_pd hB hL y) ξ

noncomputable def Gs (s y : ℝ) : ℝ := y / (2 * s ^ 2 * (s ^ 2 + y ^ 2)) + Real.arctan (y / s) / (2 * s ^ 3)

theorem hasDerivAt_Gs {s : ℝ} (hs : 0 < s) (y : ℝ) : HasDerivAt (Gs s) (1 / (s ^ 2 + y ^ 2) ^ 2) y := by
  have hs0 : s ≠ 0 := hs.ne'
  have hD : s ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hD2 : 2 * s ^ 2 * (s ^ 2 + y ^ 2) ≠ 0 := by positivity
  have hE : 1 + (y / s) ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun y : ℝ => 2 * s ^ 2 * (s ^ 2 + y ^ 2)) (2 * s ^ 2 * (2 * y)) y := by
    have := ((hasDerivAt_id y).pow 2).const_add (s ^ 2)
    have := this.const_mul (2 * s ^ 2)
    simpa using this
  have h1 := (hasDerivAt_id y).div hden hD2
  have h2 := ((Real.hasDerivAt_arctan (y / s)).comp y ((hasDerivAt_id y).div_const s)).div_const (2 * s ^ 3)
  have := h1.add h2
  unfold Gs
  refine this.congr_deriv ?_
  simp only [id]
  first | (field_simp; ring) | field_simp

theorem tendsto_Gs {s : ℝ} (hs : 0 < s) : Tendsto (Gs s) atTop (𝓝 (π / (4 * s ^ 3))) := by
  have h2s : (0 : ℝ) < 2 * s ^ 2 := by positivity
  have hA : Tendsto (fun y : ℝ => y / (2 * s ^ 2 * (s ^ 2 + y ^ 2))) atTop (𝓝 0) := by
    have hup : Tendsto (fun y : ℝ => 1 / (2 * s ^ 2 * y)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop h2s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y hy
      positivity
    · filter_upwards [eventually_gt_atTop 0] with y hy
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hs 4]
  have hB : Tendsto (fun y : ℝ => Real.arctan (y / s) / (2 * s ^ 3)) atTop (𝓝 (π / 2 / (2 * s ^ 3))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hs)).div_const _
  have := hA.add hB
  rw [zero_add] at this
  have e : π / 2 / (2 * s ^ 3) = π / (4 * s ^ 3) := by
    have : s ^ 3 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at this
  exact this

theorem inv_sq_int {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => 1 / (s ^ 2 + y ^ 2) ^ 2) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), 1 / (s ^ 2 + y ^ 2) ^ 2 = π / (4 * s ^ 3) := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (Gs s) (1 / (s ^ 2 + y ^ 2) ^ 2) y := fun y _ => hasDerivAt_Gs hs y
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ 1 / (s ^ 2 + y ^ 2) ^ 2 := fun y _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos (tendsto_Gs hs), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos (tendsto_Gs hs)]
  simp [Gs]

theorem R3_rep {a : ℝ} (ha : 0 < a) (t : ℝ) :
    1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3 = 4 / π * ∫ y in Ioi (0 : ℝ), 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2 := by
  have hp : 0 < a ^ 2 + t ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.2 hp
  have h := (inv_sq_int hsq).2
  rw [Real.sq_sqrt hp.le] at h
  rw [h]
  have : Real.sqrt (a ^ 2 + t ^ 2) ^ 3 ≠ 0 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem pd_ymix {L : ℝ} (hL : 0 ≤ L) (ξ : ℝ) {φ h : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hK : Continuous (Function.uncurry K)) (hh : IntegrableOn h (Ioi 0)) (hKb : ∀ t y, |K t y| ≤ h y)
    (hpd : ∀ y, 0 < y → 0 ≤ ∫ t in (0 : ℝ)..L, φ t * K t y * Real.cos (ξ * t)) :
    0 ≤ ∫ t in (0 : ℝ)..L, φ t * (∫ y in Ioi (0 : ℝ), K t y) * Real.cos (ξ * t) := by
  set F : ℝ → ℝ → ℝ := fun t y => (φ t * Real.cos (ξ * t)) * K t y with hF
  have hrow : ∀ t, φ t * (∫ y in Ioi (0 : ℝ), K t y) * Real.cos (ξ * t) = ∫ y in Ioi (0 : ℝ), F t y := by
    intro t
    simp only [hF]
    rw [integral_const_mul]
    ring
  simp_rw [hrow]
  rw [intervalIntegral.integral_of_le hL]
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ => φ p.1 * Real.cos (ξ * p.1)) := by fun_prop
    exact h1.mul hK
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun t : ℝ => |φ t|) (volume.restrict (Ioc (0 : ℝ) L)) := by
      have : IntegrableOn (fun t : ℝ => |φ t|) (Icc 0 L) := (hφ.abs).continuousOn.integrableOn_Icc
      exact this.mono_set Ioc_subset_Icc_self
    refine (hf.mul_prod hh).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨t, y⟩
    simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (ξ * t)
    have h2 := hKb t y
    calc |φ t| * |Real.cos (ξ * t)| * |K t y| ≤ |φ t| * 1 * h y := by gcongr
      _ = |φ t| * h y := by ring
  rw [integral_integral_swap hint]
  apply setIntegral_nonneg measurableSet_Ioi
  intro y hy
  show (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) L, F t y
  rw [← intervalIntegral.integral_of_le hL]
  have e : ∀ t, F t y = φ t * K t y * Real.cos (ξ * t) := by intro t; simp only [hF]; ring
  rw [intervalIntegral.integral_congr (fun t _ => e t)]
  exact hpd y hy

theorem tent_R3_pd {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
  have e : ∀ t, (1 - t / L) * (1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) =
      4 / π * ((1 - t / L) * (∫ y in Ioi (0 : ℝ), 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2) * Real.cos (ξ * t)) := by
    intro t; rw [R3_rep ha t]; ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul]
  refine mul_nonneg (by positivity) ?_
  have hK : Continuous (Function.uncurry (fun t y : ℝ => 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2)) := by
    show Continuous (fun p : ℝ × ℝ => 1 / (a ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ 2)
    exact continuous_const.div (by fun_prop) (fun p => by positivity)
  have hKb : ∀ t y : ℝ, |1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2| ≤ 1 / (a ^ 2 + y ^ 2) ^ 2 := by
    intro t y
    rw [abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have : a ^ 2 + y ^ 2 ≤ a ^ 2 + t ^ 2 + y ^ 2 := by nlinarith [sq_nonneg t]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hpd : ∀ y, 0 < y → 0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2) * Real.cos (ξ * t) := by
    intro y _
    set B := Real.sqrt (a ^ 2 + y ^ 2) with hBdef
    have hp : 0 < a ^ 2 + y ^ 2 := by positivity
    have hB : 0 < B := Real.sqrt_pos.2 hp
    have hB2 : B ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt hp.le
    have e2 : ∀ t, (1 - t / L) * (1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2) * Real.cos (ξ * t) =
        1 / B ^ 2 * (((1 - t / L) * (B / (B ^ 2 + t ^ 2))) * (B / (B ^ 2 + t ^ 2)) * Real.cos (ξ * t)) := by
      intro t
      have h3 : a ^ 2 + t ^ 2 + y ^ 2 = B ^ 2 + t ^ 2 := by rw [hB2]; ring
      rw [h3]
      have : B ^ 2 + t ^ 2 ≠ 0 := by positivity
      have : B ≠ 0 := hB.ne'
      have : L ≠ 0 := hL.ne'
      first | (field_simp; ring) | field_simp
    rw [intervalIntegral.integral_congr (fun t _ => e2 t), intervalIntegral.integral_const_mul]
    exact mul_nonneg (by positivity) (tent_c2_pd hB hL ξ)
  exact pd_ymix hL.le ξ (φ := fun t => 1 - t / L) (K := fun t y => 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2)
    (h := fun y => 1 / (a ^ 2 + y ^ 2) ^ 2) (by fun_prop) hK (inv_sq_int ha).1 hKb hpd

theorem tent_aR3_pd {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
  have e : ∀ t, (1 - t / L) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) =
      a ^ 2 * ((1 - t / L) * (1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)) := by
    intro t; ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul]
  exact mul_nonneg (by positivity) (tent_R3_pd ha hL ξ)

theorem Tg_bound {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ξ : ℝ) :
    -(a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 * ((1 - β) ^ 2 / (2 * β))) ≤
      ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
  have hc : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  set C : ℝ := a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 with hC
  set L : ℝ := 1 / β with hLdef
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by rw [hLdef, le_div_iff₀ hβ0]; linarith
  have hβL : β * L = 1 := by rw [hLdef]; exact mul_one_div_cancel hβ0.ne'
  have hkc : Continuous (fun t : ℝ => (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_const.div (by fun_prop) (fun t => by positivity))).mul (by fun_prop)
  have htent : ∀ t : ℝ, (1 - β * t) = (1 - t / L) := by
    intro t; rw [hLdef, div_div_eq_mul_div, div_one]; ring
  have hfull : 0 ≤ ∫ t in (0 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
    have := tent_aR3_pd ha hL ξ
    simp only [htent]
    exact this
  have hsplit : ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) =
      (∫ t in (0 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)) -
        ∫ t in (1 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hkc.intervalIntegrable 0 1) (hkc.intervalIntegrable 1 L)]
    ring
  have htail : ∫ t in (1 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) ≤
      ∫ t in (1 : ℝ)..L, (1 - β * t) * C := by
    apply intervalIntegral.integral_mono_on hL1 (hkc.intervalIntegrable 1 L)
      ((by fun_prop : Continuous (fun t : ℝ => (1 - β * t) * C)).intervalIntegrable 1 L)
    intro t ht
    have hnn : 0 ≤ 1 - β * t := by nlinarith [ht.2]
    have hR : Real.sqrt (1 + a ^ 2) ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
      apply Real.sqrt_le_sqrt; nlinarith [ht.1]
    have hq : a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3 ≤ C := by
      rw [hC]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hc.le hR 3
    have hq0 : 0 ≤ a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3 := by positivity
    calc (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)
        ≤ (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg hnn hq0)
      _ ≤ (1 - β * t) * C := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hq hnn
  have hval : ∫ t in (1 : ℝ)..L, (1 - β * t) * C = C * ((1 - β) ^ 2 / (2 * β)) := by
    have hd : ∀ t ∈ uIcc (1 : ℝ) L, HasDerivAt (fun t : ℝ => (t - β * (t * t) / 2) * C) ((1 - β * t) * C) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (t - β * (t * t) / 2) * C) ((1 - β * (1 * t + t * 1) / 2) * C) t :=
        ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul β).div_const 2)).mul_const C
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => (1 - β * t) * C)).intervalIntegrable 1 L)]
    rw [hLdef]
    have hβne : β ≠ 0 := hβ0.ne'
    first | (field_simp; ring) | field_simp
  rw [hsplit]
  linarith [hfull, htail, hval]

end WDB234S5F

end S5F

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral Finset

lemma gl_nn_eq (a t : ℝ) : WDB234SI.nn a t = nnf a t := by
  unfold WDB234SI.nn nnf cc Rr; simp only [sq]

lemma gl_kplus_eq (x : ℝ) : WDB234SI.kplus x = kplus x := rfl

lemma gl_wpc_eq (ξ : ℝ) (i : ℕ) : WDB234SI.wpc ξ i = wpc 64 ξ i := by
  unfold WDB234SI.wpc wpc
  first | rfl | simp only [Nat.cast_ofNat] | norm_num

lemma gl_Rr_sqrt (a t : ℝ) : Rr a t = Real.sqrt (a ^ 2 + t ^ 2) := by unfold Rr; simp only [sq]

lemma gl_RR_Rr (a t : ℝ) : RR a t = Rr a t := by unfold RR Rr; simp only [sq]

lemma gl_cc_sqrt (a : ℝ) : cc a = Real.sqrt (1 + a ^ 2) := by unfold cc; simp only [sq]

lemma gl_RR_one (a : ℝ) : RR a 1 = cc a := by unfold RR cc; congr 1; ring

lemma gl_tR (a t : ℝ) : t / Rr a t = t * iR a t := by unfold iR; rw [div_eq_mul_inv]

lemma gl_iR_sq (a t : ℝ) : iR a t * iR a t = 1 / (a * a + t * t) := by
  unfold iR; rw [← mul_inv, Rr_sq, one_div]

lemma gl_tiR_sq (a t : ℝ) : (t * iR a t) * (t * iR a t) = t * t / (a * a + t * t) := by
  rw [show (t * iR a t) * (t * iR a t) = t * t * (iR a t * iR a t) by ring, gl_iR_sq, mul_one_div]

lemma gl_K (a t : ℝ) : a * a * (iR a t * iR a t) * iR a t = a ^ 2 / RR a t ^ 3 := by
  rw [gl_RR_Rr]; unfold iR; rw [div_eq_mul_inv, ← inv_pow]; ring

lemma gl_qf (a e t : ℝ) : qf a e t = 1 + e / 2 * (a * a / (a * a + t * t)) := by
  unfold qf; rw [gl_iR_sq]; ring

lemma gl_mul_div {N X : ℝ} (h : N ≠ 0) : N * (X / N) = X := by
  rw [mul_comm]; exact div_mul_cancel₀ X h

lemma gl_m_facts {m : ℕ} (hm : 30 ≤ m) :
    0 < 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 / 30 ∧ 30 / 31 ≤ (m : ℝ) / ((m : ℝ) + 1) ∧ (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
  have hm0 : (30 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le (by norm_num) hm0, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

lemma gl_er {m : ℕ} (hm : 30 ≤ m) {a a1 a2 er : ℝ} (ha : 0 < a) (ha1 : a1 ≤ a) (ha2 : a ≤ a2)
    (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (her0 : 0 ≤ er)
    (h : 2025 * a2 ≤ 208 * er ^ 3 ∨ (0 < a1 ∧ 1 ≤ 30 * a1 * er)) : 1 / (m : ℝ) / a ≤ er := by
  have hm0 : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have hx0 : 0 < 1 / (m : ℝ) / a := div_pos (one_div_pos.2 hmp) ha
  rcases h with h | ⟨h1, h2⟩
  · have key : 208 * (1 / (m : ℝ) / a) ^ 3 ≤ 2025 * a := by
      have e1 : (1 / (m : ℝ) / a) ^ 3 = 1 / ((m : ℝ) ^ 3 * a ^ 3) := by
        rw [div_div, div_pow, one_pow, mul_pow]
      rw [e1, mul_one_div, div_le_iff₀ (mul_pos (pow_pos hmp 3) (pow_pos ha 3))]
      nlinarith [hout]
    have k : (1 / (m : ℝ) / a) ^ 3 ≤ er ^ 3 := by nlinarith
    exact (pow_le_pow_iff_left₀ hx0.le her0 (by norm_num)).1 k
  · have k1 : 1 / (m : ℝ) / a ≤ 1 / (30 * a1) := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by linarith)
      exact mul_le_mul hm0 ha1 h1.le hmp.le
    have k2 : 1 / (30 * a1) ≤ er := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

lemma gl_nnf_pos {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < nnf a t := by
  unfold nnf cc Rr
  have : Real.sqrt (a * a + t * t) < Real.sqrt (1 + a * a) :=
    Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t)) (by nlinarith)
  linarith

lemma gl_L_nonneg {b t : ℝ} (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) : 0 ≤ 1 - b * t := by
  nlinarith

lemma gl_L_le_one {b t : ℝ} (hb0 : 0 ≤ b) (ht0 : 0 ≤ t) : 1 - b * t ≤ 1 := by
  nlinarith

lemma gl_nnf_one (a : ℝ) : nnf a 1 = 0 := by
  unfold nnf cc Rr; rw [show a * a + 1 * 1 = 1 + a * a by ring, sub_self]

lemma gl_Rr_lip {a s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Rr a t ≤ Rr a s + (t - s) := by
  have hRs : s ≤ Rr a s := by
    unfold Rr
    calc s = Real.sqrt (s * s) := (Real.sqrt_mul_self hs).symm
      _ ≤ Real.sqrt (a * a + s * s) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg a])
  have hX : 0 ≤ Rr a s + (t - s) := by linarith
  have key : a * a + t * t ≤ (Rr a s + (t - s)) * (Rr a s + (t - s)) := by
    nlinarith [Rr_sq a s, mul_le_mul_of_nonneg_right hRs (sub_nonneg.2 hst)]
  calc Rr a t = Real.sqrt (a * a + t * t) := rfl
    _ ≤ Real.sqrt ((Rr a s + (t - s)) * (Rr a s + (t - s))) := Real.sqrt_le_sqrt key
    _ = Rr a s + (t - s) := Real.sqrt_mul_self hX

lemma gl_nnf_le_one {a t : ℝ} (ha : 0 ≤ a) : nnf a t ≤ 1 := by
  have h1 : cc a ≤ 1 + a := by
    unfold cc
    calc Real.sqrt (1 + a * a) ≤ Real.sqrt ((1 + a) * (1 + a)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + a := Real.sqrt_mul_self (by linarith)
  have h2 : a ≤ Rr a t := by
    unfold Rr
    calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a * a + t * t) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg t])
  unfold nnf; linarith

lemma gl_g_anti {a e s u : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ ggf a e u ∧ ggf a e u ≤ ggf a e s := by
  have hn := nnf_anti_t (a := a) hs hsu
  have hn0 := nnf_nonneg (a := a) (le_trans hs hsu) hu
  have hS : a * a / (a * a + u * u) ≤ a * a / (a * a + s * s) :=
    div_le_div_of_nonneg_left (mul_self_nonneg a) (by positivity) (by nlinarith)
  have hq : qf a e u ≤ qf a e s := by
    rw [gl_qf, gl_qf]
    have := mul_le_mul_of_nonneg_left hS (show 0 ≤ e / 2 by linarith)
    linarith
  have hq1 := one_le_qf ha he (t := u)
  unfold ggf
  exact ⟨mul_nonneg hn0 (by linarith), mul_le_mul hn hq (by linarith) (le_trans hn0 hn)⟩

lemma gl_ite_ii {f1 f2 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume 0 1 := by
  have i1 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume 0 T :=
    (h1.intervalIntegrable 0 T).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT0] at ht; simp only [if_pos ht.2])
  have i2 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume T 1 :=
    (h2.intervalIntegrable T 1).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT1] at ht; simp only [if_neg (not_lt.2 ht.1.le)])
  exact i1.trans i2

lemma gl_ite_int {f1 f2 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t in (0 : ℝ)..1, (if t < T then f1 t else f2 t) = (∫ t in (0 : ℝ)..T, f1 t) + ∫ t in T..1, f2 t := by
  have i1 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume 0 T :=
    (h1.intervalIntegrable 0 T).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT0] at ht; simp only [if_pos ht.2])
  have i2 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume T 1 :=
    (h2.intervalIntegrable T 1).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT1] at ht; simp only [if_neg (not_lt.2 ht.1.le)])
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · exact intervalIntegral.integral_congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT0] at ht; simp only [if_pos ht.2])
  · exact intervalIntegral.integral_congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT1] at ht; simp only [if_neg (not_lt.2 ht.1.le)])

theorem gl_int_le_steps {f : ℝ → ℝ} {M : ℕ → ℝ} (hfi : IntervalIntegrable f volume 0 1)
    (h : ∀ i : ℕ, i < 64 → ∀ t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), f t ≤ M i) :
    ∫ t in (0 : ℝ)..1, f t ≤ ∑ i ∈ range 64, M i / 64 := by
  set a : ℕ → ℝ := fun k => (k : ℝ) / 64 with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have ha64 : a 64 = 1 := by norm_num [ha]
  have hle : ∀ k, a k ≤ a (k + 1) := fun k => by
    simp only [ha]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hint : ∀ k, k < 64 → IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    apply hfi.mono_set
    rw [Set.uIcc_of_le (hle k), Set.uIcc_of_le zero_le_one]
    intro t ht
    simp only [ha] at ht
    have hk' : (k : ℝ) + 1 ≤ 64 := by exact_mod_cast hk
    push_cast at ht
    constructor
    · exact le_trans (by positivity) ht.1
    · linarith [ht.2, (div_le_one (by norm_num : (0:ℝ) < 64)).2 hk']
  have hlim : ∫ t in (0 : ℝ)..1, f t = ∫ t in (a 0)..(a 64), f t := by rw [ha0, ha64]
  rw [hlim, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  apply Finset.sum_le_sum
  intro i hi
  have hi64 : i < 64 := Finset.mem_range.1 hi
  have e : M i / 64 = ∫ t in (a i)..(a (i + 1)), M i := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; simp only [ha]; push_cast; ring
  rw [e]
  apply intervalIntegral.integral_mono_on (hle i) (hint i hi64) intervalIntegrable_const
  intro t ht
  exact h i hi64 t (by simpa [ha] using ht)

noncomputable def glG1 (a e b t : ℝ) : ℝ := (1 - b * t) * g2f a e t - 2 * (b * g1f a e t)
noncomputable def glG2 (a e b t : ℝ) : ℝ :=
  (1 - b * t) * (g1f a e t * g1f a e t + ggf a e t * g2f a e t) - 2 * (b * (ggf a e t * g1f a e t))
noncomputable def glK (a t : ℝ) : ℝ := a * a * (iR a t * iR a t) * iR a t
noncomputable def glQL (a e b T t : ℝ) : ℝ := 2 * b * (t * iR a t) * qf a e T
noncomputable def glQR (a e b T t : ℝ) : ℝ :=
  (2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t))) / nnf a T +
    (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * glK a t / nnf a T
noncomputable def glQ (a e b T t : ℝ) : ℝ := if t < T then glQL a e b T t else glQR a e b T t
noncomputable def glPsi (a e b z t : ℝ) : ℝ := min (ggf a e t) z * (1 - b * t) * nnf a t

lemma gl_pt {a e b T t ξ : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT0 : 0 ≤ T) (hT1 : T < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) -
        ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t))) +
      e / 2 * (glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t))) ≤
    (if t < T then ggf a e T * (glG1 a e b t * (1 - Real.cos (ξ * t))) else glG2 a e b t * (1 - Real.cos (ξ * t))) := by
  have hw := w_nonneg ξ t
  have hNT := gl_nnf_pos (a := a) hT0 hT1
  have hNTne : nnf a T ≠ 0 := hNT.ne'
  have hnn := nnf_nonneg (a := a) ht0 ht1
  have hL : 0 ≤ 1 - b * t := by nlinarith
  have hq1 := one_le_qf ha he (t := T)
  have hz0 : 0 ≤ ggf a e T := mul_nonneg hNT.le (by linarith)
  have hc := nq_cross_nonneg ha he ht0
  have hq2 : nnf a t * q2f a e t = e / 2 * nnf a t * S2 a t := by rw [q2f_eq a e t ha]; ring
  have e2 : nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) = (nnf a T * glQ a e b T t) * (1 - Real.cos (ξ * t)) := by ring
  by_cases htT : t < T
  · rw [if_pos htT]
    have hgz : ggf a e T ≤ ggf a e t := (gl_g_anti ha he ht0 htT.le hT1.le).2
    have hpsi : glPsi a e b (ggf a e T) t = ggf a e T * (1 - b * t) * nnf a t := by
      unfold glPsi; rw [min_eq_right hgz]
    have hQ : nnf a T * glQ a e b T t = 2 * b * ggf a e T * (t * iR a t) := by
      unfold glQ glQL; rw [if_pos htT]
      show nnf a T * (2 * b * (t * iR a t) * qf a e T) = 2 * b * (nnf a T * qf a e T) * (t * iR a t)
      ring
    have h1 := P_left ha he hb0 ht0 hnn hz0
    have h2 := cap_lower (t := t) (m := ggf a e T) (z := ggf a e T) (L := 1 - b * t) ha he hz0 le_rfl hL
    have e1 : ggf a e T * glG1 a e b t = ggf a e T * (-(2 * b) * g1f a e t) + ggf a e T * (1 - b * t) * (n2f a t * qf a e t) +
        ggf a e T * (1 - b * t) * (2 * (n1f a t * q1f a e t)) + ggf a e T * (1 - b * t) * (nnf a t * q2f a e t) := by
      unfold glG1; exact G1_split a e b (ggf a e T) t
    have hlow : 2 * b * ggf a e T * (t * iR a t) - ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t) +
        e / 2 * (glPsi a e b (ggf a e T) t * S2 a t) ≤ ggf a e T * glG1 a e b t := by
      rw [hpsi, e1]; unfold glK
      have h3 : 0 ≤ ggf a e T * (1 - b * t) * (2 * (n1f a t * q1f a e t)) := mul_nonneg (mul_nonneg hz0 hL) hc
      have h4 : ggf a e T * (1 - b * t) * (nnf a t * q2f a e t) = e / 2 * (ggf a e T * (1 - b * t) * nnf a t * S2 a t) := by
        rw [hq2]; ring
      linarith
    have := mul_le_mul_of_nonneg_right hlow hw
    rw [e2, hQ]; linarith [this]
  · rw [if_neg htT]
    have hTt : T ≤ t := not_lt.1 htT
    have hgz : ggf a e t ≤ ggf a e T := (gl_g_anti ha he hT0 hTt ht1).2
    have hg0 : 0 ≤ ggf a e t := (gl_g_anti ha he hT0 hTt ht1).1
    have hpsi : glPsi a e b (ggf a e T) t = ggf a e t * (1 - b * t) * nnf a t := by
      unfold glPsi; rw [min_eq_left hgz]
    have hQ : nnf a T * glQ a e b T t = 2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t)) +
        (ggf a e T - ggf a e t) * (1 - b * t) * glK a t := by
      unfold glQ; rw [if_neg htT]; unfold glQR
      rw [mul_add, gl_mul_div hNTne, gl_mul_div hNTne]
      try rfl
    have h1 := P_right (e := e) ha he hb0 ht0 hnn hL
    have h2 := cap_lower_gain (t := t) ha he hg0 hgz hL
    have e1 := G2_split a e b t
    have hlow : 2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t)) +
        (ggf a e T - ggf a e t) * (1 - b * t) * glK a t - ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t) +
        e / 2 * (glPsi a e b (ggf a e T) t * S2 a t) ≤ glG2 a e b t := by
      rw [hpsi]; unfold glG2 glK; rw [e1]
      have h3 : 0 ≤ ggf a e t * (1 - b * t) * (2 * (n1f a t * q1f a e t)) := mul_nonneg (mul_nonneg hg0 hL) hc
      have h4 : ggf a e t * (1 - b * t) * (nnf a t * q2f a e t) = e / 2 * (ggf a e t * (1 - b * t) * nnf a t * S2 a t) := by
        rw [hq2]; ring
      linarith
    have := mul_le_mul_of_nonneg_right hlow hw
    rw [e2, hQ]; linarith [this]

lemma gl_pc_le {a e b T : ℝ} (Cl : WDB234SI.CellR) (ha : 0 < a) (he : 0 ≤ e) (hb30 : 30 / 31 ≤ b) (hb1 : b ≤ 1)
    (hA10 : 0 ≤ Cl.a1) (ha1 : Cl.a1 ≤ a) (ha2 : a ≤ Cl.a2) (heb : e ≤ Cl.eb)
    (hT0 : 0 ≤ T) (hT1 : T < 1) (hT10 : 0 ≤ Cl.T1) (hTC1 : Cl.T1 ≤ T) (hTC2 : T ≤ Cl.T2)
    (i : ℕ) (hi : i < 64) (t : ℝ) (ht : t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64)) :
    WDB234SI.pc Cl i ≤ glQ a e b T t := by
  have hb0 : 0 ≤ b := by linarith
  have hNT := gl_nnf_pos (a := a) hT0 hT1
  have hi' : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
  have htl0 : 0 ≤ (i : ℝ) / 64 := by positivity
  have htr1 : ((i : ℝ) + 1) / 64 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hi'
  have htl1 : (i : ℝ) / 64 < 1 := by
    have : (i : ℝ) / 64 < ((i : ℝ) + 1) / 64 := div_lt_div_of_pos_right (lt_add_one (i : ℝ)) (by norm_num)
    linarith
  obtain ⟨ht1, ht2⟩ := ht
  have ht0 : 0 ≤ t := le_trans htl0 ht1
  have ht1' : t ≤ 1 := le_trans ht2 htr1
  have htr0 : 0 ≤ ((i : ℝ) + 1) / 64 := le_trans ht0 ht2
  simp only [WDB234SI.pc, WDB234SI.gainR, gl_nn_eq]
  set tl : ℝ := (i : ℝ) / 64 with htl
  set tr : ℝ := ((i : ℝ) + 1) / 64 with htr
  have hA0 : 0 ≤ tl / Real.sqrt (Cl.a2 ^ 2 + tl ^ 2) := div_nonneg htl0 (Real.sqrt_nonneg _)
  have hA : tl / Real.sqrt (Cl.a2 ^ 2 + tl ^ 2) ≤ tl / Rr Cl.a2 tl := le_of_eq (by rw [gl_Rr_sqrt])
  by_cases htT : t < T
  · unfold glQ; rw [if_pos htT]
    have hnot : ¬ (Cl.T2 ≤ tl) := fun h => by linarith
    rw [if_neg hnot, add_zero]
    have hpl := piece_left (B := nnf Cl.a2 tr) (N1 := nnf Cl.a1 Cl.T1) ha ha2 hb30 htl0 ht1 hA0 hA (min_le_left _ _)
    rw [gl_tR] at hpl
    have hq := one_le_qf ha he (t := T)
    have h0 : 0 ≤ 2 * b * (t * iR a t) :=
      mul_nonneg (mul_nonneg (by norm_num) hb0) (mul_nonneg ht0 (iR_pos ha t).le)
    unfold glQL
    calc _ ≤ 2 * b * (t * iR a t) := hpl
      _ = 2 * b * (t * iR a t) * 1 := by ring
      _ ≤ 2 * b * (t * iR a t) * qf a e T := mul_le_mul_of_nonneg_left hq h0
  · unfold glQ; rw [if_neg htT]
    have hTt : T ≤ t := not_lt.1 htT
    have hL : 0 ≤ 1 - b * t := by nlinarith
    have hK : 0 ≤ glK a t := by
      unfold glK
      exact mul_nonneg (mul_nonneg (mul_self_nonneg a) (mul_self_nonneg _)) (iR_pos ha t).le
    have hgain0 : 0 ≤ (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * glK a t / nnf a T := by
      have hg := (gl_g_anti ha he hT0 hTt ht1').2
      have hd : 0 ≤ nnf a T * qf a e T - nnf a t * qf a e t := by
        show 0 ≤ ggf a e T - ggf a e t; linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hd hL) hK) hNT.le
    have hC0 : 0 ≤ (1 - tr) * (tl ^ 2 / (Cl.a2 ^ 2 + tl ^ 2)) :=
      mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by positivity))
    have hprA : ∀ (flag : Bool), (flag = true → T ≤ tl) →
        2 * (30 / 31) * (tl / Real.sqrt (Cl.a2 ^ 2 + tl ^ 2)) * min 1 (nnf Cl.a2 tr / nnf Cl.a1 Cl.T1) +
          (if flag then (1 - tr) * (tl ^ 2 / (Cl.a2 ^ 2 + tl ^ 2)) / nnf Cl.a1 Cl.T1 else 0) ≤
        (2 * b * nnf a t * (t / Rr a t) + (1 - b * t) * (t * t / (a * a + t * t))) / nnf a T := fun flag hflag =>
      piece_right (β := b) (tr := tr) (C := (1 - tr) * (tl ^ 2 / (Cl.a2 ^ 2 + tl ^ 2))) (B := nnf Cl.a2 tr)
        (N1 := nnf Cl.a1 Cl.T1) hA10 ha1 ha ha2 hb30 hb1 htl0 ht1 ht2 htr1 hT10 hTC1 hTt hNT hA0 hA
        (nnf_nonneg htr0 htr1) le_rfl le_rfl hC0 (le_of_eq (by ring)) flag hflag
    by_cases hT2 : Cl.T2 ≤ tl
    · have hT21 : Cl.T2 < 1 := lt_of_le_of_lt hT2 htl1
      rw [if_pos hT2, if_pos hT21]
      have hpr := hprA true (fun _ => le_trans hTC2 hT2)
      rw [if_pos rfl] at hpr
      have hpg := piece_gain (a1 := Cl.a1) (a2 := Cl.a2) (eb := Cl.eb) (tl := tl) (tr := tr) (T2 := Cl.T2) hA10 ha1 ha2 ha he heb
        hb0 hb1 htl0 ht1 ht2 htr1 hT0 hTC2 hT2 hT21 (gl_nnf_pos (le_trans hT0 hTC2) hT21)
      unfold glQR glK
      rw [gl_tR, ← gl_tiR_sq] at hpr
      linarith [hpr, hpg]
    · rw [if_neg hT2, add_zero]
      have hpr := hprA false (fun h => by cases h)
      rw [if_neg (show ¬ (false = true) by decide), add_zero] at hpr
      unfold glQR
      rw [gl_tR, ← gl_tiR_sq] at hpr
      linarith [hpr, hgain0]

lemma gl_psi_le {a e b z t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hz : 0 ≤ z)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ glPsi a e b z t ∧ glPsi a e b z t ≤ z * nnf a 0 := by
  have hg0 := (gl_g_anti ha he ht0 le_rfl ht1).1
  have hmin0 : 0 ≤ min (ggf a e t) z := le_min hg0 hz
  have hL0 : 0 ≤ 1 - b * t := by nlinarith
  have hL1 : 1 - b * t ≤ 1 := by nlinarith
  have hn0 := nnf_nonneg (a := a) ht0 ht1
  have hn := nnf_anti_t (a := a) le_rfl ht0
  unfold glPsi
  refine ⟨mul_nonneg (mul_nonneg hmin0 hL0) hn0, ?_⟩
  calc min (ggf a e t) z * (1 - b * t) * nnf a t ≤ z * 1 * nnf a 0 :=
        mul_le_mul (mul_le_mul (min_le_right _ _) hL1 hL0 hz) hn hn0 (by linarith)
    _ = z * nnf a 0 := by ring

lemma gl_chi {a e b T t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t ≤ nnf a T * (qf a e T * (1 + cc a) * t + t + e / 2) := by
  have hNT0 : 0 ≤ nnf a T := nnf_nonneg hT0 hT1
  have hNT1 : nnf a T ≤ 1 := gl_nnf_le_one ha.le
  have hnt0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
  have hqT1 := one_le_qf ha he (t := T)
  have hqT2 := qf_le ha he (t := T)
  have hqt1 := one_le_qf ha he (t := t)
  have hz : ggf a e T = nnf a T * qf a e T := rfl
  have hz0 : 0 ≤ ggf a e T := by rw [hz]; exact mul_nonneg hNT0 (by linarith)
  have hL0 : 0 ≤ 1 - b * t := by nlinarith
  have hL1 : 1 - b * t ≤ 1 := by nlinarith
  have hn0t : nnf a 0 - nnf a t ≤ t := by
    have := gl_Rr_lip (a := a) (s := 0) le_rfl ht0
    unfold nnf; linarith
  have hntc : nnf a t ≤ cc a := by
    have : 0 ≤ Rr a t := Real.sqrt_nonneg _
    unfold nnf; linarith
  have k1 : b * t * nnf a t ≤ t * cc a := by
    have h1 : b * nnf a t ≤ cc a := le_trans (mul_le_of_le_one_left hnt0 hb1) hntc
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
  have part1 : ggf a e T * nnf a 0 - ggf a e T * (1 - b * t) * nnf a t ≤ ggf a e T * t * (1 + cc a) := by
    nlinarith [mul_le_mul_of_nonneg_left hn0t hz0, mul_le_mul_of_nonneg_left k1 hz0]
  have htcz : 0 ≤ nnf a T * (t + e / 2) := mul_nonneg hNT0 (by linarith)
  have hzq : ggf a e T * t * (1 + cc a) = nnf a T * (qf a e T * (1 + cc a) * t) := by rw [hz]; ring
  unfold glPsi
  by_cases hgt : ggf a e T ≤ ggf a e t
  · rw [min_eq_right hgt]
    linarith
  · have hlt : ggf a e t < ggf a e T := not_le.1 hgt
    rw [min_eq_left hlt.le]
    have hTt : T < t := by
      by_contra h; push_neg at h
      have := (gl_g_anti ha he ht0 h hT1).2; linarith
    have hntNT : nnf a t ≤ nnf a T := nnf_anti_t hT0 hTt.le
    have hgnt : nnf a t ≤ ggf a e t := by
      show nnf a t ≤ nnf a t * qf a e t
      exact le_mul_of_one_le_right hnt0 hqt1
    have hNTnt : nnf a T - nnf a t ≤ t := by
      have := gl_Rr_lip (a := a) hT0 hTt.le
      unfold nnf; linarith
    have hLn : (1 - b * t) * nnf a t ≤ nnf a T := le_trans (mul_le_of_le_one_left hnt0 hL1) hntNT
    have hzg0 : 0 ≤ ggf a e T - ggf a e t := by linarith
    have k2 : (ggf a e T - ggf a e t) * ((1 - b * t) * nnf a t) ≤ (ggf a e T - ggf a e t) * nnf a T :=
      mul_le_mul_of_nonneg_left hLn hzg0
    have k3 : ggf a e T - ggf a e t ≤ nnf a T * (e / 2) + t := by
      have := mul_le_mul_of_nonneg_left hqT2 hNT0
      rw [hz]; linarith
    have k4 : (ggf a e T - ggf a e t) * nnf a T ≤ (nnf a T * (e / 2) + t) * nnf a T :=
      mul_le_mul_of_nonneg_right k3 hNT0
    have k5 : nnf a T * (e / 2) * nnf a T ≤ nnf a T * (e / 2) :=
      mul_le_of_le_one_right (mul_nonneg hNT0 (by linarith)) hNT1
    linarith [part1, hzq, k2, k4, k5]

lemma gl_dip_scal {a e b T er X : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (her : e / a ≤ er) (hX : qf a e T * (1 + cc a) + 1 + √3 / 2 * er ≤ X)
    (cg : Continuous (fun t => ggf a e t)) (cn : Continuous (fun t => nnf a t)) :
    2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤ nnf a T * (9 / 4 * X) := by
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) ha1
  have hNT0 : 0 ≤ nnf a T := nnf_nonneg hT0 hT1
  have her0 : 0 ≤ er := le_trans (div_nonneg he ha.le) her
  have hq1 := one_le_qf ha he (t := T)
  have hcc := one_le_cc a
  have hX0 : 0 ≤ X := by
    have h1 : 0 ≤ √3 / 2 * er := mul_nonneg (by positivity) her0
    have h2 : 0 ≤ qf a e T * (1 + cc a) := mul_nonneg (by linarith) (by linarith)
    linarith
  have cS2 := S2_cont ha
  have hpt : ∀ t ∈ Icc (a / √3) 1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
      nnf a T * X * (t * S2 a t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (div_nonneg ha.le hs3.le) ht.1
    have hat : a ≤ √3 * t := by
      have := (div_le_iff₀ hs3).1 ht.1; linarith
    have h3t : (√3 * t) ^ 2 = 3 * t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hS : 0 ≤ S2 a t := S2_nonneg ha (by rw [← h3t]; exact pow_le_pow_left₀ ha.le hat 2)
    have hchi := gl_chi (b := b) ha he hb0 hb1 hT0 hT1 ht0 ht.2
    have he2 : e ≤ er * (√3 * t) := by
      have : e ≤ er * a := by rw [div_le_iff₀ ha] at her; linarith
      nlinarith [mul_le_mul_of_nonneg_left hat her0]
    have hin : qf a e T * (1 + cc a) * t + t + e / 2 ≤ X * t := by
      nlinarith [mul_le_mul_of_nonneg_right hX ht0]
    have hbound : nnf a T * (qf a e T * (1 + cc a) * t + t + e / 2) ≤ nnf a T * X * t := by
      nlinarith [mul_le_mul_of_nonneg_left hin hNT0]
    exact (mul_le_mul_of_nonneg_right (le_trans hchi hbound) hS).trans_eq (by ring)
  have i1 : IntervalIntegrable (fun t => (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t) volume (a / √3) 1 := by
    apply Continuous.intervalIntegrable; unfold glPsi; fun_prop
  have i2 : IntervalIntegrable (fun t => nnf a T * X * (t * S2 a t)) volume (a / √3) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint := intervalIntegral.integral_mono_on hs1 i1 i2 hpt
  rw [intervalIntegral.integral_const_mul] at hint
  have hts := tS2_int_le ha ha1
  have hNX : 0 ≤ nnf a T * X := mul_nonneg hNT0 hX0
  nlinarith [mul_le_mul_of_nonneg_left hts hNX]

set_option maxHeartbeats 1000000 in
lemma gl_dip_piece {a e b T a1 a2 T1 qb : ℝ} (ha : 0 < a) (ha1p : 0 < a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha21 : a2 ≤ 1)
    (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT0 : 0 ≤ T) (hT1 : T < 1) (hT10 : 0 ≤ T1) (hTT1 : T1 ≤ T)
    (hqb : qf a e T ≤ qb) (cg : Continuous (fun t => ggf a e t)) (cn : Continuous (fun t => nnf a t)) :
    2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
      nnf a T * (2 / 64 * ∑ i ∈ range 64,
        (qb * WDB234SI.nn a1 0 - min 1 (WDB234SI.nn a2 (((i : ℝ) + 1) / 64) / WDB234SI.nn a1 T1) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) := by
  simp only [gl_nn_eq]
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs0 : 0 ≤ a / √3 := div_nonneg ha.le hs3.le
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) (le_trans haa2 ha21)
  have hNT := gl_nnf_pos (a := a) hT0 hT1
  have hq1 := one_le_qf ha he (t := T)
  have hz : ggf a e T = nnf a T * qf a e T := rfl
  have hz0 : 0 ≤ ggf a e T := by rw [hz]; exact mul_nonneg hNT.le (by linarith)
  have hNz : nnf a T ≤ ggf a e T := by rw [hz]; exact le_mul_of_one_le_right hNT.le hq1
  have hN1 : nnf a T ≤ nnf a1 T1 :=
    le_trans (nnf_anti_t hT10 hTT1) (nnf_anti_a ha1p.le haa1 hT10 (le_trans hTT1 hT1.le))
  have hN1p : 0 < nnf a1 T1 := lt_of_lt_of_le hNT hN1
  have hn0 : nnf a 0 ≤ nnf a1 0 := nnf_anti_a ha1p.le haa1 le_rfl zero_le_one
  have hn00 : 0 ≤ nnf a 0 := nnf_nonneg le_rfl zero_le_one
  have hzn0 : ggf a e T * nnf a 0 ≤ nnf a T * (qb * nnf a1 0) := by
    rw [hz]
    have k : qf a e T * nnf a 0 ≤ qb * nnf a1 0 := mul_le_mul hqb hn0 hn00 (by linarith)
    calc nnf a T * qf a e T * nnf a 0 = nnf a T * (qf a e T * nnf a 0) := by ring
      _ ≤ nnf a T * (qb * nnf a1 0) := mul_le_mul_of_nonneg_left k hNT.le
  have cS2 := S2_cont ha
  set F : ℝ → ℝ := fun t => (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t with hF
  have cF : Continuous F := by simp only [hF]; unfold glPsi; fun_prop
  set G : ℝ → ℝ := fun t => max 0 (F t) with hG
  have cG : Continuous G := by simp only [hG]; fun_prop
  -- pointwise piece bound
  have hpt : ∀ i : ℕ, i < 64 → ∀ t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), G t ≤
      nnf a T * ((qb * nnf a1 0 - min 1 (nnf a2 (((i : ℝ) + 1) / 64) / nnf a1 T1) * (1 - ((i : ℝ) + 1) / 64) *
          nnf a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) := by
    intro i hi t ht
    have hi' : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
    have htl0 : 0 ≤ (i : ℝ) / 64 := by positivity
    have htr1 : ((i : ℝ) + 1) / 64 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hi'
    obtain ⟨ht1, ht2⟩ := ht
    have ht0 : 0 ≤ t := le_trans htl0 ht1
    have ht1' : t ≤ 1 := le_trans ht2 htr1
    have htr0 : 0 ≤ ((i : ℝ) + 1) / 64 := le_trans ht0 ht2
    set tl : ℝ := (i : ℝ) / 64 with htl
    set tr : ℝ := ((i : ℝ) + 1) / 64 with htr
    have hpsi := gl_psi_le (b := b) ha he hb0 hb1 hz0 ht0 ht1'
    have K0 : 0 ≤ ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t := by linarith [hpsi.2]
    -- ψ(t) ≥ n(T) m (1 − tr) B
    have hB : nnf a2 tr ≤ nnf a t := le_trans (nnf_anti_a ha.le haa2 htr0 htr1) (nnf_anti_t ht0 ht2)
    have hB0 : 0 ≤ nnf a2 tr := nnf_nonneg htr0 htr1
    have hm1 : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ nnf a T :=
      mul_le_of_le_one_right hNT.le (min_le_left _ _)
    have hm2 : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ nnf a2 tr :=
      calc nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ nnf a T * (nnf a2 tr / nnf a1 T1) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hNT.le
        _ ≤ nnf a1 T1 * (nnf a2 tr / nnf a1 T1) := mul_le_mul_of_nonneg_right hN1 (div_nonneg hB0 hN1p.le)
        _ = nnf a2 tr := gl_mul_div hN1p.ne'
    have hgn : nnf a t ≤ ggf a e t := by
      have := mul_le_mul_of_nonneg_left (one_le_qf ha he (t := t)) (nnf_nonneg (a := a) ht0 ht1')
      rw [mul_one] at this; exact this
    have hmin : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ min (ggf a e t) (ggf a e T) :=
      le_min (le_trans hm2 (le_trans hB hgn)) (le_trans hm1 hNz)
    have hm0 : 0 ≤ nnf a T * min 1 (nnf a2 tr / nnf a1 T1) :=
      mul_nonneg hNT.le (le_min zero_le_one (div_nonneg hB0 hN1p.le))
    have hLt : 1 - tr ≤ 1 - b * t := by
      have := mul_le_of_le_one_left ht0 hb1
      linarith
    have hpsi2 : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr ≤ glPsi a e b (ggf a e T) t := by
      unfold glPsi
      have hmin0 : 0 ≤ min (ggf a e t) (ggf a e T) := le_trans hm0 hmin
      exact mul_le_mul (mul_le_mul hmin hLt (by linarith) hmin0) hB hB0
        (mul_nonneg hmin0 (gl_L_nonneg hb1 ht0 ht1' hb0))
    have K1 : ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t ≤
        nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) := by
      linarith [hzn0, hpsi2]
    have hX0 : 0 ≤ nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) := le_trans K0 K1
    have hY0 : 0 ≤ 2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) / (a1 ^ 2 + tl ^ 2) ^ 3 :=
      div_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (by positivity)
    have hM0 := mul_nonneg hX0 hY0
    simp only [hG, hF]
    apply max_le (by rw [← mul_assoc]; exact hM0)
    by_cases hs : a ^ 2 ≤ 3 * t ^ 2
    · have hS0 : 0 ≤ S2 a t := S2_nonneg ha hs
      have hSY : S2 a t ≤ 2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) / (a1 ^ 2 + tl ^ 2) ^ 3 := by
        unfold S2
        have ha2' : a ^ 2 ≤ a2 ^ 2 := pow_le_pow_left₀ ha.le haa2 2
        have hnum0 : 0 ≤ 3 * t ^ 2 - a ^ 2 := by linarith
        have hnum1 : 3 * t ^ 2 - a ^ 2 ≤ max 0 (3 * tr ^ 2 - a1 ^ 2) := by
          have : t ^ 2 ≤ tr ^ 2 := pow_le_pow_left₀ ht0 ht2 2
          have : a1 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha1p.le haa1 2
          exact le_trans (by linarith) (le_max_right _ _)
        have hnum : 2 * a ^ 2 * (3 * t ^ 2 - a ^ 2) ≤ 2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) :=
          mul_le_mul (by linarith) hnum1 hnum0 (by positivity)
        have hden : (a1 ^ 2 + tl ^ 2) ^ 3 ≤ (a ^ 2 + t ^ 2) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity)
          have : a1 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha1p.le haa1 2
          have : tl ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ htl0 ht1 2
          linarith
        exact div_le_div₀ (mul_nonneg (by positivity) (le_max_left _ _)) hnum
          (pow_pos (add_pos_of_pos_of_nonneg (pow_pos ha1p 2) (sq_nonneg tl)) 3) hden
      calc (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t
          ≤ nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) * S2 a t :=
            mul_le_mul_of_nonneg_right K1 hS0
        _ ≤ nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) *
              (2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) / (a1 ^ 2 + tl ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hSY hX0
        _ = _ := by ring
    · have hS0 : S2 a t ≤ 0 := S2_nonpos ha (by linarith)
      have : (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos K0 hS0
      rw [← mul_assoc]; linarith
  have hsteps := gl_int_le_steps (cG.intervalIntegrable 0 1) hpt
  have hFG : ∫ t in (a / √3)..1, F t ≤ ∫ t in (a / √3)..1, G t :=
    intervalIntegral.integral_mono_on hs1 (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
      (fun t _ => le_max_right _ _)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (cG.intervalIntegrable (μ := volume) 0 (a / √3))
    (cG.intervalIntegrable (μ := volume) (a / √3) 1)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..(a / √3), G t := intervalIntegral.integral_nonneg hs0 (fun t _ => le_max_left _ _)
  have hsum : 2 * ∑ i ∈ range 64, nnf a T * ((qb * nnf a1 0 - min 1 (nnf a2 (((i : ℝ) + 1) / 64) / nnf a1 T1) *
        (1 - ((i : ℝ) + 1) / 64) * nnf a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) / 64 =
      nnf a T * (2 / 64 * ∑ i ∈ range 64, (qb * nnf a1 0 - min 1 (nnf a2 (((i : ℝ) + 1) / 64) / nnf a1 T1) *
        (1 - ((i : ℝ) + 1) / 64) * nnf a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  linarith

lemma gl_cap {a b ξ a1 a2 Mb : ℝ} (ha : 0 < a) (hb30 : 30 / 31 ≤ b) (hb1 : b ≤ 1) (hξ : 0 < ξ)
    (ha10 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha2 : a2 ≤ 1 / 2)
    (hMb : 1 / Real.sqrt (1 + a1 ^ 2) - 30 / 31 * (a1 - a1 ^ 2) + a2 ^ 2 / 1860 ≤ Mb) :
    ∫ t in (0 : ℝ)..1, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) ≤ min Mb (kplus (a2 * ξ)) := by
  have hK : ∀ t, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) = (1 - b * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) :=
    fun t => by unfold glK; rw [gl_K]
  rw [intervalIntegral.integral_congr (fun t _ => hK t)]
  have cR := cR3_cont ha
  have cK : Continuous (fun t => (1 - b * t) * (a ^ 2 / RR a t ^ 3)) := by fun_prop
  apply le_min
  · have hcos : Continuous fun t : ℝ => Real.cos (ξ * t) := by fun_prop
    have e1 : ∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) =
        (∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3)) -
          ∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3) * Real.cos (ξ * t) := by
      have cKc : Continuous (fun t => (1 - b * t) * (a ^ 2 / RR a t ^ 3) * Real.cos (ξ * t)) := by fun_prop
      rw [← intervalIntegral.integral_sub (cK.intervalIntegrable (μ := volume) 0 1)
        (cKc.intervalIntegrable (μ := volume) 0 1)]
      congr 1; funext t; ring
    have hme := mass_eq (β := b) ha
    rw [gl_RR_one] at hme
    have hTg : -(a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 * ((1 - b) ^ 2 / (2 * b))) ≤
        ∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3) * Real.cos (ξ * t) :=
      WDB234S5F.Tg_bound ha (by linarith) hb1 ξ
    have hml := mass_le ha10 haa1 (le_trans haa2 ha2) hb30
    have hml' : 1 / cc a - b * (a - a ^ 2 / cc a) ≤ 1 / Real.sqrt (1 + a1 ^ 2) - 30 / 31 * (a1 - a1 ^ 2) := by
      have e3 : 1 / cc a1 - 30 / 31 * (a1 - a1 * a1) = 1 / Real.sqrt (1 + a1 ^ 2) - 30 / 31 * (a1 - a1 ^ 2) := by
        rw [gl_cc_sqrt, sq]
      have e4 : 1 / cc a - b * (a - a ^ 2 / cc a) = 1 / cc a - b * (a - a * a / cc a) := by rw [sq]
      rw [e4, ← e3]; exact hml
    have hc1 : 1 ≤ Real.sqrt (1 + a ^ 2) := by rw [← gl_cc_sqrt]; exact one_le_cc a
    have k1 : a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 ≤ a2 ^ 2 :=
      le_trans (div_le_self (sq_nonneg a) (one_le_pow₀ hc1)) (pow_le_pow_left₀ ha.le haa2 2)
    have k2 : (1 - b) ^ 2 / (2 * b) ≤ 1 / 1860 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [mul_le_mul (show 1 - b ≤ 1 / 31 by linarith) (show 1 - b ≤ 1 / 31 by linarith)
        (by linarith : (0 : ℝ) ≤ 1 - b) (by norm_num : (0 : ℝ) ≤ 1 / 31)]
    have k3 : a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 * ((1 - b) ^ 2 / (2 * b)) ≤ a2 ^ 2 * (1 / 1860) :=
      mul_le_mul k1 k2 (div_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    rw [e1, hme]
    linarith
  · have hk := kappa_le (β := b) ha hξ (by linarith) hb1
    exact le_trans hk (kplus_mono (mul_nonneg ha.le hξ.le) (mul_le_mul_of_nonneg_right haa2 hξ.le))

lemma gl_qbar {a e T : ℝ} (Cl : WDB234SI.CellR) (ha : 0 < a) (ha2 : a ≤ Cl.a2) (hT10 : 0 ≤ Cl.T1) (hTC1 : Cl.T1 ≤ T)
    (he : 0 ≤ e) (heb : e ≤ Cl.eb) : qf a e T ≤ WDB234SI.qbar Cl := by
  rw [gl_qf]
  have := q_le ha ha2 hT10 hTC1 he heb
  simpa only [WDB234SI.qbar, sq] using this

set_option maxHeartbeats 1000000 in
theorem gl_cell_core {a e b : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb30 : 30 / 31 ≤ b) (hb1 : b ≤ 1)
    (Cl : WDB234SI.CellR) (hC : WDB234SI.CellOK Cl) (ha1 : Cl.a1 ≤ a) (ha2 : a ≤ Cl.a2)
    (heb : e ≤ Cl.eb) (her : e / a ≤ Cl.er)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hTC1 : Cl.T1 ≤ T) (hTC2 : T ≤ Cl.T2) {ξ : ℝ} (hξ : 3 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub (ggf a e T) (ggf a e t) * Real.cos (ξ * t) := by
  unfold WDB234SI.CellOK at hC
  obtain ⟨hA10, -, hA2, hT10, -, -, -, -, -, -, -, hcoef, hAq, hMb, hKc, hchk⟩ := hC
  have hξ0 : 0 < ξ := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha21 : a ≤ 1 / 2 := le_trans ha2 hA2
  -- continuity
  have ciR : Continuous (fun t => iR a t) := continuous_iff_continuousAt.2 fun t => (WDJ234.hd_iR ha t).continuousAt
  have cRr : Continuous (fun t => Rr a t) := continuous_iff_continuousAt.2 fun t => (WDJ234.hd_Rr ha t).continuousAt
  have cn : Continuous (fun t => nnf a t) := continuous_iff_continuousAt.2 fun t => (WDJ234.hd_nn ha t).continuousAt
  have hg : ∀ t, HasDerivAt (ggf a e) (g1f a e t) t := fun t => WDJ234.hd_g ha e t
  have hg1 : ∀ t, HasDerivAt (g1f a e) (g2f a e t) t := fun t => WDJ234.hd_g1 ha e t
  have cg : Continuous (fun t => ggf a e t) := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have cg1 : Continuous (fun t => g1f a e t) := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have cg2 : Continuous (fun t => g2f a e t) := by unfold g2f nnf n1f n2f qf q1f q2f; fun_prop
  have cq : Continuous (fun t => qf a e t) := by unfold qf; fun_prop
  have cS2 := S2_cont ha
  -- basic facts
  have hNT : 0 < nnf a T := gl_nnf_pos hT0 hT1
  have hq1T := one_le_qf ha he (t := T)
  have hz : ggf a e T = nnf a T * qf a e T := rfl
  have hz0 : 0 < ggf a e T := by rw [hz]; exact mul_pos hNT (by linarith)
  have hzg0 : ggf a e T ≤ ggf a e 0 := (gl_g_anti ha he le_rfl hT0 hT1.le).2
  have hg1z : ggf a e 1 = 0 := by show nnf a 1 * qf a e 1 = 0; rw [gl_nnf_one, zero_mul]
  have hqb := gl_qbar Cl ha ha2 hT10 hTC1 he heb
  -- (S1) the Huber identity
  have hI := WDG234S1.huber_I (ggf a e) (g1f a e) (g2f a e) hg hg1 cg2 b (ggf a e T) T ξ hξ0.ne' hT0 hT1.le rfl
    (fun t ht => (gl_g_anti ha he ht.1 ht.2 hT1.le).2) (fun t ht => (gl_g_anti ha he hT0 ht.1 ht.2).2) hg1z
  have hI' : ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub (ggf a e T) (ggf a e t) * Real.cos (ξ * t) =
      ggf a e T * (∫ t in (0 : ℝ)..T, glG1 a e b t * (1 - Real.cos (ξ * t))) +
        ∫ t in T..1, glG2 a e b t * (1 - Real.cos (ξ * t)) := hI
  have cG1 : Continuous (fun t => glG1 a e b t) := by unfold glG1; fun_prop
  have cG2 : Continuous (fun t => glG2 a e b t) := by unfold glG2; fun_prop
  have cw : Continuous (fun t => 1 - Real.cos (ξ * t)) := by fun_prop
  have hH := gl_ite_int (f1 := fun t => ggf a e T * (glG1 a e b t * (1 - Real.cos (ξ * t))))
    (f2 := fun t => glG2 a e b t * (1 - Real.cos (ξ * t))) (by fun_prop) (by fun_prop) hT0 hT1.le
  rw [intervalIntegral.integral_const_mul] at hH
  have iH := gl_ite_ii (f1 := fun t => ggf a e T * (glG1 a e b t * (1 - Real.cos (ξ * t))))
    (f2 := fun t => glG2 a e b t * (1 - Real.cos (ξ * t))) (by fun_prop) (by fun_prop) hT0 hT1.le
  -- the lower-bound integrand
  have cQL : Continuous (fun t => glQL a e b T t * (1 - Real.cos (ξ * t))) := by unfold glQL; fun_prop
  have cQR : Continuous (fun t => glQR a e b T t * (1 - Real.cos (ξ * t))) := by unfold glQR glK; fun_prop
  have eQ : (fun t => glQ a e b T t * (1 - Real.cos (ξ * t))) =
      (fun t => if t < T then glQL a e b T t * (1 - Real.cos (ξ * t)) else glQR a e b T t * (1 - Real.cos (ξ * t))) := by
    funext t; unfold glQ; split_ifs <;> rfl
  have iQ : IntervalIntegrable (fun t => glQ a e b T t * (1 - Real.cos (ξ * t))) volume 0 1 := by
    rw [eQ]; exact gl_ite_ii cQL cQR hT0 hT1.le
  have iK : IntervalIntegrable (fun t => (1 - b * t) * glK a t * (1 - Real.cos (ξ * t))) volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold glK; fun_prop
  have cP : Continuous (glPsi a e b (ggf a e T)) := by unfold glPsi; fun_prop
  have iP : IntervalIntegrable (fun t => glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t))) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have iA : IntervalIntegrable (fun t => nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t)))) volume 0 1 :=
    iQ.const_mul (nnf a T)
  have iB : IntervalIntegrable (fun t => ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t)))) volume 0 1 :=
    iK.const_mul (ggf a e T * (1 + e / 2))
  have iC : IntervalIntegrable (fun t => e / 2 * (glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)))) volume 0 1 :=
    iP.const_mul (e / 2)
  have iAB : IntervalIntegrable (fun t => nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) -
      ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t)))) volume 0 1 := iA.sub iB
  have iL : IntervalIntegrable (fun t => nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) -
      ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t))) +
      e / 2 * (glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)))) volume 0 1 := iAB.add iC
  have hmono := intervalIntegral.integral_mono_on zero_le_one iL iH
    (fun t ht => gl_pt (ξ := ξ) ha he hb0 hb1 hT0 hT1 ht.1 ht.2)
  rw [intervalIntegral.integral_add iAB iC, intervalIntegral.integral_sub iA iB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  -- (S) steps
  have hS : ∑ i ∈ range 64, Cl.c i * wpc 64 ξ i ≤ ∫ t in (0 : ℝ)..1, glQ a e b T t * (1 - Real.cos (ξ * t)) :=
    steps_le_int iQ (fun i hi t ht => le_trans (hcoef i hi).2
      (gl_pc_le Cl ha he hb30 hb1 hA10 ha1 ha2 heb hT0 hT1 hT10 hTC1 hTC2 i hi t ht))
  have hchk' := hchk ξ hξ
  simp only [gl_wpc_eq, gl_kplus_eq] at hchk'
  -- (C) cap
  have hcap := gl_cap ha hb30 hb1 hξ0 hA10 ha1 ha2 hA2 hMb
  have hK0 : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    have hL : 0 ≤ 1 - b * t := gl_L_nonneg hb1 ht.1 ht.2 hb0
    have hK : 0 ≤ glK a t := by
      unfold glK
      exact mul_nonneg (mul_nonneg (mul_self_nonneg a) (mul_self_nonneg _)) (iR_pos ha t).le
    exact mul_nonneg (mul_nonneg hL hK) (w_nonneg ξ t)
  have hpre : ggf a e T * (1 + e / 2) ≤ nnf a T * Cl.Aq := by
    rw [hz]
    have k : qf a e T * (1 + e / 2) ≤ Cl.Aq :=
      le_trans (mul_le_mul hqb (by linarith) (by linarith) (le_trans zero_le_one (le_trans hq1T hqb))) hAq
    calc nnf a T * qf a e T * (1 + e / 2) = nnf a T * (qf a e T * (1 + e / 2)) := by ring
      _ ≤ nnf a T * Cl.Aq := mul_le_mul_of_nonneg_left k hNT.le
  have hcapB : ggf a e T * (1 + e / 2) * ∫ t in (0 : ℝ)..1, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) ≤
      nnf a T * Cl.Aq * min Cl.Mb (kplus (Cl.a2 * ξ)) :=
    mul_le_mul hpre hcap hK0 (le_trans (mul_nonneg hz0.le (by linarith)) hpre)
  -- (D) dipole
  have hpsi0 : glPsi a e b (ggf a e T) 0 = ggf a e T * nnf a 0 := by
    unfold glPsi; rw [min_eq_right hzg0]; ring
  have hdip := dipole (Λ := 1000) ha (by linarith) hξ0 (by norm_num) cP (by rw [hpsi0]; exact mul_nonneg hz0.le (nnf_nonneg le_rfl zero_le_one))
    (fun t ht => psi_tent (b := b) (Λ := 1000) ha he hz0.le hzg0 (by norm_num) (by linarith) hb1 ht.1 ht.2)
  rw [hpsi0] at hdip
  have hD1 : ggf a e T * nnf a 0 ≤ nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0) := by
    rw [gl_nn_eq, hz]
    have hn0 : nnf a 0 ≤ nnf Cl.a1 0 := nnf_anti_a hA10 ha1 le_rfl zero_le_one
    have k : qf a e T * nnf a 0 ≤ WDB234SI.qbar Cl * nnf Cl.a1 0 :=
      mul_le_mul hqb hn0 (nnf_nonneg le_rfl zero_le_one) (le_trans zero_le_one (le_trans hq1T hqb))
    calc nnf a T * qf a e T * nnf a 0 = nnf a T * (qf a e T * nnf a 0) := by ring
      _ ≤ nnf a T * (WDB234SI.qbar Cl * nnf Cl.a1 0) := mul_le_mul_of_nonneg_left k hNT.le
  have hD2 : 5 / 1000 + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 ≤ 5 / 1000 + 4 * Cl.a2 ^ 2 := by
    have k1 : 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 ≤ 4 * a ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ (by have := sq_nonneg a; linarith))
    have k2 : a ^ 2 ≤ Cl.a2 ^ 2 := pow_le_pow_left₀ ha.le ha2 2
    linarith
  have hD12 : ggf a e T * nnf a 0 * (5 / 1000 + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) ≤
      nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2)) := by
    have := mul_le_mul hD1 hD2 (by positivity) (le_trans (mul_nonneg hz0.le (nnf_nonneg le_rfl zero_le_one)) hD1)
    linarith
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hchi0 : 0 ≤ ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t := by
    have h3 : (1 : ℝ) ≤ √3 := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
    apply intervalIntegral.integral_nonneg (le_trans (div_le_self ha.le h3) (by linarith))
    intro t ht
    have ht0 : 0 ≤ t := le_trans (div_nonneg ha.le hs3.le) ht.1
    have hat : a ≤ √3 * t := by have := (div_le_iff₀ hs3).1 ht.1; linarith
    have h3t : (√3 * t) ^ 2 = 3 * t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hS : 0 ≤ S2 a t := S2_nonneg ha (by rw [← h3t]; exact pow_le_pow_left₀ ha.le hat 2)
    have := (gl_psi_le (b := b) ha he hb0 hb1 hz0.le ht0 ht.2).2
    exact mul_nonneg (by linarith) hS
  have hscal := gl_dip_scal (b := b) (X := WDB234SI.qbar Cl * (1 + Real.sqrt (1 + Cl.a2 ^ 2)) + 1 + √3 / 2 * Cl.er)
    ha (by linarith) he hb0 hb1 hT0 hT1.le her
    (by
      have hcc : cc a ≤ Real.sqrt (1 + Cl.a2 ^ 2) := by
        rw [gl_cc_sqrt]; exact Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ ha.le ha2 2])
      have := mul_le_mul hqb (by linarith : 1 + cc a ≤ 1 + Real.sqrt (1 + Cl.a2 ^ 2)) (by linarith [one_le_cc a])
        (le_trans zero_le_one (le_trans hq1T hqb))
      linarith) cg cn
  have hDsel : 2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
      nnf a T * (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl) := by
    by_cases ha1p : 0 < Cl.a1
    · rw [if_pos ha1p]
      have hpiece : 2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
          nnf a T * WDB234SI.dxPiece Cl :=
        gl_dip_piece ha ha1p ha1 ha2 (by linarith) he hb0 hb1 hT0 hT1 hT10 hTC1 hqb cg cn
      rcases min_cases (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact hscal
      · exact hpiece
    · rw [if_neg ha1p]; exact hscal
  have hXb : 0 ≤ nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2) +
      (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl)) := by
    have h0 : 0 ≤ ggf a e T * nnf a 0 * (5 / 1000 + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) :=
      mul_nonneg (mul_nonneg hz0.le (nnf_nonneg le_rfl zero_le_one)) (by positivity)
    rw [mul_add]; linarith
  have hDip : e / 2 * ∫ t in (0 : ℝ)..1, glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)) ≥ -(nnf a T * Cl.Kc) := by
    have k1 : -(nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2) +
        (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl))) ≤
        ∫ t in (0 : ℝ)..1, glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)) := by
      rw [mul_add]; linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ e / 2 by linarith)
    have k3 : e / 2 * (nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2) +
        (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl))) ≤ nnf a T * Cl.Kc := by
      have := mul_le_mul_of_nonneg_right (show e / 2 ≤ Cl.eb / 2 by linarith) hXb
      linarith [mul_le_mul_of_nonneg_left hKc hNT.le]
    linarith
  -- (S7) assembly
  have hSum := mul_le_mul_of_nonneg_left hS hNT.le
  have hChk := mul_le_mul_of_nonneg_left hchk' hNT.le
  have hfin : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub (ggf a e T) (ggf a e t) * Real.cos (ξ * t) := by
    rw [hI', ← hH]
    linarith
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg (pow_pos hξ0 2) hneg
  linarith

theorem gl_hub_of_cell {m : ℕ} (hm : 30 ≤ m) {a : ℝ} (ha : 0 < a) (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3)
    (Cl : WDB234SI.CellR) (hC : WDB234SI.CellOK Cl) (ha1 : Cl.a1 ≤ a) (ha2 : a ≤ Cl.a2)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hTC1 : Cl.T1 ≤ T) (hTC2 : T ≤ Cl.T2) {ξ : ℝ} (hξ : 3 ≤ ξ) :
    WDG234HQ.HubCos m a (ggf a (1 / (m : ℝ)) T) ξ := by
  obtain ⟨he0, -, hb30, hb1⟩ := gl_m_facts hm
  have hC' := hC
  unfold WDB234SI.CellOK at hC'
  obtain ⟨-, -, -, -, -, -, -, heb0, heb, her0, her, -⟩ := hC'
  have heb' : 1 / (m : ℝ) ≤ Cl.eb := eps_le hm ha ha2 hout heb0 heb
  have her' : 1 / (m : ℝ) / a ≤ Cl.er := gl_er hm ha ha1 ha2 hout her0 her
  have hcore := gl_cell_core ha he0.le hb30 hb1 Cl hC ha1 ha2 heb' her' hT0 hT1 hTC1 hTC2 hξ
  have hm0 : 0 < m := by omega
  unfold WDG234HQ.HubCos
  simp only [WDG234HQ.gprof_eq m hm0 ha]
  unfold WDG234S1.hub at hcore
  exact hcore

theorem gl_lemmaC_of_cover0 {hi : ℝ} (hcov : WDB234SI.CellsCover0 0 hi) {m : ℕ} (hm : 30 ≤ m) {a : ℝ} (ha : 0 < a)
    (hah : a ≤ hi) (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) {ξ : ℝ} (hξ : 3 ≤ ξ) : WDG234LC.LemmaCcos m a ξ := by
  obtain ⟨Cl, ha1, ha2, hT1, hT2, hC⟩ := hcov a ha ha.le hah
  have hm0 : 0 < m := by omega
  have h := gl_hub_of_cell hm ha hout Cl hC ha1 ha2 le_rfl one_pos hT1.le hT2.symm.le hξ
  apply WDG234HQ.lemmaC_of_hub m hm0 a ξ ha
  rw [WDG234HQ.gprof_eq m hm0 ha]
  exact h

theorem gl_hub_range {lo hi : ℝ} (hcov : WDB234SI.CellsCover lo hi) {m : ℕ} (hm : 30 ≤ m) {a : ℝ} (ha : 0 < a)
    (hlo : lo ≤ a) (hhi : a ≤ hi) (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) {z : ℝ} (hz : 0 < z)
    (hzg : z ≤ WDG234LC.gprof m a 0) {ξ : ℝ} (hξ : 3 ≤ ξ) : WDG234HQ.HubCos m a z ξ := by
  have hm0 : 0 < m := by omega
  obtain ⟨he0, -, -, -⟩ := gl_m_facts hm
  have hg : ∀ t, HasDerivAt (ggf a (1 / (m : ℝ))) (g1f a (1 / (m : ℝ)) t) t := fun t => WDJ234.hd_g ha _ t
  have cg : Continuous (ggf a (1 / (m : ℝ))) := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hg1z : ggf a (1 / (m : ℝ)) 1 = 0 := by show nnf a 1 * qf a _ 1 = 0; rw [gl_nnf_one, zero_mul]
  have hzg' : z ≤ ggf a (1 / (m : ℝ)) 0 := by
    have := WDG234HQ.gprof_eq m hm0 ha 0
    rw [this] at hzg; exact hzg
  have hzI : z ∈ Icc (ggf a (1 / (m : ℝ)) 1) (ggf a (1 / (m : ℝ)) 0) := ⟨by rw [hg1z]; exact hz.le, hzg'⟩
  obtain ⟨T, ⟨hT0, hT1⟩, hgT⟩ := intermediate_value_Icc' zero_le_one cg.continuousOn hzI
  have hT1' : T < 1 := lt_of_le_of_ne hT1 (fun h => by rw [h, hg1z] at hgT; linarith)
  obtain ⟨Cl, ha1, ha2, hTC1, hTC2, hC⟩ := hcov a ha hlo hhi T hT0 hT1'
  have h := gl_hub_of_cell hm ha hout Cl hC ha1 ha2 hT0 hT1' hTC1 hTC2 hξ
  rw [hgT] at h
  exact h

end WDB234SA

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH3c_cover hm (lt_of_lt_of_le (by norm_num) h1) (h1) h2 hout hz hzg (by linarith)

import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # mo-234062.R2.H3.R1.H2.R1.H1.R1.H1 (Huber lemma, 0 < ≤ 1 / 10, outer regime) ⇐ 2 a-ranges
Each hypothesis is the parent `H1` verbatim except the a-range (cuts 1 / 25); every range is one small-a quadrature leaf
(data wDB run 16/17, kernel layer wDG run 15). wDG run 15, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 / 25 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 25 ≤ a → a ≤ 1 / 10 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hm a hlo hhi hout
  rcases le_total a (1 / 25) with ha1 | ha1
  · exact h1 m hm a hlo ha1 hout
  exact h2 m hm a ha1 hhi hout

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H1_R1



/-!
# mo-234062.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1 — the Huber lemma for `a ∈ [0, 1 / 25]` (outer regime)

Small-a route (wDB/wDG, 9 Dec 2026): Huber identity + Pólya part + cap bound + ε-dipole lemma, reduced to one finite check per cell
`[a1, a2] × [T1, T2]` (`WDB234SI.CellOK`), verified by the kernel (`WDG234SK.SH1a_cover`); IVT for the level `t_z` of `z`.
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

def SH1a_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH1a_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH1a_base_sin : (SH1a_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH1a_z0s).lo) (vz (SH1a_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH1a_z0s, vz, D]; norm_num) (by simp only [SH1a_z0s, vz, D]; norm_num)
  exact h
lemma SH1a_base_cos : (SH1a_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH1a_z0c).lo) (vz (SH1a_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH1a_z0c, vz, D]; norm_num) (by simp only [SH1a_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH1a_a0 : ACell := ⟨0, 184468364326862848, [0, 15537142364083922499, 17569116322085346948, 18040779627521898043, 18215062348525972125, 18297458784713579419, 18342688656760060148, 18370123476524698738, 18387995746449986827, 18400279100451085658, 18409080428008166866, 18415600550363931881, 18420564279217110162, 18424430005962672313, 18427499074107110598, 18429976159742342594, 18432004216325291774, 18433685527465514529, 18435094836944006044, 18436287788066714972, 18437306493683825224, 18438183299732254318, 18438943381996599082, 18439606571827662142, 18440188661742185469, 18440702353576832936, 18441157956799857587, 18441563909472611444, 18441927171523496595, 18442253524884116474, 18442547804866429239, 18442814080209647539, 18443055794409120392, 18443275877557586915, 18443476835525608588, 18443660821580182912, 18443829694285261809, 18443985064606795285, 18444128334462684354, 18444260728448248526, 18444383320083725929, 18444497053638662659, 18444602762364924317, 18444701183798168985, 18444792972654309969, 18444878711743452128, 18444958921242092534, 18445034066599864228, 18445104565305878295, 18445170792698834597, 18445233086972275344, 18445291753499922287, 18445347068584635721, 18445399282717128218, 18445448623416351921, 18445495297711823405, 18445539494318556586, 18445581385547348015, 18445621128986586649, 18445658868986291967, 18445694737970519223, 18445728857600447514, 18445761339807254509, 18445792287711175404], [18105459840792470323, 17842409776818945384, 17563517470119020533, 17280080608713389640, 16994756447765116256, 16708473605031410105, 16421638432198354264, 16134456384883903879, 15847042374650157800, 15559465650762806698, 15271770413977227765, 14983986195412621995, 14696133472683637261, 14408226890699146188, 14120277199415433592, 13832292467495239110, 13544278868932699997, 13256241208178265078, 12968183279831672035, 12680108120657592933, 12392018189734986591, 12103915499559964472, 11815801713001716401, 11527678216054228724, 11239546173150526224, 10951406569727500470, 10663260245342420007, 10375107919700356587, 10086950213301774847, 9798787663964277499, 9510620740149246928, 9222449851791680276, 8934275359162395287, 8646097580167385263, 8357916796396659828, 8069733258165555964, 7781547188739006480, 7493358787889179313, 7205168234906067943, 6916975691156712580, 6628781302270073926, 6340585200009919039, 6052387503886483462, 5764188322548448754, 5475987754989393564, 5187785891596938655, 4899582815068005045, 4611378601209702908, 4323173319642183697, 4034967034417175776, 3746759804563772498, 3458551684571262483, 3170342724817314667, 2882132971948599636, 2593922469219899060, 2305711256796890750, 2017499372027069046, 1729286849682645253, 1441073722178751712, 1152860019769830038, 864645770726706402, 576431001496533854, 288215736847504939, 0], [0, 12677519383965564131, 15948872089431745713, 16541015056723711189, 16581111488310534413, 16447877099907799696, 16244305491851365051, 16007093490051291137, 15751857789004036490, 15486129421715626327, 15213893205462248420, 14937414055228578156, 14658054743847312652, 14376674164362521322, 14093834897857081211, 13809917615736440757, 13525187162972276998, 13239832287030977429, 12953990360211976252, 12667763232731052625, 12381227670432816174, 12094442389734544456, 11807452899210586617, 11520294894763700328, 11232996681177932027, 10945580926018815933, 10658065947898700863, 10370466674952316648, 10082795366410165501, 9795062161766261504, 9507275502961159562, 9219442461988340260, 8931568997329249382, 8643660156312025857, 8355720236011868052, 8067752912098319759, 7779761342704836559, 7491748252689390522, 7203716002393108281, 6915666644062831944, 6627601968395715965, 6339523543127496471, 6051432745176413736, 5763330787539753055, 5475218741896113663, 5187097557676548477, 4898968078218838543, 4610831054501818399, 4322687156863667789, 4034536985033994839, 3746381076750216075, 3458219915181018138, 3170053935341121115, 2881883529650260995, 2593709052763794424, 2305530825781448486, 2017349139923583931, 1729164259750194527, 1440976425986158720, 1152785858006538282, 864592756027618838, 576397303042616786, 288199666535300515, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [18446744073709551617, 18158513697557839873, 17870283321406128129, 17582052945254416385, 17293822569102704641, 17005592192950992897, 16717361816799281153, 16429131440647569409, 16140901064495857665, 15852670688344145921, 15564440312192434177, 15276209936040722433, 14987979559889010689, 14699749183737298945, 14411518807585587201, 14123288431433875457, 13835058055282163713, 13546827679130451969, 13258597302978740225, 12970366926827028481, 12682136550675316737, 12393906174523604993, 12105675798371893249, 11817445422220181505, 11529215046068469761, 11240984669916758017, 10952754293765046273, 10664523917613334529, 10376293541461622785, 10088063165309911041, 9799832789158199297, 9511602413006487553, 9223372036854775809, 8935141660703064065, 8646911284551352321, 8358680908399640577, 8070450532247928833, 7782220156096217089, 7493989779944505345, 7205759403792793601, 6917529027641081857, 6629298651489370113, 6341068275337658369, 6052837899185946625, 5764607523034234881, 5476377146882523137, 5188146770730811393, 4899916394579099649, 4611686018427387905, 4323455642275676161, 4035225266123964417, 3746994889972252673, 3458764513820540929, 3170534137668829185, 2882303761517117441, 2594073385365405697, 2305843009213693953, 2017612633061982209, 1729382256910270465, 1441151880758558721, 1152921504606846977, 864691128455135233, 576460752303423489, 288230376151711745], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 84861333626462066, 8486090874569906178, 18447666397091418882, 18446744073709551616, 18446744073709551616, 18446745065479916786⟩
set_option maxRecDepth 100000 in
def SH1a_t0 : List TCell := [⟨0, 1844674407370955161, 7, 18446744073709551617, 16593791469636275578, 32⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16602069666338596456, 14753708728915595463, 27⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14757395258967641294, 12910569540405427161, 24⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12912720851596686133, 11066663261691218932, 20⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11068046444225730971, 9222449851791680276, 17⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9223372036854775809, 7378082815538982043, 15⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7378697629483820648, 5533627974944097604, 12⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5534023222112865486, 3689118250107649772, 10⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3689348814741910325, 1844571933004382806, 7⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844674407370955163, 1229718087812776619, 5⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229783964458156033, 819813446286582385, 4⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819856342809313281, 546542367611769280, 4⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546570528702332929, 364361767552546469, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364380352468221953, 242908294182304965, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242920601482690561, 161938899120377616, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161947067655127041, 107960015079736752, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107965444777836545, 71973716961035111, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71977329689100289, 47982481114512055, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47984886459400193, 31988688621238377, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31990290810142721, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a1 : ACell := ⟨184468364326862848, 212138673951473664, [0, 14856603954139644213, 17311727796429938738, 17915463953993390008, 18142186257727619441, 18250081680766235868, 18309504392401631885, 18345616152756373490, 18369168738130508225, 18385368827993996770, 18396982986596136817, 18405590331613277982, 18412145018279702843, 18417250954184555717, 18421305381877540713, 18424578239438428490, 18427258131999789645, 18429480047794595409, 18431342653960665397, 18432919418774583575, 18434265955291323763, 18435424984928948634, 18436429763193031980, 18437306488796092650, 18438076026811811270, 18438755160289739791, 18439357512208557895, 18439894233375266068, 18440374521783315295, 18440806019015425425, 18441195115862697141, 18441547190163541970, 18441866793511160125, 18442157799015634751, 18442423519134493290, 18442666800304951294, 18442890099453933812, 18443095546245870078, 18443284994027435033, 18443460061755240323, 18443622168685241964, 18443772563217426681, 18443912346994632779, 18444042495127306020, 18444163873239889168, 18444277251897094945, 18444383318860385194, 18444482689539746343, 18444575915938172219, 18444663494332243746, 18444745871888859658, 18444823452383243124, 18444896601155066645, 18444965649416536658, 18445030898007494887, 18445092620677190750, 18445151066959700315, 18445206464699491718, 18445259022274950662, 18445308930560452186, 18445356364661531155, 18445401485452650638, 18445444440942822011, 18445485367490753470], [18090081780180777939, 17833708339905989415, 17557630436361082506, 17275687925643247730, 16991282142231519142, 16705618920838879112, 16419229366118143760, 16132382959706136945, 15845230745669513276, 15557863875130597124, 15270340584636473795, 14982699809858885263, 14694968563740487833, 14407166172690227459, 14119306827470661011, 13831401181963598958, 13543457389957738277, 13255481797574675443, 12967479417726175375, 12679454262636373273, 12391409581598698251, 12103348034038601478, 11815271817523404707, 11527182763830394959, 11239082411998625035, 10950972064549519985, 10662852831232411297, 10374725663408798758, 10086591381331620615, 9798450695975087532, 9510304226644023702, 9222152515284844233, 8933996038197038449, 8645835215679786856, 8357670420026277103, 8069501982186700752, 7781330197351580902, 7493155329654152007, 7204977616149786513, 6916797270198890857, 6628614484355045511, 6340429432840792950, 6052242273678157673, 5764053150528793759, 5475862194288902749, 5187669524476218648, 4899475250440012337, 4611279472419911933, 4323082282475126300, 4034883765302206795, 3746683998956639059, 3458483055491205253, 3170281001522104747, 2882077898732194203, 2593873804319346954, 2305668771396789250, 2017462849351308833, 1729256084164418481, 1441048518700868240, 1152840192968314426, 864631144351454279, 576421407823508293, 288211016137566432, 0], [0, 11591271685287812558, 15484991385971108345, 16312017282917663550, 16448699168806813569, 16362811305428558697, 16185582615625067029, 15964412301949408775, 15719618436617127843, 15461041883172298573, 15193904297391531674, 14921179326145427367, 14644658652054486355, 14365472647658335865, 14084362293324469936, 13801829279929531095, 13518222818386120564, 13233791878668972700, 12948717721677021433, 12663134773117361093, 12377144373994662612, 12090824052328520041, 11804233906446544263, 11517421082668172783, 11230422969792359132, 10943269513357558856, 10655984915840616023, 10368588901835375738, 10081097670670354054, 9793524621516882523, 9505880910897770093, 9218175885351192806, 8930417420133064437, 8642612186518390136, 8354765864356062986, 8066883312292780711, 7778968705007198088, 7491025644543084252, 7203057251164788394, 6915066237915959486, 6627054972128027758, 6339025526416606104, 6050979721163022553, 5762919160062185313, 5474845259995921420, 5186759276240022792, 4898662323816582163, 4610555395648189610, 4322439378047702983, 4034315063979424382, 3746183164449143336, 3458044318317457408, 3169899100779825610, 2881748030715448741, 2593591577073356361, 2305430164436487863, 2017264177881885925, 1729093967236426744, 1440919850812040454, 1152742118691527272, 864561035625369854, 576376843590994182, 288189764058428486, 0], [3085624840304941434735118, 338747949542559155730788, 25386093347904148265890, 4676006781003653345059, 1381842261629450249382, 536845947123769442566, 248615107919883060254, 130019796305020652242, 74317584012291479470, 45453866005014602388, 29319759329545618445, 19741607439263319545, 13770147385537821372, 9893056167612144265, 7288226515047059101, 5486332849668692373, 4208049849747939066, 3281060696243040357, 2595690632600775433, 2080193719538302850, 1686482255533384619, 1381620028155068513, 1142605879842846976, 953092830929733314, 801276915823550268, 678510316847238891, 578372997521224401, 496040474772706626, 427846417079793379, 370975602225359072, 323245470464362644, 282948763887742948, 248738851812988880, 219545258049915928, 194510806562624464, 172944410345797719, 154285295513528347, 138075664724726337, 123939645132407812, 111566956006233390, 100700149258919153, 91124575256692561, 82660442305820597, 75156495539338282, 68484956462970094, 62537449922952980, 57221709006493825, 52458896249034992, 48181415701213375, 44331117930445400, 40857821097109663, 37718087462704902, 34874207242723799, 32293351489444024, 29946863335406270, 27809662939489870, 25859746226044300, 24077761275803750, 22446649230794087, 20951338979469410, 19578486820364703, 18316253861377883, 17154115174256981, 16082695750047209], [18263198032764556035, 18105459840792470327, 17842409776818945388, 17563517470119020537, 17280080608713389644, 16994756447765116260, 16708473605031410109, 16421638432198354268, 16134456384883903883, 15847042374650157804, 15559465650762806702, 15271770413977227769, 14983986195412621999, 14696133472683637265, 14408226890699146192, 14120277199415433596, 13832292467495239114, 13544278868932700001, 13256241208178265082, 12968183279831672039, 12680108120657592937, 12392018189734986595, 12103915499559964476, 11815801713001716405, 11527678216054228728, 11239546173150526228, 10951406569727500474, 10663260245342420011, 10375107919700356591, 10086950213301774851, 9798787663964277503, 9510620740149246932, 9222449851791680280, 8934275359162395291, 8646097580167385267, 8357916796396659832, 8069733258165555968, 7781547188739006484, 7493358787889179317, 7205168234906067947, 6916975691156712584, 6628781302270073930, 6340585200009919043, 6052387503886483466, 5764188322548448758, 5475987754989393568, 5187785891596938659, 4899582815068005049, 4611378601209702912, 4323173319642183701, 4034967034417175780, 3746759804563772502, 3458551684571262487, 3170342724817314671, 2882132971948599640, 2593922469219899064, 2305711256796890754, 2017499372027069050, 1729286849682645257, 1441073722178751716, 1152860019769830042, 864645770726706406, 576431001496533858, 288215736847504943], [252617518211909060584, 49961570679304259544, 16406851230947541740, 7187762454088327498, 3746185257306588522, 2189176820840327236, 1386780138921893112, 932617102908121899, 656741313814102945, 479672306958296443, 360890977335141453, 278275036358331097, 219052990457069327, 175501941542902868, 142765645735695965, 117686605513888739, 98151583259794377, 82710039789962161, 70343892512198092, 60324313100002396, 52120239494806873, 45338510996195443, 39683844865383103, 34931553864971354, 30908618379346666, 27480342174441331, 24540805333598540, 22005940967266322, 19808451684736673, 17894033674612278, 16218541895683587, 14745840538670673, 13446157911484706, 12294816407131579, 11271244034009506, 10358199192900683, 9541158314972071, 8807828862027625, 8147759542625844, 7552026447149821, 7012978864738811, 6524032313359542, 6079499142595234, 5674449207082497, 5304594736531336, 4966194775956370, 4655975532020098, 4371063708009717, 4108930492601446, 3867344324729688, 3644330917479433, 3438139309787652, 3247212942455309, 3070164937205099, 2905756904003560, 2752880720116072, 2610542820213029, 2477850614845644, 2354000718325767, 2238268719282632, 2130000270149446, 2028603307315823, 1933541243072385, 1844326994895128], 102244617943778738, 8890789524566061058, 18447963837180632145, 18447666397091418881, 18447666397091418882, 18269090522785924836⟩
set_option maxRecDepth 100000 in
def SH1a_t1 : List TCell := [⟨0, 1844674407370955161, 7, 18263198032764556035, 16591131457509469072, 30⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16593791469636275582, 14752521036402432005, 27⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14753708728915595467, 12909876095019954588, 23⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12910569540405427165, 11066217328099190934, 20⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11066663261691218936, 9222152515284844233, 17⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9222449851791680280, 7377884573303442700, 14⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7378082815538982047, 5533500526293658364, 12⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5533627974944097608, 3689043902226499252, 10⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3689118250107649776, 1844538888606134941, 7⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844571933004382810, 1229696844810589415, 5⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229718087812776623, 819799613565422053, 4⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819813446286582389, 546533286569259614, 4⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546542367611769284, 364355774510990302, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364361767552546473, 242904325468414132, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242908294182304969, 161936265025909551, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161938899120377620, 107958264173068715, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107960015079736756, 71972551969762519, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71973716961035115, 47981705466271637, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47982481114512059, 31988171965552914, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31988688621238381, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a2 : ACell := ⟨212138673951473664, 243959639970938880, [0, 14080247315544938316, 16988081465632329610, 17753674436971250816, 18047137090456797860, 18187986712309261563, 18265893362845008333, 18313355216030559178, 18344358503869462755, 18365705467078409025, 18381020623276783927, 18392376800213793859, 18401028210560951595, 18407769496092872479, 18413123774794406679, 18417446740378550901, 18420987037546251428, 18423922696900440804, 18426383889194769743, 18428467566911763002, 18430247136664108749, 18431778999660250162, 18433107067421310221, 18434265938436979730, 18435283170929932928, 18436180934070896059, 18436977224533094848, 18437686774367535301, 18438321736550988169, 18438892208308439473, 18439406634635967459, 18439872122365973067, 18440294686738702638, 18440679446559279589, 18441030779835580012, 18441352448783798341, 18441647700902220165, 18441919351209021508, 18442169849551082099, 18442401336002297343, 18442615686700311384, 18442814551962062652, 18442999388129438869, 18443171484296536160, 18443331984837474808, 18443481908472209836, 18443622164465236946, 18443753566439521605, 18443876844198585263, 18443992653878324534, 18444101586692893543, 18444204176492836180, 18444300906316290622, 18444392214083700267, 18444478497561646871, 18444560118701070475, 18444637407438387888, 18444710665034179448, 18444780167012635679, 18444846165755404747, 18444908892795508178, 18444968560850314255, 18445025365626948117, 18445079487428790008], [18070742238986942465, 17822399286050810832, 17549910172645408844, 17269907238642296971, 16986702294974492804, 16701852315714548540, 16416048891754984277, 16129644559725539354, 15842837471413813698, 15555747426212572566, 15268451061409729633, 14980999661967325961, 14693428832862481971, 14405764060987623917, 14118024068205220975, 13830222914758519501, 13542371364288727751, 13254477795994754781, 12966548829947874750, 12678589765512665537, 12390604894925047234, 12102597731608171025, 11814571179091467085, 11526527657805852689, 11238469201517981343, 10950397531557412114, 10662314114580967521, 10374220207981312893, 10086116895916362270, 9798005118144011657, 9509885693284054176, 9221759337724403816, 8933626681094194522, 8645488279009592450, 8357344623637066255, 8069196152497976369, 7781043255846820346, 7492886282885593469, 7204725547022949948, 6916561330345159931, 6628393887433307921, 6340223448635595494, 6052050222883377186, 5763874400123458926, 5475696153426305566, 5187515640819439442, 4899333006886930216, 4611148384169064729, 4322961894390724203, 4034773649542434938, 3746583752834301818, 3458392299539926792, 3170199377744834690, 2882005069011778510, 2593809448973497810, 2305612587861994138, 2017414550982115964, 1729215399136171360, 1441015189005376125, 1152813973493171094, 864611802034782516, 576408720876835250, 288204773330344974, 0], [0, 10411482159664264263, 14911413325263976560, 16018729109178303545, 16276797103528134171, 16251653476817749439, 16108570233612680807, 15908314534389090369, 15677183850644174629, 15427988048330692153, 15167549388708121178, 14899762930796473523, 14626979809500340299, 14350685362961511050, 14071854262402561079, 13791146953059636113, 13509023443575250719, 13225811866608337284, 12941751218049800293, 12657018802968749538, 12371748327690601272, 12086042105911809275, 11799979466273254607, 11513622652429728245, 11227021033783156879, 10940214156895114136, 10653233987838636182, 10366106581200355290, 10078853337015232557, 9791491957686836791, 9504037183846667618, 9216501365512564433, 8928894909266747387, 8641226631206565809, 8353504037636279621, 8065733549879804380, 7777920685540034276, 7490070205559718582, 7202186234241900463, 6914272357748843399, 6626331705365362401, 6338367016877676505, 6050380698704932772, 5762374870871423827, 5474351406482361746, 5186311965034811876, 4898258020635739655, 4610190885994435663, 4322111732894342971, 4034021609720043338, 3745921456511650215, 3457812117935578669, 3169694354493355440, 2881568852235495423, 2593436231202932856, 2305297052782043474, 2017151826129344322, 1729001013797259329, 1440845036671897473, 1152684278316814321, 864519088802582464, 576349788090172259, 288176669026229689, 0], [1674249233404540483304369, 338520678406999260597665, 30575405454760530948225, 5914265164534094624940, 1780896531821659669041, 698162647295869944433, 324947960965714528683, 170461996602868114245, 97629699799217991200, 59794766910807325174, 38608727601276838407, 26015311180921076054, 18156424908588919000, 13050091775099964315, 9617387242794394704, 7241697248520181645, 5555714098219830739, 4332683163267769558, 3428197104295195541, 2747742913909943030, 2227947264993463669, 1825389373891716592, 1509737062636357041, 1259427605922815145, 1058887307836968873, 896704326526602362, 764405179015590917, 655621296422078024, 565512270124150881, 490360900484021720, 427285035977249945, 374029956995118627, 328817054322765246, 290232345358565449, 257143510754720122, 228637571714808824, 203973657699985103, 182546912441726387, 163860695267591349, 147505012853926025, 133139668013142743, 120481006787086030, 109291430135290251, 99371044123212391, 90550974992344124, 82687988348663572, 75660135853368535, 69363215985099667, 63707883206786251, 58617276208189138, 54025063709792315, 49873827728801294, 46113720788407147, 42701346457573399, 39598822706352462, 36772995501255907, 34194776337392168, 31838582381687341, 29681861869052977, 27704690569174620, 25889427694002887, 24220421675452975, 22683757910762963, 21267041928777127], [18235825163229158482, 18090081780180777943, 17833708339905989419, 17557630436361082510, 17275687925643247734, 16991282142231519146, 16705618920838879116, 16419229366118143764, 16132382959706136949, 15845230745669513280, 15557863875130597128, 15270340584636473799, 14982699809858885267, 14694968563740487837, 14407166172690227463, 14119306827470661015, 13831401181963598962, 13543457389957738281, 13255481797574675447, 12967479417726175379, 12679454262636373277, 12391409581598698255, 12103348034038601482, 11815271817523404711, 11527182763830394963, 11239082411998625039, 10950972064549519989, 10662852831232411301, 10374725663408798762, 10086591381331620619, 9798450695975087536, 9510304226644023706, 9222152515284844237, 8933996038197038453, 8645835215679786860, 8357670420026277107, 8069501982186700756, 7781330197351580906, 7493155329654152011, 7204977616149786517, 6916797270198890861, 6628614484355045515, 6340429432840792954, 6052242273678157677, 5764053150528793763, 5475862194288902753, 5187669524476218652, 4899475250440012341, 4611279472419911937, 4323082282475126304, 4034883765302206799, 3746683998956639063, 3458483055491205257, 3170281001522104751, 2882077898732194207, 2593873804319346958, 2305668771396789254, 2017462849351308837, 1729256084164418485, 1441048518700868244, 1152840192968314430, 864631144351454283, 576421407823508297, 288211016137566436], [284401302467090127516, 62437247534030377369, 21115517144847028783, 9357195637473480122, 4903933850621323447, 2874549119217536115, 1824359277125972724, 1228395900156695644, 865757074181965038, 632717138725137386, 476251375535191935, 367352725952353129, 289250539012548652, 231792319912391601, 188588506995445930, 155481769461667834, 129688144209849348, 109295822049210515, 92962457649309981, 79726779438061381, 68888164122760250, 59927798819972514, 52455951478743233, 46176014424885595, 40859551063568099, 36328699003398900, 32443577521279955, 29093153886973962, 26188535597765860, 23657987201704391, 21443188580974142, 19496397363917099, 17778276964905723, 16256219646474379, 14903041226410503, 13695957290211365, 12615774418063449, 11646246935375035, 10773562034919205, 9985925156677107, 9273224188832044, 8626756026975338, 8039002761848929, 7503447588775296, 7014422681235571, 6566982918410177, 6156800627101335, 5780077484380665, 5433470496731303, 5114029575222917, 4819144702526306, 4546501065157715, 4294040825133412, 4059930445939281, 3842532681228785, 3640382490880403, 3452166275676279, 3276703924916514, 3112933255467174, 2959896489761771, 2816728477066348, 2682646409204316, 2556940820773571, 2438967696159603], 123188821841812034, 9314789403396420138, 18448357195882597438, 18447963837180632144, 18447963837180632145, 18242591545161150144⟩
set_option maxRecDepth 100000 in
def SH1a_t2 : List TCell := [⟨0, 1844674407370955161, 7, 18235825163229158482, 16587620789202668267, 30⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16591131457509469076, 14750951215634784744, 27⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14752521036402432009, 12908959274734558822, 24⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12909876095019954592, 11065627686190067446, 20⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11066217328099190938, 9221759337724403816, 17⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9222152515284844237, 7377622423634072605, 15⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7377884573303442704, 5533331988892306888, 12⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5533500526293658368, 3688945583784526854, 10⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3689043902226499256, 1844495189954732416, 7⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844538888606134945, 1229668752522906473, 5⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229696844810589419, 819781320795690598, 4⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819799613565422057, 546521277538606294, 4⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546533286569259618, 364347849136524227, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364355774510990306, 242899077122378713, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242904325468414136, 161932781619660429, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161936265025909555, 107955948720709200, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107958264173068719, 71971011349614335, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71972551969762523, 47980679725201079, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47981705466271641, 31987488724162993, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31988171965552918, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a3 : ACell := ⟨243959639970938880, 280553585966579712, [0, 13218664307088531415, 16586677801376960034, 17546289570951195682, 17923699294436418414, 18106831524354618825, 18208693725222331449, 18270950518652697048, 18311700966855010469, 18339797409982009843, 18359974155954883435, 18374945603407863638, 18386357170684655179, 18395252779746480521, 18402320367532570102, 18408028077498213311, 18412703373959784728, 18416580846054015465, 18419832092620624360, 18422584968143061057, 18424936305634519639, 18426960524820308992, 18428715578376946373, 18430247136664108749, 18431591582804730594, 18432778189359235741, 18433830722456693116, 18434768639193049686, 18435607991992919836, 18436362119096250549, 18437042177067173532, 18437657555312263332, 18438216201561265159, 18438724879510720044, 18439189374317579075, 18439614657664524186, 18440005021236390613, 18440364185331146921, 18440695387761033539, 18441001457027499127, 18441284872870272832, 18441547816619955450, 18441792213270078543, 18442019766788928042, 18442231989884508037, 18442430229196425309, 18442615686700311384, 18442789437961779210, 18442952447758883725, 18443105583497833510, 18443249626771107818, 18443385283346196891, 18443513191823837625, 18443633931164481737, 18443748027248953264, 18443855958612370785, 18443958161468280368, 18444055034121659902, 18444146940854292338, 18444234215353387847, 18444317163743800757, 18444396067275364129, 18444471184709452053, 18444542754442633341], [18046649770190985260, 17807771077703866196, 17539811359274141708, 17262311634510867298, 16980671329738485996, 16696886157682372119, 16411852348352028975, 16126029512513195661, 15839676937168915301, 15552951761875151919, 15265954679082315945, 14978753152571197778, 14691394061736684890, 14403910987094544771, 14116328609136405435, 13828665471054808197, 13540935773310179141, 13253150573742159777, 12965318610794823414, 12677446880993762100, 12389541052161471742, 12101605764389078317, 11813644852779219424, 11525661514687870811, 11237658436950018222, 10949637893827504456, 10661601823246720558, 10373551886738560874, 10085489517004419297, 9797415955988552358, 9509332285595736008, 9221239452659694617, 8933138289379447872, 8645029530154937088, 8356913825540831094, 8068791753877953839, 7780663831041027890, 7492530518649224647, 7204392231015048635, 6916249341052059792, 6628102185318973255, 6339951068343904509, 6051796266345814367, 5763638030448951531, 5475476589469079537, 5187312152336587977, 4899144910210518822, 4610975038328542636, 4322802697630573992, 4034628036187690711, 3746451190463058981, 3458272286427461929, 3170091440548621050, 2881908760670659312, 2593724346797678505, 2305538291793428845, 2017350682007368856, 1729161597835994138, 1440971114227110532, 1152779301133704440, 864586223923191104, 576391943747076185, 288196517875426930, 0], [0, 9176290214014561435, 14215068458210904399, 15646677765877364256, 16054900318475482886, 16106946586512025716, 16007840236673886879, 15834728209000061778, 15621414935391926836, 15384490969941719092, 15132835258081950773, 14871534102196395557, 14603665084401077272, 14331175949950570811, 14055346539282088713, 13777045003767175148, 13496876532612013713, 13215273113021436618, 12932549559463410210, 12648939533297159337, 12364619307900144374, 12079723814261768014, 11794357700214603914, 11508603095526140718, 11222525156231621538, 10936176084091406966, 10649598081354179994, 10362825550689841549, 10075886752420458122, 9788805066494208270, 9501599963134519136, 9214287756381325312, 8926882194163600799, 8639394924106465323, 8351835864026158031, 8064213498705861026, 7776535119204094357, 7488807017032850188, 7201034642646940632, 6913222735525214183, 6625375431498507279, 6337496351746401430, 6049588676943144528, 5761655209308697603, 5473698424759932987, 5185720516919907927, 4897723434400485253, 4609708912503424070, 4321678500270915022, 4033633583645893691, 3745575405365816308, 3457505082103631802, 3169423619280813478, 2881331923905167017, 2593230815727316274, 2305121036961628231, 2017003260777783417, 1728878098736576310, 1440746107316530172, 1152607793655486518, 864463620612643782, 576314011240899415, 288159352746251511, 0], [889226015120751029482669, 319486716994347434599057, 35868593155934965062284, 7379993595946690355521, 2276807811002871857478, 903159715559607068550, 423133219761595659688, 222864292727884872221, 127980190173951549146, 78526643403709622655, 50770318654944756503, 34243444852555508203, 23916763621307526607, 17200388060609903308, 12681852550892226715, 9552749262215643782, 7330963548097377559, 5718585591932285534, 4525746434573583813, 3628098812939279125, 2942219520052920096, 2410924044016404248, 1994249561682547688, 1663777344483974775, 1398975839161119655, 1184796348854173861, 1010062404251469076, 866372200288227737, 747338822312777979, 648056638467991136, 564721489835208258, 494356979054228074, 434614933664790521, 383628372934218953, 339902070907998102, 302230333805829315, 269634677449605703, 241316195426521483, 216618869906821072, 195001102387431249, 176013468506490891, 159281221338308502, 144490443363996943, 131377021090205872, 119717817383468976, 109323565446344961, 100033119368298111, 91708779547354257, 84232474302325555, 77502626947525446, 71431574309876332, 65943430933132299, 60972315099445344, 56460869835380913, 52359025400131066, 48622960235820863, 45214225641193799, 42099006002463232, 39247491654228463, 36633345637210405, 34233248990350420, 32026511934687503, 29994740509377370, 28121550010998375], [18204397555911658559, 18070742238986942469, 17822399286050810836, 17549910172645408848, 17269907238642296975, 16986702294974492808, 16701852315714548544, 16416048891754984281, 16129644559725539358, 15842837471413813702, 15555747426212572570, 15268451061409729637, 14980999661967325965, 14693428832862481975, 14405764060987623921, 14118024068205220979, 13830222914758519505, 13542371364288727755, 13254477795994754785, 12966548829947874754, 12678589765512665541, 12390604894925047238, 12102597731608171029, 11814571179091467089, 11526527657805852693, 11238469201517981347, 10950397531557412118, 10662314114580967525, 10374220207981312897, 10086116895916362274, 9798005118144011661, 9509885693284054180, 9221759337724403820, 8933626681094194526, 8645488279009592454, 8357344623637066259, 8069196152497976373, 7781043255846820350, 7492886282885593473, 7204725547022949952, 6916561330345159935, 6628393887433307925, 6340223448635595498, 6052050222883377190, 5763874400123458930, 5475696153426305570, 5187515640819439446, 4899333006886930220, 4611148384169064733, 4322961894390724207, 4034773649542434942, 3746583752834301822, 3458392299539926796, 3170199377744834694, 2882005069011778514, 2593809448973497814, 2305612587861994142, 2017414550982115968, 1729215399136171364, 1441015189005376129, 1152813973493171098, 864611802034782520, 576408720876835254, 288204773330344978], [311214426317948733610, 76857320248915712466, 26958089598690813411, 12122717171032679525, 6399033276382336902, 3765993979893700726, 2395997186953377102, 1615894867045562902, 1140126586353259099, 833898506695378934, 628054208774158338, 484663527150250090, 381754550803976730, 306006501535506583, 249026191427121212, 205347642797352299, 171307843058299170, 144389790178562028, 122825319174408833, 105347685388037798, 91033288541683012, 79197989914788644, 69327728030722227, 61031183241922941, 54006914319506999, 48020175257515624, 42886319966925130, 38458762004131094, 34620130060335560, 31275695984317130, 28348439129243345, 25775302674011122, 23504327669499183, 21492439964488563, 19703727373583704, 18108088240171648, 16680163711870693, 15398488453110922, 14244810786425295, 13203545171249482, 12261328734971297, 11406660131021413, 10629603923540422, 9921547422365530, 9274999728039265, 8683424920419582, 8141103001353628, 7643013503174890, 7184737690420180, 6762376079199050, 6372478627419067, 6011985447593219, 5678176291115751, 5368627370762422, 5081174343709222, 4813880483668862, 4565009237985043, 4333000501632707, 4116450051264467, 3914091673613178, 3724781597577426, 3547484901252950, 3381263616477710, 3225266296091572], 148423187967868162, 9759007547932391426, 18448877397704641110, 18448357195882597437, 18448357195882597438, 18212165720912644526⟩
set_option maxRecDepth 100000 in
def SH1a_t3 : List TCell := [⟨0, 1844674407370955161, 7, 18204397555911658559, 16582990481568485855, 31⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16587620789202668271, 14748876723186291027, 28⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14750951215634784748, 12907747247863079343, 24⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12908959274734558826, 11064848076124934570, 20⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11065627686190067450, 9221239452659694617, 17⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9221759337724403820, 7377275778872045401, 15⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7377622423634072609, 5533109123774570550, 13⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5533331988892306892, 3688815570462882442, 10⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3688945583784526858, 1844437403517578419, 7⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844495189954732420, 1229631603589483800, 5⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229668752522906477, 819757130590911416, 4⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819781320795690602, 546505396878186222, 4⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546521277538606298, 364337368667040661, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364347849136524231, 242892136736304296, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242899077122378717, 161928175179426371, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161932781619660433, 107952886776591864, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107955948720709204, 71968974039940119, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71971011349614339, 47979323289344797, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47980679725201083, 31986585208445030, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31987488724162997, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a4 : ACell := ⟨280553585966579712, 322637393519706112, [0, 12289648202260890579, 16097044955459099004, 17282858324005048964, 17764273257049161275, 18001151433780779625, 18133864501294247907, 18215318960457548899, 18268777192456972785, 18305701124270898280, 18332250367865730313, 18351968327415815948, 18367008125448707204, 18378738244476556423, 18388061742996852334, 18395593815814719721, 18401765157762525536, 18406884524573055471, 18411177895834569424, 18414813723833765440, 18417919640014833409, 18420593767060063834, 18422912537952364216, 18424936201772822006, 18426712766166520013, 18428280863713435001, 18429671865103601112, 18430911457009369159, 18432020834142207407, 18433017609622605261, 18433916517220119400, 18434729958103052538, 18435468430224143112, 18436140868267824812, 18436754914827771080, 18437317138262474594, 18437833208880579745, 18438308042320280367, 18438745916921225562, 18439150570342827326, 18439525279518520707, 18439872927150936376, 18440196057275920900, 18440496921901545896, 18440777520323417803, 18441039632401532543, 18441284846835669036, 18441514585280215067, 18441730122983567702, 18441932606512901499, 18442123069025325462, 18442302443466015250, 18442471574008766629, 18442631226001430977, 18442782094635414660, 18442924812522931047, 18443059956336473298, 18443188052640830017, 18443309583027941468, 18443424988648230657, 18443534674218130838, 18443639011571877640, 18443738342815842941, 18443832983135436620], [18016931980236087063, 17788958144988300702, 17526643021152373707, 17252350720036809403, 16972739830609042108, 16690344539898816404, 16406319010931511107, 16121259776196994122, 15835504985862839669, 15549260223091567307, 15262657511599441673, 14975785447470678229, 14688705667501178158, 14401462363273383403, 14114088037140846161, 13826607122959673761, 13539038340902566746, 13251396273809496611, 12963692449383042693, 12675936099844053441, 12388134705815267485, 12100294392658531517, 11812420223916746061, 11524516421716942474, 11236586534488978449, 10948633566122740015, 10660660076521428884, 10372668260675572632, 10084660011424706168, 9796636969700851484, 9508600565072122509, 9220552048702436720, 8932492520331873478, 8644422950505731713, 8356344199000376432, 8068257030183796027, 7780162125889612363, 7492060096261712667, 7203951488933088717, 6915836796829894864, 6627716464835059728, 6339590895501230415, 6051460453967580030, 5763325472206957948, 5475186252707411589, 5187043071674042946, 4898896181822551602, 4610745814823939910, 4322592183450158185, 4034435483462513064, 3746275895278109447, 3458113585444176383, 3169948707945626404, 2881781405367446323, 2593611809930379082, 2305440044415721778, 2017266222992845943, 1729090451961171185, 1440912830416734014, 1152733450852142560, 864552399697555962, 576369757809342323, 288185600912224834, 0], [0, 7931784300061673609, 13388208044859316417, 15180381764836903666, 15770563275217580005, 15919479641241091315, 15876541092536360588, 15738447558399999059, 15548265618525635904, 15327340241636786852, 15087168226157911243, 14834364610230139300, 14572944665692651006, 14305455567003232861, 14033574038481751102, 13758439042857763814, 13480845437168615360, 13201361105691803984, 12920400204749711671, 12638270317560786375, 12355203603237616491, 12071377848712871739, 11786930990723669345, 11501971319535796767, 11216584768963936271, 10930840204210961236, 10644793310842559685, 10358489491454288596, 10071966048541909476, 9785253847275562121, 9498378594786654625, 9211361833564001109, 8924221719524982262, 8636973636355466123, 8349630684235446097, 8062204071386144778, 7774703429846323453, 7487137071733114802, 7199512198430197014, 6911835072300405227, 6624111158378243530, 6336345241873445820, 6048541526075689681, 5760703714295730658, 5472835078738718125, 5184938518629108521, 4897016609454715288, 4609071644841123256, 4321105672285207881, 4033120523751376553, 3745117841953849620, 3457099103003211818, 3169065635978181707, 2881018639888325747, 2592959198415810913, 2304888292760742293, 2016806812862413346, 1728715567225727573, 1440615291546400953, 1152506656298944969, 864390273426755416, 576266702253004209, 288136454713733227, 0], [456981666241088358216892, 283354112985593188853559, 40735035687614293976721, 9051253102487669991443, 2880628500348999031243, 1160307305686243086858, 548296722483759410458, 290317157471876543251, 167295060147290341917, 102896571703962645201, 66641574580737081299, 45006135608714949396, 31464695892913913261, 22646060719038672187, 16707147449164211211, 12591063449785825417, 9666537259260117624, 7543006240696057457, 5971295495159298356, 4788078468561340130, 3883702489530823859, 3182957523591341195, 2633256284458468802, 2197185511831013913, 1847704781819294569, 1564987867013800340, 1334305625567570782, 1144582593900125054, 987397377109160514, 856280330503323800, 746213494562854817, 653270110943484011, 574351755864091657, 506994592608170290, 449225132527860600, 399451842603715964, 356382971458399401, 318963734756747194, 286327923669177398, 257760349668626479, 232667495908878679, 210554430558672084, 191006532440106863, 173674940004705153, 158264899661005806, 144526385651104724, 132246509995160039, 121243350923096403, 111360911310696961, 102464981871350226, 94439732267206183, 87184890584991564, 80613400492002108, 74649467864279340, 69226926267577226, 64287864503235074, 59781470359549392, 55663053383288394, 51893216400830357, 48437151054063115, 45264037065737977, 42346528539526527, 39660313508361890, 37183735308973781], [18168323811738061399, 18046649770190985264, 17807771077703866200, 17539811359274141712, 17262311634510867302, 16980671329738486000, 16696886157682372123, 16411852348352028979, 16126029512513195665, 15839676937168915305, 15552951761875151923, 15265954679082315949, 14978753152571197782, 14691394061736684894, 14403910987094544775, 14116328609136405439, 13828665471054808201, 13540935773310179145, 13253150573742159781, 12965318610794823418, 12677446880993762104, 12389541052161471746, 12101605764389078321, 11813644852779219428, 11525661514687870815, 11237658436950018226, 10949637893827504460, 10661601823246720562, 10373551886738560878, 10085489517004419301, 9797415955988552362, 9509332285595736012, 9221239452659694621, 8933138289379447876, 8645029530154937092, 8356913825540831098, 8068791753877953843, 7780663831041027894, 7492530518649224651, 7204392231015048639, 6916249341052059796, 6628102185318973259, 6339951068343904513, 6051796266345814371, 5763638030448951535, 5475476589469079541, 5187312152336587981, 4899144910210518826, 4610975038328542640, 4322802697630573996, 4034628036187690715, 3746451190463058985, 3458272286427461933, 3170091440548621054, 2881908760670659316, 2593724346797678509, 2305538291793428849, 2017350682007368860, 1729161597835994142, 1440971114227110536, 1152779301133704444, 864586223923191108, 576391943747076189, 288196517875426934], [330758515192167724931, 92905444184862679172, 34070273945113279247, 15608279784472653103, 8315407242391362546, 4919376112521128910, 3139850002146625271, 2122028227468368999, 1499423296108704621, 1097842450787086750, 827489664076896517, 638946059982536034, 503511855395948718, 403753623745195604, 328670206545119443, 271088555934938967, 226196968096998147, 190686473862040121, 162231008364121423, 139163202517810772, 120266776632573074, 104640428323786908, 91606681396954271, 80649662357872237, 71371877632919092, 63463708239049436, 56681564114541224, 50832028864679925, 45760209118592994, 41341074961906643, 37472954808903048, 34072600147658949, 31071406597809844, 28412495283833635, 26048440357535968, 23939486127078979, 22052138271248703, 20358043120157451, 18833090406918121, 17456690593291828, 16211189474786156, 15081391415726913, 14054169055986970, 13118142240648540, 12263412663077051, 11481343578546878, 10764376157138395, 10105875761073583, 9500002771466899, 8941603641018256, 8426118678813023, 7949503731237841, 7508163447155136, 7098894235008676, 6718835356822655, 6365426876383794, 6036373399672590, 5729612725300040, 5443288669511225, 5175727450694329, 4925417117388736, 4690989585573165, 4471204918766573, 4264937540777729], 178827205799133762, 10224418387485284354, 18449565355547963509, 18448877397704641109, 18448877397704641110, 18177239812917727120⟩
set_option maxRecDepth 100000 in
def SH1a_t4 : List TCell := [⟨0, 1844674407370955161, 7, 18168323811738061399, 16576888512922259884, 32⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16582990481568485859, 14746135922639226654, 29⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14748876723186291031, 12906145119756557136, 25⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12907747247863079347, 11063817350433833982, 21⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11064848076124934574, 9220552048702436720, 18⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9221239452659694621, 7376817413901543253, 15⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7377275778872045405, 5532814422013747651, 13⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5533109123774570554, 3688643645942637973, 10⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3688815570462882446, 1844360987830674099, 8⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844437403517578423, 1229582478342451690, 6⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229631603589483804, 819725141709990586, 4⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819757130590911420, 546484396420467893, 4⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546505396878186226, 364323509364048649, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364337368667040665, 242882958809814174, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242892136736304300, 161922083646741341, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161928175179426375, 107948837676378015, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107952886776591868, 71966279910876141, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71968974039940123, 47977529544495436, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47979323289344801, 31985390403105204, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31986585208445034, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a5 : ACell := ⟨322637393519706112, 371033497327894528, [0, 11316611022227373583, 15511474364445916765, 16952026016949401334, 17559822360263503737, 17864190347682567379, 18036305404312300780, 18142520934735631622, 18212471540852207074, 18260899640983738116, 18295777937208084306, 18321712955022021040, 18341512675090465880, 18356966007860811652, 18369255585485420788, 18379188198551257750, 18387329315074487847, 18394084677912385661, 18399751475446949573, 18404551379981839735, 18408652434702802457, 18412183888501860773, 18415246458785040185, 18417919563318910958, 18420266501906959127, 18422338225786539316, 18424176117867280873, 18425814069557712789, 18427280050354316266, 18428597306925104644, 18429785288328038142, 18430860366555910758, 18431836402544139179, 18432725194377861861, 18433536834897716087, 18434279999039412328, 18434962176249567497, 18435589859652951712, 18436168700927472301, 18436703637809916444, 18437198999622298126, 18437658595043576444, 18438085785459623005, 18438483546536785292, 18438854520130879745, 18439201058226840889, 18439525260276983145, 18439829005047273524, 18440113977875627103, 18440381694082239575, 18440633519140370662, 18440870686109886572, 18441094310749930137, 18441305404657177227, 18441504886719029360, 18441693593124253510, 18441872286135015598, 18442041661792384299, 18442202356700950268, 18442354954016209091, 18442499988739989358, 18442637952413822136, 18442769297287220857, 18442894440026946136], [17980642607286265795, 17764929474601513546, 17509541237105209638, 17239321202858938423, 16962327093331596276, 16681738625521619039, 16399030135623433729, 16114971371260691099, 15830001403995718146, 15544388278280606358, 15258304625427830612, 14971866533124955086, 14685154890005167540, 14398227759879727986, 14111127887954335796, 13823887432255241992, 13536531045838227125, 13249077942792930868, 12961543318128520109, 12673939345367829800, 12386275891323093542, 12098561037297269851, 11810801465183782449, 11523002747600697367, 11235169568762225373, 10947305894628513321, 10659415105414496720, 10371500099822213485, 10083563377791131074, 9795607106757909629, 9507633175134707642, 9219643235791753056, 8931638741657228681, 8643620975052164297, 8355591072009549267, 8067550042550180970, 7779498787678136903, 7491438113698616578, 7203368744337598723, 6915291331047119762, 6627206461805275577, 6339114668661310160, 6051016434229679514, 5762912197299987419, 5474802357700079362, 5186687280525751322, 4898567299831254058, 4610442721859104601, 4322313827874920156, 4034180876662492267, 3746044106725671028, 3457903738236475231, 3169759974762903360, 2881613004804967972, 2593463003163332777, 2305310132161453452, 2017154542739193383, 1728996375433409686, 1440835761258906219, 1152672822501366064, 864507673432354622, 576340420955183775, 288171165189312387, 0], [0, 6725502987168187061, 12431865343557049460, 14604771762044300063, 15409642080181414549, 15678155670705120153, 15706170952726944280, 15612900655155493445, 15452571625371596798, 15252407599466165300, 15027195412909771196, 14785492548995267267, 14532515009135779375, 14271581938256745399, 14004883396878776322, 13733909795463309804, 13459702788141716520, 13183007467815226645, 12904367758312404086, 12624187944746286011, 12342773382550182574, 12060358046752930457, 11777123557086193709, 11493212558454428083, 11208738288357895037, 10923791521545472346, 10638445680640125468, 10352760644790623781, 10066785621157035020, 9780561333148172109, 9494121704613323595, 9207495168093642986, 8920705689809042017, 8633773579173469657, 8346716132945588629, 8059548151410354325, 7772282354754801586, 7484929721030066305, 7197499762079351668, 6910000750068926556, 6622439904441704053, 6334823546975354530, 6047157230993248378, 5759445849519297282, 5471693726193832892, 5183904692008450354, 4896082150322374263, 4608229132153358732, 4320348343363808155, 4032442205066039290, 3744512888332891905, 3456562344108580177, 3168592329060004590, 2880604427983151340, 2592600073276799949, 2304580561911924273, 2016547070256275039, 1728500667056801680, 1440442324835526797, 1152372929915409253, 864293291260164752, 576204148284784561, 288106177770658359, 0], [222382413453665557876327, 235321802318869136479355, 44479687932425699915750, 10860698091892701302471, 3595896427714801858697, 1477322977689423379491, 705947498737928724028, 376381475322692489330, 217879377784193052067, 134432656130708658004, 87264518268702493907, 59033717703882570437, 41325148678868415195, 29773027272612203584, 21982770540117627297, 16577745819676759536, 12734036164767898367, 9941051670149680565, 7872600081061898280, 6314631088470057736, 5123301060632618606, 4199868942112208295, 3475246626359667967, 2900251936655732260, 2439319974671703711, 2066362433140554533, 1761990225002553304, 1511618703377869228, 1304154713346971081, 1131073657128713462, 985762048774478663, 863043386807361074, 758832292283299181, 669879505104947228, 593581985024874197, 527840167981747977, 470949723131973853, 421518792133380032, 378404218150127491, 340662045675855276, 307508830359637998, 278291199003787898, 252461751014621772, 229559867176900895, 209196340371447943, 191041001118246121, 174812703491630520, 160271181690782531, 147210397007702012, 135453078243084386, 124846222412376188, 115257371716637340, 106571520805710658, 98688537990657883, 91521007251398368, 84992416123264675, 79035628957745969, 73591596492517907, 68608261786453278, 64039629877473180, 59844974391102722, 55988159064781566, 52437055990390086, 49163045497312816], [18126927962028257398, 18016931980236087067, 17788958144988300706, 17526643021152373711, 17252350720036809407, 16972739830609042112, 16690344539898816408, 16406319010931511111, 16121259776196994126, 15835504985862839673, 15549260223091567311, 15262657511599441677, 14975785447470678233, 14688705667501178162, 14401462363273383407, 14114088037140846165, 13826607122959673765, 13539038340902566750, 13251396273809496615, 12963692449383042697, 12675936099844053445, 12388134705815267489, 12100294392658531521, 11812420223916746065, 11524516421716942478, 11236586534488978453, 10948633566122740019, 10660660076521428888, 10372668260675572636, 10084660011424706172, 9796636969700851488, 9508600565072122513, 9220552048702436724, 8932492520331873482, 8644422950505731717, 8356344199000376436, 8068257030183796031, 7780162125889612367, 7492060096261712671, 7203951488933088721, 6915836796829894868, 6627716464835059732, 6339590895501230419, 6051460453967580034, 5763325472206957952, 5475186252707411593, 5187043071674042950, 4898896181822551606, 4610745814823939914, 4322592183450158189, 4034435483462513068, 3746275895278109451, 3458113585444176387, 3169948707945626408, 2881781405367446327, 2593611809930379086, 2305440044415721782, 2017266222992845947, 1729090451961171189, 1440912830416734018, 1152733450852142564, 864552399697555966, 576369757809342327, 288185600912224838], [341538446205325946977, 109941000345868942899, 42519828042792698690, 19937505189501098392, 10748068676967499542, 6401465707120237991, 4102883746424047347, 2780527088393491876, 1968472779473481326, 1443255011700536792, 1088956676318914910, 841496173827725797, 663533856141636328, 532330066873336098, 433506516661381800, 357673239270993825, 298523285781445960, 251714821694246602, 214193031453434425, 183766540768340630, 158835823793055773, 138214942433702992, 121012056291332569, 106547787403610949, 94298473274923998, 83856091901223587, 74899547499244475, 67173820171981554, 60474638324180922, 54637081833187613, 49527017775476317, 45034600981739268, 41069296024012312, 37556031544753934, 34432205296554348, 31645333965089003, 29151195762049575, 26912352563975472, 24896966549255430, 23077846938802803, 21431677714680270, 19938388570721281, 18580639895783033, 17343399055914815, 16213590167049357, 15179803326548499, 14232052186127143, 13361571010812356, 12560644134622441, 11822462109918611, 11140999941248575, 10510913661969631, 9927452203172156, 9386382057765970, 8883922687510112, 8416690980027647, 7981653354128784, 7576084348860756, 7197530725423435, 6843780269949083, 6512834615875510, 6202885512590792, 5912294056457421, 5639572474646624], 215459087731065090, 10712021093387902978, 18450475136892215877, 18449565355547963508, 18449565355547963509, 18137158463002079451⟩
set_option maxRecDepth 100000 in
def SH1a_t5 : List TCell := [⟨0, 1844674407370955161, 7, 18126927962028257398, 16568856279272864381, 33⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16576888512922259888, 14742516057698257557, 30⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14746135922639226658, 12904027726249631370, 26⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12906145119756557140, 11062454795590391680, 22⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11063817350433833986, 9219643235791753056, 18⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9220552048702436724, 7376211371400750231, 16⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7376817413901543257, 5532424755840158071, 13⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5532814422013747655, 3688416314169011954, 11⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3688643645942637977, 1844259943113125138, 8⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844360987830674103, 1229517519509459071, 6⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229582478342451694, 819682842332656808, 5⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819725141709990590, 546456627140957597, 4⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546484396420467897, 364305182935575139, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364323509364048653, 242870822646561093, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242882958809814178, 161914028681536924, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161922083646741345, 107943483461657763, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107948837676378019, 71962717403545327, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71966279910876145, 47975157635016557, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47977529544495440, 31983810484738942, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31985390403105208, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a6 : ACell := ⟨371033497327894528, 426688576902660096, [0, 10325757798057859017, 14826942107213127306, 16542331661186107312, 17299971774247728239, 17687770768208287293, 17909670031915886216, 18047573207596653206, 18138801177100328461, 18202152158176222074, 18247876128292470848, 18281929361825015332, 18307957664462008714, 18328290907106137176, 18344473006146556241, 18357559181671971440, 18368290122194659915, 18377197938429290417, 18384672764180711355, 18391005839892338152, 18396418099679364446, 18401079573284369716, 18405122823625164314, 18408652424917546299, 18411751759476182696, 18414487965597671517, 18416915589328340831, 18419079313829518784, 18421016023139549911, 18422756379463603132, 18424326040688614287, 18425746608892415411, 18427036375655785459, 18428210912421909531, 18429283541639491135, 18430265715418162344, 18431167321870039431, 18431996934494380847, 18432762016389767226, 18433469088405484419, 18434123868327778845, 18434731386664187712, 18435296083415680053, 18435821889321515548, 18436312294359423953, 18436770405735171890, 18437198997164585824, 18437600550910525094, 18437977293766713391, 18438331227964242300, 18438664157803126998, 18438977712671439036, 18439273367001250647, 18439552457618453429, 18439816198868211228, 18440065695836038393, 18440301955933632292, 18440525899076551864, 18440738366645966736, 18440940129397681650, 18441131894457407862, 18441314311520952534, 18441487978360938344, 18441653445727288072], [17936760881494224026, 17734482218527380187, 17487440779955190525, 17222332428286246648, 16948687265446996194, 16670435383502582217, 16389440654874748802, 16106688879546868549, 15822746927996128471, 15537962727926996513, 15252561201374803546, 14966694012228292391, 14680467054149691310, 14393956459466296384, 14107218344037844987, 13820294966451956311, 13533218748975475199, 13246014977487751971, 12958703659687243524, 12671300832189441147, 12383819497991940193, 12096270310632053615, 11808662081367326040, 11521002160532050331, 11233296728010189916, 10945551017108286745, 10657769488974711286, 10369955969849047020, 10082113760060079669, 9794245721327795328, 9506354347243137282, 9218441820587599456, 8930510060271570355, 8642560760019664711, 8354595420447052616, 8066615375807034743, 7778621816414426745, 7490615807538640897, 7202598305398095797, 6914570170761693644, 6626532180564746079, 6338485037869374081, 6050429380438188656, 5762365788141322608, 5474294789377865076, 5186216866661343930, 4898132461493491979, 4610041978629875487, 4321945789824090641, 4033844237123390551, 3745737635777199532, 3457626276810535254, 3169510429306522138, 2881390342435645670, 2593266247263930660, 2305138358367636672, 2017006875278197485, 1728871983777863904, 1440733857063739366, 1152592656795542611, 864448534040423532, 576301630126441162, 288152077414840576, 0], [0, 5599327386755841723, 11358822739348836763, 13907369762071930286, 14956952150199093216, 15370022365902461841, 15486394851811607972, 15449910033408038833, 15327811607568711246, 15154427846400946258, 14948610340408419483, 14721352105953653509, 14479390422610923916, 14227029977198079143, 13967119971399232944, 13701604105391313571, 13431843472665169051, 13158813186982783870, 12883226004795620816, 12605612266065865408, 12326372894108780015, 12045815325011890027, 11764178356460035744, 11481649645979903758, 11198378236173279745, 10914483654818083461, 10630062617146433604, 10345194024219289940, 10059942733753797719, 9774362435308524428, 9488497864283952689, 9202386522480682157, 8916060026654690662, 8629545173961378085, 8342864790028678197, 8056038408748162310, 7769082820771811182, 7482012518821526297, 7194840061341342018, 6907576371108952247, 6620230981722676859, 6332812242071417437, 6045327486747911604, 5757783178712574604, 5470185029234281639, 5182538099135625892, 4894846884586710240, 4607115390073479361, 4319347190676404210, 4031545485404531997, 3743713143016817243, 3455852741510617215, 3167966602253438811, 2880056819568516114, 2592125286449824533, 2304173716971624820, 2016203665866797287, 1728216545673292466, 1440213641785986283, 1152196125699689965, 864165066686108619, 576121442111624485, 288066146572655749, 0], [97736792633919685934806, 182589096448433091736666, 46358439485879301730983, 12680000700992146459938, 4412175212131141774584, 1859184100137556884805, 901375379187743167981, 484917796409774565142, 282385116011573051639, 174955478327384621975, 113909169140352206746, 77230501388687901359, 54155611850357355089, 39068870114831865869, 28876947536103478440, 21795528481661225426, 16753831186810609747, 13086836089492155886, 10368931717095344978, 8320411114193361868, 6753072607512460264, 5537587682595583641, 4583383629529735454, 3825932883576594961, 3218541788242277548, 2726938002604995447, 2325636475438005633, 1995458121774963926, 1721809144478015868, 1493470675253275324, 1301736069066428582, 1139788416244647140, 1002246236672090529, 884828374475150478, 784104349420163693, 697306633111317042, 622188250794415011, 556913873513071846, 499975876474127589, 450129165607965963, 406340225055446535, 367747020997627177, 333627252262551049, 303373061580873577, 276470779642295151, 252484613584206360, 231043444868176841, 211830091857039759, 194572536401055276, 179036723360867373, 165020625952152736, 152349334473629197, 140870976081597254, 130453312292157832, 120980891434113593, 112352657300077178, 104479934230402012, 97284723938543153, 90698261406051029, 84659786799787780, 79115498101651691, 74017655386245118, 69323812741417678, 64996157940467565], [18079441639564321350, 17980642607286265799, 17764929474601513550, 17509541237105209642, 17239321202858938427, 16962327093331596280, 16681738625521619043, 16399030135623433733, 16114971371260691103, 15830001403995718150, 15544388278280606362, 15258304625427830616, 14971866533124955090, 14685154890005167544, 14398227759879727990, 14111127887954335800, 13823887432255241996, 13536531045838227129, 13249077942792930872, 12961543318128520113, 12673939345367829804, 12386275891323093546, 12098561037297269855, 11810801465183782453, 11523002747600697371, 11235169568762225377, 10947305894628513325, 10659415105414496724, 10371500099822213489, 10083563377791131078, 9795607106757909633, 9507633175134707646, 9219643235791753060, 8931638741657228685, 8643620975052164301, 8355591072009549271, 8067550042550180974, 7779498787678136907, 7491438113698616582, 7203368744337598727, 6915291331047119766, 6627206461805275581, 6339114668661310164, 6051016434229679518, 5762912197299987423, 5474802357700079366, 5186687280525751326, 4898567299831254062, 4610442721859104605, 4322313827874920160, 4034180876662492271, 3746044106725671032, 3457903738236475235, 3169759974762903364, 2881613004804967976, 2593463003163332781, 2305310132161453456, 2017154542739193387, 1728996375433409690, 1440835761258906223, 1152672822501366068, 864507673432354626, 576340420955183779, 288171165189312391], [343125562603000054481, 126984893903259429113, 52253294741975620733, 25214100621448437606, 13797377997044053223, 8288888052585214622, 5341332186820758546, 3632813077660371214, 2578267445505191747, 1893756970727639624, 1430788023445474215, 1106784917564661246, 873419981389200115, 701162829495141551, 571292214648255921, 471556260452882000, 393711759908451857, 332075984555126773, 282646047032986683, 242547665498010450, 209681105614447155, 182488452942780914, 159797417903160170, 140714508857001644, 124550704372483624, 110768919862873110, 98946339784209040, 88747048587113109, 79901899794808200, 72193540174741496, 65445150954175742, 59511900071097242, 54274392963469402, 49633611437848400, 45506970948581973, 41825225862757453, 38530023002381987, 35571954657742521, 32908999257700598, 30505265008663868, 28329971875494843, 26356622234551643, 24562321765776255, 22927220654024411, 21434051649117252, 20067746503646473, 18815116143066535, 17664582900555227, 16605955474456877, 15630239091772764, 14729474801992266, 13896602968368994, 13125346934526557, 12410113573478247, 11745908012544439, 11128260301217595, 10553162173030164, 10017012365086780, 9516569214367801, 9048909459409828, 8611392348389502, 8201628297023761, 7817451457670038, 7456895659060309], 259594415250179810, 11222873074890830111, 18451678245151514693, 18450475136892215876, 18450475136892215877, 18091176539378842625⟩
set_option maxRecDepth 100000 in
def SH1a_t6 : List TCell := [⟨0, 1844674407370955161, 7, 18079441639564321350, 16558298512802876204, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16568856279272864385, 14737737236129325628, 31⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14742516057698257561, 12901229960143926316, 27⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12904027726249631374, 11060653833812490340, 23⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11062454795590391684, 9218441820587599456, 19⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9219643235791753060, 7375410135666395148, 16⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7376211371400750235, 5531909557867710832, 14⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5532424755840158075, 3688115735680440762, 11⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3688416314169011958, 1844126338033495008, 8⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844259943113125142, 1229431627906334717, 6⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229517519509459075, 819626911871527602, 5⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819682842332656812, 546419909035961291, 5⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546456627140957601, 364280950655996128, 4⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364305182935575143, 242854775480091977, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242870822646561097, 161903377912823992, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161914028681536928, 107936403787146739, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107943483461657767, 71958006833980507, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71962717403545331, 47972021347542279, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47975157635016561, 31981721417273006, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31983810484738946, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a7 : ACell := ⟨426688576902660096, 490692248267128832, [0, 9342943958103537792, 14046871580101147674, 16043497851495386881, 16973393697599567561, 17462285618184352380, 17746218625685883531, 17924263526549721058, 18042730606486387770, 18125321895140076156, 18185099645942840122, 18229711087980754948, 18263862436731359084, 18290573432342152290, 18311851379991908013, 18329071568453242400, 18343201238858148283, 18354936360264382274, 18364787870922596863, 18373137608446817943, 18380275498910104191, 18386424841484786746, 18391759846402423361, 18396418021064966101, 18400509061934620036, 18404121333753697326, 18407326655490526040, 18410183880015549472, 18412741602559146818, 18415040231915569324, 18417113590029099195, 18418990158727610474, 18420694059774356911, 18422245831452471449, 18423663048535588685, 18424960820707465100, 18426152195908011661, 18427248488770305362, 18428259549628606009, 18429193986071028867, 18430059346364528840, 18430862272067679248, 18431608625605350582, 18432303597390464730, 18432951796154886708, 18433557325430300669, 18434123848553083743, 18434654644119163301, 18435152653458801238, 18435620521416843017, 18436060631495662582, 18436475136233893788, 18436865983544847446, 18437234939617111898, 18437583608880635671, 18437913451460208268, 18438225798471232532, 18438521865457281017, 18438802764222971168, 18439069513277439141, 18439323047071743522, 18439564224186763175, 18439793834605658561, 18440012606186004920], [17884186093766854749, 17696244884439595909, 17459051144437446898, 17200270090972787135, 16930870602072622738, 16655620259390636227, 16376844523895109416, 16095793716209749914, 15813194319027362078, 15529495337850441520, 15244988458506715202, 14959871064244006186, 14674281339077256888, 14388318834923014708, 14102057048481280136, 13815551398757635096, 13528844449853874089, 13241969425931982607, 12954952634903774907, 12667815175959695576, 12380574165831011970, 12093243634703709386, 11805835191008987592, 11518358521698129315, 11230821773564270665, 10943231847316641462, 10655594626818623088, 10367915159560655172, 10080197800045974524, 9792446324679354127, 9504664024549633886, 9216853780910870865, 8929018127010134185, 8641159299057141736, 8353279278495901725, 8065379827261221805, 7777462517341042093, 7489528755688864421, 7201579805317369600, 6913616803238852859, 6625640775788789706, 6337652651767109118, 6049653273751215250, 5761643407870667283, 5473623752282070423, 5185594944541384162, 4897557568037395632, 4609512157622899129, 4321459204557896614, 4033399160860895652, 3745332443149351567, 3457259436037864506, 3169180495152411880, 2881095949810283392, 2593006105408178392, 2304911245554873231, 2016811633979767504, 1728707516244308609, 1440599121279640475, 1152486662770715609, 864370340404460262, 576250340997316999, 288126839515546430, 0], [0, 4584156974259740089, 10195050059007710009, 13081262925846940883, 14397586112698360065, 14980643596211114049, 15205013646631054152, 15239508878897717462, 15165876761621486495, 15026765863840044346, 14845934611488679198, 14637375657269109047, 14409726384609169956, 14168535106178681712, 13917489213753780220, 13659112275548666543, 13395175954056630809, 13126952124980294770, 12855372038179271985, 12581129583527588588, 12304749943975836220, 12026636243901043076, 11747101873999288999, 11466393291868727296, 11184706365924526875, 10902198264582551102, 10618996222125731655, 10335204082204857483, 10050907238424069767, 9766176404215016802, 9481070517681052555, 9195639000348563145, 8909923528481351406, 8623959433192582592, 8337776815383188001, 8051401439790650525, 7764855456615961080, 7478157987580972329, 7191325604659814157, 6904372723293091671, 6617311927044333652, 6330154236975768865, 6042909336203851176, 5755585757925629750, 5468191043525348378, 5180731876058832424, 4893214193383858909, 4605643284392419466, 4318023871156341994, 4030360179283820159, 3742655998372554532, 3454914734113606521, 3167139453331866459, 2879332923031178294, 2591497644334461110, 2303635882063641869, 2015749690584581000, 1727840936443462882, 1439911318239388110, 1151962384109993216, 863995547150312089, 576012099037751241, 288013222096339220, 0], [33643262668662583497491, 132149094595528730156568, 45778358744647707254909, 14312947019731065658475, 5296935686205436320215, 2304991591475382737295, 1138524215220959277868, 619684318618099813162, 363675121136412605094, 226541982177886918646, 148074722483258917799, 100688824727851859243, 70763418278035194195, 51139631700745124853, 37851659150805057758, 28601741390264101095, 22006078689174995448, 17202772369516668959, 13638900842679530890, 10950372816010018210, 8891801029447577714, 7294321827263885092, 6039531545396619970, 5042986458305384940, 4243525474560521799, 3596221627459266233, 3067643602462483128, 2632616634440215206, 2271974099638639853, 1970974536261566058, 1718172452181339896, 1504602973659373573, 1323186402897300289, 1168288753734570573, 1035394185736025166, 920858573082142099, 821722492731450703, 735568138776216855, 660408997860603128, 594604163017518275, 536791323699733534, 485834018484685783, 440779857137496825, 400827235902763491, 365298670861206333, 333619319544612481, 305299593459928190, 279921014081991118, 257124653979936784, 236601648746296295, 218085375721837164, 201344980520613208, 186179998229915159, 172415867470267082, 159900175673537788, 148499505544262959, 138096777653928229, 128589003957167761, 119885382840872116, 111905678988411902, 104578841530039636, 97841822175263783, 91638561687187199, 85919118478160329], [18024989668248854598, 17936760881494224030, 17734482218527380191, 17487440779955190529, 17222332428286246652, 16948687265446996198, 16670435383502582221, 16389440654874748806, 16106688879546868553, 15822746927996128475, 15537962727926996517, 15252561201374803550, 14966694012228292395, 14680467054149691314, 14393956459466296388, 14107218344037844991, 13820294966451956315, 13533218748975475203, 13246014977487751975, 12958703659687243528, 12671300832189441151, 12383819497991940197, 12096270310632053619, 11808662081367326044, 11521002160532050335, 11233296728010189920, 10945551017108286749, 10657769488974711290, 10369955969849047024, 10082113760060079673, 9794245721327795332, 9506354347243137286, 9218441820587599460, 8930510060271570359, 8642560760019664715, 8354595420447052620, 8066615375807034747, 7778621816414426749, 7490615807538640901, 7202598305398095801, 6914570170761693648, 6626532180564746083, 6338485037869374085, 6050429380438188660, 5762365788141322612, 5474294789377865080, 5186216866661343934, 4898132461493491983, 4610041978629875491, 4321945789824090645, 4033844237123390555, 3745737635777199536, 3457626276810535258, 3169510429306522142, 2881390342435645674, 2593266247263930664, 2305138358367636676, 2017006875278197489, 1728871983777863908, 1440733857063739370, 1152592656795542615, 864448534040423536, 576301630126441166, 288152077414840580], [336150913676986359556, 142801218629823088335, 63040040250492166057, 31492645530938512183, 17558051305468083760, 10664654640669510719, 6920108529978208000, 4728461942539746762, 3366764355897865901, 2478735119035159344, 1876049817186620817, 1453172627037991217, 1147981717759316142, 922349936704934015, 752022246795848010, 621081378819232153, 518794005893465591, 437747120485927406, 372711029616849420, 319925699051431953, 276641322951874492, 240815748236657928, 210911065121212070, 185754290631408062, 164440315719400310, 146263236326896180, 130667069383257400, 117209913643678667, 105537569163472101, 95363899293441744, 86456058155650707, 78623269277655021, 71708223757680382, 65580430010899467, 60131031048724907, 55268734977449991, 50916596910200039, 47009457117133873, 43491888689329991, 40316543539540115, 37442811865984618, 34835729824581438, 32465084900555586, 30304679633267176, 28331722857002148, 26526324148902261, 24871072215423776, 23350681863152771, 21951697257223728, 20662241571614828, 19471805030965682, 18371064847233540, 17351731753126289, 16406418794093163, 15528528812671518, 14712157682564012, 13952010855548754, 13243331196085243, 12581836414997330, 11963664689641438, 11385327285172592, 10843667179171980, 10335822847390683, 9859196497614259], 312770837514332098, 11758089950925316098, 18453269244322207989, 18451678245151514692, 18451678245151514693, 18038445096479496584⟩
set_option maxRecDepth 100000 in
def SH1a_t7 : List TCell := [⟨0, 1844674407370955161, 7, 18024989668248854598, 16544446949890682276, 36⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16558298512802876208, 14731431854087783984, 33⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14737737236129325632, 12897534197958503711, 29⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12901229960143926320, 11058273802142435842, 24⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11060653833812490344, 9216853780910870865, 20⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9218441820587599460, 7374350931867363623, 17⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7375410135666395152, 5531228435155519060, 14⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5531909557867710836, 3687718333099489027, 12⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3688115735680440766, 1843949689070415403, 8⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1844126338033495012, 1229318063305023132, 6⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229431627906334721, 819552961012248747, 5⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819626911871527606, 546371360437189636, 5⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546419909035961295, 364248910711710412, 5⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364280950655996132, 242833557867392646, 4⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242854775480091981, 161889295419328716, 4⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161903377912823996, 107927043003856866, 4⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107936403787146743, 71951778491055330, 4⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71958006833980511, 47967874528468524, 4⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47972021347542283, 31978959238550474, 4⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31981721417273010, 0, 4⟩]
set_option maxRecDepth 100000 in
def SH1a_a8 : ACell := ⟨490692248267128832, 564296855165337600, [0, 8390977120593967441, 13182154659536448097, 15448180547310284914, 16568599615269932892, 17176908966392467273, 17536770229124466073, 17765001049388103541, 17917989736265851745, 18025191536048149445, 18103063628519282044, 18161334220330787877, 18206032474787221642, 18241047509811463113, 18268975077950509934, 18291599341048151984, 18310178320633523413, 18325619101497810052, 18338588753904198112, 18349586510545180903, 18358991891486707323, 18367097500102164838, 18374131815831460948, 18380275318572361228, 18385672081040720537, 18390438226362578310, 18394668182232938800, 18398439363267566686, 18401815716790415899, 18404850436411222185, 18407588059130795185, 18410066100834720061, 18412316342647078157, 18414365850726278778, 18416237790760463726, 18417952083037957424, 18419525932758043833, 18420974261998159423, 18422310063627834099, 18423544692871625953, 18424688108758967943, 18425749075062931385, 18426735328309721253, 18427653718881740772, 18428510330026118681, 18429310578634125006, 18430059300912759460, 18430760825481422077, 18431419035958853304, 18432037424731803653, 18432619139296800559, 18433167022324277882, 18433683646398133203, 18434171344224088097, 18434632234969712574, 18435068247291880408, 18435481139519207487, 18435872517384093907, 18436243849638480307, 18436596481837052389, 18436931648529549256, 18437250484068572225, 18437554032209655246, 18437843254655375037], [17821726798424173318, 17648689847604778598, 17422841454586898049, 17171761466698221561, 16907681415632324877, 16636254144733578975, 16360333363851416988, 16081485419865878661, 15800632540351518915, 15518349834933490424, 15235013278578981208, 14950878471853519734, 14666124979671682763, 14380882513982342136, 14095247040684700859, 13809291044101772248, 13523070272049471145, 13236628288981551241, 12949999623303609735, 12663211989261493055, 12376287885343748643, 12089245763791917040, 11802100899492673582, 11514866044551047693, 11227551927689771377, 10940167639700038635, 10652720934126116903, 10365218464136806619, 10077665970826182138, 9790068434166829621, 9502430194972626003, 9214755054159138111, 8927046354079193476, 8639307045596625058, 8351539743730638924, 8063746774078565616, 7775930211750795824, 7488091914189141648, 7200233548960371791, 6912356617399634098, 6624462474808778312, 6336552347781032878, 6048627349117721837, 5760688490718454401, 5472736694758727753, 5184772803414530000, 4896797587349534378, 4608811753144691242, 4320815949820783404, 4032810774580510485, 3744796777876886185, 3456774467898361013, 3168744314547481261, 2880706752978552111, 2592662186750279489, 2304610990641392660, 2016553513170531713, 1728490078856005436, 1440420990246210066, 1152346529747404571, 864266961272045762, 576182531727899722, 288093472365584869, 0], [0, 3697575639003659900, 8978482570546268147, 12128475826921969839, 13719046294445200487, 14495003517563244317, 14848219626772186954, 14969896768543055023, 14956898965334697212, 14861198662874117080, 14712291761456662246, 14527776458408734520, 14318618094079826492, 14091909870282031603, 13852391277859657434, 13603319579725305680, 13346989204187659097, 13085051799248736384, 12818719378696483257, 12548896709726326080, 12276269648496129501, 12001365345687419799, 11724594073432599189, 11446278793042019741, 11166676389740720584, 10885993144844843573, 10604396159585684457, 10322021893339264553, 10038982617387151434, 9755371344197786550, 9471265628930018954, 9186730527696490420, 8901820919046250744, 8616583340097052508, 8331057449511954644, 8045277201234521531, 7759271792304569295, 7473066432938006250, 7186682975824677394, 6900140433196941852, 6613455403885932192, 6326642427767875890, 6039714281317844429, 5752682225148507967, 5465556212208804380, 5178345063598366667, 4891056617604007895, 4603697856499155241, 4316275014801520694, 4028793672009709307, 3741258832298672461, 3453674993218344158, 3166046205087402200, 2878376122487762250, 2590668049031794109, 2302924976382883506, 2015149618352608503, 1727344440767936622, 1439511687694294750, 1151653404510982672, 863771458260877847, 575867555634047028, 287943258892585370, 0], [2420338925484048101223, 88992516397629084942635, 42527808371159475185464, 15509118903917505938498, 6187638568458312935360, 2803647798201902946320, 1418155163401273130719, 783578078127256981718, 464511049694315601531, 291401368021399086041, 191446050861929204036, 130680251961651785586, 92111439546357799536, 66720960597262638436, 49475184512546480080, 37440490125748991531, 28841832896053248124, 22569411391570087818, 17909036532156807152, 14389195499241956233, 11691402712648716041, 9596081887835910614, 7949023882294886139, 6640096719697198273, 5589437670295846900, 4738320285174489964, 4043004131211684222, 3470524312274334288, 2995764908425558807, 2599396119252487901, 2266401212002249042, 1985011878880648237, 1745930080619795012, 1541753291092349970, 1366545791579905887, 1215515947802999523, 1084771160857029863, 971130277836342588, 871978883451123348, 785156859109288859, 708870413799098615, 641622812596328821, 582159491794250603, 529424317707144628, 482524532110237974, 440702510009079678, 403312890655213310, 369803970036028380, 339702490850323708, 312601154745220547, 288148326260622025, 266039509444635220, 246010264540223255, 227830299495577789, 211298523798911545, 196238893650847544, 182496910310877629, 169936659524333668, 158438300732338287, 147895931425555856, 138215765400266024, 129314574492431639, 121118352131823909, 113561164188414485], [17962576996055079158, 17884186093766854753, 17696244884439595913, 17459051144437446902, 17200270090972787139, 16930870602072622742, 16655620259390636231, 16376844523895109420, 16095793716209749918, 15813194319027362082, 15529495337850441524, 15244988458506715206, 14959871064244006190, 14674281339077256892, 14388318834923014712, 14102057048481280140, 13815551398757635100, 13528844449853874093, 13241969425931982611, 12954952634903774911, 12667815175959695580, 12380574165831011974, 12093243634703709390, 11805835191008987596, 11518358521698129319, 11230821773564270669, 10943231847316641466, 10655594626818623092, 10367915159560655176, 10080197800045974528, 9792446324679354131, 9504664024549633890, 9216853780910870869, 8929018127010134189, 8641159299057141740, 8353279278495901729, 8065379827261221809, 7777462517341042097, 7489528755688864425, 7201579805317369604, 6913616803238852863, 6625640775788789710, 6337652651767109122, 6049653273751215254, 5761643407870667287, 5473623752282070427, 5185594944541384166, 4897557568037395636, 4609512157622899133, 4321459204557896618, 4033399160860895656, 3745332443149351571, 3457259436037864510, 3169180495152411884, 2881095949810283396, 2593006105408178396, 2304911245554873235, 2016811633979767508, 1728707516244308613, 1440599121279640479, 1152486662770715613, 864370340404460266, 576250340997317003, 288126839515546434], [322045353293345682022, 156080499967728600096, 74429940512432157617, 38739754318351418548, 22100619904245342160, 13610513500823039930, 8910068007378073786, 6124594160507901747, 4379167559537245596, 3233967566806355288, 2453265905605569345, 1903625998651226296, 1505908875779027330, 1211261377528960597, 988463618830754672, 816953241108071714, 682823766481801714, 576447348148114105, 491018065039279864, 421634296120389473, 364706191711423147, 317564441214217288, 278196688211670993, 245066659644324113, 216987959075328226, 193034643030206769, 172476960989876641, 154734574144250611, 139342086877766833, 125923365557031172, 114172204952405540, 103837631927821804, 94712632715536171, 86625432740783735, 79432697213339010, 73014189658622650, 67268546148295145, 62109909920442474, 57465234339696735, 53272108594301769, 49476994917132725, 46033791784413369, 42902656847405968, 40049037971788897, 37442871908409231, 35057918676898472, 32871206353325870, 30862566088388965, 29014241195082660, 27310557296859471, 25737643016319681, 24283192659687849, 22936263927272964, 21687104941630215, 20527005900051504, 19448171477965322, 18443610774963374, 17507042136831710, 16632810629731280, 15815816305916124, 15051451699423340, 14335547237195679, 13664323455820136, 13034349084264266], 376840435159488066, 12318833607491304022, 18455373143388023990, 18453269244322207988, 18453269244322207989, 17977998621275053739⟩
set_option maxRecDepth 100000 in
def SH1a_t8 : List TCell := [⟨0, 1844674407370955161, 7, 17962576996055079158, 16526317776126919521, 40⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16544446949890682280, 14723118380166865134, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14731431854087783988, 12892654027377046420, 31⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12897534197958503715, 11055129252265269637, 26⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11058273802142435846, 9214755054159138111, 21⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9216853780910870869, 7372950888651141024, 18⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7374350931867363627, 5530328047450859827, 15⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5531228435155519064, 3687192965378612032, 12⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3687718333099489031, 1843716147570007598, 9⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1843949689070415407, 1229167921566727069, 7⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229318063305023136, 819455191137541739, 5⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819552961012248751, 546307174384342065, 5⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546371360437189640, 364206550599871859, 5⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364248910711710416, 242805505936485836, 5⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242833557867392650, 161870676846349216, 5⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161889295419328720, 107914667029177482, 5⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107927043003856870, 71943543938702836, 5⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71951778491055334, 47962391976750539, 5⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47967874528468528, 31975307332982638, 5⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31978959238550478, 0, 5⟩]
set_option maxRecDepth 100000 in
def SH1a_a9 : ACell := ⟨564296855165337600, 648941658318045184, [0, 7487850726014439921, 12250881994446385107, 14753927578115292424, 16075208220427329265, 16820133244048048335, 17270834449060118628, 17560753531186422293, 17756925640401400908, 17895283091511920656, 17996257282884638806, 18072076748519903065, 18130389640565058832, 18176163430538328028, 18212731251923889101, 18242393699976222392, 18266778385585682100, 18287062090546584587, 18304112170783729463, 18318578972312805182, 18330957675894722349, 18341630571787031921, 18350896516476931813, 18358991817676356266, 18366105277971288328, 18372389188645249659, 18377967471106478451, 18382941779966709075, 18387396129902548347, 18391400440115669377, 18395013276003438871, 18398283989045462487, 18401254401083156931, 18403960140449168077, 18406431709740274459, 18408695345048347029, 18410773711886986648, 18412686472313769520, 18414450749766879281, 18416081512152048415, 18417591889194715295, 18418993436629908592, 18420296357162337887, 18421509686090614127, 18422641447905169892, 18423698788930478109, 18424688090107576959, 18425615063241975234, 18426484833428908184, 18427302009877828878, 18428070746964350724, 18428794797020151338, 18429477556113795502, 18430122103865746186, 18430731238169405989, 18431307505549327950, 18431853227771806903, 18432370525227196405, 18432861337523739500, 18433327441666454166, 18433770468139268224, 18434191915162213210, 18434593161356492285, 18434975477017358998], [17748083322347600505, 17590150401149055868, 17377037216958525808, 17135145994811993794, 16877634994102828444, 16611025430453150795, 16338748172154285770, 16062735108756824132, 15784142825866217938, 15503700861191881791, 15221890037386614500, 14939039193823426116, 14655380393804331954, 14371081859838459041, 14086268393529794250, 13801034468387223229, 13515452875507624383, 13229580582787484384, 12943462798200546729, 12657135846071171265, 12370629240931425348, 12083967207832383327, 11797169813727504976, 11510253821003719911, 11223233339477874453, 10936120330169726416, 10648924998661165677, 10361656105234382745, 10074321211599721591, 9786926878819203903, 9499478827314316558, 9211982067159486432, 8924441004898346337, 8636859531668885790, 8349241096341202908, 8061588766556731937, 7773905279939072609, 7486193087272871315, 7198454389081798465, 6910691166752736869, 6622905209131160132, 6335098135337758817, 6047271414417779900, 5759426382324093093, 5471564256646481416, 5183686149428339861, 4895793078354221141, 4607885976544683661, 4319965701156492316, 4032033040954692245, 3744088722997079556, 3456133418550073014, 3168167748337106958, 2880192287205748356, 2592207568287253429, 2304214086711789862, 2016212302933710342, 1728202645713789096, 1440185514798994579, 1152161283334980123, 864130300041875515, 576092891180028815, 288049362328974097, 0], [0, 2944464678296002312, 7754697329284432355, 11062845534071848028, 12914141158490365796, 13899115399603951280, 14401303454939245464, 14627652198783382319, 14689213565985459685, 14647759793060841439, 14539201648520652496, 14385328100082800880, 14199882635340908698, 13991837281247210484, 13767229173800746359, 13530230317685978447, 13283792444766607184, 13030047956983951200, 12770566249713629851, 12506521735163221136, 12238806499222668059, 11968107394116754092, 11694959780339755833, 11419785627707244526, 11142920946860024561, 10864635819767587328, 10585149217017875144, 10304640090610313034, 10023255770812294479, 9741118387802010679, 9458329829766027497, 9174975605152864368, 8891127876340723296, 8606847861043264841, 8322187747109542125, 8037192229794548685, 7751899753902234770, 7466343523566980263, 7180552327856045732, 6894551219453221681, 6608362075438497925, 6322004062907093256, 6035494027366989414, 5748846818148953695, 5462075562187068249, 5175191895281748163, 4888206158192897821, 4601127563517190086, 4313964338196722838, 4026723845622966053, 3739412690591438579, 3452036809791682058, 3164601550055049821, 2877111736207254379, 2589571730066078273, 2301985481873470788, 2014356575244648662, 1726688266546259403, 1438983519474366819, 1151245035485562717, 863475280636553494, 575676509305619988, 287850785200579473, 0], [0, 55419468220260341679910, 36925968014118649992147, 16008763912780923894195, 6988063415134197830796, 3328920853916014232707, 1735227083380762112949, 977394409422242877645, 586975840757637342503, 371607201051875207875, 245771811020330483351, 168603565905338287172, 119299800763334128443, 86675970987141589688, 64427405262879899841, 48851056756448764777, 37692377480166771269, 29534650440549687931, 23462389936514342203, 18869094410785499027, 15343906247315615574, 12602863068337704993, 10446113972348618496, 8730669260181721295, 7352673952807408502, 6235652512916888002, 5322574718263328763, 4570413121300116635, 3946353461770069786, 3425119307486745927, 2987058959071231639, 2616761039099339011, 2302041476567795423, 2033194522211382915, 1802433572593055948, 1603469879324314640, 1431192411986250695, 1281422616810192614, 1150725114172757020, 1036260520953395189, 935670242602604441, 846985707111150969, 768556416490757082, 698992581950769884, 637119132982273719, 581938650390763667, 532601341190814826, 488380600610564461, 448653030144949395, 412882027320910971, 380604252024982428, 351418420144844229, 324975988414379766, 300973382546386166, 279145489835487207, 259260191813807577, 241113755570199844, 224526936530292748, 209341672773648446, 195418272822189157, 182633016418419524, 170876102013122277, 160049886193919172, 150067369651366210], [17891076288222686391, 17821726798424173322, 17648689847604778602, 17422841454586898053, 17171761466698221565, 16907681415632324881, 16636254144733578979, 16360333363851416992, 16081485419865878665, 15800632540351518919, 15518349834933490428, 15235013278578981212, 14950878471853519738, 14666124979671682767, 14380882513982342140, 14095247040684700863, 13809291044101772252, 13523070272049471149, 13236628288981551245, 12949999623303609739, 12663211989261493059, 12376287885343748647, 12089245763791917044, 11802100899492673586, 11514866044551047697, 11227551927689771381, 10940167639700038639, 10652720934126116907, 10365218464136806623, 10077665970826182142, 9790068434166829625, 9502430194972626007, 9214755054159138115, 8927046354079193480, 8639307045596625062, 8351539743730638928, 8063746774078565620, 7775930211750795828, 7488091914189141652, 7200233548960371795, 6912356617399634102, 6624462474808778316, 6336552347781032882, 6048627349117721841, 5760688490718454405, 5472736694758727757, 5184772803414530004, 4896797587349534382, 4608811753144691246, 4320815949820783408, 4032810774580510489, 3744796777876886189, 3456774467898361017, 3168744314547481265, 2880706752978552115, 2592662186750279493, 2304610990641392664, 2016553513170531717, 1728490078856005440, 1440420990246210070, 1152346529747404575, 864266961272045766, 576182531727899726, 288093472365584873], [302654980934015113110, 165686977157255831123, 85750264771568431751, 46791410709409123576, 27444452692218012273, 17193429191767780753, 11381817413699194776, 7883329133261882300, 5667147061327545204, 4201679019501072314, 3196851207880675031, 2486302499698916129, 1970393163214038611, 1587147985937806680, 1296725309463225747, 1072759140386201332, 897348923453795135, 758062096473467631, 646086746610809616, 555062348552757942, 480321728259209167, 418388855571158159, 366639514079797279, 323067874984687878, 286123267373382401, 254594304240309008, 227525477600458353, 204156351177294353, 183876699441695593, 166193044790179826, 150703439704793923, 137078279746963139, 125045573933115025, 114379541780443592, 104891715919611023, 96423948110473497, 88842872952766196, 82035496498721841, 75905659229278959, 70371183305373048, 65361558802905032, 60816057100720622, 56682184772163090, 52914410416633166, 49473111431914586, 46323698913958768, 43435887515079785, 40783083810985549, 38341871979762522, 36091579724138400, 34013910629528166, 32092631739351342, 30313307194187726, 28663070436025198, 27130428810498622, 25705095476192946, 24377844403314013, 23140384955346340, 21985253128913921, 20905717004313787, 19895694352189144, 18949680666514527, 18062686163219547, 17230180507586176], 454033811624065410, 12906315100109035522, 18458155167752790294, 18455373143388023989, 18455373143388023990, 17908742913161572531⟩
set_option maxRecDepth 100000 in
def SH1a_t9 : List TCell := [⟨0, 1844674407370955161, 7, 17891076288222686391, 16502663172087771177, 44⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16526317776126919525, 14712167987750953574, 40⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14723118380166865138, 12886213109656256549, 34⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12892654027377046424, 11050975948694382181, 28⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11055129252265269641, 9211982067159486432, 23⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9214755054159138115, 7371100673098296111, 20⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7372950888651141028, 5529137994465393749, 16⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5530328047450859831, 3686498520467043449, 13⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3687192965378612036, 1843407427210331791, 10⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1843716147570007602, 1228969444699759081, 7⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1229167921566727073, 819325944880260661, 6⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819455191137541743, 546222323492881302, 5⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546307174384342069, 364150552323812186, 5⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364206550599871863, 242768422369145088, 5⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242805505936485840, 161846063769073893, 5⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161870676846349220, 107898306420762338, 5⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107914667029177486, 71932658138138269, 5⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71943543938702840, 47955144224462882, 5⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47962391976750543, 31970479632770670, 5⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31975307332982642, 0, 5⟩]
set_option maxRecDepth 100000 in
def SH1a_a10 : ACell := ⟨648941658318045184, 737869762948382065, [0, 6711857555244676956, 11356628082767398416, 14032191867016573068, 15537164968607777998, 16419701927435080510, 16966912471170864682, 17324537873739347870, 17569124493007007043, 17742925456757369654, 17870457000754081388, 17966606142234874949, 18040783559440490074, 18099151065515020762, 18145869156406577243, 18183823732317552592, 18215064624949499347, 18241078698355343200, 18262964794451117544, 18281548672344055575, 18297460261485264989, 18311186662703685439, 18323109193715118939, 18333529724420215409, 18342689689919860923, 18350784012769151195, 18357971430959030965, 18364382251933255376, 18370124238991877478, 18375287126042739343, 18379946113534599700, 18384164599662527166, 18387996331919399834, 18391487115236647777, 18394676178012784637, 18397597272052427963, 18400279563971866551, 18402748362007494882, 18405025712028703514, 18407130888951768095, 18409080803999019301, 18410890343863895607, 18412572654477880037, 18414139379475366699, 18415600861430458263, 18416966312357451887, 18418243958721429872, 18419441165219729634, 18420564540810814041, 18421620029839873507, 18422612990606467445, 18423548263312578961, 18424430228999442124, 18425262860812718827, 18426049768715789812, 18426794238590448803, 18427499266515546812, 18428167588891096856, 18428801708973216655, 18429403920300218656, 18429976327419069727, 18430520864261851524, 18431039310471745313, 18431533305935808365], [17669328582770312069, 17525141585303893067, 17324771094567497510, 17092671336993719825, 16842430862173328953, 16581278887047813746, 16313191001034836862, 16040470215591699497, 15764521615396898331, 15486243184672518057, 15206232370125550372, 14924900633625747663, 14642539889844654311, 14359362621220123902, 14075526980120184186, 13791153000891013435, 13506333367435568963, 13221140744791366345, 12935632883149711395, 12649856242475115201, 12363848613015996502, 12077641040777746197, 11791259263241479282, 11504724794331125814, 11218055754423812938, 10931267512495950862, 10644373188097502017, 10357384047523662662, 10070309819267301336, 9783158947274523358, 9495938795830869027, 9208655816506223071, 8921315685097797868, 8633923414669699430, 8346483449412731564, 8058999743011925712, 7771475824421682967, 7483914853344923955, 7196319667246705460, 6908692821370440515, 6621036622941191995, 6333353160516991176, 6045644329271930333, 5757911852853477763, 5470157302343167196, 5182382112758492250, 4894587597459858025, 4606774960766224800, 4318945309033838382, 4031099660412000330, 3743238953456477078, 3455364054753527133, 3167475765684565828, 2879574828442330434, 2591661931393367909, 2303737713868190321, 2015802770449081959, 1727857654815934760, 1439902883202339259, 1151938937507225319, 863966268101431872, 575985296363524589, 287996416974839791, 0], [0, 2365796881143577646, 6663907271548823670, 10006969648308066408, 12064126130073065331, 13245209593199572432, 13898911769234859062, 14236775873396090000, 14380143948062541653, 14399404082614388993, 14336643657314931106, 14217909386693674605, 14059868926801956564, 13873521696404768895, 13666330949245234788, 13443488084134674801, 13208685334565573291, 12964601414297968032, 12713214692842423218, 12456009939213734654, 12194117749318766324, 11928410422979515575, 11659569075335636814, 11388131382872266198, 11114526062274874993, 10839098112342569054, 10562127528602316566, 10283843341566845719, 10004434261766653463, 9724056833316554384, 9442841737880516713, 9160898711365902159, 8878320410078561271, 8595185474153361986, 8311560972423107636, 8027504366845026330, 7743065100968357345, 7458285892126652000, 7173203788592709678, 6887851039100746123, 6602255811684709541, 6316442790820157485, 6030433675752041533, 5744247598177870093, 5457901473794372928, 5171410299354096819, 4884787404628733453, 4598044666897745051, 4311192694167821024, 4024240982200204623, 3737198049517325972, 3450071553830083091, 3162868392735902405, 2875594791056928516, 2588256376795116096, 2300858247359183820, 2013405027453589400, 1725900919801003656, 1438349749688535299, 1150755004177264637, 863119866688931736, 575447247578422158, 287739811212387731, 0], [0, 30704587375703773738785, 29117337585776479527746, 15267203626083436501498, 7404913749646227199335, 3749501657758169035335, 2029180169852547893778, 1171178194657726016772, 715136299778454243391, 458108028558730555865, 305607213624853388285, 211018777202817876035, 150061932254688032351, 109456493370295524299, 81617544599755417447, 62044008917837092750, 47972855514861486746, 37656227094161052248, 29958437559977314885, 24123656197346912604, 19637891341698858375, 16144735430461608920, 13392646324885886675, 11201213431490241783, 9439126009946992797, 8009512352768943914, 6840014705321313291, 5875962944118462462, 5075610344635802330, 4406763154166000389, 3844365999574277016, 3368751666986265806, 2964358500034976830, 2618780815384872790, 2322059097857191945, 2066144630491354720, 1844492257862162191, 1651748133718048923, 1483508488307883229, 1336131930470181138, 1206592415888511228, 1092363332192049202, 991325559182642047, 901694123340267695, 821959363809380264, 750839491143444743, 687242141242101381, 630233070046870522, 579010546280876059, 532884313564599100, 491258234210832829, 453615912955682001, 419508743163729161, 388545930579532618, 360386137911223033, 334730463015067124, 311316518433584105, 289913423744090020, 270317557062630903, 252348940013939445, 235848152984349974, 220673695657064567, 206699722573080766, 193814095459678660], [17809213509434745111, 17748083322347600509, 17590150401149055872, 17377037216958525812, 17135145994811993798, 16877634994102828448, 16611025430453150799, 16338748172154285774, 16062735108756824136, 15784142825866217942, 15503700861191881795, 15221890037386614504, 14939039193823426120, 14655380393804331958, 14371081859838459045, 14086268393529794254, 13801034468387223233, 13515452875507624387, 13229580582787484388, 12943462798200546733, 12657135846071171269, 12370629240931425352, 12083967207832383331, 11797169813727504980, 11510253821003719915, 11223233339477874457, 10936120330169726420, 10648924998661165681, 10361656105234382749, 10074321211599721595, 9786926878819203907, 9499478827314316562, 9211982067159486436, 8924441004898346341, 8636859531668885794, 8349241096341202912, 8061588766556731941, 7773905279939072613, 7486193087272871319, 7198454389081798469, 6910691166752736873, 6622905209131160136, 6335098135337758821, 6047271414417779904, 5759426382324093097, 5471564256646481420, 5183686149428339865, 4895793078354221145, 4607885976544683665, 4319965701156492320, 4032033040954692249, 3744088722997079560, 3456133418550073018, 3168167748337106962, 2880192287205748360, 2592207568287253433, 2304214086711789866, 2016212302933710346, 1728202645713789100, 1440185514798994583, 1152161283334980127, 864130300041875519, 576092891180028819, 288049362328974101], [288270720346940611644, 174554304729301239904, 97562993972706425440, 55873734190680442140, 33764329852222271784, 21558922313925778790, 14453172856956764060, 10098403974923451827, 7305004638369866511, 5441007405938743861, 4154248075788404684, 3239625366793406019, 2572864403020108740, 2075972319646010315, 1698455613860624619, 1406709893009422781, 1177815126215300006, 995792087220993982, 849279198086814927, 730053674821407495, 632068177674071146, 550809988425941022, 482866519173022330, 425625532265015691, 377064968113890506, 335603410471489349, 299992239365987875, 269236866216600541, 242538534249280860, 219250845937431466, 198846961104087312, 180894611750628534, 165036901955398755, 150977430555661057, 138468673213127905, 127302843001170220, 117304650858124675, 108325533383505056, 100239022038829229, 92937006234447475, 86326700958447752, 80328173098553659, 74872313369502391, 69899165610097273, 65356544192754941, 61198884874934666, 57386285701430005, 53883703339872172, 50660277093949827, 47688758234844517, 44945026556208138, 42407679445347283, 40057681466345694, 37878064617635223, 35853671170965513, 33970932409013415, 32217677723607275, 30582969469322122, 29056959730110889, 27630765782856320, 26296361557534263, 25046482819964477, 23874544156568287, 22774566134518476], 538832283983708546, 13470807099592710678, 18461495570728065070, 18458155167752790293, 18458155167752790294, 17829440665527068449⟩
set_option maxRecDepth 100000 in
def SH1a_t10 : List TCell := [⟨0, 1844674407370955161, 7, 17809213509434745111, 16474720430888912013, 50⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16502663172087771181, 14699083250964182506, 45⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14712167987750953578, 12878497737130244008, 38⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12886213109656256553, 11045996228510869800, 31⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11050975948694382185, 9208655816506223071, 25⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9211982067159486436, 7368880735685276637, 21⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7371100673098296115, 5527709907654266138, 17⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5529137994465393753, 3685665082512720150, 14⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3686498520467043453, 1843036887894880705, 10⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1843407427210331795, 1228731219335473449, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1228969444699759085, 819170812782051829, 6⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819325944880260665, 546120477572750389, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546222323492881306, 364083337639653460, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364150552323812190, 242723910841904851, 5⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242768422369145092, 161816520545508649, 5⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161846063769073897, 107878668655708234, 5⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107898306420762342, 71919591814537116, 5⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71932658138138273, 47946444677015967, 5⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47955144224462886, 31964684894817906, 5⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31970479632770674, 0, 5⟩]
def SH1a_L : List (ACell × List TCell) := [(SH1a_a0, SH1a_t0), (SH1a_a1, SH1a_t1), (SH1a_a2, SH1a_t2), (SH1a_a3, SH1a_t3), (SH1a_a4, SH1a_t4), (SH1a_a5, SH1a_t5), (SH1a_a6, SH1a_t6), (SH1a_a7, SH1a_t7), (SH1a_a8, SH1a_t8), (SH1a_a9, SH1a_t9), (SH1a_a10, SH1a_t10)]

set_option maxRecDepth 100000 in
theorem SH1a_pre0 : cellPre SH1a_a0 SH1a_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre1 : cellPre SH1a_a1 SH1a_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre2 : cellPre SH1a_a2 SH1a_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre3 : cellPre SH1a_a3 SH1a_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre4 : cellPre SH1a_a4 SH1a_t4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre5 : cellPre SH1a_a5 SH1a_t5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre6 : cellPre SH1a_a6 SH1a_t6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre7 : cellPre SH1a_a7 SH1a_t7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre8 : cellPre SH1a_a8 SH1a_t8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre9 : cellPre SH1a_a9 SH1a_t9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_pre10 : cellPre SH1a_a10 SH1a_t10 = true := by decide +kernel
def SH1a_S0_0 : List (ACell × List TCell) := [(SH1a_a0, SH1a_t0)]
def SH1a_S0_1 : List (ACell × List TCell) := [(SH1a_a1, SH1a_t1)]
def SH1a_S0_2 : List (ACell × List TCell) := [(SH1a_a2, SH1a_t2)]
def SH1a_S0_3 : List (ACell × List TCell) := [(SH1a_a3, SH1a_t3)]
def SH1a_S0_4 : List (ACell × List TCell) := [(SH1a_a4, SH1a_t4)]
def SH1a_S0_5 : List (ACell × List TCell) := [(SH1a_a5, SH1a_t5)]
def SH1a_S0_6 : List (ACell × List TCell) := [(SH1a_a6, SH1a_t6)]
def SH1a_S0_7 : List (ACell × List TCell) := [(SH1a_a7, SH1a_t7)]
def SH1a_S0_8 : List (ACell × List TCell) := [(SH1a_a8, SH1a_t8)]
def SH1a_S0_9 : List (ACell × List TCell) := [(SH1a_a9, SH1a_t9)]
def SH1a_S0_10 : List (ACell × List TCell) := [(SH1a_a10, SH1a_t10)]
theorem SH1a_split0 : SH1a_L = SH1a_S0_0 ++ SH1a_S0_1 ++ SH1a_S0_2 ++ SH1a_S0_3 ++ SH1a_S0_4 ++ SH1a_S0_5 ++ SH1a_S0_6 ++ SH1a_S0_7 ++ SH1a_S0_8 ++ SH1a_S0_9 ++ SH1a_S0_10 := rfl
set_option maxRecDepth 100000 in
theorem SH1a_c0_0 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_1 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_2 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_3 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_3) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_4 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_4) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_5 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_5) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_6 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_6) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_7 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_7) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_8 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_8) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_9 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_9) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c0_10 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S0_10) zc zs 10 0 c s) = true := by decide +kernel
def SH1a_S10_0 : List (ACell × List TCell) := [(SH1a_a0, SH1a_t0), (SH1a_a1, SH1a_t1), (SH1a_a2, SH1a_t2), (SH1a_a3, SH1a_t3), (SH1a_a4, SH1a_t4)]
def SH1a_S10_1 : List (ACell × List TCell) := [(SH1a_a5, SH1a_t5), (SH1a_a6, SH1a_t6), (SH1a_a7, SH1a_t7), (SH1a_a8, SH1a_t8)]
def SH1a_S10_2 : List (ACell × List TCell) := [(SH1a_a9, SH1a_t9), (SH1a_a10, SH1a_t10)]
theorem SH1a_split10 : SH1a_L = SH1a_S10_0 ++ SH1a_S10_1 ++ SH1a_S10_2 := rfl
set_option maxRecDepth 100000 in
theorem SH1a_c10_0 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c10_1 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S10_1) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c10_2 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S10_2) zc zs 10 10 c s) = true := by decide +kernel
def SH1a_S20_0 : List (ACell × List TCell) := [(SH1a_a0, SH1a_t0), (SH1a_a1, SH1a_t1), (SH1a_a2, SH1a_t2), (SH1a_a3, SH1a_t3), (SH1a_a4, SH1a_t4), (SH1a_a5, SH1a_t5), (SH1a_a6, SH1a_t6), (SH1a_a7, SH1a_t7), (SH1a_a8, SH1a_t8)]
def SH1a_S20_1 : List (ACell × List TCell) := [(SH1a_a9, SH1a_t9), (SH1a_a10, SH1a_t10)]
theorem SH1a_split20 : SH1a_L = SH1a_S20_0 ++ SH1a_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH1a_c20_0 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_c20_1 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH1a_S30_0 : List (ACell × List TCell) := [(SH1a_a0, SH1a_t0), (SH1a_a1, SH1a_t1), (SH1a_a2, SH1a_t2), (SH1a_a3, SH1a_t3), (SH1a_a4, SH1a_t4), (SH1a_a5, SH1a_t5), (SH1a_a6, SH1a_t6), (SH1a_a7, SH1a_t7), (SH1a_a8, SH1a_t8), (SH1a_a9, SH1a_t9), (SH1a_a10, SH1a_t10)]
theorem SH1a_split30 : SH1a_L = SH1a_S30_0 := rfl
set_option maxRecDepth 100000 in
theorem SH1a_c30_0 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S30_0) zc zs 10 30 c s) = true := by decide +kernel
def SH1a_S40_0 : List (ACell × List TCell) := [(SH1a_a0, SH1a_t0), (SH1a_a1, SH1a_t1), (SH1a_a2, SH1a_t2), (SH1a_a3, SH1a_t3), (SH1a_a4, SH1a_t4), (SH1a_a5, SH1a_t5), (SH1a_a6, SH1a_t6), (SH1a_a7, SH1a_t7), (SH1a_a8, SH1a_t8), (SH1a_a9, SH1a_t9), (SH1a_a10, SH1a_t10)]
theorem SH1a_split40 : SH1a_L = SH1a_S40_0 := rfl
set_option maxRecDepth 100000 in
theorem SH1a_c40_0 : (match rot SH1a_z0c SH1a_z0s SH1a_z0c SH1a_z0s, zpow SH1a_z0c SH1a_z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1a_S40_0) zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_gm : (SH1a_L.all fun x => x.2.all fun t => decide (t.G ≤ 50)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1a_cov : aCover 0 737869762948382065 SH1a_L = true := by decide +kernel

theorem SH1a_preAll : ∀ x ∈ SH1a_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH1a_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SH1a_pre0
  · exact SH1a_pre1
  · exact SH1a_pre2
  · exact SH1a_pre3
  · exact SH1a_pre4
  · exact SH1a_pre5
  · exact SH1a_pre6
  · exact SH1a_pre7
  · exact SH1a_pre8
  · exact SH1a_pre9
  · exact SH1a_pre10

theorem SH1a_gmAll : ∀ x ∈ SH1a_L, ∀ t ∈ x.2, t.G ≤ 50 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH1a_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH1a_cenAll : ∀ x ∈ SH1a_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 50 := SH1a_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) by omega) with h | h | h | h | h
  · rw [SH1a_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_0 10 0 SH1a_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_1 10 0 SH1a_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_2 10 0 SH1a_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_3 10 0 SH1a_c0_3 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_4 10 0 SH1a_c0_4 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_5 10 0 SH1a_c0_5 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_6 10 0 SH1a_c0_6 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_7 10 0 SH1a_c0_7 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_8 10 0 SH1a_c0_8 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_9 10 0 SH1a_c0_9 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S0_10 10 0 SH1a_c0_10 x hx t ht g (by omega) (by omega) hg
  · rw [SH1a_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S10_0 10 10 SH1a_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S10_1 10 10 SH1a_c10_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S10_2 10 10 SH1a_c10_2 x hx t ht g (by omega) (by omega) hg
  · rw [SH1a_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S20_0 10 20 SH1a_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S20_1 10 20 SH1a_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH1a_split30] at hx
    exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S30_0 10 30 SH1a_c30_0 x hx t ht g (by omega) (by omega) hg
  · rw [SH1a_split40] at hx
    exact slice_range_sound SH1a_z0c SH1a_z0s SH1a_base_cos SH1a_base_sin SH1a_S40_0 10 40 SH1a_c40_0 x hx t ht g (by omega) (by omega) hg

theorem SH1a_cover : WDB234SI.CellsCover (0) (1 / 25) :=
  cover_of_kernel2 SH1a_L 0 737869762948382065 (0) (1 / 25) (by norm_num [vz, D]) (by norm_num [vz, D]) SH1a_preAll SH1a_cenAll SH1a_cov

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def SH1b_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH1b_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH1b_base_sin : (SH1b_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH1b_z0s).lo) (vz (SH1b_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH1b_z0s, vz, D]; norm_num) (by simp only [SH1b_z0s, vz, D]; norm_num)
  exact h
lemma SH1b_base_cos : (SH1b_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH1b_z0c).lo) (vz (SH1b_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH1b_z0c, vz, D]; norm_num) (by simp only [SH1b_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH1b_a0 : ACell := ⟨737869762948382064, 848550297759383552, [0, 5932951197629189706, 10365982631709803193, 13166122254761169618, 14856631009880693472, 15895955228097291126, 16560632219515414351, 17004096681214013130, 17311738498339206049, 17532569907035213613, 17695816619597796853, 17819579273266538632, 17915469225581498532, 17991174764210344015, 18051932481392768039, 18101399876208644712, 18142189337003503998, 18176204419153101585, 18204857215465786726, 18229212231787524808, 18250083686873310346, 18268102613623390518, 18283763966683940618, 18297460237025335786, 18309505799184026650, 18320154789818319154, 18329614403321256771, 18338054895515523892, 18345617192438249261, 18352418736058077069, 18358558017697423013, 18364118124598227876, 18369169537206668323, 18373772352422723699, 18377978063349465901, 18381830993667415404, 18385369461034725114, 18388626726385422819, 18391631772933622519, 18394409948873821377, 18396983500331483026, 18399372015444347298, 18401592796095179930, 18403661170444214391, 18405590756784153742, 18407393687184399307, 18409080797771442686, 18410661791209406407, 18412145375923164635, 18413539385788959095, 18414850883360036778, 18416086249163767103, 18417251259175772516, 18418351152225456052, 18419390688799995418, 18420374202477867638, 18421305645028376325, 18422188626052624811, 18423026447907656976, 18423822136544068046, 18424578468794248095, 18425297996570317723, 18425983068365122187, 18426635848394233228], [17570083940060815869, 17440411929157044532, 17254752026095149760, 17034724797759626209, 16793840077006474195, 16539906576581089460, 16277461176994134061, 16009229948574135506, 15736918204384519776, 15461635205223297190, 15184128494474170706, 14904917863407677928, 14624374794378079682, 14342771237764813885, 14060310530557417298, 13777147568503722897, 13493402313138675244, 13209169049563327741, 12924522866579089729, 12639524279466992566, 12354222584929980940, 12068658334219249655, 11782865182345959433, 11496871288885591414, 11210700391848608998, 10924372640012063023, 10637905244612205926, 10351312994410548584, 10064608666335378039, 9777803355530855303, 9490906742640475608, 9203927311792966567, 8916872529560868838, 8629748992792117744, 8342562551441874247, 8055318411193464420, 7768021219638509797, 7480675139004687072, 7193283907815353555, 6905850893394921908, 6618379136765253257, 6330871391187615261, 6043330155374074745, 5755757702208108258, 5468156103666503784, 5180527252515485997, 4892872881257421642, 4605194578725804553, 4317493804661865503, 4029771902553270547, 3742030110971736248, 3454269573610240541, 3166491348190444979, 2878696414385850726, 2590885680885191345, 2303059991702898649, 2015220131828580374, 1727366832294846340, 1439500774732127053, 1151622595470029408, 863732889237008887, 575832212503492767, 287921086507887579, 0], [0, 1848559973098656790, 5552020898803588481, 8809825795069400962, 11030443876052418774, 12413708952709094987, 13241249961247009214, 13714988940061105283, 13961894741300948148, 14059996798340262954, 14057801002466674600, 13986161510048793619, 13865222850102541875, 13708481566202660959, 13525202762003567650, 13321890688506012999, 13103205480795080822, 12872548355679301110, 12632443699316360053, 12384793862202149954, 12131052427888533245, 11872344191094075062, 11609549632443596885, 11343365317876025404, 11074347701925009747, 10802945314926225534, 10529522703964608907, 10254378442290878182, 9977758819636419690, 9699868351432253435, 9420877919990413547, 9140931135235824368, 8860149344215668340, 8578635606108401774, 8296477868663581038, 8013751523396295227, 7730521473937143969, 7446843820218114995, 7162767237532050582, 6878334111738725232, 6593581478439998671, 6308541803688175951, 6023243635913830558, 5737712152669712046, 5451969621050539590, 5166035786941937540, 4879928205334879227, 4593662521634044601, 4307252712052843320, 4020711289720583982, 3734049481948861998, 3447277383153498665, 3160404087157943528, 2873437801977123204, 2586385949668493506, 2299255253416914307, 2012051813674072625, 1724781174887382875, 1437448384116332610, 1150058042637114664, 862614351471866717, 575121151641105086, 287581959822282674, 0], [0, 16551331394048275695173, 22782444102871694967619, 14427111431604386473381, 7814268674136080351753, 4229365732546605299816, 2387190295501776099885, 1416664901033089648103, 881780559827341853836, 572653753337594646611, 385900374864773610811, 268504792297529724092, 192074399820774688660, 140755643336307276574, 105349393369412907518, 80328577246189251029, 62266612434875687032, 48978418300206506669, 39034811376972300722, 31479384037852875903, 25658726496964877378, 21117970400324261836, 17534997950697395711, 14678106189808373870, 12378223558303259606, 10510344095611845620, 8980912806270988253, 7719121661190007631, 6670817690990139654, 5794182475354225956, 5056629973625345302, 4432553404522257472, 3901671131537846613, 3447800034162683354, 3057937264856910425, 2721566738158518534, 2430130958750272100, 2176625589750583173, 1955285913979084838, 1761342647512418183, 1590830492917692619, 1440437088775377127, 1307383113267444384, 1189326570791813467, 1084285966887459617, 990578323214076546, 906768917719221013, 831630338798352905, 764108976166015728, 703297478761115451, 648412023022023813, 598773476597533215, 553791730251403341, 512952617208564821, 475806954094509095, 441961328178747429, 411070327335013392, 382829966153628644, 356972107183936325, 333259712807893867, 311482792652219945, 291454935213346541, 273010331649357243, 256001215389032186], [17723625807779683007, 17669328582770312074, 17525141585303893072, 17324771094567497515, 17092671336993719830, 16842430862173328958, 16581278887047813750, 16313191001034836867, 16040470215591699501, 15764521615396898336, 15486243184672518061, 15206232370125550376, 14924900633625747667, 14642539889844654316, 14359362621220123906, 14075526980120184190, 13791153000891013439, 13506333367435568967, 13221140744791366349, 12935632883149711399, 12649856242475115205, 12363848613015996506, 12077641040777746201, 11791259263241479286, 11504724794331125819, 11218055754423812943, 10931267512495950866, 10644373188097502021, 10357384047523662666, 10070309819267301340, 9783158947274523362, 9495938795830869031, 9208655816506223075, 8921315685097797872, 8633923414669699434, 8346483449412731568, 8058999743011925716, 7771475824421682971, 7483914853344923959, 7196319667246705464, 6908692821370440519, 6621036622941191999, 6333353160516991180, 6045644329271930337, 5757911852853477767, 5470157302343167201, 5182382112758492255, 4894587597459858029, 4606774960766224804, 4318945309033838386, 4031099660412000334, 3743238953456477082, 3455364054753527137, 3167475765684565832, 2879574828442330438, 2591661931393367913, 2303737713868190325, 2015802770449081963, 1727857654815934764, 1439902883202339263, 1151938937507225323, 863966268101431876, 575985296363524593, 287996416974839795], [257414370085299073627, 171617631176075844624, 104191033461592734177, 63154092189610277994, 39606853253146739203, 25917758910949495991, 17667985589514856023, 12490290761244984951, 9112334821242405057, 6830182167404024555, 5240041687523612187, 4101675355940955603, 3267149213220405778, 2642454110834932223, 2166123279436011396, 1796923534824009906, 1506549100771576150, 1275160276933351374, 1088587543215817999, 936537245056732477, 811414758516854828, 707537129977788456, 620596593968661361, 547288851027009111, 485051497707709720, 431877324629298199, 386179283596704753, 346691622041034379, 312396669409871154, 282470041945206366, 256239224357741892, 233151971462486116, 212751991333968450, 194660078820804967, 178559365058572193, 164183701342302298, 151308448696957818, 139743127664827339, 129325516673576565, 119916885985327495, 111398127509020392, 103666595623603339, 96633515538174554, 90221847140272426, 84364516308116845, 79002944146020824, 74085818908557045, 69568066516395251, 65409984284963535, 61576509347808841, 58036598682894097, 54762701962831706, 51730311893753801, 48917579469615380, 46304983793677038, 43875047918611115, 41612093618209046, 39502029195144374, 37532165404166561, 35691055370678395, 33968355044330983, 32354701272664082, 30841605032178321, 29421357730588628], 614891469123651721, 14113224261161822210, 18466250418771158914, 18461495570728065069, 18461495570728065070, 17746520537370872265⟩
set_option maxRecDepth 100000 in
def SH1b_t0 : List TCell := [⟨0, 1844674407370955161, 7, 17723625807779683007, 16435767403073435052, 58⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16474720430888912017, 14680575804562341701, 51⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14699083250964182510, 12867549620308001156, 43⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12878497737130244012, 11038921402551553427, 34⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11045996228510869804, 9203927311792966567, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9208655816506223075, 7365723868225667544, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7368880735685276641, 5525678661731697033, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5527709907654266142, 3684479468129684604, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3685665082512720154, 1842509720186267489, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1843036887894880709, 1228392285830704588, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1228731219335473453, 818950095900555836, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 819170812782051833, 545975572965812362, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 546120477572750393, 363987705091078032, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 364083337639653464, 242660579888558816, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242723910841904855, 161774486353853368, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161816520545508653, 107850727926912185, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107878668655708238, 71901000947557157, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71919591814537120, 47934066882493649, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47946444677015971, 31956440084705601, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31964684894817910, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a1 : ACell := ⟨848550297759383552, 975833062325616640, [0, 5225414171730770638, 9382374173333269474, 12233868627482448038, 14080280424085644679, 15274525576473416576, 16065587370664774588, 16606398317799395281, 16988096002847847361, 17265529381290066019, 17472527519219554383, 17630566655796049164, 17753681811430396680, 17851299541123479873, 17929912486835209349, 17994095948567463534, 18047141447709868907, 18091461579075894456, 18128854820802795155, 18160682521850654687, 18187989566753978556, 18211588158069484705, 18232116975542586943, 18250083599651466082, 18265895370679832781, 18279882133220131484, 18292313205362874818, 18303410182888907090, 18313356702703335412, 18322305960769279054, 18330386554028751953, 18337707058828431059, 18344359647893928647, 18350422969249692664, 18355964453887193061, 18361042177843456251, 18365706374158253442, 18370000667817753528, 18373963090091196867, 18377626916091735446, 18381021359851065878, 18384172153905167179, 18387102034776576247, 18389831151391530802, 18392377410081835738, 18394756767164293839, 18396983477995218098, 18399070309736178409, 18401028723743001839, 18402869032429437773, 18404600534603321413, 18406231632582970528, 18407769933841175440, 18409222339467190832, 18410595121363015221, 18411893989782745084, 18413124152570105487, 18414290367239215970, 18415396986869137657, 18416448000637269597, 18417447069694996589, 18418397558986922436, 18419302565529136961, 18420164943589486089], [17455026679210265384, 17339153772413489518, 17168719012007023902, 16962080558211429203, 16732086056568762942, 16486834651968774669, 16231329368757747556, 15968707337356188702, 15700990894683479579, 15429524323560272093, 15155228153289663258, 14878750233906391603, 14600557899348955507, 14320995781183179871, 14040323069351652121, 13758738143206540054, 13476395238870115597, 13193415971647931597, 12909897458709908947, 12625918148023663582, 12341542069823419702, 12056821983962891375, 11771801741856319155, 11486518081329924405, 11201002006351629886, 10915279858997658205, 10629374160549132154, 10343304277498896212, 10057086953416367814, 9770736737064552706, 9484266329564258125, 9197686867867586687, 8911008157731941579, 8624238866361150651, 8337386682612223312, 8050458450950630654, 7763460284028599938, 7476397657755328791, 7189275491949491913, 6902098219057473329, 6614869842944468449, 6327593989389496912, 6040273949616607059, 5752912717955885880, 5465513024536197447, 5178077363756819123, 4890608019159596267, 4603107085220902494, 4315576486498906033, 4028017994502746579, 3740433242593341130, 3452823739178382114, 3165190879424853611, 2877535955679623083, 2589860166761204054, 2302164626262692732, 2014450369986400144, 1726718362614214914, 1438969503703737687, 1151204633088315099, 863424535748931060, 575629946217207371, 287821552561293960, 0], [0, 1433948092458089382, 4548368426985149475, 7606400331905658488, 9907747359179583157, 11462088494059207852, 12461444163253029786, 13080948377070957489, 13444739942727373479, 13634959775754137871, 13705271378592005482, 13691032112874228273, 13615931054270075374, 13496152679504429880, 13342976564513041939, 13164416212657680273, 12966268360501562152, 12752796912061128423, 12527186971843293313, 12291851721086727898, 12048643428462828498, 11799000917505245557, 11544054206926151065, 11284699825054598760, 11021655740793107167, 10755501926103679754, 10486710655621252565, 10215669384729404891, 9942698198283600619, 9668063244041518423, 9391987166168415078, 9114657275878373594, 8836231999758255271, 8556846006049257881, 8276614308003471952, 7995635569772330799, 7713994786151721673, 7431765467380337601, 7149011430194684498, 6865788273750267871, 6582144601871577729, 6298123039988156723, 6013761085030099521, 5729091818747359803, 5444144508832946730, 5158945117461847601, 4873516733099780550, 4587879938458693029, 4302053125105092281, 4016052763330086850, 3729893634364695374, 3443589030792125968, 3157150930009585290, 2870590144778416172, 2583916454235944892, 2297138718196212918, 2010264977116758748, 1723302539736540866, 1436258060081399530, 1149137605276498262, 861946715390610796, 574690456357382425, 287373466867690686, 0], [0, 6390060234335341749015, 15623418299162139739048, 12354871076357557493345, 7655149994896661432539, 4508744248920923843636, 2688699256919301623276, 1655908608993670056626, 1057791971324002813622, 699956072757421872694, 478297353969354002533, 336336065245394301271, 242585068656593115444, 178932024281626880880, 134625742745236863651, 103090941760754716947, 80193082199868976441, 63265206316035512575, 50546417819634067729, 40849036208510053888, 33356267305267576398, 27496301232847204537, 22862253818738302889, 19160229702303997219, 16174999546012946512, 13746925674342290553, 11756201461284408340, 10111926398844228950, 8744428622721813013, 7599800225009220265, 6635960936620572090, 5819790935066336762, 5125020471219402051, 4530661247794529117, 4019829685872597688, 3578856483932152571, 3196607282018659504, 2863960363184382081, 2573402146380443077, 2318711730576823909, 2094713266040857221, 1897080354019305285, 1722180625319705587, 1566951546198691658, 1428800642703270151, 1305524930529135472, 1195245534377535139, 1096354384429292628, 1007470564106063563, 927404408075010592, 855127852922052291, 789749854844964893, 730495931160068845, 676691071819831248, 627745415836025021, 583142204795785853, 542427618600357580, 505202172526900168, 471113413833988478, 439849703575295062, 411134907509235444, 384723850903919318, 360398417126878435, 337964190346189355], [17617700121011775363, 17570083940060815873, 17440411929157044536, 17254752026095149764, 17034724797759626213, 16793840077006474199, 16539906576581089464, 16277461176994134065, 16009229948574135510, 15736918204384519780, 15461635205223297194, 15184128494474170710, 14904917863407677932, 14624374794378079686, 14342771237764813889, 14060310530557417302, 13777147568503722901, 13493402313138675248, 13209169049563327745, 12924522866579089733, 12639524279466992570, 12354222584929980944, 12068658334219249659, 11782865182345959437, 11496871288885591418, 11210700391848609002, 10924372640012063027, 10637905244612205930, 10351312994410548588, 10064608666335378043, 9777803355530855307, 9490906742640475612, 9203927311792966571, 8916872529560868842, 8629748992792117748, 8342562551441874251, 8055318411193464424, 7768021219638509801, 7480675139004687076, 7193283907815353559, 6905850893394921912, 6618379136765253261, 6330871391187615265, 6043330155374074749, 5755757702208108262, 5468156103666503788, 5180527252515486001, 4892872881257421646, 4605194578725804557, 4317493804661865507, 4029771902553270551, 3742030110971736252, 3454269573610240545, 3166491348190444983, 2878696414385850730, 2590885680885191349, 2303059991702898653, 2015220131828580378, 1727366832294846344, 1439500774732127057, 1151622595470029412, 863732889237008891, 575832212503492771, 287921086507887583], [232583214574567684960, 168292387567532651376, 110546217165796753072, 71100090150439653533, 46473928921983946595, 31293366478000165849, 21764487455159823089, 15609190149959834562, 11508755948555078581, 8695276804364482896, 6711768519713952642, 5278831143747872764, 4220808686990127345, 3424259070605047206, 2814054673077063887, 2339276354692790852, 1964673606404299798, 1665366446261835635, 1423481765984885696, 1225971331395851513, 1063167738560864665, 927810889894115976, 814380336486589724, 718630067431824196, 637259560501186023, 567677988624423546, 507833044939175015, 456085202554660138, 411114327010049872, 371849600110708615, 337416427511055150, 307095849123492960, 280293243860498570, 256514007263371196, 235344505811341416, 216437057017605436, 199498004715469102, 184278191467167520, 170565300333320252, 158177664019463647, 146959233048941880, 136775464841568425, 127509948633355920, 119061621528857442, 111342461874724699, 104275569945677215, 97793564380466734, 91837237182349285, 86354421364913403, 81299034198983967, 76630266042366940, 72311890323300519, 68311674715028745, 64600877124203733, 61153813006000766, 57947482858226987, 54961250647767097, 52176565473454277, 49576720039083275, 47146640553440337, 44872703534241598, 42742575704245264, 40745073758105019, 38870041269882664], 614891469123651721, 14786278730675574919, 18472536834080647037, 18466250418771158913, 18466250418771158914, 17643882557379182783⟩
set_option maxRecDepth 100000 in
def SH1b_t1 : List TCell := [⟨0, 1844674407370955161, 7, 17617700121011775363, 16385655468325234612, 58⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16435767403073435056, 14656315556119248561, 52⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14680575804562341705, 12853136226505827359, 44⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12867549620308001160, 11029591928139320308, 35⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11038921402551553431, 9197686867867586687, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9203927311792966571, 7361555677717108424, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7365723868225667548, 5522995917245500870, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5525678661731697037, 3682913275824392100, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3684479468129684608, 1841813236729630203, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1842509720186267493, 1227944476791315674, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1228392285830704592, 818658471429307415, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 818950095900555840, 545784113442586943, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 545975572965812366, 363861346547264816, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 363987705091078036, 242576900676366433, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242660579888558820, 161718946336128278, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161774486353853372, 107813809583643037, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107850727926912189, 71876436619698049, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71901000947557161, 47917711940031034, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47934066882493653, 31945546100321509, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31956440084705605, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a2 : ACell := ⟨975833062325616640, 1122208846308179968, [0, 4588954338623085786, 8428772992489312283, 11259065334747686015, 13218695811395573049, 14554550140947796286, 15474276249208557387, 16120900047360688731, 16586693361911188870, 16930409927440972414, 17189805234078913554, 17389591494474833174, 17546297757848251391, 17671227207354888698, 17772276275142094543, 17855073104585862457, 17923704203162533736, 17981187706382290526, 18029787756541302275, 18071227309196745877, 18106834763221866747, 18137646683908428026, 18164480887898582213, 18187989194435938180, 18208696012609139328, 18227026920844175749, 18243330080592642063, 18257892454898408625, 18270952216478238962, 18282708330291066119, 18293328019456457461, 18302952630273903809, 18311702275469706889, 18319679537077224719, 18326972439738649959, 18333656853686687004, 18339798448715843597, 18345454292261844824, 18350674163591612265, 18355501640165437116, 18359975000109275625, 18364127975449112343, 18367990383598889825, 18371588659036591661, 18374946302764175166, 18378084263739401085, 18381021263776389844, 18383774075274979003, 18386357759433765525, 18388785871234269331, 18391070636381913712, 18393223104497862057, 18395253282131003273, 18397170248567852705, 18398982256933417051, 18400696822677351130, 18402320801210541909, 18403860456184499293, 18405321519679162673, 18406709245375570091, 18408028455631541687, 18409283583245655302, 18410478708582924404, 18411617592641134522], [17322214797504788115, 17219237411777663630, 17064145766094323638, 16871940697256217064, 16654301058508785344, 16419266502359452866, 16172143530390629013, 15916424498541780092, 15654441629889888512, 15387786159606004632, 15117569297313484414, 14844584915687653096, 14569412418664318005, 14292483056824454163, 14014123586207258875, 13734585619845084103, 13454065761382500063, 13172719679377325250, 12890672120632185540, 12608024151410529342, 12324858473451134613, 12041243381280439880, 11757235746169860999, 11472883293026870148, 11188226356971873914, 10903299252393322010, 10618131350131202405, 10332747932521940927, 10047170877720304979, 9761419211611161862, 9475509556144851299, 9189456495999110572, 8903272880351956242, 8616970072734009901, 8330558159058552589, 8044046121750522670, 7757441986231187675, 7470752944733035287, 7183985461424675708, 6897145362048558606, 6610237910663502522, 6323267875600928693, 6036239586359359473, 5749156982854290524, 5462023658193293560, 5174842895946360007, 4887617702719185306, 4600350836704659159, 4313044832779290991, 4025702024621972473, 3738324564258661342, 3450914439375331938, 3163473488690543710, 2876003415636362561, 2588505800560631368, 2300982111633515264, 2013433714615864033, 1725861881625441213, 1438267799018816376, 1150652574491170671, 863017243482987639, 575362774971230180, 287690076712841043, 0], [0, 1105909186758925237, 3670784196367995009, 6442526780009737695, 8732317795067477848, 10407007565617803647, 11561011962463991330, 12327269795484346445, 12816889051201970466, 13110794507755803650, 13265330819236496667, 13319330855803937952, 13299688511950688252, 13225245103137393604, 13109390346675614004, 12961784785551950357, 12789503869136882781, 12597805083726800175, 12390648754289402451, 12171056470430740455, 11941361224100326169, 11703384388986451020, 11458562610142570006, 11208039939700709850, 10952735545291346843, 10693394034517383922, 10430623260231880522, 10164923007766626289, 9896706969925026329, 9626319730586243760, 9354050000960122383, 9080141016958444478, 8804798767479014896, 8528198551941232582, 8250490241055807516, 7971802523793501126, 7692246356321364727, 7411917778654729563, 7130900227245327671, 6849266443359172822, 6567080055502483775, 6284396897601477412, 6001266111872139990, 5717731075403426410, 5433830181736830036, 5149597502646617987, 4865063350525514502, 4580254757971356779, 4295195888131860104, 4009908386929527416, 3724411686328183991, 3438723266217177373, 3152858881201756566, 2866832757538295289, 2580657764593622325, 2294345564501565308, 2007906743107467096, 1721350924809505718, 1434686873505475018, 1147922581520310402, 861065348111045944, 574121848912356742, 287098197489507584, 0], [0, 636396906972477034078, 9628144875355695025484, 9769128647085497035551, 7027463779129110020693, 4561866132025412996521, 2903965731293470896409, 1871076707119432177576, 1234267384538131158567, 836153708900686177731, 581521160751857862611, 414481991284039180714, 302119690680005964211, 224722126603768660940, 170225893188387758644, 131075772225560995893, 102430431428986768050, 81118894707038411805, 65021032782642303509, 52691864471170993127, 43128881474830662615, 35625009985577751773, 29673892399572982793, 24907761047508118641, 21055993497961998596, 17917023015294569167, 15339016337989620266, 13206396787396056236, 11430321654983527657, 9941871387219667111, 8687122507695718444, 7623544950547182253, 6717341187508529215, 5941462267851510748, 5274115319549863685, 4697631280837102862, 4197599059545105730, 3762198428633556638, 3381682365663612738, 3047972633156782531, 2754341792890514568, 2495161650419124643, 2265703092432773358, 2061975933312240508, 1880600095357326963, 1718701468681866471, 1573827316013100822, 1443877236821138466, 1327046579877460833, 1221779863038392229, 1126732274730987463, 1040737730878062718, 962782271743864846, 891981826255971937, 827563562421426107, 768850193335860421, 715246727969244078, 666229251261727710, 621335394342745773, 580156216955644603, 542329273573588704, 507532674677687480, 475479987147949507, 445915844193076189], [17496703771755030398, 17455026679210265388, 17339153772413489522, 17168719012007023906, 16962080558211429207, 16732086056568762946, 16486834651968774673, 16231329368757747560, 15968707337356188706, 15700990894683479583, 15429524323560272097, 15155228153289663262, 14878750233906391607, 14600557899348955511, 14320995781183179875, 14040323069351652125, 13758738143206540058, 13476395238870115601, 13193415971647931601, 12909897458709908951, 12625918148023663586, 12341542069823419706, 12056821983962891379, 11771801741856319159, 11486518081329924409, 11201002006351629890, 10915279858997658209, 10629374160549132158, 10343304277498896216, 10057086953416367818, 9770736737064552710, 9484266329564258129, 9197686867867586691, 8911008157731941583, 8624238866361150655, 8337386682612223316, 8050458450950630658, 7763460284028599942, 7476397657755328795, 7189275491949491917, 6902098219057473333, 6614869842944468453, 6327593989389496916, 6040273949616607063, 5752912717955885884, 5465513024536197451, 5178077363756819127, 4890608019159596271, 4603107085220902498, 4315576486498906037, 4028017994502746583, 3740433242593341134, 3452823739178382118, 3165190879424853615, 2877535955679623087, 2589860166761204058, 2302164626262692736, 2014450369986400148, 1726718362614214918, 1438969503703737691, 1151204633088315103, 863424535748931064, 575629946217207375, 287821552561293964], [208330711889336911968, 161367166796698983069, 113960761478685994459, 77803286229089221000, 53173890339717404452, 36981913180076411084, 26332119940093807102, 19214167644541469714, 14351159169353848182, 10950273257307388121, 8517304485954334697, 6739455896966484533, 5414796810382461657, 4410188468243769115, 3635994433453939198, 3030647635114874344, 2551058681379009548, 2166538527231737407, 1854873224319214806, 1599741152569552362, 1388983279433594447, 1213425225516887145, 1066062442302805399, 941488241619448141, 835486752003113490, 744739506847194800, 666611390345104117, 598992714605511780, 540181476678501932, 488794702145883474, 443701068385705054, 403969251667181926, 368828002252928128, 337635044869357397, 309852676041894785, 285028483476076130, 262780012430543281, 242782495257186208, 224758974256096490, 208472306478917051, 193718657408341109, 180322179385496325, 168130638001368727, 157011800999362150, 146850443610953695, 137545854634186754, 129009751153462531, 121164528212220133, 113941784200086034, 107281074114086087, 101128851888399626, 95437570182682409, 90164911775675546, 85273131336487006, 80728490078415897, 76500768824146169, 72562847470619328, 68890340849796986, 65461282626706166, 62255850228868926, 59256124917211372, 56445882032260280, 53810407216415180, 51336335051872879], 614891469123651721, 15491433550941802498, 18480847372771379494, 18472536834080647036, 18472536834080647037, 17526625827312557468⟩
set_option maxRecDepth 100000 in
def SH1b_t2 : List TCell := [⟨0, 1844674407370955161, 7, 17496703771755030398, 16321640026558024066, 56⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16385655468325234616, 14624599536912035398, 52⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14656315556119248565, 12834187677197650480, 45⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12853136226505827363, 11017300534834171876, 35⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11029591928139320312, 9189456495999110572, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9197686867867586691, 7356055024764600488, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7361555677717108428, 5519454219024665703, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5522995917245500874, 3680845091550847434, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3682913275824392104, 1840893349376588522, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1841813236729630207, 1227352999216607800, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1227944476791315678, 818273274625501102, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 818658471429307419, 545531216201720771, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 545784113442586947, 363694438549155963, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 363861346547264820, 242466367245424412, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242576900676366437, 161645582099680442, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161718946336128282, 107765043023468313, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107813809583643041, 71843988777658399, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71876436619698053, 47896108116167235, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47917711940031038, 31931155834937820, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31945546100321513, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a3 : ACell := ⟨1122208846308179968, 1290540777985802240, [0, 4020848225754616121, 7523383333822988610, 10267986876293390520, 12289694787134707994, 13742113990384862642, 14784007711178416616, 15539721800057293528, 16097071125454075056, 16515779419370634185, 16836152454633242339, 17085568938614454377, 17282872719574309545, 17441241958189872607, 17570048561595806190, 17676069085923662391, 17764282050245605322, 17838400284450446535, 17901231762559075544, 17954927946646384633, 18001157289566281985, 18041228210479233212, 18076177461386760970, 18106834453417784554, 18133868658416995616, 18157824942057485801, 18179150186470120071, 18198213553679175072, 18215322056012176847, 18230732627629423563, 18244661562273425119, 18257291950379583252, 18268779583418837938, 18279257674388096034, 18288840656916561504, 18297627262054360276, 18305703024903837539, 18313142338263417291, 18320010144145753596, 18326363334102904949, 18332251914086473624, 18337719977890990700, 18342806524198598593, 18347546145217892311, 18351969609411989645, 18356104356484005980, 18359974919364246720, 18363603285220048470, 18367009205332196749, 18370210461933292105, 18373223098692568153, 18376061620388256717, 18378739166378023515, 18381267661717563365, 18383657949153607181, 18385919904703887469, 18388062539112055447, 18390094087113440407, 18392022086154539834, 18393853445964511975, 18395594510172077440, 18397251110989140951, 18398828617837451294, 18400331980672110801], [17169496410063893642, 17078395901706375522, 16938388964666791535, 16761305374924112922, 16557300268908200053, 16333995786483516438, 16096784042067670355, 15849407770193591398, 15594469338125096682, 15333799626126803901, 15068707688627478270, 14800146053841388002, 14528820052409654035, 14255260772405423819, 13979874405503209319, 13702976144880900409, 13424813846652535981, 13145584808708249555, 12865447850891838949, 12584532138366395400, 12302943714029363261, 12020770396499718411, 11738085496353596869, 11454950667056781541, 11171418114736761974, 10887532327549259447, 10603331441301424512, 10318848326944271077, 10034111463425396724, 9749145643456933821, 9463972548152365509, 9178611217955850403, 8893078440956617154, 8607389074939884181, 8321556315945201377, 8035591923377264809, 7749506409623259084, 7463309200515157633, 7177008771718492473, 6890612765144848545, 6604128088709791269, 6317561002143214115, 6030917191069086388, 5744201831178876669, 5457419644006577936, 5170574945557162242, 4883671688831991175, 4596713501124516373, 4309703716819946748, 4022645406317481043, 3735541401598501334, 3448394318885060386, 3161206578767095058, 2873980424121673172, 2586717936101312993, 2299421048429452056, 2012091560208227925, 1724731147415843689, 1437341373247088857, 1149923697430385715, 862479484637467400, 575010012087000806, 287516476430758670, 0], [0, 849038440212917130, 2924532957423738866, 5358240020084113427, 7548045508132254704, 9277594580061959440, 10552601060024353851, 11454465003470283168, 12071374372728363359, 12476483918996296063, 12725119591379499867, 12857677763709184550, 12903345995488511215, 12883240728884355941, 12812748668496306390, 12703193734970947664, 12563003520844095942, 12398522808154542971, 12214583082501928838, 12014904226092981796, 11802380516111207323, 11579286354820764472, 11347425833919305834, 11108242619043758766, 10862901517558494775, 10612349632119164158, 10357362648527240276, 10098580191841791910, 9836533067286797025, 9571664421857397779, 9304346312019028424, 9034892771035347401, 8763570187976334910, 8490605606457740838, 8216193402045367665, 7940500687353255570, 7663671712216015896, 7385831465193882791, 7107088636578139665, 6827538068063772328, 6547262787498055183, 6266335706525167250, 5984821043007452384, 5702775517690666966, 5420249364858523812, 5137287189066115818, 4853928693981723936, 4570209304545455858, 4286160699799329990, 4001811270648509806, 3717186514316898290, 3432309375237897974, 3147200540476050467, 2861878696431789401, 2576360752480182069, 2290662036288336533, 2004796464807880812, 1718776694318936898, 1432614252386619768, 1146319654161275115, 859902505094111581, 573371591838199818, 286734962850953892, 0], [0, 0, 5100975910377533414588, 7056013649332454365388, 5992754984349722833526, 4342784084069167777831, 2983050910653219079940, 2028551138920529092216, 1391574068785912849872, 970527234017258735264, 690020385246413808073, 500271765498625568488, 369577567396839697414, 277862292073062110301, 212317004168703539189, 164657249357947677415, 129437643329051799022, 103017696822103747122, 82922155467764589490, 67440330890688859029, 55371403673703965244, 45859983670946164344, 38288274672545374328, 32204271576551338541, 27273241628454126834, 23244475231390651543, 19928194436866899174, 17179311774910689535, 14885869759123564140, 12960718615048424562, 11335460913260365929, 9956001008659376496, 8779242688777542625, 7770616649003394586, 6902213441196735652, 6151362211931583312, 5499540489415655958, 4931531822797412545, 4434770428582335698, 3998827979113975821, 3615009192069222010, 3276031258799431315, 2975768289389284723, 2709046485522857120, 2471479123171081312, 2259332950966654853, 2069419512191461653, 1899006340781354203, 1745744082299225157, 1607606435353315175, 1482840460601603571, 1369925310011149864, 1267537823215348457, 1174523746676137294, 1089873574524264511, 1012702202268203307, 942231737333973311, 877776932270932592, 818732804080206100, 764564081627651890, 714796186476575682, 669007503822227697, 626822741961151513, 587907212794127650], [17358638526463199527, 17322214797504788119, 17219237411777663634, 17064145766094323642, 16871940697256217068, 16654301058508785348, 16419266502359452870, 16172143530390629017, 15916424498541780096, 15654441629889888516, 15387786159606004636, 15117569297313484418, 14844584915687653100, 14569412418664318009, 14292483056824454167, 14014123586207258879, 13734585619845084107, 13454065761382500067, 13172719679377325254, 12890672120632185544, 12608024151410529346, 12324858473451134617, 12041243381280439884, 11757235746169861003, 11472883293026870152, 11188226356971873918, 10903299252393322014, 10618131350131202409, 10332747932521940931, 10047170877720304983, 9761419211611161866, 9475509556144851303, 9189456495999110576, 8903272880351956246, 8616970072734009905, 8330558159058552593, 8044046121750522674, 7757441986231187679, 7470752944733035291, 7183985461424675712, 6897145362048558610, 6610237910663502526, 6323267875600928697, 6036239586359359477, 5749156982854290528, 5462023658193293564, 5174842895946360011, 4887617702719185310, 4600350836704659163, 4313044832779290995, 4025702024621972477, 3738324564258661346, 3450914439375331942, 3163473488690543714, 2876003415636362565, 2588505800560631372, 2300982111633515268, 2013433714615864037, 1725861881625441217, 1438267799018816380, 1150652574491170675, 863017243482987643, 575362774971230184, 287690076712841047], [185336709535709633593, 151760235865384788320, 114314299228783480692, 82689758950975600649, 59191457615978466020, 42651194419979592370, 31192056328450389727, 23226246762735576146, 17618872030002943766, 13606203335674874969, 10683626277460130648, 8517506317584123989, 6885105064449676110, 5635639264165946399, 4665430256348933109, 3902037509353888063, 3294043718023829470, 2804397933080178941, 2406016519388069576, 2078833471423327338, 1807793513955012779, 1581467073715514498, 1391081236118914384, 1229832824324240528, 1092395383483568513, 974561154333550724, 872978175860019674, 784955209921970605, 708315555074829990, 641286471961755182, 582414806554359261, 530502067423770409, 484554078019897687, 443741640845373753, 407369588127210860, 374852268072093235, 345694005270498400, 319473432060968432, 295830851993004130, 274457993068282330, 255089655659202769, 237496871057046224, 221481270939004606, 206870432504361178, 193514013603473715, 181280530532625580, 170054661002464969, 159734978124196664, 150232039606362178, 141466770854146478, 133369092175376689, 125876749480264134, 118934315219348328, 112492332224138014, 106506577898049758, 100937430085113195, 95749319103165152, 90910253010242207, 86391405290612519, 82166755889827214, 78212777967428786, 74508163928271201, 71033585284231771, 67771481723964070], 614891469123651721, 16230215630067429921, 18491832316473742651, 18480847372771379493, 18480847372771379494, 17392811086566019546⟩
set_option maxRecDepth 100000 in
def SH1b_t3 : List TCell := [⟨0, 1844674407370955161, 7, 17358638526463199527, 16240539539233611151, 55⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16321640026558024070, 14583278853044882470, 53⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14624599536912035402, 12809323317578214158, 45⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12834187677197650484, 11001126461416133069, 36⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11017300534834171880, 9178611217955850403, 29⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9189456495999110576, 7348800969879493453, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7356055024764600492, 5514781214975218966, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5519454219024665707, 3678115351139052675, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3680845091550847438, 1839678921023520725, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1840893349376588526, 1226572083763723427, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1227352999216607804, 817764686824772881, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 818273274625501106, 545197299261727751, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 545531216201720775, 363474055260214130, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 363694438549155967, 242320418682015361, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242466367245424416, 161548711131978914, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161645582099680446, 107700650806016720, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107765043023468317, 71801143948432885, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71843988777658403, 47867581903627658, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47896108116167239, 31912154553965538, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31931155834937824, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a4 : ACell := ⟨1290540777985802240, 1475009142312665088, [0, 3537752398193853090, 6714740804977800002, 9329123864846954600, 11360119186349751985, 12891507433298011465, 14035118337661715590, 14891627816781919261, 15539399380936886681, 16035710987546979905, 16421389634417872750, 16725362139233320454, 16968205564578703288, 17164691736032804704, 17325549223132861158, 17458669417530663979, 17569932052680015059, 17663773659978418270, 17743582643944777709, 17811976855719871895, 17871000878259346215, 17922267898797178306, 17967062918604128524, 18006418683356670065, 18041172149800302314, 18072006912428003121, 18099485394660126982, 18124073501685191193, 18146159667002547551, 18166069690577320498, 18184078389856606693, 18200418816657256576, 18215289600086093719, 18228860835729938521, 18241278838933612715, 18252670004382090333, 18263143957943998894, 18272796144544051086, 18281709963958494431, 18289958542176970348, 18297606207398008272, 18304709725403552700, 18311319337947490937, 18317479639122749572, 18323230317866733558, 18328606789395107676, 18333640734094355092, 18338360559007678703, 18342791794328451958, 18346957435126107385, 18350878236759563037, 18354572970996509784, 18358058648685648244, 18361350713870407486, 18364463213445180632, 18367408945805764667, 18370199591408354785, 18372845827705270919, 18375357430553891898, 18377743363884620421, 18380011859153269849, 18382170485884280192, 18384226214426506194, 18386185471887160547], [17002714521361757677, 16921967601108479678, 16795842720123748839, 16633488813382186231, 16443445070048175569, 16232646363999526390, 16006338839743696148, 15768366457537247872, 15521518615961213692, 15267824659541973023, 15008774314393949802, 14745474481565691856, 14478758643881284461, 14209262946009981773, 13937479351665952080, 13663793121107778149, 13388509529944237252, 13111873148658127595, 12834081925854030174, 12555297600873309893, 12275653493036622341, 11995260393973572830, 11714211072577702781, 11432583754005105982, 11150444831928943365, 10867851001976370976, 10584850954019216466, 10301486725186264871, 10017794789695540577, 9733806942873747744, 9449551022985243069, 9165051504315275320, 8880329987350380674, 8595405606173721920, 8310295368847317340, 8025014443229322433, 7739576398114129439, 7453993407597162178, 7168276425015866219, 6882435331600451435, 6596479064005442721, 6310415724128122728, 6024252674008654931, 5737996618115636093, 5451653674924417595, 5165229439373988302, 4878729037526193963, 4592157174536619860, 4305518176870207561, 4018816029549224002, 3732054409100700701, 3445236712770258212, 3158366084485606361, 2871445437982979270, 2584477477450920029, 2297464715996226318, 2010409492194924269, 1723313984955564040, 1436180226891871996, 1149010116375984797, 861805428421416221, 574567824525978260, 287298861588604601, 0], [0, 657274617488728244, 2329639089839346235, 4423166346010646103, 6449381847322763375, 8164614873772973458, 9510586868345366139, 10518956943242195070, 11249454162264770068, 11761710999501506040, 12105869411608690344, 12321248225497793820, 12437764038380003663, 12477923662290470493, 12458633349725809811, 12392639723276338256, 12289616345883889121, 12156963630812520685, 12000392327283509404, 11824348583721011953, 11632324566607486840, 11427086726674227499, 11210844727765789988, 10985377436553727424, 10752127650454417506, 10512273904236679134, 10266785342793265371, 10016463985586835359, 9761977529629506633, 9503884997320930470, 9242656932198167579, 8978691409662889450, 8712326812394976165, 8443852087476742252, 8173515030411885371, 7901529013410839984, 7628078479584128247, 7353323452496050263, 7077403255733827163, 6800439595285746311, 6522539125344536631, 6243795593271164664, 5964291640104335362, 5684100317869181640, 5403286373042223861, 5121907336128790790, 4840014449843429842, 4557653462426730289, 4274865307856760122, 3991686690868538427, 3708150591586120060, 3424286702047745978, 3140121804846998952, 2855680102429319328, 2570983504200528700, 2286051877464356043, 2000903267263397291, 1715554089415782905, 1430019300388688707, 1144312547106067091, 858446299332520621, 572431966892633935, 286280003662762095, 0], [0, 0, 1978475283596020423944, 4513396941862322482872, 4642735941942391684143, 3807587106726248907089, 2853563260357273596765, 2067190562515940506096, 1486122208584730959409, 1073803282590666075714, 784498487989541311199, 580990162270105455452, 436511628145750529088, 332672935124760737430, 257028040294832735407, 201160063343708861457, 159340541316156019032, 127631643099540820593, 103294573468495549072, 84400712648133708160, 69574864690129064868, 57824335440587612099, 48423985983028343144, 40838066539516834964, 34666448855636392460, 29607214675848502848, 25430329828942742173, 21958915317660467843, 19055781892044155671, 16613650500891145520, 14547980700692054397, 12791662818096986935, 11291054834901242343, 10002998443789488477, 8892554375319903590, 7931270527843642162, 7095847945378831160, 6367106151466143613, 5729175380637136613, 5168861991322360387, 4675146944972266409, 4238787182021826342, 3851997051999269744, 3508192390511696390, 3201783895616380430, 2928009508148926152, 2682797809432900216, 2462656206928609754, 2264579023362538064, 2085971640110405982, 1924587646684121997, 1778476571248995056, 1645940254126736996, 1525496308745169315, 1415847416292140825, 1315855439505389686, 1224519531387699367, 1140957566767721010, 1064390346693158019, 994128123964010393, 929559077603781952, 870139428564363349, 815384941476093010, 764863600158743886], [17201291538487940412, 17169496410063893646, 17078395901706375526, 16938388964666791539, 16761305374924112926, 16557300268908200057, 16333995786483516442, 16096784042067670359, 15849407770193591402, 15594469338125096686, 15333799626126803905, 15068707688627478274, 14800146053841388006, 14528820052409654039, 14255260772405423823, 13979874405503209323, 13702976144880900413, 13424813846652535985, 13145584808708249559, 12865447850891838953, 12584532138366395404, 12302943714029363265, 12020770396499718415, 11738085496353596873, 11454950667056781545, 11171418114736761978, 10887532327549259451, 10603331441301424516, 10318848326944271081, 10034111463425396728, 9749145643456933825, 9463972548152365513, 9178611217955850407, 8893078440956617158, 8607389074939884185, 8321556315945201381, 8035591923377264813, 7749506409623259088, 7463309200515157637, 7177008771718492477, 6890612765144848549, 6604128088709791273, 6317561002143214119, 6030917191069086392, 5744201831178876673, 5457419644006577940, 5170574945557162246, 4883671688831991179, 4596713501124516377, 4309703716819946752, 4022645406317481047, 3735541401598501338, 3448394318885060390, 3161206578767095062, 2873980424121673176, 2586717936101312997, 2299421048429452060, 2012091560208227929, 1724731147415843693, 1437341373247088861, 1149923697430385719, 862479484637467404, 575010012087000810, 287516476430758674], [166950143855572909408, 142692868339371693754, 113387011614814343181, 86372041567171007487, 64625749454482720731, 48261296046190369544, 36302530235597276730, 27633584335951237788, 21327582382105407687, 16696837212090556062, 13254185051463524014, 10660277449596181938, 8679255300376970749, 7146302908878073560, 5945168159693975163, 4992922137163216473, 4229686749464989808, 3611693779293391265, 3106562239688848029, 2690054860281454345, 2343826745277018966, 2053845254990964305, 1809268490359205633, 1601640426381768599, 1424307042130613245, 1271988348234440464, 1140461548633027434, 1026324237218632761, 926815801600028063, 839681560433047365, 763068558825459215, 695445020141544673, 635537621247621040, 582282302456606708, 534785432752176411, 492292954601485796, 454165719776243359, 419859659865640654, 388909755834069649, 360917010590795388, 335537808834427734, 312475185004054000, 291471624279578113, 272303101428823454, 254774123911019521, 238713593452492106, 223971337606255989, 210415192055722069, 197928537475644186, 186408213021049890, 175762743042039998, 165910825233062370, 156780037745145459, 148305730301761430, 140430070438418279, 133101220925082873, 126272628458054965, 119902407004028099, 113952801886031798, 108389722931565553, 103182336847335192, 98302710514380650, 93725498169635538, 89427666501451000], 614891469123651721, 16969352968516490231, 18505621278164221833, 18491832316473742650, 18491832316473742651, 17240292966212861314⟩
set_option maxRecDepth 100000 in
def SH1b_t4 : List TCell := [⟨0, 1844674407370955161, 7, 17201291538487940412, 16143741594709679618, 55⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16240539539233611155, 14532342198267683475, 53⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14583278853044882474, 12778399875704700571, 45⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12809323317578214162, 10980939844558138727, 36⟩, ⟨7378697629483820646, 9223372036854775808, 32, 11001126461416133073, 9165051504315275320, 29⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9178611217955850407, 7339722117709485272, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7348800969879493457, 5508928938912446229, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5514781214975218970, 3674695251806105021, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3678115351139052679, 1838156888645757967, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1839678921023520729, 1225593287056690894, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1226572083763723431, 817127191677738316, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 817764686824772885, 544778733581792291, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 545197299261727755, 363197798453179344, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 363474055260214134, 242137465432775825, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242320418682015365, 161427277812971932, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161548711131978918, 107619930983367274, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107700650806016724, 71747434962791203, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71801143948432889, 47831822210191026, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47867581903627662, 31888335017240359, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31912154553965542, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a5 : ACell := ⟨1475009142312665088, 1659477506639527936, [0, 3156706584511183645, 6053121085182554629, 8524131999103762999, 10525065202627970354, 12095411566012625239, 13310051746185757192, 14246824428135357924, 14972411979088989038, 15539148608457088332, 15986436346351882395, 16343415603799358079, 16631533256374602721, 16866612427870293821, 17060403357727144264, 17221707929042383864, 17357184100166070421, 17471919494502987182, 17569841430481102873, 17654011745848960609, 17726840422050238514, 17790241722052536782, 17845749358786131228, 17894602234615085319, 17937808860375455843, 17976196191665935127, 18010446974669093624, 18041128544641827094, 18068715211800751104, 18093605796144285941, 18116137463049555138, 18136596716230347195, 18155228190135896126, 18172241726777853186, 18187818106026898153, 18202113712192950954, 18215264355104581902, 18227388415164507464, 18238589444833232996, 18248958330681031570, 18258575098361684112, 18267510425993540304, 18275826918297286846, 18283580183552054382, 18290819747330822104, 18297589830564281516, 18303930014381848536, 18309875810101610016, 18315459149467123458, 18320708807588237338, 18325650768903865521, 18330308544744504678, 18334703449651120373, 18338854842441902616, 18342780337059626824, 18346495987440571656, 18350016449989794283, 18353355126701992302, 18356524291512086455, 18359535202078847773, 18362398198885276898, 18365122793270402731, 18367717745780056923, 18370191136031938554], [16836914819566620217, 16764486759412273774, 16649992740374930918, 16500570717200258774, 16323332804089930148, 16124441854976728837, 15908838759263342477, 15680325938393684767, 15441775968519630296, 15195347897367612387, 14942668864996284857, 14684973848597933358, 14423208994547650293, 14158106747834948115, 13890240221891575598, 13620062628662453580, 13347936044534669015, 13074152565943981575, 12798950010852463742, 12522523684692642925, 12245035283111004394, 11966619692958952602, 11687390236180425734, 11407442749393591441, 11126858784923516965, 10845708143020499203, 10564050890565116838, 10281938982255527921, 9999417571648497199, 9716526078403907628, 9433299062515806814, 9149766944692641909, 8865956603306913942, 8581891871707570910, 8297593954628611726, 8013081778537028644, 7728372287751997975, 7443480695821479950, 7158420699803769807, 6873204663651894686, 6587843775749306400, 6302348184728957125, 6016727116973492295, 5730988978602858704, 5445141444277006628, 5159191534752258253, 4873145684812180169, 4587009802933240113, 4300789323830984860, 4014489254855125925, 3728114217054759799, 3441668481612395070, 3155156002243037350, 2868580444068696943, 2581945209406428873, 2295253460847035131, 2008508141949938656, 1721711995835912453, 1434867581922032791, 1147977291011367732, 861043358922641003, 574067878821705984, 287052812396527311, 0], [0, 523311676723352119, 1893166720789192192, 3692766832987896554, 5536074235122045951, 7187363306894520888, 8553318556143805649, 9627742694900166402, 10443511041052381259, 11044562152461369296, 11473066178239517187, 11764928620010320509, 11949096176695034963, 12048307382493398073, 12080223612820955252, 12058519221934393439, 11993797199820233170, 11894313335289460252, 11766532568399746613, 11615550636773186302, 11445411970473588529, 11259349286371256428, 11059964638158872009, 10849366826456204902, 10629276255677336802, 10401105434194251213, 10166021169216298916, 9924992930912166368, 9678830705436391809, 9428214810849783524, 9173719529334131461, 8915831952045668929, 8654967094806151254, 8391480091374222417, 8125676083022022641, 7857818281759095094, 7588134577617501691, 7316822979075469096, 7044056113473065289, 6769984966403132015, 6494742002029801359, 6218443777486780284, 5941193141991364195, 5663081093617104536, 5384188352696352728, 5104586699738018829, 4824340116908988168, 4543505765051883937, 4262134822521678396, 3980273207528513539, 3697962201948196960, 3415238991528899513, 3132137134944346838, 2848686972111379186, 2564915980517032449, 2280849086918876363, 1996508940637706953, 1711916153710189662, 1427089512375631118, 1142046163707457760, 856801780643332451, 571370708199582472, 285766093260624525, 0], [0, 0, 147761444842933284114, 2507601796094400171201, 3256225563003526526078, 3055423025302069274075, 2516239480606521404134, 1954043075701479488631, 1480479584754272182211, 1113731725060223954639, 839655186813538577659, 637493906709530244133, 488604524148446671862, 378443601936697466291, 296296820929777020545, 234459295759425607595, 187436357130802484032, 151309641549679858456, 123272150836155966798, 101298747877699456796, 83915990404248604916, 70042029391040943040, 58875077170533209450, 49815338725017899523, 42409999903195745185, 36314161069342354246, 31262862504692778148, 27050880107948554068, 23518007091854432562, 20538240560356097458, 18011770615222661476, 15858997490594855244, 14016028231977557884, 12431261388767118179, 11062778008495990999, 9876334653342474667, 8843809177120919262, 7941989390581663696, 7151623154910799069, 6456669087201172479, 5843702168166693009, 5301439673282615039, 4820361105094139877, 4392401968616423933, 4010705862654775367, 3669422859959415680, 3363544809997417525, 3088770232411916237, 2841393032964421037, 2618210482087605018, 2416446834623393617, 2233689701734412412, 2067836860294236061, 1917051637466905877, 1779725366130647592, 1654445691215768641, 1539969733948843399, 1435201302768470095, 1339171485846871359, 1251022078129180966, 1169991391369927581, 1095402073331847199, 1026650625675965672, 963198361924164902], [17030612135851556746, 17002714521361757681, 16921967601108479682, 16795842720123748843, 16633488813382186235, 16443445070048175573, 16232646363999526394, 16006338839743696152, 15768366457537247876, 15521518615961213696, 15267824659541973027, 15008774314393949806, 14745474481565691860, 14478758643881284465, 14209262946009981777, 13937479351665952084, 13663793121107778153, 13388509529944237256, 13111873148658127599, 12834081925854030178, 12555297600873309897, 12275653493036622345, 11995260393973572834, 11714211072577702785, 11432583754005105986, 11150444831928943369, 10867851001976370980, 10584850954019216470, 10301486725186264875, 10017794789695540581, 9733806942873747748, 9449551022985243073, 9165051504315275324, 8880329987350380678, 8595405606173721924, 8310295368847317344, 8025014443229322437, 7739576398114129443, 7453993407597162182, 7168276425015866223, 6882435331600451439, 6596479064005442725, 6310415724128122732, 6024252674008654935, 5737996618115636097, 5451653674924417599, 5165229439373988306, 4878729037526193967, 4592157174536619864, 4305518176870207565, 4018816029549224006, 3732054409100700705, 3445236712770258216, 3158366084485606365, 2871445437982979274, 2584477477450920033, 2297464715996226322, 2010409492194924273, 1723313984955564044, 1436180226891872000, 1149010116375984801, 861805428421416225, 574567824525978264, 287298861588604605], [154936272971970347345, 136552153576458453172, 112989266931904198251, 89731487489496289099, 69727227134503494521, 53769492424393941093, 41525087191660376560, 32289089670475262624, 25351554133797115926, 20123589266913551349, 16154773559167418910, 13113045971800144774, 10757317723603378360, 8913211953624651284, 7454273750936279198, 6288228547490278365, 5347189210507845175, 4580748698003977687, 3951116971401444288, 3429686901337142149, 2994595165648214264, 2628976966131498212, 2319706801701334276, 2056481974196159214, 1831149607319263184, 1637208103438657582, 1469434616155225690, 1323604334776546331, 1196277226048410876, 1084634749620075247, 986353893578693177, 899509297954809370, 822496677141808530, 753972510237788336, 692806243255446351, 638042178727935953, 588868913960683455, 544594697544991828, 504627453246206003, 468458505575652216, 435649257072244203, 405820231502660044, 378642022902103914, 353827787193503336, 331126988101069974, 310320167453077550, 291214555659323399, 273640374087705080, 257447709469280960, 242503863015889086, 228691094924107677, 215904699350089830, 204051356531828673, 193047718097653864, 182819189190591162, 173298877215968850, 164426682065678236, 156148506808622752, 148415571238738177, 141183813479112484, 134413367164535155, 128068103654433979, 122115230335274855, 116524937413898183], 614891469123651721, 17649165241663635458, 18521237337607361052, 18505621278164221832, 18505621278164221833, 17074843990196029092⟩
set_option maxRecDepth 100000 in
def SH1b_t5 : List TCell := [⟨0, 1844674407370955161, 7, 17030612135851556746, 16039969664773184717, 53⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16143741594709679622, 14475849807112898888, 51⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14532342198267683479, 12743757037517450212, 42⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12778399875704700575, 10958232359267554441, 34⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10980939844558138731, 9149766944692641909, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9165051504315275324, 7329476185466005986, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7339722117709485276, 5502319356980000496, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5508928938912446233, 3670830594879969979, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3674695251806105025, 1836436385812859648, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1838156888645757971, 1224486746857768702, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1225593287056690898, 816406452427918095, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 817127191677738320, 544305493256978603, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 544778733581792295, 362885448123912341, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 363197798453179348, 241930605593694320, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 242137465432775829, 161289975273791626, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161427277812971936, 107528661840679969, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107619930983367278, 71686706434728535, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71747434962791207, 47791388747024043, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47831822210191030, 31861402226236490, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31888335017240363, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a6 : ACell := ⟨1659477506639527936, 1843945870966390784, [0, 2848849107431952511, 5504182850490901232, 7831958943614870843, 9779532058803877535, 11359413782114389708, 12619139225555453146, 13616676924257261731, 14406707221539012280, 15035266317921763170, 15538947989180749593, 15946005047253860624, 16277962354006645065, 16551152862935495672, 16777988103351720161, 16967944357426211936, 17128304792752630494, 17264709895258925600, 17381563552318534962, 17482332663404070514, 17569768930105542456, 17646073907981408120, 17713022628533893553, 17772056849246043174, 17824355916272824727, 17870891020062332715, 17912467046949670822, 17949755099961313120, 17983317950066645575, 18013630092753125248, 18041093658997919877, 18066051118592575645, 18088795484988175640, 18109578561469677760, 18128617642269978788, 18146100987577621273, 18162192319932682948, 18177034535215435588, 18190752779930880920, 18203457014575643306, 18215244158184813158, 18226199889950328895, 18236400168779944113, 18245912519853353186, 18254797127896257613, 18263107769478383692, 18270892610724393112, 18278194892083052245, 18285053517980353414, 18291503566093402975, 18297576728473670020, 18303301694703348131, 18308704485595091916, 18313808744570714016, 18318635992721149535, 18323205852612474666, 18327536245124581888, 18331643562961084314, 18335542823927678668, 18339247806622597374, 18342771170801581335, 18346124564358533807, 18349318718591500619, 18352363533193540213], [16672339057874990821, 16606722624059328194, 16502054380477394685, 16363965696751007803, 16198364975538951418, 16010653060180243371, 15805381690733912331, 15586211083908274679, 15356011411544137656, 15117007958518331270, 14870921374784506128, 14619085549919478187, 14362540453521554443, 14102102952118907327, 13838420026536809897, 13572008553602088886, 13303285056605225062, 13032588038733179533, 12760194846260462893, 12486334490231174439, 12211197469226140841, 11934943353709423095, 11657706688218603113, 11379601620210641016, 11100725557795021193, 10821162081277246547, 10540983277077636745, 10260251621261034070, 9979021509408160408, 9697340506891398527, 9415250376657196096, 9132787928839554023, 8849985726836914596, 8566872677083889729, 8283474524061096601, 7999814267686808388, 7715912516810340784, 7431787789846833634, 7147456771482850161, 6862934532711586063, 6578234720126830859, 6293369719341128684, 6008350796538445280, 5723188221480901610, 5437891374728623794, 5152468841374923478, 4866928493225104786, 4581277561039891982, 4295522698210922285, 4009670037025753865, 3723725238505280827, 3437693536650832195, 3151579777816347289, 2865388455818662205, 2579123743312709724, 2292789519885564133, 2006389397261500065, 1719926741957736569, 1433404695685790700, 1146826193755121830, 860193981702978222, 573510630346207002, 286778549426547114, 0], [0, 426217116790146822, 1565365811106566708, 3117398759303137110, 4779566016767322949, 6339282944345282315, 7688376153084630657, 8794893749481344868, 9669242533041284927, 10339899404103006090, 10839753323488824087, 11199727128548956029, 11446443241829488566, 11601838276888330631, 11683585681077800903, 11705770456006053241, 11679571950605817005, 11613863182402438634, 11515704143560217245, 11390734780415307400, 11243482774337994083, 11077602613698356561, 10896060729602796245, 10701278887983390377, 10495245495507942167, 10279602302243335403, 10055712231791090663, 9824712703196028253, 9587557762254318201, 9345051545703964334, 9097875001936177627, 8846607339361383589, 8591743331928591088, 8333707352795345985, 8072864810930542559, 7809531515932315726, 7543981381958182327, 7276452793756549623, 7007153889917552862, 6736266965814480842, 6463952157677745329, 6190350537118272055, 5915586720147574719, 5639771074774180840, 5363001595407615800, 5085365499667168539, 4806940593078274930, 4527796439008472180, 4247995364632120281, 3967593328395225431, 3686640670126150888, 3405182761406563994, 3123260570923488170, 2840911157144284783, 2558168098693695853, 2275061871187550234, 1991620177928821804, 1707868240748203318, 1423829056332754510, 1139523622599777446, 854971139012322385, 570189184176031198, 285193873586745535, 0], [0, 0, 0, 1226742419069181030262, 2180261197170811388474, 2354576677480931109455, 2129698250681660144026, 1772228911757762892279, 1415568985154183529119, 1109650369025351621459, 864244599894743918239, 673473157035096122421, 527177334489368526701, 415424448960045990909, 329921273139025319814, 264190713203742671765, 213330343893091571301, 173682190880399926145, 142530590656171702636, 117858969349811968681, 98164834115922013484, 82322860927914665694, 69484885316289704160, 59007214578064040651, 50397813587850897485, 43277831990797980883, 37353456542201258436, 32395205354960169687, 28222603456256682548, 24692767611320697052, 21691846592493536124, 19128559641017846364, 16929286365564818842, 15034311149973007182, 13394932224356680202, 11971222459483216442, 10730284476958537177, 9644882996935668591, 8692366805973624200, 7853814377781949044, 7113353184808884439, 6457614640912957119, 5875295518215579233, 5356803378729148736, 4893968628057556957, 4479809652443583455, 4108340447586296119, 3774412413028807325, 3473583736007735067, 3202011147277154344, 2956359891139136001, 2733728582290722871, 2531586275667515852, 2347719592096359744, 2180188152666070155, 2027286901576283108, 1887514158753435982, 1759544453582820384, 1642205360449850247, 1534457693793840450, 1435378531613221454, 1344146626975894955, 1260029841146947410, 1182374292665727399], [16861759830967833117, 16836914819566620221, 16764486759412273778, 16649992740374930922, 16500570717200258778, 16323332804089930152, 16124441854976728841, 15908838759263342481, 15680325938393684771, 15441775968519630300, 15195347897367612391, 14942668864996284861, 14684973848597933362, 14423208994547650297, 14158106747834948119, 13890240221891575602, 13620062628662453584, 13347936044534669019, 13074152565943981579, 12798950010852463746, 12522523684692642929, 12245035283111004398, 11966619692958952606, 11687390236180425738, 11407442749393591445, 11126858784923516969, 10845708143020499207, 10564050890565116842, 10281938982255527925, 9999417571648497203, 9716526078403907632, 9433299062515806818, 9149766944692641913, 8865956603306913946, 8581891871707570914, 8297593954628611730, 8013081778537028648, 7728372287751997979, 7443480695821479954, 7158420699803769811, 6873204663651894690, 6587843775749306404, 6302348184728957129, 6016727116973492299, 5730988978602858708, 5445141444277006632, 5159191534752258257, 4873145684812180173, 4587009802933240117, 4300789323830984864, 4014489254855125929, 3728114217054759803, 3441668481612395074, 3155156002243037354, 2868580444068696947, 2581945209406428877, 2295253460847035135, 2008508141949938660, 1721711995835912457, 1434867581922032795, 1147977291011367736, 861043358922641007, 574067878821705988, 287052812396527315], [144149159045603844191, 129954805574299670854, 110930562346255324657, 91112512415966253180, 73107430162313602805, 58001498884744945218, 45890527744976744845, 36410613983073945628, 29067629721285505443, 23392067658637898390, 18992468223525073363, 15561811606788785008, 12866441940150574378, 10730978174998177318, 9024386540395549495, 7648688456483232973, 6530326020724674363, 5613746263171081738, 4856698116114229178, 4226802298544794825, 3699049727250427201, 3253971629616524368, 2876294465318364249, 2553945255537724519, 2277311113293652802, 2038684127652179879, 1831842212544464199, 1651730341445057446, 1494216402694213384, 1355902905878319368, 1233980779056640643, 1126115102897905469, 1030355239225443529, 945063714198082901, 868859611497263916, 800573260392343790, 739209768080483446, 683919517017801505, 633974177538612815, 588747111017251454, 547697286091858526, 510356019695895919, 476316000260374207, 445222163113184174, 416764075725139211, 390669558945895030, 366699324175567110, 344642448880993727, 324312546532819644, 305544513851295494, 288191759692449575, 272123837127967708, 257224414158517516, 243389529740796347, 230526090941596420, 218550574479813661, 207387902011990417, 196970463521482003, 187237267294258728, 178133198371878629, 169608370197174331, 161617556517327208, 154119692568125527, 147077436201704208], 614891469123651721, 18280290874969186558, 18538675877634639335, 18521237337607361051, 18521237337607361052, 16911175180659444383⟩
set_option maxRecDepth 100000 in
def SH1b_t6 : List TCell := [⟨0, 1844674407370955161, 7, 16861759830967833117, 15930427414726363003, 53⟩, ⟨1844674407370955161, 3689348814741910323, 13, 16039969664773184721, 14414184266309488385, 49⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14475849807112898892, 12705533551414708738, 41⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12743757037517450216, 10933065114362293455, 34⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10958232359267554445, 9132787928839554023, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9149766944692641913, 7318079259513486666, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7329476185466005990, 5494961062969537625, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5502319356980000500, 3666525689969957936, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3670830594879969983, 1834519102118727141, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1836436385812859652, 1223253509739369627, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1224486746857768706, 815603134658737566, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 816406452427918099, 543778008615479488, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 544305493256978607, 362537285449593253, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 362885448123912345, 241700024148588084, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 241930605593694324, 161136925759966454, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161289975273791630, 107426924402614889, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107528661840679973, 71619012172456547, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71686706434728539, 47746317294092351, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47791388747024047, 31831379993716761, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31861402226236494, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH1b_a7 : ACell := ⟨1843945870966390784, 1844674407370955162, [0, 2847750801304976865, 5502202461966283808, 7829423091040599729, 9776754805576004673, 11356628082767398418, 12616486965957891080, 13614228614029836009, 14404487082937852851, 15033272303826726570, 15537164968607777999, 15944412576261152018, 16276538888567251425, 16549877851356802247, 16776842892702460984, 16966912471170864683, 17127371895165112541, 17263863614728952831, 17380793254068816547, 17481629217030843028, 17569124493007007043, 17645481732938418261, 17712476897225789914, 17771552530405582512, 17823888645900396549, 17870457000754081389, 17912062963473690414, 17949378048489780765, 17982965378809936903, 18013299752080625217, 18040783559440490074, 18065759495392850065, 18088520768095589237, 18109319350070210326, 18128372683100527805, 18145869156406577243, 18161972605696288096, 18176826026387962937, 18190554652779086605, 18203268523007260582, 18215064624949499347, 18226028698991433294, 18236236758568352565, 18245756377561795319, 18254647784294897922, 18262964794451117544, 18270755609320729463, 18278063501033350601, 18284927402612951069, 18291382417601192010, 18297460261485264989, 18303189645120372225, 18308596608662504027, 18313704813151667491, 18318535795751751936, 18323109193715118939, 18327442941361335839, 18331553443711034178, 18335455729874187549, 18339163588838213761, 18342689689919860923, 18346045689823356678, 18349242327975606530, 18352289511578993387], [16671691736437412709, 16606099740777330979, 16501467222061798779, 16363420411302327127, 16197863391982558168, 16010194092782260829, 15804962627600746990, 15585828503540728332, 15355661740656343076, 15116687771207125063, 14870627530470181092, 14618815239879708449, 14362291199688572062, 14101872583383640896, 13838206646342359864, 13571810505945105530, 13303100893855520082, 13032416492691464481, 12760034802847496667, 12486184967702074241, 12211057599585398833, 11934812366929599905, 11657583898865022265, 11379486416106328887, 11100617390404120641, 10821060457530910596, 10540887752409196733, 10260161793655127928, 9978937014301054861, 9697261012787194656, 9415175581347514351, 9132717556133281764, 8849919523722280373, 8566810411258058129, 8283415981773135253, 7999759251848669880, 7715860845337763411, 7431739294198073510, 7147411295368140115, 6862891930950359085, 6578194857633198352, 6293332470220989043, 6008316043284016262, 5723155854250501876, 5437861290701241361, 5152440944170555890, 4866902692383082077, 4581253771548435518, 4295500840082080373, 4009650034910613502, 3723707021345004526, 3437677037359626672, 3151564932992950938, 2865375205483352633, 2579112030667190990, 2292779291093404041, 2006380601247057793, 1719919330221756045, 1433398622136040249, 1146821414550640035, 860190455110643165, 573508316608484048, 286777410639391857, 0], [0, 425888544361442519, 1564239585876727435, 3115380366731872331, 4776851739592975531, 6336174127046422508, 7685144644793561571, 8791731349047321313, 9666262614843991412, 10337156980055650771, 10837265845658855299, 11197490286160597018, 11444441406023848657, 11600050859601658585, 11681990768741726828, 11704346753039881316, 11678299723388320661, 11612724634988652941, 11514683483921408448, 11389818128156506472, 11242657995757987111, 11076859131633340779, 10895389333195991785, 10700671554793705703, 10494695231250085284, 10279102999584290227, 10055258547626944516, 9824299952887842237, 9587181828940761073, 9344708802759814059, 9097562246754207189, 8846321736813285511, 8591482366060638522, 8333468785511365602, 8072646646596364544, 7809331970997277022, 7543798858829506751, 7276285858282524196, 7007001251937287171, 6736127462317911792, 6463824738191663525, 6190234250994566491, 5915480705480459314, 5639674548715475614, 5362913845684568626, 5085285877136969287, 4806868505178294847, 4527731343982159629, 4247936766428066096, 3967540772151729988, 3686593738166138656, 3405141069678279365, 3123223765831383376, 2840878912722137464, 2558140114078487030, 2275037868358173037, 1991599899678427239, 1707851448863046583, 1423815529953888308, 1139513156746934753, 854963543251913461, 570184281417409754, 285191498992828740, 0], [0, 0, 0, 351730259491543263302, 1143146342293483792905, 1448806130529965114178, 1442196200567679265910, 1285804127508663544168, 1082696231942660186199, 884675566604682341029, 712253177980806073256, 570116564473148560541, 456160186607719901146, 366020514211882818901, 295094538025441940278, 239307737152167151194, 195315073981893887487, 160471122319661243282, 132723297749335492571, 110493440812514361720, 92572104615675162069, 78032110816858205213, 66160849267448642736, 56408445640447085511, 48348540121667929509, 41648766657605418837, 36048564608084712873, 31342483134697597420, 27367584264982936155, 23993902365401117292, 21117186067580061575, 18653349481712259257, 16534208247640446455, 14704185565084784602, 13117753963283836532, 11737437903933489486, 10532246064577090539, 9476434509185928849, 8548525972836564323, 7730528390591777710, 7007309203602107877, 6366092055529344217, 5796050109197242632, 5287975996273105340, 4834012824259012710, 4427434046301420037, 4062462603051186552, 3734121760055936777, 3438111629453201512, 3170706586521837163, 2928669749455614498, 2709181444762193386, 2509779176764121771, 2328307092774629859, 2162873312482816973, 2011813791590614557, 1873661631795731214, 1747120944236579281, 1631044531196464729, 1524414778789971125, 1426327257484257268, 1335976612342015153, 1252644394531091027, 1175688542882843716], [16694730006668248552, 16672339057874990825, 16606722624059328198, 16502054380477394689, 16363965696751007807, 16198364975538951422, 16010653060180243375, 15805381690733912335, 15586211083908274683, 15356011411544137660, 15117007958518331274, 14870921374784506132, 14619085549919478191, 14362540453521554447, 14102102952118907331, 13838420026536809901, 13572008553602088890, 13303285056605225066, 13032588038733179537, 12760194846260462897, 12486334490231174443, 12211197469226140845, 11934943353709423099, 11657706688218603117, 11379601620210641020, 11100725557795021197, 10821162081277246551, 10540983277077636749, 10260251621261034074, 9979021509408160412, 9697340506891398531, 9415250376657196100, 9132787928839554027, 8849985726836914600, 8566872677083889733, 8283474524061096605, 7999814267686808392, 7715912516810340788, 7431787789846833638, 7147456771482850165, 6862934532711586067, 6578234720126830863, 6293369719341128688, 6008350796538445284, 5723188221480901614, 5437891374728623798, 5152468841374923482, 4866928493225104790, 4581277561039891986, 4295522698210922289, 4009670037025753869, 3723725238505280831, 3437693536650832199, 3151579777816347293, 2865388455818662209, 2579123743312709728, 2292789519885564137, 2006389397261500069, 1719926741957736573, 1433404695685790704, 1146826193755121834, 860193981702978226, 573510630346207006, 286778549426547118], [177771982864094797267, 160279168969100748030, 136830492860532556301, 112398771603734885728, 90197721185082362117, 71568010952509081538, 56629452871936054229, 44934592008186219929, 35874876303327730820, 28871722790886982619, 23442551765913967525, 19208781245931555012, 15882237631658736362, 13246586326251357574, 11140175929421848903, 9442121922899111565, 8061662145422650921, 6930245730078455148, 5995732927628520940, 5218164212890788042, 4566674341022547221, 4017234800780027504, 3550994250618636474, 3153051207427877272, 2811540338279892599, 2516947436913077042, 2261592160620826063, 2039234635529321864, 1844774142493518504, 1674016725232334245, 1523494742086040985, 1390325831931386470, 1272101986777992462, 1166801771280153254, 1072720450897865931, 988414060819965587, 912654391201554761, 844392569313036831, 782729449343087814, 726891421639412231, 676210558336956556, 630108245865335518, 588081634550941275, 549692374583342211, 514557215765949928, 482340133011610774, 452745705952685104, 425513533448388925, 400413505328950971, 377241786811301964, 355817397490517192, 335979288069359733, 317583835129563243, 300502688123883969, 284620914041896587, 269835394396066972, 256053436698110632, 243191568773428592, 231174489350970704, 219934152572335954, 209408967551307325, 199543097014966173, 190285841476038044, 181591097408836185], 614891469123651721, 18282698050443096066, 18538748355542988170, 18538675877634639334, 18538675877634639335, 16749279481090783554⟩
set_option maxRecDepth 100000 in
def SH1b_t7 : List TCell := [⟨0, 1844674407370955161, 7, 16694730006668248552, 15929984790476431725, 38⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15930427414726363007, 14413930984307393309, 37⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14414184266309488389, 12705375686829472283, 34⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12705533551414708742, 10932960929078878871, 29⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10933065114362293459, 9132717556133281764, 24⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9132787928839554027, 7318031989786868073, 21⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7318079259513486670, 5494930530210205955, 17⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5494961062969537629, 3666507821628469703, 14⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3666525689969957940, 1834511142333594210, 10⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1834519102118727145, 1223248389536716017, 7⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1223253509739369631, 815599799291174768, 6⟩, ⟨17626887730900238336, 17900173545007218688, 63, 815603134658737570, 543775818454033688, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 543778008615479492, 362535839826905355, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 362537285449593257, 241699066731226412, 5⟩, ⟨18203823472226861056, 18284797006054424576, 64, 241700024148588088, 161136290265676048, 5⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161136925759966458, 107426501965258950, 5⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107426924402614893, 71618731089454188, 5⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71619012172456551, 47746130146138759, 5⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47746317294092355, 31831255333740326, 5⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31831379993716765, 0, 5⟩]
def SH1b_L : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0), (SH1b_a1, SH1b_t1), (SH1b_a2, SH1b_t2), (SH1b_a3, SH1b_t3), (SH1b_a4, SH1b_t4), (SH1b_a5, SH1b_t5), (SH1b_a6, SH1b_t6), (SH1b_a7, SH1b_t7)]

set_option maxRecDepth 100000 in
theorem SH1b_pre0 : cellPre SH1b_a0 SH1b_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre1 : cellPre SH1b_a1 SH1b_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre2 : cellPre SH1b_a2 SH1b_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre3 : cellPre SH1b_a3 SH1b_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre4 : cellPre SH1b_a4 SH1b_t4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre5 : cellPre SH1b_a5 SH1b_t5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre6 : cellPre SH1b_a6 SH1b_t6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_pre7 : cellPre SH1b_a7 SH1b_t7 = true := by decide +kernel
def SH1b_S0_0 : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0)]
def SH1b_S0_1 : List (ACell × List TCell) := [(SH1b_a1, SH1b_t1)]
def SH1b_S0_2 : List (ACell × List TCell) := [(SH1b_a2, SH1b_t2)]
def SH1b_S0_3 : List (ACell × List TCell) := [(SH1b_a3, SH1b_t3)]
def SH1b_S0_4 : List (ACell × List TCell) := [(SH1b_a4, SH1b_t4)]
def SH1b_S0_5 : List (ACell × List TCell) := [(SH1b_a5, SH1b_t5)]
def SH1b_S0_6 : List (ACell × List TCell) := [(SH1b_a6, SH1b_t6)]
def SH1b_S0_7 : List (ACell × List TCell) := [(SH1b_a7, SH1b_t7)]
theorem SH1b_split0 : SH1b_L = SH1b_S0_0 ++ SH1b_S0_1 ++ SH1b_S0_2 ++ SH1b_S0_3 ++ SH1b_S0_4 ++ SH1b_S0_5 ++ SH1b_S0_6 ++ SH1b_S0_7 := rfl
set_option maxRecDepth 100000 in
theorem SH1b_c0_0 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_1 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_2 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_3 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_3) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_4 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_4) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_5 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_5) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_6 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_6) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c0_7 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S0_7) zc zs 10 0 c s) = true := by decide +kernel
def SH1b_S10_0 : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0), (SH1b_a1, SH1b_t1), (SH1b_a2, SH1b_t2)]
def SH1b_S10_1 : List (ACell × List TCell) := [(SH1b_a3, SH1b_t3), (SH1b_a4, SH1b_t4), (SH1b_a5, SH1b_t5)]
def SH1b_S10_2 : List (ACell × List TCell) := [(SH1b_a6, SH1b_t6), (SH1b_a7, SH1b_t7)]
theorem SH1b_split10 : SH1b_L = SH1b_S10_0 ++ SH1b_S10_1 ++ SH1b_S10_2 := rfl
set_option maxRecDepth 100000 in
theorem SH1b_c10_0 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c10_1 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S10_1) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c10_2 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S10_2) zc zs 10 10 c s) = true := by decide +kernel
def SH1b_S20_0 : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0), (SH1b_a1, SH1b_t1), (SH1b_a2, SH1b_t2), (SH1b_a3, SH1b_t3), (SH1b_a4, SH1b_t4)]
def SH1b_S20_1 : List (ACell × List TCell) := [(SH1b_a5, SH1b_t5), (SH1b_a6, SH1b_t6), (SH1b_a7, SH1b_t7)]
theorem SH1b_split20 : SH1b_L = SH1b_S20_0 ++ SH1b_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH1b_c20_0 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_c20_1 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH1b_S30_0 : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0), (SH1b_a1, SH1b_t1), (SH1b_a2, SH1b_t2), (SH1b_a3, SH1b_t3), (SH1b_a4, SH1b_t4), (SH1b_a5, SH1b_t5), (SH1b_a6, SH1b_t6), (SH1b_a7, SH1b_t7)]
theorem SH1b_split30 : SH1b_L = SH1b_S30_0 := rfl
set_option maxRecDepth 100000 in
theorem SH1b_c30_0 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S30_0) zc zs 10 30 c s) = true := by decide +kernel
def SH1b_S40_0 : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0), (SH1b_a1, SH1b_t1), (SH1b_a2, SH1b_t2), (SH1b_a3, SH1b_t3), (SH1b_a4, SH1b_t4), (SH1b_a5, SH1b_t5), (SH1b_a6, SH1b_t6), (SH1b_a7, SH1b_t7)]
theorem SH1b_split40 : SH1b_L = SH1b_S40_0 := rfl
set_option maxRecDepth 100000 in
theorem SH1b_c40_0 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S40_0) zc zs 10 40 c s) = true := by decide +kernel
def SH1b_S50_0 : List (ACell × List TCell) := [(SH1b_a0, SH1b_t0), (SH1b_a1, SH1b_t1), (SH1b_a2, SH1b_t2), (SH1b_a3, SH1b_t3), (SH1b_a4, SH1b_t4), (SH1b_a5, SH1b_t5), (SH1b_a6, SH1b_t6), (SH1b_a7, SH1b_t7)]
theorem SH1b_split50 : SH1b_L = SH1b_S50_0 := rfl
set_option maxRecDepth 100000 in
theorem SH1b_c50_0 : (match rot SH1b_z0c SH1b_z0s SH1b_z0c SH1b_z0s, zpow SH1b_z0c SH1b_z0s (13 + 2 * 50) with
    | (zc, zs), (c, s) => sCentres (prepAll SH1b_S50_0) zc zs 8 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_gm : (SH1b_L.all fun x => x.2.all fun t => decide (t.G ≤ 58)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH1b_cov : aCover 737869762948382064 1844674407370955162 SH1b_L = true := by decide +kernel

theorem SH1b_preAll : ∀ x ∈ SH1b_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH1b_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SH1b_pre0
  · exact SH1b_pre1
  · exact SH1b_pre2
  · exact SH1b_pre3
  · exact SH1b_pre4
  · exact SH1b_pre5
  · exact SH1b_pre6
  · exact SH1b_pre7

theorem SH1b_gmAll : ∀ x ∈ SH1b_L, ∀ t ∈ x.2, t.G ≤ 58 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH1b_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH1b_cenAll : ∀ x ∈ SH1b_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 58 := SH1b_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 58) by omega) with h | h | h | h | h | h
  · rw [SH1b_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_0 10 0 SH1b_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_1 10 0 SH1b_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_2 10 0 SH1b_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_3 10 0 SH1b_c0_3 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_4 10 0 SH1b_c0_4 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_5 10 0 SH1b_c0_5 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_6 10 0 SH1b_c0_6 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S0_7 10 0 SH1b_c0_7 x hx t ht g (by omega) (by omega) hg
  · rw [SH1b_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S10_0 10 10 SH1b_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S10_1 10 10 SH1b_c10_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S10_2 10 10 SH1b_c10_2 x hx t ht g (by omega) (by omega) hg
  · rw [SH1b_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S20_0 10 20 SH1b_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S20_1 10 20 SH1b_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH1b_split30] at hx
    exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S30_0 10 30 SH1b_c30_0 x hx t ht g (by omega) (by omega) hg
  · rw [SH1b_split40] at hx
    exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S40_0 10 40 SH1b_c40_0 x hx t ht g (by omega) (by omega) hg
  · rw [SH1b_split50] at hx
    exact slice_range_sound SH1b_z0c SH1b_z0s SH1b_base_cos SH1b_base_sin SH1b_S50_0 8 50 SH1b_c50_0 x hx t ht g (by omega) (by omega) hg

theorem SH1b_cover : WDB234SI.CellsCover (1 / 25) (1 / 10) :=
  cover_of_kernel2 SH1b_L 737869762948382064 1844674407370955162 (1 / 25) (1 / 10) (by norm_num [vz, D]) (by norm_num [vz, D]) SH1b_preAll SH1b_cenAll SH1b_cov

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



theorem mo234Case1Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH1a_cover hm (h1) (h1.le) h2 hout hz hzg (by linarith)


theorem mo234Case2Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH1b_cover hm (lt_of_lt_of_le (by norm_num) h1) (h1) h2 hout hz hzg (by linarith)


theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H1_R1.main mo234Case1Proof mo234Case2Proof
